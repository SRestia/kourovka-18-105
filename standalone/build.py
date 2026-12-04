"""Build the one-file Lean proof or compare it byte-for-byte with the committed copy."""

import argparse
import hashlib
from pathlib import Path


HERE = Path(__file__).resolve().parent
PROOF = HERE.parent / "proof"
OUTPUT = HERE / "Wilson18105.lean"
MODULES = (
    "WilsonStatement",
    "WilsonRecursion",
    "WilsonAssembly",
    "WilsonFiniteSlices",
    "WilsonRadicalGlue",
    "WilsonSopExtension",
    "WilsonLinearSubst",
    "WilsonDeformedAssembly",
    "WilsonDeformedExtension",
    "WilsonFinal",
)

AUDIT = """/-! Direct checks against the two formulations of Wilson's problem. -/

theorem WilsonCheckedAnswer :
    ∀ p : ℕ, p.Prime → ∃ U : Ideal (MvPowerSeries ℕ (ZMod p)),
      let I := RingHom.ker (MvPowerSeries.constantCoeff (σ := ℕ) (R := ZMod p))
      U < I ∧ U ⊔ I ^ 2 = I :=
  Kourovka18105.wilson_solution

private theorem wilson_span_products_eq_square {R : Type*} [CommRing R] (I : Ideal R) :
    Ideal.span {w : R | ∃ x ∈ I, ∃ y ∈ I, x * y = w} = I ^ 2 := by
  rw [pow_two]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Ideal.mul_mem_mul hx hy
  · apply Ideal.mul_le.mpr
    intro x hx y hy
    exact Ideal.subset_span ⟨x, hx, y, hy, rfl⟩

theorem WilsonCheckedProducts :
    ∀ p : ℕ, p.Prime → ∃ U : Ideal (MvPowerSeries ℕ (ZMod p)),
      let I := RingHom.ker (MvPowerSeries.constantCoeff (σ := ℕ) (R := ZMod p))
      let J := Ideal.span {w : MvPowerSeries ℕ (ZMod p) | ∃ x ∈ I, ∃ y ∈ I, x * y = w}
      U < I ∧ U ⊔ J = I := by
  intro p hp
  obtain ⟨U, hU, hsup⟩ := WilsonCheckedAnswer p hp
  exact ⟨U, hU, by rwa [wilson_span_products_eq_square]⟩

#print axioms Kourovka18105.wilson_solution
#print axioms WilsonCheckedAnswer
#print axioms WilsonCheckedProducts
"""


def bundle():
    if {path.stem for path in PROOF.glob("*.lean")} != set(MODULES):
        raise SystemExit("The modules in proof/ differ from the build list.")
    imports = []
    bodies = []
    seen = set()
    for name in MODULES:
        lines = (PROOF / (name + ".lean")).read_text(encoding="utf-8").splitlines()
        start = 0
        while start < len(lines) and lines[start].startswith("import "):
            for dependency in lines[start].split()[1:]:
                if dependency.startswith("Mathlib."):
                    if dependency not in imports:
                        imports.append(dependency)
                elif dependency not in seen:
                    raise SystemExit(f"{name} imports an unavailable module: {dependency}")
            start += 1
        body = "\n".join(line for line in lines[start:] if not line.startswith("#print axioms "))
        bodies.append(f"-- Source: proof/{name}.lean\n\n{body.strip()}")
        seen.add(name)
    header = "\n".join("import " + dependency for dependency in imports)
    title = "/-! A standalone proof of John S. Wilson's Kourovka Notebook problem 18.105. -/"
    return ("\n\n".join([header, title, *bodies, AUDIT.rstrip()]) + "\n").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare against the existing file without writing")
    args = parser.parse_args()
    data = bundle()
    if args.check:
        if not OUTPUT.is_file() or data != OUTPUT.read_bytes():
            raise SystemExit(f"{OUTPUT.name} is missing or differs from the reconstructed bytes.")
    else:
        OUTPUT.write_bytes(data)
    print(f"{OUTPUT.name}  {len(data)} bytes  SHA-256 {hashlib.sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
