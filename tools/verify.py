"""Rebuild and audit the Kourovka 18.105 proof under its pinned Lake environment."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "proof"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE_HASHES = {
    "WilsonStatement": "2d9951e7a172b3c192d4951e53e39ba4de8bf7d1df96358243e5bffadf8fc221",
    "WilsonRecursion": "21a72e074f8a2d8ec0a805d7a2791e558a490e9aba1a30018746dc6f43d169da",
    "WilsonAssembly": "f9bd393c10235137b261cf5aa5ff45c18d66ce007d112c1b35af96e107d7a6fc",
    "WilsonFiniteSlices": "677ff2b83a08642715a799359fa66c833386f29a278800bd26a768e9e39a27ee",
    "WilsonRadicalGlue": "03c1529c90a93bf22073a76f76a56365bfe377c38ff384d4df6cfe467560e2bf",
    "WilsonSopExtension": "bc5f6f86545ae50508643161a78a2e3e2c0c2a513514009e5e8f4f94032f6855",
    "WilsonDeformedAssembly": "0272feb90b4fda098b295559779ba2d6ea3b8897ab0481a9419e7872c75abfb3",
    "WilsonDeformedExtension": "69fb1cf74513b982b79090d77055d1f9cfc85929698709f088fc11275b84d7f7",
    "WilsonLinearSubst": "80302531d9eba57597d6d5a6c1d1ac27fd15fe9fcec50ee004d8d721278d7fb5",
    "WilsonFinal": "d6cb3deab4060bdb1df540ce57f18a71b8205f975e8555c1a39275ed84b1e83c",
}
SOLUTION = "Kourovka18105.wilson_solution"

PRODUCTS_CHECK = """private theorem wilson_span_products_eq_square {R : Type*} [CommRing R] (I : Ideal R) :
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
  refine ⟨U, hU, ?_⟩
  rw [wilson_span_products_eq_square]
  exact hsup"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="local module names in dependency order (default: all ten)")
    parser.add_argument("--audit", nargs="+", default=[], help="fully qualified theorems")
    parser.add_argument("--solution", help="check both ideal formulations of Wilson's question")
    args = parser.parse_args()
    if not args.modules and not args.audit and not args.solution:
        args.solution = SOLUTION
    if not args.audit and not args.solution:
        parser.error("Choose --audit or --solution when specifying individual modules")
    modules = args.modules or list(MODULE_HASHES)
    names = args.audit + ([args.solution] if args.solution else [])
    if any(not re.fullmatch(r"(?:[A-Za-z_]\w*\.)*[A-Za-z_]\w*", name) for name in names):
        parser.error("Use fully qualified Lean declaration names")
    if any(module not in MODULE_HASHES for module in modules):
        parser.error("Specify module names from the ten proof sources")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(pkg for pkg in manifest["packages"] if pkg["name"] == "mathlib")
    lean = shutil.which("lean")
    if not lean or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Run this script from the project with lake env python tools/verify.py")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    package_root = (ROOT / ".lake" / "packages").resolve()
    checkout = (package_root / "mathlib").resolve()
    head = subprocess.check_output(
        ["git", "-c", f"safe.directory={checkout.as_posix()}", "-C", str(checkout), "rev-parse", "HEAD"],
        text=True,
    ).strip()
    if mathlib["rev"] != MATHLIB_PIN or head != MATHLIB_PIN or LEAN_PIN not in version:
        raise SystemExit("Toolchain does not match the project pin")
    print(version, "mathlib", MATHLIB_PIN, sep="\n", flush=True)
    with tempfile.TemporaryDirectory(prefix="wilson-rebuild-") as tmp:
        build = Path(tmp)
        env = os.environ.copy()
        # Resolve paths before switching cwd. The proof's ordinary .lake/build
        # is excluded, including when shared dependency directories are linked.
        layouts = {(package_root / pkg["name"] / ".lake" / "build" / "lib" / "lean").resolve()
                   for pkg in manifest["packages"]}
        deps = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep)
                if p and Path(p).resolve() in layouts]
        if (checkout / ".lake/build/lib/lean").resolve() not in {Path(p) for p in deps}:
            raise SystemExit("The Lake environment does not contain the pinned mathlib checkout")
        env["LEAN_PATH"] = os.pathsep.join([str(build), *deps])
        env["PYTHONUTF8"] = "1"
        def run(*opts):
            return subprocess.run([lean, "-DwarningAsError=true", *opts], cwd=build,
                                  env=env, check=True, capture_output=True,
                                  encoding="utf-8", errors="replace")
        sources = {module: (SOURCE / (module + ".lean")).read_bytes() for module in modules}
        try:
            for module, contents in sources.items():
                name = module + ".lean"
                digest = hashlib.sha256(contents).hexdigest()
                if digest != MODULE_HASHES[module]:
                    raise SystemExit(f"Source hash mismatch for {name}: {digest}")
                (build / name).write_bytes(contents)
                run("-o", module + ".olean", name)
                print(f"{name} {digest}", flush=True)
            checks = list(args.audit)
            audit = [f"import {module}" for module in modules]
            if args.solution:
                audit.extend(["", "theorem WilsonCheckedAnswer :",
                              "    ∀ p : ℕ, p.Prime → ∃ U : Ideal (MvPowerSeries ℕ (ZMod p)),",
                              "      let I := RingHom.ker (MvPowerSeries.constantCoeff "
                              "(σ := ℕ) (R := ZMod p))",
                              f"      U < I ∧ U ⊔ I ^ 2 = I := {args.solution}"])
                audit.extend(["", PRODUCTS_CHECK])
                if args.solution not in checks:
                    checks.append(args.solution)
                checks.extend(["WilsonCheckedAnswer", "WilsonCheckedProducts"])
            audit.extend(f"#print axioms {name}" for name in checks)
            (build / "Audit.lean").write_text("\n".join(audit) + "\n", encoding="utf-8")
            output = run("Audit.lean").stdout
            for name in checks:
                match = re.search(r"'" + re.escape(name) +
                                  r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                                  output)
                if not match:
                    raise SystemExit(f"Missing axiom receipt for {name}: {output}")
                deps = {s.strip() for s in (match[1] or "").split(",") if s.strip()}
                if deps - ALLOWED_AXIOMS:
                    raise SystemExit(f"Unexpected axioms of {name}: {sorted(deps)}")
                print(f"{name} [{', '.join(sorted(deps))}]")
            print("Wilson's full statement checked." if args.solution else
                  "Selected lemmas checked. No full-statement certificate requested.")
        except subprocess.CalledProcessError as error:
            print(error.stdout, error.stderr, sep="\n")
            raise SystemExit(error.returncode)


if __name__ == "__main__":
    main()
