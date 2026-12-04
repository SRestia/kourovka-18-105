# Building and checking the proof

From the repository root, use Git, Python 3 and a Lean installation managed by elan. The checkout pins Lean 4.33.1 and the mathlib commit in `lake-manifest.json`. These commands work in a shell or PowerShell.

```text
lake exe cache get
lake build
lake env python tools/verify.py
```

On systems where Python 3 is named `python3`, use `lake env python3 tools/verify.py` for the last command.

`lake build` compiles the ten files in `proof/` and treats Lean warnings in this library as errors. The default target is `WilsonProof`. The final theorem is `Kourovka18105.wilson_solution` in `proof/WilsonFinal.lean`.

The Python verifier checks the Lean commit, the locked and checked-out mathlib revision, and the SHA-256 digest of each proof source. It copies those sources into a fresh temporary directory and recompiles them with warnings treated as errors. Its Lean search path includes this directory and the dependency libraries. The regular build's proof modules are excluded.

The verifier checks the theorem against two statements of the question. `WilsonCheckedAnswer` uses the ideal square. `WilsonCheckedProducts` defines the ideal as the span of all products of two elements with zero constant coefficient. The verifier prints the transitive axiom dependencies of both checks and the final theorem. It allows `propext`, `Classical.choice` and `Quot.sound`. Success ends with `Wilson's full statement checked.`

To check a single lemma in the statement module, run

```text
lake env python tools/verify.py WilsonStatement --audit Kourovka18105.augIdeal_eq_maximalIdeal
```
