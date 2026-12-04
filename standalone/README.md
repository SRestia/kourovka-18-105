# One-file proof of Kourovka 18.105

[Wilson18105.lean](Wilson18105.lean) contains the ten proof modules and two restatements of John S. Wilson's question. It imports mathlib and contains the entire project proof in a single source file.

Run these commands from the repository root after installing the [pinned toolchain and dependencies](../README.md).

```sh
python standalone/build.py --check
lake env lean -DwarningAsError=true standalone/Wilson18105.lean
```

The first command reconstructs the file in memory and checks every byte. Running `python standalone/build.py` regenerates the file from the sources in [proof/](../proof) using the Python standard library. The generated UTF-8 file uses LF line endings on every platform.

The verified file has **76,772 bytes** and SHA-256 `f197de67283a64e2134cf01dba48cc66d6a228e70ec63760c7b2482f297d6373`. A clean check used Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The import path contained only the public dependencies. The compiler exited successfully and printed

```text
'Kourovka18105.wilson_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
'WilsonCheckedAnswer' depends on axioms: [propext, Classical.choice, Quot.sound]
'WilsonCheckedProducts' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`WilsonCheckedAnswer` spells out the ring and uses the ideal square. `WilsonCheckedProducts` takes Wilson's ideal $J$ to be the span of all products $xy$ with $x,y\in I$. Both quantify over every prime and require $U$ to be strictly contained in $I$.
