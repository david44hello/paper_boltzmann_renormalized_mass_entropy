<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs independently. Comparator compared the formal statements.**

The proofs cover seven of the twelve theorems and corollaries. Theorems 1.2, 1.8 and 1.9 and Corollaries 1.4 and 7.1 have no mathematical hypothesis beyond the printed ones. Theorems 1.10 and 1.11 are proved from named earlier results. There are no custom Lean axioms. The formalization is partial.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepted the proofs. | Passed |
| nanoda | An independent kernel checked the solution. | Passed |
| Comparator | The proved statements match the listed formal statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_boltzmann_renormalized_mass_entropy/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# Renormalized Solutions of the Boltzmann Equation Can Create Matter, but Never with Finitely Many Collisions

By Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_boltzmann_renormalized_mass_entropy).

**Not in Lean.** Theorem 1.1 (creation of matter for power laws), Theorem 1.3 (a finite entropy production conserves the mass for power laws) and Corollaries 3.6, 4.6 and 4.12 are not formalized here. The same holds for Propositions 1.6 and 1.7 and the remarks. So these files prove the creation of matter for the oscillating kernel of Theorem 1.2 and not for the soft potentials in the abstract.

**What Theorems 1.10 and 1.11 assume.** Both take `LinearTraces`, the description of linear transport along straight lines by absolutely continuous functions. Theorem 1.11 also takes `BonyCount` and `PointLevels`, two estimates from D. Goel, *The Gismondi–Golding–Novack (2026) nonuniqueness conjecture holds for hard spheres: a Boltzmann gas can have many futures*, [version 2](https://doi.org/10.5281/zenodo.25797212), Lemmas 9.1 and 9.2. Lean checks the deduction from these three statements. It does not check the statements themselves.

Corollary 1.4 concerns every solution with the properties in Theorem 1.1 or 1.2. That such solutions exist is proved here only for the kernel of Theorem 1.2.

See the [reading guide](WHAT_TO_READ.md) for the definitions and inputs and the [claim map](CLAIM_MAP.tsv) for the scope. The proofs use [Mathlib](https://github.com/leanprover-community/mathlib4).

## How to verify

Install [elan](https://github.com/leanprover/elan), Git, Bash, Python 3 and the SHA-256 utilities. Use Linux with the Lean toolchain pinned in `lean-toolchain`. The first run needs network access to download Mathlib and the pinned dependencies. From the root of this repository run

```sh
cd lean && bash scripts/check.sh
```

The last line should read `PASS Build, source scan and theorem audit.` To repeat the independent comparison in the same directory, run

```sh
lake --no-cache comparator --config=comparator.json
```

Expect `Your solution is okay!` The deliberately open statements belong to `RegistryChallenge.lean` alone. The solution imports the proof library.

Copyright (C) Dave Goel 2026–now. All rights reserved for the Lean files and their documentation. See [LICENSE](../LICENSE).
