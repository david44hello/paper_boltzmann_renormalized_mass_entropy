# Renormalized Solutions of the Boltzmann Equation Can Create Matter, but Never with Finitely Many Collisions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/WJCQJ.DZDFB  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25820903  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25808123

## Abstract

DiPerna and Lions proved in 1989 that the Boltzmann equation has global renormalized solutions for initial data of any size. The solutions that they construct conserve the mass. Does this follow from the renormalized equation itself? We show that it does not, and we prove which conditions restore the conservation of mass. For the soft potentials |v − w|^γ, −2 < γ < 0, with Grad's cut-off and the angles of hard spheres, every radial initial state that does not depend on the position and has finite mass, energy and entropy, except zero, has infinitely many renormalized solutions, continuous in time with values in L¹, whose mass increases, while their energy is constant and their entropy is bounded. The matter comes in at a single velocity, and the renormalized equation, which is an equation for almost every velocity, does not see it. So this equation alone does not give uniqueness, not even for a Maxwellian as the initial state, and for some Maxwellians the additional solutions violate Boltzmann's H-theorem. In 1994 Lions demanded in addition that the entropy production is finite. We prove for the same kernels (soft potentials, −2 < γ < 0, with Grad's cut-off and the angles of hard spheres) that this condition alone excludes the creation of matter: every radial renormalized solution without a position and with a finite entropy production conserves the mass, without any bound for the energy or the entropy. For solutions that depend on the position we show that finitely many collisions are enough. For hard spheres and for all power laws with Grad's cut-off every renormalized solution with a bounded energy and finitely many collisions in a bounded time conserves the mass and satisfies the H-theorem even with equality, in a periodic box and in the whole space (there the initial state needs a finite second moment in the position). Without a position this equality is due to Lu (1999), for hard spheres and other kernels that are not soft. It follows that steady solutions for hard spheres in a periodic box that are not Maxwellians, whose existence Gismondi, Golding and Novack conjectured in 2026, need at least two space variables and infinitely many collisions in a unit of time.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_boltzmann_renormalized_mass_entropy/tree/main/lean (checked with Lean 4, lake comparator, and nanoda).

This is a partial Lean 4 formalization of version 2 of the paper: it proves `7` of the `12` theorems and corollaries (`5` direct — Theorems 1.2, 1.8, and 1.9 and Corollaries 1.4 and 7.1 — and `2` conditional on named earlier results: Theorem 1.10 on `LinearTraces`, and Theorem 1.11 on `LinearTraces`, `BonyCount`, and `PointLevels`, the latter two being Lemmas 9.1 and 9.2 of [version 2 of the companion paper](https://doi.org/10.5281/zenodo.25797212)), using only Lean's three standard axioms, with no custom Lean axioms, computer checks, or unproved steps of this paper's own proof assumed. Corollary 1.4 covers every solution with the properties of Theorem 1.1 or 1.2, while existence of such solutions is proved here only for the oscillating kernel of Theorem 1.2. Not formalized in Lean: Theorems 1.1 and 1.3 (soft potentials in the abstract), Corollaries 3.6, 4.6, and 4.12, Propositions 1.6 and 1.7, and the remarks. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact statements, hypotheses, omissions, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_boltzmann_renormalized_mass_entropy/

## Contents

- `paper/boltzmann_renormalized_mass_entropy_v2.pdf`: the paper (v2, 48 pages).
- `paper/boltzmann_renormalized_mass_entropy_v2.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization of version 2 (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`) and Lean formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_renormalized_mass_entropy/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_renormalized_mass_entropy/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 20:50:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982357** (`2026-12-30 21:09:58 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_renormalized_mass_entropy/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_renormalized_mass_entropy/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 04:05:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982400** (`2026-12-31 04:39:14 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_renormalized_mass_entropy/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_renormalized_mass_entropy/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (356 files: lean/) | RFC 3161 (DigiCert): `2026-12-31 23:13:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982532** (`2026-12-31 23:32:37 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
