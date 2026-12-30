# Renormalized Solutions of the Boltzmann Equation Can Create Matter, but Never with Finitely Many Collisions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/WJCQJ.DZDFB  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25808124  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25808123

## Abstract

DiPerna and Lions proved in 1989 that the Boltzmann equation has global renormalized solutions for initial data of any size. The solutions that they construct conserve the mass. Does this follow from the renormalized equation itself? We show that it does not. For the soft potentials |v−w|^γ, −2<γ<0, with Grad's cut-off and the angles of hard spheres, every radial initial state that does not depend on the position and has finite mass, energy and entropy, except zero, has infinitely many renormalized solutions, continuous in time with values in L¹, whose mass increases, while their energy is constant and their entropy is bounded. The matter comes in at a single velocity, and the renormalized equation, which is an equation for almost every velocity, does not see it. So this equation alone does not give uniqueness, not even for a Maxwellian as the initial state, and for some Maxwellians the additional solutions violate Boltzmann's H-theorem. A finite number of collisions excludes the creation of matter and the failure of the H-theorem. For hard spheres and for all power laws with Grad's cut-off we show that every renormalized solution with a bounded energy and finitely many collisions in a bounded time conserves the mass and satisfies the H-theorem with equality, in a periodic box and in the whole space (there the initial state needs a finite second moment in the position). We do not suppose any inequality for the entropy. For solutions that do not depend on the position, with finite entropy at the beginning, this equality is due to Lu (1999), for hard spheres and other kernels that are not soft. Gismondi, Golding and Novack conjectured in 2026 that there are steady renormalized solutions with finite mass, energy and entropy that are not Maxwellians. By our theorems an example for hard spheres in a periodic box, other than zero, needs at least two space variables and infinitely many collisions in a unit of time. Between the two results lies the finite entropy production that Lions demanded in 1994. For radial solutions without a position we show that it gives a constant mass for one explicit kernel, and for soft potentials if the density near v = 0 is at all times at most of the order of the known power law |v|^(−3−γ/2). For soft potentials in general this is open.

## Contents

- `paper/boltzmann_renormalized_mass_entropy_v1.pdf`: the paper (v1, 31 pages).
- `paper/boltzmann_renormalized_mass_entropy_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 20:50:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982357** (`2026-12-30 21:09:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
