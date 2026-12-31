# Reading the proofs

The paper numbers refer to [version 2](https://doi.org/10.5281/zenodo.25820903). This is a partial formalization. Start with the last declarations in [RegistryChallenge.lean](RegistryChallenge.lean). The names in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) link the statements to the paper.

The comments above the compared theorems name all hypotheses that are added to the printed ones. All other comments of the library are short descriptions and do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Solutions that do not depend on the position

Velocities are vectors in ℝ³. `left` and `right` are the velocities after a collision, and `angular` is the uniform probability measure on the unit sphere. `osc` is the kernel of Theorem 1.2. `collision` is the gain or the loss with values in [0,∞], and `Q` is the difference of the two as real numbers.

`HomSolution B I f` is a renormalized solution on the interval I. For each time there is a nonnegative integrable density, and the map from the time to the density is continuous in L¹. Gain and loss divided by 1 + f are finite almost everywhere and locally integrable on I × ℝ³. The equation holds in the sense of distributions, with smooth tests of compact support in the interior of I, for every β that is continuously differentiable with (1+s)|β′(s)| bounded for s ≥ 0. No conservation law and no bound for the entropy is part of the definition.

`Initial g` says that g is nonnegative and radial with positive mass and finite mass and energy. `Injection J` says that J is continuous and does not decrease on [0,∞) and J(0) = 0. `Creation B g J f` collects the conclusions of Theorem 1.2: the solution starts from g, it is radial, its mass at the time t is the mass of g plus J(t), and its energy is constant.

In Corollary 1.4 `extendedH` is the integral of f log f with values in the extended reals. It is +∞ if f log f is not integrable, and `DefinedH` says that its negative part is integrable, so that this value is right.

## Solutions that depend on the position

`Region` is the periodic box with d variables or the whole space. A density on the box is stored as a periodic function of three coordinates that does not depend on the last 3 − d ones, and integrals run over one unit cube. `Solution` is the renormalized equation with free transport, `grad γ b` is the kernel |v−w|^γ b(k·σ), and `AngularCutoff b` says that b is nonnegative and integrable on [−1,1] with positive integral.

`number` is the number of collisions and `totalD` the entropy production, both in [0,∞]. The integrand of the production is zero where the two products agree and infinite where exactly one of them is zero. `EBound` is the bound of the energy. `PositionMoment` is the second moment in the position and is demanded on the whole space only. `Admissible` is the class of initial states in the paper.

`EntropyTheorem` is Theorem 1.8. It assumes bounded energy, finitely many collisions and, on the whole space, a finite second moment in the position at the start. It has four conclusions: constant mass, a defined entropy at each time, the identity between any two times, and the last sentence on admissible states. `PeriodicTheorem` is Theorem 1.9. A steady solution is periodic with every period, so it is included. `RateTheorem` and `Equivalence` are parts (i) and (ii) of Theorem 1.11, and (ii) is stated as three equivalences in a row between (a), (b), (c) and (d). `CubicDensity` is Corollary 7.1.

## The three named inputs

`LinearTraces` is used in Theorems 1.10 and 1.11. If h and q are locally integrable and ∂ₜh + v·∇ₓh = q in the sense of distributions, then along almost every line h agrees at almost every time with an absolutely continuous function whose derivative is q. This is the standard description of linear transport.

`BonyCount` is Lemma 9.1 of the earlier paper. It bounds the integral over time of the number of crossings, weighted by the difference of the first velocity components, by the mass, the energy, the length of the interval and the total variation along the lines.

`PointLevels` is Lemma 9.2 of the earlier paper, at one point and one time. It compares the total collision rate with counts of pairs below a level of the density, up to the entropy production.

Lean proves Theorem 1.11 from these statements. The passage from the pointwise estimates to the trajectory, the summation over the levels and the local entropy bound at high density are part of the library.

## Where the proofs are

* Theorem 1.2: [Oscillating.lean](Matter/Proofs/Oscillating.lean). Positive discrete updates give weak solutions, the files `Approx*` pass to the limit, `Atom*` and `Growth*` show that no atom persists at zero, and `Recover*` obtain the density and the renormalized equation.
* Corollary 1.4: [StrictIncrease.lean](Matter/Proofs/StrictIncrease.lean).
* Theorem 1.8: [EntropyMain.lean](Matter/Proofs/EntropyMain.lean), with the collision tests in [PositionMoment.lean](Matter/Proofs/PositionMoment.lean) and the limit in [GoodBound.lean](Matter/Proofs/GoodBound.lean).
* Theorem 1.9: [Measurable.lean](Matter/Proofs/Measurable.lean), [Homogeneity.lean](Matter/Proofs/Homogeneity.lean) and [Maxwell.lean](Matter/Proofs/Maxwell.lean).
* Theorem 1.10: [ProfileLines.lean](Matter/Proofs/ProfileLines.lean) and the files `Slab*`.
* Theorem 1.11: [RateMain.lean](Matter/Proofs/RateMain.lean), [LargeBound.lean](Matter/Proofs/LargeBound.lean) and [LevelTransport.lean](Matter/Proofs/LevelTransport.lean).
* Corollary 7.1: [Cubic.lean](Matter/Proofs/Cubic.lean).

## Outside these files

Theorems 1.1 and 1.3, Corollaries 3.6, 4.6 and 4.12, Propositions 1.6 and 1.7, and the remarks are not formalized here.
