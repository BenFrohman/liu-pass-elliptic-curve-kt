# LiuPass: status and scope (1 Dec 2026, Texas)

Local build only (`lake build LiuPass`, Lean v4.14.0, Mathlib v4.14.0). Not a certificate:
only the Kernel certificate CI artifact for the pushed commit counts.

## What is proved
`LiuPass.algebraicKt_mildlyHard_iff_oneWay_E`: for `E : y² = x³ + x² − 12` over any field `F`,
`G ∈ E(F)`, `φ_E(k) = [k]G` on seeds `Fin n`, a step-bounded model `M` with print programs,
`t ≥ printTime`, `g ≥ printSize`, and algorithm classes `𝒜` (inverters), `𝒲` (description
finders) closed under the reductions `toInverter` / `toSolver`:
mild average-case hardness (threshold `m`) of gap-`g` search for `Kᵗ_{φ_E}` ⟺ `φ_E` is one-way
(threshold `m`). Axioms: propext, Classical.choice, Quot.sound. No sorry/admit/native_decide/axiom.

## What it is not
Not the Liu–Pass theorem (FOCS 2020). That theorem is asymptotic, about probabilistic
polynomial-time adversaries, the *value* of `Kᵗ` on *uniform strings*, and needs
OWF ⇒ PRG (HILL) and weak-to-strong amplification; none of this is in Mathlib and none is
formalized here. The statement here is finite and concrete; its reductions are elementary
(run the description / print the seed). The closure hypotheses play the role of
"the reductions are efficient". Nothing here says any one-way function exists, or anything
about P vs NP. The rank-0 / Sha[2] status of `E` is not used (and is not proved in this repo).

## Non-vacuity (`LiuPass/Vacuity.lean`)
- hypotheses satisfiable: `valModel`, `constInv`/`constSolv` on `E(𝔽₇)`, `G₇ = (6,3)`;
- both sides true there: `oneWay_const`, `mildlyHardKt_const`;
- both sides false for all functions: `not_oneWay_univ`;
- closure hypotheses are needed: `closure_needed`;
- `Kᵗ` is not constant: `Kt_valModel_G₇ : Kᵗ(G₇) = 1`.

## Truth Gate
`LiuPass/Semantics.lean` locks Theorems 1 and 3 of the paper in `paper/` (sha256 in
`truth-gate.lock.json`), with independent paper-side definitions and a correspondence proved
from translation lemmas. The lock is NOT approved (`"approved": false`); see `TRUTH_GATE.md`.

## Asymptotic statement (`LiuPass/Asymptotic.lean`)
Conditional on the named hypothesis structures `KtHeuristicFromInverter`,
`InverterFromKtHeuristic` and `Amplification` (never axioms), `φ_E` is a weak OWF family iff
`Kᵗ_{φ_E}` is mildly hard on average. Mathlib does not yet contain HILL, Yao amplification or
PPT ensembles. The hypotheses carry almost all the content (each is, up to polynomial loss, the
contrapositive of one direction); see `LiuPass/AsymptoticVacuity.lean`.
