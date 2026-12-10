# liu-pass-elliptic-curve-kt

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24732147.svg)](https://doi.org/10.5281/zenodo.24732147) [![Kernel certificate](https://github.com/BenFrohman/liu-pass-elliptic-curve-kt/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/liu-pass-elliptic-curve-kt/actions/workflows/kernel-certificate.yml) [![Lake build](https://github.com/BenFrohman/liu-pass-elliptic-curve-kt/actions/workflows/lake-build.yml/badge.svg?branch=main)](https://github.com/BenFrohman/liu-pass-elliptic-curve-kt/actions/workflows/lake-build.yml) [![Lean header](https://github.com/BenFrohman/liu-pass-elliptic-curve-kt/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/liu-pass-elliptic-curve-kt/actions/workflows/lean-header.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Lean 4 / Mathlib formalization of a **Liu–Pass-type equivalence** between one-wayness and mild
average-case hardness of an algebraic time-bounded complexity `Kᵗ_φ`, for the point-generation
map `φ_E(k) = [k]G` on the elliptic curve `E : y² = x³ + x² − 12` (Mathlib's group law on
`E(F)`). Formalization by Benjamin Stanley Frohman, dated 1 December 2026 (Texas).

**Credit.** The equivalence "one-way functions exist ⟺ time-bounded Kolmogorov complexity is
mildly hard on average" is due to Yanyi Liu and Rafael Pass, *On One-way Functions and
Kolmogorov Complexity*, FOCS 2020 ([arXiv:2009.11514](https://arxiv.org/abs/2009.11514)).
This repository claims only the Lean formalization below, not the theorem.

**No claim is made that one-way functions exist, or about P versus NP.**

## What is proved

Two results, both with zero `sorry`/`admit`/`native_decide`, no `axiom` declarations, and
`#print axioms` = `propext`, `Classical.choice`, `Quot.sound`. Hardness assumptions are
always explicit arguments, never axioms.

### 1. Finite, unconditional analogue (`LiuPass/AlgebraicKt.lean`)

`algebraicKt_mildlyHard_iff_oneWay_E`: for seeds `Fin n`, a step-bounded model with print
programs, `t ≥ printTime`, `g ≥ printSize`, and algorithm classes `𝒜` (inverters), `𝒲`
(description finders) **closed under the two explicit reductions** `toInverter`, `toSolver`:
gap-`g` search for `Kᵗ_{φ_E}` is mildly hard at threshold `m` ⟺ `φ_E` is one-way at threshold `m`.
This is a finite, kernel-checked analogue, not the asymptotic theorem. The reductions are
elementary (run the description / print the seed). The closure hypotheses stand in for
"the reductions are efficient". `LiuPass/Vacuity.lean` proves the hypotheses are satisfiable on
`E(𝔽₇)`, that each side can be true or false, that `Kᵗ` is not constant, and that the
equivalence is false without the closure hypotheses.

### 2. Asymptotic statement, conditional on named hypotheses (`LiuPass/Asymptotic.lean`)

**Mathlib does not yet contain HILL (OWF ⇒ PRG), weak-to-strong amplification, or PPT
ensembles; this file formalizes the statement conditional on them.**

Families indexed by the security parameter `n`, an explicit `PPTModel` (which randomized
inverters / `Kᵗ` heuristics count as PPT), `Negligible` and polynomial bounds as real-valued
`Prop`s, `StrongOWF`, `WeakOWF`, `MildlyHardKt`. The missing pieces are hypothesis
structures passed as arguments:
`KtHeuristicFromInverter` (Liu–Pass's inversion-based computation of `Kᵗ`),
`InverterFromKtHeuristic` (HILL PRG + `Kᵗ` distinguisher, PPT-closure), `Amplification` (Yao).

* `ec_weakOWF_iff_mildlyHardKt` / `weakOWF_iff_mildlyHardKt`: given the two reductions,
  `φ_E` is a weak OWF family ⟺ `Kᵗ_{φ_E}` is mildly hard on average.
* `strongOWF_of_mildlyHardKt` (with `Amplification`), `mildlyHardKt_of_strongOWF`.
* `StrongOWF.weak`: proved without hypotheses.

**How much the hypotheses carry: almost all of it.** Up to a polynomial loss, each reduction
hypothesis is the contrapositive of one direction. The kernel checks the polynomial-loss
bookkeeping, the composition, and `StrongOWF.weak`. `LiuPass/AsymptoticVacuity.lean` proves the
hypotheses are jointly satisfiable (with both sides true, and with both sides false) and that
the equivalence is false without them (`equivalence_fails_without_hypotheses`), including for
the concrete family on `E(𝔽₇)`.

Not used: isogenies, the rank of `E`. The statement-to-English lock in `LiuPass/Semantics.lean`
was approved by the author on 2 December 2026 (`truth-gate.lock.json`).

## Files

| File | Content |
|---|---|
| `LiuPass/Model.lean` | step-bounded model `Model S`, `Kt`, basic bounds |
| `LiuPass/Equivalence.lean` | finite one-wayness, gap-`Kᵗ` hardness, reductions, abstract equivalence |
| `LiuPass/CurveE.lean` | `E : y² = x³ + x² − 12`, `Δ = −61440`, `φ_E`, injectivity, `G₇ = (6,3) ∈ E(𝔽₇)` |
| `LiuPass/AlgebraicKt.lean` | finite main theorem for `E` and its one-way corollaries |
| `LiuPass/Vacuity.lean` | non-vacuity checks for the finite theorem |
| `LiuPass/Semantics.lean` | Semantics lock of Theorems 1 and 3 (approved; see `TRUTH_GATE.md`) |
| `LiuPass/Asymptotic.lean` | asymptotic conditional statement |
| `LiuPass/AsymptoticVacuity.lean` | how much the asymptotic hypotheses carry |

## How to reproduce

Needs [elan](https://github.com/leanprover/elan); `lean-toolchain` pins `leanprover/lean4:v4.14.0`,
`lake-manifest.json` pins Mathlib `v4.14.0`.

```bash
lake exe cache get && lake build
```

## What CI checks

* **Kernel certificate**: `lake build`, coverage of every tracked `.lean` file, sorry / admit /
  native_decide / axiom scan of every tracked file and the full build log, `#print axioms` on
  every theorem in every built module (auto-discovered), external kernel replay of every module
  with lean4checker, no-skip guard. Only the CI artifact of a run counts as a certificate.
* **Lake build**, **Lean header**, **Lake manifest**.

## License and citation

Lean code: Apache License 2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). Papers: CC BY 4.0.
Cite via [CITATION.cff](CITATION.cff). Zenodo DOI: [10.5281/zenodo.24732147](https://doi.org/10.5281/zenodo.24732147)
(concept DOI, all versions: [10.5281/zenodo.24714620](https://doi.org/10.5281/zenodo.24714620)).
Version history: v1.1.1 10.5281/zenodo.24732147 (current); v1.0 10.5281/zenodo.24714621 (superseded).

> B. S. Frohman, *Liu–Pass-type equivalence for the algebraic time-bounded complexity of
> E: y² = x³ + x² − 12 (Lean 4 formalization)*, 2026. doi:10.5281/zenodo.24732147 (v1.1.1)

Copyright (c) 2026 Benjamin Stanley Frohman ([ORCID 0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)), Independent Researcher, Texas, United States.
