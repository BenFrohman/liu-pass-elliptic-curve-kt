/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import LiuPass.AlgebraicKt

/-!
# Semantics (DRAFT, not approved, no lock)

`formal_claim` is what `LiuPass.algebraicKt_mildlyHard_iff_oneWay_E` proves.
`paper_claim` is an independent transcription, written without the names `OneWay`,
`MildlyHardKt`, `Kt`, `count`, `toInverter`, `toSolver`, of the proposed English statement:

> "Let `E : y² = x³ + x² − 12`, `F` a field, `G ∈ E(F)`, seeds `k ∈ {0,…,n−1}` and
> `φ_E(k) = [k]G`. Fix a step-bounded model in which every seed has a print program of
> size `≤ L` running in `≤ t₀` steps, and let `t ≥ t₀`, `g ≥ L`. Let `𝒜` be a class of
> inverters and `𝒲` a class of description finders such that running any `W ∈ 𝒲` for `t`
> steps lies in `𝒜` and printing the output of any `A ∈ 𝒜` lies in `𝒲`. Then no `W ∈ 𝒲`
> outputs, on at least `m` seeds `k`, a `t`-time description of `φ_E(k)` through `φ_E` of
> length at most `Kᵗ_{φ_E}(φ_E(k)) + g`, if and only if no `A ∈ 𝒜` inverts `φ_E` on at
> least `m` seeds."

Status: this English statement was written by the agent; it is NOT the statement in the
request (an asymptotic Liu–Pass equivalence for probabilistic polynomial-time adversaries),
which is narrower/different, see `NOTES/liupass-status.md`. No paper file, no sha256, no
author approval, no `truth-gate.lock.json`. The Truth Gate is red until the author approves.
-/

namespace LiuPass.Semantics

open LiuPass Classical

/-- What the Lean development proves. -/
def formal_claim : Prop :=
  ∀ (F : Type) [Field F] (G : (curveE F).Point) (n : ℕ) [NeZero n] (M : Model (Fin n))
    (t g m : ℕ), M.printTime ≤ t → M.printSize ≤ g →
    ∀ (𝒜 : Set ((curveE F).Point → Fin n)) (𝒲 : Set ((curveE F).Point → M.Prog)),
      (∀ W ∈ 𝒲, toInverter M t W ∈ 𝒜) → (∀ A ∈ 𝒜, toSolver M A ∈ 𝒲) →
      (MildlyHardKt M (phiE G n) t g 𝒲 m ↔ OneWay (phiE G n) 𝒜 m)

/-- Independent transcription of the quoted English statement. -/
def paper_claim : Prop :=
  ∀ (F : Type) [Field F] (G : (curveE F).Point) (n : ℕ) [NeZero n] (M : Model (Fin n))
    (t g m : ℕ), M.printTime ≤ t → M.printSize ≤ g →
    ∀ (𝒜 : Set ((curveE F).Point → Fin n)) (𝒲 : Set ((curveE F).Point → M.Prog)),
      (∀ W ∈ 𝒲, (fun y => (M.run (W y) t).getD 0) ∈ 𝒜) →
      (∀ A ∈ 𝒜, (fun y => M.print (A y)) ∈ 𝒲) →
      ((¬ ∃ W ∈ 𝒲, m ≤ (Finset.univ.filter fun k : Fin n =>
          (∃ s, M.run (W ((k : ℕ) • G)) t = some s ∧ (s : ℕ) • G = (k : ℕ) • G) ∧
          M.size (W ((k : ℕ) • G)) ≤
            sInf {L | ∃ π, M.size π = L ∧
              ∃ s, M.run π t = some s ∧ (s : ℕ) • G = (k : ℕ) • G} + g).card) ↔
        (¬ ∃ A ∈ 𝒜, m ≤ (Finset.univ.filter fun k : Fin n =>
          ((A ((k : ℕ) • G) : ℕ) • G = (k : ℕ) • G)).card))

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · intro h F _ G n _ M t g m ht hg 𝒜 𝒲 h𝒲 h𝒜
    have key := h F G n M t g m ht hg 𝒜 𝒲 h𝒲 h𝒜
    simp only [MildlyHardKt, OneWay, count] at key
    simp only [not_exists, not_and, not_le]
    convert key using 5
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  · intro h F _ G n _ M t g m ht hg 𝒜 𝒲 h𝒲 h𝒜
    have key := h F G n M t g m ht hg 𝒜 𝒲 h𝒲 h𝒜
    simp only [not_exists, not_and, not_le] at key
    simp only [MildlyHardKt, OneWay, count]
    convert key using 5
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl

theorem formal_claim_holds : formal_claim :=
  fun _ _ G n _ M _ _ _ ht hg 𝒜 𝒲 h𝒲 h𝒜 =>
    algebraicKt_mildlyHard_iff_oneWay_E G n M ht hg 𝒜 𝒲 h𝒲 h𝒜

theorem paper_claim_holds : paper_claim := intended_correspondence.mp formal_claim_holds

end LiuPass.Semantics
