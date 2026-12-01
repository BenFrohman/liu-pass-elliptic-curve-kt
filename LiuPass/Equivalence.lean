/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.Fintype.Card
import LiuPass.Model

/-!
# One-wayness versus mild average-case hardness of gap-`Kᵗ_φ` search

Finite, concrete (non-asymptotic) analogue of the Liu–Pass equivalence. Seeds `s` are drawn
uniformly from a finite type `S`; success probabilities are counted as numbers of seeds.

* `OneWay φ 𝒜 m`: no inverter `A ∈ 𝒜` inverts `φ` on `m` or more seeds.
* `MildlyHardKt M φ t g 𝒲 m`: no algorithm `W ∈ 𝒲` solves the additive-gap search problem
  for `Kᵗ_φ` (output a `t`-time description of `φ s` of size at most `Kᵗ_φ(φ s) + g`)
  on `m` or more seeds.

The algorithm classes `𝒜`, `𝒲` are arbitrary sets of functions; the efficiency of the two
reductions is the explicit hypothesis that each class is closed under the reduction into the
other (`toInverter`, `toSolver`). These closure hypotheses are not consequences of the
conclusion, see `LiuPass.Vacuity.closure_needed`.
-/

namespace LiuPass

open Classical

variable {S Y : Type} [Fintype S] (M : Model S) (φ : S → Y)

/-- Number of seeds satisfying `P` (uniform counting measure on `S`). -/
noncomputable def count (P : S → Prop) : ℕ :=
  (Finset.univ.filter P).card

theorem count_mono {P Q : S → Prop} (h : ∀ s, P s → Q s) : count P ≤ count Q := by
  unfold count
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact h s hs

/-- `A` inverts `φ` at the seed `s`. -/
def Inverts (A : Y → S) (s : S) : Prop :=
  φ (A (φ s)) = φ s

/-- `W` solves the gap-`g` search problem for `Kᵗ_φ` at the sample `φ s`. -/
def GapSolves (t g : ℕ) (W : Y → M.Prog) (s : S) : Prop :=
  Describes M φ t (φ s) (W (φ s)) ∧ M.size (W (φ s)) ≤ Kt M φ t (φ s) + g

/-- `φ` is one-way against `𝒜` at success threshold `m`. -/
def OneWay (𝒜 : Set (Y → S)) (m : ℕ) : Prop :=
  ∀ A ∈ 𝒜, count (Inverts φ A) < m

/-- Gap-`Kᵗ_φ` search is mildly hard on average against `𝒲` at success threshold `m`. -/
def MildlyHardKt (t g : ℕ) (𝒲 : Set (Y → M.Prog)) (m : ℕ) : Prop :=
  ∀ W ∈ 𝒲, count (GapSolves M φ t g W) < m

/-- Reduction 1: run the found description for `t` steps. -/
def toInverter [Inhabited S] (t : ℕ) (W : Y → M.Prog) : Y → S :=
  fun y => (M.run (W y) t).getD default

/-- Reduction 2: print the inverted seed. -/
def toSolver (A : Y → S) : Y → M.Prog :=
  fun y => M.print (A y)

variable {M φ}

omit [Fintype S] in
theorem inverts_of_gapSolves [Inhabited S] {t g : ℕ} {W : Y → M.Prog} {s : S}
    (h : GapSolves M φ t g W s) : Inverts φ (toInverter M t W) s := by
  obtain ⟨⟨s', hrun, hs'⟩, -⟩ := h
  simp only [Inverts, toInverter, hrun, Option.getD_some, hs']

omit [Fintype S] in
theorem gapSolves_of_inverts {t g : ℕ} {A : Y → S} {s : S} (ht : M.printTime ≤ t)
    (hg : M.printSize ≤ g) (h : Inverts φ A s) : GapSolves M φ t g (toSolver M A) s :=
  ⟨⟨A (φ s), M.run_print _ t ht, h⟩,
    (M.size_print _).trans (hg.trans (Nat.le_add_left _ _))⟩

/-- **Equivalence.** Under closure of the algorithm classes under the two reductions,
`φ` is one-way at threshold `m` iff gap-`Kᵗ_φ` search is mildly hard at threshold `m`. -/
theorem oneWay_iff_mildlyHardKt [Inhabited S] {t g m : ℕ} (ht : M.printTime ≤ t)
    (hg : M.printSize ≤ g) (𝒜 : Set (Y → S)) (𝒲 : Set (Y → M.Prog))
    (h𝒲 : ∀ W ∈ 𝒲, toInverter M t W ∈ 𝒜) (h𝒜 : ∀ A ∈ 𝒜, toSolver M A ∈ 𝒲) :
    OneWay φ 𝒜 m ↔ MildlyHardKt M φ t g 𝒲 m := by
  constructor
  · intro hOW W hW
    exact lt_of_le_of_lt (count_mono fun s hs => inverts_of_gapSolves hs) (hOW _ (h𝒲 W hW))
  · intro hK A hA
    exact lt_of_le_of_lt (count_mono fun s hs => gapSolves_of_inverts ht hg hs) (hK _ (h𝒜 A hA))

/-- Constructive reduction: a gap-`Kᵗ_φ` solver succeeding on `m` seeds yields the explicit
inverter `toInverter M t W ∈ 𝒜` succeeding on at least `m` seeds. -/
theorem inverter_of_solver [Inhabited S] {t g m : ℕ} {𝒜 : Set (Y → S)} {W : Y → M.Prog}
    (h𝒲 : toInverter M t W ∈ 𝒜) (hW : m ≤ count (GapSolves M φ t g W)) :
    toInverter M t W ∈ 𝒜 ∧ m ≤ count (Inverts φ (toInverter M t W)) :=
  ⟨h𝒲, hW.trans (count_mono fun _ hs => inverts_of_gapSolves hs)⟩

/-- Constructive reduction: an inverter succeeding on `m` seeds yields the explicit
gap-`Kᵗ_φ` solver `toSolver M A ∈ 𝒲` succeeding on at least `m` seeds. -/
theorem solver_of_inverter {t g m : ℕ} {𝒲 : Set (Y → M.Prog)} {A : Y → S}
    (ht : M.printTime ≤ t) (hg : M.printSize ≤ g) (h𝒜 : toSolver M A ∈ 𝒲)
    (hA : m ≤ count (Inverts φ A)) :
    toSolver M A ∈ 𝒲 ∧ m ≤ count (GapSolves M φ t g (toSolver M A)) :=
  ⟨h𝒜, hA.trans (count_mono fun _ hs => gapSolves_of_inverts ht hg hs)⟩

end LiuPass
