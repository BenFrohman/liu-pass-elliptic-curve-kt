/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import LiuPass.AlgebraicKt

/-!
# Non-vacuity checks for the Liu–Pass-style equivalence on `E(𝔽₇)`

* `valModel n`: a model with programs `Fin n`, `|π| = π.val`; the hypotheses
  `printTime ≤ t`, `printSize ≤ g` of the main theorem are satisfiable.
* `Kt_valModel_G₇`: `Kᵗ_{φ_E}(G₇) = 1`, so `Kᵗ` is not a constant.
* `closure_needed`: without the closure hypotheses the equivalence is false.
* `oneWay_const`, `mildlyHardKt_const`: an instance where all hypotheses hold and
  both sides are true; `not_oneWay_univ`: an instance where both sides are false.
-/

namespace LiuPass.Vacuity

open LiuPass Classical

/-- Programs are seeds `Fin n`, the size of a program is its value, programs halt at once. -/
def valModel (n : ℕ) : Model (Fin n) where
  Prog := Fin n
  size := Fin.val
  run := fun s _ => some s
  print := id
  printTime := 0
  printSize := n
  run_print := fun _ _ _ => rfl
  size_print := fun s => s.2.le

/-- The points of `E(𝔽₇)`. -/
abbrev P₇ : Type := (curveE (ZMod 7)).Point

theorem Kt_valModel_G₇ : Kt (valModel 2) (phiE G₇ 2) 0 G₇ = 1 := by
  apply le_antisymm
  · have h : Describes (valModel 2) (phiE G₇ 2) 0 G₇ (1 : Fin 2) :=
      ⟨1, rfl, by simp [phiE]⟩
    exact Kt_le_size h
  · unfold Kt
    refine le_csInf ⟨1, ?_⟩ ?_
    · exact ⟨(1 : Fin 2), rfl, (1 : Fin 2), rfl, by simp [phiE]⟩
    rintro k ⟨π, rfl, s, hs, hφ⟩
    have hπ : π = s := Option.some_injective _ hs
    subst hπ
    change 1 ≤ π.val
    rcases Nat.eq_zero_or_pos π.val with h0 | h0
    · exfalso
      apply G₇_ne_zero
      rw [← hφ]
      simp [phiE, h0]
    · exact h0

theorem one_le_count_inverts_const {Y : Type} (f : Fin 2 → Y) (s₀ : Fin 2) :
    1 ≤ count (Inverts f fun _ => s₀) := by
  unfold count
  exact Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- The closure hypotheses carry real content: dropping them makes the equivalence false. -/
theorem closure_needed :
    ¬ ∀ (𝒜 : Set (P₇ → Fin 2)) (𝒲 : Set (P₇ → (valModel 2).Prog)),
      (OneWay (phiE G₇ 2) 𝒜 1 ↔ MildlyHardKt (valModel 2) (phiE G₇ 2) 0 2 𝒲 1) := by
  intro h
  have hK : MildlyHardKt (valModel 2) (phiE G₇ 2) 0 2 ∅ 1 := fun _ hW => hW.elim
  have hOW := (h Set.univ ∅).mpr hK
  exact absurd (hOW (fun _ => 0) trivial) (not_lt.mpr (one_le_count_inverts_const _ 0))

/-- Both sides are false for the class of all functions. -/
theorem not_oneWay_univ : ¬ OneWay (phiE G₇ 2) Set.univ 1 :=
  fun h => absurd (h (fun _ => 0) trivial) (not_lt.mpr (one_le_count_inverts_const _ 0))

/-- Constant inverters. -/
def constInv : Set (P₇ → Fin 2) := {A | ∃ s₀, A = fun _ => s₀}

/-- Constant solvers. -/
def constSolv : Set (P₇ → (valModel 2).Prog) := {W | ∃ π, W = fun _ => π}

theorem constSolv_closed : ∀ W ∈ constSolv, toInverter (valModel 2) 0 W ∈ constInv := by
  rintro W ⟨π, rfl⟩
  exact ⟨π, rfl⟩

theorem constInv_closed : ∀ A ∈ constInv, toSolver (valModel 2) A ∈ constSolv := by
  rintro A ⟨s, rfl⟩
  exact ⟨s, rfl⟩

/-- `φ_E` on `E(𝔽₇)` with `G₇ = (6,3)` is one-way against constant inverters at threshold 2. -/
theorem oneWay_const : OneWay (phiE G₇ 2) constInv 2 := by
  rintro A ⟨s₀, rfl⟩
  have : count (Inverts (phiE G₇ 2) fun _ => s₀) ≤ 1 := by
    unfold count
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Inverts] at ha hb
    exact (phiE_G₇_two_injective ha).symm.trans (phiE_G₇_two_injective hb)
  exact Nat.lt_of_le_of_lt this one_lt_two

/-- All hypotheses of the main theorem hold here, and it transfers `oneWay_const`. -/
theorem mildlyHardKt_const : MildlyHardKt (valModel 2) (phiE G₇ 2) 0 2 constSolv 2 :=
  (algebraicKt_mildlyHard_iff_oneWay_E G₇ 2 (valModel 2) (le_refl 0) (le_refl 2)
    constInv constSolv constSolv_closed constInv_closed).mpr oneWay_const

end LiuPass.Vacuity
