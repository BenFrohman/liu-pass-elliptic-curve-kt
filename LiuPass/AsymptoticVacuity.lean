/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import LiuPass.Asymptotic
import LiuPass.Vacuity

/-!
# LiuPass.AsymptoticVacuity

How much the hypotheses of `LiuPass.Asymptotic.weakOWF_iff_mildlyHardKt` carry.

**Plainly: almost all of it.** Up to a polynomial loss, `InverterFromKtHeuristic` is the
contrapositive of `WeakOWF → MildlyHardKt` and `KtHeuristicFromInverter` is the contrapositive
of `MildlyHardKt → WeakOWF`. These are exactly the parts of Liu–Pass that need HILL, Yao
amplification and PPT-closure, none of which is in Mathlib. What the kernel checks is
the polynomial-loss bookkeeping (`transfer`, `IsPoly.mul`), the composition, and the
unconditional `StrongOWF.weak`.

What is checked here, for every family (and concretely for `φ_E` on `E(𝔽₇)`):
* `R₁_all`, `R₂_all`: both hypotheses can hold together (all adversaries PPT).
  There both sides are false (`not_weakOWF_all`, `not_mildlyHardKt_all`).
* `R₁_none`, `R₂_none`, `weakOWF_none`, `mildlyHardKt_none`: both hypotheses hold and both sides
  are true (no adversary PPT).
* `equivalence_fails_without_hypotheses`: in the model where every inverter but no heuristic
  is PPT, the equivalence is false, so it cannot be proved without `R₁`/`R₂`.
-/

namespace LiuPass.Asymptotic

open Classical Filter LiuPass

variable (fam : Family)

/-- The inverter that returns a preimage when one exists. -/
noncomputable def exactInverter : Inverter fam where
  ρ := fun _ => 0
  run := fun n y _ => if h : ∃ s, fam.φ n s = y then h.choose else ⟨0, fam.N_pos n⟩

/-- The heuristic that outputs `Kᵗ` itself. -/
noncomputable def exactHeuristic : Heuristic fam where
  ρ := fun _ => 0
  run := fun n y _ => Kt (fam.M n) (fam.φ n) (fam.t n) y

theorem invProb_le_one (A : Inverter fam) (n : ℕ) : invProb fam A n ≤ 1 := prob_le_one _

theorem ktProb_le_one (H : Heuristic fam) (n : ℕ) : ktProb fam H n ≤ 1 := prob_le_one _

theorem invProb_exact (n : ℕ) : invProb fam (exactInverter fam) n = 1 := by
  refine prob_eq_one _ (⟨0, fam.N_pos n⟩, ⟨0, by simp [exactInverter]⟩) fun sr => ?_
  have h : ∃ s, fam.φ n s = fam.φ n sr.1 := ⟨sr.1, rfl⟩
  simp only [exactInverter, dif_pos h]
  exact h.choose_spec

theorem ktProb_exact (n : ℕ) : ktProb fam (exactHeuristic fam) n = 1 :=
  prob_eq_one _ (⟨0, fam.N_pos n⟩, ⟨0, by simp [exactHeuristic]⟩) fun _ => rfl

theorem isPoly_one : IsPoly fun _ => 1 := ⟨0, 1, fun _ => ⟨le_rfl, by simp⟩⟩

/-- Every adversary is PPT. -/
def allPPT : PPTModel fam := ⟨fun _ => True, fun _ => True⟩

/-- No adversary is PPT. -/
def noPPT : PPTModel fam := ⟨fun _ => False, fun _ => False⟩

/-- Every inverter, but no heuristic, is PPT. -/
def invOnlyPPT : PPTModel fam := ⟨fun _ => True, fun _ => False⟩

noncomputable def R₁_all : KtHeuristicFromInverter fam (allPPT fam) where
  loss := fun _ => 1
  loss_poly := isPoly_one
  reduce := fun A _ => ⟨exactHeuristic fam, trivial, fun n => by
    rw [ktProb_exact]; beta_reduce; linarith [invProb_le_one fam A n]⟩

noncomputable def R₂_all : InverterFromKtHeuristic fam (allPPT fam) where
  loss := fun _ => 1
  loss_poly := isPoly_one
  reduce := fun H _ => ⟨exactInverter fam, trivial, fun n => by
    rw [invProb_exact]; beta_reduce; linarith [ktProb_le_one fam H n]⟩

def R₁_none : KtHeuristicFromInverter fam (noPPT fam) :=
  ⟨fun _ => 1, isPoly_one, fun _ h => h.elim⟩

def R₂_none : InverterFromKtHeuristic fam (noPPT fam) :=
  ⟨fun _ => 1, isPoly_one, fun _ h => h.elim⟩

theorem not_weakOWF_of_exact (P : PPTModel fam) (hA : P.invPPT (exactInverter fam)) :
    ¬ WeakOWF fam P := by
  rintro ⟨q, ⟨c, C, hq⟩, h⟩
  obtain ⟨n, hn⟩ := (h _ hA).exists
  rw [invProb_exact] at hn
  have : 0 < 1 / q n := by have := (hq n).1; positivity
  linarith

theorem not_mildlyHardKt_of_exact (P : PPTModel fam) (hH : P.heurPPT (exactHeuristic fam)) :
    ¬ MildlyHardKt fam P := by
  rintro ⟨q, ⟨c, C, hq⟩, h⟩
  obtain ⟨n, hn⟩ := (h _ hH).exists
  rw [ktProb_exact] at hn
  have : 0 < 1 / q n := by have := (hq n).1; positivity
  linarith

theorem not_weakOWF_all : ¬ WeakOWF fam (allPPT fam) := not_weakOWF_of_exact fam _ trivial

theorem not_mildlyHardKt_all : ¬ MildlyHardKt fam (allPPT fam) :=
  not_mildlyHardKt_of_exact fam _ trivial

theorem weakOWF_none : WeakOWF fam (noPPT fam) := ⟨_, isPoly_one, fun _ h => h.elim⟩

theorem mildlyHardKt_none : MildlyHardKt fam (noPPT fam) := ⟨_, isPoly_one, fun _ h => h.elim⟩

/-- Without the reduction hypotheses the equivalence is false. -/
theorem equivalence_fails_without_hypotheses :
    ¬ (WeakOWF fam (invOnlyPPT fam) ↔ MildlyHardKt fam (invOnlyPPT fam)) := fun h =>
  not_weakOWF_of_exact fam _ trivial (h.mpr ⟨_, isPoly_one, fun _ hH => hH.elim⟩)

/-- The concrete family `φ_E(k) = [k]G₇` on `E(𝔽₇)`, two seeds, at every level. -/
noncomputable def ec7Family : Family :=
  ecFamily (fun _ => ZMod 7) (fun _ => G₇) (fun _ => 2) (fun _ => two_pos)
    (fun _ => Vacuity.valModel 2) (fun _ => 0)

theorem ec7_equivalence_fails_without_hypotheses :
    ¬ (WeakOWF ec7Family (invOnlyPPT ec7Family) ↔ MildlyHardKt ec7Family (invOnlyPPT ec7Family)) :=
  equivalence_fails_without_hypotheses ec7Family

theorem ec7_hypotheses_hold_both_false :
    Nonempty (KtHeuristicFromInverter ec7Family (allPPT ec7Family)) ∧
    Nonempty (InverterFromKtHeuristic ec7Family (allPPT ec7Family)) ∧
    ¬ WeakOWF ec7Family (allPPT ec7Family) ∧ ¬ MildlyHardKt ec7Family (allPPT ec7Family) :=
  ⟨⟨R₁_all _⟩, ⟨R₂_all _⟩, not_weakOWF_all _, not_mildlyHardKt_all _⟩

theorem ec7_hypotheses_hold_both_true :
    Nonempty (KtHeuristicFromInverter ec7Family (noPPT ec7Family)) ∧
    Nonempty (InverterFromKtHeuristic ec7Family (noPPT ec7Family)) ∧
    WeakOWF ec7Family (noPPT ec7Family) ∧ MildlyHardKt ec7Family (noPPT ec7Family) :=
  ⟨⟨R₁_none _⟩, ⟨R₂_none _⟩, weakOWF_none _, mildlyHardKt_none _⟩

end LiuPass.Asymptotic
