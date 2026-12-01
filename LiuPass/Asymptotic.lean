/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic
import LiuPass.Model
import LiuPass.CurveE

/-!
# LiuPass.Asymptotic

Asymptotic statement of a Liu–Pass-type equivalence (Y. Liu and R. Pass, *On one-way functions
and Kolmogorov complexity*, FOCS 2020) for the point-generation maps `φ_E,n(k) = [k]Gₙ` on
`E : y² = x³ + x² − 12`, indexed by a security parameter `n`.

* `Family`: seeds `Fin (N n)`, points `Pt n`, maps `φ n`, a step-bounded model `M n` and a time
  bound `t n` for `Kᵗ`.
* `PPTModel`: which randomized inverters / heuristics count as probabilistic polynomial time.
  Mathlib has no cost semantics for programs, so the model supplies this predicate.
* `Negligible`, `IsPoly`: real-valued notions.
* `StrongOWF`, `WeakOWF`: one-wayness of the family `φ` against the model's PPT inverters.
* `MildlyHardKt`: no PPT heuristic computes `Kᵗ_φ(φ s)` on samples `s` uniform with success
  probability `≥ 1 − 1/q(n)` for large `n`.

Mathlib does not yet contain the HILL construction (OWF ⇒ PRG), Yao's weak-to-strong
amplification, or a model of PPT ensembles. This file therefore formalizes the equivalence
*conditional on them*: the missing pieces are the named hypothesis structures
`KtHeuristicFromInverter` (Liu–Pass's inversion-based computation of `Kᵗ`),
`InverterFromKtHeuristic` (HILL PRG plus the `Kᵗ` distinguisher, i.e. PPT-closure of that
reduction) and `Amplification`, passed as arguments, never declared as axioms.
What is proved from them is the polynomial-loss bookkeeping and the composition, plus
`StrongOWF → WeakOWF`. See `LiuPass.AsymptoticVacuity` for how much the hypotheses carry.
-/

namespace LiuPass.Asymptotic

open Classical Filter LiuPass

/-- An indexed family of point-generation maps with a `Kᵗ` model at each level. -/
structure Family where
  N : ℕ → ℕ
  N_pos : ∀ n, 0 < N n
  Pt : ℕ → Type
  φ : ∀ n, Fin (N n) → Pt n
  M : ∀ n, Model (Fin (N n))
  t : ℕ → ℕ

/-- The family `φ_E,n(k) = [k]Gₙ` on `E(Fₙ)`. -/
noncomputable def ecFamily (F : ℕ → Type) [∀ n, Field (F n)] (G : ∀ n, (curveE (F n)).Point)
    (N : ℕ → ℕ) (N_pos : ∀ n, 0 < N n) (M : ∀ n, Model (Fin (N n))) (t : ℕ → ℕ) : Family where
  N := N
  N_pos := N_pos
  Pt := fun n => (curveE (F n)).Point
  φ := fun n => phiE (G n) (N n)
  M := M
  t := t

/-- A randomized inverter using `ρ n` random bits at level `n`. -/
structure Inverter (fam : Family) where
  ρ : ℕ → ℕ
  run : ∀ n, fam.Pt n → Fin (2 ^ ρ n) → Fin (fam.N n)

/-- A randomized heuristic for `Kᵗ` using `ρ n` random bits at level `n`. -/
structure Heuristic (fam : Family) where
  ρ : ℕ → ℕ
  run : ∀ n, fam.Pt n → Fin (2 ^ ρ n) → ℕ

/-- The adversary model: which inverters and heuristics are probabilistic polynomial time. -/
structure PPTModel (fam : Family) where
  invPPT : Inverter fam → Prop
  heurPPT : Heuristic fam → Prop

/-- Uniform probability of `P` on a finite type. -/
noncomputable def prob {α : Type} [Fintype α] (P : α → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / Fintype.card α

theorem prob_le_one {α : Type} [Fintype α] (P : α → Prop) : prob P ≤ 1 := by
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)

theorem prob_eq_one {α : Type} [Fintype α] (P : α → Prop) (x : α) (h : ∀ a, P a) :
    prob P = 1 := by
  have : Nonempty α := ⟨x⟩
  unfold prob
  rw [Finset.filter_true_of_mem (fun a _ => h a), Finset.card_univ]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Success probability of an inverter at level `n`. -/
noncomputable def invProb (fam : Family) (A : Inverter fam) (n : ℕ) : ℝ :=
  prob (α := Fin (fam.N n) × Fin (2 ^ A.ρ n))
    fun sr => fam.φ n (A.run n (fam.φ n sr.1) sr.2) = fam.φ n sr.1

/-- Success probability of a `Kᵗ` heuristic at level `n`. -/
noncomputable def ktProb (fam : Family) (H : Heuristic fam) (n : ℕ) : ℝ :=
  prob (α := Fin (fam.N n) × Fin (2 ^ H.ρ n))
    fun sr => H.run n (fam.φ n sr.1) sr.2 = Kt (fam.M n) (fam.φ n) (fam.t n) (fam.φ n sr.1)

/-- `ε` is negligible. -/
def Negligible (ε : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∀ᶠ n in atTop, |ε n| ≤ 1 / ((n : ℝ) + 1) ^ c

/-- `q` is a polynomially bounded function with `q ≥ 1`. -/
def IsPoly (q : ℕ → ℝ) : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ n, 1 ≤ q n ∧ q n ≤ C * ((n : ℝ) + 1) ^ c

/-- `φ` is a (strong) one-way function family against the model's PPT inverters. -/
def StrongOWF (fam : Family) (P : PPTModel fam) : Prop :=
  ∀ A, P.invPPT A → Negligible (invProb fam A)

/-- `φ` is a weak one-way function family. -/
def WeakOWF (fam : Family) (P : PPTModel fam) : Prop :=
  ∃ q, IsPoly q ∧ ∀ A, P.invPPT A → ∀ᶠ n in atTop, invProb fam A n ≤ 1 - 1 / q n

/-- `Kᵗ_φ` is mildly hard on average over samples `φ s`, `s` uniform. -/
def MildlyHardKt (fam : Family) (P : PPTModel fam) : Prop :=
  ∃ q, IsPoly q ∧ ∀ H, P.heurPPT H → ∀ᶠ n in atTop, ktProb fam H n ≤ 1 - 1 / q n

/-- Hypothesis (Liu–Pass, `Kᵗ`-hardness ⇒ OWF direction): every PPT inverter yields a PPT
`Kᵗ` heuristic whose failure probability is at most `loss n` times the inverter's. -/
structure KtHeuristicFromInverter (fam : Family) (P : PPTModel fam) where
  loss : ℕ → ℝ
  loss_poly : IsPoly loss
  reduce : ∀ A, P.invPPT A →
    ∃ H, P.heurPPT H ∧ ∀ n, 1 - ktProb fam H n ≤ loss n * (1 - invProb fam A n)

/-- Hypothesis (HILL OWF ⇒ PRG, the `Kᵗ` distinguisher, PPT-closure): every PPT `Kᵗ`
heuristic yields a PPT inverter whose failure probability is at most `loss n` times the
heuristic's. -/
structure InverterFromKtHeuristic (fam : Family) (P : PPTModel fam) where
  loss : ℕ → ℝ
  loss_poly : IsPoly loss
  reduce : ∀ H, P.heurPPT H →
    ∃ A, P.invPPT A ∧ ∀ n, 1 - invProb fam A n ≤ loss n * (1 - ktProb fam H n)

/-- Hypothesis (Yao weak-to-strong amplification): a weak OWF family yields a strong one. -/
structure Amplification (fam : Family) (P : PPTModel fam) where
  fam' : Family
  P' : PPTModel fam'
  amplify : WeakOWF fam P → StrongOWF fam' P'

theorem IsPoly.mul {p q : ℕ → ℝ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly fun n => p n * q n := by
  obtain ⟨c₁, C₁, h₁⟩ := hp
  obtain ⟨c₂, C₂, h₂⟩ := hq
  refine ⟨c₁ + c₂, C₁ * C₂, fun n => ⟨?_, ?_⟩⟩
  · show 1 ≤ p n * q n
    nlinarith [(h₁ n).1, (h₂ n).1]
  · have hp0 : 0 ≤ p n := by linarith [(h₁ n).1]
    have hq0 : 0 ≤ q n := by linarith [(h₂ n).1]
    calc p n * q n ≤ (C₁ * ((n : ℝ) + 1) ^ c₁) * (C₂ * ((n : ℝ) + 1) ^ c₂) :=
          mul_le_mul (h₁ n).2 (h₂ n).2 hq0 (hp0.trans (h₁ n).2)
      _ = C₁ * C₂ * ((n : ℝ) + 1) ^ (c₁ + c₂) := by ring

/-- Polynomial-loss transfer: if `b ≤ 1 − 1/q` and `1 − b ≤ p (1 − a)` then `a ≤ 1 − 1/(pq)`. -/
theorem transfer {a b p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hb : b ≤ 1 - 1 / q)
    (hred : 1 - b ≤ p * (1 - a)) : a ≤ 1 - 1 / (p * q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h1 : 1 / q ≤ p * (1 - a) := by linarith
  have h2 : 1 / (p * q) = (1 / q) / p := by rw [div_div, mul_comm q p]
  have h3 : (1 / q) / p ≤ 1 - a := by
    rw [div_le_iff₀ hp0]
    linarith [mul_comm p (1 - a)]
  linarith

/-- **Conditional Liu–Pass-type equivalence.** Given the two reductions, `φ` is a weak OWF
family iff `Kᵗ_φ` is mildly hard on average. -/
theorem weakOWF_iff_mildlyHardKt (fam : Family) (P : PPTModel fam)
    (R₁ : KtHeuristicFromInverter fam P) (R₂ : InverterFromKtHeuristic fam P) :
    WeakOWF fam P ↔ MildlyHardKt fam P := by
  constructor
  · rintro ⟨q, hq, hOW⟩
    refine ⟨fun n => R₂.loss n * q n, R₂.loss_poly.mul hq, fun H hH => ?_⟩
    obtain ⟨A, hA, hred⟩ := R₂.reduce H hH
    obtain ⟨c, C, hl⟩ := R₂.loss_poly
    obtain ⟨c', C', hq'⟩ := hq
    exact (hOW A hA).mono fun n hn => transfer (hl n).1 (hq' n).1 hn (hred n)
  · rintro ⟨q, hq, hK⟩
    refine ⟨fun n => R₁.loss n * q n, R₁.loss_poly.mul hq, fun A hA => ?_⟩
    obtain ⟨H, hH, hred⟩ := R₁.reduce A hA
    obtain ⟨c, C, hl⟩ := R₁.loss_poly
    obtain ⟨c', C', hq'⟩ := hq
    exact (hK H hH).mono fun n hn => transfer (hl n).1 (hq' n).1 hn (hred n)

/-- Strong one-wayness implies weak one-wayness (proved, no hypothesis). -/
theorem StrongOWF.weak {fam : Family} {P : PPTModel fam} (h : StrongOWF fam P) :
    WeakOWF fam P := by
  refine ⟨fun _ => 2, ⟨0, 2, fun n => ⟨by norm_num, by simp⟩⟩, fun A hA => ?_⟩
  filter_upwards [h A hA 1, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have h12 : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn1'
  have := le_abs_self (invProb fam A n)
  simp only [pow_one] at hn
  linarith

/-- With amplification: mild `Kᵗ_φ` hardness yields a strong OWF family. -/
theorem strongOWF_of_mildlyHardKt (fam : Family) (P : PPTModel fam)
    (R₁ : KtHeuristicFromInverter fam P) (R₂ : InverterFromKtHeuristic fam P)
    (Amp : Amplification fam P) (h : MildlyHardKt fam P) : StrongOWF Amp.fam' Amp.P' :=
  Amp.amplify ((weakOWF_iff_mildlyHardKt fam P R₁ R₂).mpr h)

/-- A strong OWF `φ` makes `Kᵗ_φ` mildly hard (needs only `R₂`). -/
theorem mildlyHardKt_of_strongOWF (fam : Family) (P : PPTModel fam)
    (R₂ : InverterFromKtHeuristic fam P) (h : StrongOWF fam P) : MildlyHardKt fam P := by
  obtain ⟨q, hq, hOW⟩ := h.weak
  refine ⟨fun n => R₂.loss n * q n, R₂.loss_poly.mul hq, fun H hH => ?_⟩
  obtain ⟨A, hA, hred⟩ := R₂.reduce H hH
  obtain ⟨c, C, hl⟩ := R₂.loss_poly
  obtain ⟨c', C', hq'⟩ := hq
  exact (hOW A hA).mono fun n hn => transfer (hl n).1 (hq' n).1 hn (hred n)

/-- **The statement for `E : y² = x³ + x² − 12`.** For base points `Gₙ ∈ E(Fₙ)` and
`φ_E,n(k) = [k]Gₙ`, conditional on the two named reductions, `φ_E` is a weak one-way
family iff `Kᵗ_{φ_E}` is mildly hard on average. -/
theorem ec_weakOWF_iff_mildlyHardKt (F : ℕ → Type) [∀ n, Field (F n)]
    (G : ∀ n, (curveE (F n)).Point) (N : ℕ → ℕ) (N_pos : ∀ n, 0 < N n)
    (M : ∀ n, Model (Fin (N n))) (t : ℕ → ℕ) (P : PPTModel (ecFamily F G N N_pos M t))
    (R₁ : KtHeuristicFromInverter _ P) (R₂ : InverterFromKtHeuristic _ P) :
    WeakOWF (ecFamily F G N N_pos M t) P ↔ MildlyHardKt (ecFamily F G N N_pos M t) P :=
  weakOWF_iff_mildlyHardKt _ P R₁ R₂

end LiuPass.Asymptotic
