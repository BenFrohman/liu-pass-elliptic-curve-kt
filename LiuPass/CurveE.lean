/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Group
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# The curve `E : y² = x³ + x² − 12` and the point-generation map `φ_E`

`E` is the Weierstrass curve with `a₁ = a₃ = a₄ = 0`, `a₂ = 1`, `a₆ = −12` (the curve of
`RankZeroDescent.lean`), with discriminant `Δ = −61440 = −2¹²·3·5`.
Over a field `F`, `E(F)` carries Mathlib's group law `WeierstrassCurve.Affine.Point`.

The point-generation map from seeds `k ∈ Fin n` is `φ_E(k) = [k]G` for a base point `G`.
-/

namespace LiuPass

open WeierstrassCurve WeierstrassCurve.Affine

/-- `E : y² = x³ + x² − 12` over a commutative ring `R`. -/
def curveE (R : Type) [CommRing R] : WeierstrassCurve.Affine R :=
  { a₁ := 0, a₂ := 1, a₃ := 0, a₄ := 0, a₆ := -12 }

theorem curveE_Δ (R : Type) [CommRing R] : (curveE R).Δ = -61440 := by
  simp only [curveE, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem curveE_equation_iff {R : Type} [CommRing R] (x y : R) :
    (curveE R).Equation x y ↔ y ^ 2 = x ^ 3 + x ^ 2 - 12 := by
  rw [Affine.equation_iff]
  simp only [curveE]
  constructor <;> intro h <;> linear_combination h

/-- The point-generation map `φ_E : Fin n → E(F)`, `k ↦ [k]G`. -/
noncomputable def phiE {F : Type} [Field F] (G : (curveE F).Point) (n : ℕ) :
    Fin n → (curveE F).Point :=
  fun k => (k : ℕ) • G

/-- `φ_E` uses the group law: `φ_E(a) + φ_E(b) = [a + b]G`. -/
theorem phiE_add {F : Type} [Field F] (G : (curveE F).Point) {n : ℕ} (a b : Fin n) :
    phiE G n a + phiE G n b = ((a : ℕ) + b) • G := by
  simp only [phiE, add_nsmul]

/-- `φ_E` is injective on seeds below the order of `G`. -/
theorem phiE_injective {F : Type} [Field F] (G : (curveE F).Point) {n : ℕ}
    (hn : n ≤ addOrderOf G) : Function.Injective (phiE G n) := by
  intro a b h
  exact Fin.ext (nsmul_injOn_Iio_addOrderOf (lt_of_lt_of_le a.2 hn) (lt_of_lt_of_le b.2 hn) h)

/-! ### A concrete base point on `E(𝔽₇)` -/

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem G₇_nonsingular : (curveE (ZMod 7)).Nonsingular 6 3 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp only [curveE]
  decide

/-- The point `G₇ = (6, 3) ∈ E(𝔽₇)`: `3² = 9 ≡ 2 ≡ 6³ + 6² − 12 (mod 7)`. -/
def G₇ : (curveE (ZMod 7)).Point := .some G₇_nonsingular

theorem G₇_ne_zero : G₇ ≠ 0 := by
  intro h
  cases h

theorem phiE_G₇_two_injective : Function.Injective (phiE G₇ 2) := by
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso; apply G₇_ne_zero
    simpa [phiE] using h.symm
  · exfalso; apply G₇_ne_zero
    simpa [phiE] using h
  · rfl

end LiuPass
