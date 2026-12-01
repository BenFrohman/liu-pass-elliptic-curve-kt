/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import LiuPass.Equivalence
import LiuPass.CurveE

/-!
# A Liu–Pass-style equivalence for `E : y² = x³ + x² − 12`

For a base point `G ∈ E(F)` and the point-generation map `φ_E(k) = [k]G` on seeds
`k ∈ Fin n`, mild average-case hardness of the gap-`g` search problem for the algebraic
complexity `Kᵗ_{φ_E}` is equivalent to one-wayness of `φ_E`, against any pair of algorithm
classes closed under the two explicit reductions `toInverter` and `toSolver`.

This is a finite, non-asymptotic statement about explicit algorithm classes. It does not
assert that any one-way function exists, and it says nothing about `P` versus `NP`.
-/

namespace LiuPass

variable {F : Type} [Field F]

/-- **Main theorem.** Mild average-case hardness of gap-`Kᵗ_{φ_E}` search at threshold `m`
holds iff `φ_E : k ↦ [k]G` is one-way at threshold `m`, for algorithm classes closed under
the reductions. -/
theorem algebraicKt_mildlyHard_iff_oneWay_E (G : (curveE F).Point) (n : ℕ) [NeZero n]
    (M : Model (Fin n)) {t g m : ℕ} (ht : M.printTime ≤ t) (hg : M.printSize ≤ g)
    (𝒜 : Set ((curveE F).Point → Fin n)) (𝒲 : Set ((curveE F).Point → M.Prog))
    (h𝒲 : ∀ W ∈ 𝒲, toInverter M t W ∈ 𝒜) (h𝒜 : ∀ A ∈ 𝒜, toSolver M A ∈ 𝒲) :
    MildlyHardKt M (phiE G n) t g 𝒲 m ↔ OneWay (phiE G n) 𝒜 m :=
  (oneWay_iff_mildlyHardKt ht hg 𝒜 𝒲 h𝒲 h𝒜).symm

/-- Assuming the hardness hypothesis `hK` (an explicit argument, not an axiom), `φ_E` is
one-way. The proof term is the reduction `toInverter`. -/
theorem oneWay_E_of_mildlyHardKt (G : (curveE F).Point) (n : ℕ) [NeZero n]
    (M : Model (Fin n)) {t g m : ℕ} (ht : M.printTime ≤ t) (hg : M.printSize ≤ g)
    (𝒜 : Set ((curveE F).Point → Fin n)) (𝒲 : Set ((curveE F).Point → M.Prog))
    (h𝒜 : ∀ A ∈ 𝒜, toSolver M A ∈ 𝒲)
    (hK : MildlyHardKt M (phiE G n) t g 𝒲 m) : OneWay (phiE G n) 𝒜 m :=
  fun A hA => lt_of_le_of_lt
    (count_mono fun _ hs => gapSolves_of_inverts ht hg hs) (hK _ (h𝒜 A hA))

/-- Assuming one-wayness `hOW` of `φ_E`, gap-`Kᵗ_{φ_E}` search is mildly hard.
The proof term is the reduction `toSolver`. -/
theorem mildlyHardKt_E_of_oneWay (G : (curveE F).Point) (n : ℕ) [NeZero n]
    (M : Model (Fin n)) {t g m : ℕ}
    (𝒜 : Set ((curveE F).Point → Fin n)) (𝒲 : Set ((curveE F).Point → M.Prog))
    (h𝒲 : ∀ W ∈ 𝒲, toInverter M t W ∈ 𝒜)
    (hOW : OneWay (phiE G n) 𝒜 m) : MildlyHardKt M (phiE G n) t g 𝒲 m :=
  fun W hW => lt_of_le_of_lt
    (count_mono fun _ hs => inverts_of_gapSolves hs) (hOW _ (h𝒲 W hW))

/-- Points generated from seeds have low algebraic complexity: `Kᵗ_{φ_E}([k]G) ≤ |print k|`. -/
theorem Kt_phiE_le (G : (curveE F).Point) (n : ℕ) (M : Model (Fin n)) {t : ℕ}
    (ht : M.printTime ≤ t) (k : Fin n) : Kt M (phiE G n) t ((k : ℕ) • G) ≤ M.printSize :=
  Kt_image_le (φ := phiE G n) k ht

end LiuPass
