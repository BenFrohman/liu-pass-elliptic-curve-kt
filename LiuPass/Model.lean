/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.Nat.Lattice

/-!
# A step-bounded computational model and the algebraic complexity `Kᵗ_φ`

A `Model S` is a deterministic, step-bounded machine model whose programs output *seeds*
in `S`: `run π t = some s` means program `π` halts within `t` steps with output `s`.
The model is required to contain a "print" program for every seed, of bounded size and
running time; this is the analogue of the program `print x` in Kolmogorov complexity.

For a point-generation map `φ : S → Y`, the algebraic time-bounded complexity of `y : Y` is
`Kᵗ_φ(y) = min { |π| : π halts within t steps with a seed s such that φ s = y }`,
i.e. the length of the shortest `t`-time description of `y` *through a seed of `φ`*.
-/

namespace LiuPass

/-- A deterministic step-bounded computational model whose programs output seeds in `S`. -/
structure Model (S : Type) where
  /-- Programs. -/
  Prog : Type
  /-- Description length `|π|`. -/
  size : Prog → ℕ
  /-- `run π t = some s`: `π` halts within `t` steps and outputs `s`. -/
  run : Prog → ℕ → Option S
  /-- The program that prints a given seed. -/
  print : S → Prog
  /-- Running-time bound of the print programs. -/
  printTime : ℕ
  /-- Size bound of the print programs (the seed description length). -/
  printSize : ℕ
  run_print : ∀ s t, printTime ≤ t → run (print s) t = some s
  size_print : ∀ s, size (print s) ≤ printSize

variable {S Y : Type} (M : Model S) (φ : S → Y)

/-- `π` is a `t`-time description of `y` through `φ`. -/
def Describes (t : ℕ) (y : Y) (π : M.Prog) : Prop :=
  ∃ s, M.run π t = some s ∧ φ s = y

/-- The algebraic time-bounded complexity `Kᵗ_φ(y)` relative to the model `M`. -/
noncomputable def Kt (t : ℕ) (y : Y) : ℕ :=
  sInf {k | ∃ π, M.size π = k ∧ Describes M φ t y π}

variable {M φ}

theorem Kt_le_size {t : ℕ} {y : Y} {π : M.Prog} (h : Describes M φ t y π) :
    Kt M φ t y ≤ M.size π :=
  Nat.sInf_le ⟨π, rfl, h⟩

theorem describes_print (s : S) {t : ℕ} (ht : M.printTime ≤ t) :
    Describes M φ t (φ s) (M.print s) :=
  ⟨s, M.run_print s t ht, rfl⟩

/-- Every point in the image of `φ` has `Kᵗ_φ` at most the seed description length. -/
theorem Kt_image_le (s : S) {t : ℕ} (ht : M.printTime ≤ t) :
    Kt M φ t (φ s) ≤ M.printSize :=
  (Kt_le_size (describes_print s ht)).trans (M.size_print s)

/-- The infimum defining `Kᵗ_φ(y)` is attained whenever `y` has a `t`-time description. -/
theorem Kt_attained {t : ℕ} {y : Y} (h : ∃ π, Describes M φ t y π) :
    ∃ π, Describes M φ t y π ∧ M.size π = Kt M φ t y := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨π', hsize, hd⟩ := Nat.sInf_mem (s := {k | ∃ π, M.size π = k ∧ Describes M φ t y π})
    ⟨_, π, rfl, hπ⟩
  exact ⟨π', hd, hsize⟩

end LiuPass
