/-
Copyright (c) 2026 Benjamin Stanley Frohman. Released under Apache 2.0 license.
Authors: Benjamin Stanley Frohman
-/

import LiuPass.AlgebraicKt
import LiuPass.Asymptotic

/-!
# LiuPass.Semantics

The semantics lock between the paper and the Lean development.

Paper (Zenodo record 25296383, version 1.1.2):

* `paper/Frohman-LiuPass-algebraic-Kt-formalization.tex`, sha256
  `b6182bc3840189a870f14e54ed4e17a2ad2008f7d19df48a7f5c9e8729d1bfd9`;
* `paper/Frohman-LiuPass-algebraic-Kt-formalization.pdf`, sha256
  `42f81b924f74c0127acc40334477bcfc7dff0f8dd6070b15fc732b9a1f9d7358`.

`paper_claim` transcribes Theorem 1 (Section 2) and Theorem 3 (Section 3) of the paper, with
every hypothesis explicit, using its own definitions in `LiuPass.Semantics.Paper`, written
from the paper's prose definitions (Section 2, paragraphs "A `Model` S …", "On the Weierstrass
curve …", "One-wayness and mild hardness …"; Section 3, paragraph "`LiuPass/Asymptotic.lean`
indexes families …" and Definition 2). It never mentions `formal_claim`.
`intended_correspondence` translates the two by proofs (negation pushing, `∀ᶠ` versus
`∃ n₀`, conversion between hypothesis structures and existential hypotheses), not `Iff.rfl`.

Shared primitives, used by name in the paper: the data types `Model` (Section 2, "A `Model`
S (`LiuPass/Model.lean`, lines 25–39)"), and `Asymptotic.Family`, `Asymptotic.ecFamily`,
`Asymptotic.Inverter`, `Asymptotic.Heuristic`, `Asymptotic.PPTModel` (Section 3).

Excluded, because the paper excludes them (Section 1, "Credit and scope"): "Nothing in the
Lean development, and nothing in this note, asserts that a one-way function exists, or that
P ≠ NP, or that P = NP." and "Ш(E/ℚ)[2] is not defined or proved in that work, and is not used
or proved here." `paper_claim` contains no existence statement for one-way functions, no
statement about P and NP, and no statement about Ш.

Reading of the paper's words where the prose is not formal (recorded for the author):

* "`n ≥ 1`" is `[NeZero n]`;
* `toInverter` "runs a found description for `t` steps": when the run does not halt, the
  inverter outputs the default seed;
* Definition 2, "failure probability is at most `loss(n)` times": `loss` is a polynomially
  bounded function (`IsPoly`), as at the cited lines 130–143;
* `WeakOWF`, `MildlyHardKt` (Section 3) are read as: there is a polynomially bounded `q ≥ 1`
  such that every PPT inverter (heuristic) succeeds with probability at most `1 − 1/q(n)` for
  all `n ≥ n₀`.

**Approved** by Benjamin Stanley Frohman (chat 2026-12-02 03:15 CT: "Yes approve for your entire
plan"); `truth-gate.lock.json` has `"approved": true`. Paper version 1.1.2.
-/

namespace LiuPass.Semantics

open Classical

namespace Paper

/-- Section 2: "the Weierstrass curve `E : y² = x³ + x² − 12`". -/
def E (R : Type) [CommRing R] : WeierstrassCurve.Affine R :=
  { a₁ := 0, a₂ := 1, a₃ := 0, a₄ := 0, a₆ := -12 }

/-- Section 2: "the point-generation map on seeds `k ∈ {0, …, n−1}` is `φ_E(k) = [k]G`". -/
noncomputable def phi {F : Type} [Field F] (G : (Paper.E F).Point) (n : ℕ) :
    Fin n → (Paper.E F).Point :=
  fun k => (k : ℕ) • G

/-- Section 2: "`Kᵗ_φ(y) = min {|π| : π halts within t steps with a seed s such that
φ(s) = y}`". -/
noncomputable def Kt {S Y : Type} (M : Model S) (φ : S → Y) (t : ℕ) (y : Y) : ℕ :=
  sInf {L | ∃ π, M.size π = L ∧ ∃ s, M.run π t = some s ∧ φ s = y}

/-- Number of seeds with property `P` ("on `m` or more seeds"). -/
noncomputable def seeds {S : Type} [Fintype S] (P : S → Prop) : ℕ :=
  (Finset.univ.filter P).card

/-- Section 2: "no inverter `A ∈ 𝒜` inverts `φ` on `m` or more seeds". -/
def OneWay {S Y : Type} [Fintype S] (φ : S → Y) (𝒜 : Set (Y → S)) (m : ℕ) : Prop :=
  ¬ ∃ A ∈ 𝒜, m ≤ seeds (fun s => φ (A (φ s)) = φ s)

/-- Section 2: "no algorithm `W ∈ 𝒲` solves the additive-gap search problem for `Kᵗ_φ`
(output a `t`-time description of `φ(s)` of size at most `Kᵗ_φ(φ(s)) + g`) on `m` or more
seeds". -/
def GapHard {S Y : Type} [Fintype S] (M : Model S) (φ : S → Y) (t g : ℕ)
    (𝒲 : Set (Y → M.Prog)) (m : ℕ) : Prop :=
  ¬ ∃ W ∈ 𝒲, m ≤ seeds (fun s =>
    (∃ s', M.run (W (φ s)) t = some s' ∧ φ s' = φ s) ∧
      M.size (W (φ s)) ≤ Paper.Kt M φ t (φ s) + g)

/-- Section 2: "`toInverter` runs a found description for `t` steps". -/
def runFor {S Y : Type} [Inhabited S] (M : Model S) (t : ℕ) (W : Y → M.Prog) : Y → S :=
  fun y => (M.run (W y) t).getD default

/-- Section 2: "`toSolver` prints an inverted seed". -/
def printOut {S Y : Type} (M : Model S) (A : Y → S) : Y → M.Prog :=
  fun y => M.print (A y)

/-- Uniform probability on a finite type (Section 3: "`s` uniform (and the heuristic's random
bits)"). -/
noncomputable def unif {α : Type} [Fintype α] (P : α → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / Fintype.card α

/-- Section 3: "`IsPoly` as real-valued propositions": `q ≥ 1` and polynomially bounded. -/
def IsPoly (q : ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ q n) ∧ ∃ c : ℕ, ∃ C : ℝ, ∀ n, q n ≤ C * ((n : ℝ) + 1) ^ c

section Family

variable (F : ℕ → Type) [∀ n, Field (F n)] (G : ∀ n, (Paper.E (F n)).Point) (N : ℕ → ℕ)
  (N_pos : ∀ n, 0 < N n) (M : ∀ n, Model (Fin (N n))) (t : ℕ → ℕ)

/-- Success probability of a randomized inverter at level `n`: `φ_{E,n}(A(φ_{E,n}(s), r)) =
φ_{E,n}(s)` for `s` and the random bits `r` uniform. -/
noncomputable def invSucc (A : Asymptotic.Inverter (Asymptotic.ecFamily F G N N_pos M t))
    (n : ℕ) : ℝ :=
  unif (α := Fin (N n) × Fin (2 ^ A.ρ n)) fun sr =>
    phi (G n) (N n) (A.run n (phi (G n) (N n) sr.1) sr.2) = phi (G n) (N n) sr.1

/-- Section 3: "`Kᵗ` measured on samples `φ_n(s)` for `s` uniform (and the heuristic's random
bits), at the family's fixed time bound `t(n)`". -/
noncomputable def ktSucc (H : Asymptotic.Heuristic (Asymptotic.ecFamily F G N N_pos M t))
    (n : ℕ) : ℝ :=
  unif (α := Fin (N n) × Fin (2 ^ H.ρ n)) fun sr =>
    H.run n (phi (G n) (N n) sr.1) sr.2 = Paper.Kt (M n) (phi (G n) (N n)) (t n)
      (phi (G n) (N n) sr.1)

/-- Section 3, `WeakOWF`, against the PPT inverters of `P`. -/
def WeakOWF (P : Asymptotic.PPTModel (Asymptotic.ecFamily F G N N_pos M t)) : Prop :=
  ∃ q : ℕ → ℝ, IsPoly q ∧ ∀ A, P.invPPT A →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, invSucc F G N N_pos M t A n ≤ 1 - 1 / q n

/-- Section 3, `MildlyHardKt`, against the PPT heuristics of `P`. -/
def MildlyHard (P : Asymptotic.PPTModel (Asymptotic.ecFamily F G N N_pos M t)) : Prop :=
  ∃ q : ℕ → ℝ, IsPoly q ∧ ∀ H, P.heurPPT H →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ktSucc F G N N_pos M t H n ≤ 1 - 1 / q n

/-- Definition 2, `KtHeuristicFromInverter`: "every PPT inverter yields a PPT `Kᵗ` heuristic
whose failure probability is at most `loss(n)` times the inverter's". -/
def HeuristicFromInverter (P : Asymptotic.PPTModel (Asymptotic.ecFamily F G N N_pos M t)) :
    Prop :=
  ∃ loss : ℕ → ℝ, IsPoly loss ∧ ∀ A, P.invPPT A → ∃ H, P.heurPPT H ∧
    ∀ n, 1 - ktSucc F G N N_pos M t H n ≤ loss n * (1 - invSucc F G N N_pos M t A n)

/-- Definition 2, `InverterFromKtHeuristic`: "every PPT `Kᵗ` heuristic yields a PPT inverter
whose failure probability is at most `loss(n)` times the heuristic's". -/
def InverterFromHeuristic (P : Asymptotic.PPTModel (Asymptotic.ecFamily F G N N_pos M t)) :
    Prop :=
  ∃ loss : ℕ → ℝ, IsPoly loss ∧ ∀ H, P.heurPPT H → ∃ A, P.invPPT A ∧
    ∀ n, 1 - invSucc F G N N_pos M t A n ≤ loss n * (1 - ktSucc F G N N_pos M t H n)

end Family

end Paper

/-- **Theorem 1**, verbatim (`paper/…tex`, Section 2): "Let `F` be a field, `G ∈ E(F)`,
`n ≥ 1`, `M` a `Model` on `Fin n`, and `t, g, m ∈ ℕ` with `M.printTime ≤ t` and
`M.printSize ≤ g`. Let `𝒜` be a class of inverters and `𝒲` a class of description finders
such that `∀ W ∈ 𝒲, toInverter M t W ∈ 𝒜` and `∀ A ∈ 𝒜, toSolver M A ∈ 𝒲`. Then
`MildlyHardKt M (φ_E G n) t g 𝒲 m ↔ OneWay (φ_E G n) 𝒜 m`." -/
def paper_thm1 : Prop :=
  ∀ (F : Type) [Field F] (G : (Paper.E F).Point) (n : ℕ) [NeZero n] (M : Model (Fin n))
    (t g m : ℕ), M.printTime ≤ t → M.printSize ≤ g →
    ∀ (𝒜 : Set ((Paper.E F).Point → Fin n)) (𝒲 : Set ((Paper.E F).Point → M.Prog)),
      (∀ W ∈ 𝒲, Paper.runFor M t W ∈ 𝒜) → (∀ A ∈ 𝒜, Paper.printOut M A ∈ 𝒲) →
      (Paper.GapHard M (Paper.phi G n) t g 𝒲 m ↔ Paper.OneWay (Paper.phi G n) 𝒜 m)

/-- **Theorem 3**, verbatim (`paper/…tex`, Section 3): "For base points `G_n ∈ E(F_n)` and
`φ_{E,n}(k) = [k]G_n`, and for a `PPTModel` `P` on the corresponding family, if `R₁` is a
`KtHeuristicFromInverter` and `R₂` is an `InverterFromKtHeuristic`, then
`WeakOWF (ecFamily …) P ↔ MildlyHardKt (ecFamily …) P`." -/
def paper_thm3 : Prop :=
  ∀ (F : ℕ → Type) [∀ n, Field (F n)] (G : ∀ n, (Paper.E (F n)).Point) (N : ℕ → ℕ)
    (N_pos : ∀ n, 0 < N n) (M : ∀ n, Model (Fin (N n))) (t : ℕ → ℕ)
    (P : Asymptotic.PPTModel (Asymptotic.ecFamily F G N N_pos M t)),
    Paper.HeuristicFromInverter F G N N_pos M t P →
    Paper.InverterFromHeuristic F G N N_pos M t P →
    (Paper.WeakOWF F G N N_pos M t P ↔ Paper.MildlyHard F G N N_pos M t P)

/-- **Paper claim**: Theorem 1 and Theorem 3. -/
def paper_claim : Prop := paper_thm1 ∧ paper_thm3

/-- What `algebraicKt_mildlyHard_iff_oneWay_E` proves. -/
def formal_thm1 : Prop :=
  ∀ (F : Type) [Field F] (G : (curveE F).Point) (n : ℕ) [NeZero n] (M : Model (Fin n))
    (t g m : ℕ), M.printTime ≤ t → M.printSize ≤ g →
    ∀ (𝒜 : Set ((curveE F).Point → Fin n)) (𝒲 : Set ((curveE F).Point → M.Prog)),
      (∀ W ∈ 𝒲, toInverter M t W ∈ 𝒜) → (∀ A ∈ 𝒜, toSolver M A ∈ 𝒲) →
      (MildlyHardKt M (phiE G n) t g 𝒲 m ↔ OneWay (phiE G n) 𝒜 m)

/-- What `Asymptotic.ec_weakOWF_iff_mildlyHardKt` proves. -/
def formal_thm3 : Prop :=
  ∀ (F : ℕ → Type) [∀ n, Field (F n)] (G : ∀ n, (curveE (F n)).Point) (N : ℕ → ℕ)
    (N_pos : ∀ n, 0 < N n) (M : ∀ n, Model (Fin (N n))) (t : ℕ → ℕ)
    (P : Asymptotic.PPTModel (Asymptotic.ecFamily F G N N_pos M t)),
    Asymptotic.KtHeuristicFromInverter (Asymptotic.ecFamily F G N N_pos M t) P →
    Asymptotic.InverterFromKtHeuristic (Asymptotic.ecFamily F G N N_pos M t) P →
    (Asymptotic.WeakOWF (Asymptotic.ecFamily F G N N_pos M t) P ↔
      Asymptotic.MildlyHardKt (Asymptotic.ecFamily F G N N_pos M t) P)

/-- What the development proves, in its own vocabulary. -/
def formal_claim : Prop := formal_thm1 ∧ formal_thm3

/-! ### Translation lemmas -/

/-- The paper's `E` is the curve `y² = x³ + x² − 12`. -/
theorem paper_E_equation {R : Type} [CommRing R] (x y : R) :
    (Paper.E R).Equation x y ↔ y ^ 2 = x ^ 3 + x ^ 2 - 12 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [Paper.E]
  constructor <;> intro h <;> linear_combination h

theorem paper_E_eq (R : Type) [CommRing R] : Paper.E R = curveE R := rfl

theorem oneWay_iff {S Y : Type} [Fintype S] (φ : S → Y) (𝒜 : Set (Y → S)) (m : ℕ) :
    Paper.OneWay φ 𝒜 m ↔ OneWay φ 𝒜 m := by
  unfold Paper.OneWay OneWay
  constructor
  · intro h A hA
    exact not_le.mp fun hm => h ⟨A, hA, hm⟩
  · rintro h ⟨A, hA, hm⟩
    exact absurd (h A hA) (not_lt.mpr hm)

theorem gapHard_iff {S Y : Type} [Fintype S] (M : Model S) (φ : S → Y) (t g : ℕ)
    (𝒲 : Set (Y → M.Prog)) (m : ℕ) :
    Paper.GapHard M φ t g 𝒲 m ↔ MildlyHardKt M φ t g 𝒲 m := by
  unfold Paper.GapHard MildlyHardKt
  constructor
  · intro h W hW
    exact not_le.mp fun hm => h ⟨W, hW, hm⟩
  · rintro h ⟨W, hW, hm⟩
    exact absurd (h W hW) (not_lt.mpr hm)

theorem isPoly_iff (q : ℕ → ℝ) : Paper.IsPoly q ↔ Asymptotic.IsPoly q := by
  constructor
  · rintro ⟨h1, c, C, h2⟩
    exact ⟨c, C, fun n => ⟨h1 n, h2 n⟩⟩
  · rintro ⟨c, C, h⟩
    exact ⟨fun n => (h n).1, c, C, fun n => (h n).2⟩

section Family

variable (F : ℕ → Type) [∀ n, Field (F n)] (G : ∀ n, (Paper.E (F n)).Point) (N : ℕ → ℕ)
  (N_pos : ∀ n, 0 < N n) (M : ∀ n, Model (Fin (N n))) (t : ℕ → ℕ)

theorem invSucc_eq (A : Asymptotic.Inverter (Asymptotic.ecFamily F G N N_pos M t)) (n : ℕ) :
    Paper.invSucc F G N N_pos M t A n =
      Asymptotic.invProb (Asymptotic.ecFamily F G N N_pos M t) A n := rfl

theorem ktSucc_eq (H : Asymptotic.Heuristic (Asymptotic.ecFamily F G N N_pos M t)) (n : ℕ) :
    Paper.ktSucc F G N N_pos M t H n =
      Asymptotic.ktProb (Asymptotic.ecFamily F G N N_pos M t) H n := rfl

theorem weakOWF_iff (P : Asymptotic.PPTModel (Asymptotic.ecFamily F G N N_pos M t)) :
    Paper.WeakOWF F G N N_pos M t P ↔
      Asymptotic.WeakOWF (Asymptotic.ecFamily F G N N_pos M t) P := by
  unfold Paper.WeakOWF Asymptotic.WeakOWF
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨q, (isPoly_iff q).mp hq, fun A hA => Filter.eventually_atTop.mpr ?_⟩
    obtain ⟨n₀, hn⟩ := h A hA
    exact ⟨n₀, fun n hn' => by rw [← invSucc_eq]; exact hn n hn'⟩
  · rintro ⟨q, hq, h⟩
    refine ⟨q, (isPoly_iff q).mpr hq, fun A hA => ?_⟩
    obtain ⟨n₀, hn⟩ := Filter.eventually_atTop.mp (h A hA)
    exact ⟨n₀, fun n hn' => by rw [invSucc_eq]; exact hn n hn'⟩

theorem mildlyHard_iff (P : Asymptotic.PPTModel (Asymptotic.ecFamily F G N N_pos M t)) :
    Paper.MildlyHard F G N N_pos M t P ↔
      Asymptotic.MildlyHardKt (Asymptotic.ecFamily F G N N_pos M t) P := by
  unfold Paper.MildlyHard Asymptotic.MildlyHardKt
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨q, (isPoly_iff q).mp hq, fun H hH => Filter.eventually_atTop.mpr ?_⟩
    obtain ⟨n₀, hn⟩ := h H hH
    exact ⟨n₀, fun n hn' => by rw [← ktSucc_eq]; exact hn n hn'⟩
  · rintro ⟨q, hq, h⟩
    refine ⟨q, (isPoly_iff q).mpr hq, fun H hH => ?_⟩
    obtain ⟨n₀, hn⟩ := Filter.eventually_atTop.mp (h H hH)
    exact ⟨n₀, fun n hn' => by rw [ktSucc_eq]; exact hn n hn'⟩

/-- The paper's first hypothesis gives the structure `KtHeuristicFromInverter`, and back. -/
theorem heuristicFromInverter_iff
    (P : Asymptotic.PPTModel (Asymptotic.ecFamily F G N N_pos M t)) :
    Paper.HeuristicFromInverter F G N N_pos M t P ↔
      Nonempty (Asymptotic.KtHeuristicFromInverter (Asymptotic.ecFamily F G N N_pos M t) P) := by
  constructor
  · rintro ⟨loss, hl, r⟩
    refine ⟨⟨loss, (isPoly_iff loss).mp hl, fun A hA => ?_⟩⟩
    obtain ⟨H, hH, hred⟩ := r A hA
    refine ⟨H, hH, fun n => ?_⟩
    have h := hred n
    rw [invSucc_eq, ktSucc_eq] at h
    exact h
  · rintro ⟨R⟩
    refine ⟨R.loss, (isPoly_iff R.loss).mpr R.loss_poly, fun A hA => ?_⟩
    obtain ⟨H, hH, hred⟩ := R.reduce A hA
    refine ⟨H, hH, fun n => ?_⟩
    rw [invSucc_eq, ktSucc_eq]
    exact hred n

/-- The paper's second hypothesis gives the structure `InverterFromKtHeuristic`, and back. -/
theorem inverterFromHeuristic_iff
    (P : Asymptotic.PPTModel (Asymptotic.ecFamily F G N N_pos M t)) :
    Paper.InverterFromHeuristic F G N N_pos M t P ↔
      Nonempty (Asymptotic.InverterFromKtHeuristic (Asymptotic.ecFamily F G N N_pos M t) P) := by
  constructor
  · rintro ⟨loss, hl, r⟩
    refine ⟨⟨loss, (isPoly_iff loss).mp hl, fun H hH => ?_⟩⟩
    obtain ⟨A, hA, hred⟩ := r H hH
    refine ⟨A, hA, fun n => ?_⟩
    have h := hred n
    rw [invSucc_eq, ktSucc_eq] at h
    exact h
  · rintro ⟨R⟩
    refine ⟨R.loss, (isPoly_iff R.loss).mpr R.loss_poly, fun H hH => ?_⟩
    obtain ⟨A, hA, hred⟩ := R.reduce H hH
    refine ⟨A, hA, fun n => ?_⟩
    rw [invSucc_eq, ktSucc_eq]
    exact hred n

end Family

theorem thm1_correspondence : formal_thm1 ↔ paper_thm1 := by
  constructor
  · intro h F _ G n _ M t g m ht hg 𝒜 𝒲 h𝒲 h𝒜
    rw [gapHard_iff, oneWay_iff]
    exact h F G n M t g m ht hg 𝒜 𝒲 h𝒲 h𝒜
  · intro h F _ G n _ M t g m ht hg 𝒜 𝒲 h𝒲 h𝒜
    have key := h F G n M t g m ht hg 𝒜 𝒲 h𝒲 h𝒜
    rw [gapHard_iff, oneWay_iff] at key
    exact key

theorem thm3_correspondence : formal_thm3 ↔ paper_thm3 := by
  constructor
  · intro h F _ G N N_pos M t P h₁ h₂
    obtain ⟨R₁⟩ := (heuristicFromInverter_iff F G N N_pos M t P).mp h₁
    obtain ⟨R₂⟩ := (inverterFromHeuristic_iff F G N N_pos M t P).mp h₂
    rw [weakOWF_iff F G N N_pos M t P, mildlyHard_iff F G N N_pos M t P]
    exact h F G N N_pos M t P R₁ R₂
  · intro h F _ G N N_pos M t P R₁ R₂
    have key := h F G N N_pos M t P
      ((heuristicFromInverter_iff F G N N_pos M t P).mpr ⟨R₁⟩)
      ((inverterFromHeuristic_iff F G N N_pos M t P).mpr ⟨R₂⟩)
    rw [weakOWF_iff F G N N_pos M t P, mildlyHard_iff F G N N_pos M t P] at key
    exact key

theorem intended_correspondence : formal_claim ↔ paper_claim :=
  and_congr thm1_correspondence thm3_correspondence

theorem formal_claim_holds : formal_claim :=
  ⟨fun _ _ G n _ M _ _ _ ht hg 𝒜 𝒲 h𝒲 h𝒜 =>
      algebraicKt_mildlyHard_iff_oneWay_E G n M ht hg 𝒜 𝒲 h𝒲 h𝒜,
    fun F _ G N N_pos M t P R₁ R₂ =>
      Asymptotic.ec_weakOWF_iff_mildlyHardKt F G N N_pos M t P R₁ R₂⟩

/-- The paper claim, obtained through the lock. -/
theorem paper_claim_holds : paper_claim := intended_correspondence.mp formal_claim_holds

end LiuPass.Semantics
