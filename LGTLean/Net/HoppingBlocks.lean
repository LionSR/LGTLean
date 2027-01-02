/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingBipartite
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Real block coordinates for the bipartite algebra

Keep the smaller member of each complementary pair. In case of a tie keep
the configuration containing a chosen site. Thus the second block of the
matrix can only mix pairs at half filling. The two signs of the square of
signed complement give the split real and traceless complex cases.
Move to QICLean with HoppingGraph.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Matrix

namespace ManyBody.Hopping

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} {f : V → Bool} (t : V)

/-- One representative per pair. Below half filling every configuration
is retained, so there is no quotient in these sectors. -/
def first (S : Finset V) : Prop :=
  S.card < Sᶜ.card ∨ (S.card = Sᶜ.card ∧ t ∈ S)

instance (S : Finset V) : Decidable (first t S) := by unfold first; infer_instance

abbrev Rep := {S : Finset V // first t S}

@[simp] theorem first_compl (S : Finset V) : first t Sᶜ ↔ ¬first t S := by
  simp only [first, compl_compl, Finset.mem_compl]
  grind

/-- Each pair gives a real two-plane, including between opposite weights. -/
def sheets : Rep t ⊕ Rep t ≃ Finset V where
  toFun := Sum.elim Subtype.val (fun S ↦ S.valᶜ)
  invFun S := if h : first t S then .inl ⟨S, h⟩ else .inr ⟨Sᶜ, (first_compl t S).mpr h⟩
  left_inv S := by
    rcases S with S | S <;> simp [S.property]
  right_inv S := by dsimp; split <;> simp

theorem sum_sheets {R : Type*} [AddCommMonoid R] (g : Finset V → R) :
    ∑ S, g S = ∑ S : Rep t, (g S.val + g S.valᶜ) := by
  rw [← Equiv.sum_comp (sheets t) g, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

theorem cases_sheet (S : Finset V) : ∃ U : Rep t, S = U.val ∨ S = U.valᶜ := by
  obtain ⟨U, rfl⟩ := (sheets t).surjective S
  cases U with
  | inl U => exact ⟨U, Or.inl rfl⟩
  | inr U => exact ⟨U, Or.inr rfl⟩

/-- The diagonal block and the signed lower-left block. The ordered basis on
each pair is `e_S, phase f S • e_{Sᶜ}`. -/
structure Coordinates (f : V → Bool) (A : Matrix (Finset V) (Finset V) ℝ)
    (X Y : Matrix (Rep t) (Rep t) ℝ) : Prop where
  ul (S T : Rep t) : A S.val T.val = X S T
  ur (S T : Rep t) : A S.val T.valᶜ = phase f T.valᶜ * Y S T
  ll (S T : Rep t) : A S.valᶜ T.val = phase f S.val * Y S T
  lr (S T : Rep t) : A S.valᶜ T.valᶜ = phase f S.val * phase f T.val * X S T

/-- Real matrix of the prescribed blocks in the original occupation basis. -/
def assemble (f : V → Bool) (X Y : Matrix (Rep t) (Rep t) ℝ) :
    Matrix (Finset V) (Finset V) ℝ := fun S T ↦
  if hs : first t S then
    if ht : first t T then X ⟨S, hs⟩ ⟨T, ht⟩
    else phase f T * Y ⟨S, hs⟩ ⟨Tᶜ, (first_compl t T).mpr ht⟩
  else
    if ht : first t T then phase f Sᶜ * Y ⟨Sᶜ, (first_compl t S).mpr hs⟩ ⟨T, ht⟩
    else phase f Sᶜ * phase f Tᶜ *
      X ⟨Sᶜ, (first_compl t S).mpr hs⟩ ⟨Tᶜ, (first_compl t T).mpr ht⟩

variable {t} {X Y : Matrix (Rep t) (Rep t) ℝ} {A : Matrix (Finset V) (Finset V) ℝ}

theorem coordinates_assemble (f : V → Bool) (X Y : Matrix (Rep t) (Rep t) ℝ) :
    Coordinates t f (assemble t f X Y) X Y := by
  constructor <;> intro S T <;> simp [assemble, S.property, T.property]

theorem Coordinates.unique (h : Coordinates t f A X Y) : A = assemble t f X Y := by
  have g := coordinates_assemble f X Y
  ext S T
  obtain ⟨U, rfl | rfl⟩ := cases_sheet t S <;>
    obtain ⟨W, rfl | rfl⟩ := cases_sheet t T
  · rw [h.ul, g.ul]
  · rw [h.ur, g.ur]
  · rw [h.ll, g.ll]
  · rw [h.lr, g.lr]

theorem Respects.coordinates (h : Respects f A) (t : V) :
    ∃ X Y, Coordinates t f A X Y := by
  refine ⟨fun S T ↦ A S.val T.val, fun S T ↦ phase f S.val * A S.valᶜ T.val,
    ⟨fun _ _ ↦ rfl, ?_, ?_, fun S T ↦ h _ _⟩⟩
  · intro S T
    have e := h S.val T.valᶜ
    rw [compl_compl] at e
    rw [e]
    calc
      _ = phase f S.val * phase f S.val * (phase f T.valᶜ * phase f T.valᶜ) *
        A S.val T.valᶜ := by rw [phase_sq, phase_sq, one_mul, one_mul]
      _ = _ := by ring
  · intro S T
    rw [← mul_assoc, phase_sq, one_mul]

theorem Coordinates.respects (h : Coordinates t f A X Y) : Respects f A := by
  intro S T
  obtain ⟨U, rfl | rfl⟩ := cases_sheet t S <;>
    obtain ⟨W, rfl | rfl⟩ := cases_sheet t T
  · rw [h.lr, h.ul]
  · rw [compl_compl, h.ll, h.ur, ← mul_assoc, mul_assoc (phase f U.val), phase_sq, mul_one]
  · rw [compl_compl, h.ur, h.ll]
    calc
      _ = phase f W.val * phase f W.valᶜ * phase f W.val * Y U W := by
        rw [mul_right_comm (phase f W.val), phase_sq, one_mul]
      _ = _ := by rw [phase_compl, ← phase_compl f U.val]; ring
  · rw [compl_compl, compl_compl, h.ul, h.lr]
    calc
      _ = phase f Finset.univ * phase f Finset.univ * X U W := by rw [phase_sq, one_mul]
      _ = _ := by
        rw [show phase f Finset.univ * phase f Finset.univ =
            (phase f U.val * phase f U.valᶜ) * (phase f W.val * phase f W.valᶜ) by
              rw [phase_compl, phase_compl]]
        ring


private theorem cross_iff (S T : Rep t) :
    phase f T.val * Y T S = -(phase f T.valᶜ * Y S T) ↔
      Y T S = -(phase f Finset.univ * Y S T) := by
  rw [← phase_compl f T.val]
  constructor
  · intro h
    have := congrArg (phase f T.val * ·) h
    simpa only [← mul_assoc, phase_sq, one_mul, mul_neg] using this
  · intro h
    rw [h, mul_neg, ← mul_assoc, ← mul_assoc, phase_sq, one_mul]

theorem Coordinates.skew (h : Coordinates t f A X Y) :
    Aᵀ = -A ↔ Xᵀ = -X ∧ Yᵀ = -(phase f Finset.univ • Y) := by
  constructor
  · intro ha
    have e (U W : Finset V) : A W U = -A U W := congrFun (congrFun ha U) W
    constructor
    · ext S T
      rw [Matrix.transpose_apply, Matrix.neg_apply, ← h.ul, ← h.ul, e]
    ext S T
    rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, ← cross_iff]
    rw [← h.ll, ← h.ur, e]
  rintro ⟨hx, hy⟩
  have x (U W : Rep t) : X W U = -X U W := congrFun (congrFun hx U) W
  have y (U W : Rep t) := (cross_iff (f := f) (Y := Y) U W).mpr
    (congrFun (congrFun hy U) W)
  ext S T
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  obtain ⟨U, rfl | rfl⟩ := cases_sheet t S <;> obtain ⟨W, rfl | rfl⟩ := cases_sheet t T
  · rw [h.ul, h.ul, x]
  · rw [h.ll, h.ur, y]
  · rw [h.ur, h.ll, y, neg_neg]
  · rw [h.lr, h.lr, x W U]
    ring

theorem Coordinates.twist_eq (h : Coordinates t f A X Y) (ha : Aᵀ = -A) :
    twist f A = -2 * Y.trace := by
  rw [twist, sum_sheets t, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have e : A U.val U.valᶜ = -A U.valᶜ U.val := congrFun (congrFun ha U.valᶜ) U.val
  have d : phase f U.valᶜ * Y U U = -(phase f U.val * Y U U) := by
    rw [← h.ur, ← h.ll, e]
  rw [compl_compl, h.ur, h.ll, mul_left_comm (phase f U.valᶜ), d, Matrix.diag_apply]
  rw [mul_neg, ← mul_assoc, phase_sq, one_mul]
  ring

/-- Only representatives of the middle weight have a complementary
configuration of the weight of another representative. -/
theorem middle_iff (S T : Rep t) :
    S.valᶜ.card = T.val.card ↔
      S.val.card = S.valᶜ.card ∧ T.val.card = T.valᶜ.card := by
  have hs : S.val.card ≤ S.valᶜ.card := S.property.elim le_of_lt (fun h ↦ h.1.le)
  have ht : T.val.card ≤ T.valᶜ.card := T.property.elim le_of_lt (fun h ↦ h.1.le)
  have := Finset.card_add_card_compl S.val
  have := Finset.card_add_card_compl T.val
  lia

theorem Coordinates.support (h : Coordinates t f A X Y) :
    (∀ S T, S.card ≠ T.card → A S T = 0) ↔
      (∀ S T : Rep t, S.val.card ≠ T.val.card → X S T = 0) ∧
      (∀ S T : Rep t, S.valᶜ.card ≠ T.val.card → Y S T = 0) := by
  constructor
  · intro ha
    constructor
    · intro S T hn
      rw [← h.ul, ha _ _ hn]
    intro S T hn
    have e := ha _ _ hn
    rw [h.ll] at e
    exact (mul_eq_zero.mp e).resolve_left (phase_ne_zero _ _)
  rintro ⟨hx, hy⟩ S T
  obtain ⟨U, rfl | rfl⟩ := cases_sheet t S <;> obtain ⟨W, rfl | rfl⟩ := cases_sheet t T <;>
    intro he
  · rw [h.ul, hx U W he]
  · have := Finset.card_add_card_compl U.val
    have := Finset.card_add_card_compl W.val
    rw [h.ur, hy U W (by lia), mul_zero]
  · rw [h.ll, hy U W he, mul_zero]
  · have := Finset.card_add_card_compl U.val
    have := Finset.card_add_card_compl W.val
    rw [h.lr, hx U W (by lia), mul_zero]

/-- Free real skew blocks on the lower weights, and one realification at
half filling. For square +1 the two skew blocks there are `X ± Y`.
For square -1 the real and imaginary parts are `X` and `Y` respectively. -/
structure Blocks (t : V) (f : V → Bool) (X Y : Matrix (Rep t) (Rep t) ℝ) : Prop where
  skew : Xᵀ = -X
  transpose : Yᵀ = -(phase f Finset.univ • Y)
  traceless : Y.trace = 0
  weights (S T : Rep t) : S.val.card ≠ T.val.card → X S T = 0
  middle (S T : Rep t) : S.valᶜ.card ≠ T.val.card → Y S T = 0

/-- Necessary and sufficient conditions on the input blocks. Every choice
is realized by one element of the simultaneous algebra. -/
theorem assemble_mem_iff (hG : G.Connected) (hB : Branching G) (hn : 3 ≤ Fintype.card V)
    (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j) :
    assemble t f X Y ∈ algebra G ↔ Blocks t f X Y := by
  have h := coordinates_assemble f X Y
  rw [mem_iff hG hB hn hf, mem_numberLie_iff]
  constructor
  · rintro ⟨⟨ha, he⟩, _, hz⟩
    rw [h.twist_eq ha] at hz
    obtain ⟨hx, hy⟩ := h.skew.mp ha
    exact ⟨hx, hy, by linarith, (h.support.mp he).1, (h.support.mp he).2⟩
  intro b
  have ha := h.skew.mpr ⟨b.skew, b.transpose⟩
  exact ⟨⟨ha, h.support.mpr ⟨b.weights, b.middle⟩⟩, h.respects,
    by rw [h.twist_eq ha, b.traceless, mul_zero]⟩

/-- Parametrization of all generated matrices by the independent blocks. -/
theorem blocks_iff (t : V) (hG : G.Connected) (hB : Branching G) (hn : 3 ≤ Fintype.card V)
    (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j) :
    A ∈ algebra G ↔ ∃ X Y, Blocks t f X Y ∧ A = assemble t f X Y := by
  constructor
  · intro ha
    obtain ⟨X, Y, h⟩ := (upper hn hf ha).1.coordinates t
    exact ⟨X, Y, (assemble_mem_iff hG hB hn hf).mp (h.unique ▸ ha), h.unique⟩
  · rintro ⟨X, Y, h, rfl⟩
    exact (assemble_mem_iff hG hB hn hf).mpr h


/-- The transformation to signed pair coordinates is faithful. -/
theorem assemble_injective {Z W : Matrix (Rep t) (Rep t) ℝ}
    (h : assemble t f X Y = assemble t f Z W) : X = Z ∧ Y = W := by
  have a := coordinates_assemble f X Y
  have b := coordinates_assemble f Z W
  constructor
  · ext S T
    rw [← a.ul, ← b.ul, h]
  ext S T
  apply mul_left_cancel₀ (phase_ne_zero f S.val)
  rw [← a.ll, ← b.ll, h]

/-- Multiplication in signed pair coordinates. At square +1 this is
componentwise multiplication in the sum and difference coordinates.
At square -1 it is complex matrix multiplication. -/
theorem assemble_mul (t : V) (f : V → Bool) (X Y Z W : Matrix (Rep t) (Rep t) ℝ) :
    assemble t f X Y * assemble t f Z W =
      assemble t f (X * Z + phase f Finset.univ • (Y * W)) (Y * Z + X * W) := by
  have a := coordinates_assemble f X Y
  have b := coordinates_assemble f Z W
  obtain ⟨P, Q, h⟩ := (a.respects.mul b.respects).coordinates t
  have hp : P = X * Z + phase f Finset.univ • (Y * W) := by
    ext S T
    rw [← h.ul, Matrix.mul_apply, sum_sheets t, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [a.ul, b.ul, a.ur, b.ll, ← phase_compl f U.val]
    ring
  have hq : Q = Y * Z + X * W := by
    ext S T
    apply mul_left_cancel₀ (phase_ne_zero f S.val)
    rw [← h.ll, Matrix.mul_apply, sum_sheets t, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [a.ll, b.ul, a.lr, b.ll]
    linear_combination phase f S.val * X S U * W U T * phase_sq f U.val
  rw [h.unique, hp, hq]


/-- Any skew rotation on a lower weight, with only its forced signed
complement on the opposite weight and zero everywhere else. -/
theorem lower_sector (t : V) (hG : G.Connected) (hB : Branching G)
    (hn : 3 ≤ Fintype.card V) (hf : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j)
    {k : ℕ} (hk : k + k < Fintype.card V) {P : Matrix (Sector V k) (Sector V k) ℝ}
    (hp : Pᵀ = -P) :
    ∃ A ∈ algebra G, A.submatrix Subtype.val Subtype.val = P ∧
      ∀ S T, S.card ≠ k → Sᶜ.card ≠ k → A S T = 0 := by
  let R : Matrix (Rep t) (Rep t) ℝ := fun S T ↦
    if e : S.val.card = k ∧ T.val.card = k then P ⟨S.val, e.1⟩ ⟨T.val, e.2⟩ else 0
  have b : Blocks t f R 0 := by
    refine ⟨?_, by simp, by simp, ?_, by simp⟩
    · ext S T
      rw [Matrix.transpose_apply, Matrix.neg_apply]
      by_cases h : S.val.card = k ∧ T.val.card = k
      · simp only [R, h.1, h.2, and_self, ↓reduceDIte]
        exact congrFun (congrFun hp ⟨S.val, h.1⟩) ⟨T.val, h.2⟩
      simp only [R, dite_eq_right h, dite_eq_right (mt And.symm h), neg_zero]
    · intro S T he
      exact dite_eq_right (fun h ↦ he (h.1.trans h.2.symm))
  refine ⟨_, (assemble_mem_iff hG hB hn hf).mpr b, ?_, ?_⟩
  · have e (S : Sector V k) : first t S.val := by
      have := Finset.card_add_card_compl S.val
      have := S.property
      exact Or.inl (by lia)
    ext S T
    simp [assemble, e, R, S.property, T.property]
  intro S T hs hc
  simp only [assemble, R, Matrix.zero_apply, mul_zero]
  split_ifs <;> first | rfl | simp_all

end ManyBody.Hopping
