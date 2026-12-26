/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ColouredSurface
import LGTLean.Reduction.ChargedPathKernels
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.UniformOn

/-!
# Kernels given by independent variables and cells, and an area law uniform in the time

Let `E` be a finite set of links, `P` a finite set of plaquettes with the charges
`∂_p(e) ∈ ℤ/m`, and let `z` be a map of the space `Y` of one link that preserves the measure. A
kernel `K(x, y)`, `x, y : E → Y`, is a *cell kernel* (`LGT.IsCellKernel`) if it is an integral over
independent variables `ξ_j`, each at one link, of a product over cells of positive functions,

`K(x, y) = ∫ Π_c w_c(x, y, ξ) dξ`, `e^{-c₀} ≤ w_c ≤ e^{c₀}`,

where every function depends on few variables, every variable occurs in few functions, and every
function has the charges of one plaquette, or no charge, if `z` is applied to **all** variables of a
link. The numbers of the variables and of the functions are not bounded.

* The product of two cell kernels, with a magnetic weight between them, is a cell kernel with the
  same constants (`LGT.IsCellKernel.comp`). So the constants do not depend on the number of the
  factors, which are the time slices.
* For a function `Φ`, `|Φ| ≤ M`, of the links in `S` whose charge needs at least `A` plaquettes to
  be compensated, `|∫ K(x, b(x)) Φ(x) dx| ≤ M r^A 2^{|S|} ∫ K(x, b(x)) dx` for small `c₀`
  (`LGT.IsCellKernel.norm_integral_le`).

*Proof of the second item.* The area law for groups of variables
(`LGTLean/Net/ColouredSurface.lean`). Cells of one plaquette at different times add up to one charge
of the plaquette, so at least `A` cells are needed.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Finset

noncomputable section

namespace LGT

universe u v w

/-! ### Positive weights with charges for groups of variables -/

section Weights

variable {I C E X : Type*} [Fintype I] [DecidableEq I] [DecidableEq E] [MeasurableSpace X] {m : ℕ}

/-- **A family of positive functions with charges for groups of variables**: the map `τ`, applied to
all variables of the colour `e`, changes `w_{c,j}` into `w_{c,j+∂_c(e)}`. -/
structure IsColouredWeight (τ : X → X) (col : I → E) (S : C → Finset I) (bd : C → E → ZMod m)
    (c₀ : ℝ) (w : C → ZMod m → (I → X) → ℝ) : Prop where
  measurable : ∀ c j, Measurable (w c j)
  local_eq : ∀ c j x y, (∀ i ∈ S c, x i = y i) → w c j x = w c j y
  twist : ∀ c j e x, w c j (twistOn τ {i | col i = e} x) = w c (j + bd c e) x
  mem : ∀ c j x, Real.exp (-c₀) ≤ w c j x ∧ w c j x ≤ Real.exp c₀

namespace IsColouredWeight

variable {τ : X → X} {col : I → E} {S : C → Finset I} {bd : C → E → ZMod m} {c₀ : ℝ}
  {w : C → ZMod m → (I → X) → ℝ}

theorem pos (h : IsColouredWeight τ col S bd c₀ w) (c : C) (j : ZMod m) (x : I → X) : 0 < w c j x :=
  (Real.exp_pos _).trans_le (h.mem c j x).1

/-- The product of the weights is bounded and measurable. -/
theorem integrable_prod [Fintype C] (h : IsColouredWeight τ col S bd c₀ w) {ν : Measure X}
    [IsProbabilityMeasure ν] : Integrable (fun x ↦ ∏ c, w c 0 x) (Measure.pi fun _ : I ↦ ν) := by
  refine Integrable.of_bound
    (Finset.measurable_prod _ fun c _ ↦ h.measurable c 0).aestronglyMeasurable
    (∏ _c : C, Real.exp c₀) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (prod_nonneg fun c _ ↦ (h.pos c 0 x).le)]
  exact prod_le_prod₀ (fun c _ ↦ (h.pos c 0 x).le) fun c _ ↦ (h.mem c 0 x).2

/-- **Other variables**: the variable `i` is a function `α_i` of the variable `g i`. -/
theorem comap (h : IsColouredWeight τ col S bd c₀ w) {I' : Type*} [Fintype I'] [DecidableEq I']
    (g : I → I') {α : I → X → X} (hα : ∀ i, Measurable (α i)) (hατ : ∀ i x, α i (τ x) = τ (α i x))
    {col' : I' → E} (hcol : ∀ i, col' (g i) = col i) :
    IsColouredWeight τ col' (fun c ↦ (S c).image g) bd c₀
      fun c j x ↦ w c j fun i ↦ α i (x (g i)) where
  measurable c j := (h.measurable c j).comp
    (Measurable.of_eval fun i ↦ (hα i).comp (measurable_pi_apply (g i)))
  local_eq c j x y hxy := h.local_eq c j _ _ fun i hi ↦ by
    rw [hxy (g i) (mem_image_of_mem g hi)]
  twist c j e x := by
    rw [← h.twist]
    congr 1
    funext i
    by_cases h1 : col i = e <;> simp [twistOn, hcol, h1, hατ]
  mem c j x := h.mem c j _

/-- **Two families of weights** of the same variables. -/
theorem sum (h : IsColouredWeight τ col S bd c₀ w) {C' : Type*} {S' : C' → Finset I}
    {bd' : C' → E → ZMod m} {w' : C' → ZMod m → (I → X) → ℝ}
    (h' : IsColouredWeight τ col S' bd' c₀ w') :
    IsColouredWeight τ col (Sum.elim S S') (Sum.elim bd bd') c₀ (Sum.elim w w') where
  measurable c := by rcases c with c | c; exacts [h.measurable c, h'.measurable c]
  local_eq c := by rcases c with c | c; exacts [h.local_eq c, h'.local_eq c]
  twist c := by rcases c with c | c; exacts [h.twist c, h'.twist c]
  mem c := by rcases c with c | c; exacts [h.mem c, h'.mem c]

/-- Weights of the configurations of the links, as functions of variables above them. -/
theorem of_isChargedWeight {P Y : Type*} [Fintype E] [MeasurableSpace Y] {z : Y → Y}
    {T : P → Finset E} {bd : P → E → ZMod m} {c : P → ℝ} {f : P → ZMod m → (E → Y) → ℝ}
    (h : IsChargedWeight z T bd c f) (hc : ∀ p, c p ≤ c₀) {π : X → Y} (hπ : Measurable π)
    (hπτ : ∀ x, π (τ x) = z (π x)) :
    IsColouredWeight τ (id : E → E) T bd c₀ fun p j x ↦ f p j fun e ↦ π (x e) where
  measurable p j := (h.measurable p j).comp (by fun_prop)
  local_eq p j x y hxy := h.local_eq p j _ _ fun e he ↦ by rw [hxy e he]
  twist p j e x := by
    rw [← h.twist]
    congr 1
    funext e'
    by_cases h1 : e' = e
    · subst h1
      simp [twistOn, twistAt, hπτ]
    · simp [twistOn, twistAt, h1]
  mem p j x := ⟨(Real.exp_le_exp.2 (neg_le_neg (hc p))).trans (h.mem p j _).1,
    (h.mem p j _).2.trans (Real.exp_le_exp.2 (hc p))⟩

variable [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)

/-- **A coupling by weights with charges.** -/
theorem isColouredCoupling [Fintype C] [DecidableEq C] (h : IsColouredWeight τ col S bd c₀ w)
    {μ : I → Measure X} (hμ : ∀ i, MeasurePreserving τ (μ i) (μ i)) :
    IsColouredCoupling μ τ col (AddChar.zmodChar m hζ.pow_eq_one) bd S (fun p ↦ w p 0)
      (IsChargedWeight.part hζ w hζ.pow_eq_one) (Real.exp c₀ - 1) (Real.exp c₀) where
  preserving := hμ
  faithful a ha := by
    rw [AddChar.zmodChar_apply, ← pow_zero ζ] at ha
    exact (ZMod.val_eq_zero a).1 (hζ.pow_inj (ZMod.val_lt a) (NeZero.pos m) ha)
  measurable_F p := h.measurable p 0
  measurable_f p a := by
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun l _ ↦ Measurable.const_mul
      (Complex.measurable_ofReal.comp ((h.measurable p l).sub_const 1)) _) _
  pos p x := h.pos p 0 x
  one_le p x := by
    calc (1 : ℝ) = Real.exp c₀ * Real.exp (-c₀) := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.mem p 0 x).1 (Real.exp_pos _).le
  bounded := ⟨Real.exp c₀, fun p x ↦ (h.mem p 0 x).2⟩
  eq p x := by
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
    have hprim := AddChar.zmodChar_primitive_of_primitive_root m hζ
    simp only [IsChargedWeight.part, ← mul_sum]
    rw [sum_comm]
    have h1 : ∀ l : ZMod m, ∑ a, AddChar.zmodChar m hζ.pow_eq_one (-(a * l)) =
        if l = 0 then (m : ℂ) else 0 := fun l ↦ by
      have h2 := AddChar.sum_mulShift (R := ZMod m) (-l) hprim
      simp only [neg_eq_zero, ZMod.card, mul_neg] at h2
      rw [h2]
      split_ifs <;> simp
    simp only [← sum_mul, h1, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [inv_mul_cancel_left₀ hm]
    push_cast
    ring
  local_f p a x y hxy := by
    unfold IsChargedWeight.part
    simp only [h.local_eq p _ x y hxy]
  charge p a e x := by
    simp only [IsChargedWeight.part, h.twist]
    rw [mul_left_comm]
    congr 1
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (bd p e)) _ _ fun l ↦ ?_
    rw [Equiv.coe_addRight, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 3
    ring
  norm_le p a x := by
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
    rw [IsChargedWeight.part, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hm]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ Real.exp c₀ - 1) fun l _ ↦
      ?_).trans (le_of_eq ?_))
    · rw [norm_mul, IsChargedWeight.norm_zmodChar_eq_one hζ, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      obtain ⟨h1, h2⟩ := h.mem p l x
      have h4 := Real.add_one_le_exp (-c₀)
      have h5 := Real.add_one_le_exp c₀
      constructor <;> linarith
    · rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

end IsColouredWeight

end Weights

/-! ### Counting -/

section Count

variable {I I' C : Type*} [Fintype I] [DecidableEq I] [DecidableEq I'] [Fintype C]

/-- The cells at a variable after a change of the variables. -/
theorem card_filter_mem_image_le (g : I → I') (S : C → Finset I) (i' : I') :
    #{c | i' ∈ (S c).image g} ≤ ∑ i, if g i = i' then #{c | i ∈ S c} else 0 := by
  classical
  rw [← sum_filter]
  refine (card_le_card fun c hc ↦ ?_).trans card_biUnion_le
  obtain ⟨i, hi, hgi⟩ := mem_image.1 (mem_filter.1 hc).2
  exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, hgi⟩, mem_filter.2 ⟨mem_univ _, hi⟩⟩

theorem card_filter_sum {C' : Type*} [Fintype C'] (p : C ⊕ C' → Prop) [DecidablePred p] :
    #{c | p c} = #{c | p (.inl c)} + #{c | p (.inr c)} := by
  simp only [card_filter, Fintype.sum_sum_type]

end Count

/-! ### Cell kernels -/

section Kernels

variable {E : Type v} [Fintype E] [DecidableEq E] {P : Type w} [Fintype P] [DecidableEq P] {m : ℕ}
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The charges of a cell: those of a plaquette, or none. -/
def cellCharge {C : Type*} (bd : P → E → ZMod m) (lab : C → Option P) (c : C) (e : E) : ZMod m :=
  (lab c).elim 0 fun p ↦ bd p e

/-- **A cell kernel.** The configurations `x, y` of the links are images under `π : X → Y` of
variables of the same kind as the internal ones. At most `k₀` cells contain a variable of `x`, or of
`y`, at most `k` a given internal variable, and every cell contains at most `l` variables. -/
def IsCellKernel (ν : Measure X) (π : X → Y) (τ : X → X) (bd : P → E → ZMod m) (c₀ : ℝ)
    (k₀ k l : ℕ) (K : (E → Y) → (E → Y) → ℝ) : Prop :=
  ∃ (J : Type v) (_ : Fintype J) (_ : DecidableEq J) (C : Type (max v w)) (_ : Fintype C)
    (_ : DecidableEq C) (col : J → E) (lab : C → Option P) (S : C → Finset ((E ⊕ E) ⊕ J))
    (W : C → ZMod m → ((E ⊕ E) ⊕ J → X) → ℝ),
    IsColouredWeight τ (Sum.elim (Sum.elim id id) col) S (cellCharge bd lab) c₀ W ∧
    (∀ v, #{c | .inl v ∈ S c} ≤ k₀) ∧ (∀ j, #{c | .inr j ∈ S c} ≤ k) ∧ (∀ c, #(S c) ≤ l) ∧
    ∀ x y : E → X, K (fun e ↦ π (x e)) (fun e ↦ π (y e)) =
      ∫ ξ, ∏ c, W c 0 (Sum.elim (Sum.elim x y) ξ) ∂Measure.pi fun _ : J ↦ ν

omit [Fintype P] [DecidableEq P] in
theorem IsCellKernel.mono {ν : Measure X} {π : X → Y} {τ : X → X} {bd : P → E → ZMod m} {c₀ : ℝ}
    {k₀ k k' l l' : ℕ} {K : (E → Y) → (E → Y) → ℝ} (h : IsCellKernel ν π τ bd c₀ k₀ k l K)
    (hk : k ≤ k') (hl : l ≤ l') : IsCellKernel ν π τ bd c₀ k₀ k' l' K := by
  obtain ⟨J, i₁, i₂, C, i₃, i₄, col, lab, S, W, hW, hS₀, hS, hl₀, hK⟩ := h
  exact ⟨J, i₁, i₂, C, i₃, i₄, col, lab, S, W, hW, hS₀, fun j ↦ (hS j).trans hk,
    fun c ↦ (hl₀ c).trans hl, hK⟩

/-- The integral over two families of variables. -/
theorem integral_pi_sum {I I' : Type*} [Fintype I] [Fintype I'] {ν : Measure X} [SigmaFinite ν]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (I ⊕ I' → X) → F}
    (hf : Integrable f (Measure.pi fun _ : I ⊕ I' ↦ ν)) :
    ∫ ζ, f ζ ∂Measure.pi (fun _ : I ⊕ I' ↦ ν) =
      ∫ y, ∫ x, f (Sum.elim x y) ∂Measure.pi (fun _ : I ↦ ν) ∂Measure.pi (fun _ : I' ↦ ν) := by
  have h1 := (measurePreserving_sumPiEquivProdPi (X := fun _ : I ⊕ I' ↦ X) fun _ ↦ ν).symm
  have h2 : ∀ q : (I → X) × (I' → X),
      (MeasurableEquiv.sumPiEquivProdPi fun _ : I ⊕ I' ↦ X).symm q = Sum.elim q.1 q.2 := fun q ↦ by
    funext i
    rcases i with i | i <;> rfl
  rw [← h1.integral_comp' f, integral_prod_symm]
  · simp only [h2]
  · exact (h1.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf

variable {ν : Measure X} [IsProbabilityMeasure ν] {μ : Measure Y} [IsProbabilityMeasure μ]
  {π : X → Y} {τ : X → X} {z : Y → Y} {bd : P → E → ZMod m} {c₀ : ℝ} {k₀ k l : ℕ}

omit [DecidableEq E] in
/-- The integral over the links in terms of the variables above them. -/
theorem integral_comp_links (hπ : MeasurePreserving π ν μ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (E → Y) → F} (hf : AEStronglyMeasurable f (Measure.pi fun _ : E ↦ μ)) :
    ∫ u, f u ∂Measure.pi (fun _ : E ↦ μ) =
      ∫ u : E → X, f (fun e ↦ π (u e)) ∂Measure.pi (fun _ : E ↦ ν) := by
  have h1 := measurePreserving_pi (fun _ : E ↦ ν) (fun _ : E ↦ μ) (f := fun _ ↦ π) fun _ ↦ hπ
  rw [← h1.map_eq] at hf ⊢
  exact integral_map h1.measurable.aemeasurable hf

/-- **The product of two cell kernels with a magnetic weight between them.** -/
theorem IsCellKernel.comp (hπ : MeasurePreserving π ν μ) (hπτ : ∀ x, π (τ x) = z (π x))
    {K K' : (E → Y) → (E → Y) → ℝ} (h : IsCellKernel ν π τ bd c₀ k₀ k l K)
    (h' : IsCellKernel ν π τ bd c₀ k₀ k l K') (hKm : Measurable (Function.uncurry K))
    (hKm' : Measurable (Function.uncurry K')) {T : P → Finset E} {c : P → ℝ}
    {f : P → ZMod m → (E → Y) → ℝ} (hf : IsChargedWeight z T bd c f) (hc : ∀ p, c p ≤ c₀)
    {κ : ℕ} (hκ : ∀ e, #{p | e ∈ T p} ≤ κ) (hT : ∀ p, #(T p) ≤ l) (hk : 2 * k₀ + κ ≤ k) :
    IsCellKernel ν π τ bd c₀ k₀ k l fun x y ↦
      ∫ u, K x u * ((∏ p, f p 0 u) * K' u y) ∂Measure.pi fun _ : E ↦ μ := by
  classical
  obtain ⟨J, _, _, C, _, _, col, lab, S, W, hW, hS₀, hS, hl, hK⟩ := h
  obtain ⟨J', _, _, C', _, _, col', lab', S', W', hW', hS₀', hS', hl', hK'⟩ := h'
  -- the variables
  let g : (E ⊕ E) ⊕ J → (E ⊕ E) ⊕ ((J ⊕ J') ⊕ E) := Sum.elim
    (Sum.elim (fun e ↦ .inl (.inl e)) fun e ↦ .inr (.inr e)) fun j ↦ .inr (.inl (.inl j))
  let g' : (E ⊕ E) ⊕ J' → (E ⊕ E) ⊕ ((J ⊕ J') ⊕ E) := Sum.elim
    (Sum.elim (fun e ↦ .inr (.inr e)) fun e ↦ .inl (.inr e)) fun j ↦ .inr (.inl (.inr j))
  let g₀ : E → (E ⊕ E) ⊕ ((J ⊕ J') ⊕ E) := fun e ↦ .inr (.inr e)
  let col₂ : (J ⊕ J') ⊕ E → E := Sum.elim (Sum.elim col col') id
  have hf₂ := IsColouredWeight.of_isChargedWeight hf hc hπ.measurable hπτ
  have a1 := hW.comap g (α := fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ _ ↦ rfl)
    (col' := Sum.elim (Sum.elim id id) col₂) (by rintro ((e | e) | j) <;> rfl)
  have a2 := hW'.comap g' (α := fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ _ ↦ rfl)
    (col' := Sum.elim (Sum.elim id id) col₂) (by rintro ((e | e) | j) <;> rfl)
  have a3 := hf₂.comap g₀ (α := fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ _ ↦ rfl)
    (col' := Sum.elim (Sum.elim id id) col₂) (fun e ↦ rfl)
  have a4 := (a1.sum a2).sum a3
  have hbd : Sum.elim (Sum.elim (cellCharge bd lab) (cellCharge bd lab')) bd =
      cellCharge bd (Sum.elim (Sum.elim lab lab') some) := by
    funext c e
    rcases c with (c | c) | p <;> rfl
  rw [hbd] at a4
  refine ⟨(J ⊕ J') ⊕ E, inferInstance, inferInstance, (C ⊕ C') ⊕ P, inferInstance, inferInstance,
    col₂, Sum.elim (Sum.elim lab lab') some, _, _, a4, ?_, ?_, ?_, fun x y ↦ ?_⟩
  · intro v
    rw [card_filter_sum, card_filter_sum]
    refine (add_le_add (add_le_add (card_filter_mem_image_le g S _)
      (card_filter_mem_image_le g' S' _)) (card_filter_mem_image_le g₀ T _)).trans ?_
    rcases v with e | e
    · have h1 := hS₀ (.inl e)
      simpa [Fintype.sum_sum_type, g, g', g₀] using h1
    · have h1 := hS₀' (.inr e)
      simpa [Fintype.sum_sum_type, g, g', g₀] using h1
  · intro v
    rw [card_filter_sum, card_filter_sum]
    refine (add_le_add (add_le_add (card_filter_mem_image_le g S _)
      (card_filter_mem_image_le g' S' _)) (card_filter_mem_image_le g₀ T _)).trans ?_
    rcases v with (j | j) | e
    · have h1 := hS j
      simpa [Fintype.sum_sum_type, g, g', g₀] using h1
    · have h1 := hS' j
      simpa [Fintype.sum_sum_type, g, g', g₀] using h1
    · have h1 := hS₀ (.inr e)
      have h2 := hS₀' (.inl e)
      have h3 := hκ e
      simp only [Fintype.sum_sum_type, g, g', g₀, Sum.elim_inl, Sum.elim_inr, reduceCtorEq,
        Sum.inr.injEq, ite_false, sum_const_zero, sum_ite_eq', mem_univ, ite_true, add_zero,
        zero_add]
      omega
  · rintro ((c | c) | p)
    exacts [card_image_le.trans (hl c), card_image_le.trans (hl' c), card_image_le.trans (hT p)]
  · -- the integral
    set W₂ : (C ⊕ C') ⊕ P → ZMod m → ((E ⊕ E) ⊕ ((J ⊕ J') ⊕ E) → X) → ℝ := Sum.elim (Sum.elim
      (fun c j x ↦ W c j fun i ↦ id (x (g i))) fun c j x ↦ W' c j fun i ↦ id (x (g' i)))
        fun p j x ↦ f p j fun e ↦ π (id (x (g₀ e))) with hW₂
    set F : ((E ⊕ E) ⊕ ((J ⊕ J') ⊕ E) → X) → ℝ := fun ζ ↦ ∏ c, W₂ c 0 ζ with hF
    have hFe : ∀ (u : E → X) (ξ : J → X) (ξ' : J' → X),
        F (Sum.elim (Sum.elim x y) (Sum.elim (Sum.elim ξ ξ') u)) =
          (∏ c, W c 0 (Sum.elim (Sum.elim x u) ξ)) * ((∏ p, f p 0 fun e ↦ π (u e)) *
            ∏ c, W' c 0 (Sum.elim (Sum.elim u y) ξ')) := fun u ξ ξ' ↦ by
      have b1 : (fun i ↦ id ((Sum.elim (Sum.elim x y) (Sum.elim (Sum.elim ξ ξ') u)) (g i))) =
          Sum.elim (Sum.elim x u) ξ := by funext i; rcases i with (e | e) | j <;> rfl
      have b2 : (fun i ↦ id ((Sum.elim (Sum.elim x y) (Sum.elim (Sum.elim ξ ξ') u)) (g' i))) =
          Sum.elim (Sum.elim u y) ξ' := by funext i; rcases i with (e | e) | j <;> rfl
      simp only [hF, hW₂, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, b1, b2]
      simp only [id, g₀, Sum.elim_inr]
      ring
    have hFm : Measurable fun ζ : (J ⊕ J') ⊕ E → X ↦ F (Sum.elim (Sum.elim x y) ζ) := by
      refine (Finset.measurable_prod _ fun c _ ↦ a4.measurable c 0).comp ?_
      refine Measurable.of_eval fun i ↦ ?_
      rcases i with (e | e) | j
      exacts [measurable_const, measurable_const, measurable_pi_apply j]
    have hFb : ∀ ζ, ‖F ζ‖ ≤ ∏ _c : (C ⊕ C') ⊕ P, Real.exp c₀ := fun ζ ↦ by
      rw [Real.norm_of_nonneg (prod_nonneg fun c _ ↦ (a4.pos c 0 ζ).le)]
      exact prod_le_prod₀ (fun c _ ↦ (a4.pos c 0 ζ).le) fun c _ ↦ (a4.mem c 0 ζ).2
    beta_reduce
    rw [integral_comp_links hπ]
    swap
    · refine Measurable.aestronglyMeasurable ?_
      exact (hKm.comp (measurable_const.prodMk measurable_id)).mul
        ((Finset.measurable_prod _ fun p _ ↦ hf.measurable p 0).mul
          (hKm'.comp (measurable_id.prodMk measurable_const)))
    change _ = ∫ ζ, F (Sum.elim (Sum.elim x y) ζ) ∂Measure.pi fun _ : (J ⊕ J') ⊕ E ↦ ν
    rw [integral_pi_sum (Integrable.of_bound hFm.aestronglyMeasurable _ (.of_forall fun ζ ↦ hFb _))]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    beta_reduce
    have hm2 : Measurable fun ξ : J ⊕ J' → X ↦
        F (Sum.elim (Sum.elim x y) (Sum.elim ξ u)) := by
      refine hFm.comp (Measurable.of_eval fun i ↦ ?_)
      rcases i with j | e
      exacts [measurable_pi_apply j, measurable_const]
    rw [integral_pi_sum (Integrable.of_bound hm2.aestronglyMeasurable _ (.of_forall fun ζ ↦ hFb _))]
    simp only [hFe]
    rw [hK, hK']
    simp only [integral_mul_const, integral_const_mul]

variable [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)

/-- **The area law for a cell kernel.** Let `b_e` be maps of `Y` that lift to maps `a_e` of `X`
commuting with `τ`, let `Φ`, `|Φ| ≤ M`, be a function of the links in `S` with the charge `d(e)`,
such that at least `A` of the `p` are needed to compensate the charge. For small `c₀` the integral
of `K(x, b(x)) Φ(x)` is at most `M r^A 2^{|S|}` times that of `K(x, b(x))`. -/
theorem IsCellKernel.norm_integral_le (hτ : MeasurePreserving τ ν ν) (hπ : MeasurePreserving π ν μ)
    (hπτ : ∀ x, π (τ x) = z (π x)) {K : (E → Y) → (E → Y) → ℝ}
    (h : IsCellKernel ν π τ bd c₀ k₀ k l K) (hKm : Measurable (Function.uncurry K)) (hc0 : 0 ≤ c₀)
    {a : E → X → X} (ha : ∀ e, Measurable (a e)) (haτ : ∀ e x, a e (τ x) = τ (a e x))
    {b : E → Y → Y} (hb : ∀ e, Measurable (b e)) (hab : ∀ e x, π (a e x) = b e (π x))
    {Φ : (E → Y) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ x, ‖Φ x‖ ≤ M) {d : E → ZMod m}
    (hd : ∀ e x, Φ (twistAt z e x) = AddChar.zmodChar m hζ.pow_eq_one (d e) * Φ x) {S : Finset E}
    (hS : ∀ x y, (∀ e ∈ S, x e = y e) → Φ x = Φ y) {A : ℕ}
    (hA : ∀ j : P → ZMod m, (∀ e, d e + ∑ p, j p * bd p e = 0) → A ≤ #{p | j p ≠ 0}) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hk : 2 * k₀ ≤ k)
    (hcond : (Real.exp c₀ * (1 + m * ((Real.exp c₀ - 1) * 2 ^ l / r))) ^ k ≤ 2) :
    ‖∫ x, K x (fun e ↦ b e (x e)) • Φ x ∂Measure.pi (fun _ : E ↦ μ)‖ ≤
      M * (r ^ A * 2 ^ #S) * ∫ x, K x (fun e ↦ b e (x e)) ∂Measure.pi (fun _ : E ↦ μ) := by
  classical
  obtain ⟨J, _, _, C, _, _, col, lab, T, W, hW, hT₀, hT, hl, hK⟩ := h
  let g : (E ⊕ E) ⊕ J → J ⊕ E := Sum.elim (Sum.elim .inr .inr) .inl
  let α : (E ⊕ E) ⊕ J → X → X := Sum.elim (Sum.elim (fun _ ↦ id) a) fun _ ↦ id
  let col₂ : J ⊕ E → E := Sum.elim col id
  have a1 := hW.comap g (α := α)
    (by rintro ((e | e) | j); exacts [measurable_id, ha e, measurable_id])
    (by rintro ((e | e) | j) x; exacts [rfl, haτ e x, rfl]) (col' := col₂)
    (by rintro ((e | e) | j) <;> rfl)
  set W₂ : C → ZMod m → (J ⊕ E → X) → ℝ := fun c j x ↦ W c j fun i ↦ α i (x (g i)) with hW₂
  have hcoup := a1.isColouredCoupling hζ (μ := fun _ ↦ ν) fun _ ↦ hτ
  have hmap : Measurable fun x : E → Y ↦ (x, fun e ↦ b e (x e)) :=
    measurable_id.prodMk (Measurable.of_eval fun e ↦ (hb e).comp (measurable_pi_apply e))
  -- the integrals over all variables
  have hint : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
      {f : (E → Y) → F}, Measurable f → ∀ B : ℝ, (∀ x, ‖f x‖ ≤ B) →
      ∫ x, K x (fun e ↦ b e (x e)) • f x ∂Measure.pi (fun _ : E ↦ μ) =
        ∫ ζ : J ⊕ E → X, (∏ c, W₂ c 0 ζ) • f (fun e ↦ π (ζ (.inr e)))
          ∂Measure.pi fun _ : J ⊕ E ↦ ν := by
    intro F _ _ _ _ _ _ f hf B hB
    have b1 : Measurable fun ζ : J ⊕ E → X ↦ f fun e ↦ π (ζ (.inr e)) := by
      refine hf.comp (Measurable.of_eval fun e ↦ hπ.measurable.comp (measurable_pi_apply _))
    have b2 := a1.integrable_prod (ν := ν)
    have b4 : Integrable (fun ζ : J ⊕ E → X ↦ (∏ c, W₂ c 0 ζ) • f fun e ↦ π (ζ (.inr e)))
        (Measure.pi fun _ ↦ ν) :=
      b2.smul_bdd B b1.aestronglyMeasurable (.of_forall fun ζ ↦ hB _)
    have b5 : Measurable fun x : E → Y ↦ K x (fun e ↦ b e (x e)) • f x := (hKm.comp hmap).smul hf
    rw [integral_pi_sum b4,
      integral_comp_links hπ b5.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    beta_reduce
    simp only [Sum.elim_inr]
    rw [integral_smul_const]
    congr 1
    have b3 := hK u fun e ↦ a e (u e)
    simp only [hab] at b3
    rw [b3]
    refine integral_congr_ae (.of_forall fun ξ ↦ Finset.prod_congr rfl fun c _ ↦ ?_)
    refine congrArg (W c 0) ?_
    funext i
    rcases i with (e | e) | j <;> rfl
  have h1 := hint hΦ M hM
  have h2 := hint (F := ℝ) (f := fun _ ↦ 1) measurable_const 1 (by simp)
  simp only [smul_eq_mul, mul_one] at h2
  rw [h1, h2]
  have hdeg : ∀ i : J ⊕ E, #{c | i ∈ (T c).image g} ≤ k := fun i ↦ by
    refine (card_filter_mem_image_le g T i).trans ?_
    rcases i with j | e
    · have h3 := hT j
      simpa [Fintype.sum_sum_type, g] using h3
    · have h3 := hT₀ (.inl e)
      have h4 := hT₀ (.inr e)
      simp only [Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr, reduceCtorEq,
        Sum.inr.injEq, ite_false, sum_const_zero, sum_ite_eq', mem_univ, ite_true, add_zero]
      omega
  have key := hcoup.norm_integral_mul_surface_le hr0 hr1 one_le_two
    (by linarith [Real.one_le_exp hc0]) (Real.one_le_exp hc0) hdeg
    (fun c ↦ card_image_le.trans (hl c)) (by rw [ZMod.card]; exact hcond) _ univ le_rfl
    (S.image Sum.inr) (S.image Sum.inr) subset_rfl (fun _ _ _ _ hi ↦ hi)
    (fun ζ ↦ Φ fun e ↦ π (ζ (.inr e))) d A M
    (hΦ.comp (Measurable.of_eval fun e ↦ hπ.measurable.comp (measurable_pi_apply _)))
    (fun ζ ↦ hM _) (fun e ζ ↦ by
      rw [← hd]
      congr 1
      funext e'
      by_cases h3 : e' = e
      · subst h3
        simp [twistOn, twistAt, col₂, hπτ]
      · simp [twistOn, twistAt, col₂, h3])
    (fun ζ ζ' h3 ↦ hS _ _ fun e he ↦ by rw [h3 _ (mem_image_of_mem _ he)])
    (fun j hj ↦ by
      -- the cells of one plaquette
      have h3 := hA (fun p ↦ ∑ c, if lab c = some p then j c else 0) fun e ↦ by
        refine Eq.trans (congrArg _ ?_) (hj e)
        simp only [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun c _ ↦ ?_
        rcases h4 : lab c with _ | p
        · simp [cellCharge, h4]
        · simp [cellCharge, h4, ite_mul]
      refine h3.trans ?_
      have h4 : ∀ p ∈ (univ.filter fun p ↦ (∑ c, if lab c = some p then j c else 0) ≠ 0),
          ∃ c, lab c = some p ∧ j c ≠ 0 := fun p hp ↦ by
        by_contra! h5
        refine (mem_filter.1 hp).2 (sum_eq_zero fun c _ ↦ ?_)
        split_ifs with h6
        exacts [h5 c h6, rfl]
      have h5 : (univ.filter fun p ↦ (∑ c, if lab c = some p then j c else 0) ≠ 0).map
          Function.Embedding.some ⊆ (univ.filter fun c ↦ j c ≠ 0).image lab := fun o ho ↦ by
        obtain ⟨p, hp, rfl⟩ := mem_map.1 ho
        obtain ⟨c, hc, hjc⟩ := h4 p hp
        exact mem_image.2 ⟨c, mem_filter.2 ⟨mem_univ _, hjc⟩, hc⟩
      have h6 := (card_le_card h5).trans card_image_le
      rwa [card_map] at h6)
  rw [card_image_of_injective _ Sum.inr_injective] at key
  refine le_trans (le_of_eq ?_) key
  refine congrArg _ (integral_congr_ae (.of_forall fun ζ ↦ ?_))
  beta_reduce
  rw [Complex.real_smul, mul_comm]

end Kernels

/-! ### Slabs: paths as functions of independent variables -/

section Slab

/-- Iterates of a map of finite order. -/
theorem iterate_mod_of_iterate_eq_id {Z : Type*} {τ : Z → Z} {m : ℕ} (h : τ^[m] = id) (n : ℕ) :
    τ^[n % m] = τ^[n] := by
  conv_rhs => rw [← Nat.mod_add_div n m, Function.iterate_add, Function.iterate_mul, h,
    Function.iterate_id, Function.comp_id]

/-- The independent variable of a path: a number in `[0, 1]` and an element of `ℤ/m`. -/
abbrev Seed (m : ℕ) : Type := unitInterval × ZMod m

/-- The law of the seeds. -/
def seedLaw (m : ℕ) : Measure (Seed m) :=
  (volume : Measure unitInterval).prod (ProbabilityTheory.uniformOn (Set.univ : Set (ZMod m)))

variable {m : ℕ} [NeZero m]

instance : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (ZMod m))) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

instance : IsProbabilityMeasure (seedLaw m) := by
  rw [seedLaw]
  infer_instance

/-- The shift of the second component of a seed. -/
def seedShift (h : Seed m) : Seed m := (h.1, h.2 + 1)

theorem measurePreserving_seedShift : MeasurePreserving (seedShift (m := m)) (seedLaw m)
    (seedLaw m) := by
  have h1 : MeasurePreserving (fun i : ZMod m ↦ i + 1)
      (ProbabilityTheory.uniformOn (Set.univ : Set (ZMod m)))
      (ProbabilityTheory.uniformOn (Set.univ : Set (ZMod m))) := by
    refine ⟨.of_discrete, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply .of_discrete .of_discrete, ProbabilityTheory.uniformOn_univ,
      ProbabilityTheory.uniformOn_univ, ← Set.image_add_right',
      Measure.count_injective_image (add_left_injective _)]
  exact (MeasurePreserving.id (volume : Measure unitInterval)).prod h1

variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]

/-- **Paths as functions of independent variables.** Let the paths between `x` and `y` have the
density `k(x, y, ω) / q(x, y)`, invariant under maps `z` and `τ` with `z^m = 1`, `τ^m = 1`. There is
a measurable function `G(x, y, h)` of a seed `h` with this law and with
`G(z x, z y, h') = τ G(x, y, h)` for the shifted seed `h'`. -/
theorem exists_equivariant_sampler {z : Y → Y} (hz : Measurable z) (hzm : z^[m] = id) {τ : Ω → Ω}
    (hτ : MeasurePreserving τ ρ ρ) (hτm : τ^[m] = id) {k : Y → Y → Ω → ℝ}
    (hk : Measurable fun p : Y × Y × Ω ↦ k p.1 p.2.1 p.2.2) (hk0 : ∀ x y ω, 0 ≤ k x y ω)
    (hkC : ∃ C, ∀ x y ω, k x y ω ≤ C) (hkz : ∀ x y ω, k (z x) (z y) (τ ω) = k x y ω)
    {q : Y → Y → ℝ} (hq : ∀ x y, ∫ ω, k x y ω ∂ρ = q x y) (hq0 : ∀ x y, 0 < q x y)
    (hqm : Measurable (Function.uncurry q)) (hqz : ∀ x y, q (z x) (z y) = q x y) :
    ∃ G : Y → Y → Seed m → Ω, (Measurable fun p : (Y × Y) × Seed m ↦ G p.1.1 p.1.2 p.2) ∧
      (∀ x y h, G (z x) (z y) (seedShift h) = τ (G x y h)) ∧
      ∀ x y, (seedLaw m).map (G x y) = ρ.withDensity fun ω ↦ ENNReal.ofReal (k x y ω / q x y) := by
  obtain ⟨C, hC⟩ := hkC
  set dens : Y × Y → Ω → ENNReal := fun p ω ↦ ENNReal.ofReal (k p.1 p.2 ω / q p.1 p.2) with hdens
  have hdm : Measurable (Function.uncurry dens) := by
    have h1 : Measurable fun p : (Y × Y) × Ω ↦ (p.1.1, p.1.2, p.2) := by fun_prop
    exact ((hk.comp h1).div (hqm.comp measurable_fst)).ennreal_ofReal
  have hkm : ∀ x y, Measurable (k x y) := fun x y ↦
    hk.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hdm' : ∀ p, Measurable (dens p) := fun p ↦ hdm.comp (measurable_const.prodMk measurable_id)
  set κ : ProbabilityTheory.Kernel (Y × Y) Ω :=
    (ProbabilityTheory.Kernel.const (Y × Y) ρ).withDensity dens with hκ
  have hκa : ∀ p, κ p = ρ.withDensity (dens p) := fun p ↦ by
    rw [hκ, ProbabilityTheory.Kernel.withDensity_apply _ hdm, ProbabilityTheory.Kernel.const_apply]
  have hmark : ProbabilityTheory.IsMarkovKernel κ := ⟨fun p ↦ ⟨by
    rw [hκa, withDensity_apply _ .univ, Measure.restrict_univ, hdens]
    rw [← ofReal_integral_eq_lintegral_ofReal, integral_div, hq, div_self (hq0 _ _).ne',
      ENNReal.ofReal_one]
    · refine (Integrable.of_bound (C := C) (hkm _ _).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)).div_const _
      rw [Real.norm_of_nonneg (hk0 _ _ _)]
      exact hC _ _ _
    · exact .of_forall fun ω ↦ div_nonneg (hk0 _ _ _) (hq0 _ _).le⟩⟩
  have : Nonempty Ω := ρ.nonempty_of_neZero
  obtain ⟨f, hf, hfκ⟩ := κ.exists_measurable_map_eq_unitInterval
  have hfm : ∀ a, Measurable (f a) := fun a ↦ hf.of_uncurry_left
  -- the action of the maps on the kernel
  have hκz : ∀ x y, (κ (x, y)).map τ = κ (z x, z y) := fun x y ↦ by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hτ.measurable hs, hκa, hκa, withDensity_apply _ (hτ.measurable hs),
      withDensity_apply _ hs, ← hτ.setLIntegral_comp_preimage hs (hdm' _)]
    refine lintegral_congr fun ω ↦ ?_
    simp only [hdens, hkz, hqz]
  have hκn : ∀ n x y, (κ (x, y)).map τ^[n] = κ (z^[n] x, z^[n] y) := fun n ↦ by
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [Function.iterate_succ', ← Measure.map_map hτ.measurable (hτ.measurable.iterate n), ih,
        hκz,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  set G : Y → Y → Seed m → Ω := fun x y h ↦
    τ^[h.2.val] (f (z^[(-h.2).val] x, z^[(-h.2).val] y) h.1) with hG
  have hval : ∀ i : ZMod m, ((i + 1).val) = (i.val + 1) % m := fun i ↦ by
    rw [ZMod.val_add, Nat.add_mod, ZMod.val_one_eq_one_mod, Nat.mod_mod, ← Nat.add_mod]
  have hneg : ∀ (i : ZMod m) (x : Y), z^[(-(i + 1)).val] (z x) = z^[(-i).val] x := fun i x ↦ by
    have h1 : (-i).val = ((-(i + 1)).val + 1) % m := by rw [← hval]; congr 1; ring
    rw [h1, iterate_mod_of_iterate_eq_id hzm, Function.iterate_succ_apply]
  refine ⟨G, ?_, fun x y h ↦ ?_, fun x y ↦ ?_⟩
  · -- measurable
    have h1 : Measurable fun p : ZMod m × ((Y × Y) × unitInterval) ↦
        τ^[p.1.val] (f (z^[(-p.1).val] p.2.1.1, z^[(-p.1).val] p.2.1.2) p.2.2) := by
      refine measurable_from_prod_countable_right fun i ↦ ?_
      have h2 : Measurable fun p : (Y × Y) × unitInterval ↦
          ((z^[(-i).val] p.1.1, z^[(-i).val] p.1.2), p.2) :=
        (((hz.iterate _).comp (measurable_fst.comp measurable_fst)).prodMk
          ((hz.iterate _).comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
      have h3 := (hτ.measurable.iterate i.val).comp (hf.comp h2)
      exact h3
    exact h1.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  · simp only [hG, seedShift, hneg]
    rw [hval, iterate_mod_of_iterate_eq_id hτm, Function.iterate_succ_apply']
  · -- the law
    have hGm : Measurable (G x y) := by
      have h1 : Measurable fun p : ZMod m × unitInterval ↦ G x y (p.2, p.1) := by
        refine measurable_from_prod_countable_right fun i ↦ ?_
        have h2 := (hτ.measurable.iterate i.val).comp (hfm (z^[(-i).val] x, z^[(-i).val] y))
        exact h2
      exact h1.comp (measurable_snd.prodMk measurable_fst)
    have h1 : ∀ i : ZMod m, (volume : Measure unitInterval).map (fun t ↦ G x y (t, i)) =
        κ (x, y) := fun i ↦ by
      have h2 : (fun t ↦ G x y (t, i)) = τ^[i.val] ∘ f (z^[(-i).val] x, z^[(-i).val] y) := rfl
      rw [h2, ← Measure.map_map (hτ.measurable.iterate _)
        (hfm _), hfκ, hκn]
      have h3 : ∀ u, z^[i.val] (z^[(-i).val] u) = u := fun u ↦ by
        rw [← Function.iterate_add_apply, ← iterate_mod_of_iterate_eq_id hzm, ← ZMod.val_add,
          add_neg_cancel, ZMod.val_zero, Function.iterate_zero, id]
      rw [h3, h3]
    rw [← hκa (x, y)]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hGm hs, seedLaw, Measure.prod_apply_symm (hGm hs)]
    have h4 : ∀ i : ZMod m, (volume : Measure unitInterval) ((fun t ↦ (t, i)) ⁻¹' (G x y ⁻¹' s)) =
        κ (x, y) s := fun i ↦ by
      have h5 : Measurable fun t : unitInterval ↦ (t, i) := measurable_id.prodMk measurable_const
      have h6 : Measurable fun t : unitInterval ↦ G x y (t, i) := hGm.comp h5
      rw [← h1 i, Measure.map_apply h6 hs]
      rfl
    simp only [h4, lintegral_const, measure_univ, mul_one]

variable {E : Type v} [Fintype E] [DecidableEq E] {P : Type w} [Fintype P] [DecidableEq P]

/-- **A slab is a cell kernel.** Let a kernel be given by paths with charges, let the integrals
`q_e` of the weights of the paths and the magnetic factors be between `e^{-c₀}` and `e^{c₀}`. The
cells are the links, with the functions `q_e`, and the plaquettes. -/
theorem IsChargedPathKernel.isCellKernel {Y : Type u} [MeasurableSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {z : Y → Y} (hz : Measurable z) (hzm : z^[m] = id) {T : P → Finset E}
    {bd : P → E → ZMod m} {q : E → Y → Y → ℝ} {c : P → ℝ} {K : (E → Y) → (E → Y) → ℝ}
    (h : IsChargedPathKernel z T bd q c K) (hqm : ∀ e, Measurable (Function.uncurry (q e))) {c₀ : ℝ}
    (hc : ∀ p, c p ≤ c₀) (hq : ∀ e x y, Real.exp (-c₀) ≤ q e x y ∧ q e x y ≤ Real.exp c₀)
    {κ l : ℕ} (hκ : ∀ e, #{p | e ∈ T p} ≤ κ) (hT : ∀ p, #(T p) ≤ l) :
    IsCellKernel (μ.prod (seedLaw m)) Prod.fst (Prod.map z seedShift) bd c₀ (κ + 1) κ
      (3 * l + 2) K := by
  classical
  obtain ⟨Ω, _, _, ρ, _, τ, k, f, hτ, hτm, hkq, hk, hk0, ⟨C, hC⟩, hkz, hf, hK⟩ := h
  have hq0 : ∀ e x y, 0 < q e x y := fun e x y ↦ (Real.exp_pos _).trans_le (hq e x y).1
  have hqz : ∀ e x y, q e (z x) (z y) = q e x y := fun e x y ↦ by
    rw [← hkq, ← hkq]
    have h1 : AEStronglyMeasurable (k e (z x) (z y)) (ρ.map τ) := ((hk e).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    have h2 := integral_map hτ.measurable.aemeasurable h1
    rw [hτ.map_eq] at h2
    rw [h2]
    simp only [hkz]
  choose G hGm hGz hGl using fun e ↦ exists_equivariant_sampler hz hzm hτ hτm (hk e) (hk0 e)
    ⟨C, hC e⟩ (hkz e) (hkq e) (hq0 e) (hqm e) (hqz e)
  -- the paths as functions of the variables
  set path : ((E ⊕ E) ⊕ E → Y × Seed m) → E → Ω := fun ζ e ↦
    G e (ζ (.inl (.inl e))).1 (ζ (.inl (.inr e))).1 (ζ (.inr e)).2 with hpath
  have hpm : Measurable path := Measurable.of_eval fun e ↦ by
    have h1 : Measurable fun ζ : (E ⊕ E) ⊕ E → Y × Seed m ↦
        (((ζ (.inl (.inl e))).1, (ζ (.inl (.inr e))).1), (ζ (.inr e)).2) := by fun_prop
    exact (hGm e).comp h1
  let S : E ⊕ P → Finset ((E ⊕ E) ⊕ E) := Sum.elim (fun e ↦ {.inl (.inl e), .inl (.inr e)})
    fun p ↦ (T p).image (fun e ↦ .inl (.inl e)) ∪ ((T p).image (fun e ↦ .inl (.inr e)) ∪
      (T p).image .inr)
  let W : E ⊕ P → ZMod m → ((E ⊕ E) ⊕ E → Y × Seed m) → ℝ := Sum.elim
    (fun e _ ζ ↦ q e (ζ (.inl (.inl e))).1 (ζ (.inl (.inr e))).1) fun p j ζ ↦ f p j (path ζ)
  refine ⟨E, inferInstance, inferInstance, E ⊕ P, inferInstance, inferInstance, id,
    Sum.elim (fun _ ↦ none) some, S, W, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun x y ↦ ?_⟩
  · rintro (e | p) j
    · have h1 : Measurable fun ζ : (E ⊕ E) ⊕ E → Y × Seed m ↦
          ((ζ (.inl (.inl e))).1, (ζ (.inl (.inr e))).1) := by fun_prop
      exact (hqm e).comp h1
    · exact (hf.measurable p j).comp hpm
  · rintro (e | p) j ζ ζ' h1
    · change q e _ _ = q e _ _
      rw [h1 (.inl (.inl e)) (by simp [S]), h1 (.inl (.inr e)) (by simp [S])]
    · refine hf.local_eq p j _ _ fun e he ↦ ?_
      simp only [hpath]
      rw [h1 (.inl (.inl e)) (by simp [S, he]), h1 (.inl (.inr e)) (by simp [S, he]),
        h1 (.inr e) (by simp [S, he])]
  · rintro (e | p) j e' ζ
    · change q e _ _ = q e _ _
      by_cases h1 : e = e' <;> simp [twistOn, h1, hqz]
    · change f p j _ = f p (j + bd p e') _
      rw [← hf.twist]
      congr 1
      funext e
      by_cases h1 : e = e'
      · subst h1
        simp [twistOn, twistAt, hpath, hGz]
      · simp [twistOn, twistAt, hpath, h1]
  · rintro (e | p) j ζ
    · exact hq e _ _
    · exact ⟨(Real.exp_le_exp.2 (neg_le_neg (hc p))).trans (hf.mem p j _).1,
        (hf.mem p j _).2.trans (Real.exp_le_exp.2 (hc p))⟩
  · intro v
    rw [card_filter_sum, add_comm κ 1]
    refine add_le_add ?_ ?_
    · rcases v with e | e
      · refine (card_le_card (t := {e}) fun e' he' ↦ ?_).trans (card_singleton _).le
        simpa [S, eq_comm] using he'
      · refine (card_le_card (t := {e}) fun e' he' ↦ ?_).trans (card_singleton _).le
        simpa [S, eq_comm] using he'
    · rcases v with e | e
      · simpa [S] using hκ e
      · simpa [S] using hκ e
  · intro e
    rw [card_filter_sum]
    have h1 := hκ e
    simpa [S] using h1
  · rintro (e | p)
    · exact card_le_two.trans (by omega)
    · have h1 := hT p
      refine (card_union_le _ _).trans ((add_le_add card_image_le ((card_union_le _ _).trans
        (add_le_add card_image_le card_image_le))).trans ?_)
      omega
  · -- the integral over the paths
    set u : E → Y := fun e ↦ (x e).1 with hu
    set v : E → Y := fun e ↦ (y e).1 with hv
    set dens : E → Ω → ℝ := fun e ω ↦ k e (u e) (v e) ω / q e (u e) (v e) with hdens
    have hkm : ∀ e a b, Measurable (k e a b) := fun e a b ↦
      (hk e).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hdm : ∀ e, Measurable (dens e) := fun e ↦ (hkm e _ _).div_const _
    have hG1 : ∀ e, Measurable (G e (u e) (v e)) := fun e ↦ by
      have h1 : Measurable fun η : Seed m ↦ ((u e, v e), η) := by fun_prop
      exact (hGm e).comp h1
    have hGm' : ∀ e, Measurable fun η : Y × Seed m ↦ G e (u e) (v e) η.2 := fun e ↦
      (hG1 e).comp measurable_snd
    have hmap : ∀ e, (μ.prod (seedLaw m)).map (fun η ↦ G e (u e) (v e) η.2) =
        ρ.withDensity fun ω ↦ ENNReal.ofReal (dens e ω) := fun e ↦ by
      have h1 : (fun η : Y × Seed m ↦ G e (u e) (v e) η.2) = G e (u e) (v e) ∘ Prod.snd := rfl
      rw [h1, ← Measure.map_map (hG1 e) measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul, hGl]
    have hprob : ∀ e, IsProbabilityMeasure ((μ.prod (seedLaw m)).map
        fun η ↦ G e (u e) (v e) η.2) := fun e ↦
      Measure.isProbabilityMeasure_map_iff (hGm' e).aemeasurable |>.2 inferInstance
    have hsf : ∀ e, SigmaFinite (ρ.withDensity fun ω ↦ ENNReal.ofReal (dens e ω)) := fun e ↦ by
      rw [← hmap e]
      infer_instance
    have hpi : (Measure.pi fun _ : E ↦ μ.prod (seedLaw m)).map
        (fun ξ e ↦ G e (u e) (v e) (ξ e).2) =
          Measure.pi fun e ↦ ρ.withDensity fun ω ↦ ENNReal.ofReal (dens e ω) := by
      rw [Measure.pi_map_pi fun e ↦ (hGm' e).aemeasurable]
      simp only [hmap]
    have hFm : Measurable fun ω : E → Ω ↦ ∏ p, f p 0 ω :=
      Finset.measurable_prod _ fun p _ ↦ hf.measurable p 0
    have h1 := integral_map (μ := Measure.pi fun _ : E ↦ μ.prod (seedLaw m))
      (φ := fun ξ e ↦ G e (u e) (v e) (ξ e).2)
      (Measurable.of_eval fun e ↦ (hGm' e).comp (measurable_pi_apply e)).aemeasurable
      (hFm.aestronglyMeasurable)
    rw [hpi, integral_pi_withDensity hdm fun e ω ↦ div_nonneg (hk0 _ _ _ _) (hq0 _ _ _).le] at h1
    have h2 : ∀ ξ : E → Y × Seed m, ∏ c, W c 0 (Sum.elim (Sum.elim x y) ξ) =
        (∏ e, q e (u e) (v e)) * ∏ p, f p 0 fun e ↦ G e (u e) (v e) (ξ e).2 := fun ξ ↦
      Fintype.prod_sum_type _
    simp only [h2]
    rw [integral_const_mul, ← h1, ← integral_const_mul, hK]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    beta_reduce
    rw [smul_eq_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun e _ ↦ (mul_div_cancel₀ _ (hq0 _ _ _).ne').symm

/-- **The kernels of `(A B)^n A`, as cell kernels with constants that do not depend on `n`.** Let
`A` have a product kernel with the factors `q_e`, and let `B` be the multiplication by
`Π_p w_{p,0}`. Let a slab consist of `n + 1` steps, such that the kernels `Q_e` of the links after
`n + 1` steps are between `e^{-c₀}` and `e^{c₀}`, and also the magnetic factors of one slab. The
kernel of the product of `N + 1` slabs, with a product kernel `q₁` in front, is a cell kernel. -/
theorem HasKernel.exists_isCellKernel {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] {J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)} {A B : 𝓗 →L[ℂ] 𝓗}
    {z : Y → Y} (hzm : z^[m] = id) (hz : MeasurePreserving z μ μ) {T : P → Finset E}
    {bd : P → E → ZMod m}
    {q : E → Y → Y → ℝ} (hA : HasKernel J A fun x y ↦ ∏ e, q e (x e) (y e))
    (hq : ∀ e, Measurable (Function.uncurry (q e))) (hq0 : ∀ e x y, 0 ≤ q e x y)
    (hqC : ∃ C, ∀ e x y, q e x y ≤ C) (hqz : ∀ e x y, q e (z x) (z y) = q e x y)
    {w : P → ZMod m → (E → Y) → ℝ} {c : P → ℝ} (hw : IsChargedWeight z T bd c w)
    (hB : ∀ f, J (B f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ ((∏ p, w p 0 u : ℝ) : ℂ) * J f u)
    {Q Q' : ℕ → E → Y → Y → ℝ} (hQ0 : Q 0 = q)
    (hQ : ∀ n e x y, ∫ u, Q n e x u * q e u y ∂μ = Q (n + 1) e x y) {q₁ : E → Y → Y → ℝ}
    (hq₁ : ∀ e, Measurable (Function.uncurry (q₁ e))) {C₁ : ℝ} (hq₁C : ∀ x y : E → Y,
      |∏ e, q₁ e (x e) (y e)| ≤ C₁)
    (hQ'0 : ∀ e x y, ∫ u, q₁ e x u * q e u y ∂μ = Q' 0 e x y)
    (hQ' : ∀ n e x y, ∫ u, Q' n e x u * q e u y ∂μ = Q' (n + 1) e x y)
    (hQm : ∀ n e, Measurable (Function.uncurry (Q n e)))
    (hQ'm : ∀ n e, Measurable (Function.uncurry (Q' n e))) (hQ'p : ∀ e x y, 0 ≤ Q' 0 e x y)
    (hQ'C : ∃ C, ∀ e x y, Q' 0 e x y ≤ C) (hQ'z : ∀ e x y, Q' 0 e (z x) (z y) = Q' 0 e x y)
    {n : ℕ} {c₀ : ℝ} (hc : ∀ p, (n + 1) * c p ≤ c₀) (hcp : ∀ p, 0 ≤ c p)
    (hQc : ∀ e x y, Real.exp (-c₀) ≤ Q n e x y ∧ Q n e x y ≤ Real.exp c₀)
    (hQ'c : ∀ e x y, Real.exp (-c₀) ≤ Q' n e x y ∧ Q' n e x y ≤ Real.exp c₀)
    {κ l : ℕ} (hκ : ∀ e, #{p | e ∈ T p} ≤ κ) (hT : ∀ p, #(T p) ≤ l) (N : ℕ) :
    ∃ K, HasKernel J ((A * B) ^ (N * (n + 1) + n) * A) K ∧
      (Measurable (Function.uncurry fun x y : E → Y ↦
        ∫ v, (∏ e, q₁ e (x e) (v e)) * K v y ∂Measure.pi fun _ : E ↦ μ)) ∧
      IsCellKernel (μ.prod (seedLaw m)) Prod.fst (Prod.map z seedShift) bd c₀ (κ + 1) (3 * κ + 2)
        (3 * l + 2) fun x y ↦ ∫ v, (∏ e, q₁ e (x e) (v e)) * K v y ∂Measure.pi fun _ : E ↦ μ := by
  classical
  have hq₁m : Measurable (Function.uncurry fun x y : E → Y ↦ ∏ e, q₁ e (x e) (y e)) :=
    Finset.measurable_prod _ fun e _ ↦ by
      have h1 : Measurable fun a : (E → Y) × (E → Y) ↦ (a.1 e, a.2 e) := by fun_prop
      exact (hq₁ e).comp h1
  have hmeas : ∀ K : (E → Y) → (E → Y) → ℝ, Measurable (Function.uncurry K) →
      Measurable (Function.uncurry fun x y : E → Y ↦
        ∫ v, (∏ e, q₁ e (x e) (v e)) * K v y ∂Measure.pi fun _ : E ↦ μ) := fun K hK ↦ by
    have h1 : Measurable fun a : ((E → Y) × (E → Y)) × (E → Y) ↦
        (∏ e, q₁ e (a.1.1 e) (a.2 e)) * K a.2 a.1.2 := by
      have h2 : Measurable fun a : ((E → Y) × (E → Y)) × (E → Y) ↦ (a.1.1, a.2) := by fun_prop
      have h3 : Measurable fun a : ((E → Y) × (E → Y)) × (E → Y) ↦ (a.2, a.1.2) := by fun_prop
      exact (hq₁m.comp h2).mul (hK.comp h3)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have hc' : ∀ p, (n • c) p ≤ c₀ := fun p ↦ by
    have h1 := hc p
    have h2 := hcp p
    rw [Pi.smul_apply, nsmul_eq_mul]
    linarith
  have hc1 : ∀ p, c p ≤ c₀ := fun p ↦ by
    have h1 := hc p
    have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hcp p)
    linarith
  -- one slab
  obtain ⟨K₁, hK₁, hp, hp'⟩ := hA.exists_isChargedPathKernel hzm hz hq hq0 hqC hqz hw hB hQ0 hQ
    hq₁ hq₁C hQ'0 hQ' (hQ'm 0) hQ'p hQ'C hQ'z n
  have hslab := (hp.isCellKernel (μ := μ) hz.measurable hzm (hQm n) hc' hQc hκ hT).mono
    (by omega : κ ≤ 3 * κ + 2) le_rfl
  have hslab' := (hp'.isCellKernel (μ := μ) hz.measurable hzm (hQ'm n) hc' hQ'c hκ hT).mono
    (by omega : κ ≤ 3 * κ + 2) le_rfl
  induction N with
  | zero => exact ⟨K₁, by simpa using hK₁, hmeas _ hK₁.measurable, hslab'⟩
  | succ N ih =>
    obtain ⟨K, hK, hKm, hKc⟩ := ih
    have hbd : ∀ u, |∏ p, w p 0 u| ≤ ∏ p, Real.exp (c p) := fun u ↦ by
      rw [abs_of_nonneg (Finset.prod_nonneg fun p _ ↦ (hw.pos p 0 u).le)]
      exact Finset.prod_le_prod₀ (fun p _ ↦ (hw.pos p 0 u).le) fun p _ ↦ (hw.mem p 0 u).2
    have h1 := hK.mul hK₁ (b := fun u ↦ ∏ p, w p 0 u) (C := ∏ p, Real.exp (c p))
      (Finset.measurable_prod _ fun p _ ↦ hw.measurable p 0) hbd hB
    have h2 : (A * B) ^ ((N + 1) * (n + 1) + n) * A =
        (A * B) ^ (N * (n + 1) + n) * A * B * ((A * B) ^ n * A) := by
      rw [show (N + 1) * (n + 1) + n = (N * (n + 1) + n) + 1 + n by ring, pow_add, pow_succ]
      simp only [mul_assoc]
    rw [← h2] at h1
    refine ⟨_, h1, hmeas _ h1.measurable, ?_⟩
    have h3 := hKc.comp (μ := μ) (z := z) measurePreserving_fst (fun x ↦ rfl) hslab
      hKm hK₁.measurable hw hc1 hκ
      (fun p ↦ (hT p).trans (by omega)) (by omega)
    convert h3 using 3 with x y
    obtain ⟨C, hC⟩ := hK.bounded
    obtain ⟨C', hC'⟩ := hK₁.bounded
    have h4 : Measurable fun u : E → Y ↦ (u, y) := measurable_id.prodMk measurable_const
    refine integral_kernel_assoc hq₁m hK.measurable (Measurable.mul
      (Finset.measurable_prod _ fun p _ ↦ hw.measurable p 0) (hK₁.measurable.comp h4)) hq₁C hC
      (R := (∏ p, Real.exp (c p)) * C') (fun u ↦ ?_) x
    change |(∏ p, w p 0 u) * K₁ u y| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hbd u) (hC' _ _) (abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)

end Slab

end LGT

end
