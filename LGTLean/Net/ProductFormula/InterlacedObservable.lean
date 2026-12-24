/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.OnSiteObservable
import LGTLean.Net.ProductFormula.SymmetryProtection

/-!
# Local observables in a digital simulation with interlaced symmetry transformations

Let `H = Σ_i D_i + Σ_a T_a` in a C*-algebra, with commuting on-site terms `D_i` of any size and
local terms `T_a`. In a digital simulation a unitary `R_n` that commutes with the `D_i` is applied
after every step. If the products `C_n = R_{n-1} ⋯ R_0` act on the terms with a period of `M` steps,
the simulation is one of the averaged Hamiltonian
`H̄ = Σ_i D_i + (1/M) Σ_{n<M} Σ_a C_n* T_a C_n`, from which the terms that violate a symmetry have
disappeared. This file bounds the error for a local observable, independently of the number of terms
and of the norms of the `D_i`. With `N` periods of steps of length `τ` and `T = N M τ`, for
`8 g γ M |τ| ≤ 1`, the error is at most

* `4 γ² (g + η) M |τ| |T| e^{8gγ|T|} ‖O‖ Σ_{a ∈ s} c_a` for any sequence
  (`ManyBody.norm_conjIsometry_interlaced_sub_flow_le_one`), and for the powers of one unitary with
  `H̄ = Σ_i D_i + Σ_{a ∉ t₀} T_a` (`ManyBody.norm_conjIsometry_rotated_sub_flow_le`);
* `16 γ³ (g + η)² (M τ)² |T| e^{8gγ|T|} ‖O‖ Σ_{a ∈ s} c_a` if the sequence of the `C_n` in a period
  is symmetric, `C_{M-1-n} = C_n`, and the factors of the step `M - 1 - n` are those of the step `n`
  in the opposite order (`ManyBody.norm_conjIsometry_interlaced_sub_flow_le_two`). So the number of
  steps for a given error grows with its inverse square root;
* `2 γ p! (2 (g + η) γ M |τ|)^p |T| e^{8gγ|T|} ‖O‖ Σ_{a ∈ s} c_a` if the steps of one period are
  together a formula of order `p` for `H̄` (`ManyBody.norm_conjIsometry_interlaced_sub_flow_le`).

Here `c_a ≥ ‖T_a‖`, `g` bounds the sum of the `c_b` related to a given term, `η` measures the
commutators of the `D_i` with one term, `γ` the weights of the formula, and `s` contains the terms
that do not commute with `O`.

*Proof.* In the rotated frame the steps of one period are product formulas for the different
Hamiltonians `H_n = Σ_i D_i + Σ_a C_n* T_a C_n`, with `Σ_n H_n / M = H̄`. Together they are one
product formula for `H̄` with the summands `H_n / M`, and the step `M τ`
(`ManyBody.norm_heisenberg_stepProd_pow_sub_le`, for any Hamiltonians `H_n` with the same `D_i`).
The error of a product formula for a local observable is that of
`ProductFormula.norm_heisenberg_onSite_productFormula_pow_sub_le`. The order one of the combined
formula is automatic, whatever the order of the single steps, and order two follows from symmetry.

The conservation of an observable that commutes with `H̄` is better controlled by
`LGTLean.Net.ProductFormula.SymmetryProtection`: there the time enters quadratically and not
exponentially.

This file mentions no gauge theory and belongs in QICLean.

*Source.* Simulations with interlaced symmetry transformations are due to Tran, Su, Carney and
Taylor, arXiv:2006.16248, `main-arxiv.tex`, lines 247–315, who bound the error of the evolution
operator (`lem:pf1finalbound`, lines 479–491). The bounds for local observables and the symmetric
sequences are not in the source.
-/

open Finset NormedSpace ProductFormula LGT.PeriodicAverage
open scoped Nat

namespace ManyBody

variable {A : Type*} [CStarAlgebra A]

section Average

variable {δ ι κ : Type*}

/-- A product of steps, each a product formula for its own summands, is one product formula. -/
theorem productFormula_flatten_eq_stepProd {κ' : Type*} (H : κ' → A) (f : ℕ → List (ℝ × κ')) (t : ℝ)
    (M : ℕ) : productFormula H ((List.range M).map f).flatten t =
      stepProd (fun n ↦ productFormula H (f n) t) M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, productFormula_append, ih,
      stepProd_succ]
    simp

/-- The weights of the joined lists. -/
theorem weight_flatten {κ' : Type*} [DecidableEq κ'] (f : ℕ → List (ℝ × κ')) (k : κ') (M : ℕ) :
    weight ((List.range M).map f).flatten k = ∑ n ∈ range M, weight (f n) k := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, weight_append, ih, sum_range_succ]
    simp

/-- The weights of a list whose groups are labelled by the step `n`. -/
theorem weight_map_pair {α : Type*} [DecidableEq α] [DecidableEq κ] (l : List (ℝ × κ)) (n m : α)
    (k : κ) : weight (l.map fun x ↦ (x.1, (n, x.2))) (m, k) = if n = m then weight l k else 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, weight_cons, ih, weight_cons]
    by_cases h : n = m <;> simp [h]

/-- Regrouping a sum over the terms of all steps. -/
private theorem sum_pair {α ι' E : Type*} [Fintype α] [Fintype ι'] [DecidableEq α] [DecidableEq κ]
    [AddCommMonoid E] (G : ι' → κ) (f : α → ι' → E) (n : α) (k : κ) :
    ∑ x : α × ι' with (x.1, G x.2) = (n, k), f x.1 x.2 = ∑ i with G i = k, f n i := by
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single n (fun m _ hm ↦ sum_eq_zero fun i _ ↦ by
    simp [hm]) (by simp), sum_filter]
  simp

private theorem inv_natCast_real_smul (M : ℕ) (x : A) : (M : ℝ)⁻¹ • x = (M : ℂ)⁻¹ • x := by
  rw [← Complex.coe_smul]; push_cast; rfl

private theorem sum_stage_smul {ι' : Type*} [Fintype ι'] [DecidableEq κ] {M : ℕ} (G : ι' → κ)
    (X : ℕ → ι' → A) (k : Fin M × κ) :
    ∑ x : Fin M × ι' with (x.1, G x.2) = k, (M : ℂ)⁻¹ • X x.1 x.2 =
      (M : ℂ)⁻¹ • ∑ i with G i = k.2, X k.1 i := by
  rw [smul_sum]
  exact sum_pair G (fun (n : Fin M) i ↦ (M : ℂ)⁻¹ • X n i) k.1 k.2

private theorem sum_stages_add [Fintype δ] [Fintype ι] {M : ℕ} [NeZero M] (D : δ → A)
    (T : ℕ → ι → A) : ∑ x : Fin M × δ, (M : ℂ)⁻¹ • D x.2 +
      ∑ x : Fin M × ι, (M : ℂ)⁻¹ • T x.1 x.2 =
        ∑ i, D i + ∑ a, (M : ℝ)⁻¹ • ∑ n ∈ range M, T n a := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [← smul_sum, sum_const, card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hMC, one_smul]
  · rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← smul_sum, inv_natCast_real_smul, Fin.sum_univ_eq_sum_range (fun n ↦ T n a)]

private theorem productFormula_stages {M : ℕ} [NeZero M] (H : ℕ → κ → A)
    (l : ℕ → List (ℝ × κ)) (t : ℝ) :
    productFormula (fun k : Fin M × κ ↦ (-Complex.I) • (M : ℂ)⁻¹ • H k.1 k.2)
      ((List.range M).map fun n ↦ (l n).map fun x ↦ (x.1, (Fin.ofNat M n, x.2))).flatten t =
      stepProd (fun n ↦ productFormula (fun k ↦ (-Complex.I) • H n k) (l n) (t / M)) M := by
  rw [productFormula_flatten_eq_stepProd]
  refine stepProd_congr fun n hn ↦ ?_
  simp only [productFormula_eq_prod, List.map_map, Function.comp_def]
  congr 2
  refine List.map_congr_left fun x _ ↦ ?_
  rw [← inv_natCast_real_smul, smul_comm _ (M : ℝ)⁻¹, smul_smul]
  simp only [Fin.ofNat, Nat.mod_eq_of_lt hn]
  congr 2
  ring

/-- The evolution of an element, written with complex multiples of the generator. -/
theorem flow_eq_exp (H O : A) (t : ℝ) : exp ((Complex.I * t) • H) * O *
    exp ((-Complex.I * t) • H) = flow H t O := by
  rw [flow, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul]
  push_cast
  rw [mul_comm Complex.I, mul_comm (-Complex.I), neg_mul, mul_neg]

private theorem adWord_stages {M : ℕ} (D : δ → A) (w : List (Fin M × δ)) (X : A) :
    adWord (fun x : Fin M × δ ↦ (M : ℂ)⁻¹ • D x.2) w ((M : ℂ)⁻¹ • X) =
      (M : ℂ)⁻¹ ^ (w.length + 1) • adWord D (w.map Prod.snd) X := by
  rw [adWord_smul_smul, adWord, adWord, List.foldr_map]

variable [Fintype δ] [Fintype ι] [Finite κ] [DecidableEq κ] {D : δ → A} {T : ℕ → ι → A}
  {gD : δ → κ} {gT : ι → κ} {r : ι → ι → Prop} [DecidableRel r] {m : ι → δ → Prop}

omit [Finite κ] in
/-- The average of the sums over the groups. -/
theorem smul_sum_fiberwise_eq_average [Fintype κ] {M : ℕ} (hM : 0 < M) :
    (M : ℝ)⁻¹ • ∑ n ∈ range M, ∑ k, (∑ i with gD i = k, D i + ∑ a with gT a = k, T n a) =
      ∑ i, D i + ∑ a, (M : ℝ)⁻¹ • ∑ n ∈ range M, T n a := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [sum_add_distrib, sum_fiberwise]
  rw [smul_add, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hM',
    one_smul, sum_comm, smul_sum]

/-- **Averaging in a digital simulation.** Let `H_n = Σ_i D_i + Σ_a T_{n,a}`, `n < M`, be
Hamiltonians in a C*-algebra with the same commuting terms `D_i`, let `𝒮_n(τ)` be a product formula
for parts of `H_n`, with weights at most `γ`, and let `𝒮_{M-1}(t/M) ⋯ 𝒮_0(t/M)` have order `p ≥ 1`
for the average `H̄ = Σ_i D_i + Σ_a (1/M) Σ_n T_{n,a}`. With the locality and the constants `c_a`,
`g`, `η` of `ProductFormula.norm_heisenberg_onSite_productFormula_pow_sub_le`, uniform in `n`, let
the terms outside `s` commute with `O`. If `8 g γ M |τ| ≤ 1`, then `N` periods, of the total time
`T = N M τ`, simulate the evolution of `O` generated by `H̄` with an error of at most
`2 γ p! (2 (g + η) γ M |τ|)^p |T| e^{8gγ|T|} ‖O‖ Σ_{a ∈ s} c_a`. -/
theorem norm_heisenberg_stepProd_pow_sub_le {M : ℕ} (hM : 0 < M)
    (hT : ∀ n k, IsSelfAdjoint (∑ a with gT a = k, T n a))
    (hDs : ∀ k, IsSelfAdjoint (∑ i with gD i = k, D i)) (hDD : ∀ i j, Commute (D i) (D j))
    (hc : ∀ n n' a b, ¬r a b → Commute (T n a) (T n' b)) (hr : ∀ a b, r a b → r b a)
    (hm : ∀ n a i, ¬m a i → Commute (T n a) (D i))
    (hrm : ∀ a b, ¬r a b → ∀ i, m a i → ∀ n, Commute (D i) (T n b)) {c : ι → ℝ} {d : ι → δ → ℝ}
    (hd : ∀ a i, 0 ≤ d a i) (hb : ∀ n a w, ‖adWord D w (T n a)‖ ≤ c a * (w.map (d a)).prod)
    {g η : ℝ} (hg : ∀ a, ∑ b with r a b, c b ≤ g) (hη : ∀ a, ∑ i, d a i ≤ η)
    {l : ℕ → List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ n k, weight (l n) k ≤ γ) {p : ℕ}
    (hp : 1 ≤ p)
    (hS : IsOrder (fun t ↦ stepProd (fun n ↦ productFormula (fun k ↦ (-Complex.I) •
        (∑ i with gD i = k, D i + ∑ a with gT a = k, T n a)) (l n) (t / M)) M)
      ((-Complex.I) • (∑ i, D i + ∑ a, (M : ℝ)⁻¹ • ∑ n ∈ range M, T n a)) p) {τ : ℝ} {N : ℕ}
    (hN : 8 * g * γ * (M * |τ|) ≤ 1) {O : A} {s : Finset ι}
    (hO : ∀ n, ∀ a ∉ s, Commute (T n a) O) (hDO : ∀ a ∉ s, ∀ i, m a i → Commute (D i) O) :
    ‖star (stepProd (fun n ↦ productFormula (fun k ↦ (-Complex.I) •
            (∑ i with gD i = k, D i + ∑ a with gT a = k, T n a)) (l n) τ) M ^ N) * O *
          stepProd (fun n ↦ productFormula (fun k ↦ (-Complex.I) •
            (∑ i with gD i = k, D i + ∑ a with gT a = k, T n a)) (l n) τ) M ^ N -
        flow (∑ i, D i + ∑ a, (M : ℝ)⁻¹ • ∑ n ∈ range M, T n a) (N * (M * τ)) O‖ ≤
      2 * γ * p ! * (2 * (g + η) * γ * (M * |τ|)) ^ p * (N * (M * |τ|)) *
        Real.exp (8 * g * γ * (N * (M * |τ|))) * (‖O‖ * ∑ a ∈ s, c a) := by
  classical
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp [flow]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have : NeZero M := ⟨hM.ne'⟩
  -- the terms of all steps
  let h' : Fin M × ι → A := fun x ↦ (M : ℂ)⁻¹ • T x.1 x.2
  let D' : Fin M × δ → A := fun x ↦ (M : ℂ)⁻¹ • D x.2
  let gT' : Fin M × ι → Fin M × κ := fun x ↦ (x.1, gT x.2)
  let gD' : Fin M × δ → Fin M × κ := fun x ↦ (x.1, gD x.2)
  let f : ℕ → List (ℝ × (Fin M × κ)) := fun n ↦ (l n).map fun x ↦ (x.1, (Fin.ofNat M n, x.2))
  let L := ((List.range M).map f).flatten
  have hsa : ∀ {x : A}, IsSelfAdjoint x → IsSelfAdjoint ((M : ℂ)⁻¹ • x) := fun hx ↦ by
    rw [← inv_natCast_real_smul]; exact (IsSelfAdjoint.all ((M : ℝ)⁻¹)).smul hx
  have hsumD : ∀ k, ∑ i with gD' i = k, D' i = (M : ℂ)⁻¹ • ∑ i with gD i = k.2, D i :=
    fun k ↦ sum_stage_smul gD (fun _ i ↦ D i) k
  have hsumT : ∀ k, ∑ i with gT' i = k, h' i = (M : ℂ)⁻¹ • ∑ i with gT i = k.2, T k.1 i :=
    fun k ↦ sum_stage_smul gT (fun n i ↦ T n i) k
  have hsum : ∑ i, D' i + ∑ a, h' a = ∑ i, D i + ∑ a, (M : ℝ)⁻¹ • ∑ n ∈ range M, T n a :=
    sum_stages_add D T
  -- the steps of one period as one product formula
  have hPF : ∀ t, productFormula (fun k ↦ (-Complex.I) •
      (∑ i with gD' i = k, D' i + ∑ a with gT' a = k, h' a)) L t =
      stepProd (fun n ↦ productFormula (fun k ↦ (-Complex.I) •
        (∑ i with gD i = k, D i + ∑ a with gT a = k, T n a)) (l n) (t / M)) M := fun t ↦ by
    simp only [hsumD, hsumT, ← smul_add]
    exact productFormula_stages (fun n k ↦ ∑ i with gD i = k, D i + ∑ a with gT a = k, T n a) l t
  have hPF' := funext hPF
  have key := norm_heisenberg_onSite_productFormula_pow_sub_le (h := h') (D := D') (grp := gT')
    (grpD := gD') (r := fun a b ↦ r a.2 b.2) (m := fun a i ↦ m a.2 i.2)
    (fun k ↦ by rw [hsumT]; exact hsa (hT _ _)) (fun k ↦ by rw [hsumD]; exact hsa (hDs _))
    (fun i j ↦ ((hDD _ _).smul_left _).smul_right _)
    (fun a b hab ↦ ((hc _ _ _ _ hab).smul_left _).smul_right _) (fun a b ↦ hr _ _)
    (fun a i hai ↦ ((hm _ _ _ hai).smul_left _).smul_right _)
    (fun a b hab i hi ↦ ((hrm _ _ hab _ hi _).smul_left _).smul_right _)
    (c := fun a ↦ (M : ℝ)⁻¹ * c a.2) (d := fun a i ↦ (M : ℝ)⁻¹ * d a.2 i.2)
    (fun a i ↦ mul_nonneg (by positivity) (hd _ _)) (fun a w ↦ ?_) (g := g) (δ := η) (fun a ↦ ?_)
    (fun a ↦ ?_) (l := L) hγ (fun k ↦ ?_) hp (by rw [hsum, hPF']; exact hS)
    (t := N * (M * τ)) hN0 ?_ (O := O) (s := univ ×ˢ s)
    (fun a ha ↦ (hO _ _ fun h ↦ ha (by simp [h])).smul_left _)
    (fun a ha i hi ↦ (hDO _ (fun h ↦ ha (by simp [h])) _ hi).smul_left _)
  · have h0 : (N : ℝ) * (M * τ) / N / M = τ := by
      rw [mul_div_cancel_left₀ _ hN'.ne', mul_div_cancel_left₀ _ hM'.ne']
    rw [hPF, hsum, flow_eq_exp, h0] at key
    refine key.trans_eq ?_
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, sum_product]
    simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hM'.ne', show ((N : ℝ) * (M * |τ|)) ^ (p + 1) / N ^ p =
      (M * |τ|) ^ p * (N * (M * |τ|)) by
        rw [pow_succ, mul_pow (N : ℝ), mul_assoc, mul_div_cancel_left₀ _ (pow_pos hN' p).ne'],
      mul_pow (2 * (g + η) * γ)]
    ring
  · -- nested commutators
    have h1 := adWord_stages (M := M) D w (T a.1 a.2)
    have h2 : (w.map fun i ↦ (M : ℝ)⁻¹ * d a.2 i.2).prod =
        (M : ℝ)⁻¹ ^ w.length * ((w.map Prod.snd).map (d a.2)).prod := by
      rw [List.prod_map_mul, List.map_const', List.prod_replicate, List.map_map]
      rfl
    refine (congrArg norm h1).trans_le ?_
    rw [h2, norm_smul, norm_pow, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (hb a.1 a.2 (w.map Prod.snd)) (by positivity)).trans_eq ?_
    ring
  · rw [sum_filter, Fintype.sum_prod_type]
    simp only [← mul_ite_zero]
    simp only [← mul_sum, ← sum_filter]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hM'.ne']
    exact hg a.2
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hM'.ne']
    exact hη a.2
  · obtain ⟨n, k⟩ := k
    rw [weight_flatten]
    simp only [f, weight_map_pair]
    rw [sum_eq_single (n : ℕ) (fun j hj hjn ↦ ite_eq_right fun h ↦ hjn ?_) (fun h ↦
      absurd (mem_range.2 n.isLt) h)]
    · split_ifs
      exacts [hl _ _, hγ]
    · rw [← h]
      simp [Fin.ofNat, Nat.mod_eq_of_lt (mem_range.1 hj)]
  · rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    have := mul_le_mul_of_nonneg_left hN hN'.le
    linarith

end Average

/-! ### The order of the steps of one period -/

section Order

variable {κ : Type*}

/-- The exponents of the steps of one period. -/
private noncomputable def stageExponents (H : ℕ → κ → A) (l : ℕ → List (ℝ × κ)) (M : ℕ) : List A :=
  ((List.range M).map fun n ↦ exponents (fun k ↦ (M : ℝ)⁻¹ • (-Complex.I) • H n k) (l n)).flatten

private theorem stepProd_productFormula_eq_expProd (H : ℕ → κ → A) (l : ℕ → List (ℝ × κ)) (M : ℕ) :
    (fun t ↦ stepProd (fun n ↦ productFormula (fun k ↦ (-Complex.I) • H n k) (l n) (t / M)) M) =
      expProd (stageExponents H l M) := by
  funext t
  have h1 : ∀ n, productFormula (fun k ↦ (-Complex.I) • H n k) (l n) (t / M) =
      expProd (exponents (fun k ↦ (M : ℝ)⁻¹ • (-Complex.I) • H n k) (l n)) t := fun n ↦ by
    rw [productFormula, div_eq_mul_inv, ← expProd_map_smul]
    congr 1
    simp only [exponents, List.map_map, Function.comp_def, smul_comm (M : ℝ)⁻¹]
  have h2 : ∀ (r : ℕ → List A) (m : ℕ), stepProd (fun n ↦ expProd (r n) t) m =
      expProd ((List.range m).map r).flatten t := fun r m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, expProd_append, ← ih,
        stepProd_succ]
      simp
  simp only [h1]
  exact h2 _ M

private theorem sum_exponents [Fintype κ] [DecidableEq κ] (B : κ → A) (l : List (ℝ × κ)) :
    (exponents B l).sum = ∑ k, (l.map fun x ↦ if x.2 = k then x.1 else 0).sum • B k := by
  induction l with
  | nil => simp
  | cons x l ih => simp [exponents_cons, ih, add_smul, sum_add_distrib, ite_smul]

/-- **The steps of one period are a formula of first order for the average.** Let `𝒮_n(t)`, `n < M`,
be product formulas for the sums `Σ_k H_{n,k}` with `Σ_{k_i = k} a_i = 1` for every `k`. Then
`𝒮_{M-1}(t/M) ⋯ 𝒮_0(t/M)` has order `1` for `(1/M) Σ_n Σ_k H_{n,k}`. -/
theorem isOrder_one_stepProd [Fintype κ] [DecidableEq κ] (H : ℕ → κ → A) (l : ℕ → List (ℝ × κ))
    (hl : ∀ n k, ((l n).map fun x ↦ if x.2 = k then x.1 else 0).sum = 1) (M : ℕ) :
    IsOrder (fun t ↦ stepProd
        (fun n ↦ productFormula (fun k ↦ (-Complex.I) • H n k) (l n) (t / M)) M)
      ((-Complex.I) • (M : ℝ)⁻¹ • ∑ n ∈ range M, ∑ k, H n k) 1 := by
  rw [stepProd_productFormula_eq_expProd, isOrder_one_iff, stageExponents, List.sum_flatten,
    List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Function.comp_def, sum_exponents, hl, one_smul]
  simp only [smul_sum, smul_comm (M : ℝ)⁻¹]

/-- **A symmetric period is a formula of second order for the average.** Let `𝒮_n(t)`, `n < M`, be
product formulas for the sums `Σ_k H_{n,k}`, with `H_{M-1-n,k} = H_{n,k}`, such that the factors of
`𝒮_{M-1-n}` are those of `𝒮_n` in the opposite order. Then `𝒮_{M-1}(t/M) ⋯ 𝒮_0(t/M)` has order `2`
for `(1/M) Σ_n Σ_k H_{n,k}`. -/
theorem isOrder_two_stepProd [Fintype κ] [DecidableEq κ] (H : ℕ → κ → A) (l : ℕ → List (ℝ × κ))
    (hl : ∀ n k, ((l n).map fun x ↦ if x.2 = k then x.1 else 0).sum = 1) (M : ℕ)
    (hH : ∀ n < M, H (M - 1 - n) = H n) (hlr : ∀ n < M, l (M - 1 - n) = (l n).reverse) :
    IsOrder (fun t ↦ stepProd
        (fun n ↦ productFormula (fun k ↦ (-Complex.I) • H n k) (l n) (t / M)) M)
      ((-Complex.I) • (M : ℝ)⁻¹ • ∑ n ∈ range M, ∑ k, H n k) 2 := by
  have h1 := isOrder_one_stepProd H l hl M
  rw [stepProd_productFormula_eq_expProd] at h1 ⊢
  have h2 : (stageExponents H l M).reverse = stageExponents H l M := by
    rw [stageExponents, List.reverse_flatten, List.map_map, ← List.map_reverse,
      List.range_eq_range', List.reverse_range', List.map_map, ← List.range_eq_range']
    congr 1
    refine List.map_congr_left fun n hn ↦ ?_
    have hn := List.mem_range.1 hn
    simp only [Function.comp_def, zero_add]
    rw [hH n hn, hlr n hn, exponents_reverse, List.reverse_reverse]
  refine h1.succ_of_symmetric (analyticAt_expProd _ 0) (fun t ↦ ?_) odd_one
  have h3 := expProd_mul_reverse_neg (stageExponents H l M) t
  rwa [h2] at h3

end Order

/-! ### Interlaced unitaries -/

section Interlaced

/-- A rotated product formula is the product formula of the rotated summands. -/
theorem conjIsometry_productFormula {κ : Type*} (C : unitary A) (H : κ → A) (l : List (ℝ × κ))
    (t : ℝ) : conjIsometry C (productFormula (fun k ↦ (-Complex.I) • H k) l t) =
      productFormula (fun k ↦ (-Complex.I) • conjIsometry C (H k)) l t := by
  have h1 : conjIsometry C 1 = 1 := conjIsometry_apply_of_commute (Commute.one_right _)
  induction l with
  | nil => simpa using h1
  | cons x l ih =>
    rw [← List.singleton_append, productFormula_append, conjIsometry_mul, ih,
      productFormula_append]
    congr 1
    simp only [productFormula, exponents_cons, exponents_nil, expProd_cons, expProd_nil, one_mul,
      conjIsometry_exp]
    simp only [← Complex.coe_smul, map_smul]

/-- Nested commutators with invariant elements of a rotated element. -/
theorem conjIsometry_adWord_of_commute {δ : Type*} {D : δ → A} {C : unitary A}
    (hC : ∀ i, Commute (C : A) (D i)) (w : List δ) (X : A) :
    adWord D w (conjIsometry C X) = conjIsometry C (adWord D w X) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [adWord_cons, ih, adWord_cons, conjIsometry_lie,
      conjIsometry_apply_of_commute (hC i)]

/-- Interlaced steps in the rotated frame, for unitaries. -/
theorem stepProd_unitary_mul (R S : ℕ → unitary A) {S' : ℕ → A}
    (hS' : ∀ n, S' n = conjIsometry (stepProd R n) (S n : A)) (N : ℕ) :
    ((stepProd (fun n ↦ R n * S n) N : unitary A) : A) =
      (stepProd R N : unitary A) * stepProd S' N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ((stepProd R N : unitary A) : A) * star ((stepProd R N : unitary A) : A) = 1 :=
      (Unitary.mem_iff.1 (stepProd R N).prop).2
    rw [stepProd_succ, stepProd_succ, stepProd_succ, Submonoid.coe_mul, Submonoid.coe_mul, ih, hS',
      conjIsometry_apply, Submonoid.coe_mul]
    simp only [mul_assoc]
    rw [← mul_assoc ((stepProd R N : unitary A) : A) (star _), h1, one_mul]

variable {δ ι κ : Type*} [Fintype δ] [Fintype ι] [Finite κ] [DecidableEq κ] {D : δ → A} {T : ι → A}
  {gD : δ → κ} {gT : ι → κ} {r : ι → ι → Prop} [DecidableRel r] {m : ι → δ → Prop}

/-- **Local observables in a digital simulation with interlaced unitaries.** Let the unitaries `R_n`
commute with the `D_i`, and let `C_n = R_{n-1} ⋯ R_0` act on the `T_a` with the period `M`. Let
`𝒮_n` be the step, of length `τ`, of a product formula for `H = Σ_i D_i + Σ_a T_a`, with the weights
at most `γ` and `𝒮_{n+M} = 𝒮_n`, such that the steps of one period have in the rotated frame the
order `p ≥ 1` for `H̄ = Σ_i D_i + Σ_a (1/M) Σ_{n<M} C_n* T_a C_n`. With the constants of
`ProductFormula.norm_heisenberg_onSite_productFormula_pow_sub_le`, `W = R_{NM-1} 𝒮_{NM-1} ⋯ R_0 𝒮_0`
and `T = N M τ`, if `8 g γ M |τ| ≤ 1`,
`‖W* O W - e^{iTH̄} (C_{NM}* O C_{NM}) e^{-iTH̄}‖ ≤
  2 γ p! (2 (g + η) γ M |τ|)^p |T| e^{8gγ|T|} ‖O‖ Σ_{a ∈ s} c_a`. -/
theorem norm_conjIsometry_interlaced_sub_flow_le (R : ℕ → unitary A)
    (hRD : ∀ n i, Commute (R n : A) (D i)) {M : ℕ} (hM : 0 < M)
    (hper : ∀ a n, conjIsometry (stepProd R (n + M)) (T a) = conjIsometry (stepProd R n) (T a))
    (hT : ∀ k, IsSelfAdjoint (∑ a with gT a = k, T a))
    (hDs : ∀ k, IsSelfAdjoint (∑ i with gD i = k, D i)) (hDD : ∀ i j, Commute (D i) (D j))
    (hc : ∀ n n' a b, ¬r a b →
      Commute (conjIsometry (stepProd R n) (T a)) (conjIsometry (stepProd R n') (T b)))
    (hr : ∀ a b, r a b → r b a) (hm : ∀ a i, ¬m a i → Commute (T a) (D i))
    (hrm : ∀ a b, ¬r a b → ∀ i, m a i → Commute (D i) (T b)) {c : ι → ℝ} {d : ι → δ → ℝ}
    (hd : ∀ a i, 0 ≤ d a i) (hb : ∀ a w, ‖adWord D w (T a)‖ ≤ c a * (w.map (d a)).prod)
    {g η : ℝ} (hg : ∀ a, ∑ b with r a b, c b ≤ g) (hη : ∀ a, ∑ i, d a i ≤ η)
    {l : ℕ → List (ℝ × κ)} (hlM : ∀ n, l (n + M) = l n) {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ n k, weight (l n) k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (fun t ↦ stepProd (fun n ↦ productFormula (fun k ↦ (-Complex.I) •
        (∑ i with gD i = k, D i + ∑ a with gT a = k, conjIsometry (stepProd R n) (T a))) (l n)
          (t / M)) M)
      ((-Complex.I) • (∑ i, D i + ∑ a, (M : ℝ)⁻¹ • ∑ n ∈ range M,
        conjIsometry (stepProd R n) (T a))) p) {τ : ℝ} {S : ℕ → unitary A}
    (hSl : ∀ n, (S n : A) = productFormula (fun k ↦ (-Complex.I) •
      (∑ i with gD i = k, D i + ∑ a with gT a = k, T a)) (l n) τ) {N : ℕ}
    (hN : 8 * g * γ * (M * |τ|) ≤ 1) {O : A} {s : Finset ι}
    (hO : ∀ n, ∀ a ∉ s, Commute (conjIsometry (stepProd R n) (T a))
      (conjIsometry (stepProd R (N * M)) O))
    (hDO : ∀ a ∉ s, ∀ i, m a i → Commute (D i) O) :
    ‖conjIsometry (stepProd (fun n ↦ R n * S n) (N * M)) O -
        flow (∑ i, D i + ∑ a, (M : ℝ)⁻¹ • ∑ n ∈ range M, conjIsometry (stepProd R n) (T a))
          (N * (M * τ)) (conjIsometry (stepProd R (N * M)) O)‖ ≤
      2 * γ * p ! * (2 * (g + η) * γ * (M * |τ|)) ^ p * (N * (M * |τ|)) *
        Real.exp (8 * g * γ * (N * (M * |τ|))) * (‖O‖ * ∑ a ∈ s, c a) := by
  have hC : ∀ n i, Commute ((stepProd R n : unitary A) : A) (D i) := fun n i ↦
    commute_stepProd (fun n ↦ hRD n i) n
  have hCD : ∀ n i, conjIsometry (stepProd R n) (D i) = D i := fun n i ↦
    conjIsometry_apply_of_commute (hC n i)
  set P : ℕ → A := fun n ↦ productFormula (fun k ↦ (-Complex.I) •
    (∑ i with gD i = k, D i + ∑ a with gT a = k, conjIsometry (stepProd R n) (T a))) (l n) τ with hP
  have hPS : ∀ n, P n = conjIsometry (stepProd R n) (S n : A) := fun n ↦ by
    simp only [hP, hSl, conjIsometry_productFormula, map_add, map_sum, hCD]
  have hPM : ∀ n, P (n + M) = P n := fun n ↦ by simp only [hP, hper, hlM]
  have hPN : ∀ N, stepProd P (N * M) = stepProd P M ^ N := fun N ↦ by
    have h1 : ∀ k n, P (k * M + n) = P n := fun k n ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [← ih, ← hPM (k * M + n)]; congr 1; ring
    induction N with
    | zero => simp
    | succ N ih => rw [Nat.succ_mul, stepProd_add, ih, pow_succ']; simp only [h1]
  have key := norm_heisenberg_stepProd_pow_sub_le (T := fun n a ↦ conjIsometry (stepProd R n) (T a))
    hM (fun n k ↦ by rw [← map_sum]; exact isSelfAdjoint_conjIsometry _ (hT k)) hDs hDD hc hr
    (fun n a i hai ↦ by simpa only [hCD] using (hm a i hai).conjIsometry (stepProd R n))
    (fun a b hab i hi n ↦ by simpa only [hCD] using (hrm a b hab i hi).conjIsometry (stepProd R n))
    hd (fun n a w ↦ by
      rw [conjIsometry_adWord_of_commute (hC n), LinearIsometryEquiv.norm_map]; exact hb a w)
    hg hη hγ hl hp hS (τ := τ) (N := N) hN hO
    (fun a ha i hi ↦ by simpa only [hCD] using (hDO a ha i hi).conjIsometry (stepProd R (N * M)))
  rw [LinearIsometryEquiv.norm_map] at key
  refine le_trans (le_of_eq ?_) key
  rw [conjIsometry_apply (stepProd (fun n ↦ R n * S n) (N * M)), stepProd_unitary_mul R S hPS, hPN,
    conjIsometry_apply (stepProd R (N * M)) O, star_mul]
  simp only [mul_assoc, hP]

variable (R : ℕ → unitary A)
    (hRD : ∀ n i, Commute (R n : A) (D i)) {M : ℕ} (hM : 0 < M)
    (hper : ∀ a n, conjIsometry (stepProd R (n + M)) (T a) = conjIsometry (stepProd R n) (T a))
    (hT : ∀ k, IsSelfAdjoint (∑ a with gT a = k, T a))
    (hDs : ∀ k, IsSelfAdjoint (∑ i with gD i = k, D i)) (hDD : ∀ i j, Commute (D i) (D j))
    (hc : ∀ n n' a b, ¬r a b →
      Commute (conjIsometry (stepProd R n) (T a)) (conjIsometry (stepProd R n') (T b)))
    (hr : ∀ a b, r a b → r b a) (hm : ∀ a i, ¬m a i → Commute (T a) (D i))
    (hrm : ∀ a b, ¬r a b → ∀ i, m a i → Commute (D i) (T b)) {c : ι → ℝ} {d : ι → δ → ℝ}
    (hd : ∀ a i, 0 ≤ d a i) (hb : ∀ a w, ‖adWord D w (T a)‖ ≤ c a * (w.map (d a)).prod)
    {g η : ℝ} (hg : ∀ a, ∑ b with r a b, c b ≤ g) (hη : ∀ a, ∑ i, d a i ≤ η)
    {l : ℕ → List (ℝ × κ)} (hlM : ∀ n, l (n + M) = l n)
    (hl1 : ∀ n k, ((l n).map fun x ↦ if x.2 = k then x.1 else 0).sum = 1) {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ n k, weight (l n) k ≤ γ) {τ : ℝ} {S : ℕ → unitary A}
    (hSl : ∀ n, (S n : A) = productFormula (fun k ↦ (-Complex.I) •
      (∑ i with gD i = k, D i + ∑ a with gT a = k, T a)) (l n) τ) {N : ℕ}
    (hN : 8 * g * γ * (M * |τ|) ≤ 1) {O : A} {s : Finset ι}
    (hO : ∀ n, ∀ a ∉ s, Commute (conjIsometry (stepProd R n) (T a))
      (conjIsometry (stepProd R (N * M)) O))
    (hDO : ∀ a ∉ s, ∀ i, m a i → Commute (D i) O)

include hRD hM hper hT hDs hDD hc hr hm hrm hd hb hg hη hlM hl1 hγ hl hSl hN hO hDO

/-- **Interlaced unitaries, any sequence.** In the situation of
`ManyBody.norm_conjIsometry_interlaced_sub_flow_le`, with `Σ_{k_i = k} a_i = 1` for the weights of
every step and group, no condition on the order is needed, and
`‖W* O W - e^{iTH̄} (C_{NM}* O C_{NM}) e^{-iTH̄}‖ ≤
  4 γ² (g + η) M |τ| |T| e^{8gγ|T|} ‖O‖ Σ_{a ∈ s} c_a`. -/
theorem norm_conjIsometry_interlaced_sub_flow_le_one :
    ‖conjIsometry (stepProd (fun n ↦ R n * S n) (N * M)) O -
        flow (∑ i, D i + ∑ a, (M : ℝ)⁻¹ • ∑ n ∈ range M, conjIsometry (stepProd R n) (T a))
          (N * (M * τ)) (conjIsometry (stepProd R (N * M)) O)‖ ≤
      4 * γ ^ 2 * (g + η) * (M * |τ|) * (N * (M * |τ|)) *
        Real.exp (8 * g * γ * (N * (M * |τ|))) * (‖O‖ * ∑ a ∈ s, c a) := by
  have := Fintype.ofFinite κ
  have h1 := isOrder_one_stepProd (fun n k ↦ ∑ i with gD i = k, D i +
    ∑ a with gT a = k, conjIsometry (stepProd R n) (T a)) l hl1 M
  rw [smul_sum_fiberwise_eq_average hM] at h1
  refine (norm_conjIsometry_interlaced_sub_flow_le R hRD hM hper hT hDs hDD hc hr hm hrm hd hb hg hη
    hlM hγ hl le_rfl h1 hSl hN hO hDO).trans_eq ?_
  rw [Nat.factorial_one, pow_one]
  push_cast
  ring

/-- **Interlaced unitaries, symmetric sequences.** Let `C_{M-1-n}` act on the terms as `C_n`, and
let the factors of `𝒮_{M-1-n}` be those of `𝒮_n` in the opposite order, for `n < M`. For example,
let `𝒮` be a symmetric formula, and apply a sequence of transformations forward and then backward.
Then the simulation has the second order, `‖W* O W - e^{iTH̄} (C_{NM}* O C_{NM}) e^{-iTH̄}‖ ≤ 16 γ³
(g + η)² (M τ)² |T| e^{8gγ|T|} ‖O‖ Σ_{a ∈ s} c_a`. -/
theorem norm_conjIsometry_interlaced_sub_flow_le_two
    (hRs : ∀ n < M, ∀ a, conjIsometry (stepProd R (M - 1 - n)) (T a) =
      conjIsometry (stepProd R n) (T a)) (hls : ∀ n < M, l (M - 1 - n) = (l n).reverse) :
    ‖conjIsometry (stepProd (fun n ↦ R n * S n) (N * M)) O -
        flow (∑ i, D i + ∑ a, (M : ℝ)⁻¹ • ∑ n ∈ range M, conjIsometry (stepProd R n) (T a))
          (N * (M * τ)) (conjIsometry (stepProd R (N * M)) O)‖ ≤
      16 * γ ^ 3 * (g + η) ^ 2 * (M * |τ|) ^ 2 * (N * (M * |τ|)) *
        Real.exp (8 * g * γ * (N * (M * |τ|))) * (‖O‖ * ∑ a ∈ s, c a) := by
  have := Fintype.ofFinite κ
  have h1 := isOrder_two_stepProd (fun n k ↦ ∑ i with gD i = k, D i +
    ∑ a with gT a = k, conjIsometry (stepProd R n) (T a)) l hl1 M
    (fun n hn ↦ by simp only [hRs n hn]) hls
  rw [smul_sum_fiberwise_eq_average hM] at h1
  refine (norm_conjIsometry_interlaced_sub_flow_le R hRD hM hper hT hDs hDD hc hr hm hrm hd hb hg hη
    hlM hγ hl one_le_two h1 hSl hN hO hDO).trans_eq ?_
  rw [Nat.factorial_two]
  push_cast
  ring

omit hRD hper hc hN hO hlM hl1 hl hSl in
/-- **One rotation removes the terms with vanishing averages.** Let `R` be a unitary that commutes
with the `D_i` and with the `T_a`, `a ∉ t₀`, let `(R*)^M T_a R^M = T_a` and
`Σ_{n<M} (R*)^n T_a R^n = 0` for `a ∈ t₀`, and let `R^M` commute with the observable `O`. With a
step `𝒮` of a product formula for `H = Σ_i D_i + Σ_a T_a`, over any grouping of the terms, the
simulation with the steps `R 𝒮` is, for `O`, one of `H₀ = Σ_i D_i + Σ_{a ∉ t₀} T_a`: with
`T = N M τ`, if `8 g γ M |τ| ≤ 1`,
`‖(𝒮* R*)^{NM} O (R 𝒮)^{NM} - e^{iTH₀} O e^{-iTH₀}‖ ≤
  4 γ² (g + η) M |τ| |T| e^{8gγ|T|} ‖O‖ Σ_{a ∈ s} c_a`. -/
theorem norm_conjIsometry_rotated_sub_flow_le [DecidableEq ι] {R : unitary A}
    (hRD : ∀ i, Commute (R : A) (D i)) {t₀ : Finset ι} (hinv : ∀ a ∉ t₀, Commute (R : A) (T a))
    (hper : ∀ a ∈ t₀, conjIsometry (R ^ M) (T a) = T a)
    (hav : ∀ a ∈ t₀, ∑ n ∈ range M, conjIsometry (R ^ n) (T a) = 0)
    (hc : ∀ n n' a b, ¬r a b →
      Commute (conjIsometry (R ^ n) (T a)) (conjIsometry (R ^ n') (T b)))
    {l : List (ℝ × κ)} (hl1 : ∀ k, (l.map fun x ↦ if x.2 = k then x.1 else 0).sum = 1)
    (hl : ∀ k, weight l k ≤ γ) {S : unitary A} (hSl : (S : A) = productFormula
      (fun k ↦ (-Complex.I) • (∑ i with gD i = k, D i + ∑ a with gT a = k, T a)) l τ)
    (hN : 8 * g * γ * (M * |τ|) ≤ 1) (hRO : Commute ((R ^ M : unitary A) : A) O)
    (hO : ∀ n, ∀ a ∉ s, Commute (conjIsometry (R ^ n) (T a)) O) :
    ‖conjIsometry ((R * S) ^ (N * M)) O -
        flow (∑ i, D i + ∑ a with a ∉ t₀, T a) (N * (M * τ)) O‖ ≤
      4 * γ ^ 2 * (g + η) * (M * |τ|) * (N * (M * |τ|)) *
        Real.exp (8 * g * γ * (N * (M * |τ|))) * (‖O‖ * ∑ a ∈ s, c a) := by
  have hinv' : ∀ a ∉ t₀, ∀ n, conjIsometry (R ^ n) (T a) = T a := fun a ha n ↦
    conjIsometry_apply_of_commute (by
      rw [SubmonoidClass.coe_pow]; exact (hinv a ha).pow_left n)
  have hO' : conjIsometry (R ^ (N * M)) O = O := conjIsometry_apply_of_commute (by
    rw [mul_comm, pow_mul, SubmonoidClass.coe_pow]; exact hRO.pow_left N)
  have h := norm_conjIsometry_interlaced_sub_flow_le_one (fun _ ↦ R) (fun _ i ↦ hRD i) hM
    (fun a n ↦ ?_) hT hDs hDD (by simpa only [stepProd_const] using hc) hr hm hrm hd hb hg hη
    (fun _ ↦ rfl) (fun _ ↦ hl1) hγ (fun _ ↦ hl) (S := fun _ ↦ S) (fun _ ↦ hSl) (N := N) hN (O := O)
    (s := s) (by simpa only [stepProd_const, hO'] using hO) hDO
  · simp only [stepProd_const, hO'] at h
    have h1 : ∑ a, (M : ℝ)⁻¹ • ∑ n ∈ range M, conjIsometry (R ^ n) (T a) =
        ∑ a with a ∉ t₀, T a := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ t₀
      · rw [hav a ha, smul_zero, ite_eq_right (not_not.2 ha)]
      · rw [ite_eq_left ha]
        simp only [hinv' a ha]
        rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]
    rwa [h1] at h
  · simp only [stepProd_const]
    by_cases ha : a ∈ t₀
    · rw [add_comm, pow_add, conjIsometry_mul_apply, hper a ha]
    · rw [hinv' a ha, hinv' a ha]

end Interlaced

end ManyBody
