/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.Conjugation
import LGTLean.Net.ProductFormula.SizedTerms

/-!
# The error of one step of a product formula on one observable

For a product formula `𝒮` of order `p ≥ 1` over the parts `∑_{grp a = k} h_a` of `H = ∑_a h_a`, the
difference of `𝒮(τ) B 𝒮(τ)^{-1}` and `e^{τH} B e^{-τH}` is an integral of nested commutators of
`p + 1` terms along the path of the exponentials of the formula, applied to `B`. A nested commutator
is bounded by the norms of the terms and the commutator of one of them with the points of the path
of `B`. Hence any bound of the propagation along the path gives a local bound of the error
(`ProductFormula.norm_conj_step_sub_le_of_size`). The terms can have any size `n_a`, with
exponentially decreasing norms. The errors of several steps are added in
`ProductFormula.norm_conj_sub_le_of_steps`.

This statement mentions no gauge theory and belongs in QICLean. It is not taken from a source; the
error representation is that of `LGTLean.Net.ProductFormula.CommutatorScaling`.
-/

open NormedSpace Set Finset ManyBody
open scoped Nat

namespace ProductFormula

/-! ### Several steps -/

/-- **The telescoping sum of the errors of the steps.** Let `P_n = R_{n-1} ⋯ R_0` and
`P'_n = R'_0 ⋯ R'_{n-1}`, where no `X ↦ R_n X R'_n` increases the norm. If the step `n` changes
`E_n` into `E_{n+1}` up to an error `ε`, then `‖P_N E_0 P'_N - E_N‖ ≤ N ε`. The errors are those of
the steps on the *exact* `E_n`; the other order of the sum would need the locality of the elements
that are evolved by the approximate steps. -/
theorem norm_conj_sub_le_of_steps {R : Type*} [NormedRing R] {S S' P P' E : ℕ → R} {ε : ℝ}
    (h0 : P 0 = 1) (h0' : P' 0 = 1) (hP : ∀ n, P (n + 1) = S n * P n)
    (hP' : ∀ n, P' (n + 1) = P' n * S' n) (hS : ∀ n X, ‖S n * X * S' n‖ ≤ ‖X‖) (N : ℕ)
    (hε : ∀ n < N, ‖S n * E n * S' n - E (n + 1)‖ ≤ ε) : ‖P N * E 0 * P' N - E N‖ ≤ N * ε := by
  induction N with
  | zero => simp [h0, h0']
  | succ N ih =>
    have h1 : P (N + 1) * E 0 * P' (N + 1) - E (N + 1) =
        S N * (P N * E 0 * P' N - E N) * S' N + (S N * E N * S' N - E (N + 1)) := by
      rw [hP, hP']
      noncomm_ring
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add ((hS N _).trans
      (ih fun m hm ↦ hε m (hm.trans (Nat.lt_succ_self N))))
        (hε N (Nat.lt_succ_self N))).trans_eq ?_)
    push_cast
    ring

/-! ### One step -/

section Observable

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsBoundedSMul (E →L[ℝ] E) E :=
  .of_norm_smul_le fun T y ↦ T.le_opNorm y

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsScalarTower ℝ (E →L[ℝ] E) E :=
  ⟨fun _ _ _ ↦ rfl⟩

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

omit [NormedAlgebra ℝ 𝔸] in
/-- `‖[[X, Y], B]‖ ≤ 2 (‖[X, B]‖ ‖Y‖ + ‖X‖ ‖[Y, B]‖)`. -/
private theorem norm_lie_lie_le (X Y B : 𝔸) :
    ‖⁅⁅X, Y⁆, B⁆‖ ≤ 2 * (‖⁅X, B⁆‖ * ‖Y‖ + ‖X‖ * ‖⁅Y, B⁆‖) := by
  have h1 : ⁅⁅X, Y⁆, B⁆ = ⁅X, ⁅Y, B⁆⁆ - ⁅Y, ⁅X, B⁆⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h1]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_lie_le_of_le le_rfl le_rfl)
    (norm_lie_le_of_le le_rfl le_rfl)).trans_eq (by ring))

private theorem nestedNorm_adLinear {κ : Type*} [Fintype κ] (ν : Seminorm ℝ (𝔸 →L[ℝ] 𝔸))
    (A : κ → 𝔸) (c : κ → ℝ) (n : ℕ) (X : 𝔸) :
    nestedNorm ν (fun k ↦ adLinear 𝔸 (A k)) c n (adLinear 𝔸 X) =
      nestedNorm (ν.comp (adLinear 𝔸)) A c n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp only [nestedNorm, ← adLinear_lie, ih]

variable [CompleteSpace 𝔸]

/-- The points of the path of `B` under the conjugations by the exponentials of a product
formula. -/
private theorem onPath_mem {κ : Type*} {A : κ → 𝔸} {P : ℝ → 𝔸 → Prop}
    (hP : ∀ s z k u, P s z → P (s + |u|) (exp (u • A k) * z * exp ((-u) • A k)))
    (hPm : ∀ s s' z, s ≤ s' → P s z → P s' z) (t : ℝ) (l : List (ℝ × κ)) :
    ∀ {s : ℝ} {B z : 𝔸}, P s B →
      OnPath t (exponents (fun k ↦ adLinear 𝔸 (A k)) l) B z →
      P (s + |t| * (l.map fun x ↦ |x.1|).sum) z := by
  have hstep : ∀ (x : ℝ × κ) (t s : ℝ) (B : 𝔸), P s B →
      P (s + |t| * |x.1|) (exp (t • x.1 • adLinear 𝔸 (A x.2)) • B) := fun x t s B hB ↦ by
    have h1 := hP s B x.2 (t * x.1) hB
    rw [abs_mul] at h1
    rw [smul_smul]
    change P _ (exp ((t * x.1) • adLinear 𝔸 (A x.2)) B)
    rwa [exp_smul_adLinear_apply]
  have hsum : ∀ l : List (ℝ × κ), 0 ≤ (l.map fun x ↦ |x.1|).sum := fun l ↦
    List.sum_nonneg fun y hy ↦ by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact abs_nonneg _
  induction l with
  | nil =>
    intro s B z hB hz
    cases hz
    simpa using hB
  | cons x l ih =>
    intro s B z hB hz
    rw [exponents_cons] at hz
    rw [List.map_cons, List.sum_cons]
    cases hz with
    | @here _ _ _ u hu =>
      refine hPm _ _ _ ?_ (hstep x (t * u) s B hB)
      have h1 := hsum l
      rw [abs_mul, abs_of_nonneg hu.1]
      have h2 : |t| * u * |x.1| ≤ |t| * |x.1| :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg t) hu.2) (abs_nonneg _)
      have h3 := mul_nonneg (abs_nonneg t) h1
      linarith
    | later hz =>
      refine hPm _ _ _ (le_of_eq ?_) (ih (hstep x t s B hB) hz)
      ring

variable {T κ : Type*} [Fintype T] [DecidableEq κ] {h : T → 𝔸} {grp : T → κ} {r : T → T → Prop}
  [DecidableRel r] {n : T → ℝ} {η M : ℝ}

/-- **The error of one step on one observable, for terms of any size.** Let `h_a`, `a ∈ T`, be
finitely many elements of a complete normed algebra such that `h_a` and `h_b` commute unless
`r a b`, for a symmetric relation `r`, and let the terms have sizes `n_a ≥ 0` with
`∑_{b : r a b} e^{η n_b} ‖h_b‖ ≤ n_a M` for some `η > 0`. Let the exponentials of the real multiples
of the parts `A_k = ∑_{grp a = k} h_a` be contractions, and let the product formula `𝒮` of the list
`l` have order `p ≥ 1` for `H = ∑_a h_a`, with `∑_{j : k_j = k} |a_j| ≤ γ` for every `k`.

The locality enters through a property `P s` of elements that is monotone in `s` and that the
conjugation by `e^{uA_k}` changes into `P (s + |u|)`. If `B` satisfies `P s`, and `‖[h_a, z]‖ ≤ q_a`
for all `z` with `P (s + |τ| ∑_j |a_j|)`, then

`‖𝒮(τ) B 𝒮(τ)^{-1} - e^{τH} B e^{-τH}‖ ≤ γ^{p+1}/(p+1) |τ|^{p+1} p! (4M/η)^p ∑_a e^{η n_a} q_a`.

Any bound of the propagation can be used for `P` and `q`. The error of several steps, with terms
that depend on the time, is in `LGTLean.Net.ProductFormula.DrivenTerms`. -/
theorem norm_conj_step_sub_le_of_size [Finite κ]
    (hcomm : ∀ a b, ¬r a b → Commute (h a) (h b)) (hr : ∀ a b, r a b → r b a)
    (hn : ∀ a, 0 ≤ n a) (hM0 : 0 ≤ M) (hη : 0 < η)
    (hM : ∀ a, ∑ b with r a b, Real.exp (η * n b) * ‖h b‖ ≤ n a * M)
    (hA : ∀ k, ExpGrowth (∑ a with grp a = k, h a) 0) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ a with grp a = k, h a) l) (∑ a, h a) p)
    {P : ℝ → 𝔸 → Prop}
    (hP : ∀ s z k u, P s z → P (s + |u|)
      (exp (u • ∑ a with grp a = k, h a) * z * exp ((-u) • ∑ a with grp a = k, h a)))
    (hPm : ∀ s s' z, s ≤ s' → P s z → P s' z) {τ s : ℝ} {q : T → ℝ}
    (hq : ∀ z, P (s + |τ| * (l.map fun x ↦ |x.1|).sum) z → ∀ a, ‖⁅h a, z⁆‖ ≤ q a) {B : 𝔸}
    (hB : P s B) :
    ‖productFormula (fun k ↦ ∑ a with grp a = k, h a) l τ * B *
          productFormula (fun k ↦ ∑ a with grp a = k, h a) l.reverse (-τ) -
        exp (τ • ∑ a, h a) * B * exp ((-τ) • ∑ a, h a)‖ ≤
      γ ^ (p + 1) / (p + 1) * |τ| ^ (p + 1) *
        (p ! * (4 * M / η) ^ p * ∑ a, Real.exp (η * n a) * q a) := by
  have := Fintype.ofFinite κ
  set A : κ → 𝔸 := fun k ↦ ∑ a with grp a = k, h a with hAdef
  have hA' : ∀ k, ExpGrowth (A k) 0 := hA
  set L := exponents (fun k ↦ adLinear 𝔸 (A k)) l with hL
  have hLg : ∀ X ∈ L, ExpGrowth X 0 := by
    intro X hX
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hX
    simpa using (hA' x.2).adLinear.smul x.1
  set Z : Set 𝔸 := {z | ∃ u ∈ Icc (0 : ℝ) 1, OnPath (τ * u) L B z} with hZdef
  have hZ : ∀ z ∈ Z, ‖z‖ ≤ ‖B‖ := fun z ⟨u, _, hz⟩ ↦ hz.norm_le hLg
  have hZne : Z.Nonempty :=
    ⟨productFormula (fun k ↦ adLinear 𝔸 (A k)) l τ • B, 1, right_mem_Icc.mpr zero_le_one, by
      rw [mul_one]; exact onPath_end τ L B⟩
  have hsum : 0 ≤ (l.map fun x ↦ |x.1|).sum := List.sum_nonneg fun y hy ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact abs_nonneg _
  have hqZ : ∀ z ∈ Z, ∀ a, ‖⁅h a, z⁆‖ ≤ q a := fun z ⟨u, hu, hz⟩ ↦
    hq z (hPm _ _ _ (by
      rw [abs_mul, abs_of_nonneg hu.1]
      have := mul_le_of_le_one_right (abs_nonneg τ) hu.2
      gcongr) (onPath_mem hP hPm (τ * u) l hB hz))
  set ν : Seminorm ℝ (𝔸 →L[ℝ] 𝔸) := supSeminorm (𝔸 →L[ℝ] 𝔸) Z with hν
  set ψ : Seminorm ℝ 𝔸 := ν.comp (adLinear 𝔸) with hψdef
  have hle : ∀ X, ∀ z ∈ Z, ‖⁅X, z⁆‖ ≤ ψ X := fun X z hz ↦
    norm_smul_le_supSeminorm hZ (adLinear 𝔸 X) hz
  have hψ : ∀ X Y, ψ ⁅X, Y⁆ ≤ 2 * (ψ X * ‖Y‖ + ‖X‖ * ψ Y) := fun X Y ↦
    supSeminorm_le hZne hZ fun z hz ↦ (norm_lie_lie_le X Y z).trans (by
      have h1 := hle X z hz
      have h2 := hle Y z hz
      gcongr)
  have hAsum : ∑ k, A k = ∑ a, h a := sum_fiberwise univ grp h
  have hS' : IsOrder (productFormula (fun k ↦ adLinear 𝔸 (A k)) l) (adLinear 𝔸 (∑ a, h a)) p := by
    have h1 := IsOrder.adLinear hS
    rwa [show (exponents A l).map (adLinear 𝔸) = L by simp [hL, exponents]] at h1
  have h1 := norm_productFormula_sub_exp_smul_le (E := 𝔸) (ω := fun _ ↦ 0) (ν := ν) (y := B)
    (M := 1) (t := τ) (fun k ↦ by simpa using (hA' k).adLinear) hl hp hS'
    ContinuousLinearMap.norm_id_le zero_le_one fun u hu ↦ by
      have h2 := pathBound_of_onPath (ν := ν) (t := τ * u) (r := L) (y := B)
        fun z hz T ↦ norm_smul_le_supSeminorm hZ T ⟨u, hu, hz⟩
      have h3 : (l.map fun x ↦ |x.1| * (0 : ℝ)) = L.map fun _ ↦ 0 := by
        rw [hL, exponents, List.map_map]
        exact List.map_congr_left fun x _ ↦ mul_zero _
      rwa [h3]
  have h4 : (productFormula (fun k ↦ adLinear 𝔸 (A k)) l τ - exp (τ • adLinear 𝔸 (∑ a, h a))) • B =
      productFormula A l τ * B * productFormula A l.reverse (-τ) -
        exp (τ • ∑ a, h a) * B * exp ((-τ) • ∑ a, h a) := by
    have h5 := expProd_adLinear_apply (exponents A l) τ B
    rw [← exponents_reverse,
      show (exponents A l).map (adLinear 𝔸) = L by simp [hL, exponents]] at h5
    rw [← exp_smul_adLinear_apply]
    exact congrArg (· - exp (τ • adLinear 𝔸 (∑ a, h a)) B) h5
  rw [h4] at h1
  refine h1.trans ?_
  simp only [mul_zero, sum_const_zero, Real.exp_zero, mul_one, nestedNorm_adLinear]
  refine mul_le_mul_of_nonneg_left ((sum_nestedNorm_parts_le ψ h grp p).trans ?_) (by positivity)
  exact sum_nestedNorm_le_of_size hψ (fun _ ↦ le_rfl)
    (fun a ↦ supSeminorm_le hZne hZ fun z hz ↦ hqZ z hz a) hn hcomm hr hM0 hM hη p

end Observable

end ProductFormula
