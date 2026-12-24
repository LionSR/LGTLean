/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.Order
import QICLean.Analysis.Calculus.Volterra

/-!
# Propagation of a local observable, with on-site terms of any size

Let `X = X₀ + ∑_a T_a` in a complete normed algebra, with contractive exponentials of `X₀` and `X`,
for example `-i` times self-adjoint elements of a C*-algebra. The terms `T_a` are local: `T_a` and
`T_b` commute unless `rel a b`. The term `X₀` is on-site: the part of `X₀` that does not commute
with `T_a` commutes with every `T_b` unrelated to `a`. For an observable `O` let
`O(t) = e^{-tX} O e^{tX}`. The influence of the term `a` is measured by `Q_a(z) = sup_B ‖[B, z]‖`
over the elements `B`, `‖B‖ ≤ c_a`, that have the locality of `T_a`
(`ManyBody.localElements`). Then, for weights `w_a ≥ 0` with

`w_a ∑_{b : rel a b} c_b + ∑_{b : rel b a} w_b c_b ≤ v w_a`,

`∑_a w_a Q_a(O(t)) ≤ e^{2v|t|} ∑_a w_a Q_a(O)` (`ManyBody.sum_commutatorSup_evolution_le`). With
`w_a = μ^{d_a}`, `d_a` the distance of the term `a` from the support of `O` and `μ ≥ 1`, one may
take `v = (1 + μ) g`, where `g` bounds the total norm of the terms related to a given one, and the
terms at distance at least `R` satisfy

`∑_{a : d_a ≥ R} Q_a(O(t)) ≤ 2 ‖O‖ ∑_{a : d_a = 0} c_a e^{2(1+μ)g|t|} μ^{-R}`

(`ManyBody.sum_commutatorSup_evolution_far_le`). This is a Lieb–Robinson bound summed over the
distant terms. The norm of `X₀` does not enter, nor do the number of terms and the dimension: the
set of elements with the locality of `T_a` is invariant under conjugation by `e^{θX₀}`, so `X₀`
drops out as in the interaction picture.

These statements mention no gauge theory and belong in QICLean.

*Sources.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, section
`sec:LR_veclocity_on_site`, for the independence of the Lieb–Robinson velocity of the on-site terms;
the bound summed over the distant terms with exponential weights replaces their path expansion.
-/

open NormedSpace ProductFormula Set
open scoped Topology

noncomputable section

namespace ManyBody

variable {𝔸 τ : Type*} [NormedRing 𝔸]

/-! ### The largest commutator with a bounded set -/

/-- The largest norm of a commutator of `z` with an element of `S`, meaningful for a bounded set
`S`. -/
def commutatorSup (S : Set 𝔸) (z : 𝔸) : ℝ := ⨆ B : S, ‖⁅(B : 𝔸), z⁆‖

section CommutatorSup

variable {S : Set 𝔸} {c : ℝ}

theorem norm_lie_le_two_mul (B z : 𝔸) : ‖⁅B, z⁆‖ ≤ 2 * ‖B‖ * ‖z‖ := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  ring

private theorem sum_lie_right {ι : Type*} (t : Finset ι) (f : ι → 𝔸) (z : 𝔸) :
    ⁅∑ i ∈ t, f i, z⁆ = ∑ i ∈ t, ⁅f i, z⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem commutatorSup_nonneg (S : Set 𝔸) (z : 𝔸) : 0 ≤ commutatorSup S z :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

theorem norm_lie_le_commutatorSup (hS : ∀ B ∈ S, ‖B‖ ≤ c) {B : 𝔸} (hB : B ∈ S) (z : 𝔸) :
    ‖⁅B, z⁆‖ ≤ commutatorSup S z :=
  le_ciSup (f := fun B : S ↦ ‖⁅(B : 𝔸), z⁆‖) ⟨2 * c * ‖z‖, by
    rintro _ ⟨B, rfl⟩
    exact (norm_lie_le_two_mul _ _).trans (by have := hS B B.property; gcongr)⟩ ⟨B, hB⟩

theorem commutatorSup_le {z : 𝔸} {C : ℝ} (hC : 0 ≤ C) (h : ∀ B ∈ S, ‖⁅B, z⁆‖ ≤ C) :
    commutatorSup S z ≤ C := Real.iSup_le (fun B ↦ h B B.property) hC

theorem commutatorSup_le_two_mul (hc : 0 ≤ c) (hS : ∀ B ∈ S, ‖B‖ ≤ c) (z : 𝔸) :
    commutatorSup S z ≤ 2 * c * ‖z‖ :=
  commutatorSup_le (by positivity) fun B hB ↦ (norm_lie_le_two_mul _ _).trans (by
    have := hS B hB; gcongr)

theorem continuous_commutatorSup (hc : 0 ≤ c) (hS : ∀ B ∈ S, ‖B‖ ≤ c) :
    Continuous (commutatorSup S) := by
  refine (LipschitzWith.of_le_add_mul (Real.toNNReal (2 * c)) fun x y ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  refine commutatorSup_le (add_nonneg (commutatorSup_nonneg _ _) (by positivity)) fun B hB ↦ ?_
  calc ‖⁅B, x⁆‖ = ‖⁅B, y⁆ + ⁅B, x - y⁆‖ := by simp only [Ring.lie_def]; congr 1; noncomm_ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_lie_le_commutatorSup hS hB y)
      ((norm_lie_le_two_mul _ _).trans (by have := hS B hB; gcongr)))

end CommutatorSup

/-! ### Elements with the locality of a term -/

/-- **The elements with the locality of the term `a`**: the elements of norm at most `c_a` that
commute with the part `X₀ - Y_a` of the on-site term away from `a`, with the terms unrelated to `a`,
and with `O` when `a` is not one of the terms `s` at the support of `O`. -/
def localElements (X₀ : 𝔸) (Y : τ → 𝔸) (T : τ → 𝔸) (c : τ → ℝ) (rel : τ → τ → Prop) (s : Set τ)
    (O : 𝔸) (a : τ) : Set 𝔸 :=
  {B | ‖B‖ ≤ c a ∧ Commute B (X₀ - Y a) ∧ (∀ b, ¬rel a b → Commute B (T b)) ∧
    (a ∉ s → Commute B O)}

variable {X₀ O : 𝔸} {Y T : τ → 𝔸} {c : τ → ℝ} {rel : τ → τ → Prop} {s : Set τ}

theorem commutatorSup_localElements_eq_zero {a : τ} (ha : a ∉ s) :
    commutatorSup (localElements X₀ Y T c rel s O a) O = 0 :=
  le_antisymm (commutatorSup_le le_rfl fun B hB ↦ by
    rw [Ring.lie_def, (hB.2.2.2 ha).eq, sub_self, norm_zero]) (commutatorSup_nonneg _ _)

variable [NormedAlgebra ℝ 𝔸]

private theorem commute_exp_smul {A B : 𝔸} (h : Commute A B) (t : ℝ) :
    Commute (exp (t • A)) B := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact (h.smul_left t).exp_left

variable [CompleteSpace 𝔸]

/-- The part of the generator that commutes with `B` drops out of the conjugation of `B`. -/
theorem exp_conj_eq_of_commute {X Z B : 𝔸} (hZ : Commute Z X) (hB : Commute B (X - Z)) (t : ℝ) :
    exp (t • X) * B * exp ((-t) • X) = exp (t • Z) * B * exp ((-t) • Z) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hZX : Commute Z (X - Z) := hZ.sub_right (Commute.refl _)
  have h1 : ∀ u : ℝ, exp (u • X) = exp (u • Z) * exp (u • (X - Z)) := fun u ↦ by
    rw [← exp_add_of_commute ((hZX.smul_left u).smul_right u), ← smul_add, add_sub_cancel]
  have h3 := (commute_exp_smul hB.symm t).eq
  have h5 : exp ((-t) • X) = exp ((-t) • (X - Z)) * exp ((-t) • Z) := by
    rw [h1]
    exact (commute_exp_smul (commute_exp_smul hZX.symm (-t)).symm (-t)).eq
  rw [h1 t, h5, mul_assoc (exp (t • Z)), h3]
  simp only [mul_assoc]
  congr 2
  rw [← mul_assoc, exp_smul_mul_exp_neg_smul, one_mul]

omit [CompleteSpace 𝔸] in
/-- An element that commutes with the generator and with `B` commutes with the conjugation of
`B`. -/
theorem commute_exp_conj {Z B C : 𝔸} (hZ : Commute Z C) (hB : Commute B C) (t : ℝ) :
    Commute (exp (t • Z) * B * exp ((-t) • Z)) C :=
  ((commute_exp_smul hZ t).mul_left hB).mul_left (commute_exp_smul hZ (-t))

omit [CompleteSpace 𝔸] in
/-- Conjugation by contractions does not increase the norm. -/
theorem norm_exp_conj_le {X : 𝔸} (hX : ExpGrowth X 0) (B : 𝔸) (t : ℝ) :
    ‖exp (t • X) * B * exp ((-t) • X)‖ ≤ ‖B‖ := by
  rw [expGrowth_zero_iff] at hX
  calc _ ≤ ‖exp (t • X)‖ * ‖B‖ * ‖exp ((-t) • X)‖ := norm_mul₃_le
    _ ≤ 1 * ‖B‖ * 1 := by have := hX t; have := hX (-t); gcongr
    _ = ‖B‖ := by ring

/-- **The elements with the locality of a term are invariant under the on-site evolution.** -/
theorem conj_mem_localElements (hX₀ : ExpGrowth X₀ 0) {a : τ} (hY : Commute (Y a) X₀)
    (hYT : ∀ b, ¬rel a b → Commute (Y a) (T b)) (hYO : a ∉ s → Commute (Y a) O) {B : 𝔸}
    (hB : B ∈ localElements X₀ Y T c rel s O a) (t : ℝ) :
    exp (t • X₀) * B * exp ((-t) • X₀) ∈ localElements X₀ Y T c rel s O a := by
  have h2 := exp_conj_eq_of_commute hY hB.2.1 t
  refine ⟨(norm_exp_conj_le hX₀ B t).trans hB.1, ?_⟩
  rw [h2]
  exact ⟨commute_exp_conj (hY.sub_right (Commute.refl _)) hB.2.1 t,
    fun b hb ↦ commute_exp_conj (hYT b hb) (hB.2.2.1 b hb) t,
    fun ha ↦ commute_exp_conj (hYO ha) (hB.2.2.2 ha) t⟩

/-! ### The growth of the commutators -/

theorem hasDerivAt_conj_exp (X B : 𝔸) (θ u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp ((θ * u) • X) * B * exp ((-(θ * u)) • X))
      (θ • (exp ((θ * u) • X) * ⁅X, B⁆ * exp ((-(θ * u)) • X))) u := by
  have h1 : HasDerivAt (fun u : ℝ ↦ exp ((θ * u) • X)) (θ • (exp ((θ * u) • X) * X)) u :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (θ * u)).scomp u
      (by simpa using (hasDerivAt_id u).const_mul θ)
  have h2 : HasDerivAt (fun u : ℝ ↦ exp ((-(θ * u)) • X))
      ((-θ) • (X * exp ((-(θ * u)) • X))) u :=
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (-(θ * u))).scomp (h := fun u : ℝ ↦ -(θ * u)) u
      (by simpa using ((hasDerivAt_id u).const_mul θ).fun_neg)
  refine ((h1.mul_const B).mul h2).congr_deriv ?_
  rw [Ring.lie_def]
  simp only [neg_smul, mul_neg, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub,
    mul_assoc]
  abel

/-- **The influence of one term, for general sets of test elements.** Let `P_a` be sets of elements
of norm at most `c_a`, invariant under the conjugation by `e^{uX₀}`, that contain `T_a` and commute
with the terms `T_b`, `b ∈ t₀`, unrelated to `a`, and let `Q_a(z) = sup_{B ∈ P_a} ‖[B, z]‖`. With
`X = X₀ + ∑_{b ∈ t₀} T_b` and `z(s) = e^{-θsX} O e^{θsX}`,
`Q_a(z(s)) ≤ Q_a(O) + 2|θ| ∫_0^s ∑_{b ∈ t₀ : rel a b} (c_b Q_a(z(u)) + c_a Q_b(z(u))) du`. -/
theorem commutatorSup_conj_le_integral {P : τ → Set 𝔸} [DecidableRel rel] {t₀ : Finset τ}
    (hX : ExpGrowth (X₀ + ∑ b ∈ t₀, T b) 0)
    (hPc : ∀ a, ∀ B ∈ P a, ‖B‖ ≤ c a) (hT : ∀ a, T a ∈ P a)
    (hPX₀ : ∀ a, ∀ B ∈ P a, ∀ u : ℝ, exp (u • X₀) * B * exp ((-u) • X₀) ∈ P a)
    (hPT : ∀ a, ∀ B ∈ P a, ∀ b ∈ t₀, ¬rel a b → Commute B (T b)) (θ : ℝ) (a : τ) {t : ℝ}
    (ht : 0 ≤ t) :
    commutatorSup (P a)
        (exp ((-(θ * t)) • (X₀ + ∑ b ∈ t₀, T b)) * O * exp ((θ * t) • (X₀ + ∑ b ∈ t₀, T b))) ≤
      commutatorSup (P a) O +
        ∫ u in (0 : ℝ)..t, |θ| * ∑ b ∈ t₀ with rel a b, 2 *
          (c b * commutatorSup (P a) (exp ((-(θ * u)) • (X₀ + ∑ b ∈ t₀, T b)) * O *
              exp ((θ * u) • (X₀ + ∑ b ∈ t₀, T b))) +
            c a * commutatorSup (P b) (exp ((-(θ * u)) • (X₀ + ∑ b ∈ t₀, T b)) * O *
              exp ((θ * u) • (X₀ + ∑ b ∈ t₀, T b)))) := by
  set X := X₀ + ∑ b ∈ t₀, T b with hXdef
  set z : ℝ → 𝔸 := fun u ↦ exp ((-(θ * u)) • X) * O * exp ((θ * u) • X) with hz
  have hc : ∀ a, 0 ≤ c a := fun a ↦ (norm_nonneg _).trans (hPc a _ (hT a))
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hexp : ∀ (Z : 𝔸) {f : ℝ → ℝ}, Continuous f → Continuous fun u ↦ exp (f u • Z) :=
    fun Z f hf ↦ NormedSpace.exp_continuous.comp (hf.smul continuous_const)
  have hzc : Continuous z := ((hexp X (by fun_prop)).mul continuous_const).mul
    (hexp X (by fun_prop))
  have hQc : ∀ a, Continuous fun u ↦ commutatorSup (P a) (z u) := fun a ↦
    (continuous_commutatorSup (hc a) (hPc a)).comp hzc
  set G : ℝ → ℝ := fun u ↦ |θ| * ∑ b ∈ t₀ with rel a b, 2 *
    (c b * commutatorSup (P a) (z u) + c a * commutatorSup (P b) (z u)) with hG
  have hGc : Continuous G := continuous_const.mul (continuous_finsetSum _ fun b _ ↦
    continuous_const.mul ((continuous_const.mul (hQc a)).add (continuous_const.mul (hQc b))))
  have hG0 : ∀ u, 0 ≤ G u := fun u ↦ mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun b _ ↦
    mul_nonneg zero_le_two (add_nonneg (mul_nonneg (hc b) (commutatorSup_nonneg _ _))
      (mul_nonneg (hc a) (commutatorSup_nonneg _ _))))
  refine commutatorSup_le (add_nonneg (commutatorSup_nonneg _ _)
    (intervalIntegral.integral_nonneg ht fun u _ ↦ hG0 u)) fun B hB ↦ ?_
  -- the path from `B` conjugated by the full evolution to `B` conjugated by the on-site one
  set β : ℝ → 𝔸 := fun u ↦ exp ((θ * (t - u)) • X₀) * B * exp ((-(θ * (t - u))) • X₀) with hβ
  have hβP : ∀ u, β u ∈ P a := fun u ↦ hPX₀ a B hB (θ * (t - u))
  set R : ℝ → 𝔸 := fun u ↦ exp ((θ * u) • X) * β u * exp ((-(θ * u)) • X) with hR
  have hβd : ∀ u, HasDerivAt β (-(θ • ⁅X₀, β u⁆)) u := fun u ↦ by
    have h1 := (hasDerivAt_conj_exp X₀ B θ (t - u)).scomp u ((hasDerivAt_id u).const_sub t)
    refine h1.congr_deriv ?_
    have h2 := (commute_exp_smul (Commute.refl X₀) (θ * (t - u))).eq
    have h3 := (commute_exp_smul (Commute.refl X₀) (-(θ * (t - u)))).eq
    rw [neg_smul, one_smul]
    refine congrArg (fun C ↦ -(θ • C)) ?_
    change exp ((θ * (t - u)) • X₀) * ⁅X₀, B⁆ * exp ((-(θ * (t - u))) • X₀) =
      ⁅X₀, exp ((θ * (t - u)) • X₀) * B * exp ((-(θ * (t - u))) • X₀)⁆
    generalize θ * (t - u) = r at h2 h3 ⊢
    rw [Ring.lie_def, Ring.lie_def, mul_sub, sub_mul]
    rw [← mul_assoc _ X₀ B, h2]
    simp only [mul_assoc, h3]
  have hRd : ∀ u, HasDerivAt R
      (θ • (exp ((θ * u) • X) * ⁅∑ b ∈ t₀ with rel a b, T b, β u⁆ * exp ((-(θ * u)) • X))) u :=
    fun u ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ exp ((θ * u) • X)) (θ • (exp ((θ * u) • X) * X)) u :=
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (θ * u)).scomp u
        (by simpa using (hasDerivAt_id u).const_mul θ)
    have h2 : HasDerivAt (fun u : ℝ ↦ exp ((-(θ * u)) • X))
        ((-θ) • (X * exp ((-(θ * u)) • X))) u :=
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (-(θ * u))).scomp (h := fun u : ℝ ↦ -(θ * u)) u
        (by simpa using ((hasDerivAt_id u).const_mul θ).fun_neg)
    refine ((h1.mul (hβd u)).mul h2).congr_deriv ?_
    have h3 : ⁅∑ b ∈ t₀ with rel a b, T b, β u⁆ = ⁅X, β u⁆ - ⁅X₀, β u⁆ := by
      have h4 : ⁅X, β u⁆ - ⁅X₀, β u⁆ = ⁅∑ b ∈ t₀, T b, β u⁆ := by
        rw [hXdef]; simp only [Ring.lie_def]; noncomm_ring
      rw [h4, sum_lie_right, sum_lie_right, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b hbt ↦ ?_
      split_ifs with hb
      · rfl
      · rw [Ring.lie_def, (hPT a _ (hβP u) b hbt hb).eq, sub_self]
    rw [h3, Ring.lie_def X]
    simp only [Pi.mul_apply, neg_smul, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub,
      mul_assoc, mul_neg, neg_mul, add_mul]
    abel
  -- commutators with `O` and with the evolved observable
  have hconj : ∀ (u : ℝ) (C : 𝔸), ⁅exp ((θ * u) • X) * C * exp ((-(θ * u)) • X), O⁆ =
      exp ((θ * u) • X) * ⁅C, z u⁆ * exp ((-(θ * u)) • X) := fun u C ↦ by
    have e1 := exp_smul_mul_exp_neg_smul X (θ * u)
    simp only [hz, Ring.lie_def, mul_sub, sub_mul]
    congr 1
    · calc _ = exp ((θ * u) • X) * C * exp ((-(θ * u)) • X) * O * (exp ((θ * u) • X) *
            exp ((-(θ * u)) • X)) := by rw [e1, mul_one]
        _ = _ := by simp only [mul_assoc]
    · calc _ = (exp ((θ * u) • X) * exp ((-(θ * u)) • X)) * O * (exp ((θ * u) • X) * C *
            exp ((-(θ * u)) • X)) := by rw [e1, one_mul]
        _ = _ := by simp only [mul_assoc]
  rw [expGrowth_zero_iff] at hX
  have hcontr : ∀ (u : ℝ) (C : 𝔸), ‖exp (u • X) * C * exp ((-u) • X)‖ ≤ ‖C‖ := fun u C ↦
    calc _ ≤ ‖exp (u • X)‖ * ‖C‖ * ‖exp ((-u) • X)‖ := norm_mul₃_le
      _ ≤ 1 * ‖C‖ * 1 := by have := hX u; have := hX (-u); gcongr
      _ = ‖C‖ := by ring
  have hder : ∀ u, HasDerivAt (fun u ↦ ⁅R u, O⁆)
      (θ • (exp ((θ * u) • X) * ⁅⁅∑ b ∈ t₀ with rel a b, T b, β u⁆, z u⁆ *
        exp ((-(θ * u)) • X))) u := fun u ↦ by
    refine (((hRd u).mul_const O).sub ((hRd u).const_mul O)).congr_deriv ?_
    rw [← hconj, Ring.lie_def (_ * _ * _), smul_sub, smul_mul_assoc, mul_smul_comm]
  have hbound : ∀ u, ‖θ • (exp ((θ * u) • X) * ⁅⁅∑ b ∈ t₀ with rel a b, T b, β u⁆, z u⁆ *
        exp ((-(θ * u)) • X))‖ ≤ G u := fun u ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((hcontr _ _).trans ?_) (abs_nonneg θ)
    rw [sum_lie_right, sum_lie_right]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    have h0 : ⁅⁅T b, β u⁆, z u⁆ = ⁅T b, ⁅β u, z u⁆⁆ - ⁅β u, ⁅T b, z u⁆⁆ := by
      simp only [Ring.lie_def]; noncomm_ring
    rw [h0]
    have h1 := norm_lie_le_commutatorSup (hPc a) (hβP u) (z u)
    have h2 := norm_lie_le_commutatorSup (hPc b) (hT b) (z u)
    calc _ ≤ ‖⁅T b, ⁅β u, z u⁆⁆‖ + ‖⁅β u, ⁅T b, z u⁆⁆‖ := norm_sub_le _ _
      _ ≤ 2 * ‖T b‖ * ‖⁅β u, z u⁆‖ + 2 * ‖β u‖ * ‖⁅T b, z u⁆‖ :=
        add_le_add (norm_lie_le_two_mul _ _) (norm_lie_le_two_mul _ _)
      _ ≤ 2 * c b * commutatorSup (P a) (z u) + 2 * c a * commutatorSup (P b) (z u) := by
        have := hPc b _ (hT b); have := hPc a _ (hβP u); have := hc a; have := hc b
        gcongr
      _ = _ := by ring
  have h0 : R 0 = β 0 := by simp [hR]
  have ht' : ‖⁅B, z t⁆‖ ≤ ‖⁅R t, O⁆‖ := by
    have e2 := exp_neg_smul_mul_exp_smul X (θ * t)
    have h1 : β t = B := by simp [hβ]
    have h2 : ⁅B, z t⁆ = exp ((-(θ * t)) • X) * ⁅R t, O⁆ * exp ((-(-(θ * t))) • X) := by
      rw [hR]
      simp only [h1]
      rw [hconj, neg_neg]
      calc _ = (exp ((-(θ * t)) • X) * exp ((θ * t) • X)) * ⁅B, z t⁆ *
            (exp ((-(θ * t)) • X) * exp ((θ * t) • X)) := by rw [e2, one_mul, mul_one]
        _ = _ := by simp only [mul_assoc]
    rw [h2]
    exact hcontr _ _
  have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f := fun u ↦ ⁅R u, O⁆) (B := fun u ↦ commutatorSup (P a) O + ∫ v in (0 : ℝ)..u, G v)
    (B' := G) (fun u _ ↦ (hder u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hder u).hasDerivWithinAt)
    (by simpa [h0] using norm_lie_le_commutatorSup (hPc a) (hβP 0) O)
    (fun u ↦ (intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _)
      hGc.aestronglyMeasurable.stronglyMeasurableAtFilter hGc.continuousAt).const_add _)
    (fun u _ ↦ hbound u) ⟨ht, le_rfl⟩
  exact ht'.trans hmv

section Growth

variable [Fintype τ] [DecidableRel rel] (hX₀ : ExpGrowth X₀ 0)
  (hX : ExpGrowth (X₀ + ∑ b, T b) 0) (hY : ∀ a, Commute (Y a) X₀)
  (hYT : ∀ a b, ¬rel a b → Commute (Y a) (T b)) (hYO : ∀ a, a ∉ s → Commute (Y a) O)
  (hT : ∀ a, T a ∈ localElements X₀ Y T c rel s O a)

include hX₀ hX hY hYT hYO hT

/-- **The influence of one term.** With `z(s) = e^{-θsX} O e^{θsX}`,
`Q_a(z(s)) ≤ Q_a(O) + 2|θ| ∫_0^s ∑_{b : rel a b} (c_b Q_a(z(u)) + c_a Q_b(z(u))) du`. -/
theorem commutatorSup_evolution_le (θ : ℝ) (a : τ) {t : ℝ} (ht : 0 ≤ t) :
    commutatorSup (localElements X₀ Y T c rel s O a)
        (exp ((-(θ * t)) • (X₀ + ∑ b, T b)) * O * exp ((θ * t) • (X₀ + ∑ b, T b))) ≤
      commutatorSup (localElements X₀ Y T c rel s O a) O +
        ∫ u in (0 : ℝ)..t, |θ| * ∑ b with rel a b, 2 *
          (c b * commutatorSup (localElements X₀ Y T c rel s O a)
              (exp ((-(θ * u)) • (X₀ + ∑ b, T b)) * O * exp ((θ * u) • (X₀ + ∑ b, T b))) +
            c a * commutatorSup (localElements X₀ Y T c rel s O b)
              (exp ((-(θ * u)) • (X₀ + ∑ b, T b)) * O * exp ((θ * u) • (X₀ + ∑ b, T b)))) := by
  classical
  exact commutatorSup_conj_le_integral (t₀ := Finset.univ)
    (P := localElements X₀ Y T c rel s O) hX (fun a B hB ↦ hB.1) hT
    (fun a B hB ↦ conj_mem_localElements hX₀ (hY a) (hYT a) (hYO a) hB)
    (fun a B hB b _ hab ↦ hB.2.2.1 b hab) θ a ht

/-- **Propagation of a local observable, with an on-site term of any size.** Let
`X = X₀ + ∑_b T_b`, let `Q_a(z)` be the largest commutator of `z` with the elements of norm at most
`c_a` that have the locality of the term `a`, and let `w_a ≥ 0` be weights with
`w_a ∑_{b : rel a b} c_b + ∑_{b : rel b a} w_b c_b ≤ v w_a`. Then
`∑_a w_a Q_a(e^{-tX} O e^{tX}) ≤ e^{2v|t|} ∑_a w_a Q_a(O)`. The norm of `X₀` does not enter. -/
theorem sum_commutatorSup_evolution_le {w : τ → ℝ} (hw0 : ∀ a, 0 ≤ w a) {v : ℝ} (hv : 0 ≤ v)
    (hw : ∀ a, w a * ∑ b with rel a b, c b + ∑ b with rel b a, w b * c b ≤ v * w a) (t : ℝ) :
    ∑ a, w a * commutatorSup (localElements X₀ Y T c rel s O a)
        (exp ((-t) • (X₀ + ∑ b, T b)) * O * exp (t • (X₀ + ∑ b, T b))) ≤
      (∑ a, w a * commutatorSup (localElements X₀ Y T c rel s O a) O) *
        Real.exp (2 * v * |t|) := by
  have hc : ∀ a, 0 ≤ c a := fun a ↦ (norm_nonneg _).trans (hT a).1
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  set X := X₀ + ∑ b, T b with hXdef
  set P := localElements X₀ Y T c rel s O with hP
  have hQc : ∀ a, Continuous fun u : ℝ ↦ commutatorSup (P a)
      (exp ((-(t * u)) • X) * O * exp ((t * u) • X)) := fun a ↦
    (continuous_commutatorSup (S := P a) (hc a) fun B hB ↦ hB.1).comp
      (((NormedSpace.exp_continuous.comp (by fun_prop)).mul continuous_const).mul
        (NormedSpace.exp_continuous.comp (by fun_prop)))
  have hN := le_mul_exp_of_le_const_add_integral
    (fun u ↦ ∑ a, w a * commutatorSup (P a) (exp ((-(t * u)) • X) * O * exp ((t * u) • X)))
    (continuous_finsetSum _ fun a _ ↦ continuous_const.mul (hQc a))
    (∑ a, w a * commutatorSup (P a) O) (2 * v * |t|) 1
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw0 a) (commutatorSup_nonneg _ _)) (by positivity)
    (fun u _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw0 a) (commutatorSup_nonneg _ _))
    (fun u hu ↦ ?_) 1 ⟨zero_le_one, le_rfl⟩
  · simpa using hN
  have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left
    (commutatorSup_evolution_le hX₀ hX hY hYT hYO hT t a hu.1) (hw0 a)
  refine h1.trans ?_
  rw [Finset.sum_congr rfl fun a _ ↦ mul_add _ _ _, Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  simp only [← intervalIntegral.integral_const_mul]
  have hint : ∀ a, IntervalIntegrable (fun u : ℝ ↦ w a * (|t| * ∑ b with rel a b,
      2 * (c b * commutatorSup (P a) (exp ((-(t * u)) • X) * O * exp ((t * u) • X)) +
        c a * commutatorSup (P b) (exp ((-(t * u)) • X) * O * exp ((t * u) • X)))))
      MeasureTheory.volume 0 u := fun a ↦ Continuous.intervalIntegrable
    (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun b _ ↦
      continuous_const.mul ((continuous_const.mul (hQc a)).add
        (continuous_const.mul (hQc b)))))) _ _
  refine (le_of_eq (intervalIntegral.integral_finsetSum fun a _ ↦ hint a).symm).trans ?_
  refine intervalIntegral.integral_mono_on hu.1 (Continuous.intervalIntegrable
    (continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun b _ ↦ continuous_const.mul ((continuous_const.mul (hQc a)).add
        (continuous_const.mul (hQc b)))))) _ _)
    (Continuous.intervalIntegrable (continuous_const.mul
      (continuous_finsetSum _ fun a _ ↦ continuous_const.mul (hQc a))) _ _) fun u _ ↦ ?_
  set q : τ → ℝ := fun a ↦ commutatorSup (P a) (exp ((-(t * u)) • X) * O * exp ((t * u) • X))
  have hq : ∀ a, 0 ≤ q a := fun a ↦ commutatorSup_nonneg _ _
  change ∑ a, w a * (|t| * ∑ b with rel a b, 2 * (c b * q a + c a * q b)) ≤
    2 * v * |t| * ∑ a, w a * q a
  calc _ = 2 * |t| * ∑ a, (w a * ∑ b with rel a b, c b + ∑ b with rel b a, w b * c b) * q a := by
        have h2 : ∑ a, ∑ b with rel a b, w a * c a * q b =
            ∑ a, ∑ b with rel b a, w b * c b * q a := by
          simp only [Finset.sum_filter]
          exact Finset.sum_comm
        have h3 : ∑ a, w a * (|t| * ∑ b with rel a b, 2 * (c b * q a + c a * q b)) =
            2 * |t| * (∑ a, (w a * ∑ b with rel a b, c b) * q a +
              ∑ a, ∑ b with rel a b, w a * c a * q b) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          simp only [mul_assoc, ← Finset.mul_sum]
          ring
        rw [h3, h2, ← Finset.sum_add_distrib]
        simp only [add_mul, Finset.sum_mul]
    _ ≤ 2 * |t| * ∑ a, v * w a * q a := by
        gcongr with a _
        · exact hq a
        · exact hw a
    _ = _ := by simp only [mul_assoc, ← Finset.mul_sum]; ring

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [DecidableRel rel] hX₀ hX hY hYT hYO in
/-- At time zero only the terms at the support of `O` contribute. -/
theorem sum_commutatorSup_le [DecidablePred (· ∈ s)] {w : τ → ℝ} (hw0 : ∀ a, 0 ≤ w a) :
    ∑ a, w a * commutatorSup (localElements X₀ Y T c rel s O a) O ≤
      2 * (∑ a with a ∈ s, w a * c a) * ‖O‖ := by
  rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  split_ifs with ha
  · refine (mul_le_mul_of_nonneg_left (commutatorSup_le_two_mul
      (S := localElements X₀ Y T c rel s O a) ((norm_nonneg _).trans (hT a).1)
      (fun B hB ↦ hB.1) O) (hw0 a)).trans_eq (by ring)
  · rw [commutatorSup_localElements_eq_zero ha]; simp

/-- **A Lieb–Robinson bound summed over the distant terms.** Let `d_a` be a distance of the terms
from the support of `O`, zero for the terms that do not commute with `O` and changing by at most one
between related terms, and let `∑_{b : rel a b} c_b ≤ g` for every `a`. For every `μ ≥ 1` and `R`,
`∑_{a : d_a ≥ R} Q_a(e^{-tX} O e^{tX}) ≤ 2 ‖O‖ ∑_{a ∈ s} c_a e^{2(1+μ)g|t|} / μ^R`. -/
theorem sum_commutatorSup_evolution_far_le [DecidablePred (· ∈ s)] (hrel : ∀ a b, rel a b → rel b a)
    {d : τ → ℕ} (hd : ∀ a b, rel a b → d b ≤ d a + 1) (hds : ∀ a ∈ s, d a = 0) {g : ℝ}
    (hg0 : 0 ≤ g) (hg : ∀ a, ∑ b with rel a b, c b ≤ g) {μ : ℝ} (hμ : 1 ≤ μ) (R : ℕ) (t : ℝ) :
    ∑ a with R ≤ d a, commutatorSup (localElements X₀ Y T c rel s O a)
        (exp ((-t) • (X₀ + ∑ b, T b)) * O * exp (t • (X₀ + ∑ b, T b))) ≤
      2 * (∑ a with a ∈ s, c a) * ‖O‖ * (Real.exp (2 * ((1 + μ) * g) * |t|) / μ ^ R) := by
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ
  have hc : ∀ a, 0 ≤ c a := fun a ↦ (norm_nonneg _).trans (hT a).1
  have h1 := sum_commutatorSup_evolution_le hX₀ hX hY hYT hYO hT (w := fun a ↦ μ ^ d a)
    (fun a ↦ by positivity) (v := (1 + μ) * g) (by positivity) (fun a ↦ ?_) t
  · have h2 := (sum_commutatorSup_le hT (w := fun a ↦ μ ^ d a) fun a ↦ by positivity)
    have h3 : ∑ a with a ∈ s, μ ^ d a * c a = ∑ a with a ∈ s, c a :=
      Finset.sum_congr rfl fun a ha ↦ by rw [hds a (Finset.mem_filter.1 ha).2, pow_zero, one_mul]
    rw [h3] at h2
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), Finset.sum_mul]
    refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le))
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    split_ifs with ha
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hμ ha) (commutatorSup_nonneg _ _)
    · exact mul_nonneg (by positivity) (commutatorSup_nonneg _ _)
  · have h4 : ∑ b with rel b a, μ ^ d b * c b ≤ μ ^ (d a + 1) * g := by
      have h5 : (Finset.univ.filter fun b ↦ rel b a) = Finset.univ.filter fun b ↦ rel a b :=
        Finset.filter_congr fun b _ ↦ ⟨hrel b a, hrel a b⟩
      rw [h5]
      refine (Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hμ (hd a b (Finset.mem_filter.1 hb).2)) (hc b)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hg a) (by positivity)
    calc _ ≤ μ ^ d a * g + μ ^ (d a + 1) * g :=
          add_le_add (mul_le_mul_of_nonneg_left (hg a) (by positivity)) h4
      _ = _ := by ring

end Growth

end ManyBody

end
