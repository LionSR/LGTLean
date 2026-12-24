/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.LocalTerms

/-!
# Nested commutators of terms of any size

Let `h_a`, `a ∈ T`, be finitely many elements of a normed algebra, where `h_a` and `h_b` commute
unless `a` and `b` are related. In `LGTLean.Net.ProductFormula.LocalTerms` the terms related to `a`
have total norm at most `g` for every `a`, so that the terms act on a bounded number of sites. Here
a term `a` has a size `n_a ≥ 0`, for example the number of its sites, without a bound, and large
terms are small:

`∑_{b ~ a} e^{κ n_b} c_b ≤ n_a M`,      `‖h_a‖ ≤ c_a`,

for some `κ > 0`. For a potential on a net of local algebras this is `‖Φ‖_κ ≤ M`. If `ψ` is a
seminorm with `ψ([X, Y]) ≤ 2 (ψ(X) ‖Y‖ + ‖X‖ ψ(Y))` and `ψ(h_a) ≤ q_a`, then

`∑_{a_0, …, a_p} ψ([h_{a_p}, … [h_{a_1}, h_{a_0}]]) ≤ p! (4M/κ)^p ∑_a e^{κ n_a} q_a`

(`ProductFormula.sum_nestedNorm_le_of_size`). The number of terms does not appear.

*Proof.* A nested commutator of the terms `a_0, …, a_j` has size `N = n_{a_0} + ⋯ + n_{a_j}`, and
the next term is related to one of them, so that the sum over it gives a factor `N M`. The factor
`N` is absorbed by a part of the exponential, `N e^{θN} ≤ e^{(θ + δ)N} / (e δ)`. With `δ = κ / p`
there are `p` such steps, and `(p / e)^p ≤ p!`.

This file mentions no gauge theory and belongs in QICLean.

*Source.* Norms with an exponential in the number of sites, and a bound with the loss of a part of
the decay rate, are used in arXiv:1509.05386, lines 666–669 and `lem: main`, line 993, for the
conjugation by the exponential of one potential; the sum over nested commutators is that of Childs,
Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `local.tex`, lines 1–57, for terms on a bounded number of
sites.
-/

open Finset
open scoped Nat

universe u

namespace ProductFormula

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {T : Type u} [Fintype T] {h : T → 𝔸}
  {c n q : T → ℝ} {r : T → T → Prop} [DecidableRel r] {ψ : Seminorm ℝ 𝔸} {κ M : ℝ}

private theorem mul_exp_le {δ x : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    x * Real.exp (θ * x) ≤ (Real.exp 1 * δ)⁻¹ * Real.exp ((θ + δ) * x) := by
  have h1 := Real.add_one_le_exp (δ * x - 1)
  rw [sub_add_cancel, Real.exp_sub] at h1
  rw [add_mul, Real.exp_add, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (Real.exp_pos 1)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (θ * x)).le
  linarith

private theorem sum_union_le_add {ι : Type*} [DecidableEq ι] (s t : Finset ι) {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) : ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hf i)

/-- The induction behind `sum_nestedNorm_le_of_size`: `m` further commutators with a finite family
of elements `X_s` of size `N_s`. -/
private theorem sum_nestedNorm_family_le
    (hψ : ∀ X Y, ψ ⁅X, Y⁆ ≤ 2 * (ψ X * ‖Y‖ + ‖X‖ * ψ Y)) (hc : ∀ a, ‖h a‖ ≤ c a)
    (hq : ∀ a, ψ (h a) ≤ q a) (hn : ∀ a, 0 ≤ n a)
    (hcomm : ∀ a b, ¬r a b → Commute (h a) (h b)) (hr : ∀ a b, r a b → r b a) (hM0 : 0 ≤ M)
    (hM : ∀ a, ∑ b with r a b, Real.exp (κ * n b) * c b ≤ n a * M) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∀ {σ : Type u} [Fintype σ] (X : σ → 𝔸) (N C Q : σ → ℝ) (R : σ → T → Prop) [DecidableRel R]
      (F G : ℝ), (∀ s, 0 ≤ N s) → (∀ s, ‖X s‖ ≤ C s) → (∀ s, ψ (X s) ≤ Q s) →
      (∀ s b, ¬R s b → Commute (h b) (X s)) →
      (∀ s, ∑ b with R s b, Real.exp (κ * n b) * c b ≤ N s * M) → 0 ≤ G → m * δ ≤ κ →
      ∑ s, Real.exp (m * δ * N s) * Q s ≤ F →
      (∀ b, ∑ s with R s b, Real.exp (m * δ * N s) * C s ≤ n b * (M * G)) →
      ∑ s, nestedNorm ψ h (fun _ ↦ 1) m (X s) ≤
        (2 * M * (Real.exp 1 * δ)⁻¹) ^ m *
          (F + (2 ^ m - 1) * ((∑ a, Real.exp (κ * n a) * q a) * G)) := by
  classical
  have hc0 : ∀ a, 0 ≤ c a := fun a ↦ (norm_nonneg _).trans (hc a)
  have hq0 : ∀ a, 0 ≤ q a := fun a ↦ (apply_nonneg ψ _).trans (hq a)
  set I : ℝ := (Real.exp 1 * δ)⁻¹ with hI
  have hI0 : 0 ≤ I := by positivity
  set W := ∑ a, Real.exp (κ * n a) * q a with hW
  induction m with
  | zero =>
    intro σ _ X N C Q R _ F G _ _ hQ _ _ _ _ hF _
    simp only [nestedNorm, pow_zero, one_mul, sub_self, zero_mul, add_zero, Nat.cast_zero,
      Real.exp_zero] at hF ⊢
    exact (sum_le_sum fun s _ ↦ hQ s).trans hF
  | succ m ih =>
    intro σ _ X N C Q R _ F G hN hC hQ hR hRM hG hκ hF hGb
    have hC0 : ∀ s, 0 ≤ C s := fun s ↦ (norm_nonneg _).trans (hC s)
    have hQ0 : ∀ s, 0 ≤ Q s := fun s ↦ (apply_nonneg ψ _).trans (hQ s)
    push_cast at hκ hF hGb
    have hmκ : m * δ ≤ κ := by linarith
    -- the loss of rate in one commutator
    have hloss : ∀ x, x * Real.exp (m * δ * x) ≤ I * Real.exp ((m + 1) * δ * x) := fun x ↦ by
      have h1 := mul_exp_le (x := x) hδ (m * δ)
      rwa [show m * δ + δ = (m + 1) * δ by ring] at h1
    have hlossκ : ∀ a, n a * Real.exp (m * δ * n a) ≤ I * Real.exp (κ * n a) := fun a ↦
      (hloss _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hκ (hn a))) hI0)
    have hexpκ : ∀ a, Real.exp (m * δ * n a) ≤ Real.exp (κ * n a) := fun a ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmκ (hn a))
    have hRm : ∀ s, ∑ b with R s b, Real.exp (m * δ * n b) * c b ≤ N s * M := fun s ↦
      (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right (hexpκ b) (hc0 b)).trans (hRM s)
    have hGm : ∀ b, ∑ s with R s b, Real.exp (m * δ * N s) * C s ≤ n b * (M * G) := fun b ↦
      (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (hN s))) (hC0 s)).trans (hGb b)
    set Y := 2 * M * I with hY
    have hY0 : 0 ≤ Y := by positivity
    have h1 : ∑ s, nestedNorm ψ h (fun _ ↦ 1) (m + 1) (X s) =
        ∑ x : T × σ, nestedNorm ψ h (fun _ ↦ 1) m ⁅h x.1, X x.2⁆ := by
      simp only [nestedNorm, one_mul]
      rw [Fintype.sum_prod_type, sum_comm]
    rw [h1]
    have hzero : ∀ b s, ¬R s b → ⁅h b, X s⁆ = 0 := fun b s hb ↦ (hR s b hb).lie_eq
    refine (ih (fun x : T × σ ↦ ⁅h x.1, X x.2⁆) (fun x ↦ n x.1 + N x.2)
      (fun x ↦ if R x.2 x.1 then 2 * (c x.1 * C x.2) else 0)
      (fun x ↦ if R x.2 x.1 then 2 * (q x.1 * C x.2 + c x.1 * Q x.2) else 0)
      (fun x b ↦ r x.1 b ∨ R x.2 b) (Y * F + Y * (W * G)) (2 * Y * G)
      (fun x ↦ add_nonneg (hn _) (hN _)) (fun x ↦ ?_) (fun x ↦ ?_) (fun x b hb ↦ ?_) (fun x ↦ ?_)
      (by positivity) hmκ ?_ fun b' ↦ ?_).trans_eq (by ring)
    · split_ifs with hx
      · have h2 := hc x.1
        have h3 := hC x.2
        rw [Ring.lie_def]
        refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
        have h4 := mul_le_mul h2 h3 (norm_nonneg _) (hc0 _)
        linarith [mul_comm ‖h x.1‖ ‖X x.2‖]
      · rw [hzero _ _ hx, norm_zero]
    · split_ifs with hx
      · refine (hψ _ _).trans ?_
        have := hc x.1; have := hC x.2; have := hq x.1; have := hQ x.2
        have := hc0 x.1; have := hq0 x.1
        gcongr
      · rw [hzero _ _ hx, map_zero]
    · push Not at hb
      have h2 := hcomm _ _ (fun h' ↦ hb.1 (hr _ _ h') : ¬r b x.1)
      have h3 := hR _ _ hb.2
      rw [Ring.lie_def]
      exact (h2.mul_right h3).sub_right (h3.mul_right h2)
    · rw [add_mul]
      refine le_trans ?_ (add_le_add (hM x.1) (hRM x.2))
      rw [filter_or]
      exact sum_union_le_add _ _ fun b ↦ mul_nonneg (Real.exp_pos _).le (hc0 b)
    · -- the sum of the seminorms
      have h2 : ∀ x : T × σ, Real.exp (m * δ * (n x.1 + N x.2)) *
          (if R x.2 x.1 then 2 * (q x.1 * C x.2 + c x.1 * Q x.2) else 0) =
          2 * (Real.exp (m * δ * n x.1) * q x.1 *
            (if R x.2 x.1 then Real.exp (m * δ * N x.2) * C x.2 else 0)) +
          2 * (Real.exp (m * δ * N x.2) * Q x.2 *
            (if R x.2 x.1 then Real.exp (m * δ * n x.1) * c x.1 else 0)) := fun x ↦ by
        rw [mul_add, Real.exp_add]
        split_ifs <;> ring
      rw [sum_congr rfl fun x _ ↦ h2 x, sum_add_distrib, Fintype.sum_prod_type,
        Fintype.sum_prod_type_right, add_comm (Y * F)]
      refine add_le_add ?_ ?_
      · simp only [← mul_sum, ← sum_filter]
        rw [hW, sum_mul, mul_sum, mul_sum]
        refine sum_le_sum fun b _ ↦ ?_
        calc _ ≤ 2 * (Real.exp (m * δ * n b) * q b * (n b * (M * G))) := by
              have := hq0 b; have := hGm b; gcongr
          _ = 2 * (n b * Real.exp (m * δ * n b)) * (q b * (M * G)) := by ring
          _ ≤ 2 * (I * Real.exp (κ * n b)) * (q b * (M * G)) := by
              have := hq0 b; have := hlossκ b; gcongr
          _ = _ := by rw [hY]; ring
      · simp only [← mul_sum, ← sum_filter]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hF hY0)
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun s _ ↦ ?_
        calc _ ≤ 2 * (Real.exp (m * δ * N s) * Q s * (N s * M)) := by
              have := hQ0 s; have := hRm s; gcongr
          _ = 2 * (N s * Real.exp (m * δ * N s)) * (Q s * M) := by ring
          _ ≤ 2 * (I * Real.exp ((m + 1) * δ * N s)) * (Q s * M) := by
              have := hQ0 s; have := hloss (N s); gcongr
          _ = _ := by rw [hY]; ring
    · -- the terms related to `b'`
      set f : T → σ → ℝ := fun b s ↦ if R s b then
        2 * ((Real.exp (m * δ * n b) * c b) * (Real.exp (m * δ * N s) * C s)) else 0 with hf
      have hf0 : ∀ b s, 0 ≤ f b s := fun b s ↦ by
        have := hc0 b; have := hC0 s
        simp only [hf]
        split_ifs <;> positivity
      have h2 : ∀ x : T × σ, Real.exp (m * δ * (n x.1 + N x.2)) *
          (if R x.2 x.1 then 2 * (c x.1 * C x.2) else 0) = f x.1 x.2 := fun x ↦ by
        simp only [hf]
        rw [mul_add, Real.exp_add]
        split_ifs <;> ring
      rw [sum_congr rfl fun x _ ↦ h2 x, filter_or]
      refine (sum_union_le_add _ _ fun x ↦ hf0 _ _).trans ?_
      rw [sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
      have h3 : ∑ b, ∑ s, (if r b b' then f b s else 0) ≤ Y * G * (n b' * M) := by
        calc _ = ∑ b with r b b', 2 * (Real.exp (m * δ * n b) * c b *
              ∑ s with R s b, Real.exp (m * δ * N s) * C s) := by
              rw [sum_filter]
              refine sum_congr rfl fun b _ ↦ ?_
              split_ifs
              · simp only [hf, mul_sum, sum_filter]
                exact sum_congr rfl fun s _ ↦ by split_ifs <;> simp
              · simp
          _ ≤ ∑ b with r b b', Y * G * (Real.exp (κ * n b) * c b) := by
              refine sum_le_sum fun b _ ↦ ?_
              calc _ ≤ 2 * (Real.exp (m * δ * n b) * c b * (n b * (M * G))) := by
                    have := hc0 b; have := hGm b; gcongr
                _ = 2 * (n b * Real.exp (m * δ * n b)) * (c b * (M * G)) := by ring
                _ ≤ 2 * (I * Real.exp (κ * n b)) * (c b * (M * G)) := by
                    have := hc0 b; have := hlossκ b; gcongr
                _ = _ := by rw [hY]; ring
          _ ≤ _ := by
              rw [← mul_sum]
              refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hM b')) (by positivity)
              exact sum_congr (filter_congr fun b _ ↦ ⟨hr _ _, hr _ _⟩) fun _ _ ↦ rfl
      have h4 : ∑ s, ∑ b, (if R s b' then f b s else 0) ≤ Y * (n b' * (M * G)) := by
        calc _ = ∑ s with R s b', 2 * (Real.exp (m * δ * N s) * C s *
              ∑ b with R s b, Real.exp (m * δ * n b) * c b) := by
              rw [sum_filter]
              refine sum_congr rfl fun s _ ↦ ?_
              split_ifs
              · simp only [hf, mul_sum, sum_filter]
                exact sum_congr rfl fun b _ ↦ by split_ifs <;> ring
              · simp
          _ ≤ ∑ s with R s b', Y * (Real.exp ((m + 1) * δ * N s) * C s) := by
              refine sum_le_sum fun s _ ↦ ?_
              calc _ ≤ 2 * (Real.exp (m * δ * N s) * C s * (N s * M)) := by
                    have := hC0 s; have := hRm s; gcongr
                _ = 2 * (N s * Real.exp (m * δ * N s)) * (C s * M) := by ring
                _ ≤ 2 * (I * Real.exp ((m + 1) * δ * N s)) * (C s * M) := by
                    have := hC0 s; have := hloss (N s); gcongr
                _ = _ := by rw [hY]; ring
          _ ≤ _ := by
              rw [← mul_sum]
              exact mul_le_mul_of_nonneg_left (hGb b') hY0
      linarith

/-- **Nested commutators of terms of any size.** Let `h_a`, `a ∈ T`, be finitely many elements of a
normed algebra with `‖h_a‖ ≤ c_a` such that `h_a` and `h_b` commute unless `r a b`, for a symmetric
relation `r`, and let the terms have sizes `n_a ≥ 0` with `∑_{b : r a b} e^{κ n_b} c_b ≤ n_a M` for
every `a` and some `κ > 0`. If the seminorm `ψ` satisfies
`ψ([X, Y]) ≤ 2 (ψ(X) ‖Y‖ + ‖X‖ ψ(Y))` and `ψ(h_a) ≤ q_a`, then the sum of `ψ` over all nested
commutators of `p + 1` terms is at most `p! (4M/κ)^p ∑_a e^{κ n_a} q_a`. -/
theorem sum_nestedNorm_le_of_size
    (hψ : ∀ X Y, ψ ⁅X, Y⁆ ≤ 2 * (ψ X * ‖Y‖ + ‖X‖ * ψ Y)) (hc : ∀ a, ‖h a‖ ≤ c a)
    (hq : ∀ a, ψ (h a) ≤ q a) (hn : ∀ a, 0 ≤ n a)
    (hcomm : ∀ a b, ¬r a b → Commute (h a) (h b)) (hr : ∀ a b, r a b → r b a) (hM0 : 0 ≤ M)
    (hM : ∀ a, ∑ b with r a b, Real.exp (κ * n b) * c b ≤ n a * M) (hκ : 0 < κ) (p : ℕ) :
    ∑ a, nestedNorm ψ h (fun _ ↦ 1) p (h a) ≤
      p ! * (4 * M / κ) ^ p * ∑ a, Real.exp (κ * n a) * q a := by
  have hc0 : ∀ a, 0 ≤ c a := fun a ↦ (norm_nonneg _).trans (hc a)
  have hq0 : ∀ a, 0 ≤ q a := fun a ↦ (apply_nonneg ψ _).trans (hq a)
  set W := ∑ a, Real.exp (κ * n a) * q a with hW
  have hW0 : 0 ≤ W := sum_nonneg fun a _ ↦ mul_nonneg (Real.exp_pos _).le (hq0 a)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [nestedNorm, Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul]
    exact sum_le_sum fun a _ ↦ (hq a).trans (le_mul_of_one_le_left (hq0 a)
      (Real.one_le_exp (mul_nonneg hκ.le (hn a))))
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hpκ : p * (κ / p) = κ := mul_div_cancel₀ κ hp'.ne'
  have h1 := sum_nestedNorm_family_le hψ hc hq hn hcomm hr hM0 hM (div_pos hκ hp') p h n c q r W 1
    hn hc hq (fun s b hb ↦ (hcomm s b hb).symm) hM zero_le_one hpκ.le (by rw [hpκ]) fun b ↦ by
      rw [hpκ, mul_one]
      refine le_trans (le_of_eq ?_) (hM b)
      exact sum_congr (filter_congr fun a _ ↦ ⟨hr _ _, hr _ _⟩) fun _ _ ↦ rfl
  refine h1.trans ?_
  have h2 : (p : ℝ) ^ p / p ! ≤ Real.exp p := Real.pow_div_factorial_le_exp _ hp'.le _
  have h3 : (p : ℝ) ^ p * (Real.exp 1)⁻¹ ^ p ≤ p ! := by
    rw [div_le_iff₀ (by positivity)] at h2
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← Real.exp_natCast_mul, mul_one,
      mul_comm]
    exact h2
  calc _ = (4 * M / κ) ^ p * ((p : ℝ) ^ p * (Real.exp 1)⁻¹ ^ p) * W := by
        rw [show 4 * M / κ = 2 * (2 * M / κ) by ring, mul_pow 2 (2 * M / κ), ← hW,
          show 2 * M * (Real.exp 1 * (κ / p))⁻¹ = 2 * M / κ * p * (Real.exp 1)⁻¹ by
            field_simp, mul_pow, mul_pow]
        ring
    _ ≤ (4 * M / κ) ^ p * p ! * W := by gcongr
    _ = _ := by ring

end ProductFormula
