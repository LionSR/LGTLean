/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PairChain

/-!
# Away from the resonance the string stays for all times

* `LGT.TwoLevel.survival_ge`: if a site has the weight `x²` in a normalized eigenvector of a real
  symmetric matrix `H`, then `|⟨S, e^{-itH} S⟩| ≥ 2 x² - 1` for all times `t`.
* `LGT.TwoLevel.lowest_survival_ge`, `LGT.TwoLevel.next_survival_ge`: this for a site that has the
  lowest diagonal element, or the lowest but one, up to a form-bounded perturbation.
* `LGT.PairChain.survival_ge`: **the string without quarks on the chain of pairs stays for all
  times** if `2 M` differs from its energy `k a` at least by `Δ ≫ θ² / a`, for `2 M ≥ (k - 1/4) a`.
  The bounds do not depend on the length `k`.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace TwoLevel

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Matrix X X ℝ} (hH : H.IsSymm)
include hH

/-- **A site close to an eigenvector stays for all times.** -/
theorem survival_ge {E : ℝ} {φ : X → ℝ} (hφ0 : φ ⬝ᵥ φ = 1) (hφE : H *ᵥ φ = E • φ) (S : X)
    (T : ℝ) : 2 * φ S ^ 2 - 1 ≤
      ‖NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) S S‖ := by
  set x := φ S with hx
  set A : Matrix X X ℂ := H.map Complex.ofReal with hA
  set U := NormedSpace.exp ((-T) • (Complex.I • A)) with hU
  have hUeq : NormedSpace.exp ((T : ℂ) • (-Complex.I • A)) = U := by
    rw [hU]
    congr 1
    rw [Complex.coe_smul, neg_smul, smul_neg, neg_smul]
  rw [hUeq]
  let c' : (X → ℝ) → X → ℂ := fun y z ↦ (y z : ℂ)
  have hAh : A.IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    rw [hA, map_apply, map_apply, hH.apply, Complex.star_def, Complex.conj_ofReal]
  have hUt : Uᵀ = U := by
    rw [hU, ← Matrix.exp_transpose, transpose_smul, transpose_smul, hA, ← transpose_map, hH.eq]
  have hUu : U ∈ unitary (Matrix X X ℂ) :=
    PeriodicAverage.exp_smul_I_smul_mem_unitary hAh (-T)
  obtain ⟨e₀, he₀, hU0⟩ : ∃ e₀ : ℂ, ‖e₀‖ = 1 ∧ U *ᵥ c' φ = e₀ • c' φ := by
    refine ⟨Complex.exp (-(T * E : ℝ) * Complex.I), ?_,
      ManyBody.exp_mulVec_of_eigenvector hAh ?_ T⟩
    · rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    · funext z
      have h1 := congrFun hφE z
      simp only [c', hA, mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      exact_mod_cast h1
  have hdot : ∀ y z, c' y ⬝ᵥ c' z = ((y ⬝ᵥ z : ℝ) : ℂ) := fun y z ↦ by
    simp only [c', dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  set ρ : X → ℝ := Pi.single S 1 - x • φ with hρ
  have ho : φ ⬝ᵥ ρ = 0 := by
    simp only [hρ, dotProduct_sub, dotProduct_single, dotProduct_smul, hφ0, smul_eq_mul]
    ring
  have hn : ρ ⬝ᵥ ρ = 1 - x ^ 2 := by
    nth_rw 1 [hρ]
    rw [sub_dotProduct, smul_dotProduct, ho, single_dotProduct, hρ]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  have hsplit : c' (Pi.single S 1) = (x : ℂ) • c' φ + c' ρ := by
    funext z
    simp only [c', hρ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have horthU : c' φ ⬝ᵥ U *ᵥ c' ρ = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hUt, hU0, smul_dotProduct, hdot, ho,
      Complex.ofReal_zero, smul_zero]
  have hentry : U S S = c' (Pi.single S 1) ⬝ᵥ U *ᵥ c' (Pi.single S 1) := by
    have h1 : c' (Pi.single S 1) = Pi.single S 1 := funext fun y ↦ by
      by_cases h : y = S
      · subst h; simp [c']
      · simp [c', h]
    rw [h1, mulVec_single_one, single_dotProduct, one_mul]
    rfl
  have hamp : U S S = e₀ * ((x ^ 2 : ℝ) : ℂ) + c' ρ ⬝ᵥ U *ᵥ c' ρ := by
    have h1 : c' (Pi.single S 1) ⬝ᵥ c' φ = x := by
      rw [hdot, single_dotProduct, one_mul]
    have h2 : c' (Pi.single S 1) ⬝ᵥ U *ᵥ c' ρ = c' ρ ⬝ᵥ U *ᵥ c' ρ := by
      rw [hsplit, add_dotProduct, smul_dotProduct, horthU, smul_zero, zero_add]
    rw [hentry]
    nth_rw 2 [hsplit]
    rw [mulVec_add, mulVec_smul, hU0, dotProduct_add, h2, dotProduct_smul, dotProduct_smul, h1]
    simp only [smul_eq_mul]
    push_cast
    ring
  have hrest : ‖c' ρ ⬝ᵥ U *ᵥ c' ρ‖ ≤ 1 - x ^ 2 := by
    have h1 : star (c' ρ) = c' ρ := funext fun z ↦ Complex.conj_ofReal _
    have h2 := ManyBody.norm_star_dotProduct_le (c' ρ) (U *ᵥ c' ρ)
    rw [h1, ManyBody.norm_toLp_mulVec_of_mem_unitary hUu, ← sq] at h2
    refine h2.trans_eq ?_
    rw [EuclideanSpace.norm_sq_eq, ← hn, dotProduct]
    refine sum_congr rfl fun z _ ↦ ?_
    change ‖(ρ z : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  have hlow : x ^ 2 ≤ ‖U S S‖ + ‖c' ρ ⬝ᵥ U *ᵥ c' ρ‖ := by
    calc x ^ 2 = ‖e₀ * ((x ^ 2 : ℝ) : ℂ)‖ := by
          rw [norm_mul, he₀, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg x)]
      _ = ‖U S S - c' ρ ⬝ᵥ U *ᵥ c' ρ‖ := by rw [hamp, add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  linarith

omit hH in
theorem form_single (x : X) : Pi.single x (1 : ℝ) ⬝ᵥ H *ᵥ Pi.single x 1 = H x x := by
  rw [mulVec_single_one, single_dotProduct, one_mul]
  rfl

omit hH in
/-- The weight outside one site. -/
theorem one_site_le {W : X → ℝ} {κ Δ : ℝ} {S : X}
    (hform : ∀ y : X → ℝ, ∑ x, W x * y x ^ 2 - κ * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) (hWS : W S = H S S)
    (hW : ∀ x, x ≠ S → H S S + Δ ≤ W x) {φ : X → ℝ} (hφ : φ ⬝ᵥ φ = 1) :
    H S S + Δ * (1 - φ S ^ 2) - κ ≤ φ ⬝ᵥ H *ᵥ φ := by
  refine le_trans ?_ (hform φ)
  have h1 : ∑ x, φ x ^ 2 = 1 := by
    rw [← hφ]
    exact sum_congr rfl fun x _ ↦ sq _
  rw [← add_sum_erase _ _ (mem_univ S)] at h1
  rw [← add_sum_erase _ _ (mem_univ S), hφ, hWS, mul_one]
  have h2 : (H S S + Δ) * ∑ x ∈ univ.erase S, φ x ^ 2 ≤ ∑ x ∈ univ.erase S, W x * φ x ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun x hx ↦
      mul_le_mul_of_nonneg_right (hW x (ne_of_mem_erase hx)) (sq_nonneg _)
  rw [show ∑ x ∈ univ.erase S, φ x ^ 2 = 1 - φ S ^ 2 by linarith] at h2
  linarith

/-- **The site with the lowest diagonal element** stays for all times: if the form of `H` is at
least the diagonal form of `W` minus `κ`, and `W` exceeds `H_SS = W_S` by `Δ` elsewhere, then
`|⟨S, e^{-itH} S⟩| ≥ 1 - 2 κ / Δ`. -/
theorem lowest_survival_ge (hneg : ∀ x y, x ≠ y → H x y ≤ 0) {W : X → ℝ} {κ Δ : ℝ} (hΔ : 0 < Δ)
    {S : X} (hform : ∀ y : X → ℝ, ∑ x, W x * y x ^ 2 - κ * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y)
    (hWS : W S = H S S) (hW : ∀ x, x ≠ S → H S S + Δ ≤ W x) (T : ℝ) : 1 - 2 * (κ / Δ) ≤
      ‖NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) S S‖ := by
  have : Nonempty X := ⟨S⟩
  obtain ⟨E, φ, hφ, -⟩ := exists_isGroundState hH hneg
  have h1 := one_site_le hform hWS hW hφ.normalized
  have h2 := hφ.le (Pi.single S 1)
  rw [form_single, single_dotProduct, Pi.single_eq_same, one_mul, mul_one] at h2
  rw [hφ.eigen, dotProduct_smul, hφ.normalized, smul_eq_mul, mul_one] at h1
  have h3 : 1 - φ S ^ 2 ≤ κ / Δ := by
    rw [le_div_iff₀ hΔ]
    linarith
  linarith [survival_ge hH hφ.normalized hφ.eigen S T]

/-- **The site with the lowest diagonal element but one** stays for all times: if `H_BB` is lower
than `H_SS` by `δ` and all others are higher than `H_SS` by `g`, up to the form bound `κ`, then
`|⟨S, e^{-itH} S⟩| ≥ 1 - 2 (κ / δ + 2 κ / g)`. -/
theorem next_survival_ge (hneg : ∀ x y, x ≠ y → H x y ≤ 0) {W : X → ℝ} {κ δ g : ℝ} (hκ : 0 ≤ κ)
    (hδ : 0 < δ) (hg : 0 < g) {S B : X} (hSB : S ≠ B)
    (hform : ∀ y : X → ℝ, ∑ x, W x * y x ^ 2 - κ * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) (hWS : W S = H S S)
    (hWB : W B = H B B) (hBS : H S S = H B B + δ) (h0 : H S B = 0)
    (hW : ∀ x, x ≠ S → x ≠ B → H S S + g ≤ W x) (T : ℝ) : 1 - 2 * (κ / δ + 2 * κ / g) ≤
      ‖NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) S S‖ := by
  have : Nonempty X := ⟨S⟩
  rcases le_or_gt 1 (κ / δ) with hκδ | hκδ
  · have h1 : 0 ≤ 2 * κ / g := by positivity
    exact le_trans (by linarith) (norm_nonneg _)
  obtain ⟨E, φ, hφ, -⟩ := exists_isGroundState hH hneg
  -- the ground state is close to `B`
  have h1 := one_site_le (Δ := δ) hform hWB (fun x hx ↦ by
    by_cases hxS : x = S
    · rw [hxS, hWS, hBS]
    · linarith [hW x hxS hx]) hφ.normalized
  have h2 := hφ.le (Pi.single B 1)
  rw [form_single, single_dotProduct, Pi.single_eq_same, one_mul, mul_one] at h2
  rw [hφ.eigen, dotProduct_smul, hφ.normalized, smul_eq_mul, mul_one] at h1
  have h3 : 1 - φ B ^ 2 ≤ κ / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  -- a trial vector orthogonal to it
  set v : X → ℝ := φ B • Pi.single S 1 - φ S • Pi.single B 1 with hv
  have hφv : φ ⬝ᵥ v = 0 := by
    rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
    simp only [smul_eq_mul]
    ring
  have hvv : v ⬝ᵥ v = φ B ^ 2 + φ S ^ 2 := by
    rw [hv, sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct]
    simp [hSB, hSB.symm]
    ring
  have hvv0 : 0 < v ⬝ᵥ v := by
    rw [hvv]
    have h4 : 0 < φ B ^ 2 := by linarith
    linarith [sq_nonneg (φ S)]
  have hvH : v ⬝ᵥ H *ᵥ v = φ B ^ 2 * H S S + φ S ^ 2 * H B B := by
    have h4 : H B S = 0 := by rw [hH.apply]; exact h0
    rw [hv, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct]
    simp [Matrix.col_apply, h0, h4]
    ring
  obtain ⟨E', φ', -, hφ1, horth, heig, hmin⟩ := exists_next_eigenvector hH hφ
    ⟨(√(v ⬝ᵥ v))⁻¹ • v, by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hvv0.le, inv_mul_cancel₀ hvv0.ne'], by
      rw [dotProduct_smul, hφv, smul_zero]⟩
  have hE' : E' ≤ H S S := by
    have h4 := hmin v hφv
    rw [hvH] at h4
    refine le_of_mul_le_mul_right (h4.trans ?_) hvv0
    rw [hvv]
    have h5 : φ S ^ 2 * H B B ≤ φ S ^ 2 * H S S :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith
  -- its weight at `B` is small
  have h4 : φ' B ^ 2 ≤ κ / δ := by
    refine le_trans ?_ h3
    have h5 : 0 ≤ (Pi.single B 1 - φ B • φ - φ' B • φ') ⬝ᵥ
        (Pi.single B 1 - φ B • φ - φ' B • φ') := sum_nonneg fun x _ ↦ mul_self_nonneg _
    have horth' : φ' ⬝ᵥ φ = 0 := by rw [dotProduct_comm]; exact horth
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hφ.normalized, hφ1, horth, horth', dotProduct_single, single_dotProduct, Pi.sub_apply,
      Pi.smul_apply, Pi.single_eq_same] at h5
    nlinarith
  have h5 := weight_le hSB hform hWS hWB (g := g) (fun x hx hx' ↦ by
    rw [max_eq_left (by linarith)]
    exact hW x hx hx') hφ1
  rw [heig, dotProduct_smul, hφ1, smul_eq_mul, mul_one, max_eq_left (by linarith)] at h5
  have h6 : 1 - φ' S ^ 2 - φ' B ^ 2 ≤ 2 * κ / g := by
    rw [le_div_iff₀ hg]
    have h7 : δ * φ' B ^ 2 ≤ κ := by
      rw [le_div_iff₀ hδ] at h4
      linarith
    nlinarith
  linarith [survival_ge hH hφ1 heig S T]

end TwoLevel

namespace PairChain

open TwoLevel

variable {k : ℕ} {ε : ℤ → ℝ} {a M : ℝ} (hε : IsFluxEnergy ε a)
include hε

/-- Above the resonance the string without quarks has the lowest energy. -/
theorem energy_ge_of_le (hk : 2 ≤ k) (ha : 0 < a) {Δ : ℝ} (hΔ : 0 < Δ) (hΔa : Δ ≤ a / 4)
    (hM : k * a + Δ ≤ 2 * M) {d : Fin (k + 1) → Bool} (hd : Reach d) (h0 : d ≠ path k 0) :
    k * a + Δ ≤ energy ε M d - M / 8 * pairs d := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hka : 2 * a ≤ k * a := by gcongr
  have hM0 : 0 < M := by linarith
  have hsum : 0 ≤ ∑ e : Fin k, ε (charge d e) := sum_nonneg fun e _ ↦ hε.nonneg _
  have hpn : (pairs d : ℝ) ≤ number d := by exact_mod_cast pairs_le_number d
  have hn0 : number d ≠ 0 := fun h ↦ h0 (by rw [path_zero]; exact eq_of_number_eq_zero h)
  have hn1 := hd.number_ne_one
  rw [energy]
  rcases Nat.lt_or_ge 2 (number d) with hn | hn
  · have hn' : (3 : ℝ) ≤ number d := by exact_mod_cast hn
    have h2 : M / 8 * pairs d ≤ M / 8 * number d := by gcongr
    have h3 : M * 3 ≤ M * number d := by gcongr
    linarith
  · have hn2 : number d = 2 := by omega
    obtain ⟨i, j, hij, h2, h3⟩ := hd.number_eq_two hn2
    have hij' : i.1 < j.1 := hij
    have hj : j.1 ≤ k := Nat.lt_succ_iff.1 j.2
    have hzero : ∀ e : Fin k, ¬(i.1 ≤ e.1 ∧ e.1 < j.1) → ε (charge d e) = a := fun e he ↦ by
      rw [h3, ite_eq_right he, hε.zero]
    rw [hn2] at hpn ⊢
    push_cast at hpn ⊢
    by_cases hadj : j.1 = i.1 + 1
    · have h4 : (k - 1) * a ≤ ∑ e : Fin k, ε (charge d e) := by
        rw [← add_sum_erase _ _ (mem_univ (⟨i.1, by omega⟩ : Fin k))]
        have h5 : ∑ e ∈ univ.erase (⟨i.1, by omega⟩ : Fin k), ε (charge d e) = (k - 1) * a := by
          rw [sum_congr rfl fun e he ↦ hzero e fun h ↦ ne_of_mem_erase he (Fin.ext (by
              change e.1 = i.1
              omega)), sum_const, card_erase_of_mem (mem_univ _), card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        rw [h5]
        linarith [hε.nonneg (charge d i.1)]
      have h5 : M / 8 * pairs d ≤ M / 8 * 2 := by gcongr
      linarith
    · have h4 : pairs d = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun e _ he ↦ by
        have h5 := (h2 _).1 he.1
        have h6 := (h2 _).1 he.2
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h5 h6
        omega)
      rw [h4, Nat.cast_zero, mul_zero, sub_zero]
      linarith

/-- **Away from the resonance the string stays for all times.** Let the hopping amplitudes satisfy
`0 ≤ w_e ≤ θ`, `k ≥ 3` odd, `0 < Δ ≤ a / 4`, and `2 M ≥ k a + Δ` or `k a - a / 4 ≤ 2 M ≤ k a - Δ`.
Then the amplitude to find the string without quarks unchanged is at least `1 - 72 θ² / (a Δ)` at
every time. -/
theorem survival_ge (hk : k % 2 = 1) (hk3 : 3 ≤ k) (ha : 0 < a) {w : Fin k → ℝ} {θ Δ : ℝ}
    (hθ : 0 < θ) (hw₀ : ∀ e, 0 ≤ w e) (hw : ∀ e, w e ≤ θ) (hΔ : 0 < Δ) (hΔa : Δ ≤ a / 4)
    (hM : k * a + Δ ≤ 2 * M ∨ k * a - a / 4 ≤ 2 * M ∧ 2 * M ≤ k * a - Δ) (T : ℝ) :
    1 - 72 * (θ ^ 2 / (a * Δ)) ≤ ‖NormedSpace.exp ((T : ℂ) • (-Complex.I •
      (ham ε w M).map Complex.ofReal)) (pathConf hk 0) (pathConf hk 0)‖ := by
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hka : 3 * a ≤ k * a := by gcongr
  have hS : (pathConf hk 0).1 = path k 0 := pathConf_val hk (by omega)
  have hB : (pathConf hk k).1 = path k k := pathConf_val hk le_rfl
  have hSB : pathConf hk 0 ≠ pathConf hk k := fun h ↦ by
    have h1 := path_injOn hk (show 0 ≤ k by omega) (show k ≤ k from le_rfl)
      (by rw [← hS, ← hB, h])
    omega
  have hneg : ∀ x y : Conf k, x ≠ y → ham ε w M x y ≤ 0 := fun x y h ↦ by
    rw [ham_ne w h]
    exact neg_nonpos.2 (hopMatrix_nonneg hw₀ x y)
  have hdS : ham ε w M (pathConf hk 0) (pathConf hk 0) = k * a := by
    rw [ham_self, hS, path_zero, energy_string hε]
  have hdB : ham ε w M (pathConf hk k) (pathConf hk k) = 2 * M := by
    rw [ham_self, hB, energy_broken hε hk]
  have hM1 : 11 / 12 * (k * a) ≤ 2 * M := by rcases hM with h | h <;> linarith [h]
  have hM0 : 0 < M := by linarith
  have hκ : 8 * k * θ ^ 2 / M ≤ 18 * (θ ^ 2 / a) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hM0 ha]
    nlinarith [sq_nonneg θ]
  have hθ2 : 0 < θ ^ 2 / a := by positivity
  have hq : θ ^ 2 / (a * Δ) = θ ^ 2 / a / Δ := by rw [div_div]
  have hpS : pairs (path k 0) = 0 := by rw [path_zero]; simp [pairs]
  have hWS : energy ε M (pathConf hk 0).1 - M / 8 * pairs (pathConf hk 0).1 =
      ham ε w M (pathConf hk 0) (pathConf hk 0) := by
    rw [ham_self, hS, hpS, Nat.cast_zero, mul_zero, sub_zero]
  have hform := form_ham_ge (ε := ε) hM0 hθ hw₀ hw
  rw [hq]
  rcases hM with hM | ⟨hM2, hM3⟩
  · refine le_trans ?_ (lowest_survival_ge (isSymm_ham w) hneg hΔ hform hWS (fun x hx ↦ ?_) T)
    · have h1 : 8 * k * θ ^ 2 / M / Δ ≤ 18 * (θ ^ 2 / a) / Δ := by gcongr
      have h2 : 18 * (θ ^ 2 / a) / Δ = 18 * (θ ^ 2 / a / Δ) := by ring
      have h3 : 0 < θ ^ 2 / a / Δ := by positivity
      linarith
    · rw [hdS]
      exact energy_ge_of_le hε (by omega) ha hΔ hΔa hM x.2 fun h ↦
        hx (Subtype.ext (h.trans hS.symm))
  · have hpB : pairs (path k k) = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun e _ he ↦ by
      have h1 := he.1
      have h2 := he.2
      simp only [path, hk, ite_true, decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega)
    have hWB : energy ε M (pathConf hk k).1 - M / 8 * pairs (pathConf hk k).1 =
        ham ε w M (pathConf hk k) (pathConf hk k) := by
      rw [ham_self, hB, hpB, Nat.cast_zero, mul_zero, sub_zero]
    have h0 : ham ε w M (pathConf hk 0) (pathConf hk k) = 0 := by
      rw [ham_ne w hSB]
      refine neg_eq_zero.2 (sum_eq_zero fun e _ ↦ ite_eq_right fun h ↦ ?_)
      have h3 := h.2
      rw [hS, hB, path_zero] at h3
      have h4 : ∀ v : Fin (k + 1), v.1 = 0 ∨ v.1 = k → v.1 = e.1 ∨ v.1 = e.1 + 1 := fun v hv ↦ by
        by_contra hc
        have h5 := congrFun h3 v
        have h6 : ¬(v = e.castSucc ∨ v = e.succ) := by
          simpa only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] using hc
        rw [flip, ite_eq_right h6, path, ite_eq_left hk, decide_eq_false_iff_not] at h5
        exact h5 hv
      have h5 := h4 0 (Or.inl rfl)
      have h6 := h4 (Fin.last k) (Or.inr rfl)
      rw [Fin.val_zero] at h5
      rw [Fin.val_last] at h6
      omega
    refine le_trans ?_ (next_survival_ge (isSymm_ham w) hneg (κ := 8 * k * θ ^ 2 / M)
      (δ := k * a - 2 * M) (g := a / 2) (by positivity) (by linarith) (by positivity) hSB hform hWS
      hWB (by rw [hdS, hdB]; ring) h0 (fun x hx hx' ↦ ?_) T)
    · have h1 : 8 * k * θ ^ 2 / M / (k * a - 2 * M) ≤ 18 * (θ ^ 2 / a) / Δ := by
        gcongr
        linarith
      have h2 : 2 * (8 * k * θ ^ 2 / M) / (a / 2) ≤ 18 * (θ ^ 2 / a) / Δ := by
        rw [div_le_div_iff₀ (by positivity) hΔ]
        nlinarith
      have h3 : 18 * (θ ^ 2 / a) / Δ = 18 * (θ ^ 2 / a / Δ) := by ring
      linarith
    · have h1 := energy_ge hε hk hk3 ha (M := M) (by rw [abs_le]; constructor <;> linarith) x.2
        (fun h ↦ hx (Subtype.ext (h.trans hS.symm))) fun h ↦ hx' (Subtype.ext (h.trans hB.symm))
      rw [hdS]
      exact le_trans (by linarith [le_max_left ((k : ℝ) * a) (2 * M)]) h1

end PairChain

end LGT
