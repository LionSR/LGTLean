/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SpinHalfChainGroundState

/-!
# The norms of the states of the paths of spins

The states `LGT.SpinHalfChain.pathState` are orthogonal and not normalized. For two neighbouring
vertices with an empty and a full vertex, `d / 2` the spin to their left, the norms of the four
states that the hop connects are related by

`‖(up, down)‖² = (d + 1) (d + 2) ‖(empty, full)‖²`, `‖(down, up)‖² = d (d + 1) ‖(empty, full)‖²`,
`‖(full, empty)‖ = ‖(empty, full)‖`

(`LGT.SpinHalfChain.normSq_replace`). They follow from the commutator `[T, T†] = n_u - n_v` of the
hop `T` with its adjoint, and from the coefficients of `T` alone.

The statements mention no gauge theory; the file moves to QICLean.
-/

open ManyBody
open scoped ComplexConjugate ComplexOrder

namespace LGT

namespace SpinHalfChain

noncomputable section

variable {F V κ : Type*} [AddCommGroup F] [Module ℂ F] {cd c : V → Fin 2 → Module.End ℂ F} {Ω : F}
  {e : ℕ → V} {N : ℕ} {b : Module.Basis κ ℂ F}

/-- **The commutator of a hop and its reverse** is the difference of the numbers. -/
theorem fermionHop_mul_reverse (h : IsFermion cd c Ω) {u v : V} (huv : u ≠ v) :
    fermionHop cd c u v * fermionHop cd c v u =
      fermionHop cd c v u * fermionHop cd c u v + (siteNumber cd c u - siteNumber cd c v) := by
  classical
  have h1 : ∀ a s : Fin 2, cd u a * c v a * (cd v s * c u s) = cd v s * c u s * (cd u a * c v a) +
      ((if a = s then cd u a * c u s else 0) - if s = a then cd v s * c v a else 0) := fun a s ↦ by
    have key : ∀ u v a a', c u a * cd v a' = (if u = v ∧ a = a' then 1 else 0) - cd v a' * c u a :=
      fun u v a a' ↦ by
        split_ifs with h1
        · obtain ⟨rfl, rfl⟩ := h1
          exact h.c_cd_self _ _
        · rw [zero_sub]
          exact h.c_cd _ _ _ _ (by tauto)
    have e1 : cd u a * c v a * (cd v s * c u s) =
        cd u a * (if v = v ∧ a = s then 1 else 0) * c u s - cd u a * cd v s * (c v a * c u s) := by
      calc _ = cd u a * (c v a * cd v s) * c u s := by noncomm_ring
        _ = _ := by rw [key]; noncomm_ring
    have e2 : cd v s * c u s * (cd u a * c v a) =
        cd v s * (if u = u ∧ s = a then 1 else 0) * c v a - cd u a * cd v s * (c v a * c u s) := by
      calc _ = cd v s * (c u s * cd u a) * c v a := by noncomm_ring
        _ = cd v s * (if u = u ∧ s = a then 1 else 0) * c v a -
            cd v s * cd u a * (c u s * c v a) := by rw [key]; noncomm_ring
        _ = _ := by rw [h.cd_cd v u, h.c_c u v]; noncomm_ring
    rw [e1, e2]
    simp only [true_and]
    split_ifs <;> noncomm_ring
  simp only [fermionHop, siteNumber, mul_add, add_mul, h1]
  simp
  abel

section

variable (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (h : IsFermion cd c Ω)
  (he : Set.InjOn e (Set.Iio N))
include hb h he

/-- The norm of the reversed hop of a state with given numbers at the two vertices. -/
theorem normSq_reverse {s : ℕ → Site} {k : ℕ} (hk : k + 2 ≤ N) :
    basisInner b (fermionHop cd c (e (k + 1)) (e k) (pathState cd Ω e N s))
        (fermionHop cd c (e (k + 1)) (e k) (pathState cd Ω e N s)) =
      basisInner b (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s))
        (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s)) +
      ((s k).number - (s (k + 1)).number : ℂ) *
        basisInner b (pathState cd Ω e N s) (pathState cd Ω e N s) := by
  have hne : e k ≠ e (k + 1) := fun h' ↦ by
    have := he (show k < N by omega) (show k + 1 < N by omega) h'
    omega
  have h1 := LinearMap.congr_fun (fermionHop_mul_reverse h hne) (pathState cd Ω e N s)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
    siteNumber_pathState h he s (show k < N by omega),
    siteNumber_pathState h he s (show k + 1 < N by omega)] at h1
  rw [isAdjoint_fermionHop hb, isAdjoint_fermionHop hb (e k), h1, map_add, map_sub, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, sub_mul]

/-- The square of the norm of a state. -/
def normSq (b : Module.Basis κ ℂ F) (x : F) : ℝ := (basisInner b x x).re

omit hb h he in
theorem basisInner_self (x : F) : basisInner b x x = (normSq b x : ℂ) :=
  Complex.eq_re_of_ofReal_le (r := 0) (by simpa using basisInner_self_nonneg b x)

omit hb h he in
theorem normSq_nonneg (x : F) : 0 ≤ normSq b x :=
    (Complex.nonneg_iff.1 (basisInner_self_nonneg b x)).1

omit hb h he in
theorem normSq_pos {x : F} (hx : x ≠ 0) : 0 < normSq b x :=
  lt_of_le_of_ne (normSq_nonneg x) fun h ↦ hx ((basisInner_self_eq_zero_iff b).1 (by
    rw [basisInner_self, ← h, Complex.ofReal_zero]))

omit hb h he in
theorem normSq_smul (r : ℝ) (x : F) : normSq b ((r : ℂ) • x) = r ^ 2 * normSq b x := by
  have h1 := basisInner_self (b := b) ((r : ℂ) • x)
  simp only [map_smulₛₗ, LinearMap.smul_apply, basisInner_self, Complex.conj_ofReal, smul_eq_mul,
    RingHom.id_apply] at h1
  have h2 : ((normSq b ((r : ℂ) • x) : ℝ) : ℂ) = ((r ^ 2 * normSq b x : ℝ) : ℂ) := by
    rw [← h1]
    push_cast
    ring
  exact Complex.ofReal_injective h2

omit hb h he in
/-- The inequality of Cauchy and Schwarz for a real inner product. -/
theorem sq_le_normSq_mul {x y : F} {r : ℝ} (hr : basisInner b x y = (r : ℂ)) :
    r ^ 2 ≤ normSq b x * normSq b y := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, LinearMap.zero_apply, eq_comm, Complex.ofReal_eq_zero] at hr
    simp [hr, normSq]
  have hxp := normSq_pos (b := b) hx
  have hyx : basisInner b y x = (r : ℂ) := by
    rw [← star_basisInner, hr, Complex.star_def, Complex.conj_ofReal]
  set β := r / normSq b x with hβ
  have h1 := normSq_nonneg (b := b) (y - (β : ℂ) • x)
  have h2 : normSq b (y - (β : ℂ) • x) = normSq b y - 2 * β * r + β ^ 2 * normSq b x := by
    refine Complex.ofReal_injective ?_
    rw [← basisInner_self]
    simp only [map_sub, LinearMap.sub_apply, map_smulₛₗ, LinearMap.smul_apply,
      basisInner_self, Complex.conj_ofReal, hr, hyx, smul_eq_mul, RingHom.id_apply]
    push_cast
    ring
  have h3 : β * normSq b x = r := div_mul_cancel₀ _ hxp.ne'
  rw [h2] at h1
  have h4 : β ^ 2 * normSq b x = β * r := by rw [pow_two, mul_assoc, h3]
  have h5 : 0 ≤ normSq b x * (normSq b y - β * r) := mul_nonneg hxp.le (by linarith)
  nlinarith

/-- A vertex without fermions has no fermion that can hop away. -/
theorem fermionHop_eq_zero {s : ℕ → Site} {k : ℕ} (hk : k < N) (hs : s k = .empty) (u : V) :
    fermionHop cd c u (e k) (pathState cd Ω e N s) = 0 := by
  have h1 := siteNumber_pathState h he s hk
  rw [hs, Site.number, Nat.cast_zero, zero_smul] at h1
  have h2 := congrArg (basisInner b (pathState cd Ω e N s)) h1
  rw [siteNumber, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_add, ← hb, ← hb,
    basisInner_self, basisInner_self, map_zero, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h2
  have h3 := normSq_nonneg (b := b) (c (e k) 0 (pathState cd Ω e N s))
  have h4 := normSq_nonneg (b := b) (c (e k) 1 (pathState cd Ω e N s))
  have h5 : ∀ a, normSq b (c (e k) a (pathState cd Ω e N s)) = 0 →
      c (e k) a (pathState cd Ω e N s) = 0 := fun a ha ↦
    (basisInner_self_eq_zero_iff b).1 (by rw [basisInner_self, ha, Complex.ofReal_zero])
  rw [fermionHop, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, h5 0 (by linarith),
    h5 1 (by linarith), map_zero, map_zero, add_zero]

/-- **The norms of the four states that the hop connects.** -/
theorem normSq_replace {s : ℕ → Site} (hs : IsPath N s) {k : ℕ} (hk : k + 2 ≤ N)
    (h0 : s k = .empty) (h1 : s (k + 1) = .full) :
    normSq b (pathState cd Ω e N (replace s k .up .down)) =
        (spin s k + 1) * (spin s k + 2) * normSq b (pathState cd Ω e N s) ∧
      normSq b (pathState cd Ω e N (replace s k .down .up)) =
        spin s k * (spin s k + 1) * normSq b (pathState cd Ω e N s) ∧
      normSq b (pathState cd Ω e N (replace s k .full .empty)) =
        normSq b (pathState cd Ω e N s) := by
  set ψ := pathState cd Ω e N s with hψ
  set A := pathState cd Ω e N (replace s k .up .down) with hA
  set B := pathState cd Ω e N (replace s k .down .up) with hB
  set C := pathState cd Ω e N (replace s k .full .empty) with hC
  set T := fermionHop cd c (e k) (e (k + 1)) with hT
  set T' := fermionHop cd c (e (k + 1)) (e k) with hT'
  have hd := hs.nonneg k (by omega)
  have hdr : (0 : ℝ) ≤ spin s k := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < spin s k + 1 := by linarith
  have hrr : ∀ a a' b b', replace (replace s k a a') k b b' = replace s k b b' :=
    fun a a' b b' ↦ funext fun v ↦ by
      by_cases h2 : v = k
      · rw [h2, replace_left, replace_left]
      by_cases h3 : v = k + 1
      · rw [h3, replace_right, replace_right]
      rw [replace_of_ne h2 h3, replace_of_ne h2 h3, replace_of_ne h2 h3]
  have hsp : ∀ a a', spin (replace s k a a') k = spin s k := fun a a' ↦
    spin_replace_of_le a a' le_rfl
  have e1 : T ψ = (((spin s k + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A + B) := by
    have h2 := hop_pathState h he s hk hd
    rw [h0, h1] at h2
    refine h2.trans ?_
    simp only [Site.sum_eq, coef, Complex.ofReal_zero, zero_smul, zero_add, add_zero, smul_add]
    rfl
  have e2 : T A = ((spin s k + 2 : ℝ) : ℂ) • C := by
    have h2 := hop_pathState h he (replace s k .up .down) hk (by rw [hsp]; exact hd)
    simp only [replace_left, replace_right, hrr, hsp] at h2
    refine h2.trans ?_
    simp only [Site.sum_eq, coef, Complex.ofReal_zero, zero_smul, zero_add, add_zero]
    rfl
  have e3 : T B = ((spin s k : ℝ) : ℂ) • C := by
    have h2 := hop_pathState h he (replace s k .down .up) hk (by rw [hsp]; exact hd)
    simp only [replace_left, replace_right, hrr, hsp] at h2
    refine h2.trans ?_
    simp only [Site.sum_eq, coef, Complex.ofReal_zero, zero_smul, zero_add, add_zero]
    rfl
  have e4 : T' ψ = 0 := fermionHop_eq_zero hb h he (by omega) h0 _
  have hadj : IsAdjoint b T T' := isAdjoint_fermionHop hb _ _
  have hAp : IsPath N (replace s k .up .down) :=
    hs.replace hk (by rw [h0, h1]; rfl) (by simp only [Site.step]; omega)
  have hAB : basisInner b A B = 0 := by
    rcases eq_or_lt_of_le hd with h2 | h2
    · have h3 : B = 0 := pathState_eq_zero h (k := k + 1) (by omega) (by
        rw [spin_succ, hsp, replace_left, ← h2]
        decide)
      rw [h3, map_zero]
    · refine basisInner_pathState_of_ne hb h he hAp (hs.replace hk (by rw [h0, h1]; rfl) (by
        simp only [Site.step]
        omega)) fun h3 ↦ ?_
      have h4 := congrFun h3 k
      rw [replace_left, replace_left] at h4
      exact absurd h4 (by decide)
  have hBA : basisInner b B A = 0 := by rw [← star_basisInner, hAB, star_zero]
  have n0 : normSq b (T ψ) = 2 * normSq b ψ := by
    have h2 := normSq_reverse hb h he (s := s) hk
    change basisInner b (T' ψ) (T' ψ) = basisInner b (T ψ) (T ψ) + _ * basisInner b ψ ψ at h2
    rw [e4, map_zero, h0, h1, basisInner_self, basisInner_self] at h2
    simp only [Site.number, Nat.cast_zero, zero_sub, Nat.cast_ofNat] at h2
    have h3 : ((normSq b (T ψ) : ℝ) : ℂ) = ((2 * normSq b ψ : ℝ) : ℂ) := by
      push_cast
      linear_combination -h2
    exact Complex.ofReal_injective h3
  have n1 : normSq b (A + B) = normSq b A + normSq b B := by
    refine Complex.ofReal_injective ?_
    rw [← basisInner_self]
    simp only [map_add, LinearMap.add_apply, hAB, hBA, basisInner_self, add_zero, zero_add,
      Complex.ofReal_add]
  have n2 : normSq b A + normSq b B = 2 * (spin s k + 1) ^ 2 * normSq b ψ := by
    rw [e1, normSq_smul, n1, inv_pow] at n0
    have h2 := (pow_pos hd1 2).ne'
    field_simp at n0
    linarith
  have key : ∀ x : F, ∀ a a' : Site, x = pathState cd Ω e N (replace s k a a') →
      a.number = 1 → a'.number = 1 → normSq b (T' x) = normSq b (T x) := fun x a a' hx ha ha' ↦ by
    have h2 := normSq_reverse hb h he (s := replace s k a a') hk
    rw [replace_left, replace_right, ha, ha', sub_self, zero_mul, add_zero, ← hx, basisInner_self,
      basisInner_self] at h2
    exact Complex.ofReal_injective h2
  have hT2 : T' (T ψ) = ((2 : ℝ) : ℂ) • ψ := by
    have hne : e k ≠ e (k + 1) := fun h' ↦ by
      have := he (show k < N by omega) (show k + 1 < N by omega) h'
      omega
    have h2 := LinearMap.congr_fun (fermionHop_mul_reverse h hne) ψ
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, hψ,
      siteNumber_pathState h he s (show k < N by omega),
      siteNumber_pathState h he s (show k + 1 < N by omega), h0, h1] at h2
    rw [← hψ, ← hT, ← hT', e4, map_zero] at h2
    simp only [Site.number, Nat.cast_zero, zero_smul, zero_sub, Nat.cast_ofNat] at h2
    rw [eq_comm, ← sub_eq_add_neg, sub_eq_zero] at h2
    rw [h2, Complex.ofReal_ofNat]
  have n3 : normSq b C = normSq b ψ := by
    have h2 : T (T ψ) = ((2 : ℝ) : ℂ) • C := by
      rw [e1, map_smul, map_add, e2, e3, ← add_smul, smul_smul]
      congr 1
      have : (spin s k : ℂ) + 1 ≠ 0 := by exact_mod_cast hd1.ne'
      push_cast
      field_simp
      ring
    have h4 : normSq b (T (T ψ)) = normSq b (T' (T ψ)) := by
      have hne : e k ≠ e (k + 1) := fun h' ↦ by
        have := he (show k < N by omega) (show k + 1 < N by omega) h'
        omega
      have h5 : ∀ a a' : Site, a.number = 1 → a'.number = 1 →
          (siteNumber cd c (e k) - siteNumber cd c (e (k + 1)))
            (pathState cd Ω e N (replace s k a a')) = 0 := fun a a' ha ha' ↦ by
        rw [LinearMap.sub_apply, siteNumber_pathState h he _ (show k < N by omega),
          siteNumber_pathState h he _ (show k + 1 < N by omega), replace_left, replace_right, ha,
            ha', sub_self]
      have h6 : (siteNumber cd c (e k) - siteNumber cd c (e (k + 1))) (T ψ) = 0 := by
        rw [e1, map_smul, map_add, h5 _ _ rfl rfl, h5 _ _ rfl rfl, add_zero, smul_zero]
      have h7 := LinearMap.congr_fun (fermionHop_mul_reverse h hne) (T ψ)
      rw [LinearMap.add_apply, h6, add_zero, mul_apply_eq_comp, mul_apply_eq_comp] at h7
      refine Complex.ofReal_injective ?_
      rw [← basisInner_self, ← basisInner_self, hadj, hadj.symm]
      exact congrArg _ h7.symm
    rw [h2, hT2, normSq_smul, normSq_smul] at h4
    linarith
  have cs : ∀ x : F, basisInner b (A + B) x = (normSq b x : ℂ) → ∀ r : ℝ, 0 ≤ r →
      T x = (r : ℂ) • C → normSq b (T' x) = normSq b (T x) →
        normSq b x ≤ (spin s k + 1) * r * normSq b ψ := fun x hx r hr h2 h3 ↦ by
    have h4 : basisInner b ψ (T' x) = (((spin s k + 1 : ℝ)⁻¹ * normSq b x : ℝ) : ℂ) := by
      rw [← hadj, e1, map_smulₛₗ, LinearMap.smul_apply, hx, Complex.conj_ofReal, smul_eq_mul,
        Complex.ofReal_mul]
    have h5 := sq_le_normSq_mul h4
    rw [h3, h2, normSq_smul, n3] at h5
    have h6 : (spin s k + 1 : ℝ) * ((spin s k + 1 : ℝ)⁻¹ * normSq b x) = normSq b x :=
      mul_inv_cancel_left₀ hd1.ne' _
    have h7 : (spin s k + 1 : ℝ)⁻¹ * normSq b x ≤ r * normSq b ψ :=
      abs_le_of_sq_le_sq' (by nlinarith) (mul_nonneg hr (normSq_nonneg _)) |>.2
    calc normSq b x = (spin s k + 1 : ℝ) * ((spin s k + 1 : ℝ)⁻¹ * normSq b x) := h6.symm
      _ ≤ (spin s k + 1 : ℝ) * (r * normSq b ψ) := mul_le_mul_of_nonneg_left h7 hd1.le
      _ = _ := by ring
  have hA1 := cs A (by rw [map_add, LinearMap.add_apply, hBA, add_zero, basisInner_self]) _
    (by linarith) e2 (key A .up .down rfl rfl rfl)
  have hB1 := cs B (by rw [map_add, LinearMap.add_apply, hAB, zero_add, basisInner_self]) _
    hdr e3 (key B .down .up rfl rfl rfl)
  refine ⟨le_antisymm hA1 ?_, le_antisymm (by linarith) ?_, n3⟩ <;> nlinarith

end

end

end SpinHalfChain

end LGT
