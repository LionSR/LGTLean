/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SpinHalfChainNorm
import LGTLean.Reduction.SpinHalfString

/-!
# The breaking of a string of spin one half

The normalized states of the paths of spins of the sector `LGT.SpinHalfString.sector`, with the
matrix elements of the hops, are an instance of `LGT.StringBreaking.IsModel`
(`LGT.SpinHalfString.isModel`): the hops are bounded, as a form, by the number of the links with
quarks at both ends and a constant, and each hop of the path `LGT.SpinHalfString.breakingPath` has a
matrix element of at least `1 / √2`.

* `LGT.SpinHalfString.exists_breaking`: **at resonance the string of spin one half breaks.**
* `LGT.SpinHalfString.survival_ge`: **away from the resonance it stays for all times.**

The statements mention no gauge theory; the file moves to QICLean.
-/

open ManyBody
open scoped ComplexConjugate ComplexOrder

namespace LGT

namespace SpinHalfChain

noncomputable section

variable {F V κ : Type*} [AddCommGroup F] [Module ℂ F] {cd c : V → Fin 2 → Module.End ℂ F} {Ω : F}
  {e : ℕ → V} {N : ℕ} {b : Module.Basis κ ℂ F}

/-! ### Norms of operators -/

section Norm

theorem normSq_add_smul (x y : F) (r : ℝ) :
    normSq b (x + (r : ℂ) • y) =
      normSq b x + 2 * r * (basisInner b x y).re + r ^ 2 * normSq b y := by
  have h1 : (basisInner b y x).re = (basisInner b x y).re := by
    rw [← star_basisInner, Complex.star_def, Complex.conj_re]
  have h2 := normSq_smul (b := b) r y
  rw [normSq] at h2 ⊢
  simp only [map_add, LinearMap.add_apply, Complex.add_re]
  rw [h2]
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal,
    Complex.re_ofReal_mul, RingHom.id_apply, h1, normSq]
  ring

/-- The inequality of the arithmetic and the geometric mean for an inner product. -/
theorem two_mul_re_basisInner_le (x y : F) {η : ℝ} (hη : 0 < η) :
    2 * (basisInner b x y).re ≤ normSq b x / η + η * normSq b y := by
  have h1 := normSq_nonneg (b := b) (x + ((-η : ℝ) : ℂ) • y)
  rw [normSq_add_smul] at h1
  have h2 : normSq b x / η * η = normSq b x := div_mul_cancel₀ _ hη.ne'
  nlinarith

theorem normSq_c_add_normSq_cd {α : Type*} {cd c : V → α → Module.End ℂ F}
    (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (h : IsFermion cd c Ω) (v : V) (a : α) (x : F) :
    normSq b (c v a x) + normSq b (cd v a x) = normSq b x := by
  have h1 := LinearMap.congr_fun (h.c_cd_self v a) x
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self] at h1
  rw [normSq, normSq, hb, (hb v a).symm, h1, map_sub, normSq, Complex.sub_re]
  ring

variable (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (h : IsFermion cd c Ω)
include hb h

/-- **The norm of a hop is at most two.** -/
theorem normSq_fermionHop_le (u v : V) (x : F) :
    normSq b (fermionHop cd c u v x) ≤ 4 * normSq b x := by
  have h1 : ∀ a, normSq b (cd u a (c v a x)) ≤ normSq b x := fun a ↦ by
    have h2 := normSq_c_add_normSq_cd hb h u a (c v a x)
    have h3 := normSq_c_add_normSq_cd hb h v a x
    linarith [normSq_nonneg (b := b) (c u a (c v a x)), normSq_nonneg (b := b) (cd v a x)]
  have h2 := normSq_add_smul (b := b) (cd u 0 (c v 0 x)) (cd u 1 (c v 1 x)) 1
  have h3 := two_mul_re_basisInner_le (b := b) (cd u 0 (c v 0 x)) (cd u 1 (c v 1 x)) one_pos
  rw [Complex.ofReal_one, one_smul] at h2
  rw [fermionHop, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, h2]
  linarith [h1 0, h1 1]

/-- A hop to a full vertex vanishes. -/
theorem fermionHop_eq_zero_of_full (he : Set.InjOn e (Set.Iio N)) {s : ℕ → Site} {k : ℕ}
    (hk : k < N)
    (hs : s k = .full) {v : V} (hv : v ≠ e k) :
    fermionHop cd c (e k) v (pathState cd Ω e N s) = 0 := by
  set ψ := pathState cd Ω e N s with hψ
  have h1 := siteNumber_pathState h he s hk
  rw [hs] at h1
  have h2 := congrArg (basisInner b ψ) h1
  rw [siteNumber, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_add, ← hψ, ← hb,
    ← hb, basisInner_self, basisInner_self, map_smul, basisInner_self] at h2
  have h2' : normSq b (c (e k) 0 ψ) + normSq b (c (e k) 1 ψ) = 2 * normSq b ψ := by
    have h3 : ((normSq b (c (e k) 0 ψ) + normSq b (c (e k) 1 ψ) : ℝ) : ℂ) =
        ((2 * normSq b ψ : ℝ) : ℂ) := by
      push_cast
      rw [h2]
      rfl
    exact Complex.ofReal_injective h3
  have h3 := normSq_c_add_normSq_cd hb h (e k) 0 ψ
  have h4 := normSq_c_add_normSq_cd hb h (e k) 1 ψ
  have h5 : ∀ a, cd (e k) a ψ = 0 := fun a ↦ by
    have h6 : normSq b (cd (e k) a ψ) = 0 := by
      have h7 := normSq_nonneg (b := b) (cd (e k) 0 ψ)
      have h8 := normSq_nonneg (b := b) (cd (e k) 1 ψ)
      fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    exact (basisInner_self_eq_zero_iff b).1 (by rw [basisInner_self, h6, Complex.ofReal_zero])
  have h6 : ∀ a, cd (e k) a (c v a ψ) = 0 := fun a ↦ by
    have h7 := LinearMap.congr_fun (h.c_cd v (e k) a a (.inl hv)) ψ
    simp only [mul_apply_eq_comp, LinearMap.neg_apply, h5, map_zero] at h7
    exact neg_eq_zero.1 h7.symm
  rw [fermionHop, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, h6, h6, add_zero]

end Norm

/-! ### The matrix elements between normalized states -/

theorem replace_replace (s : ℕ → Site) (v : ℕ) (a a' x x' : Site) :
    replace (replace s v a a') v x x' = replace s v x x' := funext fun u ↦ by
  by_cases h2 : u = v
  · rw [h2, replace_left, replace_left]
  by_cases h3 : u = v + 1
  · rw [h3, replace_right, replace_right]
  rw [replace_of_ne h2 h3, replace_of_ne h2 h3, replace_of_ne h2 h3]

theorem replace_eq_self {s : ℕ → Site} {v : ℕ} {a a' : Site} (h : s v = a) (h' : s (v + 1) = a') :
    replace s v a a' = s := funext fun u ↦ by
  by_cases h2 : u = v
  · rw [h2, replace_left, h]
  by_cases h3 : u = v + 1
  · rw [h3, replace_right, h']
  rw [replace_of_ne h2 h3]

/-- A lower bound of a quotient by a product of norms. -/
theorem inv_sqrt_two_le {X A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hX : 0 ≤ X)
    (h : A * B ≤ 2 * X ^ 2) : (√2)⁻¹ ≤ X / (√A * √B) := by
  rw [← Real.sqrt_mul hA.le, le_div_iff₀ (Real.sqrt_pos.2 (mul_pos hA hB)), inv_mul_le_iff₀
    (Real.sqrt_pos.2 two_pos)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  exact h

variable (b cd c Ω e N) in
/-- The matrix element of the hop along the link from `v` to `v + 1` between the normalized states.
-/
def element (v : ℕ) (x y : ℕ → Site) : ℝ :=
  (basisInner b (pathState cd Ω e N x)
    (fermionHop cd c (e v) (e (v + 1)) (pathState cd Ω e N y))).re /
    (√(normSq b (pathState cd Ω e N x)) * √(normSq b (pathState cd Ω e N y)))

section Element

variable (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (h : IsFermion cd c Ω)
  (he : Set.InjOn e (Set.Iio N))
include hb h he

theorem normSq_pathState_pos {s : ℕ → Site} (hs : IsPath N s) :
    0 < normSq b (pathState cd Ω e N s) := normSq_pos (pathState_ne_zero h he hs.last hs.nonneg)

theorem element_nonneg {x y : ℕ → Site} (hx : IsPath N x) (hy : IsPath N y) {v : ℕ}
    (hv : v + 2 ≤ N) :
    0 ≤ element cd c Ω e N b v x y :=
  div_nonneg (Complex.nonneg_iff.1 (basisInner_hop hb h he hy hx hv).1).1 (by positivity)

/-- The matrix element does not vanish exactly for a hop. -/
theorem element_ne_zero_iff {x y : ℕ → Site} (hx : IsPath N x) (hy : IsPath N y) {v : ℕ}
    (hv : v + 2 ≤ N) : element cd c Ω e N b v x y ≠ 0 ↔
      ∃ a a', coef (spin y v) (y v) (y (v + 1)) a a' ≠ 0 ∧ x = replace y v a a' := by
  have h1 := basisInner_hop hb h he hy hx hv
  have h2 := normSq_pathState_pos hb h he hx
  have h3 := normSq_pathState_pos hb h he hy
  rw [← h1.2, element, div_ne_zero_iff, and_iff_left (by positivity)]
  have h4 := (Complex.nonneg_iff.1 h1.1).2
  exact not_congr ⟨fun h5 ↦ Complex.ext h5 h4.symm, fun h5 ↦ by rw [h5, Complex.zero_re]⟩

/-- The state of a path is orthogonal to every other state, also if that has a negative spin. -/
theorem basisInner_eq_zero_of_ne {x u : ℕ → Site} (hx : IsPath N x) (hu : ∀ v, N ≤ v → u v = .empty)
    (hu' : spin u N = 0) (hne : x ≠ u) :
    basisInner b (pathState cd Ω e N x) (pathState cd Ω e N u) = 0 := by
  by_cases h1 : ∀ k ≤ N, 0 ≤ spin u k
  · exact basisInner_pathState_of_ne hb h he hx ⟨hu, h1, hu'⟩ hne
  · push Not at h1
    obtain ⟨k, hk, hk'⟩ := h1
    rw [pathState_eq_zero h hk hk', map_zero]

/-- **The hops that create a pair in the state that removes the flux** have matrix elements of at
least `1 / √2`, and those that annihilate a pair that adds flux as well. -/
theorem element_ge {s x : ℕ → Site} (hs : IsPath N s) {v : ℕ} (hv : v + 2 ≤ N)
    (hsv : (s v = .empty ∧ s (v + 1) = .full) ∨ (s v = .full ∧ s (v + 1) = .empty))
    (hx : x = replace s v .up .down ∨ (1 ≤ spin s v ∧ x = replace s v .down .up)) :
    (√2)⁻¹ ≤ element cd c Ω e N b v x s + element cd c Ω e N b v s x := by
  set s₀ := replace s v .empty .full with hs₀
  have hstep : (s v).step + (s (v + 1)).step = 0 := by
    rcases hsv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> rfl
  have hd := hs.nonneg v (by omega)
  have hdr : (0 : ℝ) ≤ spin s v := by exact_mod_cast hd
  have hs₀p : IsPath N s₀ := hs.replace hv (by rw [hstep]; rfl) (by simpa [Site.step] using hd)
  have hsp₀ : spin s₀ v = spin s v := spin_replace_of_le _ _ le_rfl
  have hnorm := normSq_replace hb h he hs₀p hv (replace_left _ _ _) (replace_right _ _ _)
  rw [hs₀, replace_replace, replace_replace, replace_replace, ← hs₀, hsp₀] at hnorm
  obtain ⟨n1, n2, n3⟩ := hnorm
  have hxp : IsPath N x := by
    rcases hx with rfl | ⟨h1, rfl⟩
    · exact hs.replace hv (by rw [hstep]; rfl) (by simp only [Site.step]; omega)
    · exact hs.replace hv (by rw [hstep]; rfl) (by simp only [Site.step]; omega)
  have h0 := normSq_pathState_pos hb h he hs₀p
  have hs0 := normSq_pathState_pos hb h he hs
  have hx0 := normSq_pathState_pos hb h he hxp
  -- the norm of `x`, and the bound that is used for both orders
  obtain ⟨r, hr, hr1, hr2, hxr⟩ : ∃ r : ℝ, 0 ≤ r ∧
      normSq b (pathState cd Ω e N x) = (spin s v + 1) * r * normSq b (pathState cd Ω e N s₀) ∧
        spin s v + 1 ≤ 2 * r ∧ fermionHop cd c (e v) (e (v + 1)) (pathState cd Ω e N x) =
          (r : ℂ) • pathState cd Ω e N (replace s v .full .empty) := by
    have hop : ∀ a a', fermionHop cd c (e v) (e (v + 1)) (pathState cd Ω e N (replace s v a a')) =
        ∑ x, ∑ x', (coef (spin s v) a a' x x' : ℂ) • pathState cd Ω e N (replace s v x x') :=
      fun a a' ↦ by
        have h2 := hop_pathState h he (replace s v a a') hv
          (by rw [spin_replace_of_le _ _ le_rfl]; exact hd)
        simp only [replace_left, replace_right, replace_replace, spin_replace_of_le _ _ le_rfl]
          at h2
        exact h2
    rcases hx with rfl | ⟨h1, rfl⟩
    · refine ⟨spin s v + 2, by linarith, n1, by linarith, ?_⟩
      rw [hop]
      simp only [Site.sum_eq, coef, Complex.ofReal_zero, zero_smul, zero_add, add_zero]
    · have h1' : (1 : ℝ) ≤ spin s v := by exact_mod_cast h1
      refine ⟨spin s v, by linarith, by rw [n2]; ring, by linarith, ?_⟩
      rw [hop]
      simp only [Site.sum_eq, coef, Complex.ofReal_zero, zero_smul, zero_add, add_zero]
  rcases hsv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hss : s₀ = s := replace_eq_self h1 h2
    refine le_add_of_le_of_nonneg ?_ (element_nonneg hb h he hs hxp hv)
    have h3 : (basisInner b (pathState cd Ω e N x)
        (fermionHop cd c (e v) (e (v + 1)) (pathState cd Ω e N s))).re =
          r * normSq b (pathState cd Ω e N s) := by
      have h4 := hop_pathState h he s hv hd
      rw [h1, h2] at h4
      have h4 : fermionHop cd c (e v) (e (v + 1)) (pathState cd Ω e N s) =
          (((spin s v + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (pathState cd Ω e N (replace s v .up .down) +
            pathState cd Ω e N (replace s v .down .up)) := by
        refine h4.trans ?_
        simp only [Site.sum_eq, coef, Complex.ofReal_zero, zero_smul, zero_add, add_zero, smul_add]
      have h5 : ∀ a a', a.step + a'.step = 0 → x ≠ replace s v a a' →
          basisInner b (pathState cd Ω e N x) (pathState cd Ω e N (replace s v a a')) = 0 :=
        fun a a' ha hne ↦ basisInner_eq_zero_of_ne hb h he hxp
          (fun u hu ↦ by rw [replace_of_ne (by omega) (by omega), hs.empty u hu])
          (by rw [spin_replace_of_lt (by omega) (by rw [hstep, ha]), hs.last]) hne
      have hUD : replace s v .up .down ≠ replace s v .down .up := fun h6 ↦ by
        have h7 := congrFun h6 v
        rw [replace_left, replace_left] at h7
        exact absurd h7 (by decide)
      have hd1 : (spin s v + 1 : ℝ) ≠ 0 := by linarith
      rw [h4, map_smul, smul_eq_mul, Complex.re_ofReal_mul, map_add, Complex.add_re]
      have h6 : (basisInner b (pathState cd Ω e N x)
        (pathState cd Ω e N (replace s v .up .down))).re +
          (basisInner b (pathState cd Ω e N x) (pathState cd Ω e N (replace s v .down .up))).re =
            normSq b (pathState cd Ω e N x) := by
        rcases hx with rfl | ⟨-, rfl⟩
        · rw [h5 .down .up rfl hUD, Complex.zero_re, add_zero, normSq]
        · rw [h5 .up .down rfl hUD.symm, Complex.zero_re, zero_add, normSq]
      rw [h6, hr1, hss]
      field_simp
    rw [element, h3]
    rw [hss] at hr1
    refine inv_sqrt_two_le hx0 hs0 (by positivity) ?_
    rw [hr1]
    nlinarith [mul_nonneg (mul_nonneg hr hs0.le) hs0.le, mul_nonneg (mul_nonneg hr hr)
      (sq_nonneg (normSq b (pathState cd Ω e N s)))]
  · have hss : replace s v .full .empty = s := replace_eq_self h1 h2
    rw [hss] at hxr
    refine le_add_of_nonneg_of_le (element_nonneg hb h he hxp hs hv) ?_
    have h3 : (basisInner b (pathState cd Ω e N s)
        (fermionHop cd c (e v) (e (v + 1)) (pathState cd Ω e N x))).re =
          r * normSq b (pathState cd Ω e N s) := by
      rw [hxr, map_smul, smul_eq_mul, Complex.re_ofReal_mul, normSq]
    rw [element, h3]
    rw [hss] at n3
    rw [← n3] at hr1
    refine inv_sqrt_two_le hs0 hx0 (by positivity) ?_
    rw [hr1]
    nlinarith [mul_nonneg (mul_nonneg hr hs0.le) hs0.le]

/-! ### The form of the hops -/

/-- The normalized state of a path. -/
def normalized (cd : V → Fin 2 → Module.End ℂ F) (Ω : F) (e : ℕ → V) (N : ℕ)
    (b : Module.Basis κ ℂ F) (x : ℕ → Site) : F :=
  (((√(normSq b (pathState cd Ω e N x)))⁻¹ : ℝ) : ℂ) • pathState cd Ω e N x

theorem basisInner_normalized {x y : ℕ → Site} (hx : IsPath N x) (hy : IsPath N y)
    [Decidable (x = y)] :
    basisInner b (normalized cd Ω e N b x) (normalized cd Ω e N b y) = if x = y then 1 else 0 := by
  simp only [normalized, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal,
    RingHom.id_apply]
  split_ifs with hxy
  · subst hxy
    have h1 := normSq_pathState_pos hb h he hx
    rw [basisInner_self, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne', Complex.ofReal_one]
  · rw [basisInner_pathState_of_ne hb h he hx hy hxy, mul_zero, mul_zero]

theorem basisInner_normalized_hop {x y : ℕ → Site} (hx : IsPath N x) (hy : IsPath N y) {v : ℕ}
    (hv : v + 2 ≤ N) : basisInner b (normalized cd Ω e N b x)
      (fermionHop cd c (e v) (e (v + 1)) (normalized cd Ω e N b y)) =
        (element cd c Ω e N b v x y : ℂ) := by
  have h1 := (Complex.nonneg_iff.1 (basisInner_hop hb h he hy hx hv).1).2
  have h2 : basisInner b (pathState cd Ω e N x)
      (fermionHop cd c (e v) (e (v + 1)) (pathState cd Ω e N y)) =
        ((basisInner b (pathState cd Ω e N x)
          (fermionHop cd c (e v) (e (v + 1)) (pathState cd Ω e N y))).re : ℂ) :=
    Complex.ext rfl h1.symm
  simp only [normalized, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    Complex.conj_ofReal, RingHom.id_apply]
  rw [h2, element, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [div_eq_mul_inv, mul_inv]
  ring

variable {X : Type*} [Fintype X] [DecidableEq X] {ξ : X → ℕ → Site} (hξ : Function.Injective ξ)
  (hξp : ∀ x, IsPath N (ξ x))

/-- A combination of the normalized states with real coefficients. -/
def combination (cd : V → Fin 2 → Module.End ℂ F) (Ω : F) (e : ℕ → V) (N : ℕ)
    (b : Module.Basis κ ℂ F) (ξ : X → ℕ → Site) (y : X → ℝ) : F :=
  ∑ x, (y x : ℂ) • normalized cd Ω e N b (ξ x)

include hξ hξp

theorem normSq_combination (y : X → ℝ) :
    normSq b (combination cd Ω e N b ξ y) = ∑ x, y x ^ 2 := by
  classical
  have h1 : basisInner b (combination cd Ω e N b ξ y) (combination cd Ω e N b ξ y) =
      ((∑ x, y x ^ 2 : ℝ) : ℂ) := by
    simp only [combination, map_sum, LinearMap.sum_apply, map_smulₛₗ, map_smul,
      LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal, RingHom.id_apply,
      basisInner_normalized hb h he (hξp _) (hξp _), hξ.eq_iff, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by push_cast; ring
  rw [normSq, h1, Complex.ofReal_re]

omit hξ in
theorem re_basisInner_combination_hop {v : ℕ} (hv : v + 2 ≤ N) (y : X → ℝ) :
    (basisInner b (combination cd Ω e N b ξ y)
      (fermionHop cd c (e v) (e (v + 1)) (combination cd Ω e N b ξ y))).re =
        ∑ x, ∑ z, element cd c Ω e N b v (ξ x) (ξ z) * (y x * y z) := by
  have h1 : basisInner b (combination cd Ω e N b ξ y)
      (fermionHop cd c (e v) (e (v + 1)) (combination cd Ω e N b ξ y)) =
        ((∑ x, ∑ z, element cd c Ω e N b v (ξ x) (ξ z) * (y x * y z) : ℝ) : ℂ) := by
    simp only [combination, map_sum, LinearMap.sum_apply, map_smulₛₗ, map_smul,
      LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal, RingHom.id_apply,
      basisInner_normalized_hop hb h he (hξp _) (hξp _) hv, Complex.ofReal_sum]
    rw [Finset.sum_comm (f := fun x z ↦
      ((element cd c Ω e N b v (ξ x) (ξ z) * (y x * y z) : ℝ) : ℂ))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by push_cast; ring
  rw [h1, Complex.ofReal_re]

/-- **The form of a hop** is bounded by the weight of the paths with quarks at both ends of the
link. At one of the two vertices, and for one of the two directions, the hop vanishes on all others.
-/
theorem two_mul_form_le {p v : ℕ} (hv : v + 2 ≤ N) {η : ℝ} (hη : 0 < η) (y : X → ℝ) :
    2 * ∑ x, ∑ z, element cd c Ω e N b v (ξ x) (ξ z) * (y x * y z) ≤
      ∑ x, ((if SpinHalfString.quarks p v (ξ x v) ≠ 0 ∧
        SpinHalfString.quarks p (v + 1) (ξ x (v + 1)) ≠ 0 then 4 / η else 0) + η) * y x ^ 2 := by
  classical
  set q : X → Prop := fun x ↦ SpinHalfString.quarks p v (ξ x v) ≠ 0 ∧
    SpinHalfString.quarks p (v + 1) (ξ x (v + 1)) ≠ 0 with hq
  set ψ := combination cd Ω e N b ξ y with hψ
  set χ := combination cd Ω e N b ξ (fun x ↦ if q x then y x else 0) with hχ
  have hne : e v ≠ e (v + 1) := fun h' ↦ by
    have := he (show v < N by omega) (show v + 1 < N by omega) h'
    omega
  -- a hop that vanishes on the paths without a pair
  have key : ∀ T : Module.End ℂ F, (∀ x, ¬q x → T (pathState cd Ω e N (ξ x)) = 0) →
      T ψ = T χ := fun T hT ↦ by
    simp only [hψ, hχ, combination, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · rw [map_smul, normalized, map_smul, hT x hx, smul_zero, smul_zero, Complex.ofReal_zero,
        zero_smul, map_zero]
  have hχn : normSq b χ = ∑ x, (if q x then 1 else 0) * y x ^ 2 := by
    rw [hχ, normSq_combination hb h he hξ hξp]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  have hψn : normSq b ψ = ∑ x, y x ^ 2 := normSq_combination hb h he hξ hξp y
  have hbound : ∀ z : F, normSq b z ≤ 4 * normSq b χ → 2 * (basisInner b z ψ).re ≤
      ∑ x, ((if q x then 4 / η else 0) + η) * y x ^ 2 := fun z hz ↦ by
    refine (two_mul_re_basisInner_le z ψ hη).trans ?_
    have h1 : normSq b z / η ≤ 4 * normSq b χ / η := by gcongr
    refine (add_le_add_left h1 _).trans (le_of_eq ?_)
    rw [hχn, hψn, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs
    · field_simp
    · simp
  rw [← re_basisInner_combination_hop hb h he hξp hv, ← hψ]
  by_cases hp : (v + p) % 2 = 0
  · -- the vertex `v` is full: the hop to `v` annihilates a pair
    have h1 : fermionHop cd c (e v) (e (v + 1)) ψ = fermionHop cd c (e v) (e (v + 1)) χ :=
      key _ fun x hx ↦ by
        rw [hq] at hx
        simp only [not_and_or, not_not] at hx
        rcases hx with hx | hx
        · refine fermionHop_eq_zero_of_full hb h he (by omega) ?_ hne.symm
          have := SpinHalfString.eq_of_quarks_eq_zero hx
          rwa [ite_eq_left hp] at this
        · refine fermionHop_eq_zero hb h he (by omega) ?_ _
          have := SpinHalfString.eq_of_quarks_eq_zero hx
          rwa [ite_eq_right (by omega)] at this
    have h2 : (basisInner b ψ (fermionHop cd c (e v) (e (v + 1)) ψ)).re =
        (basisInner b (fermionHop cd c (e v) (e (v + 1)) ψ) ψ).re := by
      rw [← star_basisInner, Complex.star_def, Complex.conj_re]
    rw [h2, h1]
    exact hbound _ (normSq_fermionHop_le hb h _ _ _)
  · have h1 : fermionHop cd c (e (v + 1)) (e v) ψ = fermionHop cd c (e (v + 1)) (e v) χ :=
      key _ fun x hx ↦ by
        rw [hq] at hx
        simp only [not_and_or, not_not] at hx
        rcases hx with hx | hx
        · refine fermionHop_eq_zero hb h he (by omega) ?_ _
          have := SpinHalfString.eq_of_quarks_eq_zero hx
          rwa [ite_eq_right hp] at this
        · refine fermionHop_eq_zero_of_full hb h he (by omega) ?_ hne
          have := SpinHalfString.eq_of_quarks_eq_zero hx
          rwa [ite_eq_left (by omega)] at this
    rw [← isAdjoint_fermionHop hb, h1]
    exact hbound _ (normSq_fermionHop_le hb h _ _ _)

end Element

end

end SpinHalfChain

namespace SpinHalfString

open SpinHalfChain TwoLevel

noncomputable section

variable {F V κ : Type*} [AddCommGroup F] [Module ℂ F] {cd c : V → Fin 2 → Module.End ℂ F} {Ω : F}
  {e : ℕ → V} {b : Module.Basis κ ℂ F} {k p : ℕ}

theorem finite_sector (k : ℕ) : (sector k).Finite :=
  (finite_setOf_isPath (k + 3)).subset fun _ hs ↦ hs.1

instance (k : ℕ) : Fintype (sector k) := (finite_sector k).fintype

instance (k : ℕ) : DecidableEq (sector k) := Classical.decEq _

variable (cd c Ω e b k) in
/-- The amplitudes of the hops between the normalized states of the paths, with the absolute values
`w v` for the link from `v` to `v + 1`. -/
def hopMatrix (w : ℕ → ℝ) : Matrix (sector k) (sector k) ℝ := Matrix.of fun x y ↦
  ∑ v ∈ Finset.Ico 1 (k + 1), w v *
    (element cd c Ω e (k + 3) b v x y + element cd c Ω e (k + 3) b v y x)

theorem hopMatrix_apply (w : ℕ → ℝ) (x y : sector k) : hopMatrix cd c Ω e b k w x y =
    ∑ v ∈ Finset.Ico 1 (k + 1), w v *
      (element cd c Ω e (k + 3) b v x y + element cd c Ω e (k + 3) b v y x) := rfl

/-- The string and the steps to the broken string as elements of the sector. -/
def step (hk : k % 2 = 1) (p i : ℕ) : sector k :=
  if hi : i ≤ k then ⟨breakingPath k p i, breakingPath_mem hk hi⟩
    else ⟨_, breakingPath_mem (p := p) hk (Nat.zero_le k)⟩

theorem coe_step (hk : k % 2 = 1) {i : ℕ} (hi : i ≤ k) :
    (step hk p i).val = breakingPath k p i := by
  rw [step, dite_eq_left hi]

theorem step_injOn (hk : k % 2 = 1) : Set.InjOn (step hk p) (Set.Iic k) := fun i hi j hj h ↦
  breakingPath_injOn (p := p) hk hi hj (by
    rw [← coe_step hk hi, ← coe_step hk hj, h])

section

variable (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (h : IsFermion cd c Ω)
  (he : Set.InjOn e (Set.Iio (k + 3)))
include hb h he

theorem hopMatrix_term_nonneg {w : ℕ → ℝ} (hw : ∀ v, 1 ≤ v → v ≤ k → 0 ≤ w v) (x y : sector k) :
    ∀ v ∈ Finset.Ico 1 (k + 1), 0 ≤ w v *
      (element cd c Ω e (k + 3) b v x y + element cd c Ω e (k + 3) b v y x) := fun v hv ↦ by
  have := Finset.mem_Ico.1 hv
  exact mul_nonneg (hw v this.1 (by omega)) (add_nonneg
    (element_nonneg hb h he x.property.1 y.property.1 (by omega))
    (element_nonneg hb h he y.property.1 x.property.1 (by omega)))

/-- **The hops as a form**: they are bounded by the number of the links with quarks at both ends and
a constant. -/
theorem sum_hopMatrix_le (hk : 1 ≤ k) {w : ℕ → ℝ} {θ : ℝ} (hw₀ : ∀ v, 1 ≤ v → v ≤ k → 0 ≤ w v)
    (hw : ∀ v, 1 ≤ v → v ≤ k → w v ≤ θ) {η : ℝ} (hη : 0 < η) (y : sector k → ℝ) :
    ∑ x, ∑ z, hopMatrix cd c Ω e b k w x z * (y x * y z) ≤
      ∑ x, (2 * θ / η * pairs k p x.val + 2 * θ * η * k) * y x ^ 2 := by
  classical
  have hθ : 0 ≤ θ := (hw₀ 1 le_rfl hk).trans (hw 1 le_rfl hk)
  have h2 : ∀ v, 2 * ∑ x : sector k, ∑ z : sector k,
      element cd c Ω e (k + 3) b v x.val z.val * (y x * y z) =
      ∑ x : sector k, ∑ z : sector k, (element cd c Ω e (k + 3) b v x.val z.val +
        element cd c Ω e (k + 3) b v z.val x.val) * (y x * y z) := fun v ↦ by
    simp only [add_mul, Finset.sum_add_distrib]
    rw [two_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by rw [mul_comm (y x)]
  have h1 : ∑ x, ∑ z, hopMatrix cd c Ω e b k w x z * (y x * y z) =
      ∑ v ∈ Finset.Ico 1 (k + 1), w v *
        (2 * ∑ x : sector k, ∑ z : sector k,
          element cd c Ω e (k + 3) b v x.val z.val * (y x * y z)) := by
    simp only [h2, Finset.mul_sum, hopMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
    simp only [mul_assoc]
  have h3 : ∀ v ∈ Finset.Ico 1 (k + 1), w v * (2 * ∑ x : sector k, ∑ z : sector k,
      element cd c Ω e (k + 3) b v x.val z.val * (y x * y z)) ≤
        θ * ∑ x : sector k, ((if quarks p v (x.val v) ≠ 0 ∧ quarks p (v + 1) (x.val (v + 1)) ≠ 0
          then 4 / (2 * η) else 0) + 2 * η) * y x ^ 2 := fun v hv ↦ by
    have := Finset.mem_Ico.1 hv
    have h4 := two_mul_form_le (N := k + 3) hb h he Subtype.val_injective
      (fun x : sector k ↦ x.property.1) (p := p) (v := v) (by omega)
      (by positivity : 0 < 2 * η) y
    refine (mul_le_mul_of_nonneg_left h4 (hw₀ v this.1 (by omega))).trans
      (mul_le_mul_of_nonneg_right (hw v this.1 (by omega)) (Finset.sum_nonneg fun x _ ↦ ?_))
    split_ifs <;> positivity
  rw [h1]
  refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, ← pairs]
  field_simp
  ring

/-- **The chain of fermions of spin one half between two static charges is a model of a string that
breaks.** The form bound of the hops has twice the amplitude `θ`. -/
theorem isModel (hk : k % 2 = 1) (hk3 : 3 ≤ k) {a : ℝ} (ha : 0 < a) {w : ℕ → ℝ} {θ : ℝ}
    (hw₀ : ∀ v, 1 ≤ v → v ≤ k → 0 ≤ w v) (hw : ∀ v, 1 ≤ v → v ≤ k → w v ≤ θ) :
    StringBreaking.IsModel (fun x : sector k ↦ electricEnergy k a x.val)
      (fun x ↦ (quarksBelow p x.val (k + 2) : ℝ)) (fun x ↦ (pairs k p x.val : ℝ))
      (hopMatrix cd c Ω e b k w) (step hk p 0) (step hk p k) k a (2 * θ) := by
  have hS : (step hk p 0).val = string k p := coe_step hk (Nat.zero_le k)
  have hB : (step hk p k).val = broken k p := (coe_step hk le_rfl).trans (breakingPath_last hk)
  have hSB : step hk p 0 ≠ step hk p k := fun h' ↦ by
    have := step_injOn hk (show 0 ≤ k by omega) (show k ≤ k from le_rfl) h'
    omega
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, hSB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hopMatrix_apply, hopMatrix_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [add_comm (element _ _ _ _ _ _ _ x.val _)]
  · exact Finset.sum_nonneg (hopMatrix_term_nonneg hb h he hw₀ x y)
  · rw [hopMatrix_apply]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have := Finset.mem_Ico.1 hv
    have h1 : element cd c Ω e (k + 3) b v x x = 0 := by
      by_contra h2
      obtain ⟨a, a', h3, h4⟩ := (element_ne_zero_iff hb h he x.property.1 x.property.1
        (by omega)).1 h2
      have h5 := (number_of_coef h3).1
      have h6 := congrFun h4 v
      rw [replace_left] at h6
      rw [← h6] at h5
      omega
    rw [h1, add_zero, mul_zero]
  · rw [hopMatrix_apply]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have := Finset.mem_Ico.1 hv
    -- the string and the broken string differ at two vertices that are not neighbours
    have h1 : ∀ x y : sector k, (∀ u, u = 1 ∨ u = k + 1 → x.val u ≠ y.val u) →
        element cd c Ω e (k + 3) b v x y = 0 := fun x y hxy ↦ by
      by_contra h2
      obtain ⟨a, a', h3, h4⟩ := (element_ne_zero_iff hb h he x.property.1 y.property.1
        (by omega)).1 h2
      have h5 : ∀ u, u = 1 ∨ u = k + 1 → u = v ∨ u = v + 1 := fun u hu ↦ by
        by_contra h6
        push Not at h6
        exact hxy u hu (by rw [h4, replace_of_ne h6.1 h6.2])
      have h6 := h5 1 (.inl rfl)
      have h7 := h5 (k + 1) (.inr rfl)
      omega
    have h2 : ∀ u, u = 1 ∨ u = k + 1 → string k p u ≠ broken k p u := fun u hu h3 ↦ by
      rw [string_eq_fill (by omega) (by omega), broken, fill] at h3
      split_ifs at h3 <;> omega
    rw [h1 _ _ fun u hu ↦ by rw [hS, hB]; exact h2 u hu,
      h1 _ _ fun u hu ↦ by rw [hS, hB]; exact (h2 u hu).symm, add_zero, mul_zero]
  · rw [hS, electricEnergy_string hk]
  · rw [hS, quarksBelow_string, Nat.cast_zero]
  · rw [hS, pairs_string, Nat.cast_zero]
  · rw [hB, electricEnergy_broken hk]
  · rw [hB, quarksBelow_broken (by omega), Nat.cast_ofNat]
  · rw [hB, pairs_broken (by omega), Nat.cast_zero]
  · exact fun {η} hη y ↦ sum_hopMatrix_le hb h he (by omega) hw₀ hw hη y
  · exact fun {M} hM {x} hx hx' ↦ gap hk hk3 ha hM x.property
      (fun h' ↦ hx (Subtype.ext (h'.trans hS.symm))) fun h' ↦ hx' (Subtype.ext (h'.trans hB.symm))
  · exact fun {M Δ} hΔ hΔa hM {x} hx ↦ above hk hk3 ha hΔ hΔa hM x.property fun h' ↦
      hx (Subtype.ext (h'.trans hS.symm))

/-- A hop with a nonzero amplitude connects two paths in the matrix. -/
theorem hopMatrix_pos {w : ℕ → ℝ} (hw : ∀ v, 1 ≤ v → v ≤ k → 0 < w v) {x y : sector k} {v : ℕ}
    (hv : 1 ≤ v) (hv' : v ≤ k)
    (hxy : element cd c Ω e (k + 3) b v x y ≠ 0 ∨ element cd c Ω e (k + 3) b v y x ≠ 0) :
    0 < hopMatrix cd c Ω e b k w x y := by
  rw [hopMatrix_apply]
  refine Finset.sum_pos' (hopMatrix_term_nonneg hb h he (fun v h1 h2 ↦ (hw v h1 h2).le) x y)
    ⟨v, Finset.mem_Ico.2 (by omega), mul_pos (hw v hv hv') ?_⟩
  have h1 := element_nonneg hb h he x.property.1 y.property.1 (by omega : v + 2 ≤ k + 3)
  have h2 := element_nonneg hb h he y.property.1 x.property.1 (by omega : v + 2 ≤ k + 3)
  rcases hxy with h3 | h3
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne h1 h3.symm) h2
  · exact add_pos_of_nonneg_of_pos h1 (lt_of_le_of_ne h2 h3.symm)

/-- **The ground states vanish on no path.** -/
theorem groundState_pos {w : ℕ → ℝ} (hw : ∀ v, 1 ≤ v → v ≤ k → 0 < w v)
    {A n : sector k → ℝ} {M E : ℝ} {φ : sector k → ℝ}
    (hφ : IsGroundState (StringBreaking.ham A n (hopMatrix cd c Ω e b k w) M) E φ)
    (h0 : ∀ x, 0 ≤ φ x) (x : sector k) : 0 < φ x := by
  by_contra hx
  have hx : φ x = 0 := le_antisymm (not_lt.1 hx) (h0 x)
  set H := StringBreaking.ham A n (hopMatrix cd c Ω e b k w) M with hH
  have hhop : ∀ y z, 0 ≤ hopMatrix cd c Ω e b k w y z := fun y z ↦
    Finset.sum_nonneg (hopMatrix_term_nonneg hb h he (fun v h1 h2 ↦ (hw v h1 h2).le) y z)
  -- the neighbours of a zero are zeros
  have hnb : ∀ y z, φ y = 0 → 0 < hopMatrix cd c Ω e b k w y z → φ z = 0 := fun y z hy hyz ↦ by
    have h1 := congrFun hφ.eigen y
    rw [Pi.smul_apply, hy, smul_zero, Matrix.mulVec, dotProduct] at h1
    have h2 : ∀ u, H y u * φ u = -(hopMatrix cd c Ω e b k w y u * φ u) := fun u ↦ by
      by_cases hu : y = u
      · rw [← hu, hy, mul_zero, mul_zero, neg_zero]
      · rw [hH, StringBreaking.ham_ne A n _ M hu, neg_mul]
    rw [Finset.sum_congr rfl fun u _ ↦ h2 u, Finset.sum_neg_distrib, neg_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ mul_nonneg (hhop y u) (h0 u)] at h1
    exact (mul_eq_zero.1 (h1 z (Finset.mem_univ z))).resolve_left hyz.ne'
  have hPs := sectorPaths_eq (N := k + 3) (l := 1) (r := k + 1) (K := k + 3) (ν := 1) le_rfl
    (by omega) x.property
  have hZ := eq_of_closed (N := k + 3) (l := 1) (r := k + 1) (K := k + 3) (u := x.val) (by omega)
    (Z := Subtype.val '' {y : sector k | φ y = 0}) (by
      rintro _ ⟨y, -, rfl⟩
      exact hPs.le y.property) ⟨_, x, hx, rfl⟩ fun s hs v hv hv' a a' ha hs' ↦ by
    have hs₁ : s ∈ sector k := hPs.ge hs
    have hs₂ : replace s v a a' ∈ sector k := hPs.ge hs'
    have h1 : element cd c Ω e (k + 3) b v (replace s v a a') s ≠ 0 :=
      (element_ne_zero_iff hb h he hs₂.1 hs₁.1 (by omega)).2 ⟨a, a', ha, rfl⟩
    have h2 := hopMatrix_pos (x := ⟨s, hs₁⟩) (y := ⟨_, hs₂⟩) hb h he hw hv (by omega) (.inr h1)
    have h3 := hopMatrix_pos (x := ⟨_, hs₂⟩) (y := ⟨s, hs₁⟩) hb h he hw hv (by omega) (.inl h1)
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨_, hs₂⟩, hnb _ _ hy h2, rfl⟩
    · rintro ⟨y, hy, hy'⟩
      obtain rfl : y = ⟨_, hs₂⟩ := Subtype.ext hy'
      exact ⟨⟨s, hs₁⟩, hnb _ _ hy h3, rfl⟩
  have hall : φ = 0 := funext fun y ↦ by
    have h1 : y.val ∈ Subtype.val '' {y : sector k | φ y = 0} := by
      rw [hZ]
      exact hPs.le y.property
    obtain ⟨z, hz, hz'⟩ := h1
    rwa [Subtype.ext hz'] at hz
  have h1 := hφ.normalized
  rw [hall, dotProduct_zero] at h1
  exact zero_ne_one h1

/-- **A step from the string to the broken string** has a matrix element of at least `θ₀ / √2`. -/
theorem hopMatrix_step_ge (hk : k % 2 = 1) {w : ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hw : ∀ v, 1 ≤ v → v ≤ k → θ₀ ≤ w v) {i : ℕ} (hi : i < k) :
    θ₀ / √2 ≤ hopMatrix cd c Ω e b k w (step hk p i) (step hk p (i + 1)) := by
  have hpos : ∀ v, 1 ≤ v → v ≤ k → 0 ≤ w v := fun v h1 h2 ↦ hθ₀.le.trans (hw v h1 h2)
  have e1 := coe_step (p := p) hk hi.le
  have e2 := coe_step (p := p) hk (Nat.succ_le_of_lt hi)
  have h1 : ∃ v, 1 ≤ v ∧ v ≤ k ∧ (√2)⁻¹ ≤
      element cd c Ω e (k + 3) b v (step hk p i).val (step hk p (i + 1)).val +
        element cd c Ω e (k + 3) b v (step hk p (i + 1)).val (step hk p i).val := by
    have hf : ∀ (s : ℕ → Site) v, s v = fill p v → s (v + 1) = fill p (v + 1) →
        (s v = .empty ∧ s (v + 1) = .full) ∨ (s v = .full ∧ s (v + 1) = .empty) :=
      fun s v h1 h2 ↦ by
        rw [h1, h2, fill, fill]
        split_ifs <;> first | (simp; done) | omega
    rw [e1, e2]
    obtain ⟨v, hv, hv', ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩⟩ := breakingPath_step (p := p) hk hi
    · refine ⟨v, hv, hv', ?_⟩
      rw [add_comm]
      exact element_ge hb h he (breakingPath_mem hk hi.le).1 (by omega) (hf _ v g1 g2)
        (.inr ⟨g3.ge, g4⟩)
    · exact ⟨v, hv, hv', element_ge hb h he (breakingPath_mem hk (Nat.succ_le_of_lt hi)).1
        (by omega) (hf _ v g1 g2) (.inl g4)⟩
  obtain ⟨v, hv, hv', h1⟩ := h1
  rw [hopMatrix_apply]
  refine le_trans ?_ (Finset.single_le_sum (hopMatrix_term_nonneg hb h he hpos _ _)
    (Finset.mem_Ico.2 (by omega) : v ∈ Finset.Ico 1 (k + 1)))
  rw [div_eq_mul_inv]
  exact mul_le_mul (hw v hv hv') h1 (by positivity) (hpos v hv hv')

/-- **At resonance the string of spin one half breaks.** Let the hopping amplitudes satisfy
`0 < θ₀ ≤ w_v ≤ θ ≤ a / 40`, and let `k ≥ 3` be odd. There are a mass `M` with
`|2 M - k a| ≤ 160 θ² / a` and a time

`0 < t ≤ π k / (θ₁ (θ₁ / (5 M))^{k - 1})`, `θ₁ = θ₀ / √2`,

such that the amplitude of the transition from the string to the broken string is at least
`1 - 912 θ² / a²`. -/
theorem exists_breaking (hk : k % 2 = 1) (hk3 : 3 ≤ k) {a : ℝ} (ha : 0 < a) {w : ℕ → ℝ} {θ₀ θ : ℝ}
    (hθ₀ : 0 < θ₀) (hw₀ : ∀ v, 1 ≤ v → v ≤ k → θ₀ ≤ w v) (hw : ∀ v, 1 ≤ v → v ≤ k → w v ≤ θ)
    (hθ : θ ≤ a / 40) : ∃ M t : ℝ, |2 * M - k * a| ≤ 160 * θ ^ 2 / a ∧ 0 < t ∧
      t ≤ Real.pi * k / (θ₀ / √2 * (θ₀ / √2 / (5 * M)) ^ (k - 1)) ∧
      1 - 912 * (θ / a) ^ 2 ≤ ‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (StringBreaking.ham (fun x : sector k ↦ electricEnergy k a x.val)
          (fun x ↦ (quarksBelow p x.val (k + 2) : ℝ)) (hopMatrix cd c Ω e b k w) M).map
            Complex.ofReal)) (step hk p k) (step hk p 0)‖ := by
  have hθpos : 0 < θ := hθ₀.trans_le ((hw₀ 1 le_rfl (by omega)).trans (hw 1 le_rfl (by omega)))
  have hpos : ∀ v, 1 ≤ v → v ≤ k → 0 < w v := fun v h1 h2 ↦ hθ₀.trans_le (hw₀ v h1 h2)
  obtain ⟨M, t, h1, h2, h3, h4⟩ := (isModel (p := p) hb h he hk hk3 ha
    (fun v h1 h2 ↦ (hpos v h1 h2).le) hw).exists_breaking hk3 ha (by positivity) (by linarith)
    (θ₀ := θ₀ / √2) (by positivity) (step_injOn hk) rfl rfl
    (fun i hi ↦ hopMatrix_step_ge hb h he hk hθ₀ hw₀ hi) (fun {M} hM i hi ↦ by
      rw [coe_step hk hi]
      have g1 := electricEnergy_breakingPath_le (p := p) ha.le hi hk
      have g2 : (quarksBelow p (breakingPath k p i) (k + 2) : ℝ) ≤ 4 := by
        exact_mod_cast quarksBelow_breakingPath_le i
      nlinarith) fun hφ h0 ↦ groundState_pos hb h he hpos hφ h0
  refine ⟨M, t, h1.trans (le_of_eq ?_), h2, h3, le_trans (le_of_eq ?_) h4⟩ <;> ring

/-- **Away from the resonance the string of spin one half stays for all times.** Let the hopping
amplitudes satisfy `0 ≤ w_v ≤ θ`, `k ≥ 3` odd, `0 < Δ ≤ a / 4`, and `2 M ≥ k a + Δ` or
`k a - a / 4 ≤ 2 M ≤ k a - Δ`. Then the amplitude to find the string unchanged is at least
`1 - 288 θ² / (a Δ)` at every time. -/
theorem survival_ge (hk : k % 2 = 1) (hk3 : 3 ≤ k) {a : ℝ} (ha : 0 < a) {w : ℕ → ℝ} {θ M Δ : ℝ}
    (hθ : 0 < θ) (hw₀ : ∀ v, 1 ≤ v → v ≤ k → 0 ≤ w v) (hw : ∀ v, 1 ≤ v → v ≤ k → w v ≤ θ)
    (hΔ : 0 < Δ) (hΔa : Δ ≤ a / 4)
    (hM : k * a + Δ ≤ 2 * M ∨ k * a - a / 4 ≤ 2 * M ∧ 2 * M ≤ k * a - Δ) (t : ℝ) :
    1 - 288 * (θ ^ 2 / (a * Δ)) ≤ ‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
      (StringBreaking.ham (fun x : sector k ↦ electricEnergy k a x.val)
        (fun x ↦ (quarksBelow p x.val (k + 2) : ℝ)) (hopMatrix cd c Ω e b k w) M).map
          Complex.ofReal)) (step hk p 0) (step hk p 0)‖ := by
  refine le_trans (le_of_eq ?_) ((isModel (p := p) hb h he hk hk3 ha hw₀ hw).survival_ge hk3 ha
    (by positivity) hΔ hΔa hM t)
  ring

end

end

end SpinHalfString

end LGT
