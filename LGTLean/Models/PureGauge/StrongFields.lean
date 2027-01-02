/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathNodup
import LGTLean.Models.PureGauge.TwoFieldHamiltonian
import LGTLean.Net.TwoProjections
import LGTLean.Realization.HaarHolonomy
import LGTLean.Reduction.ProductVacuum.SiteHamiltonian

/-!
# Strong fields: one ground state, for every finite gauge group

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`, `a, h ≥ 0`, on all
wave functions of the configurations of the links of a finite graph with plaquettes, for a finite
group `G`, abelian or not, with `q` elements (`LGT.GroupElement.twoFieldHamiltonian`).

* `LGT.GroupElement.StrongFields.exists_link_gap`: for one link, `a (1 - P) + h (1 - P')` has a
  simple lowest level with the gap `δ(a, h) = √((a - h)² + 4 a h / q)`
  (`LGT.GroupElement.linkGap`).
* `LGT.GroupElement.hasOneLevel_twoFieldHamiltonian`: **let the plaquettes and the stars of the
  vertices have at most `k ≥ 1` links, and every link be in at most `D - 2` plaquettes. If
  `2 e √2^k (k + 1) D max(|b|, |J|) ≤ δ(a, h)`, there is one ground state, and all other energies
  are higher by at least `k/(k + 1) δ(a, h)`.** The size of the graph does not matter.
* `LGT.GroupElement.abs_sub_le_linkGap`, `LGT.GroupElement.le_linkGap`,
  `LGT.GroupElement.add_le_linkGap`: `δ(a, h)` is at least `|a - h|`, at least `√(2/q) √(a² + h²)`
  for `q ≥ 2`, and at least `(a + h) / √q`.
* `LGT.GroupElement.IsStrongFor.hasOneLevel`, `LGT.GroupElement.IsStrongFor.exists_path`: this in
  terms of a region of strong fields, which is connected by paths.
* `LGT.GroupElement.joinedIn_linkGap`: **the region `a, h ≥ 0`, `δ(a, h) ≥ g` is connected by
  paths**, for every `g > 0`.

So the region of the theorem contains the strong electric field `a ≥ h + c` (confinement) and the
strong second field `h ≥ a + c` (the Higgs region in the unitary gauge) with a `c` that does not
depend on the group, and the two parts are connected, at a distance from the origin that grows like
`√q`.

**Limits.** `a, h ≥ 0` is needed for `q > 2`: for `a < 0` or `h < 0` the lowest level of one link
may be degenerate.

*Proof.* `P` and `P'` are projections on two unit vectors with the scalar product `q^{-1/2}`
(`LGT.exists_gap_two_rankOne`). The terms `Q_p` and `R_v` have norm at most one and act on a few
links. The theorem on perturbations of a product of gapped one-site ground states,
`LGT.ProductVacuum.exists_dressed_product`, applies. The group enters only in the projections of one
link: a gauge transformation permutes the values of each link.
-/

open Finset Matrix ManyBody
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace LGT

/-- **One lowest level with a gap of at least `g`**, for an operator with real eigenvalues. -/
def HasOneLevelGap {W : Type*} [AddCommGroup W] [Module ℂ W] (T : W →ₗ[ℂ] W) (g : ℝ) : Prop :=
  ∃ (E₀ : ℝ) (Ω : W), Ω ≠ 0 ∧ T Ω = (E₀ : ℂ) • Ω ∧
    ∀ φ, φ ≠ 0 → ∀ μ : ℂ, T φ = μ • φ →
      ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ {Ω} ∨ E₀ + g ≤ x)

theorem HasOneLevelGap.map {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] {T : W →ₗ[ℂ] W} {T' : W' →ₗ[ℂ] W'} {g : ℝ} (H : HasOneLevelGap T g)
    (e : W ≃ₗ[ℂ] W') (he : ∀ x, T' (e x) = e (T x)) : HasOneLevelGap T' g := by
  obtain ⟨E₀, Ω, h1, h2, h3⟩ := H
  refine ⟨E₀, e Ω, fun h ↦ h1 ((LinearEquiv.map_eq_zero_iff e).1 h), by rw [he, h2, map_smul],
    fun φ hφ μ hμ ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ := e.surjective φ
  obtain ⟨x, h4, h5⟩ := h3 ψ (fun h ↦ hφ (by rw [h, map_zero])) μ
    (e.injective (by rw [← he, hμ, map_smul]))
  refine ⟨x, h4, h5.imp_left fun h ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact Submodule.mem_span_singleton.2 ⟨c, (map_smul e c Ω).symm⟩

theorem HasOneLevelGap.mono {W : Type*} [AddCommGroup W] [Module ℂ W] {T : W →ₗ[ℂ] W} {g g' : ℝ}
    (H : HasOneLevelGap T g) (hg : g' ≤ g) : HasOneLevelGap T g' := by
  obtain ⟨E₀, Ω, h1, h2, h3⟩ := H
  refine ⟨E₀, Ω, h1, h2, fun φ hφ μ hμ ↦ ?_⟩
  obtain ⟨x, h4, h5⟩ := h3 φ hφ μ hμ
  exact ⟨x, h4, h5.imp_right fun h ↦ by linarith⟩

open scoped InnerProductSpace in
/-- **The gap as a bound for the quadratic form**, for a symmetric operator. -/
theorem HasOneLevelGap.exists_le_inner {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {T : W →ₗ[ℂ] W} {g : ℝ} (H : HasOneLevelGap T g)
    (hT : T.IsSymmetric) (hg : 0 ≤ g) : ∃ (E₀ : ℝ) (Ω : W), Ω ≠ 0 ∧ T Ω = (E₀ : ℂ) • Ω ∧
      (∀ f, E₀ * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, T f⟫_ℂ) ∧
      ∀ f, ⟪Ω, f⟫_ℂ = 0 → (E₀ + g) * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, T f⟫_ℂ := by
  obtain ⟨E₀, Ω, h1, h2, h3⟩ := H
  set u := hT.eigenvectorBasis rfl with hu
  set lam := hT.eigenvalues rfl with hlam
  have hform : ∀ f, RCLike.re ⟪f, T f⟫_ℂ = ∑ i, lam i * ‖⟪u i, f⟫_ℂ‖ ^ 2 := fun f ↦ by
    rw [← u.sum_inner_mul_inner f (T f), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hT, hT.apply_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal, mul_left_comm,
      RCLike.re_ofReal_mul, ← inner_conj_symm f, RCLike.conj_mul]
    norm_cast
  have hnorm : ∀ f, ‖f‖ ^ 2 = ∑ i, ‖⟪u i, f⟫_ℂ‖ ^ 2 := fun f ↦ (u.sum_sq_norm_inner_right f).symm
  have hlev : ∀ i, (u i ∈ Submodule.span ℂ {Ω} ∧ lam i = E₀) ∨ E₀ + g ≤ lam i := fun i ↦ by
    have hi : T (u i) = (lam i : ℂ) • u i := hT.apply_eigenvectorBasis rfl i
    have hi0 : u i ≠ 0 := u.orthonormal.ne_zero i
    obtain ⟨x, h4, h5⟩ := h3 (u i) hi0 _ hi
    obtain rfl : lam i = x := Complex.ofReal_injective h4
    refine h5.imp_left fun h ↦ ⟨h, ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    have h6 : (lam i : ℂ) • u i = (E₀ : ℂ) • u i := by
      rw [← hi, ← hc, map_smul, h2, smul_comm]
    exact Complex.ofReal_injective (smul_left_injective ℂ hi0 h6)
  refine ⟨E₀, Ω, h1, h2, fun f ↦ ?_, fun f hf ↦ ?_⟩
  · rw [hform, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rcases hlev i with h | h <;> linarith
  · rw [hform, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases hlev i with ⟨h, -⟩ | h
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
      rw [← hc, inner_smul_left, hf]
      simp
    · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

namespace GroupElement

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-! ### One link -/

/-- The gap of one link. -/
def linkGap (q a h : ℝ) : ℝ := √((a - h) ^ 2 + 4 * (a * h) / q)

theorem le_linkGap {q : ℝ} (hq : 2 ≤ q) (a h : ℝ) :
    √(2 / q) * √(a ^ 2 + h ^ 2) ≤ linkGap q a h := by
  have hq0 : 0 < q := by linarith
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hq0, add_mul, div_mul_cancel₀ _ hq0.ne']
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (sq_nonneg (a - h))]

theorem abs_sub_le_linkGap {q a h : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    |a - h| ≤ linkGap q a h := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

theorem add_le_linkGap {q a h : ℝ} (hq : 1 ≤ q) : (a + h) / √q ≤ linkGap q a h := by
  have hq0 : 0 < q := by linarith
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, Real.sq_sqrt hq0.le, div_le_iff₀ hq0, add_mul, div_mul_cancel₀ _ hq0.ne']
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (sq_nonneg (a - h))]

/-- The gap of one link is homogeneous. -/
theorem linkGap_mul {l : ℝ} (hl : 0 ≤ l) (q a h : ℝ) :
    linkGap q (l * a) (l * h) = l * linkGap q a h := by
  rw [linkGap, linkGap, ← Real.sqrt_sq hl, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl]
  congr 1
  ring

/-- **The region of the strong fields is connected by paths.** -/
theorem joinedIn_linkGap {q g : ℝ} (hq : 1 ≤ q) (hg : 0 < g) {p p' : ℝ × ℝ}
    (hp : (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ g ≤ linkGap q p.1 p.2)
    (hp' : (0 ≤ p'.1 ∧ 0 ≤ p'.2) ∧ g ≤ linkGap q p'.1 p'.2) :
    JoinedIn {p : ℝ × ℝ | (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ g ≤ linkGap q p.1 p.2} p p' := by
  have hq0 : 0 < √q := Real.sqrt_pos.2 (by linarith)
  -- away from the origin along a ray
  have hray : ∀ p : ℝ × ℝ, (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ g ≤ linkGap q p.1 p.2 → ∃ l : ℝ, 1 ≤ l ∧
      g * √q ≤ l * p.1 + l * p.2 ∧
      JoinedIn {p : ℝ × ℝ | (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ g ≤ linkGap q p.1 p.2} p (l * p.1, l * p.2) := by
    rintro ⟨a, h⟩ ⟨⟨ha, hh⟩, hgap⟩
    dsimp only at ha hh hgap ⊢
    have hs : 0 < a + h := by
      by_contra! h1
      obtain rfl : a = 0 := by linarith
      obtain rfl : h = 0 := by linarith
      have h2 : linkGap q 0 0 = 0 := by simp [linkGap]
      linarith
    set l := max 1 (g * √q / (a + h)) with hl
    have hl1 : 1 ≤ l := le_max_left _ _
    refine ⟨l, hl1, ?_, JoinedIn.ofLine
      (f := fun s ↦ ((1 + s * (l - 1)) * a, (1 + s * (l - 1)) * h)) (by fun_prop) (by simp)
        (by simp) ?_⟩
    · rw [← mul_add, ← div_le_iff₀ hs]
      exact le_max_right _ _
    · rintro _ ⟨s, hs, rfl⟩
      have h3 : 1 ≤ 1 + s * (l - 1) :=
        le_add_of_nonneg_right (mul_nonneg hs.1 (by linarith))
      refine ⟨⟨by positivity, by positivity⟩, ?_⟩
      dsimp only
      rw [linkGap_mul (by linarith)]
      exact hgap.trans (le_mul_of_one_le_left (hg.le.trans hgap) h3)
  obtain ⟨l, hl, h1, h2⟩ := hray p hp
  obtain ⟨l', hl', h1', h2'⟩ := hray p' hp'
  refine h2.trans (JoinedIn.trans (JoinedIn.ofLine (f := fun s ↦
    ((1 - s) * (l * p.1) + s * (l' * p'.1), (1 - s) * (l * p.2) + s * (l' * p'.2)))
      (by fun_prop) (by simp) (by simp) ?_) h2'.symm)
  rintro _ ⟨s, hs, rfl⟩
  have h3 : 0 ≤ 1 - s := by linarith [hs.2]
  have h4 := hs.1
  obtain ⟨⟨a1, a2⟩, -⟩ := hp
  obtain ⟨⟨b1, b2⟩, -⟩ := hp'
  have hl0 : 0 ≤ l := by linarith
  have hl0' : 0 ≤ l' := by linarith
  refine ⟨⟨by positivity, by positivity⟩, le_trans ?_ (add_le_linkGap hq)⟩
  rw [le_div_iff₀ hq0]
  dsimp only
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h1' h4]

namespace StrongFields

variable (G) in
/-- The operator of one link, `t - a P - h P'` with `t` the largest eigenvalue of `a P + h P'`. -/
def linkMatrix (a h : ℝ) : Matrix G G ℝ := .of fun x y ↦
  (if x = y then (a + h + linkGap (Fintype.card G) a h) / 2 else 0) -
    (a * (Fintype.card G : ℝ)⁻¹ + if x = 1 ∧ y = 1 then h else 0)

/-- **The gap of one link.** -/
theorem exists_link_gap {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hδ : 0 < linkGap (Fintype.card G) a h) : ∃ Ω : G → ℂ, star Ω ⬝ᵥ Ω = 1 ∧
      (linkMatrix G a h).map ((↑) : ℝ → ℂ) *ᵥ Ω = 0 ∧
      ((linkMatrix G a h).map ((↑) : ℝ → ℂ) - ((linkGap (Fintype.card G) a h : ℝ) : ℂ) •
        (1 - vecMulVec Ω (star Ω))).PosSemidef := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set A : G → ℝ := fun _ ↦ √a * (√q)⁻¹ with hA
  set B : G → ℝ := Pi.single 1 √h with hB
  have hAA : A ⬝ᵥ A = a := by
    simp only [hA, dotProduct, sum_const, card_univ, nsmul_eq_mul, ← hq]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt ha, ← mul_inv, Real.mul_self_sqrt hq0.le]
    field_simp
  have hBB : B ⬝ᵥ B = h := by
    rw [hB, single_dotProduct, Pi.single_eq_same, Real.mul_self_sqrt hh]
  have hAB : A ⬝ᵥ B = √a * (√q)⁻¹ * √h := by rw [hB, dotProduct_single]
  have hgap : √((a - h) ^ 2 + (2 * (√a * (√q)⁻¹ * √h)) ^ 2) = linkGap q a h := by
    rw [linkGap]
    congr 2
    rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt ha, Real.sq_sqrt hh, Real.sq_sqrt hq0.le]
    field_simp
    ring
  obtain ⟨Ω, h1, h2, C, h3⟩ := exists_gap_two_rankOne hAA hBB hAB (by rwa [hgap])
  rw [hgap] at h2 h3
  have hT : linkMatrix G a h = ((a + h + linkGap q a h) / 2) • (1 : Matrix G G ℝ) -
      (vecMulVec A A + vecMulVec B B) := by
    ext x y
    have h4 : √a * (√q)⁻¹ * (√a * (√q)⁻¹) = a * q⁻¹ := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt ha, ← mul_inv, Real.mul_self_sqrt hq0.le]
    have h5 : B x * B y = if x = 1 ∧ y = 1 then h else 0 := by
      by_cases hx : x = 1 <;> by_cases hy : y = 1 <;>
        simp [hB, hx, hy, Real.mul_self_sqrt hh]
    simp only [linkMatrix, of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, vecMulVec_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, h5]
    rw [← hq, hA, h4]
  have hstar : star (fun x ↦ (Ω x : ℂ)) = fun x ↦ (Ω x : ℂ) := funext fun x ↦ Complex.conj_ofReal _
  refine ⟨fun x ↦ (Ω x : ℂ), ?_, ?_, ?_⟩
  · rw [hstar]
    simp only [dotProduct] at h1 ⊢
    exact_mod_cast h1
  · have h4 : linkMatrix G a h *ᵥ Ω = 0 := by
      rw [hT, sub_mulVec, smul_mulVec, one_mulVec, h2, sub_self]
    funext x
    have h5 := congrFun h4 x
    simp only [mulVec, dotProduct, Pi.zero_apply] at h5 ⊢
    simp only [Matrix.map_apply]
    exact_mod_cast h5
  · have h4 : (linkMatrix G a h).map ((↑) : ℝ → ℂ) - ((linkGap q a h : ℝ) : ℂ) •
        (1 - vecMulVec (fun x ↦ (Ω x : ℂ)) (star fun x ↦ (Ω x : ℂ))) =
          (C.map ((↑) : ℝ → ℂ))ᴴ * C.map ((↑) : ℝ → ℂ) := by
      rw [← hT] at h3
      ext x y
      have h5 := congrArg ((↑) : ℝ → ℂ) (congrFun (congrFun h3 x) y)
      rw [hstar]
      simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
        Matrix.mul_apply, transpose_apply, conjTranspose_apply, Matrix.map_apply,
        Complex.star_def, Complex.conj_ofReal, Matrix.one_apply] at h5 ⊢
      push_cast at h5
      rw [← h5]
      split_ifs <;> simp
    rw [h4]
    exact posSemidef_conjTranspose_mul_self _

/-! ### Permutations of the values of the links -/

variable {V E P : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]

omit [Group G] in
/-- An operator at one link. -/
theorem piKronecker_single_mulVec (e : E) (M : Matrix G G ℂ)
    (f : (E → G) → ℂ) (g : E → G) :
    (piKronecker (Pi.mulSingle e M) *ᵥ f) g = ∑ x, M (g e) x * f (Function.update g e x) := by
  have h1 : ∀ g' : E → G, piKronecker (Pi.mulSingle e M) g g' =
      ∑ x, if g' = Function.update g e x then M (g e) x else 0 := fun g' ↦ by
    rw [piKronecker, of_apply, ← mul_prod_erase univ
      (fun k ↦ (Pi.mulSingle e M : E → Matrix G G ℂ) k (g k)
      (g' k)) (mem_univ e), Pi.mulSingle_eq_same]
    by_cases h : ∀ e' ≠ e, g' e' = g e'
    · have h2 : ∀ x, g' = Function.update g e x ↔ x = g' e := fun x ↦ by
        constructor
        · rintro rfl
          exact (Function.update_self e x g).symm
        · rintro rfl
          funext e'
          by_cases he : e' = e
          · subst he; simp
          · rw [Function.update_of_ne he, h e' he]
      have h3 : ∏ e' ∈ univ.erase e, (Pi.mulSingle e M : E → Matrix G G ℂ) e' (g e')
          (g' e') = 1 := prod_eq_one fun e' he' ↦ by
        have he := ne_of_mem_erase he'
        rw [Pi.mulSingle_eq_of_ne he, h e' he]
        exact Matrix.one_apply_eq _
      rw [h3, mul_one]
      simp only [h2, sum_ite_eq', mem_univ, ite_true]
    · push Not at h
      obtain ⟨e', he, hne⟩ := h
      rw [prod_eq_zero (mem_erase.2 ⟨he, mem_univ e'⟩), mul_zero, sum_eq_zero fun x _ ↦ ?_]
      · refine ite_eq_right fun h2 ↦ hne ?_
        rw [h2, Function.update_of_ne he]
      · rw [Pi.mulSingle_eq_of_ne he]
        exact Matrix.one_apply_ne (Ne.symm hne)
  simp only [mulVec, dotProduct, h1, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ by rw [sum_ite_eq' univ, ite_eq_left (mem_univ _)]

/-- The operator `f ↦ f(π ·)` for permutations `π_e` of the values of the links. -/
def permMatrix (π : E → Equiv.Perm G) : Matrix (E → G) (E → G) ℂ :=
  .of fun g g' ↦ if g' = fun e ↦ π e (g e) then 1 else 0

omit [Group G] in
theorem permMatrix_mulVec (π : E → Equiv.Perm G) (f : (E → G) → ℂ) (g : E → G) :
    (permMatrix π *ᵥ f) g = f fun e ↦ π e (g e) := by
  simp [permMatrix, mulVec, dotProduct]

omit [Group G] [Fintype G] [DecidableEq E] in
theorem conjTranspose_permMatrix (π : E → Equiv.Perm G) :
    (permMatrix π)ᴴ = permMatrix fun e ↦ (π e)⁻¹ := by
  ext g g'
  simp only [conjTranspose_apply, permMatrix, of_apply]
  rw [apply_ite star, star_one, star_zero]
  refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
  · rw [h]
    funext e
    exact ((π e).symm_apply_apply _).symm
  · rw [h]
    funext e
    exact ((π e).apply_symm_apply _).symm

theorem norm_permMatrix_le (π : E → Equiv.Perm G) : ‖permMatrix π‖ ≤ 1 := by
  have h1 : (permMatrix π)ᴴ * permMatrix π = 1 := by
    refine Matrix.ext_of_mulVec_single fun g ↦ ?_
    rw [← mulVec_mulVec, one_mulVec, conjTranspose_permMatrix]
    funext g'
    rw [permMatrix_mulVec, permMatrix_mulVec]
    congr 1
    funext e
    exact (π e).apply_symm_apply _
  have h2 := CStarRing.norm_star_mul_self (x := permMatrix π)
  rw [star_eq_conjTranspose, h1, show ‖(1 : Matrix (E → G) (E → G) ℂ)‖ = 1 from norm_one] at h2
  nlinarith [norm_nonneg (permMatrix π)]

omit [Group G] in
theorem permMatrix_mem_supported {D : Finset E} {π : E → Equiv.Perm G} (hπ : ∀ e ∉ D, π e = 1) :
    permMatrix π ∈ supportedOperators (fun _ : E ↦ G) D := by
  refine ⟨fun σ τ ⟨e, he, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · refine ite_eq_right fun h ↦ hne ?_
    rw [h]
    beta_reduce
    rw [hπ e he, Equiv.Perm.one_apply]
  · simp only [permMatrix, of_apply]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
    · funext e
      by_cases he : e ∈ D
      · rw [← h2 e he, ← h1 e he]
        exact congrFun h e
      · rw [← h4 e he, hπ e he, Equiv.Perm.one_apply]
    · funext e
      by_cases he : e ∈ D
      · rw [h2 e he, h1 e he]
        exact congrFun h e
      · rw [← h3 e he, hπ e he, Equiv.Perm.one_apply]

/-! ### The terms with several links -/

variable (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-- The links with an end at a vertex. -/
def starLinks (v : V) : Finset E := univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v

/-- The links of the terms. -/
def termLinks : P ⊕ V → Finset E := Sum.elim (fun p ↦ (plaq p).2.links) (starLinks Λ)

theorem card_termLinks_filter_le {D : ℕ}
    (hD : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card + 2 ≤ D) (e : E) :
    (univ.filter fun i ↦ e ∈ termLinks Λ plaq i).card ≤ D := by
  classical
  have h1 : (univ.filter fun i ↦ e ∈ termLinks Λ plaq i) ⊆
      (univ.filter fun p ↦ e ∈ (plaq p).2.links).disjSum {Λ.src e, Λ.dst e} := fun i hi ↦ by
    have h2 := (mem_filter.1 hi).2
    rcases i with p | v
    · exact inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ p, h2⟩)
    · have h3 := (mem_filter.1 h2).2
      exact inr_mem_disjSum.2 (by simpa [eq_comm] using h3)
  refine (card_le_card h1).trans ?_
  rw [card_disjSum]
  exact (Nat.add_le_add_left card_le_two _).trans (hD e)

/-- The projection on trivial holonomy. -/
def flatMatrix (p : P) : Matrix (E → G) (E → G) ℂ :=
  diagonal fun g ↦ if (plaq p).2.holonomy g = 1 then 1 else 0

/-- The gauge transformation `k` at `v` permutes the values of the links. -/
def linkPerm (v : V) (k : G) (e : E) : Equiv.Perm G :=
  (Equiv.mulLeft ((Pi.mulSingle v k : V → G) (Λ.src e))).trans
    (Equiv.mulRight ((Pi.mulSingle v k : V → G) (Λ.dst e))⁻¹)

omit [Fintype G] [DecidableEq G] [Fintype V] [Fintype E] [DecidableEq E] in
theorem linkPerm_apply (v : V) (k : G) (g : E → G) :
    (fun e ↦ linkPerm Λ v k e (g e)) = gaugeAct (Λ := Λ) (Pi.mulSingle v k) g := rfl

/-- The mean over the gauge transformations at a vertex. -/
def vertexMatrix (v : V) : Matrix (E → G) (E → G) ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ k : G, permMatrix (linkPerm Λ v k)

omit [Fintype V] [Fintype P] in
theorem flatMatrix_mem (p : P) : flatMatrix (G := G) Λ plaq p ∈
    supportedOperators (fun _ : E ↦ G) (termLinks Λ plaq (.inl p)) := by
  refine ManyBody.diagonal_mem_supportedOperators (X := fun _ : E ↦ G)
    (f := fun g ↦ if (plaq p).2.holonomy g = 1 then 1 else 0) fun g g' h ↦ ?_
  rw [(plaq p).2.holonomy_congr fun e he ↦ h e (by
    change e ∈ (plaq p).2.links
    rw [Lattice.Path.links_eq_toFinset_linkList]
    exact List.mem_toFinset.2 he)]

omit [Fintype V] [Fintype P] in
theorem vertexMatrix_mem (v : V) : vertexMatrix (G := G) Λ v ∈
    supportedOperators (fun _ : E ↦ G) (termLinks Λ plaq (.inr v)) := by
  refine StarSubalgebra.smul_mem _ (sum_mem fun k _ ↦ permMatrix_mem_supported fun e he ↦ ?_) _
  have h1 : ¬(Λ.src e = v ∨ Λ.dst e = v) := fun h ↦ he (mem_filter.2 ⟨mem_univ e, h⟩)
  push Not at h1
  ext x
  simp [linkPerm, Pi.mulSingle_eq_of_ne h1.1, Pi.mulSingle_eq_of_ne h1.2]

omit [Fintype V] [DecidableEq V] [Fintype P] in
theorem norm_flatMatrix_le (p : P) : ‖flatMatrix (G := G) Λ plaq p‖ ≤ 1 := by
  rw [flatMatrix, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun g ↦ ?_
  split_ifs <;> simp

omit [Fintype V] in
theorem norm_vertexMatrix_le (v : V) : ‖vertexMatrix (G := G) Λ v‖ ≤ 1 := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  rw [vertexMatrix, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hq, mul_one]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun k _ ↦
    norm_permMatrix_le _).trans_eq ?_)
  rw [card_univ, nsmul_eq_mul, mul_one]

variable (G) in
/-- **The terms with several links**, `-b Q_p` and `-J R_v`. -/
def strongTerms (b J : ℝ) : Interaction (fun _ : E ↦ G) (termLinks Λ plaq) where
  term i := i.elim (fun p ↦ (-b : ℂ) • flatMatrix Λ plaq p) fun v ↦ (-J : ℂ) • vertexMatrix Λ v
  mem i := by
    rcases i with p | v
    exacts [StarSubalgebra.smul_mem _ (flatMatrix_mem Λ plaq p) _,
      StarSubalgebra.smul_mem _ (vertexMatrix_mem Λ plaq v) _]

omit [Fintype V] [Fintype P] in
theorem norm_strongTerms_le (b J : ℝ) (i : P ⊕ V) :
    ‖(strongTerms G Λ plaq b J).term i‖ ≤ max |b| |J| := by
  rcases i with p | v
  · change ‖(-b : ℂ) • flatMatrix Λ plaq p‖ ≤ _
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg b) (norm_flatMatrix_le Λ plaq p)).trans
      (le_max_left _ _)
  · change ‖(-J : ℂ) • vertexMatrix Λ v‖ ≤ _
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg J) (norm_vertexMatrix_le Λ v)).trans
      (le_max_right _ _)

/-! ### The Hamiltonian -/

variable (G) in
/-- The Hamiltonian up to a constant. -/
def strongMatrix (a b J h : ℝ) : Matrix (E → G) (E → G) ℂ :=
  ∑ e, piKronecker (Pi.mulSingle e ((linkMatrix G a h).map ((↑) : ℝ → ℂ))) +
    (strongTerms G Λ plaq b J).hamiltonian

theorem hamiltonian_strongTerms (b J : ℝ) : (strongTerms G Λ plaq b J).hamiltonian =
    (∑ p, (-b : ℂ) • flatMatrix Λ plaq p) + ∑ v, (-J : ℂ) • vertexMatrix Λ v :=
  Fintype.sum_sum_type _

/-- **The matrix and the Hamiltonian.** -/
theorem strongMatrix_mulVec (a b J h : ℝ) (f : (E → G) → ℂ) :
    strongMatrix G Λ plaq a b J h *ᵥ f =
      (twoFieldHamiltonian Λ plaq a b J h (WithLp.toLp 2 f)).ofLp +
      ((((linkGap (Fintype.card G) a h - a - h) / 2 * Fintype.card E - b * Fintype.card P -
        J * Fintype.card V : ℝ)) : ℂ) • f := by
  set t : ℝ := (a + h + linkGap (Fintype.card G) a h) / 2 with ht
  have h1 : ∀ (e : E) (g : E → G),
      (piKronecker (Pi.mulSingle e ((linkMatrix G a h).map ((↑) : ℝ → ℂ))) *ᵥ f) g =
        t * f g - a * ((Fintype.card G : ℂ)⁻¹ * ∑ x, f (Function.update g e x)) -
          h * if g e = 1 then f g else 0 := fun e g ↦ by
    have h2 : ∀ x, ((linkMatrix G a h (g e) x : ℝ) : ℂ) * f (Function.update g e x) =
        (if g e = x then t * f (Function.update g e x) else 0) -
          a * (Fintype.card G : ℂ)⁻¹ * f (Function.update g e x) -
            if (1 : G) = x then (if g e = 1 then h * f (Function.update g e x) else 0) else 0 :=
      fun x ↦ by
        by_cases hx : x = 1 <;> by_cases h3 : g e = x <;> by_cases h4 : g e = 1 <;>
          simp [linkMatrix, hx, h3, h4, ← ht, eq_comm] <;> ring
    rw [piKronecker_single_mulVec]
    simp only [Matrix.map_apply, h2, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true,
      Function.update_eq_self, ← mul_sum]
    have h3 : (if g e = 1 then (h : ℂ) * f (Function.update g e 1) else 0) =
        h * if g e = 1 then f g else 0 := by
      split_ifs with h4
      · rw [← h4, Function.update_eq_self]
      · rw [mul_zero]
    rw [h3, mul_assoc (a : ℂ)]
  have h2 : ∀ (p : P) (g : E → G), (flatMatrix Λ plaq p *ᵥ f) g =
      if (plaq p).2.holonomy g = 1 then f g else 0 := fun p g ↦ by
    rw [flatMatrix, mulVec_diagonal, ite_mul, one_mul, zero_mul]
  have h3 : ∀ (v : V) (g : E → G), (vertexMatrix Λ v *ᵥ f) g = (Fintype.card G : ℂ)⁻¹ *
      ∑ x, f (gaugeAct (Λ := Λ) (Pi.mulSingle v x) g) := fun v g ↦ by
    rw [vertexMatrix, smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    exact sum_congr rfl fun k _ ↦ by rw [permMatrix_mulVec, linkPerm_apply]
  funext g
  have h4 : ((strongTerms G Λ plaq b J).hamiltonian *ᵥ f) g =
      -b * ∑ p, (if (plaq p).2.holonomy g = 1 then f g else 0) -
        J * ∑ v, ((Fintype.card G : ℂ)⁻¹ *
          ∑ x, f (gaugeAct (Λ := Λ) (Pi.mulSingle v x) g)) := by
    rw [hamiltonian_strongTerms, add_mulVec, sum_mulVec, sum_mulVec, Pi.add_apply,
      Finset.sum_apply, Finset.sum_apply]
    simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul, h2, h3, ← mul_sum]
    ring
  have h5 : twoFieldHamiltonian Λ plaq a b J h (WithLp.toLp 2 f) g =
      a * ∑ e, (f g - (Fintype.card G : ℂ)⁻¹ * ∑ x, f (Function.update g e x)) +
        b * ∑ p, (f g - if (plaq p).2.holonomy g = 1 then f g else 0) +
          (J * ∑ v, (f g - (Fintype.card G : ℂ)⁻¹ *
            ∑ x, f (gaugeAct (Λ := Λ) (Pi.mulSingle v x) g)) +
              h * ∑ e, (f g - if g e = 1 then f g else 0)) := by
    simp only [twoFieldHamiltonian, waveHamiltonian, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      linkAverage_apply, flatPart_apply, vertexAverage_apply, unitPart_apply]
  rw [strongMatrix, add_mulVec, sum_mulVec, Pi.add_apply, Finset.sum_apply, h4, Pi.add_apply, h5]
  simp only [h1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    Pi.smul_apply, smul_eq_mul]
  rw [ht]
  push_cast
  ring

end StrongFields

/-! ### One level -/

open StrongFields

variable {V E P : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-- **Strong fields: one ground state and a gap that does not depend on the size.** See the module
docstring. -/
theorem hasOneLevel_twoFieldHamiltonian {k D : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k) (hstar : ∀ v, (starLinks Λ v).card ≤ k)
    (hD : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card + 2 ≤ D) {a b J h : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hpos : 0 < linkGap (Fintype.card G) a h)
    (hstrong : 2 * Real.exp 1 * √2 ^ k * (k + 1) * D * max |b| |J| ≤
      linkGap (Fintype.card G) a h) :
    HasOneLevelGap (twoFieldHamiltonian (G := G) Λ plaq a b J h)
      (k / (k + 1) * linkGap (Fintype.card G) a h) := by
  set δ := linkGap (Fintype.card G) a h with hδ
  obtain ⟨Ω, h1, h2, h3⟩ := exists_link_gap (G := G) ha hh hpos
  set v := max |b| |J| with hv
  have hv0 : 0 ≤ v := (abs_nonneg b).trans (le_max_left _ _)
  obtain ⟨E₀, ψ, h5, h6, h7, h8⟩ := ProductVacuum.exists_dressed_product
    (X := fun _ : E ↦ G) (Ω := fun _ ↦ Ω) (fun _ ↦ h1)
    (h := fun _ ↦ (linkMatrix G a h).map ((↑) : ℝ → ℂ)) (fun _ ↦ h2) (Δ := δ) (v := v)
    hpos (fun _ ↦ h3) (strongTerms G Λ plaq b J) (k := k) (d := D) hk
    (fun i ↦ by rcases i with p | v; exacts [hplaq p, hstar v])
    (card_termLinks_filter_le Λ plaq hD) hv0 (norm_strongTerms_le Λ plaq b J)
    (by linarith) (H := strongMatrix G Λ plaq a b J h) rfl
  set K : ℝ := (linkGap (Fintype.card G) a h - a - h) / 2 * Fintype.card E - b * Fintype.card P -
    J * Fintype.card V with hK
  set T := twoFieldHamiltonian (G := G) Λ plaq a b J h with hT
  have hψ : WithLp.toLp 2 ψ ≠ (0 : EuclideanSpace ℂ (E → G)) := fun h0 ↦ by
    rw [show ψ = 0 from congrArg WithLp.ofLp h0, dotProduct_zero] at h6
    exact zero_ne_one h6
  have hback : ∀ (φ : EuclideanSpace ℂ (E → G)) (μ : ℂ), T φ = μ • φ ↔
      strongMatrix G Λ plaq a b J h *ᵥ φ.ofLp = (μ + K) • φ.ofLp := fun φ μ ↦ by
    rw [strongMatrix_mulVec, add_smul]
    exact (WithLp.ofLp_injective 2).eq_iff.symm.trans (add_left_inj _).symm
  have h9 : T (WithLp.toLp 2 ψ) = (E₀ - K) • WithLp.toLp 2 ψ := (hback _ (E₀ - K)).2 (by
    rw [sub_add_cancel]
    exact h5)
  have hreal : ∀ φ : EuclideanSpace ℂ (E → G), φ ≠ 0 → ∀ μ : ℂ, T φ = μ • φ → ∃ x : ℝ, μ = x :=
    fun φ hφ μ hμ ↦ ⟨μ.re, (Complex.conj_eq_iff_re.1
      ((isSymmetric_twoFieldHamiltonian Λ plaq a b J h).conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.2 hμ, hφ⟩))).symm⟩
  obtain ⟨x₀, hx₀⟩ := hreal _ hψ _ h9
  refine ⟨x₀, WithLp.toLp 2 ψ, hψ, by rw [h9, hx₀], fun φ hφ μ hμ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hreal φ hφ μ hμ
  refine ⟨x, hx, ?_⟩
  have h10 := (hback _ _).1 hμ
  by_cases h11 : μ + K = E₀
  · left
    rw [h11] at h10
    exact Submodule.mem_span_singleton.2 ⟨_, WithLp.ofLp_injective 2 (h7 _ h10).symm⟩
  · right
    have h12 := h8 _ φ.ofLp (fun h ↦ hφ (WithLp.ofLp_injective 2 h)) h10 h11
    have h13 : E₀.re = x₀ + K := by
      have := congrArg Complex.re hx₀
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    rw [h13, hx] at h12
    simp only [Complex.add_re, Complex.ofReal_re] at h12
    have h14 : 2 * Real.exp 1 * (√2 ^ k * v) * D ≤ δ / (k + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h15 : k / (k + 1) * δ = δ - δ / (k + 1) := by field_simp; ring
    linarith

/-! ### The region of strong fields -/

/-- The constant of the expansion, `2 e √2^k D (k + 1)`. -/
def expansionConstant (k D : ℕ) : ℝ := 2 * Real.exp 1 * √2 ^ k * D * (k + 1)

variable (G) in
/-- **The strong fields**: `a, h ≥ 0`, `δ(a, h) > 0` and `C max(|b|, |J|) ≤ δ(a, h)`. -/
def IsStrongFor (C b J : ℝ) (p : ℝ × ℝ) : Prop :=
  (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ 0 < linkGap (Fintype.card G) p.1 p.2 ∧
    C * max |b| |J| ≤ linkGap (Fintype.card G) p.1 p.2

/-- **Strong fields: one ground state and a uniform gap.** -/
theorem IsStrongFor.hasOneLevel {k D : ℕ} (hk : 1 ≤ k) (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hstar : ∀ v, (starLinks Λ v).card ≤ k)
    (hD : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card + 2 ≤ D) {b J : ℝ} {p : ℝ × ℝ}
    (h : IsStrongFor G (expansionConstant k D) b J p) :
    HasOneLevelGap (twoFieldHamiltonian (G := G) Λ plaq p.1 b J p.2)
      (k / (k + 1) * linkGap (Fintype.card G) p.1 p.2) :=
  hasOneLevel_twoFieldHamiltonian Λ plaq hk hplaq hstar hD h.1.1 h.1.2 h.2.1
    (le_trans (le_of_eq (by rw [expansionConstant]; ring)) h.2.2)

omit [DecidableEq G] in
theorem one_le_card : (1 : ℝ) ≤ Fintype.card G := Nat.one_le_cast.2 Fintype.card_pos

omit [DecidableEq G] in
/-- **Far from the diagonal**, with a constant that does not depend on the group. -/
theorem isStrongFor_of_abs_sub {C b J : ℝ} {p : ℝ × ℝ} (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2)
    (h3 : p.1 ≠ p.2) (h4 : C * max |b| |J| ≤ |p.1 - p.2|) : IsStrongFor G C b J p := by
  have h5 := abs_sub_le_linkGap (zero_le_one.trans (one_le_card (G := G))) h1 h2
  exact ⟨⟨h1, h2⟩, (abs_pos.2 (sub_ne_zero.2 h3)).trans_le h5, h4.trans h5⟩

omit [Group G] [DecidableEq G] in
/-- **Far from the origin.** -/
theorem isStrongFor_of_radius [Nontrivial G] {C b J : ℝ} {p : ℝ × ℝ} (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2)
    (h3 : 0 < p.1 ^ 2 + p.2 ^ 2)
    (h4 : C * max |b| |J| ≤ √(2 / Fintype.card G) * √(p.1 ^ 2 + p.2 ^ 2)) :
    IsStrongFor G C b J p ∧
      √(2 / Fintype.card G) * √(p.1 ^ 2 + p.2 ^ 2) ≤ linkGap (Fintype.card G) p.1 p.2 := by
  have hq : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.one_lt_card (α := G)
  have h5 := le_linkGap hq p.1 p.2
  have h6 : 0 < √(2 / Fintype.card G) * √(p.1 ^ 2 + p.2 ^ 2) :=
    mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 h3)
  exact ⟨⟨⟨h1, h2⟩, h6.trans_le h5, h4.trans h5⟩, h5⟩

omit [DecidableEq G] in
/-- **The strong fields are connected**, for every finite group: two points are joined by a path of
strong fields on which `δ` is never less than the smaller one of its values at the ends. -/
theorem IsStrongFor.exists_path {C b J : ℝ} {p p' : ℝ × ℝ} (h : IsStrongFor G C b J p)
    (h' : IsStrongFor G C b J p') : ∃ γ : Path p p', ∀ t, IsStrongFor G C b J (γ t) ∧
      min (linkGap (Fintype.card G) p.1 p.2) (linkGap (Fintype.card G) p'.1 p'.2) ≤
        linkGap (Fintype.card G) (γ t).1 (γ t).2 := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  obtain ⟨γ, hγ⟩ := joinedIn_linkGap (one_le_card (G := G)) (lt_min h.2.1 h'.2.1)
    ⟨h.1, min_le_left (linkGap q p.1 p.2) (linkGap q p'.1 p'.2)⟩ ⟨h'.1, min_le_right _ _⟩
  refine ⟨γ, fun t ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hγ t
  exact ⟨⟨h1, (lt_min h.2.1 h'.2.1).trans_le h2, (le_min h.2.2 h'.2.2).trans h2⟩, h2⟩

end GroupElement

end LGT

end
