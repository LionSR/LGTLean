/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Spectral.Radius.PowerDecay

/-!
# Powers of a linear map with a simple dominant eigenvalue

Let `V` be a finite-dimensional complex vector space, `T` a linear map on `V`, and `f` a linear
functional on the linear maps of `V`, for example `f(Z) = Tr(X Z)` or a matrix element. No norm on
`V` is chosen.

* If every eigenvalue of `T` has modulus smaller than `r`, then `|f(T^n)| ≤ C r^n`
  (`Module.End.exists_norm_apply_pow_le`).
* An eigenvalue `λ` of `T` is *simple and dominant*, `Module.End.IsSimpleDominant T λ`, if `λ ≠ 0`,
  its algebraic multiplicity is one and all other eigenvalues have smaller modulus. Then there are a
  vector `v` and a functional `u` with `T v = λ v`, `u T = λ u`, `u(v) = 1`, and a `q < 1`, such
  that `|f(T^n) - λ^n f(|v⟩⟨u|)| ≤ C (q |λ|)^n` (`Module.End.IsSimpleDominant.exists_asymptotics`).

The data `λ`, `v`, `u` with these properties are a *dominant pair*, `Module.End.IsDominantPair`; the
two eigenvectors are unique up to factors.

A sequence `a_n = λ^n (c + O(q^n))` is a *dominant exponential*, `ManyBody.IsDominantExp`. For it
`a_n / λ^n → c`, and if `c ≠ 0` then `log |a_n| / n → log |λ|`
(`ManyBody.IsDominantExp.tendsto_log_div`), and `λ > 0` and `c > 0` as soon as `a_n ≥ 0` for all
large `n` (`ManyBody.IsDominantExp.pos`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Filter Topology

open scoped ComplexOrder

noncomputable section

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **Powers of a linear map decay at every rate larger than the moduli of its eigenvalues**, in
every coordinate. -/
theorem exists_norm_apply_pow_le (T : Module.End ℂ V) {r : ℝ} (hr : 0 < r)
    (h : ∀ μ, T.HasEigenvalue μ → ‖μ‖ < r) (f : Module.Dual ℂ (Module.End ℂ V)) :
    ∃ C : ℝ, ∀ n : ℕ, ‖f (T ^ n)‖ ≤ C * r ^ n := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, fun n ↦ by rw [Subsingleton.elim (T ^ n) 0, map_zero, norm_zero, zero_mul]⟩
  -- a norm on `V`
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  have hne : Nontrivial (Fin (Module.finrank ℂ V) → ℂ) := e.symm.toEquiv.nontrivial
  let c := e.conjAlgEquiv ℂ
  let T' : Module.End ℂ (Fin (Module.finrank ℂ V) → ℂ) := c T
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hT' : ∀ ν : ℂ, HasEigenvalue ((r : ℂ)⁻¹ • T') ν → ‖ν‖ < 1 := fun ν hν ↦ by
    obtain ⟨w, hw⟩ := hν.exists_hasEigenvector
    have h1 : T' w = ((r : ℂ) * ν) • w := by
      have h2 := hw.apply_eq_smul
      rw [LinearMap.smul_apply, inv_smul_eq_iff₀ hrC, smul_smul] at h2
      exact h2
    have h3 : T.HasEigenvalue ((r : ℂ) * ν) := by
      refine hasEigenvalue_of_hasEigenvector (x := e.symm w) ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
      · refine e.injective ?_
        rw [map_smul, LinearEquiv.apply_symm_apply, ← h1]
        rfl
      · exact fun h0 ↦ hw.2 (e.symm.map_eq_zero_iff.mp h0)
    have h4 := h _ h3
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h4
    exact (mul_lt_iff_lt_one_right hr).mp h4
  obtain ⟨C, q, hC, hq, hq1, hb⟩ := geometric_bound_of_spectralRadius_lt_one _
    (spectralRadius_lt_one_of_eigenvalues_lt_one ((r : ℂ)⁻¹ • T') hT')
  let F := LinearMap.toContinuousLinearMap (f ∘ₗ c.symm.toLinearMap ∘ₗ
    (ContinuousLinearMap.coeLM ℂ : ((Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] _) →ₗ[ℂ] _))
  refine ⟨‖F‖ * C, fun n ↦ ?_⟩
  have h5 : f (T ^ n) = (r : ℂ) ^ n *
      F (Module.End.toContinuousLinearMap (Fin (Module.finrank ℂ V) → ℂ) ((r : ℂ)⁻¹ • T') ^ n) := by
    have h6 : F (Module.End.toContinuousLinearMap (Fin (Module.finrank ℂ V) → ℂ)
        ((r : ℂ)⁻¹ • T') ^ n) = (r : ℂ)⁻¹ ^ n * f (T ^ n) := by
      rw [← map_pow, smul_pow, map_smul, map_smul, smul_eq_mul]
      congr 1
      change f (c.symm (c T ^ n)) = _
      rw [← map_pow, AlgEquiv.symm_apply_apply]
    rw [h6, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hrC, one_pow, one_mul]
  rw [h5, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm (r ^ n)]
  refine mul_le_mul_of_nonneg_right ((F.le_opNorm _).trans ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ((hb n).trans ?_) (norm_nonneg _)
  exact mul_le_of_le_one_right hC.le (pow_le_one₀ hq.le hq1.le)

omit [FiniteDimensional ℂ V] in
/-- **A simple dominant eigenvalue**: nonzero, of algebraic multiplicity one, and of larger modulus
than every other eigenvalue. -/
structure IsSimpleDominant (T : Module.End ℂ V) (l : ℂ) : Prop where
  /-- The eigenvalue does not vanish. -/
  ne_zero : l ≠ 0
  /-- The algebraic multiplicity is one. -/
  finrank_eq : Module.finrank ℂ (T.maxGenEigenspace l) = 1
  /-- Every other eigenvalue has a smaller modulus. -/
  norm_lt : ∀ μ, T.HasEigenvalue μ → μ ≠ l → ‖μ‖ < ‖l‖

/-- The operator `|v⟩⟨u|`. -/
def rankOne (v : V) (u : Module.Dual ℂ V) : Module.End ℂ V := u.smulRight v

omit [FiniteDimensional ℂ V] in
@[simp]
theorem rankOne_apply (v : V) (u : Module.Dual ℂ V) (w : V) : rankOne v u w = u w • v := rfl

/-- The trace of `X |v⟩⟨u|`. -/
theorem trace_mul_rankOne (X : Module.End ℂ V) (v : V) (u : Module.Dual ℂ V) :
    LinearMap.trace ℂ V (X * rankOne v u) = u (X v) := by
  have h : X * rankOne v u = u.smulRight (X v) := LinearMap.ext fun w ↦ map_smul X _ _
  rw [h, LinearMap.trace_smulRight]

/-- **Right and left eigenvector of a simple eigenvalue**: `T v = λ v`, `u T = λ u`, `u(v) = 1`, and
`v` spans the generalized eigenspace. -/
theorem exists_eigenvectors {T : Module.End ℂ V} {l : ℂ}
    (h : Module.finrank ℂ (T.maxGenEigenspace l) = 1) :
    ∃ (v : V) (u : Module.Dual ℂ V), T v = l • v ∧ u ∘ₗ T = l • u ∧ u v = 1 ∧
      ∀ w, T w = l • w → ∃ a : ℂ, w = a • v := by
  let d := Module.finrank ℂ V
  let g := (T - l • (1 : Module.End ℂ V)) ^ d
  have hker : T.maxGenEigenspace l = LinearMap.ker g := by
    rw [← genEigenspace_nat, maxGenEigenspace_eq_genEigenspace_finrank]
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.mp h
  have hv0' : v ≠ 0 := fun h' ↦ hv0 (Subtype.ext h')
  have hspan' : ∀ w ∈ LinearMap.ker g, ∃ a : ℂ, w = a • v := fun w hw ↦ by
    obtain ⟨a, ha⟩ := hspan ⟨w, hker ▸ hw⟩
    exact ⟨a, (congrArg Subtype.val ha).symm⟩
  -- the eigenvector
  have hTv : T v = l • v := by
    have hne : T.HasEigenvalue l := by
      refine hasEigenvalue_iff.mpr fun h0 ↦ ?_
      have h1 : T.maxGenEigenspace l = ⊥ := by
        by_contra h2
        exact (hasUnifEigenvalue_iff_hasUnifEigenvalue_one (f := T) (μ := l) (k := ⊤)
          (by simp)).mp h2 h0
      rw [h1, finrank_bot] at h
      exact zero_ne_one h
    obtain ⟨w, hw⟩ := hne.exists_hasEigenvector
    have hw' : w ∈ T.maxGenEigenspace l := genEigenspace_le_maximal T l 1 hw.1
    obtain ⟨a, ha⟩ := hspan' w (hker ▸ hw')
    have ha0 : a ≠ 0 := fun h0 ↦ hw.2 (by rw [ha, h0, zero_smul])
    have h1 := hw.apply_eq_smul
    rw [ha, map_smul, smul_comm l a v] at h1
    exact smul_right_injective V ha0 h1
  -- the functional
  have hdisj : Disjoint (LinearMap.range g) (LinearMap.ker g) := by
    have h1 := generalized_eigenvec_disjoint_range_ker T l
    rwa [genEigenrange_nat, genEigenspace_nat] at h1
  have hvW : v ∉ LinearMap.range g := fun h1 ↦
    hv0' (Submodule.disjoint_def.mp hdisj v h1 (hker ▸ hv))
  obtain ⟨u₀, hu₀, hW⟩ := Submodule.exists_le_ker_of_notMem hvW
  let u := (u₀ v)⁻¹ • u₀
  have huv : u v = 1 := inv_mul_cancel₀ hu₀
  have huW : ∀ w ∈ LinearMap.range g, u w = 0 := fun w hw ↦ by
    change (u₀ v)⁻¹ * u₀ w = 0
    rw [LinearMap.mem_ker.mp (hW hw), mul_zero]
  have hcomp : Codisjoint (LinearMap.range g) (LinearMap.ker g) := by
    refine codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _ ?_ hdisj)
    exact (LinearMap.finrank_range_add_finrank_ker g).ge
  have hcomm : Commute T g :=
    (((Commute.refl T).sub_right ((Commute.one_right T).smul_right l)).pow_right d)
  refine ⟨v, u, hTv, LinearMap.ext fun w ↦ ?_, huv, fun w hw ↦ hspan' w (hker ▸ ?_)⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
      (codisjoint_iff.mp hcomp ▸ Submodule.mem_top (x := w))
    obtain ⟨c, rfl⟩ := hspan' b hb
    have hTa : u (T a) = 0 := by
      obtain ⟨a', rfl⟩ := ha
      exact huW _ ⟨T a', (LinearMap.congr_fun hcomm.eq a').symm⟩
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_add, map_smul, hTv, hTa, huW a ha,
      huv, smul_eq_mul]
    ring
  · exact genEigenspace_le_maximal T l 1 (mem_eigenspace_iff.mpr hw)

private theorem exists_between_eigenvalues (T : Module.End ℂ V) {l : ℂ}
    (hl : l ≠ 0) (h : ∀ μ, T.HasEigenvalue μ → μ ≠ l → ‖μ‖ < ‖l‖) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ μ, T.HasEigenvalue μ → μ ≠ l → ‖μ‖ < q * ‖l‖ := by
  classical
  have hl' : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hfin : {μ : ℂ | T.HasEigenvalue μ ∧ μ ≠ l}.Finite :=
    (finite_hasEigenvalue T).subset fun μ hμ ↦ hμ.1
  have h1 : ∀ᶠ q : ℝ in 𝓝[<] 1, ∀ μ ∈ {μ : ℂ | T.HasEigenvalue μ ∧ μ ≠ l}, ‖μ‖ < q * ‖l‖ :=
    (Set.Finite.eventually_all hfin).mpr fun μ hμ ↦ nhdsWithin_le_nhds <|
      (tendsto_id.mul_const ‖l‖).eventually (lt_mem_nhds (by simpa using h μ hμ.1 hμ.2))
  have h2 : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  obtain ⟨q, hq, hq0, hq1⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  exact ⟨q, hq0, hq1, fun μ h3 h4 ↦ hq μ ⟨h3, h4⟩⟩

/-- **The powers of a linear map with a simple dominant eigenvalue**: with the right and left
eigenvectors `v`, `u` normalized by `u(v) = 1`, `T^n = λ^n (|v⟩⟨u| + O(q^n))` for some `q < 1`, in
every coordinate. -/
theorem IsSimpleDominant.exists_asymptotics {T : Module.End ℂ V} {l : ℂ}
    (h : T.IsSimpleDominant l) :
    ∃ (v : V) (u : Module.Dual ℂ V) (q : ℝ), T v = l • v ∧ u ∘ₗ T = l • u ∧ u v = 1 ∧
      (∀ w, T w = l • w → ∃ a : ℂ, w = a • v) ∧ 0 < q ∧ q < 1 ∧
      ∀ f : Module.Dual ℂ (Module.End ℂ V), ∃ C : ℝ, ∀ n : ℕ,
        ‖f (T ^ n) - l ^ n * f (rankOne v u)‖ ≤ C * (q * ‖l‖) ^ n := by
  obtain ⟨v, u, hv, hu, huv, hsp⟩ := exists_eigenvectors h.finrank_eq
  obtain ⟨q, hq0, hq1, hq⟩ := exists_between_eigenvalues T h.ne_zero h.norm_lt
  have hl' : 0 < ‖l‖ := norm_pos_iff.mpr h.ne_zero
  refine ⟨v, u, q, hv, hu, huv, hsp, hq0, hq1, fun f ↦ ?_⟩
  let R := rankOne v u
  have hu' : ∀ w, u (T w) = l * u w := fun w ↦ LinearMap.congr_fun hu w
  have hRR : R * R = R := LinearMap.ext fun w ↦ by
    change u (u w • v) • v = u w • v
    rw [map_smul, huv, smul_eq_mul, mul_one]
  have hTR : T * R = l • R := LinearMap.ext fun w ↦ by
    change T (u w • v) = l • u w • v
    rw [map_smul, hv, smul_comm]
  have hRT : R * T = l • R := LinearMap.ext fun w ↦ by
    change u (T w) • v = l • u w • v
    rw [hu', mul_smul]
  let M := T - l • R
  have hMR : R * M = 0 := by rw [mul_sub, hRT, mul_smul_comm, hRR, sub_self]
  have hRM : M * R = 0 := by rw [sub_mul, hTR, smul_mul_assoc, hRR, sub_self]
  have hpow : ∀ n : ℕ, T ^ n - l ^ n • R = M ^ n - if n = 0 then R else 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hT : T = M + l • R := (sub_add_cancel T _).symm
      have h1 : T ^ (n + 1) - l ^ (n + 1) • R = (T ^ n - l ^ n • R) * T := by
        rw [sub_mul, smul_mul_assoc, hRT, smul_smul, pow_succ, pow_succ]
      rw [h1, ih, ite_eq_right n.succ_ne_zero, sub_zero]
      rcases n with - | n
      · rw [pow_zero, ite_eq_left rfl, sub_mul, one_mul, hRT, zero_add, pow_one]
      · rw [ite_eq_right n.succ_ne_zero, sub_zero, pow_succ _ (n + 1)]
        refine (congrArg (M ^ (n + 1) * ·) hT).trans ?_
        rw [mul_add, mul_smul_comm, pow_succ, mul_assoc _ M R, hRM, mul_zero, smul_zero, add_zero]
  have hM : ∀ μ, M.HasEigenvalue μ → ‖μ‖ < q * ‖l‖ := fun μ hμ ↦ by
    by_cases h0 : μ = 0
    · rw [h0, norm_zero]
      positivity
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have h1 : u w = 0 := by
      have h2 : R (M w) = 0 := LinearMap.congr_fun hMR w
      rw [hw.apply_eq_smul, map_smul] at h2
      have h3 : u w • v = 0 := (smul_eq_zero.mp h2).resolve_left h0
      have h4 := congrArg u h3
      rwa [map_smul, huv, map_zero, smul_eq_mul, mul_one] at h4
    have h2 : T w = μ • w := by
      rw [← hw.apply_eq_smul]
      change _ = T w - l • u w • v
      rw [h1, zero_smul, smul_zero, sub_zero]
    refine hq μ (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr h2, hw.2⟩) fun h3 ↦ ?_
    obtain ⟨a, ha⟩ := hsp w (h3 ▸ h2)
    rw [ha, map_smul, huv, smul_eq_mul, mul_one] at h1
    exact hw.2 (by rw [ha, h1, zero_smul])
  obtain ⟨C, hC⟩ := exists_norm_apply_pow_le M (by positivity : 0 < q * ‖l‖) hM f
  refine ⟨C + ‖f R‖, fun n ↦ ?_⟩
  have h1 : f (T ^ n) - l ^ n * f R = f (M ^ n) - if n = 0 then f R else 0 := by
    rw [← smul_eq_mul, ← map_smul, ← map_sub, hpow, map_sub]
    split_ifs <;> simp
  rw [h1, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hC n) ?_)
  split_ifs with h2
  · rw [h2, pow_zero, mul_one]
  · rw [norm_zero]
    positivity

end Module.End

/-! ### Sequences with a dominant exponential term -/

namespace ManyBody

/-- **A dominant exponential**: `a_n = l^n (c + O(q^n))` for some `q < 1`, with `l ≠ 0`. -/
def IsDominantExp (a : ℕ → ℂ) (l c : ℂ) : Prop :=
  l ≠ 0 ∧ ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n, ‖a n - l ^ n * c‖ ≤ C * (q * ‖l‖) ^ n

namespace IsDominantExp

variable {a b : ℕ → ℂ} {l l' c c' : ℂ}

theorem tendsto (h : IsDominantExp a l c) : Tendsto (fun n ↦ a n / l ^ n) atTop (𝓝 c) := by
  obtain ⟨hl, C, q, hq0, hq1, hC⟩ := h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (g := fun n ↦ C * q ^ n) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
  · have hl' : 0 < ‖l‖ ^ n := pow_pos (norm_pos_iff.mpr hl) n
    have h1 : a n / l ^ n - c = (a n - l ^ n * c) / l ^ n := by
      rw [sub_div, mul_div_cancel_left₀ _ (pow_ne_zero n hl)]
    rw [h1, norm_div, norm_pow, div_le_iff₀ hl', mul_assoc, ← mul_pow]
    exact hC n
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C

/-- The value at a shifted time. -/
theorem tendsto_add (h : IsDominantExp a l c) (m : ℕ) :
    Tendsto (fun n ↦ a (n + m) / l ^ n) atTop (𝓝 (c * l ^ m)) := by
  refine ((h.tendsto.comp (tendsto_add_atTop_nat m)).mul_const (l ^ m)).congr fun n ↦ ?_
  have hl := h.1
  rw [Function.comp_apply, pow_add]
  field_simp

/-- **A dominant exponential eventually does not vanish.** -/
theorem eventually_ne_zero (h : IsDominantExp a l c) (hc : c ≠ 0) : ∀ᶠ n in atTop, a n ≠ 0 :=
  (h.tendsto.eventually_ne hc).mono fun n hn h0 ↦ hn (by rw [h0, zero_div])

/-- **The rate of a dominant exponential**: `log |a_n| / n → log |l|`. -/
theorem tendsto_log_div (h : IsDominantExp a l c) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ Real.log ‖a n‖ / n) atTop (𝓝 (Real.log ‖l‖)) := by
  have h1 : Tendsto (fun n ↦ Real.log ‖a n / l ^ n‖) atTop (𝓝 (Real.log ‖c‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hc)).tendsto.comp h.tendsto.norm
  have h2 : Tendsto (fun n : ℕ ↦ Real.log ‖a n / l ^ n‖ / n + Real.log ‖l‖) atTop
      (𝓝 (0 + Real.log ‖l‖)) := (h1.div_atTop tendsto_natCast_atTop_atTop).add_const _
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [h.eventually_ne_zero hc, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  rw [norm_div, norm_pow, Real.log_div (norm_ne_zero_iff.mpr hn)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr h.1)), Real.log_pow]
  field_simp
  ring

/-- The rate of a dominant exponential does not exceed that of an exponential bound. -/
theorem norm_le (h : IsDominantExp a l c) (hc : c ≠ 0) {K r : ℝ} (hr : 0 < r)
    (ha : ∀ n, ‖a n‖ ≤ K * r ^ n) : ‖l‖ ≤ r := by
  by_contra hlt
  push Not at hlt
  have hl' : 0 < ‖l‖ := hr.trans hlt
  have h1 : Tendsto (fun n ↦ ‖a n / l ^ n‖) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n ↦ K * (r / ‖l‖) ^ n) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [norm_div, norm_pow, div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (ha n) (by positivity)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hl').mpr hlt)).const_mul K
  exact hc (norm_eq_zero.mp (tendsto_nhds_unique h.tendsto.norm h1))

/-- **Positivity**: if the terms of a dominant exponential are eventually nonnegative and its
coefficient does not vanish, then its rate and its coefficient are positive. -/
theorem pos (h : IsDominantExp a l c) (hc : c ≠ 0) (ha : ∀ᶠ n in atTop, 0 ≤ a n) :
    0 < l ∧ 0 < c := by
  have hl := h.1
  have h1 : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 (c * l ^ 1 / c)) := by
    refine ((h.tendsto_add 1).div h.tendsto hc).congr' (.of_forall fun n ↦ ?_)
    exact div_div_div_cancel_right₀ (pow_ne_zero n hl) _ _
  rw [pow_one, mul_div_cancel_left₀ _ hc] at h1
  have hl0 : 0 ≤ l := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [ha, (tendsto_add_atTop_nat 1).eventually ha] with n h2 h3
    rw [div_eq_mul_inv]
    exact mul_nonneg h3 (inv_nonneg.mpr h2)
  refine ⟨hl0.lt_of_ne hl.symm, lt_of_le_of_ne (ge_of_tendsto h.tendsto ?_) hc.symm⟩
  filter_upwards [ha] with n h2
  rw [div_eq_mul_inv]
  exact mul_nonneg h2 (inv_nonneg.mpr (pow_nonneg hl0 n))

end IsDominantExp

end ManyBody

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T : Module.End ℂ V}
  {l : ℂ} {v : V} {u : Module.Dual ℂ V}

/-- **The dominant part of the powers of a linear map**: `T v = λ v`, `u T = λ u`, `u(v) = 1`, and
`T^n = λ^n (|v⟩⟨u| + O(q^n))` for some `q < 1`, in every coordinate. -/
structure IsDominantPair (T : Module.End ℂ V) (l : ℂ) (v : V) (u : Module.Dual ℂ V) : Prop where
  /-- `v` is a right eigenvector. -/
  apply_eq : T v = l • v
  /-- `u` is a left eigenvector. -/
  comp_eq : u ∘ₗ T = l • u
  /-- The normalization of the two eigenvectors. -/
  apply_one : u v = 1
  /-- The coordinates of the powers. -/
  isDominantExp : ∀ f : Module.Dual ℂ (Module.End ℂ V),
    ManyBody.IsDominantExp (fun n ↦ f (T ^ n)) l (f (rankOne v u))

omit [FiniteDimensional ℂ V] in
/-- The right eigenvector is unique up to a factor. -/
theorem IsDominantPair.eq_smul (h : T.IsDominantPair l v u) {w : V} (hw : T w = l • w) :
    w = u w • v := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (fun φ ↦ ?_) |> sub_eq_zero.mp
  have h1 := (h.isDominantExp (φ ∘ₗ LinearMap.applyₗ w)).tendsto
  have h2 : ∀ n : ℕ, (T ^ n) w = l ^ n • w := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hw, smul_smul, pow_succ]
  have h3 : ∀ n : ℕ, (φ ∘ₗ LinearMap.applyₗ w) (T ^ n) / l ^ n = φ w := fun n ↦ by
    change φ ((T ^ n) w) / l ^ n = _
    rw [h2, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero n
      (h.isDominantExp (φ ∘ₗ LinearMap.applyₗ w)).1)]
  simp only [h3] at h1
  rw [map_sub, tendsto_nhds_unique tendsto_const_nhds h1]
  exact sub_self _

omit [FiniteDimensional ℂ V] in
/-- The left eigenvector is unique up to a factor. -/
theorem IsDominantPair.eq_smul_dual (h : T.IsDominantPair l v u) {w : Module.Dual ℂ V}
    (hw : w ∘ₗ T = l • w) : w = w v • u := by
  refine LinearMap.ext fun x ↦ ?_
  have h1 := (h.isDominantExp (w ∘ₗ LinearMap.applyₗ x)).tendsto
  have h2 : ∀ (n : ℕ) (y : V), w ((T ^ n) y) = l ^ n * w y := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro y
      rw [pow_succ, mul_apply_eq_comp, ih, show w (T y) = l * w y from LinearMap.congr_fun hw y,
        pow_succ, mul_assoc]
  have h3 : ∀ n : ℕ, (w ∘ₗ LinearMap.applyₗ x) (T ^ n) / l ^ n = w x := fun n ↦ by
    change w ((T ^ n) x) / l ^ n = _
    rw [h2, mul_div_cancel_left₀ _ (pow_ne_zero n (h.isDominantExp (w ∘ₗ LinearMap.applyₗ x)).1)]
  simp only [h3] at h1
  refine (tendsto_nhds_unique tendsto_const_nhds h1).trans ?_
  change w (u x • v) = w v * u x
  rw [map_smul, smul_eq_mul, mul_comm]

/-- **A simple dominant eigenvalue determines the dominant part of the powers.** -/
theorem IsSimpleDominant.exists_isDominantPair (h : T.IsSimpleDominant l) :
    ∃ (v : V) (u : Module.Dual ℂ V), T.IsDominantPair l v u := by
  obtain ⟨v, u, q, hv, hu, huv, -, hq0, hq1, hf⟩ := h.exists_asymptotics
  exact ⟨v, u, hv, hu, huv, fun f ↦ ⟨h.ne_zero, (hf f).choose, q, hq0, hq1, (hf f).choose_spec⟩⟩

/-- Every right eigenvector and every left eigenvector of a simple dominant eigenvalue, normalized
by `u(v) = 1`, give the dominant part of the powers. -/
theorem IsSimpleDominant.isDominantPair (h : T.IsSimpleDominant l) (hv : T v = l • v)
    (hu : u ∘ₗ T = l • u) (huv : u v = 1) : T.IsDominantPair l v u := by
  obtain ⟨v', u', h'⟩ := h.exists_isDominantPair
  refine ⟨hv, hu, huv, fun f ↦ ?_⟩
  have h1 := h'.eq_smul hv
  have h2 := h'.eq_smul_dual hu
  have h3 : rankOne v u = rankOne v' u' := by
    have h4 : u v' * u' v = 1 := by
      have h5 := huv
      rw [h2] at h5
      exact h5
    refine LinearMap.ext fun x ↦ ?_
    change u x • v = u' x • v'
    rw [h1, h2, smul_smul]
    congr 1
    change u v' * u' x * u' v = u' x
    rw [mul_right_comm, h4, one_mul]
  rw [h3]
  exact h'.isDominantExp f

end Module.End

end
