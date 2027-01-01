/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.HeightConcentration
import LGTLean.Reduction.PlanarSymmetry

/-!
# The tails of the heights from a gap on the invariant functions

Let `Ω` be an invariant ground state of a planar Hamiltonian with a gap `Δ` on the functions that
are invariant under a local symmetry (`LGT.LocalCutoff.IsPlanarSymmetry`). A function of the heights
times `Ω` is invariant, so the gap bounds the variance of the functions of the heights
(`LGT.LocalCutoff.IsPlanarSymmetry.hasHeightGap`), and **if the height of every link is at most `m₀`
with probability at least `3/4`, the heights have exponential tails**
(`LGT.LocalCutoff.exists_norm_cut_height_sq_le`). The rate is a function of `Δ` and of the bounds,
and may be small.

The theorems on the entropy need a given rate `p`. It is reached with the coarser height
`⌊f / (K + 1)⌋`: the terms raise it by at most one as well, the Hamiltonian is planar with other
bounds and the same power (`LGT.LocalCutoff.IsPlanarHamiltonian.coarsen`), the invariant functions
are the same (`LGT.LocalCutoff.IsPlanarSymmetry.invariantSubspace_coarsen`), and the rate is
multiplied by `K + 1`.

**Main result** (`LGT.LocalCutoff.exists_isPlanarGroundState_of_height_le`): the hypotheses
`LGT.LocalCutoff.IsPlanarGroundState` for the coarser height, from the gap on the invariant
functions and the bound of the heights with probability `3/4`.

**The bound of the heights with probability `3/4` is a hypothesis on `Ω`** and does not follow from
the gap on the invariant functions: a constant flux through the system can have a large energy.
It holds if the mean height or the mean energy of every link is bounded
(`LGT.LocalCutoff.norm_cut_height_sq_le_of_mean_energy`).

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open Filter Matrix ManyBody LGT.FluxTail
open scoped lp InnerProductSpace Topology ComplexConjugate

noncomputable section

namespace LGT

namespace LocalCutoff

section Gap

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {K : Submodule ℂ ℓ²(X, ℂ)}
  {Ω y : ℓ²(X, ℂ)} {E₀ Δ : ℝ}

/-- **The gap for functions that are not orthogonal to `Ω`**, if the restrictions of `Ω` to finite
sets that exhaust `X` lie in the subspace. -/
theorem _root_.LGT.FluxTail.IsGappedGroundStateOn.gap_sub (h : IsGappedGroundStateOn K d T Ω E₀ Δ)
    (hT : IsSelfAdjoint T) {B : ℕ → Set X} (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, cut (B M) Ω ∈ K) (hyK : y ∈ K)
    (hy : (Function.support y).Finite) :
    E₀ * ‖y‖ ^ 2 + Δ * (‖y‖ ^ 2 - ‖⟪Ω, y⟫_ℂ‖ ^ 2) ≤ energyForm d T y := by
  set α : ℂ := ⟪Ω, y⟫_ℂ with hα
  set ρ : ℓ²(X, ℂ) := (E₀ : ℂ) • Ω - T Ω with hρ
  have hρx (x) : ρ x = d x * Ω x := by
    have h1 := h.eigen x
    simp only [hρ, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -h1
  set w : ℕ → ℓ²(X, ℂ) := fun M ↦ cut (B M) Ω with hw
  have hlim : Tendsto w atTop (𝓝 Ω) := tendsto_cut_of_monotone hB hmono hex Ω
  set n : ℕ → ℝ := fun M ↦ ‖w M‖ ^ 2 with hn
  have hnw (M) : ⟪Ω, w M⟫_ℂ = n M := by
    have h1 : cut (B M) (w M) = w M := lp.ext <| funext fun x ↦ by
      by_cases hx : x ∈ B M
      · rw [cut_apply_of_mem hx]
      · rw [cut_apply_of_notMem hx, hw, cut_apply_of_notMem hx]
    have h2 : ⟪w M, w M⟫_ℂ = ⟪Ω, w M⟫_ℂ := (inner_cut_left _ _ _).trans (by rw [h1])
    rw [← h2, inner_self_eq_norm_sq_to_K, hn]
    norm_cast
  have hev : ∀ᶠ M in atTop, Function.support y ⊆ B M := by
    choose N hN using hex
    filter_upwards [eventually_ge_atTop (hy.toFinset.sup N)] with M hM x hx
    exact hmono ((Finset.le_sup (f := N) (hy.mem_toFinset.2 hx)).trans hM) (hN x)
  have key : ∀ᶠ M in atTop, (E₀ + Δ) * ‖(n M : ℂ) • y - α • w M‖ ^ 2 ≤
      n M ^ 2 * (∑' x, d x * ‖y x‖ ^ 2) - 2 * n M * (conj α * ⟪ρ, y⟫_ℂ).re +
        ‖α‖ ^ 2 * (⟪w M, ρ⟫_ℂ).re +
        (⟪(n M : ℂ) • y - α • w M, T ((n M : ℂ) • y - α • w M)⟫_ℂ).re := by
    filter_upwards [hev] with M hM
    refine (h.gap ((n M : ℂ) • y - α • w M) (K.sub_mem (K.smul_mem _ hyK) (K.smul_mem _ (hBK M)))
      ((hy.union (hB M)).subset fun x hx ↦ ?_) ?_).trans (le_of_eq ?_)
    · by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      refine hx ?_
      have h1 : y x = 0 := by simpa using hcon.1
      have h2 : w M x = 0 := cut_apply_of_notMem hcon.2 _
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, h1, h2, smul_zero,
        sub_zero]
    · rw [inner_sub_right, inner_smul_right, inner_smul_right, hnw, ← hα, mul_comm, sub_self]
    · congr 1
      have h1 := ((summable_diag hy d).hasSum).mul_left (n M ^ 2)
      have h2 := Complex.hasSum_re ((lp.hasSum_inner ρ y).mul_left (conj α))
      have h3 := Complex.hasSum_re (lp.hasSum_inner (w M) ρ)
      refine HasSum.tsum_eq (((h1.sub (h2.mul_left (2 * n M))).add
        (h3.mul_left (‖α‖ ^ 2))).congr_fun fun x ↦ ?_)
      have hx : ρ x = d x * w M x ∨ (y x = 0 ∧ w M x = 0) := by
        by_cases hx : x ∈ B M
        · exact .inl ((hρx x).trans (congrArg _ (cut_apply_of_mem hx _).symm))
        · exact .inr ⟨by_contra fun h0 ↦ hx (hM h0), cut_apply_of_notMem hx _⟩
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases hx with hx | ⟨hx1, hx2⟩
      · rw [hx]
        simp only [RCLike.inner_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      · simp [hx1, hx2]
  have hn1 : Tendsto n atTop (𝓝 1) := by
    have := (hlim.norm).pow 2
    rwa [h.norm_eq_one, one_pow] at this
  have hz : Tendsto (fun M ↦ (n M : ℂ) • y - α • w M) atTop (𝓝 (y - α • Ω)) := by
    have h1 : Tendsto (fun M ↦ (n M : ℂ) • y) atTop (𝓝 ((1 : ℝ) • y)) := by
      have := ((Complex.continuous_ofReal.tendsto 1).comp hn1).smul_const y
      simpa using this
    rw [one_smul] at h1
    exact h1.sub (hlim.const_smul α)
  have hfin := le_of_tendsto_of_tendsto ((hz.norm.pow 2).const_mul (E₀ + Δ))
    ((((hn1.pow 2).mul_const _).sub ((hn1.const_mul 2).mul_const _)).add
      ((Complex.continuous_re.tendsto _).comp (hlim.inner tendsto_const_nhds)
        |>.const_mul (‖α‖ ^ 2)) |>.add
      ((Complex.continuous_re.tendsto _).comp (hz.inner ((T.continuous.tendsto _).comp hz)))) key
  have hsymm (a b : ℓ²(X, ℂ)) : ⟪T a, b⟫_ℂ = ⟪a, T b⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT) a b
  have hΩΩ : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; norm_num
  have hyΩ : ⟪y, Ω⟫_ℂ = conj α := (inner_conj_symm _ _).symm
  have e1 : ‖y - α • Ω‖ ^ 2 = ‖y‖ ^ 2 - ‖α‖ ^ 2 := by
    have h1 : ((‖y - α • Ω‖ ^ 2 : ℝ) : ℂ) = ((‖y‖ ^ 2 - ‖α‖ ^ 2 : ℝ) : ℂ) := by
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (y - α • Ω)
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hΩΩ, hyΩ,
        ← hα, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y] at h2
      push_cast
      rw [← Complex.conj_mul' α]
      simp only [Complex.coe_algebraMap] at h2
      linear_combination -h2
    exact_mod_cast h1
  have e2 : (⟪Ω, ρ⟫_ℂ).re = E₀ - (⟪Ω, T Ω⟫_ℂ).re := by
    rw [hρ, inner_sub_right, inner_smul_right, hΩΩ]; simp
  have e3 : (conj α * ⟪ρ, y⟫_ℂ).re = E₀ * ‖α‖ ^ 2 - (conj α * ⟪Ω, T y⟫_ℂ).re := by
    rw [hρ, inner_sub_left, inner_smul_left, ← hα, hsymm, Complex.conj_ofReal, mul_sub,
      Complex.sub_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have e4 : (⟪y - α • Ω, T (y - α • Ω)⟫_ℂ).re = (⟪y, T y⟫_ℂ).re -
      2 * (conj α * ⟪Ω, T y⟫_ℂ).re + ‖α‖ ^ 2 * (⟪Ω, T Ω⟫_ℂ).re := by
    have h1 : ⟪y, T Ω⟫_ℂ = conj ⟪Ω, T y⟫_ℂ := by rw [inner_conj_symm, hsymm]
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, h1, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re]
    ring
  rw [e1, e2, e3, e4] at hfin
  rw [energyForm]
  linarith

end Gap

variable {𝔼 κ P W : Type*}

theorem states_div (f : κ → ℕ) (K M : ℕ) :
    states (fun l ↦ f l / (K + 1)) M = states f ((K + 1) * M + K) := by
  have h1 : {l | f l / (K + 1) ≤ M} = {l | f l ≤ (K + 1) * M + K} := by
    ext l
    simp only [Set.mem_ofPred_eq]
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul K.succ_pos, ← Nat.lt_succ_iff]
    constructor <;> intro h <;> simp only [Nat.succ_eq_add_one] at h ⊢ <;> nlinarith
  unfold states
  have h2 : {l | f l / (K + 1) ≤ M}.Finite ↔ {l | f l ≤ (K + 1) * M + K}.Finite := by rw [h1]
  by_cases h : {l | f l ≤ (K + 1) * M + K}.Finite
  · rw [dite_eq_left h, dite_eq_left (h2.2 h)]
    exact Set.Finite.toFinset_inj.2 h1
  · rw [dite_eq_right h, dite_eq_right (mt h2.1 h)]

/-- **The bounds of the Hamiltonian for the height `⌊f / (K + 1)⌋`.** The power is the same. -/
def PlanarBounds.coarsen (D : PlanarBounds) (K : ℕ) : PlanarBounds where
  b := D.b
  R := D.R
  n := D.n
  τ := D.τ
  growth j := ⨅ r : Fin (K + 1), D.growth ((K + 1) * j + r)
  c := D.c * (K + 1) ^ D.a
  a := D.a
  β := D.β
  Z := D.Z
  tendsto_growth := by
    refine tendsto_atTop.2 fun x ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 D.tendsto_growth x)
    filter_upwards [eventually_ge_atTop N] with j hj
    exact le_ciInf fun r ↦ hN _ (by nlinarith [Nat.zero_le (r : ℕ), Nat.zero_le (K * j)])
  τ_nonneg := D.τ_nonneg
  c_nonneg := mul_nonneg D.c_nonneg (by positivity)
  β_nonneg := D.β_nonneg

variable [Fintype 𝔼] [DecidableEq 𝔼] {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
  {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ}

/-- **A planar Hamiltonian is planar for the coarser height.** -/
theorem IsPlanarHamiltonian.coarsen [Fintype P] (h : IsPlanarHamiltonian D pos T S f u o) (K : ℕ) :
    IsPlanarHamiltonian (D.coarsen K) pos T S (fun l ↦ f l / (K + 1)) u o where
  mem := h.mem
  isSelfAdjoint := h.isSelfAdjoint
  norm_le := h.norm_le
  card_le := h.card_le
  raises p e N ψ := by
    have h1 : {k : 𝔼 → κ | f (k e) / (K + 1) < N} = {k | f (k e) < (K + 1) * N} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      rw [Nat.div_lt_iff_lt_mul K.succ_pos, mul_comm]
    have h2 : {k : 𝔼 → κ | N < f (k e) / (K + 1)} =
        {k | N < f (k e) / (K + 1)} ∩ {k | (K + 1) * N < f (k e)} := by
      refine (Set.inter_eq_left.2 ?_).symm
      intro k (hk : N < f (k e) / (K + 1))
      have h3 := (Nat.le_div_iff_mul_le K.succ_pos).1 (Nat.succ_le_of_lt hk)
      change (K + 1) * N < f (k e)
      simp only [Nat.succ_eq_add_one] at h3
      nlinarith
    rw [h1, h2, ← cut_cut, h.raises, map_zero]
  card_pos_le := h.card_pos_le
  edist_le := h.edist_le
  energy_nonneg := h.energy_nonneg
  energy_vacuum := h.energy_vacuum
  growth_le e l := by
    refine le_trans ?_ (h.growth_le e l)
    refine (ciInf_le (Set.finite_range _).bddBelow
      ⟨f l % (K + 1), Nat.mod_lt _ K.succ_pos⟩).trans (le_of_eq ?_)
    rw [Nat.div_add_mod]
  energy_le e l := by
    refine (h.energy_le e l).trans ?_
    change D.c * (1 + (f l : ℝ)) ^ D.a ≤
      D.c * (K + 1) ^ D.a * (1 + ((f l / (K + 1) : ℕ) : ℝ)) ^ D.a
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) D.c_nonneg
    have h1 : f l + 1 ≤ (K + 1) * (1 + f l / (K + 1)) := by
      have := Nat.lt_div_mul_add (a := f l) K.succ_pos
      simp only [Nat.succ_eq_add_one] at this
      nlinarith
    rw [add_comm]
    exact_mod_cast h1
  sum_exp_le := h.sum_exp_le

variable [DecidableEq κ] [Fintype W] {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼}

/-- The local symmetry for the coarser height. -/
theorem IsPlanarSymmetry.coarsen (hU : IsPlanarSymmetry D pos T f u 𝒰 Sg) (K : ℕ) :
    IsPlanarSymmetry (D.coarsen K) pos T (fun l ↦ f l / (K + 1)) u 𝒰 Sg where
  eq_of_ne_zero w m hm e l l' h := by
    have h1 := hU.eq_of_ne_zero w m hm e l l' h
    exact ⟨by simp only [h1.1], h1.2⟩
  unitary w m hm e M := by
    rw [states_div]
    exact hU.unitary w m hm e _
  star_mem := hU.star_mem
  eq_one := hU.eq_one
  commute w w' hw m hm m' hm' M := by
    have h2 (s : 𝔼 → Finset κ) (hs : s = fun e ↦ states f ((K + 1) * M e + K)) :
        Commute (piKronecker fun e ↦ restrictMatrix (m e) (s e))
          (piKronecker fun e ↦ restrictMatrix (m' e) (s e)) := by
      subst hs
      exact hU.commute w w' hw m hm m' hm' _
    exact h2 _ (funext fun e ↦ states_div f K (M e))
  commute_term w m hm p M := by
    have h1 : (fun e ↦ states (fun l ↦ f l / (K + 1)) (M e)) =
        fun e ↦ states f ((K + 1) * M e + K) := funext fun e ↦ states_div f K (M e)
    have h2 (s : 𝔼 → Finset κ) (hs : s = fun e ↦ states f ((K + 1) * M e + K)) :
        Commute (piKronecker fun e ↦ restrictMatrix (m e) (s e))
          (compressMatrix (boxConfig s) (T p)) := by
      subst hs
      exact hU.commute_term w m hm p _
    exact h2 _ h1
  nonempty := hU.nonempty
  edist_le := hU.edist_le
  card_le := hU.card_le

variable [Fintype P] [Nonempty 𝔼]

/-- **The invariant functions do not depend on the scale of the height.** -/
theorem IsPlanarSymmetry.invariantSubspace_coarsen (hU : IsPlanarSymmetry D pos T f u 𝒰 Sg)
    (h : IsPlanarHamiltonian D pos T S f u o) (K : ℕ) :
    invariantSubspace (fun l ↦ f l / (K + 1)) 𝒰 = invariantSubspace f 𝒰 := by
  refine SetLike.ext fun ψ ↦ forall_congr' fun w ↦ forall₂_congr fun m hm ↦ forall_congr' fun x ↦ ?_
  rw [Finset.sum_subset (s₁ := Fintype.piFinset fun e ↦ states f (f (x e)))]
  · intro y hy
    rw [Fintype.mem_piFinset] at hy ⊢
    exact fun e ↦ (h.coarsen K).mem_states.2 (Nat.div_le_div_right (h.mem_states.1 (hy e)))
  · intro y _ hy
    by_contra hne
    refine hy (Fintype.mem_piFinset.2 fun e ↦ h.mem_states.2 ?_)
    have h2 : m e (x e) (y e) ≠ 0 := fun h0 ↦
      hne (by rw [Finset.prod_eq_zero (Finset.mem_univ e) h0, zero_mul])
    exact (hU.eq_of_ne_zero w m hm e _ _ h2).1.symm.le

omit [Nonempty 𝔼] [Fintype P] in
/-- A function of the heights times an invariant function is invariant. -/
theorem IsPlanarSymmetry.mem_invariantSubspace_of_height (hU : IsPlanarSymmetry D pos T f u 𝒰 Sg)
    {ψ y : ConfigL2 𝔼 κ} (hψ : ψ ∈ invariantSubspace f 𝒰) (F : (𝔼 → ℕ) → ℝ)
    (hy : ∀ k, y k = F (fun e ↦ f (k e)) * ψ k) : y ∈ invariantSubspace f 𝒰 := fun w m hm x ↦ by
  rw [hy x, ← hψ w m hm x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h0 : ∏ e, m e (x e) (z e) = 0
  · rw [h0, zero_mul, zero_mul, mul_zero]
  · have h1 : (fun e ↦ f (z e)) = fun e ↦ f (x e) := funext fun e ↦
      (hU.eq_of_ne_zero w m hm e _ _ (Finset.prod_ne_zero_iff.1 h0 e (Finset.mem_univ e))).1.symm
    rw [hy z, h1]
    ring

omit [Nonempty 𝔼] in
/-- **The gap on the invariant functions is a gap on the functions of the heights times `Ω`.** -/
theorem IsPlanarSymmetry.hasHeightGap (hU : IsPlanarSymmetry D pos T f u 𝒰 Sg)
    (h : IsPlanarHamiltonian D pos T S f u o) {Ω : ConfigL2 𝔼 κ} {E₀ Δ : ℝ}
    (hΩ : IsGappedGroundStateOn (invariantSubspace f 𝒰) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)
      Ω E₀ Δ) :
    HasHeightGap f (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ := by
  classical
  intro F y hy hF
  have hT : IsSelfAdjoint (∑ p, T p) :=
    isSelfAdjoint_sum (R := ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) _ fun p _ ↦ h.isSelfAdjoint p
  refine hΩ.gap_sub hT (B := fun M ↦ {k | ∀ e, f (k e) ≤ M}) (fun M ↦ ?_)
    (fun M M' hM k hk e ↦ (hk e).trans hM) (fun k ↦ ⟨∑ e, f (k e), fun e ↦
      Finset.single_le_sum (f := fun e ↦ f (k e)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)⟩)
    (fun M ↦ ?_) (hU.mem_invariantSubspace_of_height hΩ.mem F hF) hy
  · refine Set.Finite.pi' (t := fun _ : 𝔼 ↦ {l | f l ≤ M}) fun e ↦ ?_
    have : Nonempty 𝔼 := ⟨e⟩
    exact h.finite_height_le M
  · refine hU.mem_invariantSubspace_of_height hΩ.mem
      (fun g ↦ if ∀ e, g e ≤ M then 1 else 0) fun k ↦ ?_
    by_cases hk : ∀ e, f (k e) ≤ M
    · rw [cut_apply_of_mem hk, ite_eq_left hk]; simp
    · rw [cut_apply_of_notMem hk, ite_eq_right hk]; simp

/-- **The hypotheses on the ground state, from the gap on the invariant functions and a bound of the
heights with probability `3/4`.** For all bounds `D`, every gap `Δ > 0`, every `m₀` and every rate
`p` there are `K` and `m` with the following property. Let `Ω` be an invariant ground state of a
planar Hamiltonian with the bounds `D`, with the gap `Δ` on the functions that are invariant under a
local symmetry, and let the height of every link be larger than `m₀` with probability at most `1/4`.
Then the heights `⌊f / (K + 1)⌋` have tails with the rate `p` above `m`. -/
theorem exists_isPlanarGroundState_of_height_le (D : PlanarBounds) {Δ : ℝ} (hΔ : 0 < Δ)
    (m₀ p : ℕ) :
    ∃ K m : ℕ, ∀ {𝔼 κ P W : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
      [Fintype W] {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)}
      {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ} [Nonempty 𝔼],
      IsPlanarHamiltonian D pos T S f u o → IsPlanarSymmetry D pos T f u 𝒰 Sg →
      IsGappedGroundStateOn (invariantSubspace f 𝒰) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      (∀ e, ‖cut {k : 𝔼 → κ | m₀ < f (k e)} Ω‖ ^ 2 ≤ 1 / 4) →
      IsPlanarGroundState (D.coarsen K) pos T (fun l ↦ f l / (K + 1)) u 𝒰 Sg p m Ω E₀ Δ := by
  obtain ⟨t, ht, H⟩ := exists_norm_cut_height_sq_le D.τ_nonneg D.n hΔ
  obtain ⟨K, hK⟩ := exists_nat_ge ((2 * p + 2) / t)
  obtain ⟨m, hm⟩ := exists_nat_ge ((t * m₀ + 3) / 2)
  refine ⟨K, m, fun {𝔼 κ P W} _ _ _ _ _ {Λ pos T S f u o 𝒰 Sg Ω E₀} _ h hU hΩ h0 ↦
    ⟨hU.coarsen K, ?_, fun e M hM ↦ ?_⟩⟩
  · rw [hU.invariantSubspace_coarsen h K]
    exact hΩ
  · have h1 := H h.toIsLocalInteraction (h.finite_height_le ·) hΩ.norm_eq_one hΩ.eigen
      (hU.hasHeightGap h hΩ) e m₀ (h0 e) ((K + 1) * M)
    have h2 : ‖cut {k : 𝔼 → κ | M < f (k e) / (K + 1)} Ω‖ ≤
        ‖cut {k : 𝔼 → κ | (K + 1) * M < f (k e)} Ω‖ := by
      refine norm_cut_le_of_subset ?_ Ω
      intro k (hk : M < f (k e) / (K + 1))
      have h3 := (Nat.le_div_iff_mul_le K.succ_pos).1 (Nat.succ_le_of_lt hk)
      change (K + 1) * M < f (k e)
      simp only [Nat.succ_eq_add_one] at h3
      nlinarith
    refine h2.trans (le_of_sq_le_sq (h1.trans ?_) (Real.exp_pos _).le)
    have h4 : (16 : ℝ) ≤ Real.exp 3 := by
      have := Real.exp_one_gt_d9
      have h5 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h5]
      calc (16 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) this.le 3
    rw [← Real.exp_natCast_mul]
    calc 16 * Real.exp (-(t * (((K + 1) * M : ℕ) - m₀)))
        ≤ Real.exp 3 * Real.exp (-(t * (((K + 1) * M : ℕ) - m₀))) := by gcongr
      _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h6 : (2 * p + 2 : ℝ) ≤ t * K := by rw [mul_comm t]; exact (div_le_iff₀ ht).1 hK
        have h7 : (m : ℝ) ≤ M := by exact_mod_cast hM
        have h8 := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) M)
        have h9 := mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) M)
        push_cast
        nlinarith

end LocalCutoff

end LGT

end
