/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PlanarInitial
import LGTLean.States.PlanarScan

/-!
# The area law from a gap for planar Hamiltonians with infinitely many states of a link

Let `H = Σ_e u_e(k_e) + Σ_p T_p` on `ℓ²(𝔼 → κ)` be a planar Hamiltonian
(`LGT.LocalCutoff.IsPlanarHamiltonian`): the links `e ∈ 𝔼` have positions in a finite region `Λ` of
the plane, the set `κ` of states of a link is any set, the terms `T_p` are bounded, act on links
near each other and change the height of a link by at most one, and the energy `u_e` grows with the
height, at most like a power, with a partition function that is finite at one temperature. Let `Λ`
be connected, and let `Ω` be a normalized ground state with a gap `Δ` on all states.

**Then the entropy of `Ω` on the links with positions in `A` is at most `C |∂A|` for every set `A`
of sites**, with a constant `C` that depends on the bounds of the Hamiltonian and on `Δ` only, not
on `Λ` or `A`, and without a cutoff. There are two statements.

* `LGT.LocalCutoff.exists_configEntropy_le_of_initial`: under the hypothesis that the entropy of `Ω`
  on rectangles of side `r` far from the boundary of `A` is at most `C₀ r^(1 + e₀)`, `e₀ < 1`.
* `LGT.LocalCutoff.exists_configEntropy_le`: if every term is a sum of at most `N` products of
  contractions of the links with coefficients of at most `J` (`ManyBody.HasSiteProducts`). **The
  number of products enters through this initial bound only.**

**The gap is a hypothesis.** For no Hamiltonian is a gap proved here. The theorems are about two
space dimensions and the Hamiltonian on a lattice, not about a continuum limit. They mention no
gauge theory; the entropy is that of a set of links, in the tensor product of the spaces of all
links.

*Proof.* The two bounds of the scan (`LGTLean.States.PlanarScan`) and the amplification
(`LGTLean.States.PlanarAmplification`) hold for the normalized restriction of `Ω` to every large
box, and `LGT.AreaLawInterface.exists_regionEntropy_le_of_scan` applies to it. The entropy of `Ω`
is the limit of these entropies.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, as formalized
  in TNLean. The manuscript was not consulted for this file. Its theorem is for spins with a fixed
  number of states and terms of bounded norm; the present Hamiltonians have neither.
-/

open Filter ManyBody Matrix LGT.FluxTail LGT.BoxEntropy LGT.AreaLawInterface
open TNLean.PEPS TNLean.PEPS.AreaLaw
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace LocalCutoff

/-! ### Terms that act on no link -/

/-- A multiple of the identity in the bounded operator is a shift of the energy. -/
theorem _root_.LGT.FluxTail.IsGappedGroundState.sub_smul_one {X : Type*} {d : X → ℝ}
    {T T' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ r : ℝ}
    (hT : T = T' + (r : ℂ) • 1) (h : FluxTail.IsGappedGroundState d T Ω E₀ Δ) :
    FluxTail.IsGappedGroundState d T' Ω (E₀ - r) Δ where
  norm_eq_one := h.norm_eq_one
  eigen x := by
    have h1 := h.eigen x
    rw [hT] at h1
    change (d x : ℂ) * Ω x + (T' Ω x + (r : ℂ) * Ω x) = _ at h1
    push_cast
    linear_combination h1
  gap y hy hy0 := by
    have h1 := h.gap y hy hy0
    have h2 : (⟪y, T y⟫_ℂ).re = (⟪y, T' y⟫_ℂ).re + r * ‖y‖ ^ 2 := by
      rw [hT]
      change (⟪y, T' y + (r : ℂ) • y⟫_ℂ).re = _
      rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.add_re]
      congr 1
      norm_cast
      rw [Complex.re_ofReal_mul]
      norm_cast
    rw [h2] at h1
    linarith

/-- An operator that acts on no site is a multiple of the identity. -/
theorem exists_eq_smul_one_of_mem_region_empty {𝔼 κ : Type*} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ (configNet 𝔼 κ).region ∅) (hsa : IsSelfAdjoint O) : ∃ r : ℝ, O = (r : ℂ) • 1 := by
  rw [mem_configNet_region_iff] at hO
  rcases isEmpty_or_nonempty (𝔼 → κ) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, ext_ketL2 fun a ↦ hX.elim a⟩
  have h1 : O = (O (ketL2 x₀) x₀) • 1 := ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ by
    change O (ketL2 y) x = O (ketL2 x₀) x₀ * ketL2 y x
    classical
    rw [ketL2_apply]
    split_ifs with hxy
    · subst hxy
      rw [mul_one]
      exact hO.2 _ _ _ _ (by simp) (by simp) (by simp) (by simp)
    · rw [mul_zero]
      obtain ⟨e, he⟩ := Function.ne_iff.1 hxy
      exact hO.1 _ _ ⟨e, by simp, he⟩)
  refine ⟨(O (ketL2 x₀) x₀).re, ?_⟩
  have h2 : ((O (ketL2 x₀) x₀).re : ℂ) = O (ketL2 x₀) x₀ := by
    rw [← Complex.conj_eq_iff_re, ← inner_ketL2, inner_conj_symm]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsa) _ _
  rw [h2]
  exact h1

/-- **Terms that act on no link may be left out**, and the others may be numbered. -/
theorem exists_nonempty_terms {D : PlanarBounds} {Δ : ℝ} {𝔼 κ P : Type*} [Fintype 𝔼]
    [DecidableEq 𝔼] [Fintype P] {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
    {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ}
    {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ} (h : IsPlanarHamiltonian D pos T S f u o)
    (hΩ : FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ) :
    ∃ (m : ℕ) (g : Fin m → P) (E₁ : ℝ), (∀ i, (S (g i)).Nonempty) ∧
      IsPlanarHamiltonian D pos (T ∘ g) (S ∘ g) f u o ∧
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ i, (T ∘ g) i) Ω E₁ Δ := by
  classical
  let e := (Fintype.equivFin {p // (S p).Nonempty}).symm
  let g : Fin (Fintype.card {p // (S p).Nonempty}) → P := fun i ↦ (e i).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  have hr : ∀ p, ∃ r : ℝ, ¬(S p).Nonempty → T p = (r : ℂ) • 1 := fun p ↦ by
    by_cases hp : (S p).Nonempty
    · exact ⟨0, fun h ↦ (h hp).elim⟩
    · have h1 := h.mem p
      rw [Finset.not_nonempty_iff_eq_empty.1 hp] at h1
      obtain ⟨r, hr⟩ := exists_eq_smul_one_of_mem_region_empty h1 (h.isSelfAdjoint p)
      exact ⟨r, fun _ ↦ hr⟩
  choose r hr using hr
  have hsum : ∑ p, T p = ∑ i, (T ∘ g) i + ((∑ p with ¬(S p).Nonempty, r p : ℝ) : ℂ) • 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun p ↦ (S p).Nonempty]
    refine congrArg₂ _ ?_ ?_
    · refine Eq.trans ?_ (e.sum_comp fun p : {p // (S p).Nonempty} ↦ T p).symm
      exact Finset.sum_subtype _ (by simp) T
    · rw [Finset.sum_congr rfl fun p hp ↦ hr p (Finset.mem_filter.1 hp).2, ← Finset.sum_smul,
        Complex.ofReal_sum]
  refine ⟨_, g, E₀ - ∑ p with ¬(S p).Nonempty, r p, fun i ↦ (e i).property, ?_,
    hΩ.sub_smul_one hsum⟩
  exact
    { mem := fun i ↦ h.mem _
      isSelfAdjoint := fun i ↦ h.isSelfAdjoint _
      norm_le := fun i ↦ h.norm_le _
      card_le := fun e ↦ (Finset.card_le_card_of_injOn g (fun i hi ↦ by
        simpa using hi) hg.injOn).trans (h.card_le e)
      raises := fun i ↦ h.raises _
      card_pos_le := h.card_pos_le
      edist_le := fun i ↦ h.edist_le _
      energy_nonneg := h.energy_nonneg
      energy_vacuum := h.energy_vacuum
      growth_le := h.growth_le
      energy_le := h.energy_le
      sum_exp_le := h.sum_exp_le }

/-! ### The weight outside a box -/

/-- **Boxes with a small weight outside**, uniformly in the region: there is `n₀`, which depends on
the bounds and on `Δ`, such that for `n ≥ n₀` the weight of `Ω` outside every box that contains the
heights `⌈log (n + d(e, c))⌉` is at most `1/4`. -/
theorem exists_norm_cut_compl_boxConfig_le (D : PlanarBounds) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
      {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      Nonempty 𝔼 → IsPlanarHamiltonian D pos T S f u o →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      ∀ (c : ℤ × ℤ) (s : 𝔼 → Finset κ), (∀ e, states f (posHeight pos n c e) ⊆ s e) →
        ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ 1 / 2 := by
  classical
  obtain ⟨n₀, H⟩ := exists_isGapped_boxMatrix_posHeight D hΔ 1
  refine ⟨max n₀ 2, fun n hn 𝔼 κ P _ _ _ Λ pos T S f u o Ω E₀ hne h hΩ c s hs ↦ ?_⟩
  obtain ⟨E, Φ, -, -, -, hd⟩ := H n ((le_max_left _ _).trans hn) hne h hΩ c
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  refine ((norm_cut_le_of_subset (Set.compl_subset_compl.2 (range_boxConfig_mono hs)) Ω).trans
    ((norm_cut_compl_le_norm_sub Ω Φ).trans hd)).trans ?_
  rw [pow_one, one_div]
  exact inv_anti₀ two_pos hn2

/-! ### The area law -/

/-- **The area law for planar Hamiltonians without a cutoff, from a gap and an initial bound.** For
all bounds `D`, every gap `Δ > 0`, all `C₀`, `e₀ ∈ (0, 1)` and `D₀` there is `C ≥ 0` with the
following property. Let `Ω` be a normalized ground state with a gap `Δ` on all states of a planar
Hamiltonian with the bounds `D`, on links with positions in any finite connected region `Λ`. Let the
entropy of `Ω` on the links with positions in `A ∩ Q` be at most `C₀ r^(1 + e₀)`, for all sets `A`
of sites and all rectangles `Q` of side `r` at a distance of more than `D₀ r` from the boundary of
`A`. Then for every set `A` of sites the entropy of `Ω` on the links with positions in `A` is at
most `C |∂A|`, with `|∂A|` the number of edges between `A` and its complement in `Λ`.

`C` does not depend on `Λ`, on the Hamiltonian, on `Ω` or on `A`. **The gap `Δ` and the initial
bound are hypotheses.** -/
theorem exists_configEntropy_le_of_initial (D : PlanarBounds) {Δ : ℝ} (hΔ : 0 < Δ) {C₀ e₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (h0 : 0 < e₀) (h1 : e₀ < 1) {D₀ : ℕ} (hD₀ : 1 ≤ D₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
      {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      (planeDomainGraph Λ).Preconnected → IsPlanarHamiltonian D pos T S f u o →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      (∀ (A : Finset ↥Λ) (Q : IntRect), IsSafe Λ A D₀ Q →
        configEntropy Ω (sitesOver pos (rectRegion A Q)) ≤
          ENNReal.ofReal (C₀ * (Q.size : ℝ) ^ (1 + e₀))) →
      ∀ A : Finset ↥Λ, configEntropy Ω (sitesOver pos A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ) A).card) := by
  classical
  obtain ⟨-, -, hℓ, hℓ1, -⟩ := Scan.BootstrapParameters.parameter_bounds h0 h1
  obtain ⟨N₁, H₁⟩ := exists_roughScanBound D hΔ h0 h1
  obtain ⟨N₂, H₂⟩ := exists_sharpScanBound D hΔ
  choose N₃ H₃ using exists_amplification D hΔ
  obtain ⟨n₀, hn₀⟩ := exists_norm_cut_compl_boxConfig_le D hΔ
  have h4C : 0 ≤ 4 * C₀ := by positivity
  obtain ⟨C, hC, H⟩ := AreaLawInterface.exists_regionEntropy_le_of_scan h4C h4C h0 h1 hℓ hℓ1
    (sub_pos.2 hℓ1) (sub_lt_self 1 hℓ) (by norm_num : (0 : ℝ) ≤ 77) hD₀ N₁ (fun _ ↦ 2) N₂
    (fun _ ↦ 1) N₃
  refine ⟨C, hC, fun {𝔼 κ P} _ _ _ {Λ pos T S f u o Ω E₀} hΛ h hΩ hinit A ↦ ?_⟩
  have hΩ1 := hΩ.norm_eq_one
  rcases isEmpty_or_nonempty 𝔼 with hE | hne
  · rw [Finset.eq_empty_of_isEmpty (sitesOver pos A), configEntropy_empty hΩ1]
    exact zero_le
  obtain ⟨m, g, E₁, hS, h', hΩ'⟩ := exists_nonempty_terms h hΩ
  refine configEntropy_le_of_eventually hΩ1 ?_
  filter_upwards [eventually_ge_atTop fun e ↦ states f (posHeight pos n₀ (0, 0) e),
    eventually_ge_atTop fun _ ↦ states f (sufficientHeight Λ)] with s hs hs'
  have hcut := hn₀ n₀ le_rfl hne h' hΩ' (0, 0) s hs
  have hunit : ‖groupVector pos (boxState Ω s)‖ = 1 :=
    (norm_groupVector _).trans (norm_boxState hΩ1 hcut)
  have hbox (A : Finset ↥Λ) : SafeBoxBound (groupVector pos (boxState Ω s)) A D₀ e₀ (4 * C₀) :=
    fun Q hQ ↦ by
      rw [regionEntropy_groupVector, mul_assoc]
      exact regionEntropy_boxState_le hΩ1 hcut (by positivity) (hinit A Q hQ)
  have hsite (x : ↥Λ) : regionEntropy (groupVector pos (boxState Ω s)) {x} ≤ 4 * C₀ := by
    let Q : IntRect := ⟨x.val.1, x.val.1, x.val.2, x.val.2, le_rfl, le_rfl⟩
    have hx : rectRegion Finset.univ Q = {x} := by
      ext v
      simp only [mem_rectRegion, Finset.mem_univ, true_and, IntRect.mem_toFinset,
        Finset.mem_singleton, Q]
      constructor
      · rintro h
        exact Subtype.ext (Prod.ext (by omega) (by omega))
      · rintro rfl
        omega
    have h2 := hbox Finset.univ Q fun e he ↦ by simp [edgeBoundary] at he
    have hs : Q.size = 1 := by simp [IntRect.size, Q]
    rwa [hx, hs, Nat.cast_one, Real.one_rpow, mul_one] at h2
  rw [← regionEntropy_groupVector]
  exact H Λ hΛ _ _ hunit hsite A (hbox A) (H₁ hne hΛ hS h' hΩ' s hs' hcut A)
    (H₂ hne hΛ hS h' hΩ' s hs' hcut A) fun C₁ ↦ H₃ C₁ hne hΛ hS h' hΩ' s hs' hcut A

/-- **The area law for planar Hamiltonians without a cutoff, from a gap.** For all bounds `D`, every
`J`, `N` and every gap `Δ > 0` there is `C ≥ 0` with the following property. Let `Ω` be a normalized
ground state with a gap `Δ` on all states of a planar Hamiltonian with the bounds `D`, on links with
positions in any finite connected region `Λ` of the plane, with any set of states of a link. Let
every term be a sum of at most `N` products of contractions of the links with coefficients of at
most `J`. Then for every set `A` of sites the entropy of `Ω` on the links with positions in `A` is
at most `C |∂A|`, with `|∂A|` the number of edges between `A` and its complement in `Λ`.

`C` does not depend on `Λ`, on the Hamiltonian, on `Ω` or on `A`. **The gap `Δ` is a hypothesis.**
The number `N` and `J` are used for the initial bound `C₀ r^(1 + e₀)` only
(`LGT.LocalCutoff.exists_configEntropy_le_rpow`); see
`LGT.LocalCutoff.exists_configEntropy_le_of_initial` for the theorem with this bound as a
hypothesis. -/
theorem exists_configEntropy_le (D : PlanarBounds) (J : ℝ) (N : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
      {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      (planeDomainGraph Λ).Preconnected → IsPlanarHamiltonian D pos T S f u o →
      (∀ p, HasSiteProducts (S p) (T p) J N) →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      ∀ A : Finset ↥Λ, configEntropy Ω (sitesOver pos A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ) A).card) := by
  obtain ⟨C₀, e₀, hC₀, h0, h1, H₀⟩ := exists_configEntropy_le_rpow D J N hΔ
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le_of_initial D hΔ hC₀ h0 h1
    (by omega : 1 ≤ 2 * D.R + 11)
  refine ⟨C, hC, fun {𝔼 κ P} _ _ _ {Λ pos T S f u o Ω E₀} hΛ h hprod hΩ A ↦ ?_⟩
  refine H hΛ h hΩ (fun A Q hQ ↦ ?_) A
  rcases isEmpty_or_nonempty 𝔼 with hE | hne
  · rw [Finset.eq_empty_of_isEmpty (sitesOver pos _), configEntropy_empty hΩ.norm_eq_one]
    exact zero_le
  obtain ⟨m, g, E₁, hS, h', hΩ'⟩ := exists_nonempty_terms h hΩ
  exact H₀ hne hS h' hΩ' (fun i ↦ hprod _) A Q hQ

end LocalCutoff

end LGT

end
