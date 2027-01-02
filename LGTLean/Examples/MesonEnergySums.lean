/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonInfiniteHopping
import LGTLean.Examples.TranslationGroup
import LGTLean.Net.SpectrumAddition

/-!
# States of several mesons on the infinite lattice

`SU(N)` with heavy quarks at half filling at strong coupling on `ℤ^D`, with couplings that are
invariant under the translations by the vectors of an even coordinate sum. The Hamiltonian `H` is
that of the infinite lattice in the Hilbert space of the limit state of the ground states of tori,
on the neutral gauge-invariant states.

* `LGT.YangMills.MatterSites.IsQuarkSector.IsLimitState.sum_mem_spectrumSet`: **every finite sum of
  points of the spectrum of `H` is in the spectrum**: if a translation moves two excitations far
  apart, their energies add.
* `LGT.YangMills.exists_meson_energy_sums`: there is a point `e₁` of the spectrum with
  `|e₁ - (2 ρ + C_F) a| ≤ K θ² / a`, the energy of a meson, and **all finite sums of points of the
  spectrum are in the spectrum**, such as the numbers `n e₁`. So the spectrum of the Hamiltonian
  of the infinite lattice contains the energies of any number of mesons, and it is unbounded.

The method is the one for lattice spin systems of arXiv:1412.2970, with the gap of the limit state
in the place of a rate of the clustering (`LGTLean/Net/SpectrumAddition.lean`).

**Limits.** Strong coupling, heavy quarks, a fixed lattice spacing. That the energies are in the
spectrum does not say that scattering states of several mesons exist, nor does it exclude bound
states with other energies.
-/

open Filter Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap Topology
open scoped ComplexOrder lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

open LocalNet UniformTrotter

namespace YangMills

namespace MatterSites.IsQuarkSector

open RepFunctions GaugeSystem FermionFock

variable {d : ℕ} {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ}
  {e : κ → ℝ} {M J θ gap : ℝ} (H : IsQuarkSector b d f o e M J θ gap) {r : (Fin d → ZMod 0) ↪ ℕ}

/-! ### Distant translations -/

/-- **The commutators with the translated operators tend to zero** if the translation vectors tend
to infinity. -/
theorem tendsto_commutator_translationHom {v : ℕ → Fin d → ZMod 0}
    (hv : Tendsto (fun i ↦ cubeNorm (v i)) atTop atTop)
    (X Y : starQuasiLocal (H.isCommutantNet (r := r))) :
    Tendsto (fun i ↦ ‖H.translationHom r (v i) X * Y - Y * H.translationHom r (v i) X‖) atTop
      (𝓝 0) := by
  classical
  refine tendsto_commutator_of_dense (H.dense_localOperators (r := r)) ?_ X Y
  rintro X ⟨S, hX⟩ Y ⟨S', hY⟩
  obtain ⟨q, hq⟩ := exists_siteNorm_le (S ∪ S')
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hv.eventually_gt_atTop (2 * q)] with i hi
  have hdisj : Disjoint (S.map (siteShift (v i)).toEmbedding) S' := by
    refine Finset.disjoint_left.2 fun s hs hs' ↦ ?_
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_map.1 hs
    have h1 := hq s₀ (Finset.mem_union_left _ hs₀)
    have h2 := hq _ (Finset.mem_union_right _ hs')
    have h3 : siteBase ((siteShift (v i)).toEmbedding s₀) = siteBase s₀ + v i := by
      rcases s₀ with l | w <;> rfl
    have h4 := cubeNorm_add_le (-siteBase s₀) (siteBase s₀ + v i)
    rw [neg_add_cancel_left, cubeNorm_neg] at h4
    rw [h3] at h2
    omega
  have h1 := LocalNet.commute_of_disjoint _ hdisj (H.translation_conj_mem (v := v i) hX) hY
  have h2 : H.translationHom r (v i) X * Y = Y * H.translationHom r (v i) X := Subtype.ext h1.eq
  rw [h2, sub_self, norm_zero]

/-- The translation by `2 i` in the first direction. -/
def evenVector (d : ℕ) [NeZero d] (i : ℕ) : Fin d → ZMod 0 := Pi.single 0 ((2 * i : ℕ) : ZMod 0)

theorem hypercubicParity_evenVector [NeZero d] (i : ℕ) :
    hypercubicParity (dvd_zero 2) (evenVector d i) = 0 := by
  rw [hypercubicParity, Finset.sum_eq_single 0 (fun j _ hj ↦ by
    rw [evenVector, Pi.single_eq_of_ne hj, map_zero]) fun h ↦ absurd (Finset.mem_univ _) h]
  rw [evenVector, Pi.single_eq_same]
  refine (map_natCast (ZMod.castHom (dvd_zero 2) (ZMod 2)) (2 * i)).trans ?_
  rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]

theorem tendsto_cubeNorm_evenVector [NeZero d] :
    Tendsto (fun i ↦ cubeNorm (evenVector d i)) atTop atTop := by
  refine tendsto_atTop_mono (fun i ↦ ?_) tendsto_id
  have h1 := natAbs_le_cubeNorm (evenVector d i) 0
  rw [evenVector, Pi.single_eq_same] at h1
  refine le_trans ?_ h1
  have h2 : ((2 * i : ℕ) : ZMod 0).valMinAbs = ((2 * i : ℕ) : ℤ) := by
    rw [ZMod.valMinAbs_def_zero]
    rfl
  rw [h2, Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_left i two_pos

/-! ### Sums of energies -/

namespace IsLimitState

variable {H} {c : ZMod 2} {hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w}
  {β : PlaquetteIndex 0 d → ℂ} {t : (Fin d → ZMod 0) × Fin d → ℂ}
  {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ} {hβ : ∀ p, ‖β p‖ ≤ θ}
  {ht : ∀ l, ‖t l‖ ≤ θ}

/-- **Every finite sum of points of the spectrum is in the spectrum**, for the Hamiltonian of the
infinite lattice in the Hilbert space of the limit state, with couplings that are invariant under
the translations by vectors of an even coordinate sum. -/
theorem sum_mem_spectrumSet [NeZero d] (h : H.IsLimitState c hr ω hβ ht)
    (hβv : ∀ v, hypercubicParity (dvd_zero 2) v = 0 → ∀ p, β (plaquetteShift v p) = β p)
    (htv : ∀ v, hypercubicParity (dvd_zero 2) v = 0 → ∀ l, t (torusLinkShift v l) = t l)
    (hω : IsStateFlow ω fun s ↦ (StarAlgHom.ofClass (limitDynamics H.isCommutantNet
      (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c).isOnSite s) :
        starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] _).toAlgHom.toLinearMap)
    {ι : Type*} (s : Finset ι) {E : ι → ℝ}
    (hE : ∀ j ∈ s, (E j : ℂ) ∈ spectrumSet hω.unitaryFlow.generator) :
    ((∑ j ∈ s, E j : ℝ) : ℂ) ∈ spectrumSet hω.unitaryFlow.generator := by
  obtain ⟨_, hgap⟩ := h.isGappedOperator
  have hv := hypercubicParity_evenVector (d := d)
  exact IsStateFlow.sum_mem_spectrumSet (l := atTop)
    (α := fun i : ℕ ↦ H.translationHom r (evenVector d i)) hω h.map_one hgap
    (fun i X ↦ h.apply_translation (hv i) (hβv _ (hv i)) (htv _ (hv i)) X)
    (H.tendsto_commutator_translationHom tendsto_cubeNorm_evenVector)
    (fun i s X ↦ H.translationHom_limitDynamics c hr (hv i) (hβv _ (hv i)) (htv _ (hv i)) hβ ht s X)
    s hE

end IsLimitState

/-- **Energies of several mesons.** The dynamics is implemented by a unitary group in the Hilbert
space of `ω`. The spectrum of its generator has a point in `[λ - δ, λ + δ]`, and every finite sum
of points of the spectrum, with repetitions, is in the spectrum. -/
def HasEnergySums (c : ZMod 2) (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w)
    {β : PlaquetteIndex 0 d → ℂ} {t : (Fin d → ZMod 0) × Fin d → ℂ} (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ l, ‖t l‖ ≤ θ) (ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ)
    (lam δ : ℝ) : Prop :=
  ∃ hω : IsStateFlow ω fun s ↦ (StarAlgHom.ofClass (limitDynamics H.isCommutantNet
      (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c).isOnSite s) :
        starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] _).toAlgHom.toLinearMap,
    (∃ e₁ : ℝ, (e₁ : ℂ) ∈ spectrumSet hω.unitaryFlow.generator ∧ |e₁ - lam| ≤ δ) ∧
    ∀ (s : Finset ℕ) (E : ℕ → ℝ), (∀ j ∈ s, (E j : ℂ) ∈ spectrumSet hω.unitaryFlow.generator) →
      ((∑ j ∈ s, E j : ℝ) : ℂ) ∈ spectrumSet hω.unitaryFlow.generator

variable {H} in
/-- The band of one meson contains a point of the spectrum, if the error of the overlaps is less
than `n / 4`. -/
theorem HasBandFrame.exists_mem_spectrumSet [NeZero d]
    {hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w}
    {F : (Fin d → ZMod 0) × Fin d → (Fin d → ZMod 0) × Fin d → ℂ → Prop}
    {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ} {U : UnitaryFlow ω.GNS}
    {lam δ γ ε ε₂ : ℝ} (h : H.HasBandFrame hr F ω U lam δ γ ε ε₂)
    (hε : ε < (Fintype.card n : ℝ) / 4) :
    ∃ e₁ : ℝ, (e₁ : ℂ) ∈ spectrumSet U.generator ∧ |e₁ - lam| ≤ δ := by
  obtain ⟨S, hS, z, -, h2, -, h4, -, h6, -⟩ := h
  set l : (Fin d → ZMod 0) × Fin d := (0, 0)
  set x := S.starProjection (gnsVector ω (H.hopElement hr l)) with hx
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have h7 := h6 l l
    have h8 : cubeNorm (l.1 - l.1) = 0 := by
      rw [sub_self]
      exact Nat.le_zero.1 (cubeNorm_le_iff.2 fun i ↦ by simp)
    rw [← hx, h0, inner_zero_left, ite_eq_left rfl, zero_sub, norm_neg, Complex.norm_real, h8,
      Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h7
    linarith [Real.le_norm_self z]
  obtain ⟨y, -, hxy, hn⟩ := h2 x (S.starProjection_apply_mem _)
  exact U.exists_mem_spectrumSet_abs_sub_le hxy hx0 hn

variable {H} in
/-- The energies of several mesons from the spectral subspace of one meson. -/
theorem HasHopping.hasEnergySums [NeZero d] {c : ZMod 2}
    {hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w} {β : PlaquetteIndex 0 d → ℂ}
    {t : (Fin d → ZMod 0) × Fin d → ℂ} {hβ : ∀ p, ‖β p‖ ≤ θ} {ht : ∀ l, ‖t l‖ ≤ θ}
    {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ}
    (hβv : ∀ v, hypercubicParity (dvd_zero 2) v = 0 → ∀ p, β (plaquetteShift v p) = β p)
    (htv : ∀ v, hypercubicParity (dvd_zero 2) v = 0 → ∀ l, t (torusLinkShift v l) = t l)
    (hω : H.IsLimitState c hr ω hβ ht) {lam δ γ ε ε₂ : ℝ}
    {V : (Fin d → ZMod 0) × Fin d → (Fin d → ZMod 0) × Fin d → ℂ}
    (h : H.HasHopping c hr hβ ht ω lam δ γ ε ε₂ V) (hε : ε < (Fintype.card n : ℝ) / 4) :
    H.HasEnergySums c hr hβ ht ω lam δ := by
  obtain ⟨hU, h1⟩ := h
  exact ⟨hU, h1.exists_mem_spectrumSet hε, fun s _ hE ↦ hω.sum_mem_spectrumSet hβv htv hU s hE⟩

end MatterSites.IsQuarkSector

open RepFunctions GaugeSystem MatterSites IsQuarkSector FermionFock

/-- **The energies of several mesons on the infinite lattice.** Let `N ≥ 2`, `D ≥ 1`,
`(N + 1) / (4 N) < ρ < (3 / 2) C_F` and `B > 0`. There are an orthonormal basis `b` of the functions
of a link and numbers `x₀, K > 0`, which depend on `N`, `D`, `ρ` and `B` only, with the following
property. Let `0 < a`, `0 < θ ≤ x₀ a`, let the hopping amplitudes on the links of `ℤ^D` have the
absolute value `|t_l| = θ`, let `|β_p| ≤ B θ² / a` for the plaquettes, and let both be invariant
under the translations by the vectors of an even coordinate sum. Let `ω` be the limit state of the
ground states of the tori and `H` the generator of the dynamics in its Hilbert space. Then

* the spectrum of `H` contains a number `e₁` with `|e₁ - (2 ρ + C_F) a| ≤ K θ² / a`;
* **every finite sum of points of the spectrum of `H`, with repetitions, is in the spectrum of
  `H`**, such as `n e₁` for all `n`.

The predicate is `LGT.YangMills.MatterSites.IsQuarkSector.HasEnergySums`. -/
theorem exists_meson_energy_sums {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
    (hT : IsColourBasis T) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ} (hρ : (N + 1 : ℝ) / (4 * N) < ρ)
    (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) {B : ℝ} (hB : 0 < B) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ)
      (f : κ → ℕ), IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∃ x₀ K K₀ : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K₀ ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a →
        ∃ H : IsQuarkSector b D f o (fun k ↦ a * ev k) (ρ * a) (a * idleNumber N ρ) θ
          ((2 * ρ + fundamentalCasimir (Fin N)) * a - K₀ * (θ ^ 2 / a)),
        ∀ (c : ZMod 2) {r : (Fin D → ZMod 0) ↪ ℕ}
          (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {β : PlaquetteIndex 0 D → ℂ}
          {t : (Fin D → ZMod 0) × Fin D → ℂ} (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ),
          (∀ p, ‖β p‖ ≤ B * (θ ^ 2 / a)) → (∀ l, ‖t l‖ = θ) →
          (∀ v, hypercubicParity (dvd_zero 2) v = 0 → ∀ p, β (plaquetteShift v p) = β p) →
          (∀ v, hypercubicParity (dvd_zero 2) v = 0 → ∀ l, t (torusLinkShift v l) = t l) →
          (∃! ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ,
            H.IsLimitState c hr ω hβ ht) ∧
          ∀ ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ, H.IsLimitState c hr ω hβ ht →
            H.HasEnergySums c hr hβ ht ω ((2 * ρ + fundamentalCasimir (Fin N)) * a)
              (K * (θ ^ 2 / a)) := by
  obtain ⟨κ, b, ev, o, f, hb, x₀, K, K₀, g, hx₀, hK, hK₀, -, h⟩ :=
    exists_meson_infinite_hopping hN μ hT hD hρ hρ' hB
  have : NeZero D := ⟨by omega⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨κ, b, ev, o, f, hb, min x₀ (N / (8 * K)), K, K₀, lt_min hx₀ (by positivity), hK, hK₀,
    fun {a θ} ha hθ hle ↦ ?_⟩
  obtain ⟨H, h1⟩ := h ha hθ (hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le))
  refine ⟨H, fun c r hr β t hβ ht hβB htθ hβv htv ↦ ?_⟩
  obtain ⟨h2, h3⟩ := h1 c hr hβ ht hβB htθ
  refine ⟨h2, fun ω hω ↦ (h3 ω hω).hasEnergySums hβv htv hω ?_⟩
  have h4 : θ / a ≤ N / (8 * K) := (div_le_iff₀ ha).2
    (hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le))
  have h5 : K * (N / (8 * K)) = N / 8 := by field_simp
  rw [Fintype.card_fin]
  linarith [mul_le_mul_of_nonneg_left h4 hK.le]

end YangMills

end LGT

end
