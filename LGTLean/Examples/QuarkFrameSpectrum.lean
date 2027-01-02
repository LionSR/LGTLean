/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkFrameSequence
import LGTLean.Reduction.LimitBand
import LGTLean.Reduction.LimitEnergy
import LGTLean.Reduction.WavePacket

/-!
# The band of quarks at half filling in infinite volume is spanned by the states of one hop

Quarks at half filling on `ℤ^d` with plaquettes and hops of small size, which may depend on the
place. Let `ω` be the limit of the ground states of the tori
(`LGT.YangMills.MatterSites.IsQuarkSector.IsLimitState`).

* `LGT.YangMills.MatterSites.IsQuarkSector.HasFrameSpectrum`: the generator of the dynamics in the
  Hilbert space of `ω` has a spectral subspace `M` for the interval `[λ - δ, λ + δ]`, the rest of
  the spectrum being in `{0} ∪ [γ, ∞)`; **the parts `P h_l Ω` in `M` of the states of one hop span
  `M`**, one vector for each link `l`, and they are almost orthogonal:
  `⟨P h_l Ω, P h_{l'} Ω⟩ = z δ_{l l'}` up to `ε e^{-|l - l'| / 8}`, with `n / 4 ≤ z ≤ n`.
* `LGT.YangMills.MatterSites.IsQuarkSector.IsLimitState.hasFrameSpectrum`: **the limit state has
  this property**, if the bands of all tori have a frame by the states of one hop
  (`LGT.YangMills.MatterSites.HasHopFrame`).
* `LGT.YangMills.MatterSites.IsQuarkSector.HasFrameSpectrum.hasFrame`: the vectors are linearly
  independent, with the bounds of a frame, and **the band has an infinite dimension**.
-/

open Filter ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
  Topology
open scoped ComplexOrder lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

open LocalNet UniformTrotter

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

namespace IsQuarkSector

variable {d : ℕ} {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ}
  {e : κ → ℝ} {M J θ gap lam δ γ η ν : ℝ} {W : LinkMatrix d}
  (H : IsQuarkSector b d f o e M J θ gap) (c : ZMod 2)
  {r : (Fin d → ZMod 0) ↪ ℕ}

/-! ### The operators of bounded energy -/

include H in
/-- **The projection on the states of bounded energy near the origin** is a local operator. -/
theorem cut_nearEnergy_mem (q m : ℕ) :
    cut {x | nearEnergy (n := n) o e c M J 0 d (dvd_zero 2) q x ≤ m} ∈
      (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region
        (originSites 0 d q) := by
  have h3 := mulOp_sum_mem_neutralNet (b := b) (Λ := hypercubicTorus 0 d) (o := o)
    (mem_rankStrings_iff_notMem r) H.left H.right H.unitary
    (u := siteEnergies o e (staggering (dvd_zero 2) c) M J) H.siteEnergies_eq (originSites 0 d q)
    (fun a ↦ if a ≤ m then 1 else 0) fun a ↦ by split_ifs <;> simp
  convert h3 using 1
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  rw [mulOp_apply]
  by_cases hx : nearEnergy (n := n) o e c M J 0 d (dvd_zero 2) q x ≤ m
  · rw [cut_apply_of_mem hx]
    have hx' : ∑ c' ∈ originSites 0 d q,
      siteEnergies o e (staggering (dvd_zero 2) c) M J c' (x c') ≤ m := hx
    rw [ite_eq_left hx', Complex.ofReal_one, one_mul]
  · rw [cut_apply_of_notMem hx]
    have hx' : ¬∑ c' ∈ originSites 0 d q,
      siteEnergies o e (staggering (dvd_zero 2) c) M J c' (x c') ≤ m := hx
    rw [ite_eq_right hx', Complex.ofReal_zero, zero_mul]

/-- **The self-adjoint local operators of bounded energy** of the C*-algebra. -/
def lowOperators : Set (starQuasiLocal (H.isCommutantNet (r := r))) :=
  {A | ∃ (q : ℕ) (M' : ℝ), (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _) ∈
    (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region
      (originSites 0 d q) ∧ IsSelfAdjoint A ∧
    ∀ x z, (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ]
        ConfigL2 (TorusSite 0 d) (κ × Finset n)) (ketL2 z) x ≠ 0 →
      nearEnergy o e c M J 0 d (dvd_zero 2) q x ≤ M' ∧
        nearEnergy o e c M J 0 d (dvd_zero 2) q z ≤ M'}

/-- **The vectors of these operators have a dense span.** -/
theorem dense_span_lowOperators {K : Type*} {S' : K → Finset (TorusSite 0 d)}
    {Φ : (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).Interaction S'}
    {d' : (TorusSite 0 d → κ × Finset n) → ℝ} {m : ℝ} {F : ℕ → Finset K}
    {u : ℕ → ConfigL2 (TorusSite 0 d) (κ × Finset n)} {E : ℕ → ℝ}
    (hs : IsLocalVacuumSequence Φ d' m F u E)
    {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ}
    (hω : ∀ A : starQuasiLocal (H.isCommutantNet (r := r)), Tendsto (fun k ↦ vectorFunctional (u k)
      (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _)) atTop (𝓝 (ω A))) :
    Dense (Submodule.span ℂ (gnsVector ω '' H.lowOperators c) : Set ω.GNS) := by
  refine dense_closure.1 ((dense_gnsVector_region ω).mono ?_)
  rintro _ ⟨A, ⟨Y, hA⟩, rfl⟩
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨q, hq⟩ := exists_siteNorm_le Y
  have hA' := (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).mono
    (fun a ha ↦ mem_originSites.2 (hq a ha) : Y ⊆ originSites 0 d q) hA
  obtain ⟨M', hM⟩ := hs.exists_norm_gnsVector_sub_cut_lt hω hA'
    (nearEnergy o e c M J 0 d (dvd_zero 2) q) hε
  set χ := cut {x | nearEnergy (n := n) o e c M J 0 d (dvd_zero 2) q x ≤ M'} with hχ
  have hχm := H.cut_nearEnergy_mem c (r := r) q M'
  -- the self-adjoint parts of an operator between states of bounded energy
  have key : ∀ B : starQuasiLocal (H.isCommutantNet (r := r)), IsSelfAdjoint B →
      (B : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _) ∈
        (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region
          (originSites 0 d q) → ∃ p ∈ H.lowOperators c,
      (starQuasiLocal (H.isCommutantNet (r := r))).subtype p =
        χ * (starQuasiLocal (H.isCommutantNet (r := r))).subtype B * χ := fun B hBs hB ↦ by
    have h1 := mul_mem (mul_mem hχm hB) hχm
    refine ⟨⟨_, mem_starQuasiLocal_of_mem_region _ h1⟩, ⟨q, M', h1, Subtype.ext ?_,
      fun x z hxz ↦ mem_of_cut_mul_mul_cut_apply_ne_zero hxz⟩, rfl⟩
    have h2 := congrArg (starQuasiLocal (H.isCommutantNet (r := r))).subtype hBs.star_eq
    rw [map_star] at h2
    change star (χ * (starQuasiLocal (H.isCommutantNet (r := r))).subtype B * χ) =
      χ * (starQuasiLocal (H.isCommutantNet (r := r))).subtype B * χ
    rw [star_mul, star_mul, h2, hχ, star_cut, mul_assoc]
  have hAs := (H.isCommutantNet (r := r)).star_mem hA'
  obtain ⟨p, hp, hpA⟩ := key (realPart A) (realPart A).property (by
    rw [realPart_apply_coe]
    exact Subalgebra.smul_mem _ (add_mem hA' hAs) _)
  obtain ⟨p', hp', hpA'⟩ := key (imaginaryPart A) (imaginaryPart A).property (by
    rw [imaginaryPart_apply_coe]
    exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (sub_mem hA' hAs) _) _)
  have hsum : (starQuasiLocal (H.isCommutantNet (r := r))).subtype (p + Complex.I • p') =
      χ * (starQuasiLocal (H.isCommutantNet (r := r))).subtype A * χ := by
    have h1 := congrArg (starQuasiLocal (H.isCommutantNet (r := r))).subtype
      (realPart_add_I_smul_imaginaryPart A)
    rw [map_add, map_smul] at h1
    rw [map_add, map_smul, hpA, hpA', ← h1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  refine ⟨gnsVector ω (p + Complex.I • p'), ?_, ?_⟩
  · rw [map_add, map_smul]
    exact add_mem (Submodule.subset_span ⟨p, hp, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p', hp', rfl⟩))
  · rw [dist_eq_norm]
    refine hM _ ?_ hsum
    have h1 : χ * (starQuasiLocal (H.isCommutantNet (r := r))).subtype A * χ ∈ (neutralNet b
        (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region (originSites 0 d q) :=
      mul_mem (mul_mem hχm hA') hχm
    rw [← hsum] at h1
    exact h1

/-! ### The band in infinite volume -/

variable (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {β : PlaquetteIndex 0 d → ℂ}
  {t : (Fin d → ZMod 0) × Fin d → ℂ}

/-- **A band that is spanned by the states of one hop.** The generator `H` of the unitary group `U`
on the Hilbert space of `ω`, with the vacuum `Ω`, has a spectral subspace `S` for the interval
`[λ - δ, λ + δ]`, and the rest of its spectrum is in `{0} ∪ [γ, ∞)`. It is bounded on `S`, with
`‖(H - λ) x‖ ≤ δ ‖x‖`. Let `P` be the projection on `S` and `h_l` the hop along the link `l`. **The
vectors `P h_l Ω`, one for each link of `ℤ^d`, have the closed span `S`.** With one number `z`,
`n / 4 ≤ z ≤ n`,

* `⟨P h_l Ω, P h_{l'} Ω⟩ = z δ_{l l'}` up to `ε e^{-|l - l'| / 8}`;
* **`⟨P h_l Ω, (H - λ) P h_{l'} Ω⟩ = z V` up to `ε₂ e^{-|l - l'| / 8}`** for every number `V` with
  the property `F l l' V`. -/
def HasBandFrame (F : (Fin d → ZMod 0) × Fin d → (Fin d → ZMod 0) × Fin d → ℂ → Prop)
    (ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ) (U : UnitaryFlow ω.GNS)
    (lam δ γ ε ε₂ : ℝ) : Prop :=
  ∃ (S : Submodule ℂ ω.GNS) (_ : S.HasOrthogonalProjection) (z : ℝ), IsBandSubspace U S lam δ γ ∧
    (∀ x ∈ S, ∃ y ∈ S, (x, y) ∈ U.generator.graph ∧ ‖y - (lam : ℂ) • x‖ ≤ δ * ‖x‖) ∧
    (Submodule.span ℂ (Set.range fun l ↦
      S.starProjection (gnsVector ω (H.hopElement hr l)))).topologicalClosure = S ∧
    (Fintype.card n : ℝ) / 4 ≤ z ∧ z ≤ Fintype.card n ∧
    (∀ l l', ‖⟪S.starProjection (gnsVector ω (H.hopElement hr l)),
      S.starProjection (gnsVector ω (H.hopElement hr l'))⟫_ℂ - if l = l' then (z : ℂ) else 0‖ ≤
        ε * Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ))) ∧
    ∀ l l' y V, (S.starProjection (gnsVector ω (H.hopElement hr l')), y) ∈ U.generator.graph →
      F l l' V → ‖⟪S.starProjection (gnsVector ω (H.hopElement hr l)),
        y - (lam : ℂ) • S.starProjection (gnsVector ω (H.hopElement hr l'))⟫_ℂ - (z : ℂ) * V‖ ≤
          ε₂ * Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ))

variable {H hr} in
/-- Larger errors, and the energies for fewer numbers. -/
theorem HasBandFrame.mono
    {F F' : (Fin d → ZMod 0) × Fin d → (Fin d → ZMod 0) × Fin d → ℂ → Prop}
    {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ} {U : UnitaryFlow ω.GNS}
    {δ' ε ε' ε₂ ε₂' : ℝ} (h : H.HasBandFrame hr F ω U lam δ γ ε ε₂)
    (hF : ∀ l l' V, F' l l' V → F l l' V) (hδ : δ ≤ δ') (hε : ε ≤ ε') (hε₂ : ε₂ ≤ ε₂') :
    H.HasBandFrame hr F' ω U lam δ' γ ε' ε₂' := by
  obtain ⟨S, hS, z, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨S, hS, z, h1.mono hδ, fun x hx ↦ ?_, h3, h4, h5, fun l l' ↦ ?_, fun l l' y V hy hV ↦ ?_⟩
  · obtain ⟨y, hy, hxy, hn⟩ := h2 x hx
    exact ⟨y, hy, hxy, hn.trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg x))⟩
  · exact (h6 l l').trans (mul_le_mul_of_nonneg_right hε (Real.exp_pos _).le)
  · exact (h7 l l' y V hy (hF _ _ _ hV)).trans
      (mul_le_mul_of_nonneg_right hε₂ (Real.exp_pos _).le)

variable (W) in
/-- The limits of the elements of the matrices `W` of the tori with the couplings of growing
cubes. -/
def IsCubeLimit (β : PlaquetteIndex 0 d → ℂ) (t : (Fin d → ZMod 0) × Fin d → ℂ)
    (r : (Fin d → ZMod 0) ↪ ℕ) (l l' : (Fin d → ZMod 0) × Fin d) (V : ℂ) : Prop :=
  Tendsto (fun k ↦ cubeMatrix W c r β t k l l') atTop (𝓝 V)

/-- **The band of the infinite lattice is spanned by the states of one hop.** The dynamics is
implemented by a unitary group in the Hilbert space of `ω`, and this group has a band with the
properties of `LGT.YangMills.MatterSites.IsQuarkSector.HasBandFrame`, with the limits of the
elements of the matrices `W` of the tori. -/
def HasFrameSpectrum (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ)
    (ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ) (lam δ γ ε ε₂ : ℝ)
    (W : LinkMatrix d) : Prop :=
  ∃ hω : IsStateFlow ω fun s ↦ (StarAlgHom.ofClass (limitDynamics H.isCommutantNet
      (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c).isOnSite s) :
        starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] _).toAlgHom.toLinearMap,
    H.HasBandFrame hr (IsCubeLimit W c β t r) ω hω.unitaryFlow lam δ γ ε ε₂

section Main

variable {H} {C : ℕ → ℝ → ℝ → ℝ} {hβ : ∀ p, ‖β p‖ ≤ θ} {ht : ∀ l, ‖t l‖ ≤ θ}
  {φ : ∀ k, ConfigL2 (CubeSite k d) (κ × Finset n)} {E : ℕ → ℝ}
  {B : ℕ → Submodule ℂ (ConfigL2 (TorusSite 0 d) (κ × Finset n))} [∀ k, FiniteDimensional ℂ (B k)]
  (hφ : ∀ k, H.IsCubeFrame c hr hβ ht lam δ γ η ν W C k (φ k) (E k) (B k))
include hφ

/-- The parts in the bands of the states created by a local operator of bounded energy. -/
theorem exists_combination_of_isCubeFrame
    {A : starQuasiLocal (H.isCommutantNet (r := r))} (hA : A ∈ H.lowOperators c) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (S : Finset ((Fin d → ZMod 0) × Fin d)) (C' : ℝ), ∀ᶠ k in atTop,
      ∃ a : (Fin d → ZMod 0) × Fin d → ℂ, (∀ l ∈ S, ‖a l‖ ≤ C') ∧
        ‖(B k).starProjection ((starQuasiLocal (H.isCommutantNet (r := r))).subtype A
            (cubeVector o c k (φ k))) -
          ∑ l ∈ S, a l • (B k).starProjection ((starQuasiLocal (H.isCommutantNet (r := r))).subtype
            (H.hopElement hr l) (cubeVector o c k (φ k)))‖ ≤ ε := by
  obtain ⟨q, M', hAm, hAs, hlow⟩ := hA
  set C₁ := 2 * Fintype.card n * (4 * (C q M' ‖A‖ * linkMass d)) with hC₁
  have h1 : Tendsto (fun R : ℕ ↦ C₁ / Real.exp (R / 8)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)))
  obtain ⟨R, hR⟩ := (h1.eventually_le_const hε).exists
  refine ⟨nearLinks d R, 4 * (C q M' ‖A‖ * linkMass d), ?_⟩
  filter_upwards [eventually_ge_atTop (q + 1), eventually_ge_atTop (R + 1)] with k hk hk'
  have hAs' := congrArg (starQuasiLocal (H.isCommutantNet (r := r))).subtype hAs.star_eq
  rw [map_star] at hAs'
  obtain ⟨a, ha, haR⟩ := (hφ k).complete q M' ‖A‖ _ hAm hAs' le_rfl hlow hk R hk'
  exact ⟨a, fun l _ ↦ ha l, haR.trans hR⟩

omit hφ in
variable (H r) in
/-- The local operators of the C*-algebra. -/
def localOperators : Set (starQuasiLocal (H.isCommutantNet (r := r))) :=
  {A | ∃ Y, (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _) ∈
    (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region Y}

omit hφ in
variable (H) in
/-- The hop along a link as a local operator. -/
def hopLocal (l : (Fin d → ZMod 0) × Fin d) : H.localOperators r :=
  ⟨H.hopElement hr l, _, latticeTerm_mem_neutralNet H.left H.right H.unitary H.link hr (.inr l)⟩

omit hφ in
theorem coe_hopLocal (l : (Fin d → ZMod 0) × Fin d) :
    (H.hopLocal hr l : starQuasiLocal (H.isCommutantNet (r := r))) = H.hopElement hr l := rfl

omit hφ in
theorem subtype_hopElement (l : (Fin d → ZMod 0) × Fin d) :
    (starQuasiLocal (H.isCommutantNet (r := r))).subtype (H.hopElement hr l) =
      linkHop b 0 d r l := rfl

omit hφ in
variable (H hβ ht φ E B) in
/-- **The bands of the cubes converge to the subspace `S`** with the group `V`: the scalar products
of the parts in the bands of the states created by local operators, at all times, converge to those
of the parts in `S`. -/
def BandsConverge (ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ)
    (V : UnitaryFlow ω.GNS) (S : Submodule ℂ ω.GNS) [S.HasOrthogonalProjection] : Prop :=
  ∀ s (X Y : H.localOperators r), Tendsto (fun k ↦
    ⟪(B k).starProjection ((starQuasiLocal (H.isCommutantNet (r := r))).subtype X
        (cubeVector o c k (φ k))),
      (H.cubeFlow c hr k hβ ht).rotate (E k + vacuumShift d n o e M J c) s
        ((B k).starProjection ((starQuasiLocal (H.isCommutantNet (r := r))).subtype Y
          (cubeVector o c k (φ k))))⟫_ℂ) atTop
    (𝓝 ⟪S.starProjection (gnsVector ω (X : starQuasiLocal (H.isCommutantNet (r := r)))),
      V s (S.starProjection (gnsVector ω (Y : starQuasiLocal (H.isCommutantNet (r := r)))))⟫_ℂ)

variable {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ}

/-- The spectral subspace in the limit. -/
theorem exists_bandsConverge [Countable κ] (hd : 0 < d) (hδ : 0 ≤ δ)
    (hδ4 : 4 * δ ≤ min lam (γ - lam)) (hmin : 0 < min lam (γ - lam))
    (hω₀ : ∀ A : starQuasiLocal (H.isCommutantNet (r := r)), Tendsto (fun k ↦ vectorFunctional
      (cubeVector o c k (φ k)) (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _)) atTop
        (𝓝 (ω A)))
    (hω : IsStateFlow ω fun s ↦ (StarAlgHom.ofClass (limitDynamics H.isCommutantNet
      (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c).isOnSite s) :
        starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] _).toAlgHom.toLinearMap) :
    ∃ (M : Submodule ℂ ω.GNS) (_ : M.HasOrthogonalProjection),
      IsBandSubspace hω.unitaryFlow M lam δ γ ∧
        H.BandsConverge c hr hβ ht φ E B ω hω.unitaryFlow M := by
  have hcube := fun k ↦ (hφ k).cube
  have hs := H.isLocalVacuumSequence c hr hd hβ ht hcube
  have hvac := hs.isVacuumLimit (H.isUniform_infiniteInteraction hr β t hβ ht)
    (H.hasLocalParts (r := r) c) hω₀
  have hconv := flowConverges_of_isVacuumLimit hvac hω (H.localOperators r)
  have hdense : DenseRange fun X : H.localOperators r ↦
      gnsVector ω (X : starQuasiLocal (H.isCommutantNet (r := r))) := by
    have h2 := dense_gnsVector_region ω
    rwa [Set.image_eq_range] at h2
  exact exists_isBandSubspace hconv hdense (F := cubeStates b o c) (B := B)
    (lam := lam) (δ := δ) (γ := γ)
    (.of_forall fun k ↦ ⟨H.preserves_cubeProj c hr hβ ht k _, ContinuousLinearMap.isClosed_ker _,
      (hφ k).band⟩) (fun X ↦ by
        obtain ⟨Y, hX⟩ := X.property
        obtain ⟨m, hm⟩ := exists_siteNorm_le Y
        filter_upwards [eventually_ge_atTop (m + 1)] with k hk
        exact sub_eq_zero.2 ((hcube k).cubeProj_apply c hr hX hm hk)) hδ hδ4 hmin

variable {U : UnitaryFlow ω.GNS} {P : Submodule ℂ ω.GNS} [P.HasOrthogonalProjection]
  (hlim : H.BandsConverge c hr hβ ht φ E B ω U P)
include hlim

-- The linter takes too long on this theorem.
set_option linter.unusedSectionVars false in
/-- The states of one hop span the subspace. -/
theorem closure_span_hops_eq [Countable κ] (hd : 0 < d)
    (hω₀ : ∀ A : starQuasiLocal (H.isCommutantNet (r := r)), Tendsto (fun k ↦ vectorFunctional
      (cubeVector o c k (φ k)) (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _)) atTop
        (𝓝 (ω A))) :
    (Submodule.span ℂ (Set.range fun l ↦
      P.starProjection (gnsVector ω (H.hopElement hr l)))).topologicalClosure = P := by
  have hs := H.isLocalVacuumSequence c hr hd hβ ht fun k ↦ (hφ k).cube
  refine eq_closure_span_of_tendsto (u := fun X : H.localOperators r ↦
    gnsVector ω (X : starQuasiLocal (H.isCommutantNet (r := r))))
    (fun X Y ↦ by simpa only [UnitaryFlow.map_zero] using hlim 0 X Y) (w := H.hopLocal hr)
    (𝒟 := {X | (X : starQuasiLocal (H.isCommutantNet (r := r))) ∈ H.lowOperators c}) ?_
      fun X hX ε hε ↦ exists_combination_of_isCubeFrame c hr hφ hX hε
  refine (H.dense_span_lowOperators c hs hω₀).mono (Submodule.span_mono ?_)
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨⟨A, hA.elim fun q h2 ↦ h2.elim fun _ h3 ↦ ⟨_, h3.1⟩⟩, hA, rfl⟩

omit hφ hlim in
/-- The parts of the states created by local operators are dense in the subspace. -/
theorem mem_closure_range_starProjection {w : ω.GNS} (hw : w ∈ P) :
    w ∈ closure (Set.range fun X : H.localOperators r ↦
      P.starProjection (gnsVector ω (X : starQuasiLocal (H.isCommutantNet (r := r))))) := by
  have h2 := dense_gnsVector_region ω
  rw [Set.image_eq_range] at h2
  rw [← Submodule.starProjection_eq_self_iff.2 hw]
  refine map_mem_closure P.starProjection.continuous (h2 w) ?_
  rintro _ ⟨X, rfl⟩
  exact ⟨X, rfl⟩

variable (hδ : 0 ≤ δ) (hPc : IsClosed (P : Set ω.GNS)) (hPU : U.Preserves P)
include hδ hPc hPU

-- The linter takes too long on this theorem.
set_option linter.unusedSectionVars false in
/-- The generator on the subspace is `λ` up to `δ`. -/
theorem exists_apply_band {w : ω.GNS} (hw : w ∈ P) :
    ∃ y ∈ P, (w, y) ∈ U.generator.graph ∧ ‖y - (lam : ℂ) • w‖ ≤ δ * ‖w‖ :=
  exists_apply_of_tendsto (N := fun k ↦ (H.cubeFlow c hr k hβ ht).rotate
    (E k + vacuumShift d n o e M J c)) (B := B)
    (x := fun k (X : H.localOperators r) ↦ (B k).starProjection ((starQuasiLocal
      (H.isCommutantNet (r := r))).subtype X (cubeVector o c k (φ k))))
    (y := fun X : H.localOperators r ↦
      P.starProjection (gnsVector ω (X : starQuasiLocal (H.isCommutantNet (r := r)))))
    hδ (.of_forall fun k ↦ (hφ k).band.apply)
    (fun _ ↦ .of_forall fun k ↦ (B k).starProjection_apply_mem _) hlim hPc hPU
      (fun _ ↦ mem_closure_range_starProjection) hw

-- The linter takes too long on this theorem.
set_option linter.unusedSectionVars false in
/-- The states of one hop are almost orthogonal, with their energies. -/
theorem exists_overlap_hops : ∃ z : ℝ, ((Fintype.card n : ℝ) / 4 ≤ z ∧ z ≤ Fintype.card n) ∧
    (∀ l l', ‖⟪P.starProjection (gnsVector ω (H.hopElement hr l)),
      P.starProjection (gnsVector ω (H.hopElement hr l'))⟫_ℂ - if l = l' then (z : ℂ) else 0‖ ≤
        hopOverlap (Fintype.card n) d η * Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ))) ∧
    ∀ l l' y V, (P.starProjection (gnsVector ω (H.hopElement hr l')), y) ∈ U.generator.graph →
      Tendsto (fun k ↦ cubeMatrix W c r β t k l l') atTop (𝓝 V) →
      ‖⟪P.starProjection (gnsVector ω (H.hopElement hr l)),
        y - (lam : ℂ) • P.starProjection (gnsVector ω (H.hopElement hr l'))⟫_ℂ - (z : ℂ) * V‖ ≤
          hopEnergyError (Fintype.card n) d η δ ν *
            Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)) := by
  choose z hz hover using fun k ↦ (hφ k).overlap
  choose! y hy using fun k l l' hl hl' ↦ (hover k l l' hl hl').2
  have hnear : ∀ l l' : (Fin d → ZMod 0) × Fin d, ∀ᶠ k : ℕ in atTop,
      2 * cubeNorm l.1 + 1 ≤ k ∧ 2 * cubeNorm l'.1 + 1 ≤ k := fun l l' ↦
    (eventually_ge_atTop _).and (eventually_ge_atTop _)
  have hlim' := fun l l' ↦ hlim 0 (H.hopLocal hr l) (H.hopLocal hr l')
  simp only [coe_hopLocal, subtype_hopElement, UnitaryFlow.map_zero] at hlim'
  obtain ⟨z₀, hz₀, h1, h2⟩ := exists_almost_orthogonal_of_tendsto
    (J := (Fin d → ZMod 0) × Fin d) (E := ConfigL2 (TorusSite 0 d) (κ × Finset n)) (K := ω.GNS)
    (b := fun l k ↦ (B k).starProjection (linkHop b 0 d r l (cubeVector o c k (φ k))))
    (b' := fun l ↦ P.starProjection (gnsVector ω (H.hopElement hr l))) hlim' hz
    (w := fun l l' ↦ hopOverlap (Fintype.card n) d η *
      Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)))
    (w' := fun l l' ↦ hopEnergyError (Fintype.card n) d η δ ν *
      Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)))
    (fun l l' ↦ (hnear l l').mono fun k hk ↦ (hover k l l' hk.1 hk.2).1)
    (q := fun l l' k ↦ ⟪(B k).starProjection (linkHop b 0 d r l (cubeVector o c k (φ k))),
      y k l l' - (lam : ℂ) • (B k).starProjection (linkHop b 0 d r l'
        (cubeVector o c k (φ k)))⟫_ℂ)
    (W := fun l l' k ↦ cubeMatrix W c r β t k l l')
    (fun l l' ↦ (hnear l l').mono fun k hk ↦ (hy k l l' hk.1 hk.2).2.2)
  refine ⟨z₀, hz₀, h1, fun l l' w V hw hV ↦ h2 l l' _ V ?_ hV⟩
  have h3 := tendsto_inner_generator (N := fun k ↦ (H.cubeFlow c hr k hβ ht).rotate
    (E k + vacuumShift d n o e M J c)) (B := B)
    (x := fun k (X : H.localOperators r) ↦ (B k).starProjection ((starQuasiLocal
      (H.isCommutantNet (r := r))).subtype X (cubeVector o c k (φ k))))
    (y := fun X : H.localOperators r ↦
      P.starProjection (gnsVector ω (X : starQuasiLocal (H.isCommutantNet (r := r)))))
    hδ (.of_forall fun k ↦ (hφ k).band.apply)
    (fun _ ↦ .of_forall fun k ↦ (B k).starProjection_apply_mem _) hlim hPc hPU
      (fun _ ↦ P.starProjection_apply_mem _) (fun _ ↦ mem_closure_range_starProjection)
      (H.hopLocal hr l) (H.hopLocal hr l') (z := fun k ↦ y k l l')
      ((hnear l l').mono fun k hk ↦ ⟨(hy k l l' hk.1 hk.2).1, (hy k l l' hk.1 hk.2).2.1⟩) hw
  simp only [coe_hopLocal, subtype_hopElement] at h3
  simpa only [inner_sub_right, inner_smul_right] using
    h3.sub ((hlim' l l').const_mul (lam : ℂ))

-- The linter takes too long on this theorem.
set_option linter.unusedSectionVars false in
/-- The frame in the limit from the convergence of the bands. -/
theorem hasBandFrame_of_bandsConverge [Countable κ] (hd : 0 < d)
    (hω₀ : ∀ A : starQuasiLocal (H.isCommutantNet (r := r)), Tendsto (fun k ↦ vectorFunctional
      (cubeVector o c k (φ k)) (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _)) atTop
        (𝓝 (ω A))) (hU : IsBandSubspace U P lam δ γ)
    (happ : ∀ x ∈ P, ∃ y ∈ P, (x, y) ∈ U.generator.graph ∧ ‖y - (lam : ℂ) • x‖ ≤ δ * ‖x‖) :
    H.HasBandFrame hr (IsCubeLimit W c β t r) ω U lam δ γ (hopOverlap (Fintype.card n) d η)
      (hopEnergyError (Fintype.card n) d η δ ν) := by
  obtain ⟨z, hz, hover, henergy⟩ := exists_overlap_hops c hr hφ hlim hδ hPc hPU
  refine ⟨P, ‹P.HasOrthogonalProjection›, z, hU, ?_, ?_, hz.1, hz.2, hover, henergy⟩
  · exact happ
  · exact closure_span_hops_eq c hr hφ hlim hd hω₀

end Main

-- The linter takes too long on this theorem.
set_option linter.unusedSectionVars false in
/-- **The states of one hop span the band in infinite volume.** Let the bands of all tori of even
period have a frame by the states of one hop (`LGT.YangMills.MatterSites.HasHopFrame`). Then the
limit state of the infinite lattice has the spectral subspace of
`LGT.YangMills.MatterSites.IsQuarkSector.HasFrameSpectrum`, for all couplings of size at most
`θ`. -/
theorem IsLimitState.hasFrameSpectrum [Countable κ] [Nonempty n]
    {H : IsQuarkSector b d f o e M J θ gap}
    {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ} {hβ : ∀ p, ‖β p‖ ≤ θ}
    {ht : ∀ l, ‖t l‖ ≤ θ} (h : H.IsLimitState c hr ω hβ ht) (hd : 0 < d) {C : ℕ → ℝ → ℝ → ℝ}
    (hF : HasHopFrame b d o e M J θ lam δ γ η ν W C) (hC : ∀ q M' m₀, 0 ≤ C q M' m₀)
    (hgδ : gap ≤ lam - δ) (hδ : 0 ≤ δ) (hδ4 : 4 * δ ≤ min lam (γ - lam)) (hlγ : lam < γ)
    (hη : 0 ≤ η) (hν : 0 ≤ ν) (hηs : η * linkMass d ≤ Real.sqrt (Fintype.card n) / 4) :
    H.HasFrameSpectrum c hr hβ ht ω lam δ γ (hopOverlap (Fintype.card n) d η)
      (hopEnergyError (Fintype.card n) d η δ ν) W := by
  have hmin : 0 < min lam (γ - lam) := lt_min (by linarith [H.gap_pos]) (by linarith)
  have hδγ : lam + δ < γ := by linarith [min_le_right lam (γ - lam)]
  obtain ⟨hω, -⟩ := h.isGappedOperator
  choose φ E B hfin hφ using H.exists_isCubeFrame c hr hF hC hgδ hδ hδγ hη hν hηs hβ ht
  have hcube := fun k ↦ (hφ k).cube
  have hs := H.isLocalVacuumSequence c hr hd hβ ht hcube
  obtain ⟨ω₀, h1, hω₀⟩ := hs.exists_state (H.isCommutantNet (r := r))
  obtain rfl := h.unique c hr (H.isLimitState_of_isCubeState c hr hd hβ ht hcube h1 hω₀)
  obtain ⟨M, hMp, hM, hlim⟩ := exists_bandsConverge c hr hφ hd hδ hδ4 hmin hω₀ hω
  have happ := fun (x : ω.GNS) (hx : x ∈ M) ↦
    exists_apply_band c hr hφ hlim hδ hM.isClosed hM.preserves hx
  exact ⟨hω, hasBandFrame_of_bandsConverge c hr hφ hlim hδ hM.isClosed hM.preserves hd hω₀ hM happ⟩

/-! ### The bounds of the frame -/

omit [Fintype n] [LinearOrder n] in
theorem sum_links_exp_cubeNorm_le (S : Finset ((Fin d → ZMod 0) × Fin d))
    (l : (Fin d → ZMod 0) × Fin d) :
    ∑ l' ∈ S, Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)) ≤ linkMass d := by
  calc _ ≤ ∑ l' ∈ S.image Prod.fst ×ˢ (Finset.univ : Finset (Fin d)),
        Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun l' hl ↦ Finset.mem_product.2
          ⟨Finset.mem_image_of_mem _ hl, Finset.mem_univ _⟩) fun _ _ _ ↦ (Real.exp_pos _).le
    _ = d * ∑ v ∈ S.image Prod.fst, Real.exp (-(1 / 8 * cubeNorm (v - l.1) : ℝ)) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        refine (Finset.sum_const (Real.exp (-(cubeNorm (v - l.1) / 8 : ℝ)))).trans ?_
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 3
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_exp_neg_cubeNorm_le (by norm_num) l.1 _)
        (Nat.cast_nonneg d)

variable {H} {hβ : ∀ p, ‖β p‖ ≤ θ} {ht : ∀ l, ‖t l‖ ≤ θ}
  {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ} {ε : ℝ}

variable (H) in
/-- **A frame of the band in infinite volume.** The generator of the dynamics in the Hilbert space
of `ω` has a spectral subspace `M` for the interval `[λ - δ, λ + δ]`, and the rest of its spectrum
is in `{0} ∪ [γ, ∞)`. Let `P` be the projection on `M`, `h_l` the hop along the link `l` and `Ω` the
vacuum. The vectors `P h_l Ω`, one for each link, have the closed span `M` and are linearly
independent, `|‖Σ a_l P h_l Ω‖² - z Σ |a_l|²| ≤ ε Σ |a_l|²` for finite sums, where
`n / 4 ≤ z ≤ n`, and **`M` has an infinite dimension**. -/
def HasFrame (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ)
    (ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ) (lam δ γ ε : ℝ) : Prop :=
  ∃ (hω : IsStateFlow ω fun s ↦ (StarAlgHom.ofClass (limitDynamics H.isCommutantNet
      (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c).isOnSite s) :
        starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] _).toAlgHom.toLinearMap)
    (M : Submodule ℂ ω.GNS) (_ : M.HasOrthogonalProjection) (z : ℝ),
    IsBandSubspace hω.unitaryFlow M lam δ γ ∧
    (Submodule.span ℂ (Set.range fun l ↦
      M.starProjection (gnsVector ω (H.hopElement hr l)))).topologicalClosure = M ∧
    LinearIndependent ℂ (fun l ↦ M.starProjection (gnsVector ω (H.hopElement hr l))) ∧
    (Fintype.card n : ℝ) / 4 ≤ z ∧ z ≤ Fintype.card n ∧
    (∀ (S : Finset ((Fin d → ZMod 0) × Fin d)) (a : (Fin d → ZMod 0) × Fin d → ℂ),
      |‖∑ l ∈ S, a l • M.starProjection (gnsVector ω (H.hopElement hr l))‖ ^ 2 -
        z * ∑ l ∈ S, ‖a l‖ ^ 2| ≤ ε * ∑ l ∈ S, ‖a l‖ ^ 2) ∧
    ¬FiniteDimensional ℂ M

/-- **The bounds of the frame.** Almost orthogonality up to `ε e^{-|l - l'| / 8}` gives a frame, if
`ε S ≤ ε' < n / 4`, where `S` is the sum of `e^{-|l| / 8}` over the links
(`LGT.YangMills.MatterSites.IsQuarkSector.linkMass`). -/
theorem HasFrameSpectrum.hasFrame {ε₂ : ℝ}
    (h : H.HasFrameSpectrum c hr hβ ht ω lam δ γ ε ε₂ W) (hε : 0 ≤ ε)
    (hd : 0 < d) {ε' : ℝ} (hε' : ε * linkMass d ≤ ε') (hs : ε' < (Fintype.card n : ℝ) / 4) :
    H.HasFrame c hr hβ ht ω lam δ γ ε' := by
  obtain ⟨hω, M, hM, z, h1, -, h2, h3, h4, h5, -⟩ := h
  have h6 : ∀ (S : Finset ((Fin d → ZMod 0) × Fin d)) (a : (Fin d → ZMod 0) × Fin d → ℂ),
      |‖∑ l ∈ S, a l • M.starProjection (gnsVector ω (H.hopElement hr l))‖ ^ 2 -
        z * ∑ l ∈ S, ‖a l‖ ^ 2| ≤ ε' * ∑ l ∈ S, ‖a l‖ ^ 2 := fun S a ↦ by
    classical
    rw [← Finset.sum_coe_sort S fun l ↦ a l • M.starProjection (gnsVector ω (H.hopElement hr l)),
      ← Finset.sum_coe_sort S fun l ↦ ‖a l‖ ^ 2]
    refine abs_norm_sum_sq_sub_le (I := S)
      (g := fun l ↦ M.starProjection (gnsVector ω (H.hopElement hr l.val)))
      (k := fun l l' ↦ ε * Real.exp (-(cubeNorm (l'.val.1 - l.val.1) / 8 : ℝ)))
      (fun l l' ↦ ?_) (fun l l' ↦ by rw [← cubeNorm_neg, neg_sub]) (fun l ↦ ?_) fun l ↦ a l.val
    · simpa only [Subtype.ext_iff] using h5 l.val l'.val
    · rw [← Finset.mul_sum, Finset.sum_coe_sort S fun l' ↦
        Real.exp (-(cubeNorm (l'.1 - l.val.1) / 8 : ℝ))]
      exact (mul_le_mul_of_nonneg_left (sum_links_exp_cubeNorm_le S l.val) hε).trans hε'
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h9 : Infinite (Fin d → ZMod 0) :=
    Infinite.of_injective (fun (z : ℤ) (_ : Fin d) ↦ (show ZMod 0 from z)) fun z z' hz ↦
      congrFun hz ⟨0, hd⟩
  have h7 := linearIndependent_of_norm_sum (hs.trans_le h3) h6
  exact ⟨hω, M, hM, z, h1, h2, h7, h3, h4, h6, not_finiteDimensional_of_linearIndependent h7 fun _ ↦
    M.starProjection_apply_mem _⟩

end IsQuarkSector

end MatterSites

end YangMills

end LGT

end
