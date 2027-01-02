/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkLimitState
import LGTLean.Net.VacuumLimitFullSpectrum
import LGTLean.Reduction.BandSectorGap
import LGTLean.Reduction.BandTransfer

/-!
# The spectrum of quarks at half filling on `ℤ^d`

Quarks at half filling on `ℤ^d` with one limit state `ω` of the ground states of tori
(`LGT.YangMills.MatterSites.IsQuarkSector.IsLimitState`). On every torus of even period let the
Hamiltonian have an isolated band above the ground state: for all couplings of size at most `θ`
there are eigenvalues within `δ` of `E_0 + λ`, and all others are at least `E_0 + γ`. Let the hop
along a link create from the ground state a vector with a component of size at least `c₀` in the
band (`LGT.YangMills.MatterSites.HasHopBand`).

`LGT.YangMills.MatterSites.IsQuarkSector.IsLimitState.spectrum`: **the spectrum of the generator of
the dynamics of the infinite lattice, in the Hilbert space of `ω`, is contained in
`{0} ∪ [λ - δ, λ + δ] ∪ [γ, ∞)`, and it contains a point of `[λ - δ, λ + δ]`.**

*Proof.* With the couplings of a cube only, the projection on the extended states of the cube
commutes with the Hamiltonian of the torus and preserves the band. So the part in the band of the
state created by a hop is an extended state of the cube, and it is moved to `ℤ^d` with the time
evolution (`LGT.exists_band_part`). The spectrum passes to the limit of large cubes
(`ManyBody.IsVacuumLimit.exists_mem_spectrumSet`, `ManyBody.IsVacuumLimit.notMem_spectrumSet`).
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

variable {d k : ℕ} {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ}
  {e : κ → ℝ} {M J θ gap lam δ γ c₀ : ℝ}

variable (b) in
/-- The hop along the link `l` with the amplitude one, and its adjoint. -/
abbrev linkHop (L d : ℕ) (r : (Fin d → ZMod L) ↪ ℕ) (l : (Fin d → ZMod L) × Fin d) :
    ConfigL2 (TorusSite L d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite L d) (κ × Finset n) :=
  latticeTerm b L d r (fun _ ↦ 0) (fun _ ↦ 1) (.inr l)

variable (b) in
/-- **A band above the ground state on all tori of even period**, for all couplings of size at most
`θ`: the energies of the band are within `δ` of `E_0 + λ`, the other energies are at least
`E_0 + γ`, and the hop along every link creates a component of size at least `c₀` in the band. -/
def HasHopBand (d : ℕ) (o : κ) (e : κ → ℝ) (M J θ lam δ γ c₀ : ℝ) : Prop :=
  ∀ {L : ℕ} [NeZero L], 3 ≤ L → ∀ (hL : 2 ∣ L) (c : ZMod 2) (r : (Fin d → ZMod L) ↪ ℕ)
    (β : PlaquetteIndex L d → ℂ) (t : (Fin d → ZMod L) × Fin d → ℂ), (∀ p, ‖β p‖ ≤ θ) →
      (∀ l, ‖t l‖ ≤ θ) → ∃ (m : ℕ) (Ψ : Fin (m + 1) → ConfigL2 (TorusSite L d) (κ × Finset n))
        (E : Fin (m + 1) → ℝ)
        (Φ : (Fin d → ZMod L) × Fin d → ConfigL2 (TorusSite L d) (κ × Finset n))
        (t' : Matrix ((Fin d → ZMod L) × Fin d) ((Fin d → ZMod L) × Fin d) ℂ),
        IsIsolatedBand (neutralSubspace b (hypercubicTorus L d) o (staggering hL c))
          (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
          (∑ i, latticeTerm b L d r β t i) Ψ E Φ t' (E 0 + γ) ∧
        (∀ k : Fin m, |E k.succ - E 0 - lam| ≤ δ) ∧
        ∀ l, c₀ ≤ ‖⟪Φ l, linkHop b L d r l (Ψ 0)⟫_ℂ‖

namespace IsQuarkSector

section Torus

variable {L : ℕ} [NeZero L] (H : IsQuarkSector b d f o e M J θ gap) (c : ZMod 2)
  (h : CubeFits k L) (hL : 2 ∣ L) {r' : (Fin d → ZMod L) ↪ ℕ}
  (hr' : ∀ v w, cubeNorm v < cubeNorm w → r' v < r' w) {β' : PlaquetteIndex L d → ℂ}
  {t' : (Fin d → ZMod L) × Fin d → ℂ}

include hr' in
/-- **The ground state of a cube with the band above it**, on a torus with the couplings of the cube
only. -/
theorem exists_cubeState_band (hL3 : 3 ≤ L) (hB : HasHopBand b d o e M J θ lam δ γ c₀)
    (hgδ : gap ≤ lam - δ) (hgγ : gap ≤ γ) (hβ : ∀ p, ‖β' p‖ ≤ θ) (ht : ∀ l, ‖t' l‖ ≤ θ) :
    ∃ (φ : ConfigL2 (CubeSite k d) (κ × Finset n)) (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 (TorusSite L d) (κ × Finset n)) (E : Fin (m + 1) → ℝ)
      (Φ : (Fin d → ZMod L) × Fin d → ConfigL2 (TorusSite L d) (κ × Finset n))
      (τ : Matrix ((Fin d → ZMod L) × Fin d) ((Fin d → ZMod L) × Fin d) ℂ),
      embedL2 (cubeConfig n h hL o c) φ = Ψ 0 ∧
      IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
        (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
        ((torusInteraction (d := d) H.unitary H.link r' β' t').hamiltonianOn
          (Finset.univ.map (cubeTerm h))) (Ψ 0) (E 0) gap ∧
      IsIsolatedBand (neutralSubspace b (hypercubicTorus L d) o (staggering hL c))
        (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
        ((torusInteraction (d := d) H.unitary H.link r' β' t').hamiltonianOn
          (Finset.univ.map (cubeTerm h))) Ψ E Φ τ (E 0 + γ) ∧
      (∀ k : Fin m, |E k.succ - E 0 - lam| ≤ δ) ∧
      ∀ l, c₀ ≤ ‖⟪Φ l, linkHop b L d r' l (Ψ 0)⟫_ℂ‖ := by
  set F : Finset (TorusTerm L d) := Finset.univ.map (cubeTerm h) with hF
  obtain ⟨m, Ψ, E, Φ, τ, h1, h2, h3⟩ := hB hL3 hL c r' (fun p ↦ if .inl p ∈ F then β' p else 0)
    (fun l ↦ if .inr l ∈ F then t' l else 0)
    (fun p ↦ by
      split_ifs
      exacts [hβ p, by rw [norm_zero]; exact H.coupling_nonneg])
    (fun l ↦ by
      split_ifs
      exacts [ht l, by rw [norm_zero]; exact H.coupling_nonneg])
  rw [sum_latticeTerm_restrict H.unitary H.link] at h1
  have hT := Interaction.isSelfAdjoint_hamiltonianOn
    (Φ := torusInteraction (d := d) H.unitary H.link r' β' t')
    (isSelfAdjoint_latticeTerm H.unitary H.link) F
  have hk : ∀ k, k ≠ 0 → E 0 + gap ≤ E k := fun k hk ↦ by
    obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk
    linarith [(abs_le.1 (h2 k')).1]
  have h4 := h1.isSectorGroundState hT (g := gap) (by linarith) hk
  obtain ⟨φ, hφ⟩ := H.exists_cubeState hL3 h hL c hr' hβ ht h4
  exact ⟨φ, m, Ψ, E, Φ, τ, hφ, h4, h1, h2, h3⟩

variable {r : (Fin d → ZMod 0) ↪ ℕ} (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w)
  {β : PlaquetteIndex 0 d → ℂ} {t : (Fin d → ZMod 0) × Fin d → ℂ}
  (hag : AgreesOnCube h β t β' t')

/-- The time evolution of `ℤ^d` with the couplings of a cube. -/
abbrev cubeFlow (k : ℕ) (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) :
    UnitaryFlow (ConfigL2 (TorusSite 0 d) (κ × Finset n)) :=
  propagatorFlow (tailEnergy (siteEnergies o e (staggering (dvd_zero 2) c) M J))
    (Interaction.isSelfAdjoint_hamiltonianOn
      (H.isUniform_infiniteInteraction hr β t hβ ht).isSelfAdjoint_term
        (Finset.univ.map (cubeTerm (k := k) cubeFits_zero)))

/-- The energy of the state without energy on `ℤ^d`, relative to the reference configuration. -/
abbrev vacuumShift (d : ℕ) (n : Type*) [Fintype n] (o : κ) (e : κ → ℝ) (M J : ℝ) (c : ZMod 2) :
    ℝ := tailEnergy (siteEnergies o e (staggering (dvd_zero 2) c) M J) (infiniteVacuum d n o c)

include hr hag in
/-- The interaction of the cube on the torus, in terms of the couplings of `ℤ^d`. -/
theorem containsBox_lift : ContainsBox (cubeConfig n h hL o c)
    (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
    (fun z ↦ ∑ c', siteEnergies o e
      (fun x ↦ staggering (dvd_zero 2) c (centredVertex cubeFits_zero x)) M J c' (z c'))
    ((torusInteraction (d := d) H.unitary H.link ((cubeLift d L).trans r) β' t').hamiltonianOn
      (Finset.univ.map (cubeTerm h)))
    (∑ i, boxTerm b k d ((centredVertex cubeFits_zero).trans r)
      (fun p ↦ β (centredPlaquette cubeFits_zero p))
        (fun l ↦ t (centredLink cubeFits_zero l)) i) := by
  have h1 := H.containsBox h hL c (rank_lift hr) β' t'
  rwa [rank_cube_lift, funext hag.plaquette, funext hag.hop] at h1

variable {m : ℕ} {Ψ : Fin (m + 1) → ConfigL2 (TorusSite L d) (κ × Finset n)} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin d → ZMod L) × Fin d → ConfigL2 (TorusSite L d) (κ × Finset n)}
  {τ : Matrix ((Fin d → ZMod L) × Fin d) ((Fin d → ZMod L) × Fin d) ℂ}
  (hI : IsIsolatedBand (neutralSubspace b (hypercubicTorus L d) o (staggering hL c))
    (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
    ((torusInteraction (d := d) H.unitary H.link ((cubeLift d L).trans r) β' t').hamiltonianOn
      (Finset.univ.map (cubeTerm h))) Ψ E Φ τ (E 0 + γ))
  (hE : ∀ k : Fin m, |E k.succ - E 0 - lam| ≤ δ)

include hr hag hI hE in
/-- **The distance of `μ` to the spectrum on `ℤ^d` with the couplings of a cube**, on the neutral
gauge-invariant states of the cube. -/
theorem mul_norm_le_cubeFlow (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) {μ s : ℝ} (hs : 0 ≤ s)
    (h0 : s ≤ |μ|) (hlam : ∀ x, |x - lam| ≤ δ → s ≤ |x - μ|) (hγ : μ + s ≤ γ)
    {u w : ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    (huw : (u, w) ∈ ((H.cubeFlow c hr k hβ ht).rotate
      (E 0 + vacuumShift d n o e M J c)).generator.graph)
    (hu : cubeProj (d := d) b o c k u = u) : s * ‖u‖ ≤ ‖w - (μ : ℂ) • u‖ := by
  have hb := H.containsBox_lift (k := k) c h hL hr hag
  have hT := Interaction.isSelfAdjoint_hamiltonianOn
    (Φ := torusInteraction (d := d) H.unitary H.link ((cubeLift d L).trans r) β' t')
    (isSelfAdjoint_latticeTerm H.unitary H.link) (Finset.univ.map (cubeTerm h))
  -- the vector is the extension of a neutral gauge-invariant state of the cube
  obtain ⟨χ, rfl, hχ⟩ : ∃ χ, embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) χ = u ∧
      χ ∈ neutralSubspace b (hypercubicOpen (2 * k + 1) d) o
        fun x ↦ staggering (dvd_zero 2) c (centredVertex cubeFits_zero x) :=
    ⟨_, hu, Submodule.starProjection_apply_mem _ _⟩
  have h1 := mem_generator_boxTransfer (j₁ := cubeConfig n cubeFits_zero (dvd_zero 2) o c)
    (d₂ := fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
    (j₂ := cubeConfig n h hL o c) _ hT (H.infiniteInteraction_cube c hr k) hb.apply
    (H.tailEnergy_cubeConfig c k) (a₂ := 0) (fun z ↦ (hb.energy z).trans (add_zero _).symm)
    (e₂ := E 0)
    (by ring) huw
  rw [boxTransfer_embedL2] at h1
  have h2 := hI.mul_norm_le hT hs (lam := μ) (by linarith) h1
    ((extend_mem_neutralSubspace_iff H.det H.constant H.left H.right H.unitary
      (isSublattice_cube h) (staggering_centredVertex hL c h) χ).2 hχ) (fun j _ ↦ ?_)
  · rw [LinearIsometry.norm_map] at h2 ⊢
    refine h2.trans ?_
    rw [← boxTransfer_embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c), ← map_smul, ← map_sub]
    exact norm_boxTransfer_le _ _ _
  · refine Fin.cases ?_ (fun j ↦ hlam _ (hE j)) j
    rwa [sub_self, zero_sub, abs_neg]

include hr hag hI hE in
/-- **The part in the band of the state created by a hop**, on `ℤ^d` with the couplings of a
cube. -/
theorem exists_band_part_cube (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) (hδ : 0 ≤ δ)
    (hδ₀ : δ < lam) (hδγ : lam + δ < γ) (hδc : ∀ l, c₀ ≤ ‖⟪Φ l, linkHop b L d
      ((cubeLift d L).trans r) l (Ψ 0)⟫_ℂ‖) {φ : ConfigL2 (CubeSite k d) (κ × Finset n)}
    (hφ : embedL2 (cubeConfig n h hL o c) φ = Ψ 0) (l : HypercubicOpenLink (2 * k + 1) d) :
    ∃ (B : Submodule ℂ (ConfigL2 (TorusSite 0 d) (κ × Finset n)))
      (v w : ConfigL2 (TorusSite 0 d) (κ × Finset n)),
      ((H.cubeFlow c hr k hβ ht).rotate (E 0 + vacuumShift d n o e M J c)).Preserves B ∧
      IsClosed (B : Set (ConfigL2 (TorusSite 0 d) (κ × Finset n))) ∧
      (v, w) ∈ ((H.cubeFlow c hr k hβ ht).rotate
        (E 0 + vacuumShift d n o e M J c)).generator.graph ∧ v ∈ B ∧
      (∀ x ∈ B, ⟪x, linkHop b 0 d r (centredLink cubeFits_zero l)
        (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ) - v⟫_ℂ = 0) ∧
      ‖w - (lam : ℂ) • v‖ ≤ δ * ‖v‖ ∧ c₀ ≤ ‖v‖ := by
  have hb := H.containsBox_lift (k := k) c h hL hr hag
  have hT := Interaction.isSelfAdjoint_hamiltonianOn
    (Φ := torusInteraction (d := d) H.unitary H.link ((cubeLift d L).trans r) β' t')
    (isSelfAdjoint_latticeTerm H.unitary H.link) (Finset.univ.map (cubeTerm h))
  set χ := boxTerm b k d ((centredVertex cubeFits_zero).trans r) (fun _ ↦ 0) (fun _ ↦ 1) (.inr l) φ
    with hχ
  have h1 : linkHop b 0 d r (centredLink cubeFits_zero l)
      (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ) =
        embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) χ :=
    (latticeTerm_extend H.unitary H.link hr cubeFits_zero _ (.inr l)).apply φ
  have h2 : linkHop b L d ((cubeLift d L).trans r) (centredLink h l) (Ψ 0) =
      embedL2 (cubeConfig n h hL o c) χ := by
    have h3 := (latticeTerm_extend (β := fun _ ↦ 0) (t := fun _ ↦ 1) H.unitary H.link (rank_lift hr)
      h (staggeredVacuum n _ o (staggering hL c)) (.inr l)).apply φ
    rw [rank_cube_lift] at h3
    rw [← hφ]
    exact h3
  have hgr : ∀ j : Fin m, _ := fun j ↦ hI.mem_graph hT j.succ
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨B, v, w, k1, k2, k3, k4, k5, k6, k7⟩ := exists_band_part
    (j₂ := cubeConfig n cubeFits_zero (dvd_zero 2) o c) hT
    (Interaction.isSelfAdjoint_hamiltonianOn
      (H.isUniform_infiniteInteraction hr β t hβ ht).isSelfAdjoint_term
        (Finset.univ.map (cubeTerm (k := k) cubeFits_zero)))
    hb.apply (H.infiniteInteraction_cube c hr k) (fun z ↦ (hb.energy z).trans (add_zero _).symm)
    (H.tailEnergy_cubeConfig c k) (e₁ := E 0) (e₂ := E 0 + vacuumShift d n o e M J c) (by ring)
    (G := Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ))
    (preserves_span_of_eigenvectors hgr)
    (fun ψ hψ ↦ hI.cut_mem hT hb.apply (fun ψ hψ ↦ cut_mem_neutralSubspace H.det H.constant H.left
      H.right H.unitary (isSublattice_cube h) hψ) (fun j ↦ by
        have h3 := abs_le.1 (hE j)
        exact ⟨by linarith, by linarith⟩) hψ)
    (fun v hv ↦ (hI.exists_apply hT hδ hE hv).imp fun _ h ↦ h.2) χ (u := Φ (centredLink h l))
    (by rw [← hI.span_eq]; exact Submodule.subset_span ⟨_, rfl⟩) (hI.frame_orthonormal.1 _)
  refine ⟨B, v, w, k1, k2, k3, k4, ?_, k6, ?_⟩
  · rw [h1]
    exact k5
  · rw [← h2] at k7
    exact (hδc _).trans k7

end Torus

/-! ### The infinite lattice -/

section Limit

variable (H : IsQuarkSector b d f o e M J θ gap) (c : ZMod 2) {r : (Fin d → ZMod 0) ↪ ℕ}
  (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {β : PlaquetteIndex 0 d → ℂ}
  {t : (Fin d → ZMod 0) × Fin d → ℂ}

/-- The neutral gauge-invariant states of a cube are preserved by the time evolution with the
couplings of the cube. -/
theorem preserves_cubeProj (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) (k : ℕ) (x : ℝ) :
    ((H.cubeFlow c hr k hβ ht).rotate x).Preserves (LinearMap.ker ((cubeProj (d := d) b o c k - 1 :
      ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)) :
        ConfigL2 (TorusSite 0 d) (κ × Finset n) →ₗ[ℂ]
          ConfigL2 (TorusSite 0 d) (κ × Finset n))) := by
  intro s y hy
  have hy' : cubeProj (d := d) b o c k y = y := sub_eq_zero.1 hy
  refine sub_eq_zero.2 ?_
  change cubeProj (d := d) b o c k _ = _
  rw [UnitaryFlow.rotate_apply, map_smul, propagatorFlow_apply,
    (H.isSector_cubeProj c k).propagator_apply _ (H.commute_cubeProj c hr hβ ht k), hy']
  rfl

/-- The hop along a link of `ℤ^d` as an element of the C*-algebra. -/
def hopElement (l : (Fin d → ZMod 0) × Fin d) : starQuasiLocal (H.isCommutantNet (r := r)) :=
  ⟨linkHop b 0 d r l, mem_starQuasiLocal_of_mem_region _
    (latticeTerm_mem_neutralNet H.left H.right H.unitary H.link hr (.inr l))⟩

/-- **The states of the cubes with their bands**: the ground states `φ_k` with the couplings of the
cubes, with the two properties of the Hamiltonians on `ℤ^d` that determine the spectrum in the
limit. -/
structure IsBandSequence (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) (lam δ γ c₀ : ℝ)
    (φ : ∀ k, ConfigL2 (CubeSite k d) (κ × Finset n)) (E : ℕ → ℝ) : Prop where
  /-- The ground states. -/
  cube : ∀ k, H.IsCubeState c (r := r) β t k (φ k) (E k)
  /-- The distance of a number to the spectrum. -/
  lower : ∀ k {μ s : ℝ}, 0 ≤ s → s ≤ |μ| → (∀ x, |x - lam| ≤ δ → s ≤ |x - μ|) → μ + s ≤ γ →
    ∀ {u w : ConfigL2 (TorusSite 0 d) (κ × Finset n)},
      (u, w) ∈ ((H.cubeFlow c hr k hβ ht).rotate
        (E k + vacuumShift d n o e M J c)).generator.graph →
      cubeProj (d := d) b o c k u = u → s * ‖u‖ ≤ ‖w - (μ : ℂ) • u‖
  /-- The part in the band of the state created by a hop. -/
  part : ∀ k (l : HypercubicOpenLink (2 * k + 1) d),
    ∃ (B : Submodule ℂ (ConfigL2 (TorusSite 0 d) (κ × Finset n)))
      (v w : ConfigL2 (TorusSite 0 d) (κ × Finset n)),
      ((H.cubeFlow c hr k hβ ht).rotate (E k + vacuumShift d n o e M J c)).Preserves B ∧
      IsClosed (B : Set (ConfigL2 (TorusSite 0 d) (κ × Finset n))) ∧
      (v, w) ∈ ((H.cubeFlow c hr k hβ ht).rotate
        (E k + vacuumShift d n o e M J c)).generator.graph ∧ v ∈ B ∧
      (∀ x ∈ B, ⟪x, linkHop b 0 d r (centredLink cubeFits_zero l)
        (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k)) - v⟫_ℂ = 0) ∧
      ‖w - (lam : ℂ) • v‖ ≤ δ * ‖v‖ ∧ c₀ ≤ ‖v‖

theorem exists_isBandSequence (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ)
    (hB : HasHopBand b d o e M J θ lam δ γ c₀) (hgδ : gap ≤ lam - δ) (hgγ : gap ≤ γ) (hδ : 0 ≤ δ)
    (hδγ : lam + δ < γ) : ∃ φ E, H.IsBandSequence c hr hβ ht lam δ γ c₀ φ E := by
  have hβ' : ∀ k p, ‖liftPlaquettes (2 * k + 4) β p‖ ≤ θ := fun k p ↦ hβ _
  have ht' : ∀ k l, ‖liftHops (2 * k + 4) t l‖ ≤ θ := fun k l ↦ ht _
  choose φ m Ψ E Φ τ hφ hg hI hE hc using fun k ↦ H.exists_cubeState_band c
    (cubeFits_two_mul_add k) (two_dvd_two_mul_add k) (rank_lift hr) (by omega) hB hgδ hgγ
      (hβ' k) (ht' k)
  have hag := fun k ↦ agreesOnCube_lift (cubeFits_two_mul_add k) β t
  refine ⟨φ, fun k ↦ E k 0, fun k ↦ ?_, fun k _ _ hs h0 hl hγ _ _ huw hu ↦ ?_, fun k l ↦ ?_⟩
  · rw [IsCubeState, hφ]
    exact hg k
  · exact H.mul_norm_le_cubeFlow c (cubeFits_two_mul_add k) (two_dvd_two_mul_add k) hr (hag k)
      (hI k) (hE k) hβ ht hs h0 hl hγ huw hu
  · exact H.exists_band_part_cube c (cubeFits_two_mul_add k) (two_dvd_two_mul_add k) hr (hag k)
      (hI k) (hE k) hβ ht hδ (by linarith [H.gap_pos]) hδγ (hc k) (hφ k) l

/-- The part of a vector in a subspace is not larger than the vector. -/
theorem norm_le_of_inner_sub_eq_zero {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {v x : 𝓗} (h : ⟪v, x - v⟫_ℂ = 0) : ‖v‖ ≤ ‖x‖ := by
  have h1 := norm_add_sq (𝕜 := ℂ) v (x - v)
  rw [h, add_sub_cancel, map_zero, mul_zero, add_zero] at h1
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖x - v‖]) (norm_nonneg _)

section Spectrum

variable {H} {hβ : ∀ p, ‖β p‖ ≤ θ} {ht : ∀ l, ‖t l‖ ≤ θ}
  {φ : ∀ k, ConfigL2 (CubeSite k d) (κ × Finset n)} {E : ℕ → ℝ}
  (hφ : H.IsBandSequence c hr hβ ht lam δ γ c₀ φ E)
  {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ}
  {δ' : Submodule ℂ (starQuasiLocal (H.isCommutantNet (r := r)) ×
    starQuasiLocal (H.isCommutantNet (r := r)))}
  {τ : ℝ → starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ]
    starQuasiLocal (H.isCommutantNet (r := r))}
  (hvac : IsVacuumLimit atTop (starQuasiLocal (H.isCommutantNet (r := r))).subtype ω τ
    (fun k ↦ embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k))
    fun k ↦ (H.cubeFlow c hr k hβ ht).rotate (E k + vacuumShift d n o e M J c))
  (hsym : IsSymmetricRelation ω δ')
  (hOC : ∀ p ∈ δ', ∀ᶠ k in atTop,
    ((starQuasiLocal (H.isCommutantNet (r := r))).subtype p.1
      (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k)),
    (starQuasiLocal (H.isCommutantNet (r := r))).subtype p.2
      (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k))) ∈
    ((H.cubeFlow c hr k hβ ht).rotate (E k + vacuumShift d n o e M J c)).generator.graph)
include hφ

/-- The spectrum of the limit is contained in `{0} ∪ [λ - δ, λ + δ] ∪ [γ, ∞)`. -/
theorem IsBandSequence.eq_zero_or {μ : ℝ}
    (hμ : (μ : ℂ) ∈ spectrumSet (hvac.isStateFlow hsym hOC).unitaryFlow.generator) :
    μ = 0 ∨ |μ - lam| ≤ δ ∨ γ ≤ μ := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨k0, k1, k2⟩ := hcon
  set s := min |μ| (min (|μ - lam| - δ) (γ - μ)) with hsdef
  have hs0 : 0 < s := lt_min (abs_pos.2 k0) (lt_min (by linarith) (by linarith))
  refine hvac.notMem_spectrumSet hsym hOC (dense_gnsVector_region ω) hs0
    (F := fun k ↦ LinearMap.ker ((cubeProj (d := d) b o c k - 1 :
      ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)) :
        ConfigL2 (TorusSite 0 d) (κ × Finset n) →ₗ[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)))
    (.of_forall fun k ↦ ⟨H.preserves_cubeProj c hr hβ ht k _,
      (cubeProj (d := d) b o c k - 1).isClosed_ker, fun u w huw hu ↦ ?_⟩) (fun X ⟨Y, hX⟩ ↦ ?_) hμ
  · refine hφ.lower k hs0.le (min_le_left _ _) (fun x hx ↦ ?_) ?_ huw (sub_eq_zero.1 hu)
    · have k3 := (min_le_right |μ| (min (|μ - lam| - δ) (γ - μ))).trans (min_le_left _ _)
      have k4 := abs_sub_le μ x lam
      rw [abs_sub_comm μ x] at k4
      linarith
    · have k3 := (min_le_right |μ| (min (|μ - lam| - δ) (γ - μ))).trans (min_le_right _ _)
      linarith
  · obtain ⟨M', hM'⟩ := exists_siteNorm_le Y
    filter_upwards [eventually_ge_atTop (M' + 1)] with k hk
    exact sub_eq_zero.2 ((hφ.cube k).cubeProj_apply c hr hX hM' hk)

/-- The spectrum of the limit contains a point close to `λ`. -/
theorem IsBandSequence.exists_mem [Nonempty n] (hd : 0 < d) (hδ : 0 ≤ δ) (hc₀ : 0 < c₀) {s' : ℝ}
    (hs' : δ / (c₀ / (2 * Fintype.card n)) < s') : ∃ x : ℝ,
      (x : ℂ) ∈ spectrumSet (hvac.isStateFlow hsym hOC).unitaryFlow.generator ∧
        |x - lam| ≤ s' := by
  set l₀ : (Fin d → ZMod 0) × Fin d := (0, ⟨0, hd⟩) with hl₀
  have hn : (0 : ℝ) < 2 * Fintype.card n := by positivity
  have hnorm : ‖linkHop (n := n) b 0 d r l₀‖ ≤ 2 * Fintype.card n := by
    have h2 := norm_latticeTerm_le (r := r) (β := fun _ ↦ 0) (t := fun _ ↦ 1) (θ := 1) H.unitary
      H.link (fun _ ↦ by simp) (fun _ ↦ by simp) (.inr l₀)
    rwa [mul_one] at h2
  have hlink : ∀ k, 1 ≤ k → ∃ l, centredLink (d := d) (cubeFits_zero (n := k)) l = l₀ :=
    fun k hk ↦ by
      obtain ⟨i, hi⟩ := exists_cubeTerm (k := k) cubeFits_zero (i := .inr l₀) (by
        change cubeNorm (0 : Fin d → ZMod 0) + 1 ≤ k
        rw [show cubeNorm (0 : Fin d → ZMod 0) = 0 by simp [cubeNorm]]
        omega)
      rcases i with p | l
      · cases hi
      · exact ⟨l, Sum.inr_injective hi⟩
  refine hvac.exists_mem_spectrumSet hsym hOC (X := H.hopElement hr l₀) (fun h0 ↦ ?_) hδ
    (c := c₀ / (2 * Fintype.card n)) (by positivity) hs' ?_
  · have h2 := hvac.tendsto_norm_apply (H.hopElement hr l₀)
    rw [h0, norm_zero] at h2
    refine hc₀.not_ge (ge_of_tendsto h2 ?_)
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨l, hl⟩ := hlink k hk
    obtain ⟨B, v, w, -, -, -, k4, k5, -, k7⟩ := hφ.part k l
    rw [hl] at k5
    exact k7.trans (norm_le_of_inner_sub_eq_zero (k5 v k4))
  · filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨l, hl⟩ := hlink k hk
    obtain ⟨B, v, w, k1, k2, k3, k4, k5, k6, k7⟩ := hφ.part k l
    rw [hl] at k5
    refine ⟨B, v, w, k1, k2, k3, k4, k5, k6, ?_⟩
    have h2 := (linkHop (n := n) b 0 d r l₀).le_opNorm
      (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k))
    rw [show ‖embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k)‖ = 1 from
      hvac.norm_eq_one k, mul_one] at h2
    calc _ ≤ c₀ / (2 * Fintype.card n) * (2 * Fintype.card n) :=
          mul_le_mul_of_nonneg_left (h2.trans hnorm) (by positivity)
      _ = c₀ := div_mul_cancel₀ _ hn.ne'
      _ ≤ _ := k7

end Spectrum

/-- **A band in the spectrum of the infinite lattice.** The dynamics is implemented by a unitary
group in the Hilbert space of `ω`, and the spectrum of its generator is contained in
`{0} ∪ [λ - δ, λ + δ] ∪ [γ, ∞)` and contains a point of `[λ - δ, λ + δ]`. -/
def HasBandSpectrum (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ)
    (ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ) (lam δ γ : ℝ) : Prop :=
  ∃ hω : IsStateFlow ω fun s ↦ (StarAlgHom.ofClass (limitDynamics H.isCommutantNet
      (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c).isOnSite s) :
        starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] _).toAlgHom.toLinearMap,
    (∀ z ∈ spectrumSet hω.unitaryFlow.generator,
      z = 0 ∨ ∃ x : ℝ, z = x ∧ (|x - lam| ≤ δ ∨ γ ≤ x)) ∧
    ∃ x : ℝ, (x : ℂ) ∈ spectrumSet hω.unitaryFlow.generator ∧ |x - lam| ≤ δ

/-- **The spectrum of quarks at half filling on the infinite lattice.** Let the Hamiltonians of all
tori of even period have a band within `δ` of the energy `λ` above the ground state, and all other
energies at least `γ` above it (`LGT.YangMills.MatterSites.HasHopBand`). Then the infinite lattice
has this band in its spectrum (`LGT.YangMills.MatterSites.IsQuarkSector.HasBandSpectrum`). -/
theorem IsLimitState.spectrum [Countable κ] [Nonempty n] {H : IsQuarkSector b d f o e M J θ gap}
    {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ} {hβ : ∀ p, ‖β p‖ ≤ θ}
    {ht : ∀ l, ‖t l‖ ≤ θ} (h : H.IsLimitState c hr ω hβ ht) (hd : 0 < d)
    (hB : HasHopBand b d o e M J θ lam δ γ c₀) (hgδ : gap ≤ lam - δ) (hgγ : gap ≤ γ) (hδ : 0 ≤ δ)
    (hδγ : lam + δ < γ) (hc₀ : 0 < c₀)
    (hδc : δ / (c₀ / (2 * Fintype.card n)) < min lam (γ - lam)) :
    H.HasBandSpectrum c hr hβ ht ω lam δ γ := by
  obtain ⟨hω, -⟩ := h.isGappedOperator
  refine ⟨hω, ?_⟩
  classical
  obtain ⟨φ, E, hφ⟩ := H.exists_isBandSequence c hr hβ ht hB hgδ hgγ hδ hδγ
  have hs := H.isLocalVacuumSequence c hr hd hβ ht hφ.cube
  obtain ⟨ω₀, h1, hω₀⟩ := hs.exists_state (H.isCommutantNet (r := r))
  obtain rfl := h.unique c hr (H.isLimitState_of_isCubeState c hr hd hβ ht hφ.cube h1 hω₀)
  have hΦ := H.isUniform_infiniteInteraction hr β t hβ ht
  have hloc := H.hasLocalParts (r := r) c
  have hvac := hs.isVacuumLimit hΦ hloc hω₀
  have hsym := hs.isSymmetricRelation hΦ hloc hω₀
  have hOC := fun p (hp : p ∈ boundedCommutators (H.infiniteInteraction hr β t)
    (tailEnergy (siteEnergies o e (staggering (dvd_zero 2) c) M J)) H.isCommutantNet) ↦
      hs.eventually_mem_generator_graph hΦ hp
  have hex : ∀ x : ℝ, (x : ℂ) ∈ spectrumSet hω.unitaryFlow.generator →
      x = 0 ∨ |x - lam| ≤ δ ∨ γ ≤ x := fun μ hμ ↦ hφ.eq_zero_or c hr hvac hsym hOC hμ
  constructor
  · intro z hz
    have h2 := im_eq_zero_of_mem_spectrumSet hω.unitaryFlow.isSelfAdjoint_generator hz
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext rfl h2⟩
    rcases hex x hz with h3 | h3
    · exact .inl (by rw [h3, Complex.ofReal_zero])
    · exact .inr ⟨x, rfl, h3⟩
  obtain ⟨s', hs', hs''⟩ := exists_between hδc
  obtain ⟨x, hx, hxs⟩ := hφ.exists_mem c hr hvac hsym hOC hd hδ hc₀ hs'
  obtain ⟨k3, k4⟩ := abs_le.1 hxs
  obtain ⟨k5, k6⟩ := lt_min_iff.1 hs''
  refine ⟨x, hx, ?_⟩
  rcases hex x hx with h2 | h2 | h2
  · linarith
  · exact h2
  · linarith

end Limit

end IsQuarkSector

end MatterSites

end YangMills

end LGT

end
