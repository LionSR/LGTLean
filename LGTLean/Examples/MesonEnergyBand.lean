/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HoppingBand
import LGTLean.Examples.MesonInfiniteHopping
import LGTLean.Examples.TranslationGroup

/-!
# The energy band of a meson on the infinite lattice

`SU(N)` with heavy quarks at half filling at strong coupling on `ℤ^D`, `D ≥ 1`, with couplings that
are invariant under the translations by the vectors of an even coordinate sum, hopping amplitudes
`|t_l| = θ` of any phases, and plaquettes `|β_p| ≤ B θ² / a`.

`LGT.YangMills.exists_meson_energy_band`: the spectrum of the Hamiltonian of the infinite lattice
contains the interval

`[m + 2 D θ² / ε + κ, m + 4 D θ² / ε - κ]`, `κ = K θ³ / a²`,

with the energy `ε = (2 ρ + C_F) a` of a quark, a hole and one flux quantum, and `m` the mass
`LGT.YangMills.mesonMass` of the lightest meson to the second order. For small `θ / a` its length is
of the order `θ² / a`. So **the energies of one meson form a band**, and not only a level of
infinite multiplicity: the energy depends on the momentum. The quadratic forms of the Bloch matrices
are treated in `LGTLean/Examples/HoppingBand.lean`.

**Limits.** Strong coupling, heavy quarks, a fixed lattice spacing. The interval is a part of the
band: the lower energies, and the energy as a function of the momentum, are not stated.
-/

open Filter Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap Topology
open scoped ComplexOrder lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

open LocalNet UniformTrotter

namespace YangMills

open RepFunctions GaugeSystem MatterSites IsQuarkSector FermionFock

/-- The phase of the hopping amplitude. -/
def hopPhase {D : ℕ} (θ : ℝ) (c : ZMod 2) (t : (Fin D → ZMod 0) × Fin D → ℂ)
    (l : (Fin D → ZMod 0) × Fin D) : ℂ :=
  ((θ⁻¹ : ℝ) : ℂ) * hopAmplitude (hypercubicTorus 0 D) (staggering (dvd_zero 2) c) t l

section Phase

variable {D : ℕ} {θ : ℝ} {c : ZMod 2} {t : (Fin D → ZMod 0) × Fin D → ℂ} (hθ : 0 < θ)
  (ht : ∀ l, ‖t l‖ = θ)
include hθ ht

theorem conj_hopPhase_mul (l : (Fin D → ZMod 0) × Fin D) :
    (starRingEnd ℂ) (hopPhase θ c t l) *
      hopAmplitude (hypercubicTorus 0 D) (staggering (dvd_zero 2) c) t l = θ := by
  have h1 : ‖hopAmplitude (hypercubicTorus 0 D) (staggering (dvd_zero 2) c) t l‖ = θ :=
    (norm_hopAmplitude l).trans (ht l)
  rw [hopPhase, map_mul, Complex.conj_ofReal, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, h1, ← Complex.ofReal_mul]
  congr 1
  field_simp

theorem hopPhase_mul_star (l : (Fin D → ZMod 0) × Fin D) :
    hopPhase θ c t l *
      star (hopAmplitude (hypercubicTorus 0 D) (staggering (dvd_zero 2) c) t l) = θ := by
  have h1 := congrArg (starRingEnd ℂ) (conj_hopPhase_mul (c := c) hθ ht l)
  rwa [map_mul, Complex.conj_conj, Complex.conj_ofReal] at h1

theorem norm_hopPhase (l : (Fin D → ZMod 0) × Fin D) : ‖hopPhase θ c t l‖ = 1 := by
  rw [hopPhase, norm_mul, Complex.norm_real, norm_hopAmplitude, ht, norm_inv,
    Real.norm_of_nonneg hθ.le, inv_mul_cancel₀ hθ.ne']

theorem conj_hopPhase_self (l : (Fin D → ZMod 0) × Fin D) :
    (starRingEnd ℂ) (hopPhase θ c t l) * hopPhase θ c t l = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_hopPhase hθ ht]
  simp

/-- **The phases drop out of the second order**, after a change of the phases of the frame. -/
theorem conj_hopPhase_mul_mesonHopping {N : ℕ} {ρ a : ℝ} (l l' : (Fin D → ZMod 0) × Fin D) :
    (starRingEnd ℂ) (hopPhase θ c t l) * hopPhase θ c t l' * mesonHopping N ρ a θ c t l l' =
      ((θ ^ 2 / bareMesonMass N ρ a : ℝ) : ℂ) * (commonEnds (hypercubicTorus 0 D)
        (staggering (dvd_zero 2) c) l l' : ℂ) +
          if l = l' then ((mesonShift N D ρ a θ : ℝ) : ℂ) else 0 := by
  have k1 := conj_hopPhase_mul (c := c) hθ ht l
  have k2 := hopPhase_mul_star (c := c) hθ ht l'
  rw [mesonHopping, mul_add]
  congr 1
  · calc _ = ((bareMesonMass N ρ a : ℝ) : ℂ)⁻¹ * ((starRingEnd ℂ) (hopPhase θ c t l) *
          hopAmplitude (hypercubicTorus 0 D) (staggering (dvd_zero 2) c) t l) *
        (hopPhase θ c t l' *
          star (hopAmplitude (hypercubicTorus 0 D) (staggering (dvd_zero 2) c) t l')) *
        (commonEnds (hypercubicTorus 0 D) (staggering (dvd_zero 2) c) l l' : ℂ) := by ring
      _ = _ := by rw [k1, k2]; push_cast; ring
  · split_ifs with hl
    · rw [← hl, conj_hopPhase_self hθ ht, one_mul]
    · rw [mul_zero]

omit hθ ht in
theorem hopPhase_shift {v : Fin D → ZMod 0} (hv : hypercubicParity (dvd_zero 2) v = 0)
    (htv : ∀ l, t (torusLinkShift v l) = t l) (l : (Fin D → ZMod 0) × Fin D) :
    hopPhase θ c t (torusLinkShift v l) = hopPhase θ c t l := by
  have h1 : staggering (dvd_zero 2) c ((hypercubicTorus 0 D).src (torusLinkShift v l)) =
      staggering (dvd_zero 2) c ((hypercubicTorus 0 D).src l) := by
    change staggering (dvd_zero 2) c (l.1 + v) = staggering (dvd_zero 2) c l.1
    rw [staggering, staggering, hypercubicParity_add, hv, add_zero]
  rw [hopPhase, hopPhase, hopAmplitude, hopAmplitude, h1, htv]

end Phase

/-- **The energies of the band of a meson**, for vectors `x_l` of any Hilbert space with the matrix
elements of the second order. -/
theorem mem_spectrumSet_of_mesonHopping {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {N D : ℕ} [NeZero D] {U : UnitaryFlow E} {ρ a θ z n₀ ε₁ ε₂ e : ℝ}
    {c : ZMod 2} {t : (Fin D → ZMod 0) × Fin D → ℂ} (hθ : 0 < θ) (ht : ∀ l, ‖t l‖ = θ)
    (hm : 0 < bareMesonMass N ρ a) (hn₀ : 0 < n₀) (h4 : n₀ ≤ z) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {x y : (Fin D → ZMod 0) × Fin D → E} (hxy : ∀ l, (x l, y l) ∈ U.generator.graph)
    (hyS : ∀ l, y l ∈ (Submodule.span ℂ (Set.range x)).topologicalClosure)
    (h6 : ∀ l l', ‖⟪x l, x l'⟫_ℂ - if l = l' then (z : ℂ) else 0‖ ≤
      ε₁ * Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)))
    (h7 : ∀ l l', ‖⟪x l, y l' - ((bareMesonMass N ρ a : ℝ) : ℂ) • x l'⟫_ℂ -
      (z : ℂ) * mesonHopping N ρ a θ c t l l'‖ ≤
        ε₂ * Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)))
    (hW : ∀ v : Fin D → ZMod 0, hypercubicParity (dvd_zero 2) v = 0 →
      (∀ l, t (torusLinkShift v l) = t l) ∧ ∃ W : E ≃ₗᵢ[ℂ] E,
        (∀ s x, W (U s x) = U s (W x)) ∧ ∀ l, W (x l) = x (torusLinkShift v l))
    (hsmall : ε₁ * latticeLinkMass D < n₀)
    (hE₁ : 4 * (ε₂ + |e - bareMesonMass N ρ a| * ε₁) * latticeLinkMass D ≤
      n₀ * (e - (mesonMass N D ρ a θ + 2 * D * (θ ^ 2 / bareMesonMass N ρ a))))
    (hE₂ : 4 * (ε₂ + |e - bareMesonMass N ρ a| * ε₁) * latticeLinkMass D <
      n₀ * (mesonMass N D ρ a θ + 4 * D * (θ ^ 2 / bareMesonMass N ρ a) - e)) :
    (e : ℂ) ∈ spectrumSet U.generator := by
  have hz : 0 < z := hn₀.trans_le h4
  set u := hopPhase θ c t with hu
  have hu1 : ∀ l, ‖u l‖ = 1 := norm_hopPhase hθ ht
  have hu0 : ∀ l, u l ≠ 0 := fun l h0 ↦ by simpa [h0] using hu1 l
  have huu : ∀ l, (starRingEnd ℂ) (u l) * u l = 1 := conj_hopPhase_self hθ ht
  have hexp : ∀ l l' : (Fin D → ZMod 0) × Fin D, Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)) =
      Real.exp (-(1 / 8 * (cubeNorm (l'.1 - l.1) : ℝ))) := fun l l' ↦ by
    congr 1
    ring
  have hspan : Submodule.span ℂ (Set.range fun l ↦ u l • x l) = Submodule.span ℂ (Set.range x) :=
    le_antisymm (Submodule.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))) (Submodule.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      have h8 := Submodule.smul_mem (Submodule.span ℂ (Set.range fun l ↦ u l • x l)) (u l)⁻¹
        (Submodule.subset_span ⟨l, rfl⟩)
      rwa [inv_smul_smul₀ (hu0 l)] at h8))
  refine mem_spectrumSet_of_linkHopping (U := U) (F := fun l ↦ u l • x l) (Y := fun l ↦ u l • y l)
    (fun l ↦ U.generator.graph.smul_mem (u l) (hxy l)) (fun l ↦ ?_) (fun v hv ↦ ?_) (c := c)
    (z := z) (h := θ ^ 2 / bareMesonMass N ρ a) (σ := mesonShift N D ρ a θ)
    (lam := bareMesonMass N ρ a) (ε₁ := ε₁) (ε₂ := ε₂) hz (by positivity) hε₁ hε₂ (fun l l' ↦ ?_)
    (fun l l' ↦ ?_) (hsmall.trans_le h4) (hE₁.trans ?_) (hE₂.trans_le ?_)
  · have h9 := (Submodule.span ℂ (Set.range x)).topologicalClosure.smul_mem (u l) (hyS l)
    rw [← hspan] at h9
    exact h9
  · obtain ⟨htv, W, hWU, hWh⟩ := hW v hv
    refine ⟨W, hWU, fun l ↦ ?_⟩
    have h8 : u (torusLinkShift v l) = u l := hopPhase_shift hv htv l
    rw [map_smul, h8]
    congr 1
    exact hWh l
  · have h8 : ⟪u l • x l, u l' • x l'⟫_ℂ - (if l = l' then (z : ℂ) else 0) =
        (starRingEnd ℂ) (u l) * u l' * (⟪x l, x l'⟫_ℂ - if l = l' then (z : ℂ) else 0) := by
      rw [inner_smul_left, inner_smul_right, mul_sub, ← mul_assoc]
      congr 1
      split_ifs with hl
      · rw [← hl, huu, one_mul]
      · rw [mul_zero]
    rw [h8, norm_mul, norm_mul, RCLike.norm_conj, hu1, hu1, one_mul, one_mul, ← hexp]
    exact h6 l l'
  · have h8 := h7 l l'
    have h9 : ⟪u l • x l, u l' • y l' - ((bareMesonMass N ρ a : ℝ) : ℂ) • u l' • x l'⟫_ℂ -
        z * (((θ ^ 2 / bareMesonMass N ρ a : ℝ) : ℂ) * (commonEnds (hypercubicTorus 0 D)
          (staggering (dvd_zero 2) c) l l' : ℂ) +
            if l = l' then ((mesonShift N D ρ a θ : ℝ) : ℂ) else 0) =
        (starRingEnd ℂ) (u l) * u l' *
          (⟪x l, y l' - ((bareMesonMass N ρ a : ℝ) : ℂ) • x l'⟫_ℂ -
            z * mesonHopping N ρ a θ c t l l') := by
      have k3 := conj_hopPhase_mul_mesonHopping (N := N) (ρ := ρ) (a := a) (c := c) hθ ht l l'
      rw [smul_comm _ (u l'), ← smul_sub, inner_smul_left, inner_smul_right, ← k3]
      ring
    rw [h9, norm_mul, norm_mul, RCLike.norm_conj, hu1, hu1, one_mul, one_mul, ← hexp]
    exact h8
  · have h8 : 0 ≤ 4 * (ε₂ + |e - bareMesonMass N ρ a| * ε₁) * latticeLinkMass D :=
      mul_nonneg (by positivity) latticeLinkMass_nonneg
    have h9 := nonneg_of_mul_nonneg_right (h8.trans hE₁) hn₀
    rw [mesonMass] at h9 ⊢
    exact mul_le_mul_of_nonneg_right h4 h9
  · have h8 : 0 ≤ 4 * (ε₂ + |e - bareMesonMass N ρ a| * ε₁) * latticeLinkMass D :=
      mul_nonneg (by positivity) latticeLinkMass_nonneg
    have h9 := pos_of_mul_pos_right (h8.trans_lt hE₂) hn₀.le
    rw [mesonMass] at h9 ⊢
    exact mul_le_mul_of_nonneg_right h4 h9.le

namespace MatterSites.IsQuarkSector

variable {N : ℕ} {D : ℕ} {G : Type*} [Group G] {D₀ : G →* Matrix (Fin N) (Fin N) ℂ} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {o : κ} {f : κ → ℕ} {e : κ → ℝ} {M J θ gap : ℝ}
  (H : IsQuarkSector b D f o e M J θ gap) {r : (Fin D → ZMod 0) ↪ ℕ}

/-- **An interval in the spectrum**: the dynamics is implemented by a unitary group in the Hilbert
space of `ω`, and the spectrum of its generator contains the interval `[E₁, E₂]`. -/
def HasEnergyInterval (c : ZMod 2) (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w)
    {β : PlaquetteIndex 0 D → ℂ} {t : (Fin D → ZMod 0) × Fin D → ℂ} (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ l, ‖t l‖ ≤ θ) (ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ)
    (E₁ E₂ : ℝ) : Prop :=
  ∃ hω : IsStateFlow ω fun s ↦ (StarAlgHom.ofClass (limitDynamics H.isCommutantNet
      (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c).isOnSite s) :
        starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] _).toAlgHom.toLinearMap,
    ∀ E : ℝ, E₁ ≤ E → E ≤ E₂ → (E : ℂ) ∈ spectrumSet hω.unitaryFlow.generator

/-- **The interval of energies from the spectral subspace of one meson**, for the limit state. -/
theorem HasHopping.hasEnergyInterval [NeZero N] [NeZero D] {H : IsQuarkSector b D f o e M J θ gap}
    {c : ZMod 2} {hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w}
    {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ} {ρ a : ℝ}
    {β : PlaquetteIndex 0 D → ℂ} {t : (Fin D → ZMod 0) × Fin D → ℂ} {hβ : ∀ p, ‖β p‖ ≤ θ}
    {ht : ∀ l, ‖t l‖ ≤ θ} (hω : H.IsLimitState c hr ω hβ ht) (hθ : 0 < θ) (ht' : ∀ l, ‖t l‖ = θ)
    (hβv : ∀ v, hypercubicParity (dvd_zero 2) v = 0 → ∀ p, β (plaquetteShift v p) = β p)
    (htv : ∀ v, hypercubicParity (dvd_zero 2) v = 0 → ∀ l, t (torusLinkShift v l) = t l)
    (hm : 0 < bareMesonMass N ρ a) {lam δ γ ε₁ ε₂ E₁ E₂ : ℝ}
    (hlam : lam = bareMesonMass N ρ a) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h : H.HasHopping c hr hβ ht ω lam δ γ ε₁ ε₂ (mesonHopping N ρ a θ c t))
    (hsmall : ε₁ * latticeLinkMass D < (N : ℝ) / 4)
    (hE : ∀ E, E₁ ≤ E → E ≤ E₂ →
      4 * (ε₂ + |E - bareMesonMass N ρ a| * ε₁) * latticeLinkMass D ≤
        (N : ℝ) / 4 * (E - (mesonMass N D ρ a θ + 2 * D * (θ ^ 2 / bareMesonMass N ρ a))) ∧
      4 * (ε₂ + |E - bareMesonMass N ρ a| * ε₁) * latticeLinkMass D <
        (N : ℝ) / 4 * (mesonMass N D ρ a θ + 4 * D * (θ ^ 2 / bareMesonMass N ρ a) - E)) :
    H.HasEnergyInterval c hr hβ ht ω E₁ E₂ := by
  subst hlam
  obtain ⟨hU, S, hS, z, h1, h2, h3, h4, -, h6, h7⟩ := h
  rw [Fintype.card_fin] at h4
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  choose y hyS hxy hyn using fun l : (Fin D → ZMod 0) × Fin D ↦
    h2 (S.starProjection (gnsVector ω (H.hopElement hr l))) (S.starProjection_apply_mem _)
  refine ⟨hU, fun E hE₁ hE₂ ↦ mem_spectrumSet_of_mesonHopping (c := c) (t := t) hθ ht' hm
    (by positivity) h4 hε₁ hε₂ hxy (fun l ↦ ?_) h6 (fun l l' ↦ h7 l l' _ _ (hxy l') rfl)
    (fun v hv ↦ ⟨htv v hv, hω.translationUnitary hv (hβv v hv) (htv v hv),
      hω.translationUnitary_unitaryFlow hv (hβv v hv) (htv v hv) hU, fun l ↦ ?_⟩)
    hsmall (hE E hE₁ hE₂).1 (hE E hE₁ hE₂).2⟩
  · rw [h3]
    exact hyS l
  · exact hω.translationUnitary_starProjection hv (hβv v hv) (htv v hv) h1 l

end MatterSites.IsQuarkSector

/-! ### The theorem -/

/-- The shift of the mass is of the order `θ² / a`. -/
theorem mesonShift_eq (N D : ℕ) (ρ θ a : ℝ) :
    mesonShift N D ρ a θ = mesonShift N D ρ 1 1 * (θ ^ 2 / a) := by
  have h1 : bareMesonMass N ρ a = a * bareMesonMass N ρ 1 := by
    rw [bareMesonMass, bareMesonMass]
    ring
  have h2 : doublePairEnergy N (ρ * a) a (fundamentalCasimir (Fin N)) =
      a * doublePairEnergy N (ρ * 1) 1 (fundamentalCasimir (Fin N)) := by
    rw [doublePairEnergy, doublePairEnergy]
    ring
  rw [mesonShift, mesonShift, h1, h2, ← div_div, ← div_div, div_right_comm _ a,
    div_right_comm _ a]
  ring

/-- The errors in the interval of energies are smaller than the distance from its ends. -/
private theorem interval_bounds {n₀ K K₃ L q w x lo hi E : ℝ} (hn₀ : 1 / 2 ≤ n₀) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hq : 0 < q) (hw : 0 < w) (hx : |x| ≤ K₃ * w)
    (h1 : lo + (8 * (K + K₃ * K) * L + 1) * (q * w) ≤ E)
    (h2 : E ≤ hi - (8 * (K + K₃ * K) * L + 1) * (q * w)) :
    4 * (K * (q * w) + |x| * (K * q)) * L ≤ n₀ * (E - lo) ∧
      4 * (K * (q * w) + |x| * (K * q)) * L < n₀ * (hi - E) := by
  have hy : 0 < q * w := by positivity
  have hK₃ : 0 ≤ K₃ := by
    by_contra! h
    nlinarith [abs_nonneg x]
  have h3 : 4 * (K * (q * w) + |x| * (K * q)) * L ≤ 4 * (K + K₃ * K) * L * (q * w) := by
    calc _ ≤ 4 * (K * (q * w) + K₃ * w * (K * q)) * L := by gcongr
      _ = _ := by ring
  have h4 : 0 ≤ 4 * (K + K₃ * K) * L * (q * w) := by positivity
  constructor <;> nlinarith

/-- **The energies of a meson form a band.** Let `N ≥ 2`, `D ≥ 1`,
`(N + 1) / (4 N) < ρ < (3 / 2) C_F` and `B > 0`. There are an orthonormal basis `b` of the functions
of a link and numbers `x₀, K > 0`, which depend on `N`, `D`, `ρ` and `B` only, with the following
property. Let `0 < a`, `0 < θ ≤ x₀ a`, let the hopping amplitudes on the links of `ℤ^D` have the
absolute value `|t_l| = θ`, let `|β_p| ≤ B θ² / a` for the plaquettes, and let both be invariant
under the translations by the vectors of an even coordinate sum. Let `ω` be the limit state of the
ground states of the tori and `H` the generator of the dynamics in its Hilbert space. With
`ε = (2 ρ + C_F) a` and the mass `m` of `LGT.YangMills.mesonMass`, **every number `E` with**

`m + 2 D θ² / ε + K θ³ / a² ≤ E ≤ m + 4 D θ² / ε - K θ³ / a²`

**is in the spectrum of `H`**. Here `K θ³ / a² ≤ (D / 2) θ² / ε`, so the length of the interval is
at least `D θ² / ε`. The predicate is
`LGT.YangMills.MatterSites.IsQuarkSector.HasEnergyInterval`. -/
theorem exists_meson_energy_band {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
    (hT : IsColourBasis T) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ} (hρ : (N + 1 : ℝ) / (4 * N) < ρ)
    (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) {B : ℝ} (hB : 0 < B) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ)
      (f : κ → ℕ), IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∃ x₀ K K₀ : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K₀ ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a →
        K * (θ ^ 3 / a ^ 2) ≤ D / 2 * (θ ^ 2 / bareMesonMass N ρ a) ∧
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
            H.HasEnergyInterval c hr hβ ht ω
              (mesonMass N D ρ a θ + 2 * D * (θ ^ 2 / bareMesonMass N ρ a) + K * (θ ^ 3 / a ^ 2))
              (mesonMass N D ρ a θ + 4 * D * (θ ^ 2 / bareMesonMass N ρ a) -
                K * (θ ^ 3 / a ^ 2)) := by
  obtain ⟨κ, b, ev, o, f, hb, x₀, K, K₀, g, hx₀, hK, hK₀, -, h⟩ :=
    exists_meson_infinite_hopping hN μ hT hD hρ hρ' hB
  have : NeZero D := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hC0 : 0 < fundamentalCasimir (Fin N) := by linarith
  set ε₀ := bareMesonMass N ρ 1 with hε₀
  have hε₀' : 0 < ε₀ := by rw [hε₀, bareMesonMass]; positivity
  have hε : ∀ a, bareMesonMass N ρ a = a * ε₀ := fun a ↦ by
    rw [hε₀, bareMesonMass, bareMesonMass]; ring
  set L := latticeLinkMass D with hL
  have hL0 : 0 ≤ L := latticeLinkMass_nonneg
  set K₃ := |mesonShift N D ρ 1 1| + 4 * D / ε₀ with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  set K' := 8 * (K + K₃ * K) * L + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  refine ⟨κ, b, ev, o, f, hb, min x₀ (min (1 / (4 * (K * L + 1))) (D / (2 * K' * ε₀))), K', K₀,
    lt_min hx₀ (lt_min (by positivity) (by positivity)), hK'0, hK₀, fun {a θ} ha hθ hle ↦ ?_⟩
  have hq : 0 < θ / a := by positivity
  have hw : 0 < θ ^ 2 / a := by positivity
  have hy : θ ^ 3 / a ^ 2 = θ / a * (θ ^ 2 / a) := by field_simp
  have hεw : θ ^ 2 / bareMesonMass N ρ a = θ ^ 2 / a / ε₀ := by rw [hε, div_div]
  have hq1 : θ / a ≤ 1 / (4 * (K * L + 1)) := (div_le_iff₀ ha).2 (hle.trans
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) ha.le))
  have hq2 : θ / a ≤ D / (2 * K' * ε₀) := (div_le_iff₀ ha).2 (hle.trans
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) ha.le))
  obtain ⟨H, h1⟩ := h ha hθ (hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le))
  refine ⟨?_, H, fun c r hr β t hβ ht hβB htθ hβv htv ↦ ?_⟩
  · rw [hy, hεw]
    calc K' * (θ / a * (θ ^ 2 / a)) ≤ K' * (D / (2 * K' * ε₀) * (θ ^ 2 / a)) := by gcongr
      _ = _ := by field_simp
  obtain ⟨h2, h3⟩ := h1 c hr hβ ht hβB htθ
  refine ⟨h2, fun ω hω ↦ ?_⟩
  have hbare : (2 * ρ + fundamentalCasimir (Fin N)) * a = bareMesonMass N ρ a := by
    rw [bareMesonMass]; ring
  refine (h3 ω hω).hasEnergyInterval hω hθ htθ hβv htv (by rw [hε]; positivity)
    hbare (by positivity)
    (by positivity) ?_ fun E hE₁ hE₂ ↦ ?_
  · rw [le_div_iff₀ (by positivity)] at hq1
    nlinarith
  · rw [hy] at hE₁ hE₂ ⊢
    refine interval_bounds (K₃ := K₃) (by linarith) hK.le hL0 hq hw ?_ hE₁ hE₂
    have h5 := mesonShift_eq N D ρ θ a
    have h6 : |mesonShift N D ρ a θ| = |mesonShift N D ρ 1 1| * (θ ^ 2 / a) := by
      rw [h5, abs_mul, abs_of_pos hw]
    have h7 : K₃ * (θ ^ 2 / a) = |mesonShift N D ρ a θ| +
        4 * D * (θ ^ 2 / bareMesonMass N ρ a) := by
      rw [h6, hεw, hK₃]
      ring
    have h8 : 0 ≤ D * (θ ^ 2 / bareMesonMass N ρ a) := by rw [hεw]; positivity
    have h9 : 0 ≤ K' * (θ / a * (θ ^ 2 / a)) := by positivity
    have h10 := abs_le.1 (le_refl |mesonShift N D ρ a θ|)
    rw [mesonMass] at hE₁ hE₂
    rw [h7]
    exact abs_le.2 ⟨by linarith, by linarith⟩

end YangMills

end LGT

end
