/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeHopping
import LGTLean.Examples.MesonFrameSpectrum

/-!
# The hopping of a meson on the infinite lattice

`SU(N)` with heavy quarks at half filling at strong coupling on `ℤ^D`, with hopping amplitudes
`|t_l| = θ ≤ x₀ a` of any phases and plaquettes `|β_p| ≤ B θ² / a`.

`LGT.YangMills.exists_meson_infinite_hopping`: in the Hilbert space of the limit state the
Hamiltonian `H` is bounded on the spectral subspace `S` of one meson, and **its matrix in the frame
of the states `P h_l Ω` of one hop is known to the second order in the hopping amplitude**,

`⟨P h_l Ω, (H - ε) P h_{l'} Ω⟩ = z V_{l l'} + O((θ³ / a²) e^{-|l - l'| / 8})`, `ε = (2 ρ + C_F) a`,

where `V` is the matrix `LGT.YangMills.mesonHopping`: a shift of the mass on every link, and the
amplitude `τ_l τ̄_{l'} / ε` between two links with a common vertex. So **a meson moves on the
infinite lattice**, from a link to the links with a common vertex.

**Limits.** Strong coupling, heavy quarks, a fixed lattice spacing; see
`LGTLean/Examples/MesonLimitState.lean`. The energies as a function of the momentum are not stated
here.
-/

open Filter Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap Topology
open scoped ComplexOrder lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

open LocalNet

namespace YangMills

open RepFunctions GaugeSystem MatterSites IsQuarkSector FermionFock

/-- **Another reference matrix in the frame.** -/
theorem MatterSites.HasHopFrame.congr_matrix {d : ℕ} {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ}
    {e : κ → ℝ} {M J θ lam δ γ η ν ν' : ℝ} {W W' : LinkMatrix d} {C : ℕ → ℝ → ℝ → ℝ}
    (h : HasHopFrame b d o e M J θ lam δ γ η ν W C)
    (hW : ∀ {L : ℕ} [NeZero L], 3 ≤ L → ∀ (hL : 2 ∣ L) (c : ZMod 2) (r : (Fin d → ZMod L) ↪ ℕ)
      (β : PlaquetteIndex L d → ℂ) (t : (Fin d → ZMod L) × Fin d → ℂ), (∀ p, ‖β p‖ ≤ θ) →
        (∀ l, ‖t l‖ ≤ θ) → ∀ l l', ‖W L hL c r β t l l' - W' L hL c r β t l l'‖ ≤
          ν' * Real.exp (-((hypercubicNeighbours L d).dist l.1 l'.1 / 4))) :
    HasHopFrame b d o e M J θ lam δ γ η (ν + ν') W' C := by
  intro L _ hL3 hL c r β t hβ ht
  obtain ⟨m, Ψ, E, Φ, t', h1, h2, h3⟩ := h hL3 hL c r β t hβ ht
  refine ⟨m, Ψ, E, Φ, t', h1, h2, fun m₀ hm₀ ↦ ?_⟩
  obtain ⟨Φ', z, k1, k2, k3, k4, k5, ⟨T, k6, k7, k8⟩, k9⟩ := h3 m₀ hm₀
  refine ⟨Φ', z, k1, k2, k3, k4, k5, ⟨T, k6, k7, fun l l' ↦ ?_⟩, k9⟩
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (W L hL c r β t l l') _).trans
    (add_le_add (k8 l l') (hW hL3 hL c r β t hβ ht l l'))

/-- **The second order of the hopping of a meson on `ℤ^D`**: on every link the shift of the mass
`LGT.YangMills.mesonShift`, and between two links `τ_l τ̄_{l'} k / ε` with the number `k` of the
common vertices, where `τ` is `LGT.YangMills.MatterSites.hopAmplitude` and `ε` the energy
`LGT.YangMills.bareMesonMass` of a quark, a hole and one flux quantum. -/
def mesonHopping (N : ℕ) {D : ℕ} (ρ a θ : ℝ) (c : ZMod 2) (t : (Fin D → ZMod 0) × Fin D → ℂ)
    (l l' : (Fin D → ZMod 0) × Fin D) : ℂ :=
  ((bareMesonMass N ρ a : ℝ) : ℂ)⁻¹ *
    (hopAmplitude (hypercubicTorus 0 D) (staggering (dvd_zero 2) c) t l *
      star (hopAmplitude (hypercubicTorus 0 D) (staggering (dvd_zero 2) c) t l') *
        (commonEnds (hypercubicTorus 0 D) (staggering (dvd_zero 2) c) l l' : ℂ)) +
    if l = l' then ((mesonShift N D ρ a θ : ℝ) : ℂ) else 0

section Link

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
  [μ.IsMulLeftInvariant] [DecidableEq ι]
  {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
  {u₀ : κ → ℝ} {f : κ → ℕ}

open Classical in
variable (b ev o u₀) in
/-- The matrix of the second order, without the plaquettes if their couplings are at most `R`. -/
def smallLinkMatrix {D : ℕ} (ρ a R : ℝ) : LinkMatrix D := fun L _ hL c r β t ↦
  if ∀ p, ‖β p‖ ≤ R then
    mesonLinkMatrix b ev o u₀ ρ a L hL c r (fun p ↦ ((0 : ℝ) : ℂ) * β p) t
  else mesonLinkMatrix b ev o u₀ ρ a L hL c r β t

/-- **The plaquettes are of the third order**, uniformly for all tori. -/
theorem IsMesonLink.exists_smallLinkMatrix (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hl : IsMesonLink μ T b ev o u₀ f) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ}
    (hρ : (N + 1 : ℝ) / (4 * N) < ρ) (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) {B : ℝ}
    (hB : 0 < B) :
    ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 < K ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a →
      ∀ {L : ℕ} [NeZero L], 3 ≤ L → ∀ (hL : 2 ∣ L) (c : ZMod 2) (r : (Fin D → ZMod L) ↪ ℕ)
        (β : PlaquetteIndex L D → ℂ) (t : (Fin D → ZMod L) × Fin D → ℂ), (∀ p, ‖β p‖ ≤ θ) →
          (∀ l, ‖t l‖ ≤ θ) →
        IsFreeModel o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * idleNumber N ρ) (ρ * a)
          (staggering hL c) a (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L D)
            (a * idleNumber N ρ) ∧
        ∀ l l', ‖mesonLinkMatrix b ev o u₀ ρ a L hL c r β t l l' -
          smallLinkMatrix b ev o u₀ ρ a (B * (θ ^ 2 / a)) L hL c r β t l l'‖ ≤
            K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist l.1 l'.1 / 4)) := by
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := hl.exists_band hN hT hD hρ hρ'
  refine ⟨min x₀ (1 / B), 3 * K * B, by positivity, by positivity, ?_⟩
  intro a θ ha hθ hle L _ hL3 hL c r β t hβ ht
  have hle₁ : θ ≤ x₀ * a := hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
  have hle₂ : B * θ ≤ a := by
    have h1 := hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hB.le
    rwa [← mul_assoc, mul_one_div_cancel hB.ne', one_mul] at h2
  obtain ⟨hm, hgap, -⟩ := H hL3 r ha hθ hle₁ (staggering_dst hL c) hβ ht
  refine ⟨hm, fun l l' ↦ ?_⟩
  rw [smallLinkMatrix]
  split_ifs with hs
  swap
  · rw [sub_self, norm_zero]
    positivity
  have hS1 : 1 ≤ a / (B * θ) := (one_le_div (by positivity)).2 hle₂
  refine (hl.norm_mesonSecondForm_sub_le r ha hg hm hgap hS1 β t l l' (R := K * (θ ^ 2 / a) *
    Real.exp (-((hypercubicNeighbours L D).dist l.1 l'.1 / 4))) fun x hx ↦ ?_).trans
      (le_of_eq (by field_simp))
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := H (β := fun p ↦ (x : ℂ) * β p) (t := t) hL3 r ha hθ
    hle₁ (staggering_dst hL c) (fun p ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |x| * ‖β p‖ ≤ a / (B * θ) * (B * (θ ^ 2 / a)) :=
            mul_le_mul hx (hs p) (norm_nonneg _) (by positivity)
        _ = θ := by field_simp) ht
  exact (h2 l l').2.1

/-- **The second order near the origin** does not depend on the cube. -/
theorem IsMesonLink.tendsto_cubeMatrix (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hl : IsMesonLink μ T b ev o u₀ f) {D : ℕ} {ρ a θ R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hρ : (N + 1 : ℝ) / (4 * N) < ρ) (c : ZMod 2) (r : (Fin D → ZMod 0) ↪ ℕ)
    (hm : ∀ {L : ℕ} [NeZero L], 3 ≤ L → ∀ hL : 2 ∣ L,
      IsFreeModel o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * idleNumber N ρ) (ρ * a)
        (staggering hL c) a (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L D)
          (a * idleNumber N ρ))
    {β : PlaquetteIndex 0 D → ℂ} {t : (Fin D → ZMod 0) × Fin D → ℂ} (hβ : ∀ p, ‖β p‖ ≤ R)
    (ht : ∀ l, ‖t l‖ = θ) (l l' : (Fin D → ZMod 0) × Fin D) :
    Tendsto (fun k ↦ cubeMatrix (smallLinkMatrix b ev o u₀ ρ a R) c r β t k l l') atTop
      (𝓝 (mesonHopping N ρ a θ c t l l')) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (cubeNorm l.1 + 3), eventually_ge_atTop (cubeNorm l'.1 + 3)]
    with k hk hk'
  have h := cubeFits_two_mul_add k
  have hL := two_dvd_two_mul_add k
  have h1 : ∀ p, ‖cubePlaquettes k β p‖ ≤ R := fun p ↦ by
    rw [cubePlaquettes]
    split_ifs
    exacts [hβ _, by rwa [norm_zero]]
  have h2 : castLink (2 * k + 4) l = castLink (2 * k + 4) l' ↔ l = l' := by
    refine ⟨fun hll ↦ ?_, congrArg _⟩
    obtain ⟨e, rfl⟩ := exists_openLink (k := k) (l := l) (by omega)
    obtain ⟨e', rfl⟩ := exists_openLink (k := k) (l := l') (by omega)
    rw [castLink_centredLink h, castLink_centredLink h] at hll
    rw [(centredLink h).injective hll]
  rw [cubeMatrix, smallLinkMatrix, ite_eq_left h1, mesonLinkMatrix,
    hl.mesonSecondForm_zero hN hT (by omega) _ (hm (by omega) hL)
      (doublePairEnergy_pos hN ha hρ) _ _ _
      fun g hg ↦ norm_cubeHops_eq c ht (by omega) hg,
    starMatrix_mul_apply_eq (staggering_dst hL c), hopAmplitude_castLink c t (by omega),
    hopAmplitude_castLink c t (by omega), commonEnds_castLink hL c h (by omega) (by omega),
    mesonHopping]
  simp only [h2]

end Link

namespace MatterSites.IsQuarkSector

variable {d : ℕ} {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ}
  {e : κ → ℝ} {M J θ gap : ℝ} (H : IsQuarkSector b d f o e M J θ gap) {r : (Fin d → ZMod 0) ↪ ℕ}

/-- **The hopping in the dynamics of the infinite lattice.** The dynamics with the couplings `β` and
`t` is implemented by a unitary group in the Hilbert space of `ω`. Its generator has a band that is
spanned by the states of one hop, and the matrix `z V` in this frame
(`LGT.YangMills.MatterSites.IsQuarkSector.HasBandFrame`). -/
def HasHopping (c : ZMod 2) (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w)
    {β : PlaquetteIndex 0 d → ℂ} {t : (Fin d → ZMod 0) × Fin d → ℂ} (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ l, ‖t l‖ ≤ θ) (ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ)
    (lam δ γ ε ε₂ : ℝ) (V : (Fin d → ZMod 0) × Fin d → (Fin d → ZMod 0) × Fin d → ℂ) : Prop :=
  ∃ hω : IsStateFlow ω fun s ↦ (StarAlgHom.ofClass (limitDynamics H.isCommutantNet
      (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c).isOnSite s) :
        starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] _).toAlgHom.toLinearMap,
    H.HasBandFrame hr (fun l l' V' ↦ V' = V l l') ω hω.unitaryFlow lam δ γ ε ε₂

end MatterSites.IsQuarkSector

/-- **The hopping of a meson on the infinite lattice.** Let `N ≥ 2`, `D ≥ 1`,
`(N + 1) / (4 N) < ρ < (3 / 2) C_F` and `B > 0`. There are an orthonormal basis `b` of the functions
of a link with the electric energies `ev` and numbers `x₀, K, g > 0`, which depend on `N`, `D`, `ρ`
and `B` only, with the following property. Let `0 < a`, `0 < θ ≤ x₀ a`, let the hopping amplitudes
on the links of `ℤ^D` have the absolute value `|t_l| = θ` with any phases, let `|β_p| ≤ B θ² / a`
for the plaquettes, and let `ω` be the limit state of the ground states of the tori. Let
`ε = (2 ρ + C_F) a` be the energy of a quark, a hole and one flux quantum.

The dynamics is implemented by a unitary group in the Hilbert space of `ω`. Its generator `H` has
the spectral subspace `S` of one meson for the interval `[ε - K θ² / a, ε + K θ² / a]`, it is
bounded on `S`, and the rest of its spectrum is in `{0} ∪ [ε + g a, ∞)`. The states `P h_l Ω` of one
hop `h_l`, one for each link, span `S`, and with one number `z`, `N / 4 ≤ z ≤ N`,

* `⟨P h_l Ω, P h_{l'} Ω⟩ = z δ_{l l'}` up to `K (θ / a) e^{-|l - l'| / 8}`;
* **`⟨P h_l Ω, (H - ε) P h_{l'} Ω⟩ = z V_{l l'}` up to `K (θ³ / a²) e^{-|l - l'| / 8}`**, with the
  matrix `V` of `LGT.YangMills.mesonHopping`, which is of the order `θ² / a` and not zero between
  links with a common vertex.

The predicate is `LGT.YangMills.MatterSites.IsQuarkSector.HasHopping`. -/
theorem exists_meson_infinite_hopping {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
    (hT : IsColourBasis T) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ} (hρ : (N + 1 : ℝ) / (4 * N) < ρ)
    (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) {B : ℝ} (hB : 0 < B) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ)
      (f : κ → ℕ), IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∃ x₀ K K₀ g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K₀ ∧ 0 < g ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a →
        ∃ H : IsQuarkSector b D f o (fun k ↦ a * ev k) (ρ * a) (a * idleNumber N ρ) θ
          ((2 * ρ + fundamentalCasimir (Fin N)) * a - K₀ * (θ ^ 2 / a)),
        ∀ (c : ZMod 2) {r : (Fin D → ZMod 0) ↪ ℕ}
          (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {β : PlaquetteIndex 0 D → ℂ}
          {t : (Fin D → ZMod 0) × Fin D → ℂ} (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ),
          (∀ p, ‖β p‖ ≤ B * (θ ^ 2 / a)) → (∀ l, ‖t l‖ = θ) →
          (∃! ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ,
            H.IsLimitState c hr ω hβ ht) ∧
          ∀ ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ, H.IsLimitState c hr ω hβ ht →
            H.HasHopping c hr hβ ht ω ((2 * ρ + fundamentalCasimir (Fin N)) * a)
              (K * (θ ^ 2 / a)) ((2 * ρ + fundamentalCasimir (Fin N)) * a + g * a) (K * (θ / a))
                (K * (θ ^ 3 / a ^ 2)) (mesonHopping N ρ a θ c t) := by
  obtain ⟨κ, b, ev, o, u₀, f, hl⟩ := exists_isMesonLink μ hN hT
  obtain ⟨x₁, K₁, g, hx₁, hK₁, hg, H₁⟩ := hl.exists_isQuarkSector hN hT hD hρ hρ'
  obtain ⟨x₂, K₂, hx₂, hK₂, H₂⟩ := hl.exists_smallLinkMatrix hN hT hD hρ hρ' hB
  have : Countable κ := countable_of_finite_levels hl.basis.finite
  have : NeZero N := ⟨by omega⟩
  have : Nonempty (Fin N) := ⟨0⟩
  have hS := IsQuarkSector.linkMass_nonneg D
  set S := IsQuarkSector.linkMass D with hSdef
  set K := K₁ + (2 * Real.sqrt N + 1) * K₁ + (2 * Real.sqrt N + 1) * (K₁ * S) * K₁ +
    N * (K₁ + K₂) with hK
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have p1 : 0 ≤ (2 * Real.sqrt N + 1) * K₁ := by positivity
  have p2 : 0 ≤ (2 * Real.sqrt N + 1) * (K₁ * S) * K₁ := by positivity
  have p3 : 0 ≤ N * (K₁ + K₂) := by positivity
  refine ⟨κ, b, ev, o, f, hl.basis, min x₁ x₂, K, K₁, g, lt_min hx₁ hx₂, by positivity, hK₁, hg,
    fun {a θ} ha hθ hle ↦ ?_⟩
  obtain ⟨-, h2, h3, -, h4, C, hC, hF⟩ := H₁ ha hθ
    (hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le))
  have hle₂ := hle.trans (mul_le_mul_of_nonneg_right (min_le_right x₁ x₂) ha.le)
  have hδ : 0 < K₁ * (θ ^ 2 / a) := by positivity
  have hga : 0 < g * a := by positivity
  have hη : 0 < K₁ * (θ / a) := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hηS : K₁ * (θ / a) * S ≤ 1 / 10 := by linarith
  have hs1 : (7 / 5 : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h7 : 16 * (K₁ * (θ ^ 2 / a)) < min ((2 * ρ + fundamentalCasimir (Fin N)) * a) (g * a) :=
    lt_of_le_of_lt (by nlinarith) h2
  refine ⟨h3, fun c r hr β t hβ ht hβB htθ ↦ ⟨h3.existsUnique_limitState c hr hD hβ ht,
    fun ω hω ↦ ?_⟩⟩
  have hW := fun {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (hL : 2 ∣ L) (c : ZMod 2)
      (r : (Fin D → ZMod L) ↪ ℕ) (β : PlaquetteIndex L D → ℂ) (t : (Fin D → ZMod L) × Fin D → ℂ)
      (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) ↦
    (H₂ (L := L) ha hθ hle₂ hL3 hL c r β t hβ ht).2
  have hF' : HasHopFrame b D o (fun k ↦ a * ev k) (ρ * a) (a * idleNumber N ρ) θ
      ((2 * ρ + fundamentalCasimir (Fin N)) * a) (K₁ * (θ ^ 2 / a))
      ((2 * ρ + fundamentalCasimir (Fin N)) * a + g * a) (K₁ * (θ / a))
      (K₁ * (θ ^ 3 / a ^ 2) + K₂ * (θ ^ 3 / a ^ 2))
      (smallLinkMatrix b ev o u₀ ρ a (B * (θ ^ 2 / a))) C :=
    @HasHopFrame.congr_matrix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF hW
  obtain ⟨hω', h8⟩ := hω.hasFrameSpectrum c hr hD hF' hC le_rfl hδ.le
    (by rw [add_sub_cancel_left]; linarith) (by linarith) hη.le (by positivity)
      (by rw [Fintype.card_fin]; linarith)
  have hm : ∀ {L : ℕ} [NeZero L], 3 ≤ L → ∀ hL : 2 ∣ L,
      IsFreeModel o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * idleNumber N ρ) (ρ * a)
        (staggering hL c) a (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L D)
          (a * idleNumber N ρ) := fun {L} _ hL3 hL ↦
    (H₂ (L := L) ha hθ hle₂ hL3 hL c ((cubeLift D L).trans r) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ by rw [norm_zero]; exact hθ.le) fun _ ↦ by rw [norm_zero]; exact hθ.le).1
  refine ⟨hω', h8.mono (fun l l' V hV ↦ ?_) ?_ ?_ ?_⟩
  · rw [hV]
    exact hl.tendsto_cubeMatrix hN hT ha (by positivity) hρ c r hm hβB htθ l l'
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [Fintype.card_fin, IsQuarkSector.hopOverlap, ← hSdef]
    calc _ ≤ (2 * Real.sqrt N + 1) * (K₁ * (θ / a)) := by gcongr; linarith
      _ = (2 * Real.sqrt N + 1) * K₁ * (θ / a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [Fintype.card_fin, IsQuarkSector.hopEnergyError, ← hSdef]
    calc _ ≤ (2 * Real.sqrt N + 1) * (K₁ * (θ / a) * S) * (K₁ * (θ ^ 2 / a)) +
          N * (K₁ * (θ ^ 3 / a ^ 2) + K₂ * (θ ^ 3 / a ^ 2)) := by gcongr; linarith
      _ = ((2 * Real.sqrt N + 1) * (K₁ * S) * K₁ + N * (K₁ + K₂)) * (θ ^ 3 / a ^ 2) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end YangMills

end LGT

end
