/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkHopFrame
import LGTLean.Reduction.FrameEnergy

/-!
# The bands of cubes on `ℤ^d` and the states of one hop

Quarks at half filling with a frame of the band by the states of one hop on all tori
(`LGT.YangMills.MatterSites.HasHopFrame`). With the couplings of a cube the bands are moved to
`ℤ^d` (`LGT.YangMills.MatterSites.IsQuarkSector.IsFrameSequence`,
`LGT.YangMills.MatterSites.IsQuarkSector.exists_isFrameSequence`): they are preserved by the time
evolution, all other neutral gauge-invariant states of the cube have a distance in energy from them,
**the part in the band of a state created by a local operator is a combination of the parts of the
states of finitely many hops**, up to an arbitrarily small error, uniformly in the cube, and the
parts of the states of the hops are almost orthogonal.
-/

open Filter ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
  Topology
open scoped ComplexOrder lp TensorProduct InnerProductSpace Matrix

noncomputable section

namespace LGT

open LocalNet UniformTrotter

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

section Links

variable {d k L : ℕ}

/-- The link of the torus with the coordinates of a link of `ℤ^d`. -/
def castLink (L : ℕ) (l : (Fin d → ZMod 0) × Fin d) : (Fin d → ZMod L) × Fin d :=
  (fun i ↦ ((l.1 i).valMinAbs : ZMod L), l.2)

theorem castLink_centredLink (h : CubeFits k L) (l : HypercubicOpenLink (2 * k + 1) d) :
    castLink L (centredLink cubeFits_zero l) = centredLink h l :=
  Prod.ext (funext fun i ↦ by
    change (((centredVertex cubeFits_zero l.val.1 i).valMinAbs : ℤ) : ZMod L) = _
    rw [valMinAbs_centredVertex]
    rfl) rfl

/-- The links of `ℤ^d` close to the origin. -/
def nearLinks (d R : ℕ) : Finset ((Fin d → ZMod 0) × Fin d) :=
  (((finite_cubeNorm_le (d := d) R).prod (Set.finite_univ (α := Fin d)))).toFinset

@[simp]
theorem mem_nearLinks {R : ℕ} {l : (Fin d → ZMod 0) × Fin d} :
    l ∈ nearLinks d R ↔ cubeNorm l.1 ≤ R := by
  simp [nearLinks]

/-- The link of a cube. -/
theorem exists_openLink {l : (Fin d → ZMod 0) × Fin d} (hl : cubeNorm l.1 + 1 ≤ k) :
    ∃ l' : HypercubicOpenLink (2 * k + 1) d, centredLink cubeFits_zero l' = l := by
  have h1 := natAbs_le_cubeNorm l.1 l.2
  exact exists_centredLink cubeFits_zero (by omega) (by omega)

theorem cubeNorm_castLink {l : (Fin d → ZMod 0) × Fin d} (h : CubeFits k L)
    (hl : cubeNorm l.1 + 1 ≤ k) : cubeNorm (castLink L l).1 = cubeNorm l.1 := by
  obtain ⟨l', rfl⟩ := exists_openLink hl
  rw [castLink_centredLink h]
  change cubeNorm (centredVertex h _) = cubeNorm (centredVertex _ _)
  rw [← cubeLift_centredVertex h, cubeNorm_cubeLift]

theorem valMinAbs_castLink {l : (Fin d → ZMod 0) × Fin d} (h : CubeFits k L)
    (hl : cubeNorm l.1 + 1 ≤ k) (i : Fin d) : ((castLink L l).1 i).valMinAbs = l.1 i := by
  obtain ⟨l', rfl⟩ := exists_openLink hl
  rw [castLink_centredLink h]
  exact (valMinAbs_centredVertex h _ _).trans (valMinAbs_centredVertex cubeFits_zero _ _).symm

/-- The links of the torus close to the origin are those of `ℤ^d`. -/
theorem sum_filter_links [NeZero L] {A : Type*} [AddCommMonoid A] (h : CubeFits k L) {R : ℕ}
    (hR : R + 1 ≤ k) (F : (Fin d → ZMod L) × Fin d → A) :
    ∑ j ∈ Finset.univ.filter fun j : (Fin d → ZMod L) × Fin d ↦ cubeNorm j.1 ≤ R, F j =
      ∑ l ∈ nearLinks d R, F (castLink L l) := by
  refine (Finset.sum_bij (fun l _ ↦ castLink L l) (fun l hl ↦ ?_) (fun l hl l' hl' hll ↦ ?_)
    (fun j hj ↦ ?_) fun _ _ ↦ rfl).symm
  · rw [mem_nearLinks] at hl
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rwa [cubeNorm_castLink h (by omega)]⟩
  · rw [mem_nearLinks] at hl hl'
    obtain ⟨a, rfl⟩ := exists_openLink (k := k) (l := l) (by omega)
    obtain ⟨a', rfl⟩ := exists_openLink (k := k) (l := l') (by omega)
    rw [castLink_centredLink h, castLink_centredLink h] at hll
    rw [(centredLink h).injective hll]
  · have h1 := (Finset.mem_filter.1 hj).2
    have h2 := natAbs_le_cubeNorm j.1 j.2
    obtain ⟨a, ha⟩ := exists_centredLink h (v := j.1) (μ := j.2) (by omega) (by omega)
    have h3 : castLink L (centredLink cubeFits_zero a) = j := by rw [castLink_centredLink h, ha]
    refine ⟨centredLink cubeFits_zero a, ?_, h3⟩
    rw [mem_nearLinks]
    change cubeNorm (centredVertex _ _) ≤ R
    rw [← cubeLift_centredVertex h, cubeNorm_cubeLift]
    have h4 : centredVertex h a.val.1 = j.1 := congrArg Prod.fst ha
    rwa [h4]

/-- **The distance of two links near the origin** on the torus is at least the one on `ℤ^d`. -/
theorem exp_dist_castLink_le [NeZero L] [Fact (1 < L)] (h : CubeFits k L)
    {l l' : (Fin d → ZMod 0) × Fin d} {q : ℕ} (hl : cubeNorm l.1 ≤ q) (hl' : cubeNorm l'.1 ≤ q)
    (hq : q + 1 ≤ k) (hqL : 4 * q < L) :
    Real.exp (-((hypercubicNeighbours L d).dist (castLink L l).1 (castLink L l').1 / 8 : ℝ)) ≤
      Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)) := by
  refine Real.exp_le_exp.2 ?_
  have h4 := min_le_dist_of_cubeNorm_le (reachable_hypercubicNeighbours (castLink L l).1
    (castLink L l').1) ((cubeNorm_castLink h (by omega)).trans_le hl)
      ((cubeNorm_castLink h (by omega)).trans_le hl') hqL
  simp only [valMinAbs_castLink h (l := l) (by omega),
    valMinAbs_castLink h (l := l') (by omega)] at h4
  have h5 : (cubeNorm (l'.1 - l.1) : ℝ) ≤
      (hypercubicNeighbours L d).dist (castLink L l).1 (castLink L l').1 := by exact_mod_cast h4
  linarith

end Links

variable {d k : ℕ} {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ}
  {e : κ → ℝ} {M J θ gap lam δ γ η ν : ℝ} {W : LinkMatrix d}

namespace IsQuarkSector

section Cube

variable {L : ℕ} [NeZero L] (H : IsQuarkSector b d f o e M J θ gap) (c : ZMod 2)
  (h : CubeFits k L) (hL : 2 ∣ L) {β' : PlaquetteIndex L d → ℂ}
  {t' : (Fin d → ZMod L) × Fin d → ℂ} {r : (Fin d → ZMod 0) ↪ ℕ}
  (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {β : PlaquetteIndex 0 d → ℂ}
  {t : (Fin d → ZMod 0) × Fin d → ℂ} (hag : AgreesOnCube h β t β' t') {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 (TorusSite L d) (κ × Finset n)} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin d → ZMod L) × Fin d → ConfigL2 (TorusSite L d) (κ × Finset n)}
  {τ : Matrix ((Fin d → ZMod L) × Fin d) ((Fin d → ZMod L) × Fin d) ℂ}
  (hI : IsIsolatedBand (neutralSubspace b (hypercubicTorus L d) o (staggering hL c))
    (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
    ((torusInteraction (d := d) H.unitary H.link ((cubeLift d L).trans r) β' t').hamiltonianOn
      (Finset.univ.map (cubeTerm h))) Ψ E Φ τ (E 0 + γ))
  (hE : ∀ k : Fin m, |E k.succ - E 0 - lam| ≤ δ)

/-- The neutral gauge-invariant states of a cube, as a subspace on `ℤ^d`. -/
abbrev cubeStates (b : Module.Basis κ ℂ (Space D)) (o : κ) (c : ZMod 2) (k : ℕ) :
    Submodule ℂ (ConfigL2 (TorusSite 0 d) (κ × Finset n)) :=
  LinearMap.ker ((cubeProj (d := d) b o c k - 1 : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ]
    ConfigL2 (TorusSite 0 d) (κ × Finset n)) : ConfigL2 (TorusSite 0 d) (κ × Finset n) →ₗ[ℂ]
      ConfigL2 (TorusSite 0 d) (κ × Finset n))

include hr hag hI hE in
/-- **The band of a torus with the couplings of a cube, moved to `ℤ^d`.** -/
theorem isMovedBand_cube (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) (hδ : 0 ≤ δ)
    (hδ₀ : δ < lam) (hδγ : lam + δ < γ) :
    IsMovedBand ((H.cubeFlow c hr k hβ ht).rotate (E 0 + vacuumShift d n o e M J c))
      (cubeStates b o c k)
      (movedBand (cubeConfig n h hL o c) (cubeConfig n cubeFits_zero (dvd_zero 2) o c) Ψ)
      lam δ γ := by
  have hb := H.containsBox_lift (k := k) c h hL hr hag
  have hT := Interaction.isSelfAdjoint_hamiltonianOn
    (Φ := torusInteraction (d := d) H.unitary H.link ((cubeLift d L).trans r) β' t')
    (isSelfAdjoint_latticeTerm H.unitary H.link) (Finset.univ.map (cubeTerm h))
  have hV := Interaction.isSelfAdjoint_hamiltonianOn
    (H.isUniform_infiniteInteraction hr β t hβ ht).isSelfAdjoint_term
      (Finset.univ.map (cubeTerm (k := k) cubeFits_zero))
  have hiff := fun χ : ConfigL2 (CubeSite k d) (κ × Finset n) ↦ extend_mem_neutralSubspace_iff
    H.det H.constant H.left H.right H.unitary
    (isSublattice_cube h) (staggering_centredVertex hL c h) χ
  refine hI.isMovedBand hT hV hb.apply (H.infiniteInteraction_cube c hr k)
    (fun z ↦ (hb.energy z).trans (add_zero _).symm) (H.tailEnergy_cubeConfig c k) (by ring)
    (fun ψ hψ ↦ cut_mem_neutralSubspace H.det H.constant H.left H.right H.unitary
      (isSublattice_cube h) hψ) hE hδ hδ₀ hδγ (fun χ hχ ↦ ?_) fun u hu ↦ ?_
  · refine sub_eq_zero.2 ?_
    change cubeProj (d := d) b o c k _ = _
    rw [cubeProj, extendProj_embedL2, neutralProj_apply_eq_iff.2 ((hiff χ).1 hχ)]
    rfl
  · exact ⟨_, sub_eq_zero.1 hu, (hiff _).2 (Submodule.starProjection_apply_mem _ _)⟩

include H hr in
omit [NeZero L] in
/-- **The state of a hop in a cube**, on the torus and on `ℤ^d`. -/
theorem exists_hop_state {φ : ConfigL2 (CubeSite k d) (κ × Finset n)}
    {l : (Fin d → ZMod 0) × Fin d} (hl : cubeNorm l.1 + 1 ≤ k) :
    ∃ χ, linkHop b 0 d r l (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ) =
        embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) χ ∧
      linkHop b L d ((cubeLift d L).trans r) (castLink L l) (embedL2 (cubeConfig n h hL o c) φ) =
        embedL2 (cubeConfig n h hL o c) χ := by
  obtain ⟨l, rfl⟩ := exists_openLink hl
  refine ⟨boxTerm b k d ((centredVertex cubeFits_zero).trans r) (fun _ ↦ 0) (fun _ ↦ 1) (.inr l) φ,
    (latticeTerm_extend H.unitary H.link hr cubeFits_zero _ (.inr l)).apply φ, ?_⟩
  have h3 := (latticeTerm_extend (β := fun _ ↦ 0) (t := fun _ ↦ 1) H.unitary H.link (rank_lift hr)
    h (staggeredVacuum n _ o (staggering hL c)) (.inr l)).apply φ
  rw [rank_cube_lift] at h3
  rw [castLink_centredLink h]
  exact h3

include hr in
omit [NeZero L] in
/-- **The state created by a local operator in a cube**, on the torus and on `ℤ^d`. -/
theorem exists_local_state {φ : ConfigL2 (CubeSite k d) (κ × Finset n)}
    {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    {Y : Finset (TorusSite 0 d)} (hA : A ∈ (neutralNet b (hypercubicTorus 0 d)
      (mem_rankStrings_iff_notMem r) o).region Y) {q : ℕ}
    (hY : ∀ a ∈ Y, cubeNorm (siteBase a) ≤ q) (hq : q + 1 ≤ k) :
    ∃ χ, A (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ) =
        embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) χ ∧
      toTorus L o c A (embedL2 (cubeConfig n h hL o c) φ) =
        embedL2 (cubeConfig n h hL o c) χ := by
  obtain ⟨Z, rfl⟩ := exists_cubeRegion Y hY hq
  have hstr : ∀ v, (.inr v : CubeSite k d) ∈ Z →
      rankStrings r (centredVertex cubeFits_zero v) =
        (rankStrings ((centredVertex cubeFits_zero).trans r) v).map (centredVertex cubeFits_zero) :=
    fun v _ ↦ rankStrings_map fun w hw ↦ mem_range_centredVertex hr cubeFits_zero
      (cubeNorm_centredVertex_le cubeFits_zero v) hw
  have h1 := (extends_compressTo_neutral (mem_rankStrings_iff_notMem r) hstr hA
    (infiniteVacuum d n o c)).apply φ
  refine ⟨compressTo (cubeSite cubeFits_zero) (infiniteVacuum d n o c) A φ, h1, ?_⟩
  refine ext_inner_left ℂ fun ψ ↦ ?_
  have h2 := inner_compressTo (φ := liftSite d L) (y := infiniteVacuum d n o c) A ψ
    (embedL2 (cubeConfig n h hL o c) φ)
  refine h2.trans ?_
  change ⟪embedL2 (liftConfig n d L o c) ψ, A (embedL2 (liftConfig n d L o c)
    (embedL2 (cubeConfig n h hL o c) φ))⟫_ℂ = _
  rw [embedL2_liftConfig_cubeConfig]
  refine (congrArg _ h1).trans ?_
  change ⟪embedL2 (liftConfig n d L o c) ψ,
    embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) _⟫_ℂ = _
  rw [← embedL2_liftConfig_cubeConfig h hL, LinearIsometry.inner_map_map]

end Cube

/-! ### The sequence of cubes -/

/-- The constant in the almost orthogonality of the states of the hops. -/
def hopOverlap (N d : ℕ) (η : ℝ) : ℝ := (2 * Real.sqrt N + η * linkMass d) * η

/-- The constant in the energies of the states of the hops. -/
def hopEnergyError (N d : ℕ) (η δ ν : ℝ) : ℝ :=
  (2 * Real.sqrt N + η * linkMass d) * (η * linkMass d) * δ + N * ν

/-- The couplings of the plaquettes in a cube, on a torus that contains it. -/
def cubePlaquettes (k : ℕ) (β : PlaquetteIndex 0 d → ℂ) (p : PlaquetteIndex (2 * k + 4) d) : ℂ :=
  if .inl p ∈ Finset.univ.map (cubeTerm (d := d) (cubeFits_two_mul_add k)) then
    liftPlaquettes (2 * k + 4) β p else 0

/-- The amplitudes of the hops in a cube, on a torus that contains it. -/
def cubeHops (k : ℕ) (t : (Fin d → ZMod 0) × Fin d → ℂ)
    (l : (Fin d → ZMod (2 * k + 4)) × Fin d) : ℂ :=
  if .inr l ∈ Finset.univ.map (cubeTerm (d := d) (cubeFits_two_mul_add k)) then
    liftHops (2 * k + 4) t l else 0

/-- The matrix of a torus that contains a cube, with the couplings of the cube, on the links of
`ℤ^d`. -/
def cubeMatrix (W : LinkMatrix d) (c : ZMod 2) (r : (Fin d → ZMod 0) ↪ ℕ)
    (β : PlaquetteIndex 0 d → ℂ) (t : (Fin d → ZMod 0) × Fin d → ℂ) (k : ℕ)
    (l l' : (Fin d → ZMod 0) × Fin d) : ℂ :=
  W (2 * k + 4) (two_dvd_two_mul_add k) c ((cubeLift d (2 * k + 4)).trans r) (cubePlaquettes k β)
    (cubeHops k t) (castLink _ l) (castLink _ l')

section Sequence

variable (H : IsQuarkSector b d f o e M J θ gap) (c : ZMod 2) {r : (Fin d → ZMod 0) ↪ ℕ}
  (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {β : PlaquetteIndex 0 d → ℂ}
  {t : (Fin d → ZMod 0) × Fin d → ℂ}

/-- The state on `ℤ^d` of a state of a cube. -/
abbrev cubeVector (o : κ) (c : ZMod 2) (k : ℕ) (φ : ConfigL2 (CubeSite k d) (κ × Finset n)) :
    ConfigL2 (TorusSite 0 d) (κ × Finset n) :=
  embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ

/-- **The ground state `φ` of a cube with its band `B` on `ℤ^d`.** Let `P` be the projection on
`B`. -/
structure IsCubeFrame (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) (lam δ γ η ν : ℝ)
    (W : LinkMatrix d) (C : ℕ → ℝ → ℝ → ℝ) (k : ℕ)
    (φ : ConfigL2 (CubeSite k d) (κ × Finset n)) (E : ℝ)
    (B : Submodule ℂ (ConfigL2 (TorusSite 0 d) (κ × Finset n))) [FiniteDimensional ℂ B] :
    Prop where
  /-- The ground state. -/
  cube : H.IsCubeState c (r := r) β t k φ E
  /-- The band. -/
  band : IsMovedBand ((H.cubeFlow c hr k hβ ht).rotate (E + vacuumShift d n o e M J c))
    (cubeStates b o c k) B lam δ γ
  /-- **The part `P A Ω` in the band, for a local operator `A` of bounded energy, is a combination
  of the parts `P h_l Ω` of the states of the hops close to the origin.** -/
  complete : ∀ (q : ℕ) (M' m₀ : ℝ)
    (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)),
    A ∈ (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region
      (originSites 0 d q) → IsSelfAdjoint A → ‖A‖ ≤ m₀ →
    (∀ x z, A (ketL2 z) x ≠ 0 → nearEnergy o e c M J 0 d (dvd_zero 2) q x ≤ M' ∧
      nearEnergy o e c M J 0 d (dvd_zero 2) q z ≤ M') → q + 1 ≤ k → ∀ R : ℕ, R + 1 ≤ k →
    ∃ a : (Fin d → ZMod 0) × Fin d → ℂ, (∀ l, ‖a l‖ ≤ 4 * (C q M' m₀ * linkMass d)) ∧
      ‖B.starProjection (A (cubeVector o c k φ)) - ∑ l ∈ nearLinks d R,
        a l • B.starProjection (linkHop b 0 d r l (cubeVector o c k φ))‖ ≤
          2 * Fintype.card n * (4 * (C q M' m₀ * linkMass d)) / Real.exp (R / 8)
  /-- **The parts of the states of the hops are almost orthogonal**, with the energies `λ` plus the
  elements of the given matrix. -/
  overlap : ∃ z : ℝ, ((Fintype.card n : ℝ) / 4 ≤ z ∧ z ≤ Fintype.card n) ∧
    ∀ l l' : (Fin d → ZMod 0) × Fin d, 2 * cubeNorm l.1 + 1 ≤ k → 2 * cubeNorm l'.1 + 1 ≤ k →
      ‖⟪B.starProjection (linkHop b 0 d r l (cubeVector o c k φ)),
        B.starProjection (linkHop b 0 d r l' (cubeVector o c k φ))⟫_ℂ -
          if l = l' then (z : ℂ) else 0‖ ≤
        hopOverlap (Fintype.card n) d η * Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)) ∧
      ∃ y ∈ B, (B.starProjection (linkHop b 0 d r l' (cubeVector o c k φ)), y) ∈
          ((H.cubeFlow c hr k hβ ht).rotate (E + vacuumShift d n o e M J c)).generator.graph ∧
        ‖⟪B.starProjection (linkHop b 0 d r l (cubeVector o c k φ)),
          y - (lam : ℂ) • B.starProjection (linkHop b 0 d r l' (cubeVector o c k φ))⟫_ℂ -
            (z : ℂ) * cubeMatrix W c r β t k l l'‖ ≤
          hopEnergyError (Fintype.card n) d η δ ν * Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ))

section Torus

variable {H} {L : ℕ} [NeZero L] [Fact (1 < L)] (h : CubeFits k L) (hL : 2 ∣ L) {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 (TorusSite L d) (κ × Finset n)}
  (hG : ∀ ψ ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ),
    cut (Set.range (cubeConfig n h hL o c)) ψ ∈
      Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ))
  {φ : ConfigL2 (CubeSite k d) (κ × Finset n)} (hφ : embedL2 (cubeConfig n h hL o c) φ = Ψ 0)
  (hΩ : ‖Ψ 0‖ = 1) {Φ : (Fin d → ZMod L) × Fin d → ConfigL2 (TorusSite L d) (κ × Finset n)} {z : ℂ}
  (ho : Orthonormal ℂ Φ)
  (hB : Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ) = Submodule.span ℂ (Set.range Φ))
  (hz : Real.sqrt (Fintype.card n) / 2 ≤ ‖z‖) (hz' : ‖z‖ ≤ Real.sqrt (Fintype.card n))
  (hhop : ∀ e' l, ‖⟪Φ e', linkHop b L d ((cubeLift d L).trans r) l (Ψ 0)⟫_ℂ -
    if e' = l then z else 0‖ ≤ η * Real.exp (-((hypercubicNeighbours L d).dist e'.1 l.1 / 4)))

include hr hG hφ hΩ ho hB hz hhop H in
theorem exists_combination_cube [Nonempty n] (hη : 0 ≤ η)
    (hηs : η * linkMass d ≤ Real.sqrt (Fintype.card n) / 4)
    {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    {q : ℕ} (hA : A ∈ (neutralNet b (hypercubicTorus 0 d)
      (mem_rankStrings_iff_notMem r) o).region (originSites 0 d q)) (hq : q + 1 ≤ k) {C' : ℝ}
    (hC : 0 ≤ C') (hy : ∀ e', ‖⟪Φ e', toTorus L o c A (Ψ 0)⟫_ℂ‖ ≤
      C' * Real.exp (-((hypercubicNeighbours L d).dist 0 e'.1 / 4))) {R : ℕ} (hR : R + 1 ≤ k) :
    ∃ a : (Fin d → ZMod 0) × Fin d → ℂ, (∀ l, ‖a l‖ ≤ 4 * (C' * linkMass d)) ∧
      ‖(movedBand (cubeConfig n h hL o c) (cubeConfig n cubeFits_zero (dvd_zero 2) o c)
          Ψ).starProjection (A (cubeVector o c k φ)) - ∑ l ∈ nearLinks d R,
        a l • (movedBand (cubeConfig n h hL o c) (cubeConfig n cubeFits_zero (dvd_zero 2) o c)
          Ψ).starProjection (linkHop b 0 d r l (cubeVector o c k φ))‖ ≤
          2 * Fintype.card n * (4 * (C' * linkMass d)) / Real.exp (R / 8) := by
  classical
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨a, ha, haR⟩ := H.exists_hop_combination hΩ ho hB hz hhop hη hηs hC hy R
  obtain ⟨χ, h1, h2⟩ := exists_local_state (L := L) c h hL hr (φ := φ) hA
    (fun a ha ↦ mem_originSites.1 ha) hq
  have h3 : ∀ l : (Fin d → ZMod 0) × Fin d, ∃ ξ, cubeNorm l.1 ≤ R →
      linkHop b 0 d r l (cubeVector o c k φ) = cubeVector o c k ξ ∧
      linkHop b L d ((cubeLift d L).trans r) (castLink L l) (embedL2 (cubeConfig n h hL o c) φ) =
        embedL2 (cubeConfig n h hL o c) ξ := fun l ↦ by
    by_cases hl : cubeNorm l.1 ≤ R
    · obtain ⟨ξ, hξ⟩ := H.exists_hop_state c h hL hr (φ := φ) (l := l) (by omega)
      exact ⟨ξ, fun _ ↦ hξ⟩
    · exact ⟨0, fun h ↦ (hl h).elim⟩
  choose ξ hξ using h3
  refine ⟨fun l ↦ a (castLink L l), fun l ↦ ha _, ?_⟩
  refine le_trans (le_trans (le_of_eq ?_) (norm_combination_movedBand_le
    (j₂ := cubeConfig n cubeFits_zero (dvd_zero 2) o c) hG χ 0 (nearLinks d R)
      (fun l ↦ a (castLink L l)) ξ).1) ((le_of_eq ?_).trans haR)
  · rw [h1]
    congr 2
    exact Finset.sum_congr rfl fun l hl ↦ by rw [(hξ l (mem_nearLinks.1 hl)).1]
  · rw [← h2, hφ, sum_filter_links h hR]
    congr 2
    exact Finset.sum_congr rfl fun l hl ↦ by rw [← (hξ l (mem_nearLinks.1 hl)).2, hφ]

include hr hG hφ ho hB hz' hhop H in
theorem norm_overlap_cube_le (hη : 0 ≤ η) {l l' : (Fin d → ZMod 0) × Fin d} {q : ℕ}
    (hl : cubeNorm l.1 ≤ q) (hl' : cubeNorm l'.1 ≤ q) (hq : q + 1 ≤ k) (hqL : 4 * q < L) :
    ‖⟪(movedBand (cubeConfig n h hL o c) (cubeConfig n cubeFits_zero (dvd_zero 2) o c)
          Ψ).starProjection (linkHop b 0 d r l (cubeVector o c k φ)),
        (movedBand (cubeConfig n h hL o c) (cubeConfig n cubeFits_zero (dvd_zero 2) o c)
          Ψ).starProjection (linkHop b 0 d r l' (cubeVector o c k φ))⟫_ℂ -
          if l = l' then ((‖z‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
        hopOverlap (Fintype.card n) d η * Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)) := by
  classical
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨ξ, k1, k2⟩ := H.exists_hop_state c h hL hr (φ := φ) (l := l) (by omega)
  obtain ⟨ξ', k1', k2'⟩ := H.exists_hop_state c h hL hr (φ := φ) (l := l') (by omega)
  have h1 := (norm_combination_movedBand_le
    (j₂ := cubeConfig n cubeFits_zero (dvd_zero 2) o c) hG ξ ξ' (∅ : Finset ℕ) 0 fun _ ↦ 0).2
  have h2 := norm_inner_hop_sub_le ho hB hz' hhop hη (castLink L l) (castLink L l')
  have h3 : castLink L l = castLink L l' ↔ l = l' := by
    refine ⟨fun hll ↦ ?_, congrArg _⟩
    obtain ⟨a, rfl⟩ := exists_openLink (k := k) (l := l) (by omega)
    obtain ⟨a', rfl⟩ := exists_openLink (k := k) (l := l') (by omega)
    rw [castLink_centredLink h, castLink_centredLink h] at hll
    rw [(centredLink h).injective hll]
  rw [← hφ, k2, k2', ← h1, ← k1, ← k1'] at h2
  simp only [h3] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left (exp_dist_castLink_le h hl hl' hq hqL) ?_)
  have hS : 0 ≤ linkMass d := linkMass_nonneg d
  positivity

include hr hG hφ ho hB hz' hhop H in
/-- **The energies of the states of the hops** in the band of a cube, moved to `ℤ^d`. -/
theorem exists_energy_cube {E : Fin (m + 1) → ℝ} {β' : PlaquetteIndex L d → ℂ}
    {t' : (Fin d → ZMod L) × Fin d → ℂ} (hag : AgreesOnCube h β t β' t') (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ l, ‖t l‖ ≤ θ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    {T W : Matrix ((Fin d → ZMod L) × Fin d) ((Fin d → ZMod L) × Fin d) ℂ}
    (hT₁ : ∀ j x, ((∑ c', siteEnergies o e (staggering hL c) M J c' (x c') : ℝ) : ℂ) * Φ j x +
      (torusInteraction (d := d) H.unitary H.link ((cubeLift d L).trans r) β' t').hamiltonianOn
        (Finset.univ.map (cubeTerm h)) (Φ j) x =
          ∑ i, T i j * Φ i x + ((E 0 + lam : ℝ) : ℂ) * Φ j x)
    (hT₂ : ∀ e' l, ‖T e' l‖ ≤ δ * Real.exp (-((hypercubicNeighbours L d).dist e'.1 l.1 / 4)))
    (hT₃ : ∀ e' l, ‖T e' l - W e' l‖ ≤
      ν * Real.exp (-((hypercubicNeighbours L d).dist e'.1 l.1 / 4)))
    {l l' : (Fin d → ZMod 0) × Fin d} {q : ℕ} (hl : cubeNorm l.1 ≤ q) (hl' : cubeNorm l'.1 ≤ q)
    (hq : q + 1 ≤ k) (hqL : 4 * q < L) :
    ∃ y ∈ movedBand (cubeConfig n h hL o c) (cubeConfig n cubeFits_zero (dvd_zero 2) o c) Ψ,
      ((movedBand (cubeConfig n h hL o c) (cubeConfig n cubeFits_zero (dvd_zero 2) o c)
          Ψ).starProjection (linkHop b 0 d r l' (cubeVector o c k φ)), y) ∈
        ((H.cubeFlow c hr k hβ ht).rotate (E 0 + vacuumShift d n o e M J c)).generator.graph ∧
      ‖⟪(movedBand (cubeConfig n h hL o c) (cubeConfig n cubeFits_zero (dvd_zero 2) o c)
          Ψ).starProjection (linkHop b 0 d r l (cubeVector o c k φ)),
        y - (lam : ℂ) • (movedBand (cubeConfig n h hL o c) (cubeConfig n cubeFits_zero (dvd_zero 2)
          o c) Ψ).starProjection (linkHop b 0 d r l' (cubeVector o c k φ))⟫_ℂ -
          ((‖z‖ ^ 2 : ℝ) : ℂ) * W (castLink L l) (castLink L l')‖ ≤
        hopEnergyError (Fintype.card n) d η δ ν *
          Real.exp (-(cubeNorm (l'.1 - l.1) / 8 : ℝ)) := by
  classical
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hb := H.containsBox_lift (k := k) c h hL hr hag
  have hT := Interaction.isSelfAdjoint_hamiltonianOn
    (Φ := torusInteraction (d := d) H.unitary H.link ((cubeLift d L).trans r) β' t')
    (isSelfAdjoint_latticeTerm H.unitary H.link) (Finset.univ.map (cubeTerm h))
  have hV := Interaction.isSelfAdjoint_hamiltonianOn
    (H.isUniform_infiniteInteraction hr β t hβ ht).isSelfAdjoint_term
      (Finset.univ.map (cubeTerm (k := k) cubeFits_zero))
  obtain ⟨ξ, k1, k2⟩ := H.exists_hop_state c h hL hr (φ := φ) (l := l) (by omega)
  obtain ⟨ξ', k1', k2'⟩ := H.exists_hop_state c h hL hr (φ := φ) (l := l') (by omega)
  set A : Matrix ((Fin d → ZMod L) × Fin d) ((Fin d → ZMod L) × Fin d) ℂ :=
    fun e' l ↦ ⟪Φ e', linkHop b L d ((cubeLift d L).trans r) l (Ψ 0)⟫_ℂ with hA
  obtain ⟨y, hy, hyg, hyi⟩ := exists_energy_part
    (V := (propagatorFlow (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
      hT).rotate (E 0)) ho hB
    (T := T) (lam := lam) (fun j ↦ by
      rw [mem_generator_rotate_propagatorFlow]
      intro x
      have h1 := hT₁ j x
      have h2 : ((∑ i, T i j • Φ i : ConfigL2 (TorusSite L d) (κ × Finset n)) +
          (lam : ℂ) • Φ j) x = ∑ i, T i j * Φ i x + (lam : ℂ) * Φ j x := by
        rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sum,
          Finset.sum_apply]
        rfl
      rw [h2]
      push_cast at h1 ⊢
      linear_combination -h1)
    (embedL2 (cubeConfig n h hL o c) ξ) (embedL2 (cubeConfig n h hL o c) ξ')
  obtain ⟨y', hy', hyg', hyi'⟩ := exists_energy_movedBand (lam := lam) hT hV hb.apply
    (H.infiniteInteraction_cube c hr k) (fun z ↦ (hb.energy z).trans (add_zero _).symm)
    (H.tailEnergy_cubeConfig c k) (e₂ := E 0 + vacuumShift d n o e M J c) (by ring) hG ξ ξ' hy hyg
  refine ⟨y', hy', by rw [k1']; exact hyg', ?_⟩
  rw [k1, k1']
  refine (congrArg (fun w ↦ ‖w - _‖) (hyi'.trans hyi)).trans_le ?_
  rw [← k2, ← k2', hφ]
  have h3 : ∑ e, ∑ e', star ⟪Φ e, linkHop b L d ((cubeLift d L).trans r) (castLink L l) (Ψ 0)⟫_ℂ *
      T e e' * ⟪Φ e', linkHop b L d ((cubeLift d L).trans r) (castLink L l') (Ψ 0)⟫_ℂ =
        (Aᴴ * T * A) (castLink L l) (castLink L l') := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e' _ ↦ mul_assoc _ _ _
  rw [h3]
  have h4 := norm_sandwich_sub_le (ds := fun x y : (Fin d → ZMod L) × Fin d ↦
      ((hypercubicNeighbours L d).dist x.1 y.1 : ℝ)) (S := linkMass d)
    (fun x y z ↦ by exact_mod_cast (reachable_hypercubicNeighbours x.1 y.1).dist_triangle_left z.1)
    (fun x ↦ sum_links_exp_le x.1) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun x y ↦ by rw [SimpleGraph.dist_comm]) hη hδ hhop hT₂ (castLink L l) (castLink L l')
  have hdist := exp_dist_castLink_le h hl hl' hq hqL
  have hS : 0 ≤ linkMass d := linkMass_nonneg d
  have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
  have hz2 : ‖z‖ ^ 2 ≤ Fintype.card n := by
    rw [← hn]
    exact pow_le_pow_left₀ (norm_nonneg _) hz' 2
  have h5 : ‖((‖z‖ ^ 2 : ℝ) : ℂ) * (T (castLink L l) (castLink L l') -
      W (castLink L l) (castLink L l'))‖ ≤ Fintype.card n * ν *
        Real.exp (-((hypercubicNeighbours L d).dist (castLink L l).1 (castLink L l').1 / 8)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul hz2 ((hT₃ _ _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) hν)) (norm_nonneg _) (Nat.cast_nonneg _)
    have := Nat.cast_nonneg (α := ℝ)
      ((hypercubicNeighbours L d).dist (castLink L l).1 (castLink L l').1)
    linarith
  have h6 := norm_add_le ((Aᴴ * T * A) (castLink L l) (castLink L l') - ((‖z‖ ^ 2 : ℝ) : ℂ) *
    T (castLink L l) (castLink L l')) (((‖z‖ ^ 2 : ℝ) : ℂ) * (T (castLink L l) (castLink L l') -
      W (castLink L l) (castLink L l')))
  rw [mul_sub, sub_add_sub_cancel, ← mul_sub] at h6
  refine (h6.trans (add_le_add h4 h5)).trans ?_
  rw [← add_mul, hopEnergyError]
  refine (mul_le_mul_of_nonneg_left hdist (by positivity)).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  gcongr

end Torus

include H hr in
/-- **The frames of the cubes.** -/
theorem exists_isCubeFrame [Nonempty n] {C : ℕ → ℝ → ℝ → ℝ}
    (hF : HasHopFrame b d o e M J θ lam δ γ η ν W C) (hC : ∀ q M' m₀, 0 ≤ C q M' m₀)
    (hgδ : gap ≤ lam - δ) (hδ : 0 ≤ δ) (hδγ : lam + δ < γ) (hη : 0 ≤ η) (hν : 0 ≤ ν)
    (hηs : η * linkMass d ≤ Real.sqrt (Fintype.card n) / 4) (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ l, ‖t l‖ ≤ θ) (k : ℕ) :
    ∃ (φ : ConfigL2 (CubeSite k d) (κ × Finset n)) (E : ℝ)
      (B : Submodule ℂ (ConfigL2 (TorusSite 0 d) (κ × Finset n)))
      (_ : FiniteDimensional ℂ B), H.IsCubeFrame c hr hβ ht lam δ γ η ν W C k φ E B := by
  classical
  have h := cubeFits_two_mul_add k
  have hL := two_dvd_two_mul_add k
  have : Fact (1 < 2 * k + 4) := ⟨by omega⟩
  have hβ' : ∀ p, ‖liftPlaquettes (2 * k + 4) β p‖ ≤ θ := fun p ↦ hβ _
  have ht' : ∀ l, ‖liftHops (2 * k + 4) t l‖ ≤ θ := fun l ↦ ht _
  set F : Finset (TorusTerm (2 * k + 4) d) := Finset.univ.map (cubeTerm h) with hFdef
  obtain ⟨m, Ψ, E, Φ, τ, h1, h2, h3⟩ := hF (by omega) hL c ((cubeLift d (2 * k + 4)).trans r)
    (cubePlaquettes k β) (cubeHops k t) (fun p ↦ by
      rw [cubePlaquettes]
      split_ifs
      exacts [hβ' p, by rw [norm_zero]; exact H.coupling_nonneg])
    (fun l ↦ by
      rw [cubeHops]
      split_ifs
      exacts [ht' l, by rw [norm_zero]; exact H.coupling_nonneg])
  have hsum : ∑ i, latticeTerm b (2 * k + 4) d ((cubeLift d (2 * k + 4)).trans r)
      (cubePlaquettes k β) (cubeHops k t) i = (torusInteraction (d := d) H.unitary H.link
        ((cubeLift d (2 * k + 4)).trans r) (liftPlaquettes _ β) (liftHops _ t)).hamiltonianOn F :=
    sum_latticeTerm_restrict H.unitary H.link _ _ _ F
  rw [hsum] at h1
  have hT := Interaction.isSelfAdjoint_hamiltonianOn
    (Φ := torusInteraction (d := d) H.unitary H.link ((cubeLift d (2 * k + 4)).trans r)
      (liftPlaquettes _ β) (liftHops _ t)) (isSelfAdjoint_latticeTerm H.unitary H.link) F
  have hk : ∀ k, k ≠ 0 → E 0 + gap ≤ E k := fun k hk ↦ by
    obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk
    linarith [(abs_le.1 (h2 k')).1]
  have h4 := h1.isSectorGroundState hT (g := gap) (by linarith) hk
  obtain ⟨φ, hφ⟩ := H.exists_cubeState (by omega) h hL c (rank_lift hr) hβ' ht' h4
  have hb := H.containsBox_lift (k := k) c h hL hr (agreesOnCube_lift h β t)
  have hG := fun ψ hψ ↦ h1.cut_mem hT hb.apply (fun ψ hψ ↦ cut_mem_neutralSubspace H.det H.constant
    H.left H.right H.unitary (isSublattice_cube h) hψ) (fun j ↦ by
      have h3 := abs_le.1 (h2 j)
      exact ⟨by linarith [H.gap_pos], by linarith⟩) (ψ := ψ) hψ
  refine ⟨φ, E 0, _, inferInstance, ?_, H.isMovedBand_cube c h hL hr (agreesOnCube_lift h β t) h1 h2
    hβ ht hδ (by linarith [H.gap_pos]) hδγ, fun q M' m₀ A hA hAs hAm hlow hq R hR ↦ ?_, ?_⟩
  · rw [IsCubeState, hφ]
    exact h4
  · obtain ⟨Φ', z, k1, k2, k3, k4, k5, -, k6⟩ := h3 m₀ ((norm_nonneg _).trans hAm)
    exact exists_combination_cube (H := H) c hr h hL hG hφ (h1.orthonormal.1 0) k1
      (h1.span_eq.symm.trans k2.symm) k3 k5 hη hηs hA hq (hC _ _ _)
      (k6 q M' _ (H.isLowOperator_toTorus c h hL hr hq hA hAs hAm hlow)) hR
  · obtain ⟨Φ', z, k1, k2, k3, k4, k5, ⟨T, k6, k7, k8⟩, -⟩ := h3 0 le_rfl
    rw [hsum] at k6
    have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
    refine ⟨‖z‖ ^ 2, ⟨?_, ?_⟩, fun l l' hl hl' ↦ ⟨?_, ?_⟩⟩
    · have := pow_le_pow_left₀ (by positivity) k3 2
      rw [div_pow, hn] at this
      linarith
    · have := pow_le_pow_left₀ (by positivity) k4 2
      rwa [hn] at this
    · exact norm_overlap_cube_le (H := H) c hr h hL hG hφ k1 (h1.span_eq.symm.trans k2.symm) k4 k5
        hη (q := max (cubeNorm l.1) (cubeNorm l'.1)) (le_max_left _ _) (le_max_right _ _)
          (by omega) (by omega)
    · exact exists_energy_cube (H := H) c hr h hL hG hφ k1 (h1.span_eq.symm.trans k2.symm) k4 k5
        (agreesOnCube_lift h β t) hβ ht hη hδ hν k6 k7 k8
          (q := max (cubeNorm l.1) (cubeNorm l'.1)) (le_max_left _ _) (le_max_right _ _)
            (by omega) (by omega)

end Sequence

end IsQuarkSector

end MatterSites

end YangMills

end LGT

end
