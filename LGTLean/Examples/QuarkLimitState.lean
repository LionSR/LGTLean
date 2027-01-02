/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TorusComparison

/-!
# One limit state of quarks at half filling on `ℤ^d`

Quarks at half filling with a uniform gap on the neutral gauge-invariant states of all tori of even
period (`LGT.YangMills.MatterSites.IsQuarkSector`), with arbitrary plaquettes and hops of size at
most `θ` on `ℤ^d`, which may depend on the place. This file proves that the ground states have one
limit on the gauge-invariant local operators that conserve the number of quarks
(`LGT.YangMills.MatterSites.neutralNet`).

* `LGT.YangMills.MatterSites.IsQuarkSector.isLocalVacuumSequence`: the states with couplings
  in the cubes with the coordinates `-k, …, k` are ground states with a gap whose mean values
  converge uniformly on the operators of a region, in the sense of `LGT.IsLocalVacuumSequence`.
* `LGT.YangMills.MatterSites.IsQuarkSector.existsUnique_limitState`: **there is one state `ω` of the
  C*-algebra of these operators to which the ground states of all tori converge**, without the
  choice of a subsequence, for all couplings on the tori that agree with those of `ℤ^d` in growing
  cubes, with an error that decays exponentially with the size of the cube; `ω` is invariant under
  the dynamics of the infinite lattice, and the generator of the dynamics in the Hilbert space of
  `ω` has `0` as a simple eigenvalue and the rest of its spectrum in `[m, ∞)`.

*Not claimed.* The statement is about the limits of the ground states of tori, and of the states
with couplings in cubes. It does not say that the dynamics on `ℤ^d` has no other ground state.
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

variable {d L k : ℕ} {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ}
  {e : κ → ℝ} {M J θ gap : ℝ}

/-! ### The torus in the infinite lattice -/

variable (d L) in
/-- The sites of the torus in `ℤ^d`. -/
abbrev liftSite : TorusSite L d ↪ TorusSite 0 d := siteEmb (cubeLift d L) (cubeLiftLink d L)

variable (n) in
/-- **The configurations of the torus in those of `ℤ^d`**, extended by the state without energy. -/
abbrev liftConfig (d L : ℕ) (o : κ) (c : ZMod 2) :
    (TorusSite L d → κ × Finset n) ↪ (TorusSite 0 d → κ × Finset n) :=
  extendStaggered n o (cubeLift d L) (cubeLiftLink d L) (staggering (dvd_zero 2) c)

variable (n) in
/-- The configurations of a cube in those of a torus or of `ℤ^d`. -/
abbrev cubeConfig (h : CubeFits k L) (hL : 2 ∣ L) (o : κ) (c : ZMod 2) :
    (CubeSite k d → κ × Finset n) ↪ (TorusSite L d → κ × Finset n) :=
  extendStaggered n o (centredVertex h) (centredLink h) (staggering hL c)

theorem liftSite_cubeSite (h : CubeFits k L) (a : CubeSite k d) :
    liftSite d L (cubeSite h a) = cubeSite cubeFits_zero a := by
  rcases a with l | v
  · exact congrArg Sum.inl (cubeLiftLink_centredLink h l)
  · exact congrArg Sum.inr (cubeLift_centredVertex h v)

omit [LinearOrder n] in
theorem liftConfig_cubeConfig (h : CubeFits k L) (hL : 2 ∣ L) (c : ZMod 2)
    (z : CubeSite k d → κ × Finset n) :
    liftConfig n d L o c (cubeConfig n h hL o c z) =
      cubeConfig n cubeFits_zero (dvd_zero 2) o c z := by
  funext s
  by_cases hs : ∃ a, liftSite d L a = s
  · obtain ⟨a, rfl⟩ := hs
    rw [liftConfig, extendStaggered, extendEmb_apply]
    by_cases ha : ∃ a', cubeSite h a' = a
    · obtain ⟨a', rfl⟩ := ha
      rw [liftSite_cubeSite, cubeConfig, cubeConfig, extendStaggered, extendStaggered,
        extendEmb_apply, extendEmb_apply]
    · have ha' : ¬∃ a', cubeSite cubeFits_zero a' = liftSite d L a := fun ⟨a', h1⟩ ↦
        ha ⟨a', (liftSite d L).injective (by rw [liftSite_cubeSite, h1])⟩
      rw [cubeConfig, cubeConfig, extendStaggered, extendStaggered,
        extendEmb_apply_of_notMem _ _ _ ha, extendEmb_apply_of_notMem _ _ _ ha']
      rcases a with l | v
      · rfl
      · change (o, fill n (staggering hL c v || false)) =
          (o, fill n (staggering (dvd_zero 2) c (cubeLift d L v) || false))
        rw [staggering_cubeLift hL]
  · have hs' : ¬∃ a', cubeSite (d := d) (k := k) cubeFits_zero a' = s := fun ⟨a', h1⟩ ↦
      hs ⟨cubeSite h a', by rw [liftSite_cubeSite, h1]⟩
    rw [liftConfig, cubeConfig, extendStaggered, extendStaggered,
      extendEmb_apply_of_notMem _ _ _ hs, extendEmb_apply_of_notMem _ _ _ hs']

omit [LinearOrder n] in
theorem embedL2_liftConfig_cubeConfig (h : CubeFits k L) (hL : 2 ∣ L) (c : ZMod 2)
    (φ : ConfigL2 (CubeSite k d) (κ × Finset n)) :
    embedL2 (liftConfig n d L o c) (embedL2 (cubeConfig n h hL o c) φ) =
      embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ := by
  have h1 : (embedL2 (liftConfig n d L o c)).toContinuousLinearMap ∘L
      (embedL2 (cubeConfig n h hL o c)).toContinuousLinearMap =
        (embedL2 (cubeConfig (d := d) n cubeFits_zero (dvd_zero 2) o c)).toContinuousLinearMap :=
    ext_ketL2 fun z ↦ by
      change embedL2 _ (embedL2 _ (ketL2 z)) = embedL2 _ (ketL2 z)
      rw [embedL2_ketL2, embedL2_ketL2, embedL2_ketL2, liftConfig_cubeConfig]
  exact DFunLike.congr_fun h1 φ

/-- The compression of an operator of `ℤ^d` to the torus. -/
abbrev toTorus (L : ℕ) (o : κ) (c : ZMod 2)
    (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)) :
    ConfigL2 (TorusSite L d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite L d) (κ × Finset n) :=
  compressTo (liftSite d L) (staggeredVacuum n _ o (staggering (dvd_zero 2) c)) A

omit [LinearOrder n] in
theorem vectorFunctional_liftConfig (c : ZMod 2) (Ω : ConfigL2 (TorusSite L d) (κ × Finset n))
    (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)) :
    vectorFunctional (embedL2 (liftConfig n d L o c) Ω) A =
      vectorFunctional Ω (toTorus L o c A) :=
  (inner_compressTo A Ω Ω).symm

/-- The couplings of `ℤ^d` on the plaquettes of the torus. -/
def liftPlaquettes (L : ℕ) (β : PlaquetteIndex 0 d → ℂ) (p : PlaquetteIndex L d) : ℂ :=
  β (cubeLift d L p.1, p.2)

/-- The couplings of `ℤ^d` on the links of the torus. -/
def liftHops (L : ℕ) (t : (Fin d → ZMod 0) × Fin d → ℂ) (l : (Fin d → ZMod L) × Fin d) : ℂ :=
  t (cubeLiftLink d L l)

/-- **Couplings on the torus that agree with those of `ℤ^d` in a cube.** -/
structure AgreesOnCube (h : CubeFits k L) (β : PlaquetteIndex 0 d → ℂ)
    (t : (Fin d → ZMod 0) × Fin d → ℂ) (β' : PlaquetteIndex L d → ℂ)
    (t' : (Fin d → ZMod L) × Fin d → ℂ) : Prop where
  /-- The plaquettes. -/
  plaquette : ∀ p, β' (centredPlaquette h p) = β (centredPlaquette cubeFits_zero p)
  /-- The hops. -/
  hop : ∀ l, t' (centredLink h l) = t (centredLink cubeFits_zero l)

theorem agreesOnCube_lift (h : CubeFits k L) (β : PlaquetteIndex 0 d → ℂ)
    (t : (Fin d → ZMod 0) × Fin d → ℂ) :
    AgreesOnCube h β t (liftPlaquettes L β) (liftHops L t) where
  plaquette _ := congrArg β (Prod.ext (cubeLift_centredVertex h _) rfl)
  hop l := congrArg t (cubeLiftLink_centredLink h l)

/-! ### Local operators on a torus -/

section Operators

variable {r : (Fin d → ZMod 0) ↪ ℕ} (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w)

include hr in
theorem rank_lift (v w : Fin d → ZMod L) (h : cubeNorm v < cubeNorm w) :
    ((cubeLift d L).trans r) v < ((cubeLift d L).trans r) w := hr _ _ h

theorem rank_cube_lift (h : CubeFits k L) :
    (centredVertex h).trans ((cubeLift d L).trans r) = (centredVertex cubeFits_zero).trans r :=
  Function.Embedding.ext fun x ↦ congrArg r (cubeLift_centredVertex h x)

theorem exists_siteNorm_le (Y : Finset (TorusSite 0 d)) :
    ∃ m : ℕ, ∀ c ∈ Y, cubeNorm (siteBase c) ≤ m :=
  ⟨Y.sup fun c ↦ cubeNorm (siteBase c), fun _ hc ↦
    Finset.le_sup (f := fun c ↦ cubeNorm (siteBase c)) hc⟩

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr' : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
  {Y : Finset (TorusSite 0 d)} (hA : A ∈ (neutralNet b (hypercubicTorus 0 d)
    (mem_rankStrings_iff_notMem r) o).region Y) {m : ℕ}
  (hY : ∀ c ∈ Y, cubeNorm (siteBase c) ≤ m) (hk : m + 1 ≤ k)

include hr hl hr' hU hA hY hk

/-- **A neutral gauge-invariant local operator of `ℤ^d` on a torus** that contains a cube around its
sites: it is an even operator on the same sites and commutes with the projection on the neutral
gauge-invariant states. -/
theorem exists_toTorus [NeZero L] (h : CubeFits k L) (c : ZMod 2) (s : (Fin d → ZMod L) → Bool) :
    ∃ Y' : Finset (TorusSite L d), (∀ a ∈ Y', cubeNorm (siteBase a) ≤ m) ∧
      toTorus L o c A ∈ stringRegion
        (vertexParity (E := (Fin d → ZMod L) × Fin d) (κ := κ) (fockSign _ n) ∅)
          (vertexStrings _ (rankStrings ((cubeLift d L).trans r))) Y' ∧
        Commute (neutralProj b (hypercubicTorus L d) o s) (toTorus L o c A) ∧
        (∀ g, Commute (gaugeL2 b (FermionFock.basis n) (hypercubicTorus L d)
          (fun _ ↦ FermionFock.matter D) g) (toTorus L o c A)) ∧
        ∀ x z, toTorus L o c A (ketL2 z) x ≠ 0 →
          totalNumber Finset.card x = totalNumber Finset.card z ∧
            ∀ c', idleValue o ∅ c' x = idleValue o ∅ c' z := by
  obtain ⟨Z, rfl⟩ := exists_cubeRegion Y hY hk
  have hmap : Z.map (cubeSite cubeFits_zero) = (Z.map (cubeSite h)).map (liftSite d L) := by
    rw [Finset.map_map]
    exact congrArg (fun φ ↦ Z.map φ)
      (Function.Embedding.ext fun a ↦ (liftSite_cubeSite h a).symm)
  have hnorm : ∀ a ∈ Z.map (cubeSite h), cubeNorm (siteBase a) ≤ m := fun a ha ↦ by
    have h1 := hY (liftSite d L a) (by rw [hmap]; exact Finset.mem_map_of_mem _ ha)
    rcases a with l | v <;> exact h1
  rw [hmap] at hA
  -- the strings and the ends in the cube
  have hstr : ∀ v, (.inr v : TorusSite L d) ∈ Z.map (cubeSite h) → rankStrings r (cubeLift d L v) =
      (rankStrings ((cubeLift d L).trans r) v).map (cubeLift d L) := fun v hv ↦
    rankStrings_map fun w hw ↦ by
      have h1 : cubeNorm v ≤ k := (hnorm _ hv).trans (by omega)
      obtain ⟨x, hx⟩ := mem_range_centredVertex hr cubeFits_zero (v := cubeLift d L v) (k := k)
        (by rw [cubeNorm_cubeLift]; exact h1) hw
      exact ⟨centredVertex h x, by rw [cubeLift_centredVertex, hx]⟩
  have hends : ∀ l, (.inl l : TorusSite L d) ∈ Z.map (cubeSite h) →
      (hypercubicTorus 0 d).src (cubeLiftLink d L l) =
        cubeLift d L ((hypercubicTorus L d).src l) ∧
      (hypercubicTorus 0 d).dst (cubeLiftLink d L l) =
        cubeLift d L ((hypercubicTorus L d).dst l) := fun l hl' ↦ by
    refine ⟨rfl, ?_⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 hl'
    rcases a with l' | v
    · obtain rfl : centredLink h l' = l := Sum.inl_injective ha
      have h2 := (isSublattice_cube (d := d) h).dst l'
      have h3 := (isSublattice_cube (d := d) (k := k) cubeFits_zero).dst l'
      rw [h2, cubeLift_centredVertex, cubeLiftLink_centredLink, h3]
    · cases ha
  refine ⟨_, hnorm, compressTo_mem_stringRegion_neutral (mem_rankStrings_iff_notMem r) hstr hA _,
    commute_neutralProj (fun ψ hψ ↦ compressTo_mem_neutralSubspace hl hr' hU
      (mem_rankStrings_iff_notMem r) finite_links_hypercubicTorus hstr hends hA _ hψ) ?_,
    commute_gaugeL2_compressTo hl hr' hU (mem_rankStrings_iff_notMem r)
      finite_links_hypercubicTorus hstr hends hA _,
    fun _ _ hxz ↦ label_eq_of_compressTo_ne_zero (mem_rankStrings_iff_notMem r) hA _ hxz⟩
  intro ψ hψ
  rw [star_compressTo]
  exact compressTo_mem_neutralSubspace hl hr' hU (mem_rankStrings_iff_notMem r)
    finite_links_hypercubicTorus hstr hends
      ((isCommutantNet_neutralNet (mem_rankStrings_iff_notMem r) hl hr' hU).star_mem hA) _ hψ

end Operators

/-! ### The states with couplings in a cube -/

namespace IsQuarkSector

variable (H : IsQuarkSector b d f o e M J θ gap) (c : ZMod 2) {r : (Fin d → ZMod 0) ↪ ℕ}
  (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) (β : PlaquetteIndex 0 d → ℂ)
  (t : (Fin d → ZMod 0) × Fin d → ℂ)

theorem cubeFits_two_mul_add (k : ℕ) : CubeFits k (2 * k + 4) := .inr (by omega)

theorem two_dvd_two_mul_add (k : ℕ) : 2 ∣ 2 * k + 4 := ⟨k + 2, by ring⟩

include hr in
/-- **The couplings on `ℤ^d`** as an interaction in the net of the neutral gauge-invariant
operators. -/
def infiniteInteraction : (neutralNet b (hypercubicTorus 0 d)
    (mem_rankStrings_iff_notMem r) o).Interaction (latticeSites 0 d) :=
  ⟨latticeTerm b 0 d r β t, latticeTerm_mem_neutralNet H.left H.right H.unitary H.link hr⟩

theorem isUniform_infiniteInteraction (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) :
    (H.infiniteInteraction hr β t).IsUniform (termDegree d) 4 (2 * θ * Fintype.card n) where
  isSelfAdjoint_term := isSelfAdjoint_latticeTerm H.unitary H.link
  bound_nonneg := by have := H.coupling_nonneg; positivity
  norm_term_le := norm_latticeTerm_le H.unitary H.link hβ ht
  finite_setOf_mem := finite_latticeSites
  ncard_le := ncard_latticeSites_le
  card_le := card_latticeSites_le

include H in
/-- The net of the neutral gauge-invariant operators is a net of commutants. -/
theorem isCommutantNet : (neutralNet b (hypercubicTorus 0 d)
    (mem_rankStrings_iff_notMem r) o).IsCommutantNet :=
  isCommutantNet_neutralNet _ H.left H.right H.unitary

include H in
/-- **The energies of the sites of `ℤ^d`**, relative to one configuration of every class of
configurations that differ on finitely many sites. -/
theorem hasLocalParts (c : ZMod 2) : HasLocalParts (neutralNet b (hypercubicTorus 0 d)
    (mem_rankStrings_iff_notMem r) o)
      (tailEnergy (siteEnergies o e (staggering (dvd_zero 2) c) M J)) :=
  hasLocalParts_neutralNet _ H.left H.right H.unitary H.siteEnergies_eq

/-- **The ground state with the couplings of a cube**, as a state of the cube: its extension is the
ground state on the torus of period `2 k + 4`, and on every other torus. -/
def IsCubeState (k : ℕ) (φ : ConfigL2 (CubeSite k d) (κ × Finset n)) (E : ℝ) : Prop :=
  IsSectorGroundState
    (neutralProj b (hypercubicTorus (2 * k + 4) d) o (staggering (two_dvd_two_mul_add k) c))
    (fun x ↦ ∑ c', siteEnergies o e (staggering (two_dvd_two_mul_add k) c) M J c' (x c'))
    ((torusInteraction (d := d) H.unitary H.link ((cubeLift d (2 * k + 4)).trans r)
      (liftPlaquettes _ β) (liftHops _ t)).hamiltonianOn
        (Finset.univ.map (cubeTerm (cubeFits_two_mul_add k))))
    (embedL2 (cubeConfig n (cubeFits_two_mul_add k) (two_dvd_two_mul_add k) o c) φ) E gap

include hr in
theorem exists_isCubeState (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) (k : ℕ) :
    ∃ φ E, H.IsCubeState c (r := r) β t k φ E := by
  have hβ' : ∀ p, ‖liftPlaquettes (2 * k + 4) β p‖ ≤ θ := fun p ↦ hβ _
  have ht' : ∀ l, ‖liftHops (2 * k + 4) t l‖ ≤ θ := fun l ↦ ht _
  obtain ⟨Ω, E, hΩ⟩ := H.exists_groundState (by omega) (two_dvd_two_mul_add k) c
    ((cubeLift d (2 * k + 4)).trans r) hβ' ht'
      (Finset.univ.map (cubeTerm (cubeFits_two_mul_add k)))
  obtain ⟨φ, rfl⟩ := H.exists_cubeState (by omega) (cubeFits_two_mul_add k)
    (two_dvd_two_mul_add k) c (rank_lift hr) hβ' ht' hΩ
  exact ⟨φ, E, hΩ⟩

variable {β t} (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ)

include hr in
/-- **The mean values of the ground state on a torus with couplings in a cube** are those of the
state of the cube, for every torus. -/
theorem IsCubeState.mean_eq {H : IsQuarkSector b d f o e M J θ gap}
    {φ : ConfigL2 (CubeSite k d) (κ × Finset n)} {E : ℝ}
    (hφ : H.IsCubeState c (r := r) β t k φ E) [NeZero L] (hL3 : 3 ≤ L) (h : CubeFits k L)
    (hL : 2 ∣ L) {β' : PlaquetteIndex L d → ℂ} {t' : (Fin d → ZMod L) × Fin d → ℂ}
    (hβ' : ∀ p, ‖β' p‖ ≤ θ) (ht' : ∀ l, ‖t' l‖ ≤ θ) (hag : AgreesOnCube h β t β' t')
    {Ω : ConfigL2 (TorusSite L d) (κ × Finset n)} {E' : ℝ}
    (hΩ : IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
      ((torusInteraction (d := d) H.unitary H.link ((cubeLift d L).trans r) β' t').hamiltonianOn
        (Finset.univ.map (cubeTerm h))) Ω E' gap)
    (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)) :
    vectorFunctional (embedL2 (liftConfig n d L o c) Ω) A =
      vectorFunctional (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ) A := by
  obtain ⟨φ', rfl⟩ := H.exists_cubeState hL3 h hL c (rank_lift hr) hβ' ht' hΩ
  have hl := agreesOnCube_lift (cubeFits_two_mul_add k) β t
  obtain ⟨z, hz, h1⟩ := H.exists_eq_smul_cubeState (cubeFits_two_mul_add k) h
    (two_dvd_two_mul_add k) hL c (rank_lift hr) (rank_lift hr)
    (by rw [rank_cube_lift, rank_cube_lift]) (fun p ↦ (hl.plaquette p).trans (hag.plaquette p).symm)
    (fun l ↦ (hl.hop l).trans (hag.hop l).symm) hφ hΩ
  rw [embedL2_liftConfig_cubeConfig]
  exact vectorFunctional_eq_of_smul hz (by rw [h1, map_smul]) A

include hr in
/-- **The ground state on a torus against the state of a cube**: an error that decays exponentially
with the size of the cube, for all couplings on the torus that agree with those of `ℤ^d` in the
cube. Couplings may be absent outside the cube. -/
theorem IsCubeState.norm_sub_le {H : IsQuarkSector b d f o e M J θ gap} [Countable κ] (hd : 0 < d)
    {φ : ConfigL2 (CubeSite k d) (κ × Finset n)} {E : ℝ}
    (hφ : H.IsCubeState c (r := r) β t k φ E) [NeZero L] (hL3 : 3 ≤ L) (h : CubeFits k L)
    (hL : 2 ∣ L) {β' : PlaquetteIndex L d → ℂ} {t' : (Fin d → ZMod L) × Fin d → ℂ}
    (hβ' : ∀ p, ‖β' p‖ ≤ θ) (ht' : ∀ l, ‖t' l‖ ≤ θ) (hag : AgreesOnCube h β t β' t')
    {F : Finset (TorusTerm L d)} (hF : Finset.univ.map (cubeTerm h) ⊆ F)
    {Ω : ConfigL2 (TorusSite L d) (κ × Finset n)} {E' : ℝ}
    (hΩ : IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
      ((torusInteraction (d := d) H.unitary H.link ((cubeLift d L).trans r) β' t').hamiltonianOn
        F) Ω E' gap)
    {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    {Y : Finset (TorusSite 0 d)} (hA : A ∈ (neutralNet b (hypercubicTorus 0 d)
      (mem_rankStrings_iff_notMem r) o).region Y) {m : ℕ}
    (hY : ∀ a ∈ Y, cubeNorm (siteBase a) ≤ m) (hk : m + 1 ≤ k) :
    ‖vectorFunctional (embedL2 (liftConfig n d L o c) Ω) A -
        vectorFunctional (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ) A‖ ≤
      cubeError d (cubeRate d gap (2 * θ * Fintype.card n)) m k * ‖A‖ := by
  obtain ⟨Ω₀, E₀, hΩ₀⟩ := H.exists_groundState hL3 hL c ((cubeLift d L).trans r) hβ' ht'
    (Finset.univ.map (cubeTerm h))
  obtain ⟨Y', hY', hA', hPA, -⟩ := exists_toTorus hr H.left H.right H.unitary hA hY hk h c
    (staggering hL c)
  have h1 := H.norm_sub_cube_le hd hL3 h hL c ((cubeLift d L).trans r) hβ' ht' hF hΩ₀ hΩ hY' hA' hPA
  rw [← hφ.mean_eq c hr hL3 h hL hβ' ht' hag hΩ₀, vectorFunctional_liftConfig,
    vectorFunctional_liftConfig]
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_compressTo_le A) (cubeError_nonneg _ _ _))

/-! ### The cube states as states of `ℤ^d` -/

/-- The interaction of a cube. -/
theorem infiniteInteraction_cube (k : ℕ) (φ : ConfigL2 (CubeSite k d) (κ × Finset n)) :
    (H.infiniteInteraction hr β t).hamiltonianOn (Finset.univ.map (cubeTerm (k := k) cubeFits_zero))
      (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ) =
    embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c)
      ((∑ i, boxTerm b k d ((centredVertex cubeFits_zero).trans r)
        (fun p ↦ β (centredPlaquette cubeFits_zero p))
          (fun l ↦ t (centredLink cubeFits_zero l)) i) φ) := by
  rw [Interaction.hamiltonianOn, Finset.sum_map, _root_.sum_apply, _root_.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (latticeTerm_extend H.unitary H.link hr cubeFits_zero _ i).apply φ

variable (n d) in
/-- The state without energy on `ℤ^d`. -/
abbrev infiniteVacuum (o : κ) (c : ZMod 2) : TorusSite 0 d → κ × Finset n :=
  staggeredVacuum n ((Fin d → ZMod 0) × Fin d) o (staggering (dvd_zero 2) c)

include H in
/-- The energies of the configurations of a cube, up to a constant. -/
theorem tailEnergy_cubeConfig (k : ℕ) (z : CubeSite k d → κ × Finset n) :
    tailEnergy (siteEnergies o e (staggering (dvd_zero 2) c) M J)
        (cubeConfig n cubeFits_zero (dvd_zero 2) o c z) =
      ∑ c', siteEnergies o e
        (fun x ↦ staggering (dvd_zero 2) c (centredVertex cubeFits_zero x)) M J c' (z c') +
      tailEnergy (siteEnergies o e (staggering (dvd_zero 2) c) M J)
        (infiniteVacuum d n o c) := by
  rw [← sub_eq_iff_eq_add, tailEnergy_sub _ (Y := Finset.univ.map (cubeSite cubeFits_zero))
    fun a ha ↦ extendEmb_apply_of_notMem _ _ _ fun ⟨a', h'⟩ ↦
      ha (Finset.mem_map.2 ⟨a', Finset.mem_univ _, h'⟩), Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [siteEnergies_vacuum H.energy_vacuum, sub_zero]
  rw [show cubeConfig n cubeFits_zero (dvd_zero 2) o c z (cubeSite cubeFits_zero a) = z a from
    extendEmb_apply _ _ _ a]
  exact siteEnergies_siteEmb (fun _ ↦ rfl) a (z a)

/-- The projection on the neutral gauge-invariant states of a cube, as an operator of the infinite
lattice. -/
def cubeProj (b : Module.Basis κ ℂ (Space D)) (o : κ) (c : ZMod 2) (k : ℕ) :
    ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n) :=
  extendProj (cubeConfig n cubeFits_zero (dvd_zero 2) o c)
    (neutralProj b (hypercubicOpen (2 * k + 1) d) o
      fun x ↦ staggering (dvd_zero 2) c (centredVertex cubeFits_zero x))

include H in
theorem isSector_cubeProj (k : ℕ) : IsSector (cubeProj (d := d) b o c k)
    (tailEnergy (siteEnergies o e (staggering (dvd_zero 2) c) M J)) :=
  (isSector_neutral H.left H.right H.unitary H.siteEnergies_eq).extendProj
    (H.tailEnergy_cubeConfig c k)

theorem commute_cubeProj (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) (k : ℕ) :
    Commute (cubeProj (d := d) b o c k) ((H.infiniteInteraction hr β t).hamiltonianOn
      (Finset.univ.map (cubeTerm (k := k) cubeFits_zero))) := by
  have hV := Interaction.isSelfAdjoint_hamiltonianOn
    (H.isUniform_infiniteInteraction hr β t hβ ht).isSelfAdjoint_term
      (Finset.univ.map (cubeTerm (k := k) cubeFits_zero))
  have hW := isSelfAdjoint_of_embedL2 hV (H.infiniteInteraction_cube c hr k)
  refine commute_extendProj hV ?_ (H.infiniteInteraction_cube c hr k)
  have h1 : ∀ ψ ∈ neutralSubspace b (hypercubicOpen (2 * k + 1) d) o
      (fun x ↦ staggering (dvd_zero 2) c (centredVertex cubeFits_zero x)),
      (∑ i, boxTerm b k d ((centredVertex cubeFits_zero).trans r)
        (fun p ↦ β (centredPlaquette cubeFits_zero p))
          (fun l ↦ t (centredLink cubeFits_zero l)) i) ψ ∈
        neutralSubspace b (hypercubicOpen (2 * k + 1) d) o
          fun x ↦ staggering (dvd_zero 2) c (centredVertex cubeFits_zero x) := fun ψ hψ ↦ by
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [boxTerm_eq_quarkTerm]
    exact quarkTerm_mem_neutralSubspace H.left H.right H.unitary H.link _ i hψ
  refine commute_neutralProj h1 ?_
  rwa [hW.star_eq]

include hr in
/-- **The state of a cube is a ground state on `ℤ^d`** for the couplings in the cube, with a gap on
the neutral gauge-invariant states of the cube. -/
theorem IsCubeState.isSectorGroundState {H : IsQuarkSector b d f o e M J θ gap}
    {φ : ConfigL2 (CubeSite k d) (κ × Finset n)} {E : ℝ}
    (hφ : H.IsCubeState c (r := r) β t k φ E) :
    IsSectorGroundState (cubeProj (d := d) b o c k)
      (tailEnergy (siteEnergies o e (staggering (dvd_zero 2) c) M J))
      ((H.infiniteInteraction hr β t).hamiltonianOn
        (Finset.univ.map (cubeTerm (k := k) cubeFits_zero)))
      (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ)
      (E + tailEnergy (siteEnergies o e (staggering (dvd_zero 2) c) M J)
        (infiniteVacuum d n o c)) gap := by
  have h1 := H.containsBox (cubeFits_two_mul_add k) (two_dvd_two_mul_add k) c (rank_lift hr)
    (liftPlaquettes (2 * k + 4) β) (liftHops (2 * k + 4) t)
  have hl := agreesOnCube_lift (cubeFits_two_mul_add k) β t
  rw [rank_cube_lift, funext hl.plaquette, funext hl.hop] at h1
  refine hφ.transfer h1 (H.tailEnergy_cubeConfig c k) (H.infiniteInteraction_cube c hr k)
    (isSector_neutral H.left H.right H.unitary H.siteEnergies_eq) fun χ ↦ ?_
  rw [neutralProj_apply_eq_iff, neutralProj_apply_eq_iff,
    extend_mem_neutralSubspace_iff H.det H.constant H.left H.right H.unitary
      (isSublattice_cube (cubeFits_two_mul_add k))
      (staggering_centredVertex (two_dvd_two_mul_add k) c (cubeFits_two_mul_add k))]

include hr in
/-- **The local operators map the state of a large cube to neutral gauge-invariant states of the
cube.** -/
theorem IsCubeState.cubeProj_apply {H : IsQuarkSector b d f o e M J θ gap}
    {φ : ConfigL2 (CubeSite k d) (κ × Finset n)} {E : ℝ}
    (hφ : H.IsCubeState c (r := r) β t k φ E)
    {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    {Y : Finset (TorusSite 0 d)} (hA : A ∈ (neutralNet b (hypercubicTorus 0 d)
      (mem_rankStrings_iff_notMem r) o).region Y) {m : ℕ}
    (hY : ∀ a ∈ Y, cubeNorm (siteBase a) ≤ m) (hk : m + 1 ≤ k) :
    cubeProj (d := d) b o c k (A (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ)) =
      A (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ) := by
  obtain ⟨Z, rfl⟩ := exists_cubeRegion Y hY hk
  have hstr : ∀ v, (.inr v : CubeSite k d) ∈ Z →
      rankStrings r (centredVertex cubeFits_zero v) =
        (rankStrings ((centredVertex cubeFits_zero).trans r) v).map (centredVertex cubeFits_zero) :=
    fun v _ ↦ rankStrings_map fun w hw ↦ mem_range_centredVertex hr cubeFits_zero
      (cubeNorm_centredVertex_le cubeFits_zero v) hw
  have hsub := isSublattice_cube (d := d) (k := k) cubeFits_zero
  have h1 := (extends_compressTo_neutral (mem_rankStrings_iff_notMem r) hstr hA
    (infiniteVacuum d n o c)).apply φ
  have hφ' : φ ∈ neutralSubspace b (hypercubicOpen (2 * k + 1) d) o
      fun x ↦ staggering (dvd_zero 2) c (centredVertex cubeFits_zero x) := by
    have h2 := neutralProj_apply_eq_iff.1 hφ.apply_eq
    rwa [extend_mem_neutralSubspace_iff H.det H.constant H.left H.right H.unitary
      (isSublattice_cube (cubeFits_two_mul_add k))
      (staggering_centredVertex (two_dvd_two_mul_add k) c (cubeFits_two_mul_add k))] at h2
  have h3 := compressTo_mem_neutralSubspace H.left H.right H.unitary
    (mem_rankStrings_iff_notMem r) finite_links_hypercubicTorus hstr
    (fun l _ ↦ ⟨hsub.src l, hsub.dst l⟩) hA
    (infiniteVacuum d n o c) hφ'
  have h4 : A (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ) =
      embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (compressTo (cubeSite cubeFits_zero)
        (infiniteVacuum d n o c) A φ) := h1
  rw [h4, cubeProj, extendProj_embedL2, neutralProj_apply_eq_iff.2 h3]

theorem map_cubeTerm_subset {k k' : ℕ} (hk : k ≤ k') (h : CubeFits k L) (h' : CubeFits k' L) :
    Finset.univ.map (cubeTerm (d := d) h) ⊆ Finset.univ.map (cubeTerm h') := by
  rcases hk.eq_or_lt with rfl | hk
  · exact subset_rfl
  · intro i hi
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hi
    have h1 : cubeNorm (termBase (cubeTerm h a)) ≤ k := by
      rcases a with p | l <;> exact cubeNorm_centredVertex_le h _
    obtain ⟨a', ha'⟩ := exists_cubeTerm h' (i := cubeTerm h a) (by omega)
    exact Finset.mem_map.2 ⟨a', Finset.mem_univ _, ha'⟩

include hr in
/-- **The states of two cubes**: the distance of their mean values decays exponentially with the
size of the smaller one. -/
theorem IsCubeState.norm_sub_cube_le {H : IsQuarkSector b d f o e M J θ gap} [Countable κ]
    (hd : 0 < d) (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) {k' : ℕ} (hkk : k ≤ k')
    {φ : ConfigL2 (CubeSite k d) (κ × Finset n)} {E : ℝ}
    (hφ : H.IsCubeState c (r := r) β t k φ E)
    {φ' : ConfigL2 (CubeSite k' d) (κ × Finset n)} {E' : ℝ}
    (hφ' : H.IsCubeState c (r := r) β t k' φ' E')
    {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    {Y : Finset (TorusSite 0 d)} (hA : A ∈ (neutralNet b (hypercubicTorus 0 d)
      (mem_rankStrings_iff_notMem r) o).region Y) {m : ℕ}
    (hY : ∀ a ∈ Y, cubeNorm (siteBase a) ≤ m) (hk : m + 1 ≤ k) :
    ‖vectorFunctional (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ') A -
        vectorFunctional (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) φ) A‖ ≤
      cubeError d (cubeRate d gap (2 * θ * Fintype.card n)) m k * ‖A‖ := by
  have h : CubeFits k (2 * k' + 4) := .inr (by omega)
  have h1 := hφ.norm_sub_le c hr hd (by omega) h (two_dvd_two_mul_add k') (fun _ ↦ hβ _)
    (fun _ ↦ ht _) (agreesOnCube_lift h β t) (map_cubeTerm_subset hkk h (cubeFits_two_mul_add k'))
      hφ' hA hY hk
  rwa [embedL2_liftConfig_cubeConfig] at h1

include hr in
/-- **The states with couplings in growing cubes** are a sequence of ground states with a gap whose
mean values converge uniformly on the operators of a region. -/
theorem isLocalVacuumSequence [Countable κ] (hd : 0 < d) (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ l, ‖t l‖ ≤ θ) {φ : ∀ k, ConfigL2 (CubeSite k d) (κ × Finset n)} {E : ℕ → ℝ}
    (hφ : ∀ k, H.IsCubeState c (r := r) β t k (φ k) (E k)) :
    IsLocalVacuumSequence (H.infiniteInteraction hr β t)
      (tailEnergy (siteEnergies o e (staggering (dvd_zero 2) c) M J)) gap
      (fun k ↦ Finset.univ.map (cubeTerm (k := k) cubeFits_zero))
      (fun k ↦ embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k))
      fun k ↦ E k + tailEnergy (siteEnergies o e (staggering (dvd_zero 2) c) M J)
        (infiniteVacuum d n o c) where
  tendsto := tendsto_atTop_finset_of_monotone
    (fun _ _ h ↦ map_cubeTerm_subset h cubeFits_zero cubeFits_zero) fun i ↦ by
      obtain ⟨i', hi'⟩ := exists_cubeTerm (k := cubeNorm (termBase i) + 1) cubeFits_zero le_rfl
      exact ⟨_, Finset.mem_map.2 ⟨i', Finset.mem_univ _, hi'⟩⟩
  norm_eq_one k := ((hφ k).isSectorGroundState c hr).norm_eq_one
  eigen k := ((hφ k).isSectorGroundState c hr).eigen
  cauchy Y := by
    obtain ⟨m, hm⟩ := exists_siteNorm_le Y
    refine ⟨fun k ↦ if m + 1 ≤ k then cubeError d (cubeRate d gap (2 * θ * Fintype.card n)) m k
      else 2, ?_, fun k k' hk A hA ↦ ?_⟩
    · refine (tendsto_cubeError (d := d)
        (cubeRate_pos (d := d) H.gap_pos (2 * θ * Fintype.card n)) m).congr' ?_
      filter_upwards [eventually_ge_atTop (m + 1)] with k hk
      rw [ite_eq_left hk]
    · dsimp only
      split_ifs with h
      · exact (hφ k).norm_sub_cube_le c hr hd hβ ht hk (hφ k') hA hm h
      · have h1 : ∀ k, ‖vectorFunctional
            (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k)) A‖ ≤ ‖A‖ := fun k ↦
          (norm_vectorFunctional_apply_le _ _).trans_eq (by
            rw [((hφ k).isSectorGroundState c hr).norm_eq_one, one_pow, mul_one])
        have h2 := norm_sub_le (vectorFunctional
            (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k')) A) (vectorFunctional
            (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k)) A)
        linarith [h1 k, h1 k']
  gap Y := by
    obtain ⟨m, hm⟩ := exists_siteNorm_le Y
    filter_upwards [eventually_ge_atTop (m + 1)] with k hk
    exact ⟨cubeProj b o c k, H.isSector_cubeProj c k, H.commute_cubeProj c hr hβ ht k,
      (hφ k).isSectorGroundState c hr, fun A hA ↦ (hφ k).cubeProj_apply c hr hA hm hk⟩

variable (ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ)

/-- **The limit state of the ground states of tori**, for plaquettes `β` and hops `t` of size at
most `θ` on `ℤ^d`. -/
structure IsLimitState (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) : Prop where
  /-- It is a state. -/
  map_one : ω 1 = 1
  /-- **The ground states of all tori converge to it**, without the choice of a subsequence. The
  ground state on a torus of an even period `L ≥ 3`, with any couplings of size at most `θ` that
  agree with those of `ℤ^d` in the cube with the coordinates `-k, …, k`, has on the operators at a
  distance at most `m < k` from the origin the mean values of `ω`, up to an error that decays
  exponentially with `k` and does not depend on `L`. -/
  norm_sub_le : ∀ (L : ℕ) [NeZero L] (_ : 3 ≤ L) (hL : 2 ∣ L) (k : ℕ) (h : CubeFits k L)
    (β' : PlaquetteIndex L d → ℂ) (t' : (Fin d → ZMod L) × Fin d → ℂ),
    (∀ p, ‖β' p‖ ≤ θ) → (∀ l, ‖t' l‖ ≤ θ) → AgreesOnCube h β t β' t' → ∀ Ω E',
    IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
      (∑ i, latticeTerm b L d ((cubeLift d L).trans r) β' t' i) Ω E' gap →
    ∀ (A : starQuasiLocal (H.isCommutantNet (r := r))) (Y : Finset (TorusSite 0 d)) (m : ℕ),
      (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _) ∈ (neutralNet b
        (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region Y →
      (∀ a ∈ Y, cubeNorm (siteBase a) ≤ m) → m + 1 ≤ k →
      ‖vectorFunctional (embedL2 (liftConfig n d L o c) Ω)
          (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _) - ω A‖ ≤
        2 * cubeError d (cubeRate d gap (2 * θ * Fintype.card n)) m k * ‖A‖
  /-- **It is a ground state with a gap of the infinite lattice**: it is invariant under the
  dynamics, which is implemented by a strongly continuous unitary group in the Hilbert space of
  `ω`, and the generator of this group is a self-adjoint operator with `0` as a simple eigenvalue
  and the rest of its spectrum in `[gap, ∞)`. -/
  isGappedOperator : ∃ hω : IsStateFlow ω fun s ↦ (StarAlgHom.ofClass
      (limitDynamics H.isCommutantNet (H.isUniform_infiniteInteraction hr β t hβ ht)
        (H.hasLocalParts c).isOnSite s) :
          starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] _).toAlgHom.toLinearMap,
    IsGappedOperator hω.unitaryFlow.generator 0 gap

variable {ω}

/-- There is only one such state. -/
theorem IsLimitState.unique {H : IsQuarkSector b d f o e M J θ gap} {hβ : ∀ p, ‖β p‖ ≤ θ}
    {ht : ∀ l, ‖t l‖ ≤ θ} {ω ω' : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ}
    (h : H.IsLimitState c hr ω hβ ht) (h' : H.IsLimitState c hr ω' hβ ht) : ω = ω' := by
  refine DFunLike.ext _ _ fun A ↦ ?_
  have hc : ∀ ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ, Continuous ω := fun ω ↦
    map_continuous ω
  have hdense : Dense {A : starQuasiLocal (H.isCommutantNet (r := r)) | ∃ Y,
      (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _) ∈ (neutralNet b (hypercubicTorus 0 d)
        (mem_rankStrings_iff_notMem r) o).region Y} := fun A ↦
    Metric.mem_closure_iff.2 fun η hη ↦ by
      obtain ⟨Y, B, hB, hAB⟩ := exists_norm_sub_lt (H.isCommutantNet (r := r)) A.property hη
      exact ⟨⟨B, mem_starQuasiLocal_of_mem_region _ hB⟩, ⟨Y, hB⟩, by rwa [dist_eq_norm]⟩
  refine hdense.induction (P := fun A ↦ ω A = ω' A) ?_ (isClosed_eq (hc ω) (hc ω')) A
  rintro A ⟨Y, hA⟩
  obtain ⟨m, hm⟩ := exists_siteNorm_le Y
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have h1 : Tendsto (fun k ↦ 4 * cubeError d (cubeRate d gap (2 * θ * Fintype.card n)) m k * ‖A‖)
      atTop (𝓝 0) := by
    simpa using ((tendsto_cubeError (d := d) (cubeRate_pos (d := d) H.gap_pos
      (2 * θ * Fintype.card n)) m).const_mul 4).mul_const ‖A‖
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with k hk
  have hβ' : ∀ p, ‖liftPlaquettes (2 * k + 4) β p‖ ≤ θ := fun p ↦ hβ _
  have ht' : ∀ l, ‖liftHops (2 * k + 4) t l‖ ≤ θ := fun l ↦ ht _
  obtain ⟨Ω, E, hΩ⟩ := H.exists_groundState (by omega) (two_dvd_two_mul_add k) c
    ((cubeLift d (2 * k + 4)).trans r) hβ' ht' Finset.univ
  have h2 := fun {ω} (hω : H.IsLimitState c hr ω hβ ht) ↦ hω.norm_sub_le (2 * k + 4) (by omega)
    (two_dvd_two_mul_add k) k (cubeFits_two_mul_add k) _ _ hβ' ht' (agreesOnCube_lift _ β t) Ω E hΩ
      A Y m hA hm hk
  have h3 := norm_sub_le_norm_sub_add_norm_sub (ω A) (vectorFunctional
    (embedL2 (liftConfig n d (2 * k + 4) o c) Ω)
      (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _)) (ω' A)
  have h4 := h2 h
  rw [norm_sub_rev] at h4
  linarith [h2 h']

include hr in
/-- **The limit of the states with couplings in growing cubes is the limit state.** -/
theorem isLimitState_of_isCubeState [Countable κ] (hd : 0 < d) (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ l, ‖t l‖ ≤ θ) {φ : ∀ k, ConfigL2 (CubeSite k d) (κ × Finset n)} {E : ℕ → ℝ}
    (hφ : ∀ k, H.IsCubeState c (r := r) β t k (φ k) (E k))
    {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    (hω : ∀ A : starQuasiLocal (H.isCommutantNet (r := r)), Tendsto (fun k ↦ vectorFunctional
      (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k))
        (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _)) atTop (𝓝 (ω A))) :
    H.IsLimitState c hr ω hβ ht := by
  have hs := H.isLocalVacuumSequence c hr hd hβ ht hφ
  refine ⟨h1, ?_,
    hs.isStateFlow (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c) hω,
    hs.isGappedOperator (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c) hω
      H.gap_pos⟩
  intro L _ hL3 hL k h β' t' hβ' ht' hag Ω E' hΩ A Y m hA hY hk
  have h2 := (hφ k).norm_sub_le c hr hd hL3 h hL hβ' ht' hag (Finset.subset_univ _) hΩ hA hY hk
  have h3 := IsLocalVacuumSequence.norm_state_sub_le hω (A := A) (k := k) fun k' hk' ↦
    (hφ k).norm_sub_cube_le c hr hd hβ ht hk' (hφ k') hA hY hk
  have h4 := norm_sub_le_norm_sub_add_norm_sub (vectorFunctional (embedL2 (liftConfig n d L o c) Ω)
    (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _)) (vectorFunctional
      (embedL2 (cubeConfig n cubeFits_zero (dvd_zero 2) o c) (φ k))
        (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _)) (ω A)
  rw [norm_sub_rev (ω A)] at h3
  have h5 : ‖(A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ]
    ConfigL2 (TorusSite 0 d) (κ × Finset n))‖ = ‖A‖ := rfl
  rw [h5] at h2 h3
  linarith

/-- **One limit state.** Let quarks at half filling have the gap `gap` on the neutral
gauge-invariant states of all tori of even period, for all plaquettes and hops of size at most `θ`.
For such couplings on `ℤ^d`, `d ≥ 1`, which may depend on the place, the ground states of the tori
have one limit `ω` on the C*-algebra of the neutral gauge-invariant local operators, and `ω` is a
ground state with the gap `gap` of the infinite lattice. -/
theorem existsUnique_limitState [Countable κ] (hd : 0 < d) (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ l, ‖t l‖ ≤ θ) :
    ∃! ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ, H.IsLimitState c hr ω hβ ht := by
  choose φ E hφ using H.exists_isCubeState c hr β t hβ ht
  have hs := H.isLocalVacuumSequence c hr hd hβ ht hφ
  obtain ⟨ω, h1, hω⟩ := hs.exists_state (H.isCommutantNet (r := r))
  exact existsUnique_of_exists_of_unique ⟨ω, H.isLimitState_of_isCubeState c hr hd hβ ht hφ h1 hω⟩
    fun _ _ h h' ↦ h.unique c hr h'

end IsQuarkSector

end MatterSites

end YangMills

end LGT

end
