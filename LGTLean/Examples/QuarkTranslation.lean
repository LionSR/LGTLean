/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonTranslation
import LGTLean.Examples.TorusTranslation
import LGTLean.Net.CommutantNetSymmetry
import LGTLean.Reduction.SectorSymmetry

/-!
# The limit state of quarks at half filling is invariant under translations

Let the plaquettes and hops on `ℤ^d` be invariant under the translation by a vector `v` that
preserves the staggering of the mass, that is, with an even sum of the components.

* `LGT.YangMills.MatterSites.fockSymmetry_mul_latticeTerm`: the translation of a torus moves the
  plaquettes and the hops, with any couplings.
* `LGT.YangMills.MatterSites.IsQuarkSector.IsLimitState.apply_translation`: **the limit of the
  ground states of the tori is invariant under the translation of `ℤ^d`.** No invariance of the
  couplings on the tori is needed: the moved ground state of a torus is the ground state for the
  moved couplings, which agree with the couplings of `ℤ^d` in a smaller cube.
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

/-! ### The translation of a torus -/

section Torus

variable [NeZero L] (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : (Fin d → ZMod L) ↪ ℕ) (v : Fin d → ZMod L)

/-- The translation of the states of a torus. -/
abbrev torusTranslation (b : Module.Basis κ ℂ (Space D)) (r : (Fin d → ZMod L) ↪ ℕ)
    (v : Fin d → ZMod L) : ConfigL2 (TorusSite L d) (κ × Finset n) →L[ℂ]
      ConfigL2 (TorusSite L d) (κ × Finset n) :=
  fockSymmetry b (hypercubicTorus L d) r (Equiv.addRight v) (torusLinkShift v)

/-- The translation of the plaquettes and the links. -/
abbrev termShift (v : Fin d → ZMod L) : Equiv.Perm (TorusTerm L d) :=
  Equiv.sumCongr (plaquetteShift v) (torusLinkShift v)

include hU hUl

/-- **The translation of a torus moves the terms of the interaction**, and the couplings with
them. -/
theorem fockSymmetry_mul_latticeTerm (β : PlaquetteIndex L d → ℂ)
    (t : (Fin d → ZMod L) × Fin d → ℂ) (i : TorusTerm L d) :
    torusTranslation b r v *
        latticeTerm b L d r (β ∘ plaquetteShift v) (t ∘ torusLinkShift v) i =
      latticeTerm b L d r β t (termShift v i) * torusTranslation b r v := by
  classical
  have h0 := (isLatticeSymmetry_torusShift v).fermionSymmetry_fermionCoupling (b := b) (fun _ ↦ rfl)
    (fun _ ↦ rfl) r (MatterLattice.isFermionMatter_fock_lattice (V := Fin d → ZMod L) hU) hUl
    (β := fun _ ↦ Sum.elim β t (termShift v i)) (t := fun _ ↦ Sum.elim β t (termShift v i))
    (fun _ ↦ rfl) (fun _ ↦ rfl) i
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have h1 := h0 ψ
  rw [latticeTerm_eq_quarkTerm, latticeTerm_eq_quarkTerm]
  rcases i with p | l <;> exact h1

/-- The same for the sum over a set of terms. -/
theorem fockSymmetry_mul_sum_latticeTerm (β : PlaquetteIndex L d → ℂ)
    (t : (Fin d → ZMod L) × Fin d → ℂ) :
    torusTranslation b r v *
        ∑ i, latticeTerm b L d r (β ∘ plaquetteShift v) (t ∘ torusLinkShift v) i =
      (∑ i, latticeTerm b L d r β t i) * torusTranslation b r v := by
  classical
  rw [Finset.mul_sum, Finset.sum_mul, ← Equiv.sum_comp (termShift v) fun i ↦
    latticeTerm b L d r β t i * _]
  exact Finset.sum_congr rfl fun i _ ↦ fockSymmetry_mul_latticeTerm hU hUl r v β t i

omit hU hUl in
theorem torusTranslation_mul_neg (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    torusTranslation (n := n) b r v * torusTranslation b r (-v) = 1 := by
  rw [fockSymmetry_mul r hU, ← fockSymmetry_one (b := b) (Λ := hypercubicTorus L d) r hU]
  congr 1
  · ext x
    simp
  · ext l <;> simp [torusLinkShift]

omit hUl in
/-- The adjoint is the translation by the opposite vector. -/
theorem star_torusTranslation : star (torusTranslation (n := n) b r v) =
    torusTranslation b r (-v) := by
  have h1 := (Unitary.mem_iff.1 (fockSymmetry_mem_unitary (b := b) (Λ := hypercubicTorus L d)
    (σV := Equiv.addRight v) (σE := torusLinkShift v) (n := n) r hU)).1
  rw [← mul_one (star _), ← torusTranslation_mul_neg (b := b) r v hU, ← mul_assoc, h1, one_mul]

omit hU hUl in
/-- The translation preserves the energies of the sites. -/
theorem torusTranslation_energy (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {s : (Fin d → ZMod L) →
    Bool} (hs : ∀ w, s (w + v) = s w) (φ z : ConfigL2 (TorusSite L d) (κ × Finset n))
    (hz : ∀ x, z x = ((∑ c, siteEnergies o e s M J c (x c) : ℝ) : ℂ) * φ x)
    (x : TorusSite L d → κ × Finset n) : torusTranslation b r v z x =
      ((∑ c, siteEnergies o e s M J c (x c) : ℝ) : ℂ) * torusTranslation b r v φ x := by
  classical
  have h1 : ∑ c, siteEnergies o e s M J c ((x ∘ siteShift v) c) =
      ∑ c, siteEnergies o e s M J c (x c) := by
    rw [← Equiv.sum_comp (siteShift v) fun c ↦ siteEnergies o e s M J c (x c)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rcases c with l | w
    · rfl
    · change siteEnergies o e s M J (.inr w) (x (.inr (w + v))) =
        siteEnergies o e s M J (.inr (w + v)) (x (.inr (w + v)))
      simp only [siteEnergies, Sum.elim_inr, hs]
  rw [fockSymmetry_apply_eq r hU, fockSymmetry_apply_eq r hU, hz, h1]
  ring

omit hUl in
/-- The translation preserves the neutral gauge-invariant states. -/
theorem torusTranslation_mem_neutralSubspace (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {s : (Fin d → ZMod L) → Bool}
    {ψ : ConfigL2 (TorusSite L d) (κ × Finset n)}
    (hψ : ψ ∈ neutralSubspace b (hypercubicTorus L d) o s) :
    torusTranslation b r v ψ ∈ neutralSubspace b (hypercubicTorus L d) o s := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := Fin d → ZMod L) hU
  have h1 := (isLatticeSymmetry_torusShift v).relabelL2_mem_physicalSubspace (b := b)
    (bm := FermionFock.basis n) (matter := fun _ ↦ FermionFock.matter D) (fun _ ↦ rfl) hl hr
      hF.unitary hψ.1
  exact ⟨MatterLattice.reorderL2_mem_physicalSubspace hF hl hr _ _ h1,
    fermionSymmetry_mem_numberSubspace hF r hψ.2⟩

/-- **The moved ground state** is the ground state for the moved couplings. -/
theorem isSectorGroundState_torusTranslation (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {s : (Fin d → ZMod L) → Bool}
    (hs : ∀ w, s (w + v) = s w) {β : PlaquetteIndex L d → ℂ} {t : (Fin d → ZMod L) × Fin d → ℂ}
    {Ω : ConfigL2 (TorusSite L d) (κ × Finset n)} {E m : ℝ}
    (h : IsSectorGroundState (neutralProj b (hypercubicTorus L d) o s)
      (fun x ↦ ∑ c, siteEnergies o e s M J c (x c))
      (∑ i, latticeTerm b L d r (β ∘ plaquetteShift v) (t ∘ torusLinkShift v) i) Ω E m) :
    IsSectorGroundState (neutralProj b (hypercubicTorus L d) o s)
      (fun x ↦ ∑ c, siteEnergies o e s M J c (x c)) (∑ i, latticeTerm b L d r β t i)
      (torusTranslation b r v Ω) E m := by
  classical
  have hmem := fun v ψ hψ ↦
    torusTranslation_mem_neutralSubspace (o := o) (s := s) hU r v hl hr (ψ := ψ) hψ
  have hs' : ∀ w, s (w + -v) = s w := fun w ↦ by rw [← hs, neg_add_cancel_right]
  refine h.symmetry (fockSymmetry_mem_unitary r hU) (commute_neutralProj (hmem v) ?_)
    (torusTranslation_energy r v hU hs) ?_ (fockSymmetry_mul_sum_latticeTerm hU hUl r v β t)
  · rw [star_torusTranslation hU]
    exact hmem (-v)
  · rw [star_torusTranslation hU]
    exact torusTranslation_energy r (-v) hU hs'

end Torus

/-! ### The limit state -/

namespace IsQuarkSector

variable (H : IsQuarkSector b d f o e M J θ gap) (c : ZMod 2) {r : (Fin d → ZMod 0) ↪ ℕ}
  (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {v : Fin d → ZMod 0}

omit [LinearOrder n] in
/-- There is a sign for the translation by `v`. -/
theorem exists_translation (v : Fin d → ZMod 0) :
    ∃ a, IsMovedExponent (κ := κ) (n := n) (E := (Fin d → ZMod 0) × Fin d) r (Equiv.addRight v) a :=
  exists_isReorderExponent _ _ _

/-- The sign of the translation by `v`. -/
def translationSign (r : (Fin d → ZMod 0) ↪ ℕ) (v : Fin d → ZMod 0) :
    (TorusSite 0 d → κ × Finset n) → ZMod 2 :=
  (exists_translation (κ := κ) (n := n) (r := r) v).choose

/-- **The translation by `v`** on the states of `ℤ^d`. -/
def translation (r : (Fin d → ZMod 0) ↪ ℕ) (v : Fin d → ZMod 0) :
    ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n) :=
  latticeSymmetry (translationSign r v) (Equiv.addRight v) (torusLinkShift v)

omit [LinearOrder n] in
theorem isMovedExponent_translationSign (v : Fin d → ZMod 0) :
    IsMovedExponent r (Equiv.addRight v) (translationSign (κ := κ) (n := n) r v) :=
  (exists_translation (κ := κ) (n := n) (r := r) v).choose_spec

omit [LinearOrder n] in
theorem translation_mem_unitary : translation (κ := κ) (n := n) r v ∈ _root_.unitary
    (ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)) :=
  latticeSymmetry_mem_unitary

include H in
/-- The translation moves the local operators. -/
theorem translation_conj_mem {Y : Finset (TorusSite 0 d)}
    {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    (hA : A ∈ (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region Y) :
    translation r v * A * star (translation r v) ∈
      (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region
        (Y.map (siteShift v).toEmbedding) :=
  latticeSymmetry_conj_mem H.left H.right H.unitary (fun _ ↦ rfl) (fun _ ↦ dst_torusLinkShift v _)
    (isMovedExponent_translationSign v) hA

/-- **The translation by `v`** on the C*-algebra of the neutral gauge-invariant local operators. -/
def translationHom (r : (Fin d → ZMod 0) ↪ ℕ) (v : Fin d → ZMod 0) :
    starQuasiLocal (H.isCommutantNet (r := r)) →⋆ₐ[ℂ] starQuasiLocal (H.isCommutantNet (r := r)) :=
  symmetryHom _ translation_mem_unitary fun _ _ hA ↦ ⟨_, H.translation_conj_mem (v := v) hA⟩

/-- The staggering of a torus and the translations that preserve it. -/
theorem staggering_add_castVertex {L : ℕ} (hL : 2 ∣ L) (c : ZMod 2)
    (hv : hypercubicParity (dvd_zero 2) v = 0) (w : Fin d → ZMod L) :
    staggering hL c (w + castVertex L v) = staggering hL c w := by
  have h1 : hypercubicParity hL (castVertex L v) = hypercubicParity (dvd_zero 2) v :=
    Finset.sum_congr rfl fun i _ ↦ by
      refine (map_intCast (ZMod.castHom hL (ZMod 2)) _).trans ?_
      exact (map_intCast (ZMod.castHom (dvd_zero 2) (ZMod 2)) (show ℤ from v i)).symm
  rw [staggering, staggering, hypercubicParity_add, h1, hv, add_zero]

/-- The moved couplings on a torus agree with those of `ℤ^d` in a smaller cube. -/
theorem agreesOnCube_moved {k k' L : ℕ} (h : CubeFits k L) (h' : CubeFits k' L)
    (hk : k' + cubeNorm v + 1 ≤ k) {β : PlaquetteIndex 0 d → ℂ} {t : (Fin d → ZMod 0) × Fin d → ℂ}
    (hβv : ∀ p, β (plaquetteShift v p) = β p) (htv : ∀ l, t (torusLinkShift v l) = t l) :
    AgreesOnCube h' β t (liftPlaquettes L β ∘ plaquetteShift (castVertex L v))
      (liftHops L t ∘ torusLinkShift (castVertex L v)) := by
  have h1 : ∀ x : Fin d → Fin (2 * k' + 1),
      cubeLift d L (centredVertex h' x + castVertex L v) =
        centredVertex cubeFits_zero x + v := fun x ↦ by
    rw [cubeLift_add_castVertex h, cubeLift_centredVertex]
    have := cubeNorm_centredVertex_le h' x
    omega
  refine ⟨fun p ↦ ?_, fun l ↦ ?_⟩
  · rw [← hβv]
    exact congrArg β (Prod.ext (h1 _) rfl)
  · rw [← htv]
    exact congrArg t (Prod.ext (h1 _) rfl)

include H hr in
/-- The translation of an operator near the origin, on a large torus. -/
theorem toTorus_translation {k L : ℕ} [NeZero L] (h : CubeFits k L) {q : ℕ}
    (hq : q + 4 * cubeNorm v + 1 ≤ k) {Y : Finset (TorusSite 0 d)}
    (hY : ∀ s ∈ Y, cubeNorm (siteBase s) ≤ q)
    {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    (hA : A ∈ (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region Y)
    (c : ZMod 2) : toTorus L o c (translation r v * A * star (translation r v)) =
      torusTranslation b ((cubeLift d L).trans r) (castVertex L v) * toTorus L o c A *
        star (torusTranslation b ((cubeLift d L).trans r) (castVertex L v)) := by
  obtain ⟨a', ha', hW⟩ := exists_fockSymmetry_eq (n := n) (b := b) (Λ := hypercubicTorus L d)
    (σV := Equiv.addRight (castVertex L v)) (σE := torusLinkShift (castVertex L v))
      ((cubeLift d L).trans r) H.unitary
  have h1 : torusTranslation (n := n) b ((cubeLift d L).trans r) (castVertex L v) =
      latticeSymmetry a' (Equiv.addRight (castVertex L v)) (torusLinkShift (castVertex L v)) := hW
  rw [h1]
  exact toTorus_latticeSymmetry_conj (b := b) (o := o) hr (isMovedExponent_translationSign v)
    ha' h c hq hY hA

include H hr in
/-- **The mean values of a moved operator on a torus.** -/
theorem vectorFunctional_translation {k L : ℕ} [NeZero L] (h : CubeFits k L) {q : ℕ}
    (hq : q + 4 * cubeNorm v + 1 ≤ k) {Y : Finset (TorusSite 0 d)}
    (hY : ∀ s ∈ Y, cubeNorm (siteBase s) ≤ q)
    {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    (hA : A ∈ (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region Y)
    (c : ZMod 2) (Ω : ConfigL2 (TorusSite L d) (κ × Finset n)) :
    vectorFunctional (embedL2 (liftConfig n d L o c) Ω)
        (translation r v * A * star (translation r v)) =
      vectorFunctional (embedL2 (liftConfig n d L o c) (torusTranslation b ((cubeLift d L).trans r)
        (-castVertex L v) Ω)) A := by
  rw [vectorFunctional_liftConfig, vectorFunctional_liftConfig,
    ← star_torusTranslation (b := b) H.unitary, ← vectorFunctional_conj,
    H.toTorus_translation hr h hq hY hA c]

end IsQuarkSector

/-- **The limit state is invariant under translations.** Let the couplings on `ℤ^d` be invariant
under the translation by `v`, and let `v` preserve the staggering of the mass. Then the limit `ω` of
the ground states of the tori satisfies `ω(τ_v(A)) = ω(A)`. -/
theorem IsQuarkSector.IsLimitState.apply_translation {H : IsQuarkSector b d f o e M J θ gap}
    {c : ZMod 2} {r : (Fin d → ZMod 0) ↪ ℕ} {hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w}
    {v : Fin d → ZMod 0} {β : PlaquetteIndex 0 d → ℂ} {t : (Fin d → ZMod 0) × Fin d → ℂ}
    {ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ} {hβ : ∀ p, ‖β p‖ ≤ θ}
    {ht : ∀ l, ‖t l‖ ≤ θ} (h : H.IsLimitState c hr ω hβ ht)
    (hv : hypercubicParity (dvd_zero 2) v = 0) (hβv : ∀ p, β (plaquetteShift v p) = β p)
    (htv : ∀ l, t (torusLinkShift v l) = t l) (A : starQuasiLocal (H.isCommutantNet (r := r))) :
    ω (H.translationHom r v A) = ω A := by
  have hcont : Continuous fun A ↦ ω (H.translationHom r v A) :=
    (map_continuous ω).comp (map_continuous (H.translationHom r v))
  have hdense : Dense {A : starQuasiLocal (H.isCommutantNet (r := r)) | ∃ Y,
      (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _) ∈ (neutralNet b (hypercubicTorus 0 d)
        (mem_rankStrings_iff_notMem r) o).region Y} := fun A ↦
    Metric.mem_closure_iff.2 fun η hη ↦ by
      obtain ⟨Y, B, hB, hAB⟩ := exists_norm_sub_lt (H.isCommutantNet (r := r)) A.property hη
      exact ⟨⟨B, mem_starQuasiLocal_of_mem_region _ hB⟩, ⟨Y, hB⟩, by rwa [dist_eq_norm]⟩
  refine hdense.induction (P := fun A ↦ ω (H.translationHom r v A) = ω A) ?_
    (isClosed_eq hcont (map_continuous ω)) A
  rintro A ⟨Y, hA⟩
  obtain ⟨q, hq⟩ := exists_siteNorm_le Y
  have hA' := H.translation_conj_mem (v := v) hA
  have hq' : ∀ s ∈ Y.map (siteShift v).toEmbedding, cubeNorm (siteBase s) ≤ q + cubeNorm v :=
    fun s hs ↦ by
      obtain ⟨s, hs', rfl⟩ := Finset.mem_map.1 hs
      refine (congrArg cubeNorm (siteBase_siteShift v s)).trans_le ((cubeNorm_add_le _ _).trans ?_)
      exact Nat.add_le_add_right (hq s hs') _
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  set μ := cubeRate d gap (2 * θ * Fintype.card n) with hμ
  have hμ0 : 0 < μ := cubeRate_pos (d := d) H.gap_pos (2 * θ * Fintype.card n)
  have h1 : Tendsto (fun k ↦ 2 * cubeError d μ (q + cubeNorm v) (k + (cubeNorm v + 1)) *
      ‖H.translationHom r v A‖ + 2 * cubeError d μ q k * ‖A‖) atTop (𝓝 0) := by
    have h2 := ((tendsto_cubeError (d := d) hμ0 (q + cubeNorm v)).comp
      (tendsto_add_atTop_nat (cubeNorm v + 1))).const_mul 2 |>.mul_const ‖H.translationHom r v A‖
    have h3 := ((tendsto_cubeError (d := d) hμ0 q).const_mul 2).mul_const ‖A‖
    simpa using h2.add h3
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop (q + 4 * cubeNorm v + 1)] with k hk
  set K := k + (cubeNorm v + 1) with hK
  set L := 2 * K + 4 with hL
  have hL2 : 2 ∣ L := two_dvd_two_mul_add K
  have hfit : CubeFits K L := cubeFits_two_mul_add K
  have hfit' : CubeFits k L := .inr (by omega)
  have hβ' : ∀ p, ‖liftPlaquettes L β p‖ ≤ θ := fun p ↦ hβ _
  have ht' : ∀ l, ‖liftHops L t l‖ ≤ θ := fun l ↦ ht _
  obtain ⟨Ω, E, hΩ⟩ := H.exists_groundState (by omega) hL2 c ((cubeLift d L).trans r) hβ' ht'
    Finset.univ
  have h2 := h.norm_sub_le L (by omega) hL2 K hfit _ _ hβ' ht' (agreesOnCube_lift _ β t) Ω E hΩ
    (H.translationHom r v A) _ _ hA' hq' (by omega)
  -- the moved ground state
  have h3 : IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL2 c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL2 c) M J c' (x c'))
      (∑ i, latticeTerm b L d ((cubeLift d L).trans r)
        (liftPlaquettes L β ∘ plaquetteShift (castVertex L v))
          (liftHops L t ∘ torusLinkShift (castVertex L v)) i)
      (torusTranslation b ((cubeLift d L).trans r) (-castVertex L v) Ω) E gap := by
    refine isSectorGroundState_torusTranslation H.unitary H.link _ _ H.left H.right (fun w ↦ ?_) ?_
    · rw [← IsQuarkSector.staggering_add_castVertex hL2 c hv, neg_add_cancel_right]
    · have h4 : (liftPlaquettes L β ∘ plaquetteShift (castVertex L v)) ∘
          plaquetteShift (-castVertex L v) = liftPlaquettes L β := funext fun p ↦
        congrArg (liftPlaquettes L β) (Prod.ext (neg_add_cancel_right _ _) rfl)
      have h5 : (liftHops L t ∘ torusLinkShift (castVertex L v)) ∘
          torusLinkShift (-castVertex L v) = liftHops L t := funext fun l ↦
        congrArg (liftHops L t) (Prod.ext (neg_add_cancel_right _ _) rfl)
      rw [h4, h5]
      exact hΩ
  have h4 := h.norm_sub_le L (by omega) hL2 k hfit' _ _ (fun p ↦ hβ' _) (fun l ↦ ht' _)
    (IsQuarkSector.agreesOnCube_moved hfit hfit' (by omega) hβv htv) _ E h3 A Y q hA hq (by omega)
  rw [← H.vectorFunctional_translation hr hfit (by omega) hq hA c Ω] at h4
  have h5 := norm_sub_le_norm_sub_add_norm_sub (ω (H.translationHom r v A))
    (vectorFunctional (embedL2 (liftConfig n d L o c) Ω)
      (translation r v * (A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] _) *
        star (translation r v))) (ω A)
  refine h5.trans (add_le_add ?_ h4)
  rw [norm_sub_rev]
  exact h2


end MatterSites

end YangMills

end LGT

end
