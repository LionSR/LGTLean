/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkTranslation
import LGTLean.Reduction.DynamicsSymmetry
import LGTLean.Reduction.ProductVacuum.StringNetUnique

/-!
# The translations of `ℤ^d` commute with the dynamics

* `LGT.YangMills.MatterSites.toTorus_latticeTerm`: near the origin the plaquettes and hops of `ℤ^d`
  act on a large torus as those of the torus.
* `LGT.YangMills.MatterSites.IsQuarkSector.translation_mul_latticeTerm`: **the translation carries a
  term of the interaction of `ℤ^d` to the translated term**, if the couplings are invariant.
* `LGT.YangMills.MatterSites.IsQuarkSector.translationHom_limitDynamics`: **the translations by
  vectors that preserve the staggering commute with the dynamics of the infinite lattice.**
-/

open Filter ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum Topology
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

/-! ### The terms on a torus -/

variable (d L) in
/-- The plaquettes and links of the torus in `ℤ^d`. -/
def liftTerm : TorusTerm L d → TorusTerm 0 d :=
  Sum.map (Prod.map (cubeLift d L) id) (Prod.map (cubeLift d L) id)

theorem liftTerm_injective : Function.Injective (liftTerm d L) :=
  ((cubeLift d L).injective.prodMap Function.injective_id).sumMap
    ((cubeLift d L).injective.prodMap Function.injective_id)

theorem liftTerm_cubeTerm (h : CubeFits k L) (i : CubeTerm k d) :
    liftTerm d L (cubeTerm h i) = cubeTerm cubeFits_zero i := by
  rcases i with p | l
  · exact congrArg Sum.inl (Prod.ext (cubeLift_centredVertex h _) rfl)
  · exact congrArg Sum.inr (Prod.ext (cubeLift_centredVertex h _) rfl)

theorem liftTerm_termShift (h : CubeFits k L) {v : Fin d → ZMod 0} {i : TorusTerm L d}
    (hi : cubeNorm (termBase i) + cubeNorm v ≤ k) :
    liftTerm d L (termShift (castVertex L v) i) = termShift v (liftTerm d L i) := by
  rcases i with p | l
  · exact congrArg Sum.inl (Prod.ext (cubeLift_add_castVertex h (x := p.1) hi) rfl)
  · exact congrArg Sum.inr (Prod.ext (cubeLift_add_castVertex h (x := l.1) hi) rfl)

/-- **The plaquettes and hops of `ℤ^d` on a large torus** are those of the torus. -/
theorem toTorus_latticeTerm (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) {r : (Fin d → ZMod 0) ↪ ℕ}
    (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) (h : CubeFits k L) (c : ZMod 2)
    {β : PlaquetteIndex 0 d → ℂ} {t : (Fin d → ZMod 0) × Fin d → ℂ} {β' : PlaquetteIndex L d → ℂ}
    {t' : (Fin d → ZMod L) × Fin d → ℂ} (hβ : AgreesOnCube h β t β' t') (i : CubeTerm k d) :
    toTorus L o c (latticeTerm b 0 d r β t (cubeTerm cubeFits_zero i)) =
      latticeTerm b L d ((cubeLift d L).trans r) β' t' (cubeTerm h i) := by
  classical
  refine ext_ketL2_apply fun x z ↦ ?_
  rw [compressTo_ketL2_apply]
  change latticeTerm b 0 d r β t _ (ketL2 (liftConfig n d L o c z)) (liftConfig n d L o c x) = _
  have hlift : ∀ (x : TorusSite L d → κ × Finset n) s, liftConfig n d L o c x (liftSite d L s) =
      x s := fun x s ↦ extendEmb_apply _ _ _ s
  have hcomp : ∀ x : TorusSite L d → κ × Finset n,
      liftConfig n d L o c x ∘ cubeSite cubeFits_zero = x ∘ cubeSite h := fun x ↦ funext fun s ↦ by
    rw [Function.comp_apply, Function.comp_apply, ← liftSite_cubeSite h, hlift]
  rw [apply_ketL2_eq_of_extends _ _ (latticeTerm_extend hU hUl hr cubeFits_zero _ i),
    apply_ketL2_eq_of_extends _ _ (latticeTerm_extend hU hUl (rank_lift hr) h _ i), hcomp, hcomp,
    rank_cube_lift, funext hβ.plaquette, funext hβ.hop]
  refine if_congr ⟨fun h1 s hs ↦ ?_, fun h1 s hs ↦ ?_⟩ rfl rfl
  · rw [← hlift x, ← hlift z]
    refine h1 _ ?_
    rintro ⟨a, ha⟩
    rw [← liftSite_cubeSite h] at ha
    exact hs ⟨a, (liftSite d L).injective ha⟩
  · by_cases h2 : ∃ s', liftSite d L s' = s
    · obtain ⟨s', rfl⟩ := h2
      rw [hlift, hlift]
      refine h1 s' ?_
      rintro ⟨a, rfl⟩
      exact hs ⟨a, (liftSite_cubeSite h a).symm⟩
    · rw [liftConfig, extendStaggered, extendEmb_apply_of_notMem _ _ _ h2,
        extendEmb_apply_of_notMem _ _ _ h2]

namespace IsQuarkSector

variable (H : IsQuarkSector b d f o e M J θ gap) (c : ZMod 2) {r : (Fin d → ZMod 0) ↪ ℕ}
  (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {v : Fin d → ZMod 0}
  {β : PlaquetteIndex 0 d → ℂ} {t : (Fin d → ZMod 0) × Fin d → ℂ}

include H hr in
/-- **The translation carries a term of the interaction of `ℤ^d` to the translated term.** -/
theorem translation_mul_latticeTerm (hβv : ∀ p, β (plaquetteShift v p) = β p)
    (htv : ∀ l, t (torusLinkShift v l) = t l) (i : TorusTerm 0 d) :
    translation r v * latticeTerm b 0 d r β t i =
      latticeTerm b 0 d r β t (termShift v i) * translation r v := by
  classical
  have hP := Unitary.mem_iff.1 (translation_mem_unitary (κ := κ) (n := n) (r := r) (v := v))
  have hmem := fun i ↦ latticeTerm_mem_neutralNet (o := o) H.left H.right H.unitary H.link hr
    (β := β) (t := t) i
  have hA := H.translation_conj_mem (v := v) (hmem i)
  suffices hA' : translation r v * latticeTerm b 0 d r β t i * star (translation r v) =
      latticeTerm b 0 d r β t (termShift v i) by
    rw [← hA', mul_assoc, hP.1, mul_one]
  obtain ⟨q, hq⟩ := exists_siteNorm_le (latticeSites 0 d i ∪
    ((latticeSites 0 d i).map (siteShift v).toEmbedding ∪ latticeSites 0 d (termShift v i)))
  set m := cubeNorm (termBase i) + cubeNorm (termBase (termShift v i)) with hm
  set k := q + m + 4 * cubeNorm v + 1 with hk
  set K := k + cubeNorm v + 1 with hK
  set L := 2 * K + 4 with hL
  have h : CubeFits K L := cubeFits_two_mul_add K
  have h' : CubeFits k L := .inr (by omega)
  obtain ⟨i₀, hi₀⟩ := exists_cubeTerm (cubeFits_zero : CubeFits k 0) (i := i) (by omega)
  obtain ⟨i₁, hi₁⟩ := exists_cubeTerm (cubeFits_zero : CubeFits K 0) (i := termShift v i) (by omega)
  have hidx : cubeTerm h i₁ = termShift (castVertex L v) (cubeTerm h' i₀) := by
    refine liftTerm_injective ?_
    rw [liftTerm_cubeTerm, hi₁, liftTerm_termShift h, liftTerm_cubeTerm, hi₀]
    have h1 : cubeNorm (termBase (cubeTerm h' i₀)) ≤ k := by
      rcases i₀ with p | l <;> exact cubeNorm_centredVertex_le h' _
    omega
  have hW := Unitary.mem_iff.1 (fockSymmetry_mem_unitary (b := b) (Λ := hypercubicTorus L d)
    (σV := Equiv.addRight (castVertex L v)) (σE := torusLinkShift (castVertex L v)) (n := n)
      ((cubeLift d L).trans r) H.unitary)
  refine eq_of_compressTo_eq (φ := liftSite d L)
    (y := staggeredVacuum n _ o (staggering (dvd_zero 2) 0))
    (stringRegion_mono Finset.subset_union_left ((mem_neutralNet _).1 hA).1)
    (stringRegion_mono Finset.subset_union_right ((mem_neutralNet _).1 (hmem _)).1)
    (fun s hs ↦ ?_) ?_
  · have h1 := map_originSites (L := L) (d := d) (q := q) (k := K) (by omega) h
    obtain ⟨s', -, h2⟩ := Finset.mem_map.1
      (h1 ▸ mem_originSites.2 (hq s (Finset.mem_union_right _ hs)))
    exact ⟨s', h2⟩
  · refine (H.toTorus_translation hr h (q := q) (by omega)
      (fun s hs ↦ hq s (Finset.mem_union_left _ hs)) (hmem i) 0).trans ?_
    have h1 := toTorus_latticeTerm (o := o) H.unitary H.link hr h' 0
      (agreesOnCube_moved (L := L) h h' (by omega) hβv htv) i₀
    have h2 := toTorus_latticeTerm (o := o) H.unitary H.link hr h 0 (agreesOnCube_lift h β t) i₁
    rw [hi₀] at h1
    rw [hi₁] at h2
    rw [h1, fockSymmetry_mul_latticeTerm H.unitary H.link, ← hidx, mul_assoc, hW.2, mul_one]
    exact h2.symm

omit [Fintype n] [LinearOrder n] in
/-- A permutation of the sites and a function of the configurations. -/
theorem latticeSymmetry_phase {V E : Type*} {a : (E ⊕ V → κ × Finset n) → ZMod 2}
    {σV : Equiv.Perm V} {σE : Equiv.Perm E} (u : (E ⊕ V → κ × Finset n) → ℝ) (s : ℝ)
    (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) :
    latticeSymmetry a σV σE (phase u s ψ) = phase u s
      (phase (fun x ↦ u (x ∘ MatterLattice.siteEquiv σV σE) - u x) s
        (latticeSymmetry a σV σE ψ)) := lp.ext <| funext fun x ↦ by
  rw [latticeSymmetry_apply, phase_apply, phase_apply, phase_apply, latticeSymmetry_apply]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, mul_comm (paritySign _ : ℂ)]
  congr 3
  push_cast
  ring

variable {c} in
omit [LinearOrder n] in
/-- The energies of the sites are invariant. -/
theorem siteEnergies_siteShift (hv : hypercubicParity (dvd_zero 2) v = 0) (s : TorusSite 0 d)
    (a : κ × Finset n) : siteEnergies o e (staggering (dvd_zero 2) c) M J (siteShift v s) a =
      siteEnergies o e (staggering (dvd_zero 2) c) M J s a := by
  rcases s with l | w
  · rfl
  · change siteEnergies o e (staggering (dvd_zero 2) c) M J (.inr (w + v)) a = _
    simp only [siteEnergies, Sum.elim_inr, staggering, hypercubicParity_add, hv, add_zero]
    rfl

include hr in
/-- **The translations commute with the dynamics of the infinite lattice.** -/
theorem translationHom_limitDynamics (hv : hypercubicParity (dvd_zero 2) v = 0)
    (hβv : ∀ p, β (plaquetteShift v p) = β p) (htv : ∀ l, t (torusLinkShift v l) = t l)
    (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ) (s : ℝ)
    (A : starQuasiLocal (H.isCommutantNet (r := r))) :
    H.translationHom r v (limitDynamics H.isCommutantNet
      (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c).isOnSite s A) =
    limitDynamics H.isCommutantNet (H.isUniform_infiniteInteraction hr β t hβ ht)
      (H.hasLocalParts c).isOnSite s (H.translationHom r v A) := by
  classical
  have hP := Unitary.mem_iff.1 (translation_mem_unitary (κ := κ) (n := n) (r := r) (v := v))
  have h1 := semiconjBy_limitDynamics_of_perm H.isCommutantNet
    (H.isUniform_infiniteInteraction hr β t hβ ht) (H.hasLocalParts c).isOnSite
    (C := translation r v) (termShift v) (latticeSymmetry_phase _)
    (fun Y A hA s ↦ commute_phase_of_mem_stringRegion (S := Y) (fun x z hxz ↦ ?_)
      ((mem_neutralNet _).1 hA).1 s)
    (H.translation_mul_latticeTerm hr hβv htv) (A := A) (A' := H.translationHom r v A) (by
      change translation r v * _ = translation r v * _ * star (translation r v) * translation r v
      rw [mul_assoc (_ * _), hP.1, mul_one]) s
  · refine Subtype.ext ?_
    change translation r v * _ * star (translation r v) = _
    rw [h1.eq, mul_assoc, hP.2, mul_one]
  · have h2 := tailEnergy_comp_sub (π := siteShift v)
      (u := siteEnergies (n := n) o e (staggering (dvd_zero 2) c) M J)
      (siteEnergies_siteShift hv) (S := Y.map (siteShift v).symm.toEmbedding) (x := x) (y := z)
      fun s hs ↦ hxz _ fun h3 ↦ hs (Finset.mem_map.2 ⟨_, h3, (siteShift v).symm_apply_apply s⟩)
    linarith

end IsQuarkSector

end MatterSites

end YangMills

end LGT

end
