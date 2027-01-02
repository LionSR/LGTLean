/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkHoleEnergies
import LGTLean.Examples.StringTermEmbedding
import LGTLean.Reduction.SectorBox

/-!
# The neutral gauge-invariant states of a part of a lattice

Let `Λ'` be a part of the finite lattice `Λ` with staggered quarks, for example an open box in a
torus, and let the states of `Λ'` be extended by the state without energy: no flux, the vertices of
the one sublattice empty and those of the other full.

* `LGT.YangMills.MatterSites.gaugeL2_extend`: a gauge transformation of `Λ` acts on an extended
  state as its restriction acts on the state of `Λ'`. The links between `Λ'` and the rest carry no
  flux, and an empty or full vertex is gauge invariant for matrices of determinant one.
* `LGT.YangMills.MatterSites.extend_mem_neutralSubspace_iff`: **an extended state is gauge invariant
  with as many quarks as holes if and only if the state of `Λ'` is.**
* `LGT.YangMills.MatterSites.cut_mem_neutralSubspace`: the projection on the extended states
  preserves these states.
* `LGT.YangMills.MatterSites.sum_quarkHoleEnergy_extend`: the energies are the same.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

/-- **Products of operators on the sites and the extension of configurations**: if the factors
outside the part fix the state `y`, the product acts on the extended states as the product of the
factors of the part. -/
theorem extendFinsupp_of_isSiteProduct {𝔼 𝔼' σ M : Type*} [Fintype 𝔼] [Fintype 𝔼']
    [AddCommGroup M] [Module ℂ M] {B : Module.Basis σ ℂ M} {φ : 𝔼' ↪ 𝔼} {y : 𝔼 → σ}
    {X : Module.End ℂ ((𝔼 → σ) →₀ ℂ)} {X' : Module.End ℂ ((𝔼' → σ) →₀ ℂ)}
    {A : 𝔼 → Module.End ℂ M} {A' : 𝔼' → Module.End ℂ M} (h : IsSiteProduct B X A)
    (h' : IsSiteProduct B X' A') (hA : ∀ c, A (φ c) = A' c)
    (hy : ∀ s ∉ Set.range φ, A s (B (y s)) = B (y s)) (x : (𝔼' → σ) →₀ ℂ) :
    X (PatternGap.extendFinsupp φ y x) = PatternGap.extendFinsupp φ y (X' x) := by
  classical
  have key : X ∘ₗ PatternGap.extendFinsupp φ y = PatternGap.extendFinsupp φ y ∘ₗ X' := by
    refine (configBasisL2 𝔼' σ).ext fun z ↦ (configBasisL2 𝔼 σ).repr.injective (Finsupp.ext
      fun w ↦ ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, extendFinsupp_basis, h]
    have h1 : ∀ s ∉ Set.range φ, extendEmb φ y z s = y s := fun s hs ↦
      extendEmb_apply_of_notMem φ y z hs
    have h2 : ∀ u : (𝔼' → σ) →₀ ℂ, ∀ w', (configBasisL2 𝔼 σ).repr
        (PatternGap.extendFinsupp φ y u) (extendEmb φ y w') = (configBasisL2 𝔼' σ).repr u w' :=
      fun u w' ↦ Finsupp.mapDomain_apply_of_injective (extendEmb φ y).injective u w'
    have h3 : ∀ s ∉ Set.range φ, B.repr (A s (B (extendEmb φ y z s))) (w s) =
        if y s = w s then 1 else 0 := fun s hs ↦ by
      rw [h1 s hs, hy s hs, B.repr_self, Finsupp.single_apply]
    by_cases hw : w ∈ Set.range (extendEmb φ y)
    · obtain ⟨w', rfl⟩ := hw
      rw [h2, h']
      refine (Fintype.prod_of_injective φ φ.injective _ _ (fun s hs ↦ ?_) fun c ↦ ?_).symm
      · rw [h3 s hs, extendEmb_apply_of_notMem φ y w' hs, ite_eq_left rfl]
      · rw [extendEmb_apply, extendEmb_apply, hA]
    · have h4 : (configBasisL2 𝔼 σ).repr (PatternGap.extendFinsupp φ y
          (X' (configBasisL2 𝔼' σ z))) w = 0 := Finsupp.mapDomain_of_notMem_range _ _ hw
      rw [h4]
      obtain ⟨s, hs, hne⟩ : ∃ s ∉ Set.range φ, y s ≠ w s := by
        by_contra! hcon
        refine hw ⟨w ∘ φ, funext fun s ↦ ?_⟩
        by_cases hs : ∃ c, φ c = s
        · obtain ⟨c, rfl⟩ := hs
          exact extendEmb_apply φ y _ c
        · rw [extendEmb_apply_of_notMem φ y _ hs]
          exact hcon s hs
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [h3 s hs, ite_eq_right hne])
  exact LinearMap.congr_fun key x

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E V' E' : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [DecidableEq V'] [DecidableEq E'] [Fintype V'] [Fintype E']
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {Λ' : Lattice V' E'} {o : κ}
  {iV : V' ↪ V} {iE : E' ↪ E} {s : V → Bool} {s' : V' → Bool}

/-- The extension of the states of the part by the state without energy. -/
abbrev extendStaggered (n : Type*) [Fintype n] (o : κ) (iV : V' ↪ V) (iE : E' ↪ E)
    (s : V → Bool) : (E' ⊕ V' → κ × Finset n) ↪ (E ⊕ V → κ × Finset n) :=
  extendEmb (siteEmb iV iE) (staggeredVacuum n E o s)

section Gauge

variable (hdet : ∀ g, (D g).det = 1) (ho : ∃ r, b o = algebraMap ℂ (Space D) r)

include hdet ho in
omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- **The state without energy is gauge invariant at every site.** -/
theorem gaugeFactor_apply_staggeredVacuum (g : V → G) (c : E ⊕ V) :
    gaugeFactor Λ (fun _ : V ↦ FermionFock.matter D) g c
        (b.tensorProduct (FermionFock.basis n) (staggeredVacuum n E o s c)) =
      b.tensorProduct (FermionFock.basis n) (staggeredVacuum n E o s c) := by
  rcases c with e | v
  · rw [Module.Basis.tensorProduct_apply]
    change (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) (b o) ⊗ₜ[ℂ] _ = b o ⊗ₜ[ℂ] _
    obtain ⟨r, hr⟩ := ho
    have h1 : (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) (b o) = b o := by
      rw [hr]
      exact RepFunctions.ext fun u ↦ rfl
    rw [h1]
    rfl
  · rw [Module.Basis.tensorProduct_apply]
    change _ ⊗ₜ[ℂ] FermionFock.secondQ (D (g v)) (basis n (fill n (s v || false))) = _
    have h1 : FermionFock.secondQ (D (g v)) (basis n (fill n (s v || false))) =
        basis n (fill n (s v || false)) := by
      rw [fill]
      split_ifs
      · rw [secondQ_basis_univ, hdet, one_smul]
      · rw [basis_empty, secondQ_vacuum]
    rw [h1]
    rfl

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (h : IsSublattice Λ Λ' iV iE)

include hdet ho hl hr hU h

/-- **A gauge transformation acts on the extended states as its restriction to the part.** -/
theorem gaugeL2_extend (g : V → G) (φ : ConfigL2 (E' ⊕ V') (κ × Finset n)) :
    gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g
        (embedL2 (extendStaggered n o iV iE s) φ) =
      embedL2 (extendStaggered n o iV iE s)
        (gaugeL2 b (FermionFock.basis n) Λ' (fun _ : V' ↦ FermionFock.matter D)
          (fun v ↦ g (iV v)) φ) := by
  refine extendL2_extendL2ᵢ (siteEmb iV iE) (staggeredVacuum n E o s)
    (isL2Bounded_gauge hl hr (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary g)
    (isL2Bounded_gauge hl hr (MatterLattice.isFermionMatter_fock_lattice (V := V') hU).unitary _)
    (fun x ↦ ?_) φ
  refine extendFinsupp_of_isSiteProduct (isSiteProduct_gauge g) (isSiteProduct_gauge _) (fun c ↦ ?_)
    (fun c _ ↦ gaugeFactor_apply_staggeredVacuum hdet ho g c) x
  rcases c with e | v
  · change (leftHom D (g (Λ.src (iE e))) * rightHom D (g (Λ.dst (iE e)))).rTensor _ = _
    rw [h.src, h.dst]
    rfl
  · rfl

/-! ### The sector -/

omit hdet ho hl hr hU h [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']
  [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] [LinearOrder n] in
theorem extendStaggered_apply (z : E' ⊕ V' → κ × Finset n) (c : E' ⊕ V') :
    extendStaggered n o iV iE s z (siteEmb iV iE c) = z c :=
  extendEmb_apply _ _ _ c

omit hdet ho hl hr hU h [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']
  [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] [LinearOrder n] in
/-- The idle factors of an extended configuration. -/
theorem idleValue_extend_eq_one_iff (z : E' ⊕ V' → κ × Finset n) :
    (∀ c, idleValue o ∅ c (extendStaggered n o iV iE s z) = 1) ↔ ∀ c, idleValue o ∅ c z = 1 := by
  classical
  have h1 : ∀ c, idleValue o ∅ (siteEmb iV iE c) (extendStaggered n o iV iE s z) =
      idleValue o ∅ c z := fun c ↦ by
    have h2 := extendEmb_apply (siteEmb iV iE) (staggeredVacuum n E o s) z c
    rcases c with e | v
    · change @ite ℂ ((extendEmb (siteEmb iV iE) (staggeredVacuum n E o s) z
          (siteEmb iV iE (.inl e))).2 = ∅) (Classical.propDecidable _) 1 (-1) =
        @ite ℂ ((z (.inl e)).2 = ∅) (Classical.propDecidable _) 1 (-1)
      rw [h2]
    · change @ite ℂ ((extendEmb (siteEmb iV iE) (staggeredVacuum n E o s) z
          (siteEmb iV iE (.inr v))).1 = o) (Classical.propDecidable _) 1 (-1) =
        @ite ℂ ((z (.inr v)).1 = o) (Classical.propDecidable _) 1 (-1)
      rw [h2]
  refine ⟨fun h c ↦ by rw [← h1]; exact h _, fun h c ↦ ?_⟩
  by_cases hc : ∃ c', siteEmb iV iE c' = c
  · obtain ⟨c', rfl⟩ := hc
    rw [h1]
    exact h c'
  · have h2 := extendEmb_apply_of_notMem (siteEmb iV iE) (staggeredVacuum n E o s) z hc
    rcases c with e | v
    · change @ite ℂ ((extendEmb (siteEmb iV iE) (staggeredVacuum n E o s) z (.inl e)).2 = ∅)
        (Classical.propDecidable _) 1 (-1) = 1
      rw [h2]
      exact ite_eq_left rfl
    · change @ite ℂ ((extendEmb (siteEmb iV iE) (staggeredVacuum n E o s) z (.inr v)).1 = o)
        (Classical.propDecidable _) 1 (-1) = 1
      rw [h2]
      exact ite_eq_left rfl

omit hdet ho hl hr hU h [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']
  [LinearOrder n] [Fintype E] [Fintype E'] in
/-- The number of quarks minus that of the state without energy. -/
theorem totalNumber_extend [Finite E] [Finite E'] (hs : ∀ v, s (iV v) = s' v)
    (z : E' ⊕ V' → κ × Finset n) :
    (totalNumber Finset.card (extendStaggered n o iV iE s z) : ℤ) - vacuumQuarks n s =
      totalNumber Finset.card z - vacuumQuarks n s' := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite E'
  have h1 : (vacuumQuarks n s : ℤ) = totalNumber Finset.card (staggeredVacuum n E o s) := by
    rw [vacuumQuarks, totalNumber_fillingState]
  have h2 : (vacuumQuarks n s' : ℤ) = totalNumber Finset.card (staggeredVacuum n E' o s') := by
    rw [vacuumQuarks, totalNumber_fillingState]
  rw [h1, h2]
  simp only [totalNumber, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Fintype.sum_of_injective iV iV.injective _ _ (fun v hv ↦ ?_) fun v ↦ ?_).symm
  · have h3 : ¬∃ c, siteEmb iV iE c = (.inr v : E ⊕ V) := by
      rintro ⟨e | v', h⟩
      · cases h
      · exact hv ⟨v', Sum.inr.inj h⟩
    rw [extendStaggered, extendEmb_apply_of_notMem _ _ _ h3, sub_self]
  · have h3 := extendEmb_apply (siteEmb iV iE) (staggeredVacuum n E o s) z (.inr v)
    have h4 : staggeredVacuum n E o s (.inr (iV v)) = staggeredVacuum n E' o s' (.inr v) := by
      change (o, fill n (s (iV v) || false)) = (o, fill n (s' v || false))
      rw [hs]
    change _ = ((extendEmb (siteEmb iV iE) (staggeredVacuum n E o s) z
      (siteEmb iV iE (.inr v))).2.card : ℤ) - _
    rw [h3, h4]

/-- **An extended state is neutral and gauge invariant if and only if the state of the part is.** -/
theorem extend_mem_neutralSubspace_iff (hs : ∀ v, s (iV v) = s' v)
    (φ : ConfigL2 (E' ⊕ V') (κ × Finset n)) :
    embedL2 (extendStaggered n o iV iE s) φ ∈ neutralSubspace b Λ o s ↔
      φ ∈ neutralSubspace b Λ' o s' := by
  have h1 : ∀ z, embedL2 (extendStaggered n o iV iE s) φ (extendStaggered n o iV iE s z) = φ z :=
    embedL2_apply_map _ φ
  have h2 : ∀ z : E' ⊕ V' → κ × Finset n, totalNumber Finset.card (extendStaggered n o iV iE s z) =
      vacuumQuarks n s ↔ totalNumber Finset.card z = vacuumQuarks n s' := fun z ↦ by
    have h3 := totalNumber_extend (o := o) (iE := iE) hs z
    omega
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    refine ⟨⟨fun g ↦ ?_, fun z c hc ↦ ?_⟩, fun z hz ↦ ?_⟩
    · have h6 := h3 (Function.extend iV g 1)
      rw [gaugeL2_extend hdet ho hl hr hU h] at h6
      have h7 := (embedL2 (extendStaggered n o iV iE s)).injective h6
      rwa [show (fun v ↦ Function.extend iV g 1 (iV v)) = g from
        funext fun v ↦ iV.injective.extend_apply _ _ _] at h7
    · rw [← h1]
      by_contra h6
      refine hc ((idleValue_extend_eq_one_iff (iV := iV) (iE := iE) (s := s) z).1 (fun c' ↦ ?_) c)
      by_contra h7
      exact h6 (h4 _ c' h7)
    · rw [← h1]
      exact h5 _ fun h6 ↦ hz ((h2 z).1 h6)
  · rintro ⟨⟨h3, h4⟩, h5⟩
    refine ⟨⟨fun g ↦ ?_, fun w c hc ↦ ?_⟩, fun w hw ↦ ?_⟩
    · rw [gaugeL2_extend hdet ho hl hr hU h, h3]
    · by_cases hw : w ∈ Set.range (extendStaggered n o iV iE s)
      · obtain ⟨z, rfl⟩ := hw
        rw [h1]
        by_contra h6
        refine hc ((idleValue_extend_eq_one_iff (iV := iV) (iE := iE) (s := s) z).2 (fun c' ↦ ?_) c)
        by_contra h7
        exact h6 (h4 _ c' h7)
      · exact embedL2_apply_of_notMem_range _ hw
    · by_cases hw' : w ∈ Set.range (extendStaggered n o iV iE s)
      · obtain ⟨z, rfl⟩ := hw'
        rw [h1]
        exact h5 _ fun h6 ↦ hw ((h2 z).2 h6)
      · exact embedL2_apply_of_notMem_range _ hw'

/-- **The projection on the extended states preserves the neutral gauge-invariant states.** -/
theorem cut_mem_neutralSubspace {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ neutralSubspace b Λ o s) :
    cut (Set.range (extendStaggered n o iV iE s)) ψ ∈ neutralSubspace b Λ o s := by
  obtain ⟨⟨h3, h4⟩, h5⟩ := hψ
  have h6 : ∀ (B : Set (E ⊕ V → κ × Finset n)) x, ψ x = 0 → cut B ψ x = 0 := fun B x hx ↦ by
    by_cases h7 : x ∈ B
    · rw [cut_apply_of_mem h7, hx]
    · rw [cut_apply_of_notMem h7]
  refine ⟨⟨fun g ↦ ?_, fun x c hc ↦ h6 _ _ (h4 x c hc)⟩, fun x hx ↦ h6 _ _ (h5 x hx)⟩
  rw [apply_cut_range (fun φ ↦ ⟨_, gaugeL2_extend hdet ho hl hr hU h g φ⟩) (fun φ ↦ ?_), h3]
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_gaugeL2 hl hr
    (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary]
  exact ⟨_, gaugeL2_extend hdet ho hl hr hU h g⁻¹ φ⟩

end Gauge

/-! ### The energies -/

omit [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E'] in
/-- **The energies of quarks, holes and flux** of an extended configuration are those of the
part. -/
theorem sum_quarkHoleEnergy_extend {u : Bool → E → κ → ℝ} {u' : Bool → E' → κ → ℝ} {M Ji : ℝ}
    (hs : ∀ v, s (iV v) = s' v) (hu : ∀ g e, u g (iE e) = u' g e) (hu0 : ∀ g e, u g e o = 0)
    (z : E' ⊕ V' → κ × Finset n) :
    ∑ i, quarkHoleEnergy o u s M Ji i (extendStaggered n o iV iE s z) =
      ∑ i, quarkHoleEnergy o u' s' M Ji i z := by
  classical
  have hsub := isSubsystem_free (n := n) (o := o) (m₀ := M) (Ji := Ji) (iV := iV) (iE := iE)
    (staggeredVacuum n E o s) hs hu
  have h0 : ∀ c, c ∉ Set.range (siteEmb iV iE) →
      extendStaggered n o iV iE s z c = staggeredVacuum n E o s c := fun c hc ↦
    extendEmb_apply_of_notMem _ _ _ hc
  have hv : ∀ v, v ∉ Set.range iV → (.inr v : E ⊕ V) ∉ Set.range (siteEmb iV iE) := by
    rintro v hv ⟨e | v', h⟩
    · cases h
    · exact hv ⟨v', Sum.inr.inj h⟩
  have he : ∀ e, e ∉ Set.range iE → (.inl e : E ⊕ V) ∉ Set.range (siteEmb iV iE) := by
    rintro e he ⟨e' | v', h⟩
    · exact he ⟨e', Sum.inl.inj h⟩
    · cases h
  refine (Fintype.sum_of_injective
    (Sum.map (Sum.map (Prod.map iE id) (Sum.map iV (siteEmb iV iE))) iV)
    (hsub.injective.sumMap iV.injective) _ _ (fun i hi ↦ ?_) fun i ↦ ?_).symm
  · rcases i with (⟨e, g⟩ | v | c) | v
    · change u g e (extendStaggered n o iV iE s z (.inl e)).1 = 0
      rw [h0 _ (he e fun ⟨e', h⟩ ↦ hi ⟨.inl (.inl (e', g)), by rw [← h]; rfl⟩)]
      exact hu0 g e
    · change (if s v then M * (Fintype.card n -
        ((extendStaggered n o iV iE s z (.inr v)).2.card : ℝ)) else 0) = 0
      rw [h0 _ (hv v fun ⟨v', h⟩ ↦ hi ⟨.inl (.inr (.inl v')), by rw [← h]; rfl⟩)]
      change (if s v then M * (Fintype.card n - ((fill n (s v || false)).card : ℝ)) else 0) = 0
      split_ifs with h1
      · rw [h1]
        simp [fill]
      · rfl
    · have h1 := h0 c fun ⟨c', h⟩ ↦ hi ⟨.inl (.inr (.inr c')), by rw [← h]; rfl⟩
      change (if idleValue o ∅ c (extendStaggered n o iV iE s z) = 1 then 0 else Ji) = 0
      refine ite_eq_left ?_
      rcases c with e | v
      · change @ite ℂ ((extendStaggered n o iV iE s z (.inl e)).2 = ∅)
          (Classical.propDecidable _) 1 (-1) = 1
        rw [h1]
        exact ite_eq_left rfl
      · change @ite ℂ ((extendStaggered n o iV iE s z (.inr v)).1 = o)
          (Classical.propDecidable _) 1 (-1) = 1
        rw [h1]
        exact ite_eq_left rfl
    · change (if s v then (0 : ℝ) else M * (extendStaggered n o iV iE s z (.inr v)).2.card) = 0
      rw [h0 _ (hv v fun ⟨v', h⟩ ↦ hi ⟨.inr v', by rw [← h]; rfl⟩)]
      change (if s v then (0 : ℝ) else M * (fill n (s v || false)).card) = 0
      split_ifs with h1
      · rfl
      · rw [Bool.eq_false_iff.2 h1]
        simp [fill]
  · rcases i with i | v
    · exact (hsub.energy i z).symm
    · have h1 := extendEmb_apply (siteEmb iV iE) (staggeredVacuum n E o s) z (.inr v)
      change (if s' v then (0 : ℝ) else M * (z (.inr v)).2.card) = if s (iV v) then (0 : ℝ) else
        M * (extendEmb (siteEmb iV iE) (staggeredVacuum n E o s) z (siteEmb iV iE (.inr v))).2.card
      rw [hs, h1]

end MatterSites

end YangMills

end LGT

end
