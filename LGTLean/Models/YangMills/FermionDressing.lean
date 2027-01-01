/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Models.YangMills.MatterLattice

/-!
# The elimination of the strings of fermions on any finite lattice

Let a central element `z` of the gauge group act on the fermions as their parity
(`LGT.YangMills.MatterSites.IsFermionic`). On any finite lattice and for any order `r` of the
vertices the Hamiltonian with fermions is, on the gauge-invariant states, conjugate by a sign `W` of
the links to one with commuting matter
(`LGT.YangMills.MatterSites.sum_fermionTerm_eq`). Its terms are the dressed terms `W F W 𝒢`, with a
gauge transformation `𝒢` (`LGT.YangMills.MatterSites.dress`). They

* act on the links that touch the plaquette, or on the ends of the link and the links that touch it
  (`LGT.YangMills.MatterSites.isSiteTerm_dress`), **for every order of the vertices**;
* are gauge invariant and do not act on the idle factors.

The sign and the change of the order of the vertices preserve the gauge-invariant vectors.
-/

open ManyBody LGT.LocalCutoff LGT.FluxTail
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### The gauge-invariant vectors -/

section Physical

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]

/-- **The gauge-invariant vectors** among the square-summable functions of the configurations. -/
def gaugeInvariantL2 (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E)
    (matter : V → Matter D (Module.End ℂ Mm)) : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × m)) where
  carrier := {ψ | ∀ g, gaugeL2 b bm Λ matter g ψ = ψ}
  add_mem' h h' g := by rw [map_add, h g, h' g]
  zero_mem' g := map_zero _
  smul_mem' r ψ h g := by rw [map_smul, h g]

theorem mem_gaugeInvariantL2 {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
    {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
    {ψ : ConfigL2 (E ⊕ V) (κ × m)} :
    ψ ∈ gaugeInvariantL2 b bm Λ matter ↔ ∀ g, gaugeL2 b bm Λ matter g ψ = ψ :=
  Iff.rfl

end Physical

/-! ### The dressed terms -/

section Dress

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E Pq : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]

section Defs

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E)
  (matter : V → Matter D (Module.End ℂ Mm)) (r : V ↪ ℕ) (z : G)

/-- The gauge transformation of a term: that of the interval of a link, and one for a
plaquette. -/
def termGauge : Pq ⊕ E → V → G :=
  letI := rankOrder r
  Sum.elim (fun _ ↦ 1) fun e v ↦ if v ∈ Λ.interval e then z else 1

/-- The dressed operator `W F W 𝒢`. -/
def dress (F : Pq ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))
    (p : Pq ⊕ E) : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  letI := rankOrder r
  (siteSystem b bm Λ matter).interlacingSign z * F p *
    (siteSystem b bm Λ matter).interlacingSign z *
      ((siteSystem b bm Λ matter).gauge (termGauge Λ r z p)).val

/-- The sites of a dressed term: the links that touch the plaquette, or the ends of the link and the
links that touch it. -/
def dressedTermSites (Λ : Lattice V E) (pl : Pq → Σ x : V, Λ.Path x x) :
    Pq ⊕ E → Finset (E ⊕ V) :=
  Sum.elim (fun p ↦ (Λ.touching (pl p).2.links).map Function.Embedding.inl) (dressedHopSites Λ)

end Defs

variable {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {pl : Pq → Σ x : V, Λ.Path x x}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  {z : G} {c : V → ℂ} {f : κ → ℕ} (h : IsFermionic bm matter τ z c)
  (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (hP : RaisesBy b f 0 (leftHom D z))
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v)) (r : V ↪ ℕ)

include h hU hP hl hr hM

/-- **The dressed plaquettes and hopping terms are made of operators on single sites**: the links
that touch the plaquette or the link, and the ends of the link. -/
theorem isSiteTerm_dress (hΛ : MatterLattice.IsSquareLattice Λ pl) (p : Pq ⊕ E) :
    IsSiteTerm (fun x : κ × m ↦ f x.1) (dressedTermSites Λ pl p)
      (dress b bm Λ matter r z (fermionTerm b bm Λ matter τ r pl) p)
      (dress b bm Λ matter r z (fermionTermAdjoint b bm Λ matter τ r pl) p) (Fintype.card n)
      (MatterLattice.loopProducts (Fintype.card n)) := by
  let _ := rankOrder r
  have hmono : ∀ {S : Finset (E ⊕ V)} {X X' : Module.End ℂ
      ((E ⊕ V → κ × m) →₀ ℂ)} {N N' : ℕ}, N ≤ N' →
      IsSiteTerm (fun x : κ × m ↦ f x.1) S X X' (Fintype.card n) N →
        IsSiteTerm (fun x : κ × m ↦ f x.1) S X X' (Fintype.card n) N' := fun hN h ↦
    { h with
      products := h.products.mono subset_rfl hN
      products_adjoint := h.products_adjoint.mono subset_rfl hN }
  rcases p with p | e
  · have h1 := isSiteTerm_dressedLoop (bm := bm) (matter := matter) h hU hl hP (pl p).2
      (hΛ.nodup p)
    rw [hΛ.length_eq p] at h1
    have h2 : ((siteSystem b bm Λ matter).gauge (termGauge Λ r z (.inl p))).val =
        1 := by
      change ((siteSystem b bm Λ matter).gauge 1).val = 1
      rw [map_one, Units.val_one]
    have h3 := hmono (N' := MatterLattice.loopProducts (Fintype.card n)) (le_max_left _ _) h1
    rw [dress, dress, h2, mul_one, mul_one]
    exact h3
  · have h1 := isSiteTerm_dressedHopping (bm := bm) h hU hl hP hM hr e (hΛ.src_ne_dst e)
    exact hmono (N' := MatterLattice.loopProducts (Fintype.card n)) (le_max_right _ _) h1

omit hU hP hl hr hM in
/-- The gauge transformation of a term is an involution. -/
theorem gauge_termGauge_mul_self (p : Pq ⊕ E) :
    ((siteSystem b bm Λ matter).gauge (termGauge Λ r z p)).val *
      ((siteSystem b bm Λ matter).gauge (termGauge Λ r z p)).val = 1 := by
  have h1 : termGauge Λ r z p * termGauge Λ r z p = 1 := by
    funext v
    rcases p with p | e
    · exact one_mul 1
    · simp only [termGauge, Sum.elim_inr, Pi.mul_apply, Pi.one_apply]
      split_ifs
      exacts [h.mul_self, one_mul 1]
  rw [← Units.val_mul, ← map_mul, h1, map_one, Units.val_one]

omit hU hP hl hr hM in
/-- **The dressed terms are gauge invariant.** -/
theorem conj_gauge_dress (g : V → G)
    {F : Pq ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    (hF : ∀ p, conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g) (F p) = F p)
    (p : Pq ⊕ E) :
    conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g)
      (dress b bm Λ matter r z F p) = dress b bm Λ matter r z F p := by
  let _ := rankOrder r
  have h0 : (siteSystem b bm Λ matter).IsParityElement τ z c := h.isParityElement
  have h1 := h0.commute_interlacingSign_gauge g
  have h2 : Commute ((siteSystem b bm Λ matter).gauge (termGauge Λ r z p)).val
      ((siteSystem b bm Λ matter).gauge g).val := by
    rw [Commute, SemiconjBy, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
    congr 2
    funext v
    have h3 : termGauge Λ r z p v ∈ Subgroup.center G := by
      rcases p with p | e
      · exact one_mem _
      · simp only [termGauge, Sum.elim_inr]
        split_ifs
        exacts [h.mem_center, one_mem _]
    exact (Subgroup.mem_center_iff.1 h3 (g v)).symm
  rw [dress, map_mul, map_mul, map_mul, hF, conjAlgEquiv_apply_of_commute h1.symm,
    conjAlgEquiv_apply_of_commute h2.symm]

omit hU hP hl hr hM in
theorem conj_gauge_fermionTerm (g : V → G) (p : Pq ⊕ E) :
    conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g)
        (fermionTerm b bm Λ matter τ r pl p) = fermionTerm b bm Λ matter τ r pl p ∧
      conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g)
        (fermionTermAdjoint b bm Λ matter τ r pl p) =
          fermionTermAdjoint b bm Λ matter τ r pl p := by
  let _ := rankOrder r
  have h1 : ∀ v, τ v ∈ ((siteSystem b bm Λ matter).matter v).invariants :=
    fun v ↦ (h.string v).mem_invariants
  rcases p with p | e
  · exact ⟨GaugeSystem.conj_gauge_wilsonLoop _ g _, GaugeSystem.conj_gauge_wilsonLoop _ g _⟩
  · exact ⟨GaugeSystem.conj_gauge_fermionHopping _ h1 g _,
      GaugeSystem.conj_gauge_fermionHopping _ h1 g _⟩

omit hU hP hl hr hM in
/-- The dressed terms commute with the signs of the idle factors. -/
theorem commute_idleSign_dress (hΛ : MatterLattice.IsSquareLattice Λ pl) (o : κ) (μ₀ : m)
    (s : E ⊕ V) (p : Pq ⊕ E) :
    Commute (idleSign b bm o μ₀ s) (dress b bm Λ matter r z (fermionTerm b bm Λ matter τ r pl) p) ∧
      Commute (idleSign b bm o μ₀ s)
        (dress b bm Λ matter r z (fermionTermAdjoint b bm Λ matter τ r pl) p) := by
  let _ := rankOrder r
  obtain ⟨h1, h2⟩ := commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ s
  have h3 : Commute (idleSign b bm o μ₀ s)
      ((siteSystem b bm Λ matter).interlacingSign z) :=
    commute_pairSign ℂ _ fun _ _ e _ ↦ h1 e _
  have h4 : Commute (idleSign b bm o μ₀ s)
      ((siteSystem b bm Λ matter).gauge (termGauge Λ r z p)).val := by
    have h5 := gauge_mem_submonoid (Λ := Λ) (matter := matter)
      (Submonoid.centralizer {idleSign b bm o μ₀ s})
      (fun e g h ↦ Submonoid.mem_centralizer_iff.2 (by rintro _ rfl; exact (h1 e _).eq))
      (fun v g ↦ Submonoid.mem_centralizer_iff.2 (by rintro _ rfl; exact (h2 v _).eq))
      (termGauge Λ r z p)
    exact Submonoid.mem_centralizer_iff.1 h5 _ rfl
  have h5 : ∀ F, Commute (idleSign b bm o μ₀ s) (F p) →
      Commute (idleSign b bm o μ₀ s) (dress b bm Λ matter r z F p) := fun F hF ↦
    ((h3.mul_right hF).mul_right h3).mul_right h4
  have h6 := MatterLattice.commute_idleSign_loopEnd (b := b) (bm := bm) (Λ := Λ) (pl := pl)
    (matter := matter) o μ₀ s p
  have h7 : ∀ I, Commute (idleSign b bm o μ₀ s)
      ((siteSystem b bm Λ matter).jwStringOn τ I) := fun I ↦
    Finset.noncommProd_commute _ _ _ _ fun v _ ↦ h2 v _
  refine ⟨h5 _ ?_, h5 _ ?_⟩
  · rcases p with p | e
    · exact h6.1
    · obtain ⟨ε, -, h8⟩ := (siteSystem b bm Λ matter).exists_fermionHopping_eq τ
        h.string (hΛ.src_ne_dst e) (.forward e (.nil _))
      change Commute _ (GaugeSystem.fermionHopping _ _ _)
      rw [h8]
      exact (h6.1.mul_right (h7 _)).smul_right ε
  · rcases p with p | e
    · exact h6.2
    · obtain ⟨ε, -, h8⟩ := (siteSystem b bm Λ matter).exists_fermionHopping_eq τ
        h.string (hΛ.src_ne_dst e).symm (.backward e (.nil _))
      change Commute _ (GaugeSystem.fermionHopping _ _ _)
      rw [h8]
      exact (h6.2.mul_right (h7 _)).smul_right ε

/-- **The Hamiltonian with fermions on the gauge-invariant vectors** is the dressed one,
conjugated with the sign. -/
theorem sum_fermionTerm_eq [Fintype Pq] (hΛ : MatterLattice.IsSquareLattice Λ pl) (β : Pq → ℂ)
    (t : E → ℂ)
    {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ gaugeInvariantL2 b bm Λ matter) :
    letI := rankOrder r
    (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
        (fermionTermAdjoint b bm Λ matter τ r pl) β t p) ψ =
      signL2 b bm Λ matter z
        ((∑ p, couplingTerm (dress b bm Λ matter r z (fermionTerm b bm Λ matter τ r pl))
          (dress b bm Λ matter r z (fermionTermAdjoint b bm Λ matter τ r pl)) β t p)
            (signL2 b bm Λ matter z ψ)) := by
  let _ := rankOrder r
  have h0 : (siteSystem b bm Λ matter).IsParityElement τ z c := h.isParityElement
  rw [_root_.sum_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact hermitianTerm_eq_signL2 (f := fun x : κ × m ↦ f x.1) h.mul_self hl
    (isSiteTerm_dress h hU hP hl hr hM r hΛ p)
    (isL2Bounded_gauge (Λ := Λ) (matter := matter) hl hr hM _)
    (gauge_termGauge_mul_self h r p) (h0.commute_interlacingSign_gauge _) _ (hψ _)

end Dress

/-- An operator that is diagonal in the basis does not raise the height. -/
theorem raisesBy_zero_of_eigen {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {f : κ → ℕ} {X : Module.End ℂ M} {s : κ → ℂ}
    (hs : ∀ k, X (b k) = s k • b k) : RaisesBy b f 0 X := fun k j hkj ↦ by
  classical
  rw [hs, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply] at hkj
  have h5 : k = j := by
    by_contra h6
    exact hkj (by rw [ite_eq_right (Ne.symm h6), smul_zero])
  rw [h5, add_zero]

/-- The sign that absorbs the strings of the order `r`, on the square-summable functions. -/
def orderSignL2 {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E)
    (matter : V → Matter D (Module.End ℂ Mm)) (z : G) (r : V ↪ ℕ) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  letI := rankOrder r
  signL2 b bm Λ matter z

/-- The sign preserves the gauge-invariant vectors. -/
theorem orderSignL2_mem_gaugeInvariantL2 {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*} [AddCommGroup Mm]
    [Module ℂ Mm]
    {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {Λ : Lattice V E} {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
    {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {z : G}
    {c : V → ℂ} (hF : IsFermionic bm matter τ z c)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (r : V ↪ ℕ)
    {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ gaugeInvariantL2 b bm Λ matter) :
    orderSignL2 b bm Λ matter z r ψ ∈ gaugeInvariantL2 b bm Λ matter := fun g ↦ by
  let _ := rankOrder r
  have h0 : (siteSystem b bm Λ matter).IsParityElement τ z c := hF.isParityElement
  have h6 := isL2Bounded_interlacingSign (bm := bm) (Λ := Λ) (matter := matter)
    hF.mul_self hl
  have h7 := isL2Bounded_gauge (Λ := Λ) (matter := matter) hl hr hM g
  have h8 : gaugeL2 b bm Λ matter g * orderSignL2 b bm Λ matter z r =
      orderSignL2 b bm Λ matter z r * gaugeL2 b bm Λ matter g := by
    change extendL2 _ _ * extendL2 _ _ = extendL2 _ _ * extendL2 _ _
    rw [← extendL2_mul zero_le_one h7 h6, ← extendL2_mul zero_le_one h6 h7,
      (h0.commute_interlacingSign_gauge g).eq]
  have h9 := DFunLike.congr_fun h8 ψ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hψ g] at h9
  exact h9

/-! ### The change of the order of the vertices -/

section Reorder

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E Pq : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  {z : G} {c : V → ℂ} (h : IsFermionic bm matter τ z c) (r r' : V ↪ ℕ)

include h

omit [Fintype V] [DecidableEq V] in
/-- Canonical fermions with a parity element are canonical fermions, if the parity is diagonal. -/
theorem IsFermionic.isFermionMatter {q : V → m → ℂ} (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν)
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) : IsFermionMatter bm matter τ q where
  string := h.string
  car := h.car
  isAdjoint_string := h.isAdjoint_string
  string_apply := hq
  unitary := hM

/-- **The Hamiltonians with fermions in two orders** are conjugate by the sign of the change of the
order. -/
theorem sum_couplingTerm_reorderL2 [Fintype Pq] {f : κ → ℕ}
    (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) {q : V → m → ℂ}
    (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν) (hM : ∀ v, IsUnitaryMatter bm (matter v))
    (β : Pq → ℂ) (t : E → ℂ) :
    (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r' pl)
        (fermionTermAdjoint b bm Λ matter τ r' pl) β t p) * reorderL2 b bm Λ matter τ r r' =
      reorderL2 b bm Λ matter τ r r' * ∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
        (fermionTermAdjoint b bm Λ matter τ r pl) β t p := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    (h.isFermionMatter hq hM).fermionCoupling_reorderL2 hU r r' p

/-- The change of the order preserves the gauge-invariant vectors. -/
theorem reorderL2_mem_gaugeInvariantL2 (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ gaugeInvariantL2 b bm Λ matter) :
    reorderL2 b bm Λ matter τ r r' ψ ∈
      gaugeInvariantL2 b bm Λ matter := fun g ↦ by
  have hτ : ∀ v, τ v * τ v = 1 := fun v ↦ (h.string v).mul_self
  have h6 := isL2Bounded_reorderSign (b := b) (Λ := Λ) (matter := matter) hτ
    h.isAdjoint_string r r'
  have h7 := isL2Bounded_gauge (Λ := Λ) (matter := matter) hl hr hM g
  have h8 : gaugeL2 b bm Λ matter g * reorderL2 b bm Λ matter τ r r' =
      reorderL2 b bm Λ matter τ r r' * gaugeL2 b bm Λ matter g := by
    change extendL2 _ _ * extendL2 _ _ = extendL2 _ _ * extendL2 _ _
    rw [← extendL2_mul zero_le_one h7 h6, ← extendL2_mul zero_le_one h6 h7,
      ((siteSystem b bm Λ matter).commute_reorderSign_gauge h.string r r' g).eq]
  have h9 := DFunLike.congr_fun h8 ψ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hψ g] at h9
  exact h9

end Reorder

end MatterSites

end YangMills

end LGT

end
