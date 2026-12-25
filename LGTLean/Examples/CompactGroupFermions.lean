/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SquareLinkNeighbours
import LGTLean.Models.YangMills.FermionEntropy
import LGTLean.Reduction.GroundStateTransform

/-!
# Fermions coupled to a compact gauge group at strong coupling: the gap

The Hamiltonian of a compact matrix group with fermions on the square lattice is conjugate, on the
gauge-invariant states, to one with commuting matter whose terms act on at most twelve sites
(`LGT.YangMills.MatterSites.sum_fermionTerm_eq`). The general theorem for close terms
(`LGT.YangMills.IsLinkBasis.exists_groundState_closeTerms`) gives a gap of the second one on all
states and an area law, and so a gap of the first one on the gauge-invariant states
(`LGT.YangMills.IsLinkBasis.exists_dressed_groundState`).

The conjugation is the sign `W` of `LGTLean/Models/YangMills/FermionSign.lean`. It depends on the
order `r` of the vertices, which is given by an injective rank. The consequence for the entropy of a
region is in `LGTLean/Examples/CompactGroupFermionAreaLaw.lean`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions CompactQED GaugeSystem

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

/-! ### The Hamiltonian with fermions on the square lattice -/

section Square

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ}

section Terms

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
  (matter : Vertex L → Matter D (Module.End ℂ Mm)) (τ : Vertex L → Module.End ℂ Mm)
  (r : Vertex L ↪ ℕ)

/-- **The Wilson loops of the plaquettes and the hopping terms `ψ†_x U_e ψ_y` of the fermions**,
with the Jordan–Wigner strings `τ` in the order `r` of the vertices. The hopping terms are
`LGT.GaugeSystem.fermionHopping`. -/
def fermionEnd : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ) :=
  letI := rankOrder r
  Sum.elim (fun p ↦ (siteSystem b bm (squareLinks L) matter).wilsonLoop (plaquette p))
    fun e ↦ (siteSystem b bm (squareLinks L) matter).fermionHopping τ (.forward e (.nil _))

/-- The adjoints of the terms. -/
def fermionEndAdjoint : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ) :=
  letI := rankOrder r
  Sum.elim (fun p ↦ (siteSystem b bm (squareLinks L) matter).wilsonLoop (plaquette p).reverse)
    fun e ↦ (siteSystem b bm (squareLinks L) matter).fermionHopping τ (.backward e (.nil _))

variable (z : G)

/-- The gauge transformation of a term: that of the interval of a link, and one for a
plaquette. -/
def termGauge : Corner L ⊕ Link L → Vertex L → G :=
  letI := rankOrder r
  Sum.elim (fun _ ↦ 1) fun e v ↦ if v ∈ (squareLinks L).interval e then z else 1

/-- The dressed operator `W F W 𝒢`. -/
def dress (F : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ))
    (p : Corner L ⊕ Link L) : Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ) :=
  letI := rankOrder r
  (siteSystem b bm (squareLinks L) matter).interlacingSign z * F p *
    (siteSystem b bm (squareLinks L) matter).interlacingSign z *
      ((siteSystem b bm (squareLinks L) matter).gauge (termGauge r z p)).val

end Terms

variable {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {matter : Vertex L → Matter D (Module.End ℂ Mm)} {τ : Vertex L → Module.End ℂ Mm}
  {z : G} {c : Vertex L → ℂ} {f : κ → ℕ} (h : IsFermionic bm matter τ z c)
  (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (hP : RaisesBy b f 0 (leftHom D z))
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v)) (r : Vertex L ↪ ℕ)

include h hU hP hl hr hM

/-- **The dressed plaquettes and hopping terms** act on at most twelve sites within distance six,
and at most thirteen of them act at a site. -/
theorem isCloseTerms_dress :
    IsCloseTerms f dressedSites (dress b bm matter r z (fermionEnd b bm matter τ r))
      (dress b bm matter r z (fermionEndAdjoint b bm matter τ r)) (Fintype.card n)
      (termProducts (Fintype.card n)) 12 13 6 where
  isSiteTerm p := by
    let _ := rankOrder r
    have hmono : ∀ {S : Finset (Link L ⊕ Vertex L)} {X X' : Module.End ℂ
        ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)} {N N' : ℕ}, N ≤ N' →
        IsSiteTerm (fun x : κ × m ↦ f x.1) S X X' (Fintype.card n) N →
          IsSiteTerm (fun x : κ × m ↦ f x.1) S X X' (Fintype.card n) N' := fun hN h ↦
      { h with
        products := h.products.mono subset_rfl hN
        products_adjoint := h.products_adjoint.mono subset_rfl hN }
    rcases p with p | e
    · have h1 := isSiteTerm_dressedLoop (bm := bm) (matter := matter) h hU hl hP (plaquette p)
        (nodup_map_fst_steps_plaquette p)
      rw [length_plaquette] at h1
      have h2 : ((siteSystem b bm (squareLinks L) matter).gauge (termGauge r z (.inl p))).val =
          1 := by
        change ((siteSystem b bm (squareLinks L) matter).gauge 1).val = 1
        rw [map_one, Units.val_one]
      have h3 := hmono (N' := termProducts (Fintype.card n)) (le_max_left _ _) h1
      rw [dress, dress, h2, mul_one, mul_one]
      exact h3
    · have h1 := isSiteTerm_dressedHopping (bm := bm) h hU hl hP hM hr e (src_ne_dst e)
      exact hmono (N' := termProducts (Fintype.card n)) (le_max_right _ _) h1
  card_le := card_dressedSites_le
  degree_le := card_filter_mem_dressedSites_le
  edist_le := edist_dressedSites_le

omit hU hP hl hr hM in
/-- The gauge transformation of a term is an involution. -/
theorem gauge_termGauge_mul_self (p : Corner L ⊕ Link L) :
    ((siteSystem b bm (squareLinks L) matter).gauge (termGauge r z p)).val *
      ((siteSystem b bm (squareLinks L) matter).gauge (termGauge r z p)).val = 1 := by
  have h1 : termGauge r z p * termGauge r z p = 1 := by
    funext v
    rcases p with p | e
    · exact one_mul 1
    · simp only [termGauge, Sum.elim_inr, Pi.mul_apply, Pi.one_apply]
      split_ifs
      exacts [h.mul_self, one_mul 1]
  rw [← Units.val_mul, ← map_mul, h1, map_one, Units.val_one]

omit hU hP hl hr hM in
/-- **The dressed terms are gauge invariant.** -/
theorem conj_gauge_dress (g : Vertex L → G)
    {F : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)}
    (hF : ∀ p, conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g) (F p) = F p)
    (p : Corner L ⊕ Link L) :
    conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g)
      (dress b bm matter r z F p) = dress b bm matter r z F p := by
  let _ := rankOrder r
  have h0 : (siteSystem b bm (squareLinks L) matter).IsParityElement τ z c := h.isParityElement
  have h1 := h0.commute_interlacingSign_gauge g
  have h2 : Commute ((siteSystem b bm (squareLinks L) matter).gauge (termGauge r z p)).val
      ((siteSystem b bm (squareLinks L) matter).gauge g).val := by
    rw [Commute, SemiconjBy, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
    congr 2
    funext v
    have h3 : termGauge r z p v ∈ Subgroup.center G := by
      rcases p with p | e
      · exact one_mem _
      · simp only [termGauge, Sum.elim_inr]
        split_ifs
        exacts [h.mem_center, one_mem _]
    exact (Subgroup.mem_center_iff.1 h3 (g v)).symm
  rw [dress, map_mul, map_mul, map_mul, hF, conjAlgEquiv_apply_of_commute h1.symm,
    conjAlgEquiv_apply_of_commute h2.symm]

omit hU hP hl hr hM in
theorem conj_gauge_fermionEnd (g : Vertex L → G) (p : Corner L ⊕ Link L) :
    conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g)
        (fermionEnd b bm matter τ r p) = fermionEnd b bm matter τ r p ∧
      conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g)
        (fermionEndAdjoint b bm matter τ r p) = fermionEndAdjoint b bm matter τ r p := by
  let _ := rankOrder r
  have h1 : ∀ v, τ v ∈ ((siteSystem b bm (squareLinks L) matter).matter v).invariants :=
    fun v ↦ (h.string v).mem_invariants
  rcases p with p | e
  · exact ⟨GaugeSystem.conj_gauge_wilsonLoop _ g _, GaugeSystem.conj_gauge_wilsonLoop _ g _⟩
  · exact ⟨GaugeSystem.conj_gauge_fermionHopping _ h1 g _,
      GaugeSystem.conj_gauge_fermionHopping _ h1 g _⟩

omit hU hP hl hr hM in
/-- The dressed terms commute with the signs of the idle factors. -/
theorem commute_idleSign_dress (o : κ) (μ₀ : m) (s : Link L ⊕ Vertex L) (p : Corner L ⊕ Link L) :
    Commute (idleSign b bm o μ₀ s) (dress b bm matter r z (fermionEnd b bm matter τ r) p) ∧
      Commute (idleSign b bm o μ₀ s)
        (dress b bm matter r z (fermionEndAdjoint b bm matter τ r) p) := by
  let _ := rankOrder r
  obtain ⟨h1, h2⟩ := commute_idleSign (V := Vertex L) (E := Link L) (b := b) (bm := bm) o μ₀ s
  have h3 : Commute (idleSign b bm o μ₀ s)
      ((siteSystem b bm (squareLinks L) matter).interlacingSign z) :=
    commute_pairSign ℂ _ fun _ _ e _ ↦ h1 e _
  have h4 : Commute (idleSign b bm o μ₀ s)
      ((siteSystem b bm (squareLinks L) matter).gauge (termGauge r z p)).val := by
    have h5 := gauge_mem_submonoid (Λ := squareLinks L) (matter := matter)
      (Submonoid.centralizer {idleSign b bm o μ₀ s})
      (fun e g h ↦ Submonoid.mem_centralizer_iff.2 (by rintro _ rfl; exact (h1 e _).eq))
      (fun v g ↦ Submonoid.mem_centralizer_iff.2 (by rintro _ rfl; exact (h2 v _).eq))
      (termGauge r z p)
    exact Submonoid.mem_centralizer_iff.1 h5 _ rfl
  have h5 : ∀ F, Commute (idleSign b bm o μ₀ s) (F p) →
      Commute (idleSign b bm o μ₀ s) (dress b bm matter r z F p) := fun F hF ↦
    ((h3.mul_right hF).mul_right h3).mul_right h4
  have h6 := commute_idleSign_termEnd (b := b) (bm := bm) (matter := matter) o μ₀ s p
  have h7 : ∀ I, Commute (idleSign b bm o μ₀ s)
      ((siteSystem b bm (squareLinks L) matter).jwStringOn τ I) := fun I ↦
    Finset.noncommProd_commute _ _ _ _ fun v _ ↦ h2 v _
  refine ⟨h5 _ ?_, h5 _ ?_⟩
  · rcases p with p | e
    · exact h6.1
    · obtain ⟨ε, -, h8⟩ := (siteSystem b bm (squareLinks L) matter).exists_fermionHopping_eq τ
        h.string (src_ne_dst e) (.forward e (.nil _))
      change Commute _ (GaugeSystem.fermionHopping _ _ _)
      rw [h8]
      exact (h6.1.mul_right (h7 _)).smul_right ε
  · rcases p with p | e
    · exact h6.2
    · obtain ⟨ε, -, h8⟩ := (siteSystem b bm (squareLinks L) matter).exists_fermionHopping_eq τ
        h.string (src_ne_dst e).symm (.backward e (.nil _))
      change Commute _ (GaugeSystem.fermionHopping _ _ _)
      rw [h8]
      exact (h6.2.mul_right (h7 _)).smul_right ε

/-- **The Hamiltonian with fermions on the gauge-invariant vectors** is the dressed one,
conjugated with the sign. -/
theorem sum_fermionTerm_eq (β : Corner L → ℂ) (t : Link L → ℂ)
    {ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
    (hψ : ψ ∈ gaugeInvariantL2 b bm (squareLinks L) matter) :
    letI := rankOrder r
    (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p) ψ =
      signL2 b bm (squareLinks L) matter z
        ((∑ p, couplingTerm (dress b bm matter r z (fermionEnd b bm matter τ r))
          (dress b bm matter r z (fermionEndAdjoint b bm matter τ r)) β t p)
            (signL2 b bm (squareLinks L) matter z ψ)) := by
  let _ := rankOrder r
  have h0 : (siteSystem b bm (squareLinks L) matter).IsParityElement τ z c := h.isParityElement
  rw [_root_.sum_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact hermitianTerm_eq_signL2 (f := fun x : κ × m ↦ f x.1) h.mul_self hl
    ((isCloseTerms_dress h hU hP hl hr hM r).isSiteTerm p)
    (isL2Bounded_gauge (Λ := squareLinks L) (matter := matter) hl hr hM _)
    (gauge_termGauge_mul_self h r p) (h0.commute_interlacingSign_gauge _) _ (hψ _)

end Square

/-! ### The ground state -/

/-- An operator that is diagonal in the basis does not raise the height. -/
theorem raisesBy_zero_of_eigen {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {f : κ → ℕ} {X : Module.End ℂ M} {s : κ → ℂ}
    (hs : ∀ k, X (b k) = s k • b k) : RaisesBy b f 0 X := fun k j hkj ↦ by
  classical
  rw [hs, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply] at hkj
  have h5 : k = j := by
    by_contra h6
    exact hkj (by rw [ite_eq_right h6, smul_zero])
  rw [h5, add_zero]

/-- The sign that absorbs the strings of the order `r`, on the square-summable functions. -/
def orderSignL2 {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ}
    (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
    (matter : Vertex L → Matter D (Module.End ℂ Mm)) (z : G) (r : Vertex L ↪ ℕ) :
    ConfigL2 (Link L ⊕ Vertex L) (κ × m) →L[ℂ] ConfigL2 (Link L ⊕ Vertex L) (κ × m) :=
  letI := rankOrder r
  signL2 b bm (squareLinks L) matter z

/-- The sign preserves the gauge-invariant vectors. -/
theorem orderSignL2_mem_gaugeInvariantL2 {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*} [AddCommGroup Mm]
    [Module ℂ Mm] {L : ℕ} {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
    {matter : Vertex L → Matter D (Module.End ℂ Mm)} {τ : Vertex L → Module.End ℂ Mm} {z : G}
    {c : Vertex L → ℂ} (hF : IsFermionic bm matter τ z c)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (r : Vertex L ↪ ℕ)
    {ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
    (hψ : ψ ∈ gaugeInvariantL2 b bm (squareLinks L) matter) :
    orderSignL2 b bm matter z r ψ ∈ gaugeInvariantL2 b bm (squareLinks L) matter := fun g ↦ by
  let _ := rankOrder r
  have h0 : (siteSystem b bm (squareLinks L) matter).IsParityElement τ z c := hF.isParityElement
  have h6 := isL2Bounded_interlacingSign (bm := bm) (Λ := squareLinks L) (matter := matter)
    hF.mul_self hl
  have h7 := isL2Bounded_gauge (Λ := squareLinks L) (matter := matter) hl hr hM g
  have h8 : gaugeL2 b bm (squareLinks L) matter g * orderSignL2 b bm matter z r =
      orderSignL2 b bm matter z r * gaugeL2 b bm (squareLinks L) matter g := by
    change extendL2 _ _ * extendL2 _ _ = extendL2 _ _ * extendL2 _ _
    rw [← extendL2_mul zero_le_one h7 h6, ← extendL2_mul zero_le_one h6 h7,
      (h0.commute_interlacingSign_gauge g).eq]
  have h9 := DFunLike.congr_fun h8 ψ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hψ g] at h9
  exact h9

/-- **The gap with fermions at strong coupling, and the dressed ground state.** For the couplings
and the fermions of `LGT.YangMills.IsLinkBasis.exists_groundState_fermions` and every order `r` of
the vertices there is a unit vector `Ω` such that `W Ω` is the ground state of the Hamiltonian with
fermions on the gauge-invariant states, with a gap of at least `(12/13) Δ₀` there; it is unique up
to a factor and has the lowest energy of all gauge-invariant eigenvectors. `Ω` is the ground state
of the dressed Hamiltonian, with this gap on all states, and is gauge invariant. It satisfies the
area law, with a constant that does not depend on the lattice or on the order. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_dressed_groundState {G : Type*} [Group G]
    {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) {z : G} {s : κ → ℂ}
    (hs : ∀ k, leftHom D z (b k) = s k • b k)
    {a₀ a₁ B Δ₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ₀ : 0 < Δ₀)
    (hc : Δ₀ ≤ a₀ * c) (hM₁ : Δ₀ ≤ M₁)
    (hstrong : 43264 * Real.exp 1 * Fintype.card n * B < Δ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {cτ : Vertex L → ℂ},
      IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ → IsFermionic bm matter τ z cτ →
      ∀ r : Vertex L ↪ ℕ, ∃ (Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) (E₀ : ℝ),
        IsGappedGroundStateOn (gaugeInvariantL2 b bm (squareLinks L) matter)
          (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
          (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
          (orderSignL2 b bm matter z r Ω) E₀ (12 / 13 * Δ₀) ∧
        (∀ Ψ ∈ gaugeInvariantL2 b bm (squareLinks L) matter,
          (∀ k, ((∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) : ℝ) : ℂ) * Ψ k + (∑ p, couplingTerm
            (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p) Ψ k =
              E₀ * Ψ k) → ∃ y : ℂ, Ψ = y • orderSignL2 b bm matter z r Ω) ∧
        (∀ Ψ ∈ gaugeInvariantL2 b bm (squareLinks L) matter, Ψ ≠ 0 → ∀ E : ℝ,
          (∀ k, ((∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) : ℝ) : ℂ) * Ψ k + (∑ p, couplingTerm
            (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p) Ψ k =
              E * Ψ k) → E₀ ≤ E) ∧
        FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
          (∑ p, couplingTerm (dress b bm matter r z (fermionEnd b bm matter τ r))
            (dress b bm matter r z (fermionEndAdjoint b bm matter τ r)) β t p) Ω E₀
              (12 / 13 * Δ₀) ∧
        (∀ g, gaugeL2 b bm (squareLinks L) matter g Ω = Ω) ∧
        (∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0) ∧
        ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)), configEntropy Ω (sitesOver sitePos A) ≤
          ENNReal.ofReal
            (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  obtain ⟨C₁, hC₁, hf, H⟩ := hb.exists_groundState_closeTerms hT hTh bm μ₀
  have h4 : 4 * Real.exp 1 * √2 ^ 12 * (13 : ℕ) * ((12 : ℕ) + 1) * Fintype.card n * B < Δ₀ := by
    have h2 : (√2 : ℝ) ^ 12 = 64 := by
      rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h2]
    push_cast
    linarith
  obtain ⟨C, hC, H⟩ := H (termProducts (Fintype.card n)) 13 6 ha₀ ha₁ hB hΔ₀ hc hM₁
    (by norm_num) h4
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hP : RaisesBy b (fun k ↦ casimirHeight C₁ (ev k)) 0 (leftHom D z) :=
    raisesBy_zero_of_eigen hs
  refine ⟨C, hC, fun {L matter a β t M τ cτ} h hF r ↦ ?_⟩
  let _ := rankOrder r
  have hX := isCloseTerms_dress hF hf hP hl hr h.unitary r
  obtain ⟨Ω, E₀, hΩ, hsymm, hA⟩ := H h hX
  have h5 : ((12 : ℕ) : ℝ) / ((12 : ℕ) + 1) = 12 / 13 := by norm_num
  rw [h5] at hΩ
  have hg := h.gaugeL2_eq hX hsymm (fun g p ↦
    ⟨conj_gauge_dress hF r g (fun p ↦ (conj_gauge_fermionEnd hF r g p).1) p,
      conj_gauge_dress hF r g (fun p ↦ (conj_gauge_fermionEnd hF r g p).2) p⟩) hl hr hT
      hb.casimir_eq hb.vacuum
  have hinv : orderSignL2 b bm matter z r Ω ∈ gaugeInvariantL2 b bm (squareLinks L) matter :=
    orderSignL2_mem_gaugeInvariantL2 hF hl hr h.unitary r hg
  have hT := fun ψ (hψ : ψ ∈ gaugeInvariantL2 b bm (squareLinks L) matter) ↦
    sum_fermionTerm_eq hF hf hP hl hr h.unitary r β t hψ
  have hcut := fun (y : ℝ) ψ ↦ cut_signL2 (bm := bm) (Λ := squareLinks L) (matter := matter)
    hF.mul_self hs hl {k | ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) = y} ψ
  have hpos : 0 < 12 / 13 * Δ₀ := by positivity
  refine ⟨Ω, E₀, hΩ.transform (signL2_isometry hF.mul_self hs hl) (signL2_signL2 hF.mul_self hs hl)
    hcut (fun y hy ↦ finite_support_signL2 hF.mul_self hs hl hy) hinv hT, fun Ψ hΨ hΨe ↦ ?_,
      fun Ψ hΨ h0 E hE ↦ hΩ.le_of_eigen_transform hpos (signL2_signL2 hF.mul_self hs hl) hcut hT
        hΨ h0 hE, hΩ, hg,
      fun k s hk ↦ IsFixedBySymmetries.eq_zero_of_idleValue hX hsymm
        (commute_idleSign_dress hF r o μ₀) hk, hA⟩
  exact ⟨_, hΩ.eq_smul_transform hpos (signL2_signL2 hF.mul_self hs hl) hcut hT hΨ hΨe⟩

end MatterSites

end YangMills

end LGT

end
