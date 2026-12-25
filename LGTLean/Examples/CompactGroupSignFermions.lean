/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermionPhysicalGap
import LGTLean.Examples.SquareFilled
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Models.YangMills.FluxSymmetry
import LGTLean.Models.YangMills.SignEntropy

/-!
# Fermions coupled to a compact gauge group without a parity element

`LGTLean/Examples/CompactGroupFermionPhysicalGap.lean` has the area law for fermions of any mass
coupled to a compact matrix group at any coupling, from a gap on the gauge-invariant states, if the
group has an element that acts as the parity of the fermions. `SU(3)` has none. This file proves the
theorem for the groups on which `(g, s) ↦ s` is a representative function of `G × ℤ₂` for the
representation `s D(g)` (`LGT.RepFunctions.HasSign`), among them `SU(N)` with odd `N`.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_sector_gap`). Let `Ψ` be a
gauge-invariant ground state in one parity sector, with a gap `Δ > 0` **on the gauge-invariant
states of this sector**, and let the electric energy of every link be larger than `ε` with
probability at most `1/4`. Then the entropy of the fermions at the vertices of a set `A` and of the
links that begin there is at most `C |∂A|`, with `C` a function of the bounds of the couplings and
of the mass, of `Δ` and of `ε`, not of the size of the lattice, `Ψ`, `A` or the order of the
vertices.

**Which parity.** Every link of the lattice has two ends, so the hopping terms conserve the number
of the fermions modulo two on every connected component of the lattice. The sector
(`LGT.YangMills.MatterSites.paritySector`) fixes these numbers; on the square lattice used here they
are the parity of the vertices that have links and that of the last corner, which has none. A gap on
all gauge-invariant states implies the gap on a sector that contains `Ψ`
(`LGT.YangMills.MatterSites.isGappedGroundStateOn_inf`).

**There are two hypotheses on `Ψ`**, as for a group with a parity element. Neither is proved here:
the gap, and the bound of the electric energy of the links.

*Proof.* `Ψ` is mapped to the state `J Ψ` of the theory of `G × ℤ₂` with an auxiliary `ℤ₂` gauge
field, on the gauge-invariant states of which without flux it has the same gap
(`LGT.YangMills.MatterSites.isGappedGroundStateOn_signIsometry`). There `(1, -1)` acts as the parity
of the fermions, and the sign `W` removes the strings. It maps the condition that the flux through a
plaquette vanishes to one on a product of unitary operators of single links near the plaquette
(`LGT.YangMills.MatterSites.hasUnitaryFactors_dressedFlux`), so the conditions on the states are a
local symmetry of a planar Hamiltonian, and the area law from a gap on the invariant functions
applies (`LGT.LocalCutoff.exists_configEntropy_le_of_height_le`). The electric energy has no gap
above the state `o` for the enlarged link, whose qubit has no energy; this is not needed. `W` costs
`log 2` for every link of the boundary, and `J` does not decrease the entropy
(`LGT.YangMills.MatterSites.configEntropy_le_signIsometry`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions CompactQED GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ}
  {h : HasSign D} {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}

/-- A gap on a subspace is a gap on a smaller one that contains the ground state. -/
theorem isGappedGroundStateOn_inf {X : Type*} {K K' : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ}
    {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}
    (h : IsGappedGroundStateOn K d T Ω E₀ Δ) (hΩ : Ω ∈ K') :
    IsGappedGroundStateOn (K ⊓ K') d T Ω E₀ Δ :=
  ⟨⟨h.mem, hΩ⟩, h.norm_eq_one, h.eigen, fun y hy ↦ h.gap y hy.1⟩

/-! ### The theory of `G × ℤ₂` on the square -/

section Flux

variable {matter' : Vertex L → Matter (z2Rep D) (Module.End ℂ Mm)}
  {τ : Vertex L → Module.End ℂ Mm} {σ : Vertex L → ℂ}

local notation "𝐁" => configBasisL2 (Link L ⊕ Vertex L) ((κ × Bool) × m)

variable (h b bm matter') in
/-- The dressed flux through a plaquette, for the order `r` of the vertices. -/
def squareFlux (r : Vertex L ↪ ℕ) (p : Corner L) :
    Module.End ℂ ((Link L ⊕ Vertex L → (κ × Bool) × m) →₀ ℂ) :=
  letI := rankOrder r
  dressedFlux h b bm matter' (plaquette p)

variable (h b bm matter') in
/-- The functions that the dressed fluxes fix. -/
def squareFlatSubspace (r : Vertex L ↪ ℕ) :
    Submodule ℂ (ConfigL2 (Link L ⊕ Vertex L) ((κ × Bool) × m)) where
  carrier := {φ | ∀ p, extendL2 (configBasisL2 (Link L ⊕ Vertex L) ((κ × Bool) × m))
    (squareFlux h b bm matter' r p) φ = φ}
  zero_mem' p := map_zero _
  add_mem' h h' p := by rw [map_add, h p, h' p]
  smul_mem' c ψ h p := by rw [map_smul, h p]

variable (h b bm L) in
/-- The functions without flux of the auxiliary field through the plaquettes. -/
def plaquetteFlat : Submodule ℂ (ConfigL2 (Link L ⊕ Vertex L) ((κ × Bool) × m)) :=
  flatSubspace (Λ := squareLinks L) h b bm fun p : Corner L ↦ ⟨_, plaquette p⟩

variable (hF : IsFermionic bm matter' τ (1, -1) σ)
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (r r' : Vertex L ↪ ℕ)

include hF hl

theorem isL2Bounded_squareFlux (p : Corner L) :
    IsL2Bounded (configBasisL2 (Link L ⊕ Vertex L) ((κ × Bool) × m))
      (squareFlux h b bm matter' r p) 1 := by
  let _ := rankOrder r
  exact isL2Bounded_dressedFlux hF hl (plaquette p)

/-- The sign `W` maps the functions without flux to those that the dressed fluxes fix. -/
theorem orderSignL2_mem_squareFlatSubspace {φ : ConfigL2 (Link L ⊕ Vertex L) ((κ × Bool) × m)}
    (hφ : φ ∈ plaquetteFlat L h b bm) :
    orderSignL2 (signBasis h b) bm matter' (1, -1) r φ ∈ squareFlatSubspace h b bm matter' r := by
  let _ := rankOrder r
  exact fun p ↦ extendL2_dressedFlux_signL2 hF hl (plaquette p) (hφ p)

/-- The sign `W` maps the functions that the dressed fluxes fix to those without flux. -/
theorem orderSignL2_mem_plaquetteFlat {φ : ConfigL2 (Link L ⊕ Vertex L) ((κ × Bool) × m)}
    (hφ : φ ∈ squareFlatSubspace h b bm matter' r) :
    orderSignL2 (signBasis h b) bm matter' (1, -1) r φ ∈ plaquetteFlat L h b bm := by
  let _ := rankOrder r
  exact fun p ↦ extendL2_signProduct_signL2 hF hl (plaquette p) (hφ p)

omit hl in
/-- The change of the order preserves the functions without flux. -/
theorem reorderL2_mem_plaquetteFlat {φ : ConfigL2 (Link L ⊕ Vertex L) ((κ × Bool) × m)}
    (hφ : φ ∈ plaquetteFlat L h b bm) :
    reorderL2 (signBasis h b) bm (squareLinks L) matter' τ r r' φ ∈ plaquetteFlat L h b bm := by
  intro p
  have hτ : ∀ v, τ v * τ v = 1 := fun v ↦ (hF.string v).mul_self
  have h1 := isL2Bounded_reorderSign (b := signBasis h b) (Λ := squareLinks L)
    (matter := matter') hτ hF.isAdjoint_string r r'
  have h2 := isL2Bounded_signProduct (h := h) (b := b) (bm := bm) (plaquette p)
  have h3 : Commute (signProduct h b bm (plaquette p))
      ((siteSystem (signBasis h b) bm (squareLinks L) matter').reorderSign τ r r') :=
    commute_pairSign ℂ _ fun _ _ v _ ↦ commute_signProduct_matterAlg (plaquette p) v _
  have h4 : extendL2 𝐁 (signProduct h b bm (plaquette p)) *
      reorderL2 (signBasis h b) bm (squareLinks L) matter' τ r r' =
        reorderL2 (signBasis h b) bm (squareLinks L) matter' τ r r' *
          extendL2 𝐁 (signProduct h b bm (plaquette p)) := by
    change extendL2 _ _ * extendL2 _ _ = extendL2 _ _ * extendL2 _ _
    rw [← extendL2_mul zero_le_one h2 h1, ← extendL2_mul zero_le_one h1 h2, h3.eq]
  have h5 := DFunLike.congr_fun h4 φ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hφ p] at h5
  exact h5

variable {f : κ → ℕ} (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hM : ∀ v, IsUnitaryMatter bm (matter' v)) {β : Corner L → ℂ} {t : Link L → ℂ}
  {d : (Link L ⊕ Vertex L → (κ × Bool) × m) → ℝ} {o : κ × Bool} {μ₀ : m}
  {Φ : ConfigL2 (Link L ⊕ Vertex L) ((κ × Bool) × m)} {E₀ Δ : ℝ}

include hr hU hM

/-- **The ground state of the enlarged theory without strings.** The change of the order from `r` to
`r'` and the sign `W` map a ground state with a gap on the physical states without flux to one of
the Hamiltonian with the dressed terms, with the same gap on the physical states that the dressed
fluxes fix. -/
theorem isGappedGroundStateOn_squareFlat {q : Vertex L → m → ℂ}
    (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν)
    (hΦ : IsGappedGroundStateOn (physicalSubspace (signBasis h b) bm (squareLinks L) matter' o μ₀ ⊓
      plaquetteFlat L h b bm) d
      (∑ p, couplingTerm (fermionEnd (signBasis h b) bm matter' τ r)
        (fermionEndAdjoint (signBasis h b) bm matter' τ r) β t p) Φ E₀ Δ) :
    IsGappedGroundStateOn (physicalSubspace (signBasis h b) bm (squareLinks L) matter' o μ₀ ⊓
      squareFlatSubspace h b bm matter' r') d
      (∑ p, couplingTerm
        (dress (signBasis h b) bm matter' r' (1, -1) (fermionEnd (signBasis h b) bm matter' τ r'))
        (dress (signBasis h b) bm matter' r' (1, -1)
          (fermionEndAdjoint (signBasis h b) bm matter' τ r')) β t p)
      (orderSignL2 (signBasis h b) bm matter' (1, -1) r'
        (reorderL2 (signBasis h b) bm (squareLinks L) matter' τ r r' Φ)) E₀ Δ := by
  have hU' := isUnitaryLink_signBasis h hU
  have hl' := isAdjoint_leftHom_signBasis h hl
  have hr' := isAdjoint_rightHom_signBasis h hr
  have hs : ∀ k : κ × Bool, leftHom (z2Rep D) (1, -1) (signBasis h b k) =
      (if k.2 then (-1 : ℂ) else 1) • signBasis h b k := fun k ↦ leftHom_signBasis h b k.1 k.2
  have hP : RaisesBy (signBasis h b) (fun x ↦ f x.1) 0 (leftHom (z2Rep D) (1, -1)) :=
    raisesBy_zero_of_eigen hs
  have hτ : ∀ v, τ v * τ v = 1 := fun v ↦ (hF.string v).mul_self
  have hτa := hF.isAdjoint_string
  -- the change of the order
  have h1 : IsGappedGroundStateOn
      (physicalSubspace (signBasis h b) bm (squareLinks L) matter' o μ₀ ⊓ plaquetteFlat L h b bm) d
      (∑ p, couplingTerm (fermionEnd (signBasis h b) bm matter' τ r')
        (fermionEndAdjoint (signBasis h b) bm matter' τ r') β t p)
      (reorderL2 (signBasis h b) bm (squareLinks L) matter' τ r r' Φ) E₀ Δ := by
    have h2 := reorderL2_reorderL2 (b := signBasis h b) (Λ := squareLinks L) (matter := matter')
      hq hτ hτa r r'
    have hK : ∀ ψ ∈ physicalSubspace (signBasis h b) bm (squareLinks L) matter' o μ₀ ⊓
        plaquetteFlat L h b bm, reorderL2 (signBasis h b) bm (squareLinks L) matter' τ r r' ψ ∈
          physicalSubspace (signBasis h b) bm (squareLinks L) matter' o μ₀ ⊓
            plaquetteFlat L h b bm := fun ψ hψ ↦
      ⟨reorderL2_mem_physicalSubspace hF hq hl' hr' hM r r' hψ.1,
        reorderL2_mem_plaquetteFlat hF r r' hψ.2⟩
    refine hΦ.transform (reorderL2_isometry hq hτ hτa r r') h2
      (fun y ψ ↦ cut_reorderL2 hq hτ hτa r r' _ ψ) (fun y hy ↦ hy.subset fun k hk h0 ↦ hk ?_)
      hK (hK _ hΦ.mem) fun ψ _ ↦ ?_
    · rw [reorderL2_apply hq hτ hτa, h0, mul_zero]
    · have h3 := DFunLike.congr_fun (sum_couplingTerm_reorderL2 hF hU' r r' β t)
        (reorderL2 (signBasis h b) bm (squareLinks L) matter' τ r r' ψ)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, h2] at h3
      exact h3
  -- the sign of the strings
  let _ := rankOrder r'
  have h2 : ∀ ψ, orderSignL2 (signBasis h b) bm matter' (1, -1) r'
      (orderSignL2 (signBasis h b) bm matter' (1, -1) r' ψ) = ψ :=
    signL2_signL2 hF.mul_self hs hl'
  refine h1.transform (signL2_isometry hF.mul_self hs hl') h2
    (fun y ψ ↦ cut_signL2 hF.mul_self hs hl' _ ψ)
    (fun y hy ↦ finite_support_signL2 hF.mul_self hs hl' hy)
    (fun ψ hψ ↦ ⟨orderSignL2_mem_physicalSubspace hF hs hl' hr' hM r' hψ.1,
      orderSignL2_mem_plaquetteFlat hF hl r' hψ.2⟩)
    ⟨orderSignL2_mem_physicalSubspace hF hs hl' hr' hM r' h1.mem.1,
      orderSignL2_mem_squareFlatSubspace hF hl r' h1.mem.2⟩ fun ψ hψ ↦ ?_
  have h3 := sum_fermionTerm_eq hF hU' hP hl' hr' hM r' β t
    (orderSignL2_mem_physicalSubspace (o := o) (μ₀ := μ₀) hF hs hl' hr' hM r' hψ.1).1
  refine Eq.trans ?_ (congrArg (orderSignL2 (signBasis h b) bm matter' (1, -1) r') h3).symm
  exact ((h2 _).trans (congrArg _ (h2 ψ))).symm

omit hF hl hr hU hM in
theorem commute_signProduct_fermionEnd (p : Corner L) (p' : Corner L ⊕ Link L) :
    Commute (signProduct h b bm (plaquette p)) (fermionEnd (signBasis h b) bm matter' τ r p') := by
  let _ := rankOrder r
  rcases p' with p' | e
  · exact commute_signProduct_wilsonLoop _ _
  · exact commute_signProduct_fermionHopping _ _

omit hF hl hr hU hM in
theorem commute_signProduct_fermionEndAdjoint (p : Corner L) (p' : Corner L ⊕ Link L) :
    Commute (signProduct h b bm (plaquette p))
      (fermionEndAdjoint (signBasis h b) bm matter' τ r p') := by
  let _ := rankOrder r
  rcases p' with p' | e
  · exact commute_signProduct_wilsonLoop (h := h) (b := b) (bm := bm) (matter' := matter')
      (plaquette p) (plaquette p').reverse
  · exact commute_signProduct_fermionHopping (h := h) (b := b) (bm := bm) (matter' := matter')
      (plaquette p) (.backward e (.nil _))

omit hl hr hU hM in
/-- The dressed fluxes commute with the dressed operators of terms without flux. -/
theorem commute_squareFlux_dress (p : Corner L) (p' : Corner L ⊕ Link L)
    {F : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → (κ × Bool) × m) →₀ ℂ)}
    (hp : Commute (signProduct h b bm (plaquette p)) (F p')) :
    Commute (squareFlux h b bm matter' r p)
      (dress (signBasis h b) bm matter' r (1, -1) F p') := by
  let _ := rankOrder r
  exact commute_dressedFlux hF (plaquette p) hp _

omit hF hl hr hU hM in
/-- The dressed fluxes commute with the operators of the matter. -/
theorem commute_squareFlux_matterAlg (p : Corner L) (v : Vertex L) (B : Module.End ℂ Mm) :
    Commute (squareFlux h b bm matter' r p) (matterAlg (Link L) (signBasis h b) bm v B) := by
  let _ := rankOrder r
  exact commute_dressedFlux_matterAlg (plaquette p) v B

omit hF hl hr hU hM in
/-- The dressed fluxes commute with the signs of the idle factors. -/
theorem commute_squareFlux_idleSign (p : Corner L) (s : Link L ⊕ Vertex L) :
    Commute (squareFlux h b bm matter' r p) (idleSign (signBasis h b) bm o μ₀ s) := by
  let _ := rankOrder r
  have hidle := (commute_idleSign (E := Link L) (V := Vertex L) (b := signBasis h b) (bm := bm)
    o μ₀ s).1
  have h1 : Commute (idleSign (signBasis h b) bm o μ₀ s)
      ((siteSystem (signBasis h b) bm (squareLinks L) matter').interlacingSign (1, -1)) :=
    commute_pairSign ℂ _ fun _ _ e _ ↦ hidle e _
  have h2 : Commute (idleSign (signBasis h b) bm o μ₀ s)
      (signProduct h b bm (plaquette p)) := Commute.list_prod_right _ _ fun X hX ↦ by
    obtain ⟨s', -, rfl⟩ := List.mem_map.1 hX
    exact hidle _ _
  exact ((h1.mul_right h2).mul_right h1).symm

omit hr hU hM in
/-- **The symmetry of the enlarged theory without strings**: the gauge transformations, the signs of
the idle factors and the dressed fluxes are a family of products of unitary operators. -/
theorem exists_isUnitaryProductFamily_squareFlux {a : Link L → ℝ} {M : Vertex L → m → ℝ}
    {a₀ a₁ B M₁ : ℝ} (hb : IsBoundedMatter bm matter' a β t M a₀ a₁ B M₁) {ev : κ → ℝ}
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hev : ∀ g g' k l, b.repr ((leftHom D g * rightHom D g') (b l)) k ≠ 0 → ev k = ev l)
    {f : κ → ℕ} (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hfev : ∀ x y, ev x = ev y → f x = f y) {𝔅 : PlanarBounds} (hR : 6 ≤ 𝔅.R) (hn : 9 ≤ 𝔅.n) :
    ∃ 𝒳 : Corner L → Set (Module.End ℂ ((Link L ⊕ Vertex L → (κ × Bool) × m) →₀ ℂ) ×
        (Link L ⊕ Vertex L → Module.End ℂ (Space (z2Rep D) ⊗[ℂ] Mm))),
      (∀ p, (∃ a ∈ 𝒳 p, a.1 = squareFlux h b bm matter' r p) ∧
        ∀ a ∈ 𝒳 p, a.1 = squareFlux h b bm matter' r p) ∧
      IsUnitaryProductFamily ((signBasis h b).tensorProduct bm) 𝔅 sitePos
        (boundedTerm (signBasis h b) bm β t M M₁
          (dress (signBasis h b) bm matter' r (1, -1) (fermionEnd (signBasis h b) bm matter' τ r))
          (dress (signBasis h b) bm matter' r (1, -1)
            (fermionEndAdjoint (signBasis h b) bm matter' τ r)))
        (fun x : (κ × Bool) × m ↦ f x.1.1) (fun s x ↦ electricWeight a a₀ s * ev x.1.1 + 0)
        (Sum.elim (symmetryFamily (signBasis h b) bm (squareLinks L) matter' o μ₀) 𝒳)
        (Sum.elim (symmetrySites (squareLinks L)) fun p ↦ dressedSites (.inl p)) := by
  classical
  have hU' := isUnitaryLink_signBasis h hU
  have hl' := isAdjoint_leftHom_signBasis h hl
  have hr' := isAdjoint_rightHom_signBasis h hr
  have hP : RaisesBy (signBasis h b) (fun x ↦ f x.1) 0 (leftHom (z2Rep D) (1, -1)) :=
    raisesBy_zero_of_eigen (s := fun k ↦ if k.2 then (-1 : ℂ) else 1)
      fun k ↦ leftHom_signBasis h b k.1 k.2
  have hX₀ := isGaugeCloseTerms_dress hF hU' hP hl' hr' hb.unitary r o μ₀
  have hX := hX₀.toIsCloseTerms.add_mass (b := signBasis h b) (bm := bm) M₁ M
  have hfam := hb.isUnitaryProductFamily_of_translate (o := o) (μ₀ := μ₀) hl' hr'
    (ev := fun x ↦ ev x.1) (eq_of_translate_signBasis h hev) hX₀ (fun x y ↦ hfev _ _)
    (𝔅 := 𝔅) (by omega) (by omega)
  have hedge : ∀ p : Corner L, (plaquette p).links.Nonempty := fun p ↦ by
    rw [links_plaquette]
    exact Finset.insert_nonempty _ _
  have hne : ∀ p : Corner L, (dressedSites (L := L) (.inl p)).Nonempty := fun p ↦ by
    obtain ⟨e, he⟩ := hedge p
    exact ⟨_, Finset.mem_map_of_mem _ (Lattice.subset_touching _ he)⟩
  let _ := rankOrder r
  refine hfam.sum_involutions (g := fun y : (κ × Bool) × m ↦ y.1.1)
    (X := squareFlux h b bm matter' r) (S := fun p ↦ dressedSites (.inl p))
    (fun l l' hll ↦ by simp only [hll]) (fun s l l' hll ↦ by simp only [hll])
    (fun p ↦ hasUnitaryFactors_dressedFlux hF (plaquette p) (hedge p))
    (fun p ↦ dressedFlux_mul_self hF (plaquette p))
    (fun p p' ↦ commute_dressedFlux_dressedFlux hF (plaquette p) (plaquette p')) ?_ ?_ (fun p ↦ ?_)
    (fun p s hs s' hs' ↦ (edist_dressedSites_le (.inl p) s hs s' hs').trans (by exact_mod_cast hR))
    fun s ↦ ?_
  · rintro p (v | s) a ha
    · obtain ⟨g, rfl⟩ := ha
      exact commute_dressedFlux_gauge hF _ (plaquette p)
    · obtain rfl := ha
      exact commute_squareFlux_idleSign r p s
  · intro p p'
    refine commute_extendL2_hermitianTerm (hX.isSiteTerm p') (isL2Bounded_squareFlux hF hl r p)
      ?_ ?_ _
    · rcases p' with p' | v
      exacts [commute_squareFlux_dress hF r p p' (commute_signProduct_fermionEnd r p p'),
        commute_squareFlux_matterAlg r p v _]
    · rcases p' with p' | v
      exacts [commute_squareFlux_dress hF r p p' (commute_signProduct_fermionEndAdjoint r p p'),
        commute_squareFlux_matterAlg r p v _]
  · exact hne p
  · have h1 := card_filter_mem_symmetrySites_le (L := L) s
    have h2 : (Finset.univ.filter fun p : Corner L ↦ s ∈ dressedSites (.inl p)).card ≤ 6 := by
      rcases s with e | v
      · refine (Finset.card_le_card fun p hp ↦ ?_).trans (card_filter_touching_plaquette_le e)
        obtain ⟨e', he', h3⟩ := Finset.mem_map.1 (Finset.mem_filter.1 hp).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Sum.inl_injective h3 ▸ he'⟩
      · rw [Finset.filter_eq_empty_iff.2 fun p _ hp ↦ ?_]
        · simp
        · obtain ⟨e', -, h3⟩ := Finset.mem_map.1 hp
          exact Sum.inl_ne_inr h3
    refine le_trans (Nat.add_le_add ?_ h2) hn
    convert h1

end Flux

end MatterSites

end YangMills

end LGT

end
