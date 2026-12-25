/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupSignFermions
import LGTLean.Examples.SquareFilled
import LGTLean.Models.YangMills.FermionTerms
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

section Fermions

variable {matter : Vertex L → Matter D (Module.End ℂ Mm)} {τ : Vertex L → Module.End ℂ Mm}
  {q : Vertex L → m → ℂ} (hF : IsFermionMatter bm matter τ q) {σ : Vertex L → ℂ}
  (hσ : ∀ v, σ v * σ v = 1) {a : Link L → ℝ} {β : Corner L → ℂ} {t : Link L → ℂ}
  {M : Vertex L → m → ℝ} {a₀ a₁ B M₁ : ℝ} {f : κ → ℕ}
  (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : Vertex L ↪ ℕ)

include hσ in
theorem star_eq_of_sign (v : Vertex L) : star (σ v) = σ v := by
  rcases mul_self_eq_one_iff.1 (hσ v) with h | h <;> rw [h] <;> simp

include hF

theorem isFermionic_enlarged : IsFermionic bm (signMatter hF.string hσ) τ (1, -1) σ :=
  isFermionic_signMatter hF.string hσ hF.car hF.unitary hF.isAdjoint_string

theorem isFermionMatter_enlarged : IsFermionMatter bm (signMatter hF.string hσ) τ q where
  string := (isFermionic_enlarged hF hσ).string
  car := (isFermionic_enlarged hF hσ).car
  isAdjoint_string := hF.isAdjoint_string
  string_apply := hF.string_apply
  unitary := isUnitaryMatter_signMatter hF.string hσ hF.unitary hF.isAdjoint_string
    (star_eq_of_sign hσ)

/-- The bounds of the couplings and of the mass hold for the enlarged theory. -/
theorem IsBoundedMatter.enlarge (hb : IsBoundedMatter bm matter a β t M a₀ a₁ B M₁) :
    IsBoundedMatter bm (signMatter hF.string hσ) a β t M a₀ a₁ B M₁ where
  le_electric := hb.le_electric
  electric_le := hb.electric_le
  plaquette_le := hb.plaquette_le
  hopping_le := hb.hopping_le
  mass_le := hb.mass_le
  unitary := (isFermionMatter_enlarged hF hσ).unitary
  mass_invariant v x := by
    have h1 : Commute ((signMatter hF.string hσ v).charge (x.1, 1)).val
        (diagonalEnd bm fun μ ↦ (M v μ : ℂ)) := by
      rw [signMatter_charge_one]
      exact hb.mass_invariant v x.1
    have h2 : Commute ((signMatter hF.string hσ v).charge (1, -1)).val
        (diagonalEnd bm fun μ ↦ (M v μ : ℂ)) := by
      rw [signMatter_charge_neg_one]
      refine Commute.smul_left (bm.ext fun μ ↦ ?_) _
      rw [mul_apply_eq_comp, mul_apply_eq_comp, diagonalEnd_basis, hF.string_apply, map_smul,
        map_smul, hF.string_apply, diagonalEnd_basis, smul_comm]
    rcases eq_mul_sign x with hx | hx <;> rw [hx]
    · exact h1
    · rw [map_mul, Units.val_mul]
      exact h1.mul_left h2

include hU

/-- **The Hamiltonian of the enlarged theory** and `J`. -/
theorem sum_couplingTerm_signIsometry (ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) :
    (∑ p, couplingTerm (fermionEnd (signBasis h b) bm (signMatter hF.string hσ) τ r)
      (fermionEndAdjoint (signBasis h b) bm (signMatter hF.string hσ) τ r) β t p)
        (signIsometry κ (squareLinks L) σ q ψ) =
      signIsometry κ (squareLinks L) σ q ((∑ p, couplingTerm (fermionEnd b bm matter τ r)
        (fermionEndAdjoint b bm matter τ r) β t p) ψ) := by
  classical
  have hU' := isUnitaryLink_signBasis h hU
  have hF' := isFermionMatter_enlarged hF hσ
  rw [_root_.sum_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hb := hF.isL2Bounded_smul_add (Λ := squareLinks L)
    (plaq := fun p : Corner L ↦ ⟨_, plaquette p⟩) hU r (Sum.elim β t p) p
  have hb' := hF'.isL2Bounded_smul_add (Λ := squareLinks L)
    (plaq := fun p : Corner L ↦ ⟨_, plaquette p⟩) hU' r (Sum.elim β t p) p
  let _ := rankOrder r
  rcases p with p | e
  · have h1 := covers_wilsonLoop (h := h) (b := b) (bm := bm) hF.string hσ (plaquette p)
    have h2 := covers_wilsonLoop (h := h) (b := b) (bm := bm) hF.string hσ (plaquette p).reverse
    rw [pathBits_reverse] at h2
    exact hermitianTerm_signIsometry hF.string_apply h1 h2
      (fun v ↦ by rw [vertexSign_pathBits, Bool.xor_self]) hb' hb ψ
  · have h1 := covers_fermionHopping (h := h) (b := b) (bm := bm) hF.string hσ
      (Lattice.Path.forward (Λ := squareLinks L) e (.nil _))
    have h2 := covers_fermionHopping (h := h) (b := b) (bm := bm) hF.string hσ
      (Lattice.Path.backward (Λ := squareLinks L) e (.nil _))
    simp only [Bool.xor_comm (decide (_ = (squareLinks L).dst e))] at h2
    exact hermitianTerm_signIsometry hF.string_apply h1 h2
      (fun v ↦ vertexSign_pathBits _ v) hb' hb ψ

end Fermions

/-- **The ground state for the Hamiltonian with idle factors**, on a subspace of the physical
states. -/
theorem IsBoundedMatter.isGappedGroundStateOn_of_le {matter : Vertex L → Matter D (Module.End ℂ Mm)}
    {a : Link L → ℝ} {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {a₀ a₁ B M₁ : ℝ}
    (hb : IsBoundedMatter bm matter a β t M a₀ a₁ B M₁) {ev : κ → ℝ} {o : κ} {μ₀ : m}
    (hev0 : ev o = 0)
    {X X' : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)}
    {K : Submodule ℂ (ConfigL2 (Link L ⊕ Vertex L) (κ × m))}
    (hK : K ≤ physicalSubspace b bm (squareLinks L) matter o μ₀)
    {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ Δ : ℝ}
    (hΩ : IsGappedGroundStateOn K (physicalEnergy ev a M) (∑ p, couplingTerm X X' β t p) Ω E₀ Δ) :
    IsGappedGroundStateOn K (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0))
      (∑ p, boundedTerm b bm β t M M₁ X X' p) Ω E₀ Δ := by
  rw [sum_boundedTerm]
  refine hΩ.of_diagonal (g := fun k ↦ ∑ v, M v (k (.inr v)).2) (fun ψ k ↦ ?_) fun ψ hψ k hk ↦ ?_
  · rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ massTerm_apply hb.mass_le v ψ k
  · rw [Fintype.sum_sum_type, physicalEnergy]
    have h1 : ∑ v, (electricWeight a a₀ (.inr v) * ev (k (.inr v)).1 + 0) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        rw [fst_eq_of_mem_physicalSubspace (hK hψ) hk v, hev0, mul_zero, add_zero]
    rw [h1]
    simp [electricWeight]

/-- The restriction to a set of configurations preserves the sector. -/
theorem cut_mem_paritySector {σ : Vertex L → ℂ} {q : Vertex L → m → ℂ}
    {ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} (hψ : ψ ∈ paritySector κ (squareLinks L) σ q)
    (S : Set (Link L ⊕ Vertex L → κ × m)) : cut S ψ ∈ paritySector κ (squareLinks L) σ q :=
  fun k hk ↦ by
    by_cases h1 : k ∈ S
    · rw [cut_apply_of_mem h1, hψ k hk]
    · exact cut_apply_of_notMem h1 _

/-- **The area law for fermions coupled to a compact gauge group without a parity element, from a
gap on the gauge-invariant states of one parity sector.** Let the sign be a representative function
of `G × ℤ₂` (`LGT.RepFunctions.HasSign`), as for `SU(N)` with odd `N`, and let `b` be an orthonormal
basis of eigenvectors of the electric energy of a link. For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`,
every gap `Δ > 0` and every `ε` there is `C ≥ 0` with the following property. Let `L` be any size,
let the couplings and the matter satisfy the bounds (`LGT.YangMills.MatterSites.IsBoundedMatter`),
let the matter be canonical fermions whose parity is diagonal in the basis `bm` with the eigenvalues
`q` (`LGT.YangMills.MatterSites.IsFermionMatter`), let `σ_v = ±1` be signs that define a parity
sector (`LGT.YangMills.MatterSites.paritySector`), and let `r` be any order of the vertices. Let `Ψ`
be a normalized eigenvector, in the space of the physical states of the sector, of the Hamiltonian
with the strings of the order `r`, with

* a gap `Δ` **on the physical states of the sector**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`.

Then the entropy of the fermions at the vertices in `A` and of the links that begin there is at
most `C |∂A|`, for every set `A` of vertices.

**Both properties of `Ψ` are hypotheses**, and the second is not a part of the first. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_sector_gap {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (hsign : HasSign D) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {q : Vertex L → m → ℂ} {σ : Vertex L → ℂ} {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
      {E₀ : ℝ},
      IsBoundedMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      (∀ v, σ v * σ v = 1) → ∀ r : Vertex L ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀ ⊓
          paritySector κ (squareLinks L) σ q) (physicalEnergy ev a M)
        (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
        Ψ E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
        fermionEntropy (squareLinks L) q r Ψ (vertexSet A) ≤ ENNReal.ofReal
          (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  classical
  have _ := Fintype.ofFinite m
  have _ : Nonempty m := ⟨μ₀⟩
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT ha₀
  have hZ' := hZ hb.haarInner_eq hb.casimir_eq
  have hB' : 0 ≤ max B M₁ := hB.trans (le_max_left _ _)
  -- the qubit doubles the number of the states of a link
  have hZ₂ : ∀ s : Finset (κ × Bool), ∑ k ∈ s, Real.exp (-(a₀ * ev k.1)) ≤ 2 * Z := fun s ↦ by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := s.image Prod.fst ×ˢ Finset.univ)
      (fun x hx ↦ Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩)
        fun _ _ _ ↦ (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hZ' _) (Nat.cast_nonneg _)
  set 𝔅 := matterBounds (max (Fintype.card n) 1) (Fintype.card m) (13 + 1) 6 hC₁ ha₀ ha₁ hB'
    (M₁ := 0) le_rfl (2 * Z) with h𝔅
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le_of_height_le 𝔅 (max B M₁)
    (2 * max (termProducts (Fintype.card n)) 1) hΔ (casimirHeight C₁ ε)
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hl' := isAdjoint_leftHom_signBasis hsign hl
  have hr' := isAdjoint_rightHom_signBasis hsign hr
  have hf' := isUnitaryLink_signBasis hsign hf
  have hs : ∀ k : κ × Bool, leftHom (z2Rep D) (1, -1) (signBasis hsign b k) =
      (if k.2 then (-1 : ℂ) else 1) • signBasis hsign b k :=
    fun k ↦ leftHom_signBasis hsign b k.1 k.2
  have hPz : RaisesBy (signBasis hsign b) (fun x ↦ casimirHeight C₁ (ev x.1)) 0
      (leftHom (z2Rep D) (1, -1)) := raisesBy_zero_of_eigen hs
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + Real.log 2, by positivity,
    fun {L matter a β t M τ q σ Ψ E₀} h₀ hF hσ r hΨ hε A ↦ ?_⟩
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hF' := isFermionic_enlarged hF hσ
  have h₀' := h₀.enlarge hF hσ
  have hM' := h₀'.unitary
  set matter' := signMatter hF.string hσ with hmatter'
  -- the order in which `A` comes first
  set r' := firstRank r (vertexSet A) with hr₁
  -- the enlarged theory
  have h1 := isGappedGroundStateOn_signIsometry (h := hsign) hF.string hσ hF.string_apply
    hF.isAdjoint_string (star_eq_of_sign hσ) hl hr hF.unitary hq2 isFilledBy_squareLinks
    (d' := physicalEnergy (fun x : κ × Bool ↦ ev x.1) a M) (fun ε k ↦ rfl)
    (sum_couplingTerm_signIsometry (h := hsign) hF hσ hf r) hΨ
  -- the theory without strings
  have h2 := isGappedGroundStateOn_squareFlat hF' hl hr r r' hf hM' hF.string_apply h1
  set Φ := signIsometry κ (squareLinks L) σ q Ψ with hΦ
  set Φ' := reorderL2 (signBasis hsign b) bm (squareLinks L) matter' τ r r' Φ with hΦ'
  -- the planar Hamiltonian and its symmetry
  have hX₀ := isGaugeCloseTerms_dress hF' hf' hPz hl' hr' hM' r' (o, false) μ₀
  have hX := hX₀.toIsCloseTerms.add_mass (b := signBasis hsign b) (bm := bm) M₁ M
  have hP := isPlanarHamiltonian_of_isCloseTerms (ev := fun x : κ × Bool ↦ ev x.1)
    (o := (o, false)) (μ₀ := μ₀) (w := electricWeight a a₀) (r := fun _ _ ↦ 0) (by
      rintro (e | x)
      exacts [⟨h₀.le_electric e, h₀.electric_le e⟩, ⟨le_rfl, ha₁⟩])
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ rfl) h₀'.norm_coupling_le (fun x ↦ hev x.1)
    hb.ev_vacuum hC₁ ha₀ ha₁ hB' le_rfl hX hZ₂
  obtain ⟨𝒳, h𝒳, hfam⟩ := exists_isUnitaryProductFamily_squareFlux (o := (o, false)) (μ₀ := μ₀)
    hF' hl r' h₀' hr (eq_of_translate_ne_zero hT hb.casimir_eq) hf
    (fun x y hxy ↦ by simp only [hxy]) (𝔅 := 𝔅) (by simp [h𝔅, matterBounds])
    (by simp [h𝔅, matterBounds])
  have hK : invariantSubspace (fun x : (κ × Bool) × m ↦ casimirHeight C₁ (ev x.1.1))
      (factorMatrices ((signBasis hsign b).tensorProduct bm)
        (Sum.elim (symmetryFamily (signBasis hsign b) bm (squareLinks L) matter' (o, false) μ₀)
          𝒳)) =
      physicalSubspace (signBasis hsign b) bm (squareLinks L) matter' (o, false) μ₀ ⊓
        squareFlatSubspace hsign b bm matter' r' :=
    SetLike.ext fun ψ ↦ (hfam.mem_invariantSubspace_iff hP).trans (by
      rw [Submodule.mem_inf, mem_physicalSubspace_iff hl' hr' hM' (o, false) μ₀]
      constructor
      · intro h3
        refine ⟨fun w ↦ h3 (.inl w), fun p ↦ ?_⟩
        obtain ⟨a', ha', h4⟩ := (h𝒳 p).1
        rw [← h4]
        exact h3 (.inr p) a' ha'
      · rintro ⟨h3, h4⟩ (w | p) a' ha'
        · exact h3 w a' ha'
        · rw [(h𝒳 p).2 a' ha']
          exact h4 p)
  have h3 := h₀'.isGappedGroundStateOn_of_le (ev := fun x : κ × Bool ↦ ev x.1)
    (o := (o, false)) (μ₀ := μ₀) hb.ev_vacuum inf_le_left h2
  rw [← hK] at h3
  -- the heights
  have hmon : ∀ {x : ℝ}, casimirHeight C₁ ε < casimirHeight C₁ x → ε < x := fun {x} hx ↦ by
    by_contra h0
    refine hx.not_ge (Nat.ceil_mono (Real.sqrt_le_sqrt ?_))
    exact div_le_div_of_nonneg_right (not_lt.1 h0) hC₁.le
  have hcut : ∀ s : Link L ⊕ Vertex L, ‖cut {k : Link L ⊕ Vertex L → (κ × Bool) × m |
      casimirHeight C₁ ε < casimirHeight C₁ (ev (k s).1.1)}
        (orderSignL2 (signBasis hsign b) bm matter' (1, -1) r' Φ')‖ ^ 2 ≤ 1 / 4 := by
    rintro (e | v)
    · have h5 : {k : Link L ⊕ Vertex L → (κ × Bool) × m |
          casimirHeight C₁ ε < casimirHeight C₁ (ev (k (.inl e)).1.1)} ⊆
            {k | ε < ev (k (.inl e)).1.1} := fun k hk ↦ hmon hk
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_cut_le_of_subset h5 _) 2).trans ?_
      rw [norm_cut_orderSignL2 hF' hs hl', hΦ', norm_cut_reorderL2 hF' hF.string_apply, hΦ,
        cut_signIsometry (S := {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1})
          fun _ _ ↦ Iff.rfl]
      refine le_trans (le_of_eq ?_) (hε e)
      have h4 := inner_signIsometry (cut_mem_paritySector hΨ.mem.2
        {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1})
        (cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ψ)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h4
      exact_mod_cast h4
    · have h4 : cut {k : Link L ⊕ Vertex L → (κ × Bool) × m |
          casimirHeight C₁ ε < casimirHeight C₁ (ev (k (.inr v)).1.1)}
            (orderSignL2 (signBasis hsign b) bm matter' (1, -1) r' Φ') = 0 := by
        refine lp.ext (funext fun k ↦ ?_)
        by_cases hk : casimirHeight C₁ ε < casimirHeight C₁ (ev (k (.inr v)).1.1)
        · rw [cut_apply_of_mem hk]
          by_contra h0
          rw [fst_eq_of_mem_physicalSubspace h2.mem.1 h0 v, hb.ev_vacuum] at hk
          simp [casimirHeight] at hk
        · rw [cut_apply_of_notMem hk]
          rfl
      rw [h4]
      norm_num
  have hA := H (preconnected_rectangularDomain (L + 1)) hP
    (fun p ↦ ((hX.isSiteTerm p).hasSiteProducts _).mono subset_rfl (h₀'.norm_coupling_le p) le_rfl)
    (hfam.isPlanarSymmetry hP) h3 hcut A
  -- the sign of the strings costs `log 2` for every link of the boundary
  let _ := rankOrder r'
  have h4 : signL2 (signBasis hsign b) bm (squareLinks L) matter' (1, -1)
      (orderSignL2 (signBasis hsign b) bm matter' (1, -1) r' Φ') = Φ' :=
    signL2_signL2 hF'.mul_self hs hl' Φ'
  have hA1 := configEntropy_signL2_le (bm := bm) (Λ := squareLinks L) (matter := matter')
    hF'.mul_self hs hl' (firstRank_lt r (vertexSet A)) (S := sitesOver sitePos A)
    (fun e ↦ by rw [mem_sitesOver, mem_vertexSet]; rfl) h2.norm_eq_one
  rw [h4] at hA1
  -- the auxiliary field does not decrease the entropy
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hF.string v).mul_self
  set Ψ' := reorderL2 b bm (squareLinks L) matter τ r r' Ψ with hΨ'
  have h5 : Φ' = signIsometry κ (squareLinks L) σ q Ψ' := by
    refine lp.ext (funext fun K ↦ ?_)
    rw [hΦ', reorderL2_apply hF.string_apply hτ2 hF.isAdjoint_string, hΦ]
    by_cases hK : ∃ v, (K (.inr v)).1.2 = true
    · obtain ⟨v, hv⟩ := hK
      rw [signIsometry_of_bit _ hv, signIsometry_of_bit _ hv, mul_zero]
    · push Not at hK
      rw [exists_addSign K fun v ↦ by simpa using hK v, signIsometry_addSign,
        signIsometry_addSign, hΨ', reorderL2_apply hF.string_apply hτ2 hF.isAdjoint_string]
      split_ifs
      · exact mul_left_comm _ _ _
      · rw [mul_zero, mul_zero]
  have h6 : Ψ' ∈ paritySector κ (squareLinks L) σ q := fun k hk ↦ by
    rw [hΨ', reorderL2_apply hF.string_apply hτ2 hF.isAdjoint_string, hΨ.mem.2 k hk, mul_zero]
  have hA2 : fermionEntropy (squareLinks L) q r Ψ (vertexSet A) =
      configEntropy Ψ' (sitesOver sitePos A) := by
    rw [fermionEntropy, regionSites_vertexSet]
    congr 1
    exact funext fun k ↦ (reorderL2_apply hF.string_apply hτ2 hF.isAdjoint_string r r' Ψ k).symm
  rw [hA2]
  refine (configEntropy_le_signIsometry hσ hq2 h6 _).trans ?_
  rw [← h5]
  refine hA1.trans ((add_le_add_left hA _).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_crossing_le A) hlog

end MatterSites

end YangMills

end LGT

end
