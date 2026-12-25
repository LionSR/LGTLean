/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupSignFermions
import LGTLean.Examples.SquareFilled
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Models.YangMills.SignEntropy
import LGTLean.Reduction.GroundStateSectorOn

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

open RepFunctions CompactQED GaugeSystem MatterLattice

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
theorem _root_.LGT.YangMills.MatterLattice.IsBoundedLatticeMatter.enlarge
    (hb : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) :
    IsBoundedLatticeMatter bm (signMatter hF.string hσ) a β t M a₀ a₁ B M₁ where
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

/-- **The terms of the enlarged theory** cover those of the theory of `G`, with a shift of the
links whose boundary is the change of the parities. -/
theorem exists_covers_fermionEnd (h : HasSign D) (b : Module.Basis κ ℂ (Space D))
    (p : Corner L ⊕ Link L) : ∃ (δ : Link L → Bool) (π : Vertex L → Bool),
      Covers (fun v ↦ matterAlg (Link L) b bm v (τ v))
        (fermionEnd (signBasis h b) bm (signMatter hF.string hσ) τ r p)
        (fermionEnd b bm matter τ r p) δ π ∧
      Covers (fun v ↦ matterAlg (Link L) b bm v (τ v))
        (fermionEndAdjoint (signBasis h b) bm (signMatter hF.string hσ) τ r p)
        (fermionEndAdjoint b bm matter τ r p) δ π ∧
      ∀ v, vertexSign (squareLinks L) δ v = bitSign (π v) := by
  classical
  let _ := rankOrder r
  rcases p with p | e
  · have h1 := covers_wilsonLoop (h := h) (b := b) (bm := bm) hF.string hσ (plaquette p)
    have h2 := covers_wilsonLoop (h := h) (b := b) (bm := bm) hF.string hσ (plaquette p).reverse
    rw [pathBits_reverse] at h2
    exact ⟨_, _, h1, h2, fun v ↦ by rw [vertexSign_pathBits, Bool.xor_self]⟩
  · have h1 := covers_fermionHopping (h := h) (b := b) (bm := bm) hF.string hσ
      (Lattice.Path.forward (Λ := squareLinks L) e (.nil _))
    have h2 := covers_fermionHopping (h := h) (b := b) (bm := bm) hF.string hσ
      (Lattice.Path.backward (Λ := squareLinks L) e (.nil _))
    simp only [Bool.xor_comm (decide (_ = (squareLinks L).dst e))] at h2
    exact ⟨_, _, h1, h2, fun v ↦ vertexSign_pathBits _ v⟩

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
  obtain ⟨δ, π, h1, h2, h3⟩ := exists_covers_fermionEnd hF hσ r h b p
  exact hermitianTerm_signIsometry hF.string_apply h1 h2 h3 hb' hb ψ

include hσ in
/-- The Hamiltonian commutes with the projection onto the parity sector. -/
theorem cut_sum_couplingTerm (h : HasSign D) (ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) :
    cut {k | ∃ ε, IsCompatible (squareLinks L) σ q ε k}
        ((∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
          ψ) =
      (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
        (cut {k | ∃ ε, IsCompatible (squareLinks L) σ q ε k} ψ) := by
  classical
  rw [_root_.sum_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hb := hF.isL2Bounded_smul_add (Λ := squareLinks L)
    (plaq := fun p : Corner L ↦ ⟨_, plaquette p⟩) hU r (Sum.elim β t p) p
  obtain ⟨δ, π, h1, h2, h3⟩ := exists_covers_fermionEnd hF hσ r h b p
  exact (((h1.smul (Sum.elim β t p)).add (h2.smul (star (Sum.elim β t p)))).extendL2_cut_sector
    (matterAlg_basis hF.string_apply) h3 hb ψ).symm

end Fermions

/-- The restriction to a set of configurations preserves the sector. -/
theorem cut_mem_paritySector {σ : Vertex L → ℂ} {q : Vertex L → m → ℂ}
    {ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} (hψ : ψ ∈ paritySector κ (squareLinks L) σ q)
    (S : Set (Link L ⊕ Vertex L → κ × m)) : cut S ψ ∈ paritySector κ (squareLinks L) σ q :=
  fun k hk ↦ by
    by_cases h1 : k ∈ S
    · rw [cut_apply_of_mem h1, hψ k hk]
    · exact cut_apply_of_notMem h1 _

/-- **A gap on one parity sector is a gap on the invariant functions of a planar Hamiltonian.**
There is a height of the states of a link, given by `C₁ > 0`, with the following property. For all
bounds `0 < a₀ ≤ a₁`, `B`, `M₁` and every `ε` there are bounds `𝔅` of range six and a height `m₀` as
follows. Let `Ψ` be a ground state with a gap `Δ` on the physical states of a parity sector, as in
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_sector_gap`, and let `r'` be any order of the
vertices. The vector `Ω = W J Ψ`, after a change of the order from `r` to `r'`, is a physical state
of the theory of `G × ℤ₂` and has the gap `Δ` on the functions invariant under a planar symmetry of
a planar Hamiltonian with the bounds `𝔅`, and the height of every site of `Ω` is larger than `m₀`
with probability at most `1/4`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_planar_of_sector_gap {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m] [DecidableEq κ] [DecidableEq m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (hsign : HasSign D) (bm : Module.Basis m ℂ Mm) (μ₀ : m) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ IsUnitaryLink b (fun k ↦ casimirHeight C₁ (ev k)) (linkU D) (linkUrev D) ∧
      ∀ {a₀ a₁ B M₁ : ℝ}, 0 < a₀ → a₀ ≤ a₁ → 0 ≤ B → ∀ ε : ℝ, ∃ (𝔅 : PlanarBounds) (m₀ : ℕ),
      𝔅.R = 6 ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {q : Vertex L → m → ℂ} {σ : Vertex L → ℂ} {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
      {E₀ Δ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      ∀ (hF : IsFermionMatter bm matter τ q) (hσ : ∀ v, σ v * σ v = 1) (r r' : Vertex L ↪ ℕ),
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀ ⊓
          paritySector κ (squareLinks L) σ q) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
        Ψ E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      let Ω := orderSignL2 (signBasis hsign b) bm (squareLinks L) (signMatter hF.string hσ) (1, -1)
        r'
        (reorderL2 (signBasis hsign b) bm (squareLinks L) (signMatter hF.string hσ) τ r r'
          (signIsometry κ (squareLinks L) σ q Ψ))
      ∃ (Tm : (Corner L ⊕ Link L) ⊕ Vertex L → ConfigL2 (Link L ⊕ Vertex L) ((κ × Bool) × m) →L[ℂ]
          ConfigL2 (Link L ⊕ Vertex L) ((κ × Bool) × m))
        (S : (Corner L ⊕ Link L) ⊕ Vertex L → Finset (Link L ⊕ Vertex L))
        (u : Link L ⊕ Vertex L → (κ × Bool) × m → ℝ)
        (𝒰 : (Vertex L ⊕ (Link L ⊕ Vertex L)) ⊕ Corner L →
          Set (Link L ⊕ Vertex L → Matrix ((κ × Bool) × m) ((κ × Bool) × m) ℂ))
        (Sg : (Vertex L ⊕ (Link L ⊕ Vertex L)) ⊕ Corner L → Finset (Link L ⊕ Vertex L)),
        IsPlanarHamiltonian 𝔅 sitePos Tm S (fun x ↦ casimirHeight C₁ (ev x.1.1)) u
            ((o, false), μ₀) ∧
          (∀ p, HasSiteProducts (S p) (Tm p) (max B M₁)
            (2 * max (loopProducts (Fintype.card n)) 1)) ∧
          IsPlanarSymmetry 𝔅 sitePos Tm (fun x ↦ casimirHeight C₁ (ev x.1.1)) u 𝒰 Sg ∧
          IsGappedGroundStateOn (invariantSubspace (fun x ↦ casimirHeight C₁ (ev x.1.1)) 𝒰)
            (fun k ↦ ∑ s, u s (k s)) (∑ p, Tm p) Ω E₀ Δ ∧
          (∀ s, ‖cut {k : Link L ⊕ Vertex L → (κ × Bool) × m |
            m₀ < casimirHeight C₁ (ev (k s).1.1)} Ω‖ ^ 2 ≤ 1 / 4) ∧
          Ω ∈ physicalSubspace (signBasis hsign b) bm (squareLinks L) (signMatter hF.string hσ)
            (o, false) μ₀ := by
  classical
  have _ := Fintype.ofFinite m
  have _ : Nonempty m := ⟨μ₀⟩
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  refine ⟨C₁, hC₁, hf, fun {a₀ a₁ B M₁} ha₀ ha₁ hB ε ↦ ?_⟩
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
  set 𝔅 := matterBounds 3 (max (Fintype.card n) 1) (Fintype.card m) (2 * 4 * 4 + 2 * 4 + 1) 6 hC₁
    ha₀ ha₁ hB' (M₁ := 0) le_rfl (2 * Z) with h𝔅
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
  refine ⟨𝔅, casimirHeight C₁ ε, rfl,
    fun {L matter a β t M τ q σ Ψ E₀ Δ} h₀ hF hσ r r' hΨ hε ↦ ?_⟩
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hF' := isFermionic_enlarged hF hσ
  have h₀' := h₀.enlarge hF hσ
  have hM' := h₀'.unitary
  set matter' := signMatter hF.string hσ with hmatter'
  -- the enlarged theory
  have h1 := isGappedGroundStateOn_signIsometry (h := hsign) hF.string hσ hF.string_apply
    hF.isAdjoint_string (star_eq_of_sign hσ) hl hr hF.unitary hq2 isFilledBy_squareLinks
    (d' := latticeEnergy (fun x : κ × Bool ↦ ev x.1) a M) (fun ε k ↦ rfl)
    (sum_couplingTerm_signIsometry (h := hsign) hF hσ hf r) hΨ
  -- the theory without strings
  have h2 := isGappedGroundStateOn_squareFlat hF' hl hr r r' hf hM' hF.string_apply h1
  set Φ := signIsometry κ (squareLinks L) σ q Ψ with hΦ
  set Φ' := reorderL2 (signBasis hsign b) bm (squareLinks L) matter' τ r r' Φ with hΦ'
  -- the planar Hamiltonian and its symmetry
  have hX₀ := (isPlacedLattice_squareLinks (L := L)).isGaugeCloseTerms_dress hF' hf'
    hPz hl' hr' hM' r' (o, false) μ₀
  have hX := hX₀.toIsCloseTerms.add_mass (b := signBasis hsign b) (bm := bm) M₁ M
  have hP := isPlanarHamiltonian_of_isCloseTerms
    (isPlacedLattice_squareLinks (L := L)).toIsPlacement.card_pos_le
    (ev := fun x : κ × Bool ↦ ev x.1) (o := (o, false)) (μ₀ := μ₀)
    (w := electricWeight a a₀) (r := fun _ _ ↦ 0) (by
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
  have h3 := h₀'.isGappedGroundStateOn (ev := fun x : κ × Bool ↦ ev x.1)
    (o := (o, false)) (μ₀ := μ₀) hb.ev_vacuum inf_le_left h2
  rw [← hK] at h3
  -- the heights
  have hmon : ∀ {x : ℝ}, casimirHeight C₁ ε < casimirHeight C₁ x → ε < x := fun {x} hx ↦ by
    by_contra h0
    refine hx.not_ge (Nat.ceil_mono (Real.sqrt_le_sqrt ?_))
    exact div_le_div_of_nonneg_right (not_lt.1 h0) hC₁.le
  have hcut : ∀ s : Link L ⊕ Vertex L, ‖cut {k : Link L ⊕ Vertex L → (κ × Bool) × m |
      casimirHeight C₁ ε < casimirHeight C₁ (ev (k s).1.1)}
        (orderSignL2 (signBasis hsign b) bm (squareLinks L) matter' (1, -1) r' Φ')‖ ^ 2 ≤
          1 / 4 := by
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
            (orderSignL2 (signBasis hsign b) bm (squareLinks L) matter' (1, -1) r' Φ') = 0 := by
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
  exact ⟨_, _, _, _, _, hP,
    fun p ↦ ((hX.isSiteTerm p).hasSiteProducts _).mono subset_rfl (h₀'.norm_coupling_le p) le_rfl,
    hfam.isPlanarSymmetry hP, h3, hcut, h2.mem.1⟩

/-- **The area law for fermions coupled to a compact gauge group without a parity element, from a
gap on the gauge-invariant states of one parity sector.** Let the sign be a representative function
of `G × ℤ₂` (`LGT.RepFunctions.HasSign`), as for `SU(N)` with odd `N`, and let `b` be an orthonormal
basis of eigenvectors of the electric energy of a link. For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`,
every gap `Δ > 0` and every `ε` there is `C ≥ 0` with the following property. Let `L` be any size,
let the couplings and the matter satisfy the bounds
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`),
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
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      (∀ v, σ v * σ v = 1) → ∀ r : Vertex L ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀ ⊓
          paritySector κ (squareLinks L) σ q) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
        Ψ E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
        fermionEntropy (squareLinks L) q r Ψ (vertexSet A) ≤ ENNReal.ofReal
          (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  classical
  obtain ⟨C₁, hC₁, -, H₁⟩ := hb.exists_planar_of_sector_gap hT hTh hsign bm μ₀
  obtain ⟨𝔅, m₀, -, H₁⟩ := H₁ (M₁ := M₁) ha₀ ha₁ hB ε
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le_of_height_le 𝔅 (max B M₁)
    (2 * max (loopProducts (Fintype.card n)) 1) hΔ m₀
  have hl' := isAdjoint_leftHom_signBasis hsign fun g ↦ (hb.isAdjoint_translations g).1
  have hs : ∀ k : κ × Bool, leftHom (z2Rep D) (1, -1) (signBasis hsign b k) =
      (if k.2 then (-1 : ℂ) else 1) • signBasis hsign b k :=
    fun k ↦ leftHom_signBasis hsign b k.1 k.2
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + Real.log 2, by positivity,
    fun {L matter a β t M τ q σ Ψ E₀} h₀ hF hσ r hΨ hε A ↦ ?_⟩
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hF' := isFermionic_enlarged hF hσ
  -- the order in which `A` comes first
  set r' := firstRank r (vertexSet A) with hr₁
  obtain ⟨Tm, S, u, 𝒰, Sg, hP, hprod, hU', h3, hcut, -⟩ := H₁ h₀ hF hσ r r' hΨ hε
  have hA := H (preconnected_rectangularDomain (L + 1)) hP hprod hU' h3 hcut A
  set matter' := signMatter hF.string hσ with hmatter'
  set Φ := signIsometry κ (squareLinks L) σ q Ψ with hΦ
  set Φ' := reorderL2 (signBasis hsign b) bm (squareLinks L) matter' τ r r' Φ with hΦ'
  -- the sign of the strings costs `log 2` for every link of the boundary
  let _ := rankOrder r'
  have h4 : signL2 (signBasis hsign b) bm (squareLinks L) matter' (1, -1)
      (orderSignL2 (signBasis hsign b) bm (squareLinks L) matter' (1, -1) r' Φ') = Φ' :=
    signL2_signL2 hF'.mul_self hs hl' Φ'
  have hA1 := configEntropy_signL2_le (bm := bm) (Λ := squareLinks L) (matter := matter')
    hF'.mul_self hs hl' (firstRank_lt r (vertexSet A)) (S := sitesOver sitePos A)
    (fun e ↦ by rw [mem_sitesOver, mem_vertexSet]; rfl) h3.norm_eq_one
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

/-! ### The sector of a ground state with a gap on all gauge-invariant states -/

/-- A gauge transformation preserves the restriction to the configurations with bounded electric
energies of the links. -/
theorem cut_mem_physicalSubspace {matter : Vertex L → Matter D (Module.End ℂ Mm)} {ev : κ → ℝ}
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v))
    (hev : ∀ g g' k l, b.repr ((leftHom D g * rightHom D g') (b l)) k ≠ 0 → ev k = ev l)
    {o : κ} {μ₀ : m} (x : ℝ) {ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm (squareLinks L) matter o μ₀) :
    cut {k : Link L ⊕ Vertex L → κ × m | ∀ s, ev (k s).1 ≤ x} ψ ∈
      physicalSubspace b bm (squareLinks L) matter o μ₀ := by
  refine ⟨fun g ↦ ?_, fun k s hk ↦ ?_⟩
  · rw [← cut_gaugeL2_of_translate hl hr hM hev g (fun k k' h ↦ forall_congr' fun s ↦ by rw [h s]),
      hψ.1 g]
  · by_cases h1 : k ∈ {k : Link L ⊕ Vertex L → κ × m | ∀ s, ev (k s).1 ≤ x}
    · rw [cut_apply_of_mem h1, hψ.2 k s hk]
    · exact cut_apply_of_notMem h1 _

/-- **A ground state with a gap on all gauge-invariant states has a definite parity**: it lies in
one parity sector. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_mem_paritySector [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hsign : HasSign D) {μ₀ : m}
    {matter : Vertex L → Matter D (Module.End ℂ Mm)} {τ : Vertex L → Module.End ℂ Mm}
    {q : Vertex L → m → ℂ} (hF : IsFermionMatter bm matter τ q) {β : Corner L → ℂ} {t : Link L → ℂ}
    (r : Vertex L ↪ ℕ) {d : (Link L ⊕ Vertex L → κ × m) → ℝ}
    {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    (hΨ : IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀) d
      (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
      Ψ E₀ Δ) :
    ∃ σ : Vertex L → ℂ, (∀ v, σ v * σ v = 1) ∧ Ψ ∈ paritySector κ (squareLinks L) σ q := by
  classical
  have _ := Fintype.ofFinite m
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hev := eq_of_translate_ne_zero hT hb.casimir_eq
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  -- a configuration on which `Ψ` does not vanish gives the signs
  obtain ⟨k₀, hk₀⟩ : ∃ k, Ψ k ≠ 0 := by
    by_contra h0
    push Not at h0
    have h1 : Ψ = 0 := lp.ext (funext h0)
    have h2 := hΨ.norm_eq_one
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  set σ : Vertex L → ℂ := fun v ↦ q v (k₀ (.inr v)).2 with hσdef
  have hσ : ∀ v, σ v * σ v = 1 := fun v ↦ hq2 v _
  refine ⟨σ, hσ, fun k hk ↦ ?_⟩
  -- the finite sets of the configurations with bounded electric energy
  let F : ℕ → Finset (Link L ⊕ Vertex L → κ × m) := fun j ↦
    Fintype.piFinset fun _ ↦ (hb.finite j).toFinset ×ˢ Finset.univ
  have hFmem : ∀ j k, k ∈ F j ↔ ∀ s, ev (k s).1 ≤ j := fun j k ↦ by
    simp [F, Fintype.mem_piFinset]
  have hFset : ∀ j, (F j : Set (Link L ⊕ Vertex L → κ × m)) = {k | ∀ s, ev (k s).1 ≤ j} :=
    fun j ↦ Set.ext fun k ↦ hFmem j k
  refine hΨ.eq_zero_of_notMem hΔ (S := {k | ∃ ε, IsCompatible (squareLinks L) σ q ε k})
    (F := F) (cut_sum_couplingTerm hF hσ hf r hsign) (fun ψ hψ ↦ ⟨fun g ↦ ?_, fun k' s hk' ↦ ?_⟩)
    (fun j j' hj k' hk' ↦ ?_) (fun k' ↦ ?_) (fun j ψ hψ ↦ ?_) (x₀ := k₀) ⟨fun _ ↦ false, fun v ↦ ?_⟩
    hk₀ (not_exists.2 hk)
  · have h1 := (covers_gauge (h := hsign) (b := b) (bm := bm) (Λ := squareLinks L) hF.string hσ
      g).extendL2_cut_sector (Λ := squareLinks L) (σ := σ) (matterAlg_basis hF.string_apply)
        vertexSign_zero
        (isL2Bounded_gauge hl hr hF.unitary g) ψ
    exact h1.trans (congrArg _ (hψ.1 g))
  · by_cases h1 : k' ∈ {k | ∃ ε, IsCompatible (squareLinks L) σ q ε k}
    · rw [cut_apply_of_mem h1, hψ.2 k' s hk']
    · exact cut_apply_of_notMem h1 _
  · rw [hFmem] at hk' ⊢
    exact fun s ↦ (hk' s).trans (by exact_mod_cast hj)
  · obtain ⟨j, hj⟩ := exists_nat_ge (∑ s, |ev (k' s).1|)
    exact ⟨j, (hFmem j k').2 fun s ↦ (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun s ↦ |ev (k' s).1|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)).trans hj)⟩
  · rw [hFset]
    exact cut_mem_physicalSubspace hl hr hF.unitary hev _ hψ
  · rw [vertexSign_zero]
    exact (hσ v).symm

/-- **The area law for fermions coupled to a compact gauge group without a parity element, from a
gap on the gauge-invariant states.** This is
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_sector_gap` for a ground state with a gap on
all physical states, of either parity of the number of the fermions. Such a ground state lies in one
parity sector (`LGT.YangMills.IsLinkBasis.exists_mem_paritySector`). -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_physical_gap_of_hasSign
    {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
    {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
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
      {q : Vertex L → m → ℂ} {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      ∀ r : Vertex L ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
        Ψ E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
        fermionEntropy (squareLinks L) q r Ψ (vertexSet A) ≤ ENNReal.ofReal
          (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_sector_gap hT hTh hsign bm μ₀ (M₁ := M₁)
    ha₀ ha₁ hB hΔ ε
  refine ⟨C, hC, fun {L matter a β t M τ q Ψ E₀} h₀ hF r hΨ hε A ↦ ?_⟩
  obtain ⟨σ, hσ, hmem⟩ := hb.exists_mem_paritySector hT hsign hF r hΔ hΨ
  exact H h₀ hF hσ r (isGappedGroundStateOn_inf hΨ hmem) hε A

end MatterSites

end YangMills

end LGT

end
