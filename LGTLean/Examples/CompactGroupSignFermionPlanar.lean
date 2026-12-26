/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupSignFermions
import LGTLean.Examples.SquareFilled
import LGTLean.Models.YangMills.FermionTerms

/-!
# The planar Hamiltonian of fermions coupled to a compact gauge group without a parity element

Let `Ψ` be a gauge-invariant ground state of fermions on the square, in one parity sector
(`LGT.YangMills.MatterSites.paritySector`), with a gap on the gauge-invariant states of this sector.
Let `(g, s) ↦ s` be a representative function of `G × ℤ₂` for the representation `s D(g)`
(`LGT.RepFunctions.HasSign`), as for `SU(N)` with odd `N`. **Then `Ψ` with an auxiliary `ℤ₂` gauge
field on the links and without strings is a ground state of a planar Hamiltonian, with the same gap
on the functions that a planar symmetry fixes**
(`LGT.YangMills.IsLinkBasis.exists_planar_of_sector_gap`). The fermionic projected entangled pair
states of `LGTLean/Examples/CompactGroupSignFermionPEPS.lean` follow from this.

The area law holds without a condition on the group and on every lattice that is placed in the
plane, with a field on the edges of the plane
(`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph_of_parity`). Here the field is
on the links, since a link is a physical index of a vertex of the tensor network.

**Which parity.** Every link of the lattice has two ends, so the hopping terms conserve the number
of the fermions modulo two on every connected component of the lattice, and the sector fixes these
numbers. On the square lattice used here they are the parity of the vertices that have links and
that of the last corner, which has none.

*Proof.* `Ψ` is mapped to the state `J Ψ` of the theory of `G × ℤ₂`, on the gauge-invariant states
of which without flux it has the same gap
(`LGT.YangMills.MatterSites.isGappedGroundStateOn_signIsometry`). There `(1, -1)` acts as the parity
of the fermions, and the sign `W` removes the strings. It maps the condition that the flux through a
plaquette vanishes to one on a product of unitary operators of single links near the plaquette
(`LGT.YangMills.MatterSites.hasUnitaryFactors_dressedFlux`), so the conditions on the states are a
local symmetry of a planar Hamiltonian. The electric energy has no gap above the state `o` for the
enlarged link, whose qubit has no energy; this is not needed.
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
follows. Let `Ψ` be a ground state with a gap `Δ` on the physical states of a parity sector, with
`P(ev(k_e) > ε) ≤ 1/4` for every link `e`, and let `r'` be any order of the vertices. The vector
`Ω = W J Ψ`, after a change of the order from `r` to `r'`, is a physical state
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

end MatterSites

end YangMills

end LGT

end
