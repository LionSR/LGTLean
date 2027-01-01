/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AddedInteraction
import LGTLean.Examples.FermionLatticePlanar
import LGTLean.Examples.PlacedFermionGap
import LGTLean.Models.YangMills.EvenReordering
import LGTLean.Models.YangMills.FermionParity
import LGTLean.Models.YangMills.FermionTranslation
import LGTLean.Reduction.AddedTerms

/-!
# The area law with fermions for a Hamiltonian with additional local terms

`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_of_isPlaneGraph`: let a lattice gauge theory
of a compact matrix group with canonical fermions, of any mass and at any coupling, be placed in a
region of the plane whose graph has plaquettes that fill every closed set of edges
(`LGT.YangMills.MatterLattice.IsPlaneGraph`), and let `H` be its Hamiltonian. Let `h_i` be finitely
many self-adjoint, gauge-invariant, even operators of bounded norm, each on a set of links and
vertices of bounded size and diameter and equal to a constant on the states in which a link of the
set has a large electric energy, with a bounded number of them at a
site (`LGT.YangMills.MatterLattice.IsAddedInteraction`). Let `Ψ` be a
gauge-invariant ground state of `H + Σ_i h_i` with a gap `Δ > 0` on the gauge-invariant states, and
let the electric energy of every link be larger than `ε` with probability at most `1/4`. Then the
entropy of the fermions and the links in a set `A` of positions is at most `C |∂A|`, and `C` depends
on the bounds only.

The gap is needed only on the gauge-invariant states with the parity of the number of the fermions
of `Ψ` (`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_of_isPlaneGraph_of_parity`), which
is definite (`LGT.YangMills.IsLinkBasis.exists_mem_fermionParity_add`).

The terms `h_i` need not be Wilson loops or hopping terms, and there is no condition on the group.
**The gap and the bound of the electric energy are hypotheses.** A region with a hole is not
covered, since a closed path around the hole is not a sum of plaquettes.

*Proof.* An auxiliary `ℤ₂` field on the edges **of the plane**, not on the links of the lattice,
absorbs the strings of the fermions. The states without strings are defined by local conditions,
also if the lattice is a folded torus with closed paths that are not contractible. A term `h_i` is
the sum of its parts for the even sets of vertices whose parities it changes; the string of a part
runs along paths of edges near the term. The scale of the heights of the electric energies is chosen
such that the terms `h_i` act between states of height zero.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PositionParity
  LGT.ProductVacuum
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites GaugeSystem

/-- The norms of the terms with their strings. -/
theorem isL2Bounded_fullTerm {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    {V E Pq : Type*} [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
    {pl : Pq → Σ x : V, Λ.Path x x} {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
    {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
    {f : κ → ℕ} (hF : IsFermionMatter bm matter τ q) (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (M : V → m → ℝ) (M₁ : ℝ) (p : (Pq ⊕ E) ⊕ V) :
    IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m))
        (fullTerm b bm Λ pl matter τ M M₁ p) (max (Fintype.card n : ℝ) 1) ∧
      IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m))
        (fullTermAdjoint b bm Λ pl matter τ M M₁ p) (max (Fintype.card n : ℝ) 1) := by
  classical
  have hS := hF.isUnitary (Λ := Λ) hf
  rcases p with (p | e) | v
  · exact ⟨(hS.isL2Bounded_wilsonLoop _).mono (le_max_left _ _),
      (hS.isL2Bounded_wilsonLoop _).mono (le_max_left _ _)⟩
  · exact ⟨(hS.isL2Bounded_fermionHopping _).mono (le_max_left _ _),
      (hS.isL2Bounded_fermionHopping _).mono (le_max_left _ _)⟩
  · have h2 := isSiteTerm_massUnitary (b := b) (bm := bm) (E := E)
      (fun _ ↦ 0) M₁ M v
    exact ⟨h2.isL2Bounded.mono (le_max_right _ _),
      h2.isL2Bounded_adjoint.mono (le_max_right _ _)⟩

/-- **The ground state for the Hamiltonian with idle factors and an additional operator.** The mass
is a part of the bounded terms, as in
`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter.isGappedGroundStateOn`. -/
theorem IsBoundedLatticeMatter.isGappedGroundStateOn_add {G : Type*} [Group G] {n : Type*}
    [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] {V E Pq : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] [Fintype Pq] {Λ : Lattice V E} {b : Module.Basis κ ℂ (Space D)}
    {bm : Module.Basis m ℂ Mm} {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
    {t : E → ℂ} {M : V → m → ℝ} {a₀ a₁ B M₁ : ℝ} {ev : κ → ℝ} {o : κ} {μ₀ : m}
    {X X' : Pq ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hev0 : ev o = 0) {K : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × m))}
    (hK : K ≤ physicalSubspace b bm Λ matter o μ₀) {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}
    (A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))
    (hΩ : IsGappedGroundStateOn K (latticeEnergy ev a M)
      (∑ p, couplingTerm X X' β t p + A) Ω E₀ Δ) :
    IsGappedGroundStateOn K
      (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0))
        (∑ p, allTerm b bm β t M M₁ X X' p + A) Ω E₀ Δ := by
  rw [sum_allTerm, add_right_comm]
  refine hΩ.of_diagonal (g := fun k ↦ ∑ v, M v (k (.inr v)).2) (fun ψ k ↦ ?_) fun ψ hψ k hk ↦ ?_
  · rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ hermitianTerm_massUnitary_apply h.mass_le v ψ k
  · rw [Fintype.sum_sum_type, latticeEnergy]
    have h1 : ∑ v, (electricWeight a a₀ (.inr v) * ev (k (.inr v)).1 + 0) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        rw [fst_eq_of_mem_physicalSubspace (hK hψ) hk v, hev0, mul_zero, add_zero]
    rw [h1]
    simp [electricWeight]

/-- **The sum of the parts of the additional terms.** -/
theorem sum_hermitianTerm_parts {κ m V E I : Type*} [LinearOrder V] [DecidableEq E] [Fintype V]
    [Fintype E] [Fintype I] {q : V → m → ℂ} {μ₀ : m}
    {h : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} {S : I → Finset (E ⊕ V)}
    {J : ℝ} (hJ : 0 < J)
    (hS : ∀ i, h i ∈ fermionRegion (vertexParity (E := E) (κ := κ) q μ₀) vertexRel (S i))
    {X : (Σ i, ↥(evenSets (S i))) → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    (hX : ∀ p, IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) (X p) 1)
    (hXe : ∀ p, extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (X p) =
      parityPart (vertexParity (E := E) (κ := κ) q μ₀) (S p.1) p.2 (((J⁻¹ : ℝ) : ℂ) • h p.1)) :
    ∑ p, hermitianTerm ((J / 2 : ℝ) : ℂ) (X p) (X p) = ∑ i, h i := by
  have h1 : ∀ p, hermitianTerm ((J / 2 : ℝ) : ℂ) (X p) (X p) = (J : ℂ) •
      parityPart (vertexParity (E := E) (κ := κ) q μ₀) (S p.1) p.2 (((J⁻¹ : ℝ) : ℂ) • h p.1) :=
    fun p ↦ by
    have h2 : ((J / 2 : ℝ) : ℂ) • X p + star ((J / 2 : ℝ) : ℂ) • X p = (J : ℂ) • X p := by
      rw [show star ((J / 2 : ℝ) : ℂ) = ((J / 2 : ℝ) : ℂ) from Complex.conj_ofReal _, ← add_smul]
      congr 1
      push_cast
      ring
    rw [hermitianTerm, h2, extendL2_smul (hX p), hXe]
  rw [Finset.sum_congr rfl fun p _ ↦ h1 p, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.smul_sum, sum_parityPart_evenSets (Subalgebra.smul_mem _ (hS i) _), smul_smul,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hJ.ne', Complex.ofReal_one, one_smul]

/-- **The entropy bound for an order of the vertices by their positions**, with the positions in the
region first, from a gap on the physical states in one sector of the parities of the positions
(`LGT.PositionParity.sector`), for a Hamiltonian with additional terms. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_configEntropy_le_add_sorted_of_sector
    {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d d' : ℕ)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε J ε₁ : ℝ)
    (N n₁ R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq P F Q I : Type} [LinearOrder V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] [LinearOrder P] [Fintype P] [Fintype F]
      [DecidableEq F] [Fintype Q] [Fintype I] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {Λ' : Finset (ℤ × ℤ)} {φ : P ≃ ↥Λ'} {pos : E ⊕ V → P} {Γ : Lattice P F}
      {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {σ : P → ℂ} {hh : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
      {S : I → Finset (E ⊕ V)} {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl (φ ∘ pos) b₀ d →
      IsPlaneGraph φ Γ plaq ctr d' → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      IsFermionMatter bm matter τ q → (∀ v w, pos (.inr v) < pos (.inr w) → v < w) →
      (∀ x, σ x * σ x = 1) →
      IsCutInteraction b bm Λ matter o μ₀ ev (fermionNet (isOddOrder_vertexParity (E := E) (κ := κ)
        q μ₀)) (φ ∘ pos) hh S J ε₁ N n₁ R →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀ ⊓
          PositionParity.sector Γ (positionParity κ σ pos q)) (latticeEnergy ev a M)
        (∑ p, couplingTerm
          (Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2)
            fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.forward e (.nil _)))
          (Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2.reverse)
            fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.backward e (.nil _))) β t p +
          ∑ i, hh i)
        Ψ E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ (A : Finset ↥Λ') (A' : Finset P), (∀ x, x ∈ A' ↔ φ x ∈ A) →
        (∀ x ∈ A', ∀ y ∉ A', x < y) → configEntropy Ψ (sitesOver (φ ∘ pos) A) ≤
          ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ') A).card) := by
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
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hevt := eq_of_translate_ne_zero hT hb.casimir_eq
  -- the scale of the heights, and the states on which the additional terms act
  set M₀ := casimirHeight C₁ ε₁ with hM₀
  set K : Finset (κ × m) := (hb.finite ε₁).toFinset ×ˢ Finset.univ with hK
  have hKmem : ∀ l : κ × m, ev l.1 ≤ ε₁ → l ∈ K := fun l hl ↦
    Finset.mem_product.2 ⟨(hb.finite ε₁).mem_toFinset.2 hl, Finset.mem_univ _⟩
  have hKf : ∀ l ∈ K, casimirHeight C₁ (ev l.1) / (M₀ + 1) = 0 := fun l hl ↦ by
    have h1 : ev l.1 ≤ ε₁ := (hb.finite ε₁).mem_toFinset.1 (Finset.mem_product.1 hl).1
    exact Nat.div_eq_of_lt (Nat.lt_succ_of_le
      (Nat.ceil_mono (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h1 hC₁.le))))
  set J' := max J 1 with hJ'
  have hJ0 : 0 < J' := lt_max_of_lt_right one_pos
  set 𝔅₀ := matterBounds (b₀ + d') (max (Fintype.card n) 1) (2 * Fintype.card m)
    (32 * (b₀ * d + 3 * b₀ + 2 * d' + 1)) 6 hC₁ ha₀ ha₁ hB' (M₁ := 0) le_rfl Z with h𝔅₀
  set 𝔅 := (𝔅₀.coarsen M₀).addTerms (2 * 1 * (J' / 2))
    (2 * (R + 2 + 1) ^ 2 * (b₀ * n₁) * 2 ^ N) (2 * (R + 2) + R) with h𝔅
  have h𝔅R : 6 ≤ 𝔅.R := le_max_left _ _
  have h𝔅n : 32 * (b₀ * d + 3 * b₀ + 2 * d' + 1) ≤ 𝔅.n := Nat.le_add_right _ _
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le_of_height_le 𝔅 (max (max B M₁) (J' / 2))
    (max (2 * max (loopProducts (Fintype.card n)) 1) (2 * (K.card + 1) ^ (2 * N))) hΔ
    (casimirHeight C₁ ε)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + 2 * d' * Real.log 2, by positivity, ?_⟩
  intro V E Pq P F Q I _ _ _ _ _ _ _ _ _ _ _ _ Λ pl Λ' φ pos Γ plaq ctr matter a β t M τ q σ hh S
    Ψ E₀ hconn hΛ hΓ h hF hpos hσ hH₀ hΨ hε A A' hA' hfirst
  have hH : IsCutInteraction b bm Λ matter o μ₀ ev (fermionNet (isOddOrder_vertexParity (E := E)
      (κ := κ) q μ₀)) (φ ∘ pos) hh S J' ε₁ N n₁ R :=
    { hH₀ with norm_le := fun i ↦ (hH₀.norm_le i).trans (le_max_left _ _) }
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hqs : ∀ s x, siteSign E κ q s x * siteSign E κ q s x = 1 := by
    rintro (e | v) x
    exacts [one_mul 1, hq2 v _]
  have hsec := hΨ.mem.2
  -- the norms of the terms
  have hXb₀ := isL2Bounded_fullTerm (Λ := Λ) (pl := pl) hF hf M M₁
  -- the dressed terms
  have hterm := fun p ↦
    exists_dressedTerm (b := b) (pl := pl) hF hΛ hΓ h hσ hf o μ₀ p
  have hsym := shiftsParity_symmetryFamily (b := b) (Λ := Λ) (Γ := Γ) (pos := pos) hF hσ hl hr o μ₀
  choose Y₀ Y₀' hY₀ hYs₀ hYc₀ using hterm
  -- the dressed parts of the additional terms
  have hpart := fun p : Σ i, ↥(evenSets (S i)) ↦
    hH.exists_dressedPart hJ0 hF hl hr hΓ hconn hpos hσ hKmem hKf p.1 p.2
  choose X₁ Y₁ Y₁' A₁ R₁ Z₁ hX₁ hXb₁ hY₁ hYs₁ hR₁ hA₁ hYc₁ using hpart
  -- both kinds of terms together
  let z := Sum.elim (Sum.elim (Sum.elim β t) (fun _ : V ↦ ((M₁ / 2 : ℝ) : ℂ)))
    fun _ : Σ i, ↥(evenSets (S i)) ↦ ((J' / 2 : ℝ) : ℂ)
  let X := Sum.elim (fullTerm b bm Λ pl matter τ M M₁) X₁
  let X' := Sum.elim (fullTermAdjoint b bm Λ pl matter τ M M₁) X₁
  let Y := Sum.elim Y₀ Y₁
  let Y' := Sum.elim Y₀' Y₁'
  let R₂ := Sum.elim (termFlips (Pq := Pq) Γ Λ pos) R₁
  let Z₂ := Sum.elim (fun p : (Pq ⊕ E) ⊕ V ↦ (termFlips Γ Λ pos p).biUnion Γ.dressing) Z₁
  let A₂ := Sum.elim (dressedVertexSites Λ pl pos) A₁
  have hXb : ∀ p, IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) (X p) (max (Fintype.card n : ℝ) 1) ∧
      IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) (X' p) (max (Fintype.card n : ℝ) 1) := by
    rintro (p | p)
    exacts [hXb₀ p, ⟨(hXb₁ p).mono (le_max_right _ _), (hXb₁ p).mono (le_max_right _ _)⟩]
  have hY : ∀ p, IsDressed Γ (positionParity κ σ pos q) (R₂ p) (Z₂ p) (X p) (X' p) (Y p)
      (Y' p) := by
    rintro (p | p)
    exacts [hY₀ p, hY₁ p]
  have hYs : ∀ p, IsSiteTerm (fun x : κ × m ↦ casimirHeight C₁ (ev x.1) / (M₀ + 1)) (A₂ p) (Y p)
      (Y' p) ((max (Fintype.card n) 1 : ℕ) : ℝ)
      (max (max (loopProducts (Fintype.card n)) 1) ((K.card + 1) ^ (2 * N))) := by
    rintro (p | p)
    exacts [((hYs₀ p).coarsen M₀).mono le_rfl (le_max_left _ _),
      (hYs₁ p).mono (by exact_mod_cast le_max_right _ _) (le_max_right _ _)]
  -- the ground state for the Hamiltonian with idle factors
  have h1 : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀ ⊓
        PositionParity.sector Γ (positionParity κ σ pos q))
      (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0))
      (∑ p, hermitianTerm (z p) (X p) (X' p)) Ψ E₀ Δ := by
    rw [Fintype.sum_sum_type]
    have h0 := h.isGappedGroundStateOn_add hb.ev_vacuum inf_le_left _ hΨ
    rw [← sum_hermitianTerm_parts hJ0 hH.mem hXb₁ hX₁] at h0
    exact h0
  -- the dressed Hamiltonian
  have h2 := isGappedGroundStateOn_enlarged (a₀ := a₀) hF hσ hl hr hΓ.filled hY hYs hXb hb.ev_vacuum
    h1 h.unitary
  set Φ := dress Γ (lift Γ (positionParity κ σ pos q) (o, μ₀) Ψ) with hΦ
  have hdist := edist_dressedSites_le (Λ := Λ) (pl := pl) hΛ hΓ hpos
  have hSd₀ := fun p ↦ isSiteTerm_dressedEnd (F := F) (R := termFlips Γ Λ pos p)
    (Z := (termFlips Γ Λ pos p).biUnion Γ.dressing) (hYs₀ p)
  have hSd₁ := fun p ↦ isSiteTerm_dressedEnd (F := F) (R := R₁ p) (Z := Z₁ p) (hYs₁ p)
  have hP₀ := isPlanarHamiltonian_enlarged (ps := fieldPos φ pos Γ) (S := dressedSites Γ Λ pl pos)
    (μ₀ := μ₀) (d := 32 * (b₀ * d + 3 * b₀ + 2 * d' + 1)) (R := 6)
    (card_fieldPos_le hΛ.toIsPlacement hΓ) (fun e ↦ ⟨h.le_electric e, h.electric_le e⟩)
    h.norm_coupling_le hev hb.ev_vacuum hC₁ ha₀ ha₁ hB' hSd₀
    (fun y ↦ (card_filter_dressedSites_le hΛ hΓ hpos y).trans (by nlinarith))
    (fun p ↦ edist_le_of_centre (r := 2) (by norm_num) (hdist p)) hZ'
  have hcount := card_filter_part_le (ps := φ ∘ pos) (ps' := fieldPos φ pos Γ) hΛ.card_pos_le
    hH.card_le hH.card_filter_le hA₁
  have hP₁ := (hP₀.coarsen M₀).sumElim
    (isLocalInteraction_hermitianTerm hSd₁ (z := fun _ ↦ ((J' / 2 : ℝ) : ℂ)) (B := J' / 2)
      (fun p ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]) hcount)
    (R' := 2 * (R + 2) + R) fun p y hy y' hy' ↦ by
      obtain ⟨s, hs, h3⟩ := hA₁ p y hy
      obtain ⟨s', hs', h4⟩ := hA₁ p y' hy'
      rw [SimpleGraph.edist_comm] at h3
      refine SimpleGraph.edist_triangle.trans ((add_le_add (SimpleGraph.edist_triangle.trans
        (add_le_add h3 (hH.edist_le p.1 s hs s' hs'))) h4).trans ?_)
      exact_mod_cast (by omega : R + 2 + R + (R + 2) ≤ 2 * (R + 2) + R)
  have hP : IsPlanarHamiltonian 𝔅 (fieldPos φ pos Γ)
      (fun p ↦ hermitianTerm (z p) (liftEnd F (Y p) * edgeEnd (E ⊕ V) (κ × m) (R₂ p) (Z₂ p))
        (liftEnd F (Y' p) * edgeEndAdjoint (E ⊕ V) (κ × m) (R₂ p) (Z₂ p)))
      (Sum.elim (dressedSites Γ Λ pl pos) fun p ↦
        (A₁ p).map Function.Embedding.inl ∪ (R₁ p ∪ Z₁ p).map Function.Embedding.inr)
      (fun l : (κ × m) × Bool ↦ casimirHeight C₁ (ev l.1.1) / (M₀ + 1)) (fieldEnergy a a₀ ev)
      ((o, μ₀), false) := by
    convert hP₁ using 1
    funext p
    rcases p with p | p <;> rfl
  -- the family of the conditions
  have hsites : enlargedSites Γ pos plaq (symmetrySites Λ) = conditionSites Γ plaq Λ pos := rfl
  have h₀ := MatterSites.isUnitaryProductFamily_of_translate (Λ := Λ) (matter := matter) hl hr
    h.unitary hevt (𝔅 := 𝔅) (pos := φ ∘ pos) (Tm := (Empty.elim : Empty →
      ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)))
    (f := fun x : κ × m ↦ casimirHeight C₁ (ev x.1) / (M₀ + 1))
    (u := fun s x ↦ electricWeight a a₀ s * ev x.1 + 0) (fun x y hxy ↦ by simp only [hxy])
    (fun s x y hxy ↦ by simp only [hxy]) o μ₀ (fun g p ↦ p.elim) (fun s p ↦ p.elim)
    (fun w s hs s' hs' ↦ (hΛ.toIsPlacement.edist_symmetrySites_le w s hs s' hs').trans
      (by exact_mod_cast (by omega : 2 ≤ 𝔅.R)))
    fun s ↦ (card_symmetrySites_le s).trans (by omega)
  have hflip₀ : ∀ p : (Pq ⊕ E) ⊕ V, ∃ I, IsEdgeString Γ I (termFlips Γ Λ pos p)
      ((termFlips Γ Λ pos p).biUnion Γ.dressing) := by
    have h3 : ∃ I, IsEdgeString Γ I (∅ : Finset F) ((∅ : Finset F).biUnion Γ.dressing) :=
      ⟨∅, by rw [Finset.biUnion_empty]; exact isEdgeString_empty⟩
    rintro ((p | e) | v)
    · exact h3
    · rcases isEdgeOf_linkEdge hΛ.toIsPlacement hΓ e with ⟨h4, -⟩ | ⟨f, h4, -⟩
      · change ∃ I, IsEdgeString Γ I (linkEdge Γ Λ pos e) ((linkEdge Γ Λ pos e).biUnion Γ.dressing)
        rw [h4]
        exact h3
      · change ∃ I, IsEdgeString Γ I (linkEdge Γ Λ pos e) ((linkEdge Γ Λ pos e).biUnion Γ.dressing)
        rw [h4, Finset.singleton_biUnion]
        exact ⟨_, isEdgeString_singleton f⟩
    · exact h3
  have hfam := isUnitaryProductFamily_enlarged (Γ := Γ) (w := positionParity κ σ pos q)
    (o := (o, μ₀)) (pos := pos) (plaq := plaq) (D := 𝔅) (ps' := fieldPos φ pos Γ)
    (R := R₂) (Z := Z₂) (z := z) (uF := fun _ x ↦ a₀ * ev x.1 + 0) h₀ hYs
    (fun p ↦ ⟨(hY p).shifts_term, (hY p).shifts_term_adjoint⟩)
    (by rintro (p | p); exacts [hflip₀ p, hR₁ p])
    (by rintro i a' ha' (p | p); exacts [hYc₀ p i a' ha', hYc₁ p i a' ha'])
    (fun i a' ha' ↦ (hsym i a' ha').2) hΓ.exists_bit hΓ.exists_edge_at
    (fun i ↦ edist_le_of_centre (r := 3) (by omega) (edist_conditionSites_le hΛ hΓ i))
    fun y ↦ (card_filter_conditionSites_le hΛ hΓ y).trans
      (le_trans (by nlinarith [Nat.zero_le (b₀ * d)]) h𝔅n)
  have hKs := SetLike.ext fun ψ ↦ (hfam.mem_invariantSubspace_iff hP).trans
    (mem_dressedSubspace_iff_family (B := b.tensorProduct bm) (o := (o, μ₀)) (φ := ψ) hσ hqs
      (fun i a' ha' ↦ (hsym i a' ha').1) hΓ.exists_bit hΓ.exists_edge_at).symm
  have h3 := h2
  rw [show dressedSubspace Γ (positionParity κ σ pos q) (o, μ₀) plaq
      (fun i : Σ i, ↥(symmetryFamily b bm Λ matter o μ₀ i) ↦
        extendL2 (configBasisL2 ((E ⊕ V) ⊕ F) ((κ × m) × Bool)) (liftEnd F i.2.val.1)) = _
    from hKs.symm] at h3
  -- the heights
  have hnormJ : ∀ {ψ : ConfigL2 (E ⊕ V) (κ × m)},
      ψ ∈ PositionParity.sector Γ (positionParity κ σ pos q) →
        ‖lift Γ (positionParity κ σ pos q) (o, μ₀) ψ‖ = ‖ψ‖ := fun {ψ} hψ ↦ by
    have h4 := inner_lift (o := (o, μ₀)) hψ ψ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h4
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h4)
  have hmon : ∀ {x : ℝ}, casimirHeight C₁ ε < casimirHeight C₁ x → ε < x := fun {x} hx ↦ by
    by_contra h0
    refine hx.not_ge (Nat.ceil_mono (Real.sqrt_le_sqrt ?_))
    exact div_le_div_of_nonneg_right (not_lt.1 h0) hC₁.le
  have hzero : ¬casimirHeight C₁ ε < casimirHeight C₁ (ev o) := by
    rw [hb.ev_vacuum]
    simp [casimirHeight]
  have hcut₀ : ∀ y : (E ⊕ V) ⊕ F, ‖cut {K : (E ⊕ V) ⊕ F → (κ × m) × Bool |
      casimirHeight C₁ ε < casimirHeight C₁ (ev (K y).1.1)} Φ‖ ^ 2 ≤ 1 / 4 := by
    intro y
    rw [hΦ, cut_dress, norm_dress]
    rcases y with s | f
    · rw [cut_lift (A := {k : E ⊕ V → κ × m |
        casimirHeight C₁ ε < casimirHeight C₁ (ev (k s).1)}) (fun _ _ ↦ Iff.rfl),
        hnormJ (cut_mem_sector hsec _)]
      rcases s with e | v
      · exact (pow_le_pow_left₀ (norm_nonneg _)
          (norm_cut_le_of_subset (fun k hk ↦ hmon hk) Ψ) 2).trans (hε e)
      · have h4 : cut {k : E ⊕ V → κ × m |
            casimirHeight C₁ ε < casimirHeight C₁ (ev (k (.inr v)).1)} Ψ = 0 := by
          refine lp.ext (funext fun k ↦ ?_)
          by_cases hk : casimirHeight C₁ ε < casimirHeight C₁ (ev (k (.inr v)).1)
          · rw [cut_apply_of_mem hk]
            by_contra h0
            rw [fst_eq_of_mem_physicalSubspace hΨ.mem.1 h0 v] at hk
            exact hzero hk
          · rw [cut_apply_of_notMem hk]
            rfl
        rw [h4]
        norm_num
    · rw [cut_lift (A := (∅ : Set (E ⊕ V → κ × m))) (fun _ k ↦ iff_of_false hzero id)]
      have h4 : cut (∅ : Set (E ⊕ V → κ × m)) Ψ = 0 :=
        lp.ext (funext fun k ↦ cut_apply_of_notMem (Set.notMem_empty k) _)
      rw [h4, map_zero]
      norm_num
  -- the area law for the dressed state
  have hcut : ∀ y : (E ⊕ V) ⊕ F, ‖cut {K : (E ⊕ V) ⊕ F → (κ × m) × Bool |
      casimirHeight C₁ ε < casimirHeight C₁ (ev (K y).1.1) / (M₀ + 1)} Φ‖ ^ 2 ≤ 1 / 4 := fun y ↦
    (pow_le_pow_left₀ (norm_nonneg _) (norm_cut_le_of_subset
      (fun k hk ↦ lt_of_lt_of_le hk (Nat.div_le_self _ _)) Φ) 2).trans (hcut₀ y)
  have hprod : ∀ p, HasSiteProducts (Sum.elim (dressedSites Γ Λ pl pos) (fun p ↦
        (A₁ p).map Function.Embedding.inl ∪ (R₁ p ∪ Z₁ p).map Function.Embedding.inr) p)
      (hermitianTerm (z p) (liftEnd F (Y p) * edgeEnd (E ⊕ V) (κ × m) (R₂ p) (Z₂ p))
        (liftEnd F (Y' p) * edgeEndAdjoint (E ⊕ V) (κ × m) (R₂ p) (Z₂ p)))
      (max (max B M₁) (J' / 2))
      (max (2 * max (loopProducts (Fintype.card n)) 1) (2 * (K.card + 1) ^ (2 * N))) := by
    rintro (p | p)
    · exact ((hSd₀ p).hasSiteProducts _).mono subset_rfl
        ((h.norm_coupling_le p).trans (le_max_left _ _)) (le_max_left _ _)
    · refine ((hSd₁ p).hasSiteProducts _).mono subset_rfl ?_ (le_max_right _ _)
      exact (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] :
        ‖((J' / 2 : ℝ) : ℂ)‖ = J' / 2).trans_le (le_max_right _ _)
  have hA := H hconn hP hprod (hfam.isPlanarSymmetry hP) h3 hcut A
  -- the sign of the strings
  have h5 : dress Γ Φ = lift Γ (positionParity κ σ pos q) (o, μ₀) Ψ := dress_dress _
  have hA1 := configEntropy_dress_le (Γ := Γ) hfirst (R := sitesOver (fieldPos φ pos Γ) A)
    (fun f ↦ by rw [mem_sitesOver, hA']; rfl) h2.norm_eq_one
  rw [h5] at hA1
  -- the auxiliary field does not decrease the entropy
  have hA2 := configEntropy_le_lift (Γ := Γ) (o := (o, μ₀)) hσ hqs hsec
    (sitesOver (fieldPos φ pos Γ) A) (sitesOver (φ ∘ pos) A) fun s ↦ by
      rw [mem_sitesOver, mem_sitesOver]; rfl
  refine hA2.trans (hA1.trans ((add_le_add_left hA _).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _)
  have h6 : ((Γ.crossing A').card : ℝ) ≤
      2 * d' * (edgeBoundary (planeDomainGraph Λ') A).card := by
    exact_mod_cast hΓ.card_crossing_le A A' hA'
  calc _ ≤ 2 * d' * (edgeBoundary (planeDomainGraph Λ') A).card * Real.log 2 :=
        mul_le_mul_of_nonneg_right h6 hlog
    _ = _ := by ring

/-- **The ground state in another order of the vertices**, for canonical fermions an additional
operator `A` and a gap on any subspace that the change of the order preserves. -/
theorem isGappedGroundStateOn_reorder_add {G : Type*} [Group G] {n : Type*}
    [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] {V E Pq : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
    {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
    {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
    {f : κ → ℕ} (hF : IsFermionMatter bm matter τ q) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (r r' : V ↪ ℕ) {K : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × m))}
    (hK : ∀ ψ ∈ K, reorderL2 b bm Λ matter τ r r' ψ ∈ K) {β : Pq → ℂ} {t : E → ℂ}
    {d : (E ⊕ V → κ × m) → ℝ} {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}
    (A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))
    (hΨ : IsGappedGroundStateOn K d
      (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
        (fermionTermAdjoint b bm Λ matter τ r pl) β t p + A) Ψ E₀ Δ) :
    IsGappedGroundStateOn K d
      (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r' pl)
        (fermionTermAdjoint b bm Λ matter τ r' pl) β t p +
          reorderL2 b bm Λ matter τ r r' * A * reorderL2 b bm Λ matter τ r r')
      (reorderL2 b bm Λ matter τ r r' Ψ) E₀ Δ := by
  classical
  have hτ : ∀ v, τ v * τ v = 1 := hF.mul_self
  have hτa := hF.isAdjoint_string
  have hq := hF.string_apply
  have h2 := reorderL2_reorderL2 (b := b) (Λ := Λ) (matter := matter) hq hτ hτa r r'
  refine hΨ.transform (reorderL2_isometry hq hτ hτa r r') h2
    (fun y ψ ↦ cut_reorderL2 hq hτ hτa r r' _ ψ) (fun y hy ↦ hy.subset fun k hk h0 ↦ hk ?_)
    hK (hK _ hΨ.mem) fun ψ _ ↦ ?_
  · rw [reorderL2_apply hq hτ hτa, h0, mul_zero]
  · rw [_root_.add_apply, _root_.add_apply, map_add, _root_.sum_apply, _root_.sum_apply, map_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun p _ ↦ ?_)
      (by rw [mul_apply_eq_comp, mul_apply_eq_comp])
    have h3 := DFunLike.congr_fun (hF.fermionCoupling_reorderL2 (Λ := Λ) (plaq := pl) (β := β)
      (t := t) hU r r' p) (reorderL2 b bm Λ matter τ r r' ψ)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h2] at h3
    exact h3

/-- An order of the vertices in which their positions are sorted. -/
theorem exists_sorted_rank {V P : Type*} [Fintype V] (f : V → P) (ρ : P ↪ ℕ) :
    ∃ r : V ↪ ℕ, ∀ v w, ρ (f v) < ρ (f w) → r v < r w := by
  let i := Fintype.equivFin V
  have hlt : ∀ v w, ρ (f v) < ρ (f w) →
      ρ (f v) * Fintype.card V + i v < ρ (f w) * Fintype.card V + i w := fun v w h ↦ by
    have h1 := (i v).isLt
    have h2 : (ρ (f v) + 1) * Fintype.card V ≤ ρ (f w) * Fintype.card V := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at h2
    omega
  refine ⟨⟨fun v ↦ ρ (f v) * Fintype.card V + i v, fun v w h ↦ ?_⟩, hlt⟩
  dsimp only at h
  rcases lt_trichotomy (ρ (f v)) (ρ (f w)) with h1 | h1 | h1
  · exact absurd h (hlt v w h1).ne
  · rw [h1] at h
    exact i.injective (Fin.ext (Nat.add_left_cancel h))
  · exact absurd h (hlt w v h1).ne'

/-- The graph of a connected region of the plane has a path between any two of its vertices. -/
theorem IsPlaneGraph.nonempty_path {Λ' : Finset (ℤ × ℤ)} {P F Q : Type*} [DecidableEq P]
    [Fintype F] [Fintype Q] [DecidableEq F] {φ : P ≃ ↥Λ'} {Γ : Lattice P F}
    {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'} {d' : ℕ} (hΓ : IsPlaneGraph φ Γ plaq ctr d')
    (hconn : (planeDomainGraph Λ').Preconnected) (x y : P) : Nonempty (Γ.Path x y) := by
  have key : ∀ u v : ↥Λ', (planeDomainGraph Λ').Walk u v →
      Nonempty (Γ.Path (φ.symm u) (φ.symm v)) := by
    intro u v w
    induction w with
    | nil => exact ⟨.nil _⟩
    | @cons u v w h _ ih =>
      obtain ⟨p⟩ := ih
      obtain ⟨f, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hΓ.exists_edge (φ.symm u) (φ.symm v) (by simpa using h)
      · rw [← h2] at p
        rw [← h1]
        exact ⟨.forward f p⟩
      · rw [← h1] at p
        rw [← h2]
        exact ⟨.backward f p⟩
  obtain ⟨w⟩ := hconn (φ x) (φ y)
  simpa using key _ _ w

/-- **A ground state with a gap on the physical states has a definite parity of the number of the
fermions**, for a
Hamiltonian with an additional operator `A` that preserves the parities of the positions up to a
common sign. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_mem_fermionParity_of_cut {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {bm : Module.Basis m ℂ Mm} {μ₀ : m} {b₀ d d' : ℕ}
    {a₀ a₁ B M₁ Δ : ℝ} (hΔ : 0 < Δ) {V E Pq P F Q : Type} [LinearOrder V] [DecidableEq E]
    [Fintype V] [Fintype E] [Fintype Pq] [LinearOrder P] [Fintype P] [Fintype F]
    [DecidableEq F] [Fintype Q] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
    {Λ' : Finset (ℤ × ℤ)} {φ : P ≃ ↥Λ'} {pos : E ⊕ V → P} {Γ : Lattice P F}
    {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
    {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
    {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
    {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ}
    (hconn : (planeDomainGraph Λ').Preconnected) (hΛ : IsPlacedLattice Λ pl (φ ∘ pos) b₀ d)
    (hΓ : IsPlaneGraph φ Γ plaq ctr d') (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hF : IsFermionMatter bm matter τ q)
    (A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))
    (hA : ∀ σ : P → ℂ, (∀ x, σ x * σ x = 1) → ∀ ψ,
      cut {k | ∃ ε, IsSolution Γ (positionParity κ σ pos q) ε k} (A ψ) =
        A (cut {k | ∃ ε, IsSolution Γ (positionParity κ σ pos q) ε k} ψ))
    (hΨ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
      (∑ p, couplingTerm
        (Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2)
          fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.forward e (.nil _)))
        (Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2.reverse)
          fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.backward e (.nil _))) β t p +
          A)
      Ψ E₀ Δ) : ∃ s : ℂ, s * s = 1 ∧ Ψ ∈ fermionParity κ q s := by
  classical
  have _ := Fintype.ofFinite m
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hqs : ∀ s x, siteSign E κ q s x * siteSign E κ q s x = 1 := by
    rintro (e | v) x
    exacts [one_mul 1, hq2 v _]
  have h1 : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀)
      (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0))
      (∑ p, hermitianTerm (Sum.elim (Sum.elim β t) (fun _ ↦ ((M₁ / 2 : ℝ) : ℂ)) p)
        (fullTerm b bm Λ pl matter τ M M₁ p) (fullTermAdjoint b bm Λ pl matter τ M M₁ p) +
          A)
      Ψ E₀ Δ := h.isGappedGroundStateOn_add hb.ev_vacuum le_rfl _ hΨ
  have hXb := isL2Bounded_fullTerm (Λ := Λ) (pl := pl) hF hf M M₁
  -- the dressed terms, for every choice of the signs of the positions
  have hterm := fun (σ : P → ℂ) (hσ : ∀ x, σ x * σ x = 1) p ↦
    exists_dressedTerm (b := b) (pl := pl) hF hΛ hΓ h hσ hf o μ₀ p
  have hsym := fun (σ : P → ℂ) (hσ : ∀ x, σ x * σ x = 1) ↦
    shiftsParity_symmetryFamily (b := b) (Λ := Λ) (Γ := Γ) (pos := pos) hF hσ hl hr o μ₀
  -- the ground state lies in one sector
  obtain ⟨σ, hσ, hsec⟩ : ∃ σ : P → ℂ, (∀ x, σ x * σ x = 1) ∧
      Ψ ∈ PositionParity.sector Γ (positionParity κ σ pos q) := by
    have h2 : ∀ σ : P → ℂ, positionParity κ σ pos q =
        fun x k ↦ σ x * ∏ s, if pos s = x then siteSign E κ q s (k s) else 1 := fun σ ↦ rfl
    simp only [h2] at hterm hsym hA ⊢
    refine exists_mem_sector (w₀ := fun x k ↦ ∏ s, if pos s = x then siteSign E κ q s (k s) else 1)
      (fun x k ↦ ?_) h1 hΔ (fun σ hσ ψ ↦ ?_) (fun σ hσ ψ hψ ↦ ?_)
      (finite_energyBox (E := E) (V := V) (m := m) hb.finite) monotone_energyBox
      (exists_mem_energyBox hev)
      (fun j ψ hψ ↦ cut_energyBox_mem_physicalSubspace hl hr h.unitary hT hb.casimir_eq j hψ)
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun s _ ↦ by split_ifs; exacts [hqs _ _, one_mul 1]
    · rw [_root_.add_apply, _root_.add_apply, map_add, hA σ hσ]
      refine congrArg (· + _) ?_
      rw [_root_.sum_apply, _root_.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      obtain ⟨Y, Y', hY, -, -⟩ := hterm σ hσ p
      exact (shiftsParity_hermitianTerm (hXb p).1 (hXb p).2 hY.shifts hY.shifts_adjoint
        _).cut_sector ψ
    · rw [mem_physicalSubspace_iff hl hr h.unitary o μ₀] at hψ ⊢
      intro i a' ha'
      rw [← (hsym σ hσ i a' ha').2.cut_sector ψ, hψ i a' ha']
  rw [sector_positionParity (hΓ.nonempty_path hconn) hσ pos hq2] at hsec
  refine ⟨_, ?_, hsec⟩
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun x _ ↦ hσ x

/-- **A ground state with a gap on the physical states has a definite parity of the number of the
fermions**, for a Hamiltonian with additional terms. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_mem_fermionParity_add {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {bm : Module.Basis m ℂ Mm} {μ₀ : m} {b₀ d d' : ℕ}
    {a₀ a₁ B M₁ Δ J ε₁ : ℝ} (hΔ : 0 < Δ) {N n₁ R : ℕ} {V E Pq P F Q I : Type}
    [LinearOrder V] [DecidableEq E]
    [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] [LinearOrder P] [Fintype P] [Fintype F]
    [DecidableEq F] [Fintype Q] [Fintype I] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
    {Λ' : Finset (ℤ × ℤ)} {φ : P ≃ ↥Λ'} {pos : E ⊕ V → P} {Γ : Lattice P F}
    {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
    {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
    {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
    {hh : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    {S : I → Finset (E ⊕ V)} {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ}
    (hconn : (planeDomainGraph Λ').Preconnected) (hΛ : IsPlacedLattice Λ pl (φ ∘ pos) b₀ d)
    (hΓ : IsPlaneGraph φ Γ plaq ctr d') (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hF : IsFermionMatter bm matter τ q) (hpos : ∀ v w, pos (.inr v) < pos (.inr w) → v < w)
    (hH₀ : IsCutInteraction b bm Λ matter o μ₀ ev (fermionNet (isOddOrder_vertexParity (E := E)
      (κ := κ) q μ₀)) (φ ∘ pos) hh S J ε₁ N n₁ R)
    (hΨ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
      (∑ p, couplingTerm
        (Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2)
          fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.forward e (.nil _)))
        (Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2.reverse)
          fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.backward e (.nil _))) β t p +
          ∑ i, hh i)
      Ψ E₀ Δ) : ∃ s : ℂ, s * s = 1 ∧ Ψ ∈ fermionParity κ q s := by
  classical
  have _ := Fintype.ofFinite m
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hH : IsCutInteraction b bm Λ matter o μ₀ ev (fermionNet (isOddOrder_vertexParity (E := E)
      (κ := κ) q μ₀)) (φ ∘ pos) hh S (max J 1) ε₁ N n₁ R :=
    { hH₀ with norm_le := fun i ↦ (hH₀.norm_le i).trans (le_max_left _ _) }
  refine hb.exists_mem_fermionParity_of_cut hT hTh hΔ hconn hΛ hΓ h hF _ (fun σ hσ ψ ↦ ?_) hΨ
  choose X Y Y' A R' Z' hX hXb hY hYs hR hA hYc using fun p : Σ i, ↥(evenSets (S i)) ↦
    hH.exists_dressedPart (K := (hb.finite ε₁).toFinset ×ˢ Finset.univ) (f := fun _ ↦ 0)
      (lt_max_of_lt_right one_pos) hF hl hr hΓ hconn hpos hσ (fun l hl ↦ Finset.mem_product.2
        ⟨(hb.finite ε₁).mem_toFinset.2 hl, Finset.mem_univ _⟩) (fun _ _ ↦ rfl) p.1 p.2
  rw [← sum_hermitianTerm_parts (lt_max_of_lt_right one_pos) hH.mem hXb hX, _root_.sum_apply,
    _root_.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    (shiftsParity_hermitianTerm (hXb p) (hXb p) (hY p).shifts (hY p).shifts_adjoint _).cut_sector ψ

/-- **The area law with fermions from a gap on the physical states with one parity of the number of
the fermions**, for a Hamiltonian with additional local terms. This is
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_of_isPlaneGraph` with a weaker hypothesis:
`Ψ` is a normalized eigenvector in the space of the physical states with the parity `s = ±1`
(`LGT.YangMills.MatterSites.fermionParity`), and the gap `Δ` is needed only on this space. The bound
`P(ev(k_e) > ε) ≤ 1/4` for every link is the other hypothesis. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_of_isPlaneGraph_of_parity
    {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d d' : ℕ)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε J ε₁ : ℝ)
    (N n₁ R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq P F Q I : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] [DecidableEq P] [Fintype P] [Fintype F]
      [DecidableEq F] [Fintype Q] [Fintype I]
      {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {φ : P ≃ ↥Λ'} {Γ : Lattice P F} {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {hh : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
      {ch : I → ℝ} {S : I → Finset (E ⊕ V)} {s : ℂ} {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl pos b₀ d →
      IsPlaneGraph φ Γ plaq ctr d' →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      s * s = 1 → ∀ r : V ↪ ℕ,
      IsAddedInteraction b bm Λ matter o μ₀ ev (evenNet κ q μ₀ r) hh ch S J
        ε₁ N n₁ R →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀ ⊓ fermionParity κ q s)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p + ∑ i, hh i) Ψ E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥Λ', fermionEntropy Λ q r Ψ (Finset.univ.filter fun v ↦ pos (.inr v) ∈ A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ') A).card) := by
  classical
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  obtain ⟨C, hC, H⟩ := hb.exists_configEntropy_le_add_sorted_of_sector hT hTh bm μ₀ b₀ d d'
    (M₁ := M₁) ha₀ ha₁ hB hΔ ε (2 * J) (max ε₁ 0) N n₁ R
  refine ⟨C, hC, ?_⟩
  intro V E Pq P F Q I iV _ _ _ _ _ iP _ _ _ _ _
    Λ pl Λ' pos φ Γ plaq ctr matter a β t M τ q hh ch S s Ψ E₀ hconn hΛ hΓ h
    hF hs r hH₀ hΨ₀ hε A
  obtain ⟨hh', hH, hcut'⟩ := hH₀.exists_cut hΛ.toIsPlacement hb.ev_vacuum hl hr hF
  have hΨ := hcut' _ inf_le_left hΨ₀
  -- the positions with those of `A` first, and an order of the vertices by their positions
  set A₀ : Finset P := Finset.univ.filter fun x ↦ φ x ∈ A with hA₀
  have hmem : ∀ x, x ∈ A₀ ↔ φ x ∈ A := fun x ↦ by simp [hA₀]
  let ρ₀ : P ↪ ℕ := ⟨fun x ↦ Fintype.equivFin P x,
    fun x y h ↦ (Fintype.equivFin P).injective (Fin.ext h)⟩
  let ρ : P ↪ ℕ := firstRank ρ₀ A₀
  let pos' : E ⊕ V → P := φ.symm ∘ pos
  have hpos' : φ ∘ pos' = pos := funext fun s ↦ φ.apply_symm_apply _
  obtain ⟨r', hr'⟩ := exists_sorted_rank (fun v ↦ pos' (.inr v)) ρ
  have hρ := firstRank_lt ρ₀ A₀
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hK : ∀ ψ ∈ physicalSubspace b bm Λ matter o μ₀ ⊓ fermionParity κ q s,
      reorderL2 b bm Λ matter τ r r' ψ ∈
        physicalSubspace b bm Λ matter o μ₀ ⊓ fermionParity κ q s := fun ψ hψ ↦
    ⟨MatterLattice.reorderL2_mem_physicalSubspace hF hl hr r r' hψ.1, fun k hk ↦ by
      rw [reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string, hψ.2 k hk, mul_zero]⟩
  have h1 := isGappedGroundStateOn_reorder_add hF hf r r' hK _ hΨ
  rw [Finset.mul_sum, Finset.sum_mul] at h1
  -- signs of the positions with the product `s`
  let iP' : LinearOrder P := rankOrder ρ
  let x₀ : P := pos' (.inr (Classical.arbitrary V))
  let σ : P → ℂ := fun x ↦ if x = x₀ then s else 1
  have hσ : ∀ x, σ x * σ x = 1 := fun x ↦ by
    simp only [σ]
    split_ifs
    exacts [hs, one_mul 1]
  have hprod : ∏ x, σ x = s := by simp [σ]
  have hsec : PositionParity.sector Γ (positionParity κ σ pos' q) = fermionParity κ q s := by
    rw [sector_positionParity (hΓ.nonempty_path hconn) hσ pos' hq2, hprod]
  rw [← hsec] at h1
  set Ψ' := reorderL2 b bm Λ matter τ r r' Ψ with hΨ'
  have hcut : ∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ψ'‖ ^ 2 ≤ 1 / 4 := by
    intro e
    rw [hΨ', cut_reorderL2 hF.string_apply hF.mul_self hF.isAdjoint_string,
      MatterLattice.norm_reorderL2 hF]
    exact hε e
  have hA := @H V E Pq P F Q I (rankOrder r') _ _ _ _ _ (rankOrder ρ) _ _ _ _ _ Λ pl Λ'
    φ pos' Γ plaq ctr matter a β t M τ q σ _ S Ψ' _ hconn (hpos'.symm ▸ hΛ) hΓ h hF
    (fun v w hvw ↦ hr' v w hvw) hσ
    (hpos'.symm ▸ hH.reorder hF hl hr r') h1 hcut A A₀ hmem fun x hx y hy ↦ hρ x hx y hy
  rw [hpos'] at hA
  set A' := Finset.univ.filter fun v : V ↦ pos (.inr v) ∈ A with hA'
  have hreg : regionSites Λ A' = sitesOver pos A := by
    ext s
    rcases s with e | v
    · rw [inl_mem_regionSites, mem_sitesOver, hΛ.pos_link, hA', Finset.mem_filter]
      simp
    · rw [inr_mem_regionSites, mem_sitesOver, hA', Finset.mem_filter]
      simp
  have hA2 : fermionEntropy Λ q r Ψ A' = configEntropy Ψ' (sitesOver pos A) := by
    have h2 : ∀ v ∈ A', ∀ w ∉ A', r' v < r' w := fun v hv w hw ↦ hr' v w
      (hρ _ ((hmem _).2 (by
          rw [show φ (pos' (.inr v)) = pos (.inr v) from congrFun hpos' _]
          exact (Finset.mem_filter.1 hv).2)) _ fun h0 ↦
        hw (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have h3 := (hmem _).1 h0
          rwa [show φ (pos' (.inr w)) = pos (.inr w) from congrFun hpos' _] at h3⟩))
    rw [fermionEntropy_eq (string_value_mul_self hF.string_apply hF.mul_self) h2 hΨ.norm_eq_one,
      hreg]
    congr 1
    exact funext fun k ↦ (reorderL2_apply hF.string_apply hF.mul_self
      hF.isAdjoint_string r r' Ψ k).symm
  rw [hA2]
  exact hA

/-- **The area law with fermions for a Hamiltonian with additional local terms, for every compact
matrix group, on a lattice that is placed in the plane.** Let `b` be an orthonormal basis of
eigenvectors of the electric energy of a link. For all numbers `b₀`, `d` and `d'`, all bounds `0 <
a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ > 0`, every `ε` and all bounds `J`, `ε₁`, `N`, `n₁`, `R` there is
`C ≥ 0` with the following property. Let a finite lattice be placed in a connected region of the
plane (`LGT.YangMills.MatterLattice.IsPlacedLattice`), let `Γ` be the graph of the region with
plaquettes that fill every closed set of edges (`LGT.YangMills.MatterLattice.IsPlaneGraph`), let the
couplings and the matter satisfy the bounds (`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`),
let the matter be canonical fermions whose parity is diagonal in the basis `bm` with the eigenvalues
`q` (`LGT.YangMills.MatterSites.IsFermionMatter`), let `r` be any order of the vertices, and let `H`
be the Hamiltonian with the strings of the order `r`. Let `h_i` be finitely many operators
(`LGT.YangMills.MatterLattice.IsAddedInteraction`) that are

* self-adjoint, gauge invariant and of norm at most `J`;
* in the net of the even operators (`LGT.YangMills.MatterSites.evenNet`) of a set `S_i` of at most
  `N` links and vertices that paths of at most `R` links connect, where a link or vertex belongs to
  at most `n₁` of these sets;
* equal to a constant `c_i`, `|c_i| ≤ J`, up to an operator that is nonzero only between
  configurations in which the links of `S_i` have electric energies of at most `ε₁`.

Let `Ψ` be a normalized eigenvector of `H + Σ_i h_i`, in the space of the physical states, with

* a gap `Δ` **on the physical states**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`.

Then for every set `A` of positions the entropy of the fermions at the vertices with positions in
`A` and of the links that begin there is at most `C |∂A|`.

**Both properties of `Ψ` are hypotheses.** -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_of_isPlaneGraph {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d d' : ℕ)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε J ε₁ : ℝ)
    (N n₁ R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq P F Q I : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] [DecidableEq P] [Fintype P] [Fintype F]
      [DecidableEq F] [Fintype Q] [Fintype I]
      {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {φ : P ≃ ↥Λ'} {Γ : Lattice P F} {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {hh : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
      {ch : I → ℝ} {S : I → Finset (E ⊕ V)} {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl pos b₀ d →
      IsPlaneGraph φ Γ plaq ctr d' →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      ∀ r : V ↪ ℕ,
      IsAddedInteraction b bm Λ matter o μ₀ ev (evenNet κ q μ₀ r) hh ch S J
        ε₁ N n₁ R →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p + ∑ i, hh i) Ψ E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥Λ', fermionEntropy Λ q r Ψ (Finset.univ.filter fun v ↦ pos (.inr v) ∈ A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ') A).card) := by
  classical
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_add_of_isPlaneGraph_of_parity hT hTh bm μ₀ b₀ d
    d' (M₁ := M₁) ha₀ ha₁ hB hΔ ε J ε₁ N n₁ R
  refine ⟨C, hC, ?_⟩
  intro V E Pq P F Q I iV _ _ _ _ _ iP _ _ _ _ _
    Λ pl Λ' pos φ Γ plaq ctr matter a β t M τ q hh ch S Ψ E₀ hconn hΛ hΓ h
    hF r hH₀ hΨ₀ hε A
  let ρ : P ↪ ℕ := ⟨fun x ↦ Fintype.equivFin P x,
    fun x y h ↦ (Fintype.equivFin P).injective (Fin.ext h)⟩
  have hpos' : φ ∘ (φ.symm ∘ pos) = pos := funext fun s ↦ φ.apply_symm_apply _
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  obtain ⟨hh', hH, hcut'⟩ := hH₀.exists_cut hΛ.toIsPlacement hb.ev_vacuum hl hr hF
  have hΨ := hcut' _ le_rfl hΨ₀
  obtain ⟨r', hr'⟩ := exists_sorted_rank (fun v ↦ (φ.symm ∘ pos) (.inr v)) ρ
  have h1 := isGappedGroundStateOn_reorder_add hF hf r r'
    (fun ψ hψ ↦ MatterLattice.reorderL2_mem_physicalSubspace hF hl hr r r' hψ) _ hΨ
  rw [Finset.mul_sum, Finset.sum_mul] at h1
  obtain ⟨s, hs, hmem⟩ := @LGT.YangMills.IsLinkBasis.exists_mem_fermionParity_add _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hT hTh bm μ₀ b₀ d d' a₀ a₁ B M₁ Δ (2 * J)
    (max ε₁ 0) hΔ N n₁ R V E Pq P F Q I (rankOrder r') _ _ _ _ _ (rankOrder ρ) _ _ _ _ _ Λ pl Λ' φ
    (φ.symm ∘ pos)
    Γ plaq ctr matter a β t M τ q _ S _ _ hconn (hpos'.symm ▸ hΛ) hΓ h hF
    (fun v w hvw ↦ hr' v w hvw) (hpos'.symm ▸ hH.reorder hF hl hr r') h1
  refine H hconn hΛ hΓ h hF hs r hH₀ (hΨ₀.inf_right fun k hk ↦ ?_) hε A
  have h2 := hmem k hk
  rwa [reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string, mul_eq_zero,
    or_iff_right (fun h0 ↦ by
      have h3 := orderValue_mul_self (E := E) (κ := κ)
        (string_value_mul_self hF.string_apply hF.mul_self) r r' k
      rw [h0, mul_zero] at h3
      exact zero_ne_one h3)] at h2

end MatterLattice

end YangMills

end LGT

end
