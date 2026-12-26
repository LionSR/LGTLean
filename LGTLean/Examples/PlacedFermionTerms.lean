/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PlaneEdgeField
import LGTLean.Reduction.EdgeSymmetryFamily

/-!
# The dressed terms of a gauge theory with fermions on a placed lattice

For every plaquette, hopping term and mass of a gauge theory with fermions on a lattice that is
placed in the plane there is a term made of operators on single sites that the field on the edges of
the plane dresses, and that is gauge invariant and does not act on the idle factors
(`LGT.YangMills.MatterLattice.exists_dressedTerm`). There is no condition on the gauge group. The
gauge transformations and the signs of the idle factors do not change the parities of the positions
(`LGT.YangMills.MatterLattice.shiftsParity_symmetryFamily`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PositionParity
open scoped lp InnerProductSpace TensorProduct ComplexConjugate

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E Pq P F : Type*}
  [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype F] [DecidableEq F]
  [LinearOrder P] [Fintype P] {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ} {M : V → m → ℝ}
  {a₀ a₁ B M₁ : ℝ}

local notation "𝐒" => siteSystem b bm Λ matter

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

variable (b bm Λ matter τ pl M₁ M) in
/-- The plaquettes, the hopping terms with their strings, and the masses. -/
def fullTerm : (Pq ⊕ E) ⊕ V → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  Sum.elim (Sum.elim (fun p ↦ (𝐒).wilsonLoop (pl p).2)
    fun e ↦ (𝐒).fermionHopping τ (.forward e (.nil _))) (massUnitary E b bm M₁ M)

variable (b bm Λ matter τ pl M₁ M) in
/-- The adjoints of the terms. -/
def fullTermAdjoint : (Pq ⊕ E) ⊕ V → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  Sum.elim (Sum.elim (fun p ↦ (𝐒).wilsonLoop (pl p).2.reverse)
    fun e ↦ (𝐒).fermionHopping τ (.backward e (.nil _))) (massUnitaryAdjoint E b bm M₁ M)

omit [LinearOrder V] [Fintype V] [Fintype E] in
/-- The strings commute with the Wilson loops. -/
theorem commute_jwStringOn_wilsonLoop' [DecidableEq V] (s : Finset V) {x : V} (p : Λ.Path x x) :
    Commute ((𝐒).jwStringOn τ s) ((𝐒).wilsonLoop p) :=
  Commute.sum_right _ _ _ fun i _ ↦ (Finset.noncommProd_commute _ _ _ _ fun l _ ↦
    ((𝐒).commute_matterEmb_wilsonLine l (τ l) p i i).symm).symm

/-- The flips of a term: the edge `fl e` for the hopping term of the link `e`, and none for the
plaquettes and the masses. -/
def flipsOf (fl : E → Finset F) : (Pq ⊕ E) ⊕ V → Finset F :=
  Sum.elim (Sum.elim (fun _ ↦ ∅) fl) fun _ ↦ ∅

section Terms

variable (hF : IsFermionMatter bm matter τ q)

include hF

omit [Fintype V] [Fintype E] in
/-- The strings commute with the diagonal operators of the matter. -/
theorem commute_jwStringOn_diagonal (s : Finset V) (v : V) (f : m → ℂ) :
    Commute ((𝐒).jwStringOn τ s) (matterAlg E b bm v (diagonalEnd bm f)) := by
  refine (𝐒).commute_jwStringOn_matterEmb_of_commute τ ?_
  have h1 : τ v = diagonalEnd bm (q v) := bm.ext fun μ ↦ by
    rw [hF.string_apply, diagonalEnd_basis]
  rw [h1]
  exact commute_diagonalEnd _ _

/-- **The gauge transformations and the signs of the idle factors do not change the parities** of
the positions. -/
theorem shiftsParity_symmetryFamily {Γ : Lattice P F} {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1)
    {pos : E ⊕ V → P} (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (o : κ) (μ₀ : m) (i : V ⊕ (E ⊕ V)) :
    ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i, IsL2Bounded 𝐁 a.1 1 ∧
      ShiftsParity Γ (positionParity κ σ pos q) (fun _ ↦ false) (extendL2 𝐁 a.1) := by
  intro a ha
  have key : ∀ {X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}, IsL2Bounded 𝐁 X 1 →
      (∀ s, Commute ((𝐒).jwStringOn τ s) X) → IsL2Bounded 𝐁 X 1 ∧
        ShiftsParity Γ (positionParity κ σ pos q) (fun _ ↦ false) (extendL2 𝐁 X) := fun hX h ↦
    ⟨hX, shiftsParity_of_mul (string_position_basis (b := b) (Λ := Λ) hF hσ pos)
      (fun x k ↦ by rw [← mul_assoc, hσ, one_mul]) hX fun x ↦ by
        rw [vertexSign_zero, one_smul]
        exact (h _).eq⟩
  rcases i with v | s
  · obtain ⟨g, rfl⟩ := ha
    exact key (isL2Bounded_gauge hl hr hF.unitary _) fun s ↦
      (commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
        ((𝐒).conj_gauge_jwStringOn (fun v ↦ (hF.string v).mem_invariants) _ s)).symm
  · obtain rfl := ha
    obtain ⟨h6, h7⟩ := isAdjoint_idleSign (b := b) (bm := bm) o μ₀ s
    refine key (isL2Bounded_of_mem_isometrySubmonoid (h6.mem_isometrySubmonoid h7)) fun s' ↦ ?_
    exact (Finset.noncommProd_commute _ _ _ _ fun v _ ↦
      (MatterSites.commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ s).2 v _).symm

omit [LinearOrder P] [Fintype P] [Fintype F] [DecidableEq F] in
/-- The hopping terms with strings over any set of vertices are gauge invariant and do not act on
the idle factors. -/
theorem commute_symmetryFamily_hopping (o : κ) (μ₀ : m) {x y : V} (p : Λ.Path x y) (s : Finset V)
    (i : V ⊕ (E ⊕ V)) :
    ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i,
      Commute a.1 ((𝐒).hopping p * (𝐒).jwStringOn τ s) := by
  intro a ha
  rcases i with v | s'
  · obtain ⟨g, rfl⟩ := ha
    exact (commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) ((𝐒).conj_gauge_hopping _ p)).mul_right
      (commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
        ((𝐒).conj_gauge_jwStringOn (fun v ↦ (hF.string v).mem_invariants) _ s))
  · obtain rfl := ha
    obtain ⟨h1, h2⟩ := MatterSites.commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ s'
    have hW : ∀ i j, Commute (idleSign b bm o μ₀ s') ((𝐒).wilsonLine p i j) := fun i j ↦ by
      have h3 := wilsonLine_mem (b := b) (bm := bm) (Λ := Λ) (matter := matter)
        (𝔖 := Subalgebra.centralizer ℂ {idleSign (V := V) (E := E) b bm o μ₀ s'})
        (fun e A ↦ Subalgebra.mem_centralizer_iff ℂ |>.2 (by rintro _ rfl; exact (h1 e A).eq)) p i j
      exact (Subalgebra.mem_centralizer_iff ℂ).1 h3 _ rfl
    refine Commute.mul_right ?_ (Finset.noncommProd_commute _ _ _ _ fun v _ ↦ h2 v _)
    simp only [hopping, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Commute.sum_right _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
      (h2 _ _).mul_right ((hW i j).mul_right (h2 _ _))

/-- **Every term of a gauge theory with fermions is dressed by a field on the edges of a graph of
positions**, for any lattice with square plaquettes, if the two ends of every link have the same
position or an edge `fl e` between their positions. The operators are the same for all constants `σ`
that agree with `σ₀` at all positions except the last one. -/
theorem exists_dressedTerm_of_isEdgeOf {pos : E ⊕ V → P} {Γ : Lattice P F}
    (hΛ : IsSquareLattice Λ pl) {fl : E → Finset F} (hfl : ∀ e, IsEdgeOf Γ Λ pos e (fl e))
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) {σ₀ : P → ℂ}
    (hσ₀ : ∀ x, σ₀ x * σ₀ x = 1) {f₀ : κ → ℕ} (hU : IsUnitaryLink b f₀ (linkU D) (linkUrev D))
    (o : κ) (μ₀ : m) (p : (Pq ⊕ E) ⊕ V) :
    ∃ Y Y', (∀ σ : P → ℂ, (∀ x, σ x * σ x = 1) → (∀ x y, x < y → σ x = σ₀ x) →
        IsDressed Γ (positionParity κ σ pos q) (flipsOf fl p)
          ((flipsOf fl p).biUnion Γ.dressing) (fullTerm b bm Λ pl matter τ M M₁ p)
          (fullTermAdjoint b bm Λ pl matter τ M M₁ p) Y Y') ∧
      IsSiteTerm (fun x : κ × m ↦ f₀ x.1) (dressedVertexSites Λ pl pos p) Y Y'
        ((max (Fintype.card n) 1 : ℕ) : ℝ) (max (loopProducts (Fintype.card n)) 1) ∧
      ∀ i, ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i, Commute a.1 Y ∧ Commute a.1 Y' := by
  have hN : ((Fintype.card n : ℕ) : ℝ) ≤ ((max (Fintype.card n) 1 : ℕ) : ℝ) := by
    exact_mod_cast le_max_left _ _
  rcases p with (p | e) | v
  · -- a plaquette
    have h1 := isSiteTerm_wilsonLoop (bm := bm) (matter := matter) hU (pl p).2 (hΛ.nodup p)
    rw [hΛ.length_eq p] at h1
    refine ⟨_, _, fun σ hσ _ ↦ ?_, h1.mono hN ((le_max_left _ _).trans (le_max_left _ _)),
      fun i a ha ↦ ?_⟩
    · have h2 := isDressed_of_commute (Γ := Γ) (pos := pos) hF hσ h1.isL2Bounded
        h1.isL2Bounded_adjoint (fun s ↦ commute_jwStringOn_wilsonLoop' s _)
          fun s ↦ commute_jwStringOn_wilsonLoop' s _
      exact h2
    · rcases i with v | s
      · obtain ⟨g, rfl⟩ := ha
        exact ⟨commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) ((𝐒).conj_gauge_wilsonLoop _ _),
          commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) ((𝐒).conj_gauge_wilsonLoop _ _)⟩
      · obtain rfl := ha
        exact commute_idleSign_loopEnd (Λ := Λ) (pl := pl) (matter := matter) o μ₀ s (.inl p)
  · -- a hopping term
    obtain ⟨c, c', -, -, h1, h2⟩ := exists_isDressed_hopping_of_agree (b := b) hF hσ₀ (Γ := Γ)
      (pos := pos)
      hU (hΛ.src_ne_dst e) (hfl e)
    refine ⟨_, _, h1, h2.mono hN ((le_max_right _ _).trans (le_max_left _ _)), fun i a ha ↦ ?_⟩
    exact ⟨(commute_symmetryFamily_hopping hF o μ₀ _ _ i a ha).smul_right c,
      (commute_symmetryFamily_hopping hF o μ₀ _ _ i a ha).smul_right c'⟩
  · -- a mass
    have h1 := isSiteTerm_massUnitary (b := b) (bm := bm) (E := E) f₀ M₁ M v
    refine ⟨_, _, fun σ hσ _ ↦ ?_, h1.mono (by exact_mod_cast le_max_right _ _) (le_max_right _ _),
      fun i a ha ↦ ?_⟩
    · have h2 := isDressed_of_commute (Γ := Γ) (pos := pos) (Λ := Λ) hF hσ h1.isL2Bounded
        h1.isL2Bounded_adjoint (fun s ↦ commute_jwStringOn_diagonal hF s v _)
          fun s ↦ commute_jwStringOn_diagonal hF s v _
      exact h2
    · rcases i with w | s
      · obtain ⟨g, rfl⟩ := ha
        obtain ⟨h2, h3⟩ := h.conj_gauge_massUnitary (b := b) (Λ := Λ) (Pi.mulSingle w g) v
        exact ⟨commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) h2,
          commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) h3⟩
      · obtain rfl := ha
        obtain ⟨-, h2⟩ := MatterSites.commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ s
        exact ⟨h2 v _, h2 v _⟩

/-- **Every term of a gauge theory with fermions on a placed lattice is dressed by the field on the
edges of the plane**, by the same operators for all constants `σ` that agree with `σ₀` at all
positions except the last one. -/
theorem exists_dressedTerm_of_agree [Fintype Pq] {Q : Type*} [Fintype Q] {Λ' : Finset (ℤ × ℤ)}
    {φ : P ≃ ↥Λ'} {pos : E ⊕ V → P} {b₀ d d' : ℕ} {Γ : Lattice P F}
    {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
    (hΛ : IsPlacedLattice Λ pl (φ ∘ pos) b₀ d) (hΓ : IsPlaneGraph φ Γ plaq ctr d')
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) {σ₀ : P → ℂ}
    (hσ₀ : ∀ x, σ₀ x * σ₀ x = 1) {f₀ : κ → ℕ} (hU : IsUnitaryLink b f₀ (linkU D) (linkUrev D))
    (o : κ) (μ₀ : m) (p : (Pq ⊕ E) ⊕ V) :
    ∃ Y Y', (∀ σ : P → ℂ, (∀ x, σ x * σ x = 1) → (∀ x y, x < y → σ x = σ₀ x) →
        IsDressed Γ (positionParity κ σ pos q) (termFlips Γ Λ pos p)
          ((termFlips Γ Λ pos p).biUnion Γ.dressing) (fullTerm b bm Λ pl matter τ M M₁ p)
          (fullTermAdjoint b bm Λ pl matter τ M M₁ p) Y Y') ∧
      IsSiteTerm (fun x : κ × m ↦ f₀ x.1) (dressedVertexSites Λ pl pos p) Y Y'
        ((max (Fintype.card n) 1 : ℕ) : ℝ) (max (loopProducts (Fintype.card n)) 1) ∧
      ∀ i, ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i, Commute a.1 Y ∧ Commute a.1 Y' :=
  exists_dressedTerm_of_isEdgeOf hF hΛ.toIsSquareLattice (isEdgeOf_linkEdge hΛ.toIsPlacement hΓ) h
    hσ₀ hU o μ₀ p

/-- **Every term of a gauge theory with fermions on a placed lattice is dressed by the field on the
edges of the plane.** -/
theorem exists_dressedTerm [Fintype Pq] {Q : Type*} [Fintype Q] {Λ' : Finset (ℤ × ℤ)}
    {φ : P ≃ ↥Λ'} {pos : E ⊕ V → P} {b₀ d d' : ℕ} {Γ : Lattice P F}
    {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
    (hΛ : IsPlacedLattice Λ pl (φ ∘ pos) b₀ d) (hΓ : IsPlaneGraph φ Γ plaq ctr d')
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) {σ : P → ℂ}
    (hσ : ∀ x, σ x * σ x = 1) {f₀ : κ → ℕ} (hU : IsUnitaryLink b f₀ (linkU D) (linkUrev D))
    (o : κ) (μ₀ : m) (p : (Pq ⊕ E) ⊕ V) :
    ∃ Y Y', IsDressed Γ (positionParity κ σ pos q) (termFlips Γ Λ pos p)
        ((termFlips Γ Λ pos p).biUnion Γ.dressing) (fullTerm b bm Λ pl matter τ M M₁ p)
        (fullTermAdjoint b bm Λ pl matter τ M M₁ p) Y Y' ∧
      IsSiteTerm (fun x : κ × m ↦ f₀ x.1) (dressedVertexSites Λ pl pos p) Y Y'
        ((max (Fintype.card n) 1 : ℕ) : ℝ) (max (loopProducts (Fintype.card n)) 1) ∧
      ∀ i, ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i, Commute a.1 Y ∧ Commute a.1 Y' := by
  obtain ⟨Y, Y', h1, h2, h3⟩ := exists_dressedTerm_of_agree (b := b) hF hΛ hΓ h hσ hU o μ₀ p
  exact ⟨Y, Y', h1 σ hσ fun _ _ _ ↦ rfl, h2, h3⟩

end Terms

end MatterLattice

end YangMills

end LGT

end
