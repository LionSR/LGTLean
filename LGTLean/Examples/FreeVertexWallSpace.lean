/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexWalls

/-!
# The local operators and the translation on a ring

The setting is that of `LGTLean/Examples/FreeVertexWalls.lean`.

* `LGT.YangMills.MatterSites.wallSpace`: the gauge-invariant even operators on connected unions of
  stars, for the energies of both scales; they satisfy the hypotheses of the recursion above
  patterns (`LGT.YangMills.MatterSites.isPatternSpace_wall`).
* `LGT.YangMills.MatterSites.isEnergySymmetry_wall`: a symmetry of the lattice that preserves the
  sublattices is a symmetry of the energies of both scales.
* `LGT.YangMills.MatterSites.IsRing.isBalancedPair`: the two alternating states satisfy the
  hypotheses on two patterns that are different locally.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {Ji m₀ : ℝ} {s : V → Bool} {D₀ h W : ℝ}
  {x y : E ⊕ V → κ × Finset n} {X : Finset (E ⊕ V)}

/-! ### The spaces -/

variable (b Λ o u s m₀ Ji D₀ h W) in
/-- The gauge-invariant even operators that do not change an energy of either scale that is not
inside the set. -/
def wallSpaceUniv (r : V ↪ ℕ) : Finset (E ⊕ V) →
    Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :=
  letI := rankOrder r
  symmetricSpace (Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
    (Sum.elim freeSupport (scaleSupport Λ s))
    (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel Set.univ (freeSymmetries b Λ o)

variable (b Λ o u s m₀ Ji D₀ h W) in
/-- **The local operators at the second scale**, on connected unions of stars. -/
def wallSpace (r : V ↪ ℕ) : Finset (E ⊕ V) →
    Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :=
  classSpace (connectedUnions (fullStar Λ s)) (wallSpaceUniv b Λ o u Ji m₀ s D₀ h W r)

section Space

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D} {T : ι → lieAlgebra D} {ev : κ → ℝ} {c : ℝ}
  (r : V ↪ ℕ) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hb : IsLinkBasis μ hD hU T b ev o c)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))

include hb htr in
/-- **The spaces satisfy the hypotheses of the recursion above patterns.** -/
theorem isPatternSpace_wall :
    IsPatternSpace (Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
      (Sum.elim freeSupport (scaleSupport Λ s)) (wallSpace b Λ o u Ji m₀ s D₀ h W r) 0 := by
  let _ := rankOrder r
  have hsym := fun U hU' ↦ isNumberSymmetry_of_mem_freeSymmetries (Λ := Λ) hU hb htr (U := U) hU'
  have h1 : IsPatternSpace (Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
      (Sum.elim freeSupport (scaleSupport Λ s)) (wallSpaceUniv b Λ o u Ji m₀ s D₀ h W r) 0 := by
    refine isPatternSpace_symmetricSpace_zero (isOddOrder_vertexParity (fockSign V n) ∅)
      (fun _ _ _ _ _ ↦ Set.mem_univ _) (fun U hU' ↦ (hsym U hU').mem_unitary)
      (fun X hX A hA ↦ ((mem_symmetricSpace hX).1 hA).2.1) (fun i x y hxy ↦ ?_)
      fun U hU' i x y hxy ↦ ?_
    · rcases i with i | i
      · exact freeEnergy_congr i (hxy _ (Finset.mem_singleton_self _))
      · exact wallEnergy_congr i fun v hv ↦ by rw [hxy _ hv]
    · rcases i with i | i
      · exact (hsym U hU').freeEnergy_eq i hxy
      · exact wallEnergy_congr i fun v _ ↦ (hsym U hU').card_eq x y hxy v
  exact h1.classSpace fun X hX Y hY hXY ↦ union_mem_connectedUnions hX hY hXY

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The members of the spaces. -/
theorem mem_wallSpaceUniv {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)} :
    letI := rankOrder r
    A ∈ wallSpaceUniv b Λ o u Ji m₀ s D₀ h W r X ↔
      A ∈ fermionRegion (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel X ∧
        IsAdmissible (Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
          (Sum.elim freeSupport (scaleSupport Λ s)) X A ∧
        ∀ U ∈ freeSymmetries b Λ o, Commute U A := by
  let _ := rankOrder r
  exact mem_symmetricSpace (Set.mem_univ X)

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- They are local operators of the first scale. -/
theorem mem_freeSpace_of_wallSpace {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
    ConfigL2 (E ⊕ V) (κ × Finset n)} (hA : A ∈ wallSpace b Λ o u Ji m₀ s D₀ h W r X) :
    A ∈ freeSpace b Λ o u Ji m₀ s r X := by
  obtain ⟨h1, -, h2⟩ := (mem_wallSpaceUniv r).1 (classSpace_le X hA)
  exact (mem_freeSpace r).2 ⟨h1, h2⟩

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **The local operators of the first scale** on connected sets are local operators at the second
scale, on the unions of the stars that meet the sets. -/
theorem mem_wallSpace {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : A ∈ classSpace {X | IsConnectedIn (supportGraph (fullStar Λ s)) X}
      (freeSpace b Λ o u Ji m₀ s r) X) :
    A ∈ wallSpace b Λ o u Ji m₀ s D₀ h W r (starHull (fullStar Λ s) X) := by
  let _ := rankOrder r
  refine mem_classSpace_of_mem (fun X A hA ↦ ?_)
    (fun X hX ↦ starHull_mem_connectedUnions hX) hA
  obtain ⟨h1, h2⟩ := (mem_freeSpace r).1 hA
  have h3 : A ∈ fermionRegion (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel
      (starHull (fullStar Λ s) X) :=
    (fermionNet (isOddOrder_vertexParity (fockSign V n) ∅)).mono
      (subset_starHull exists_mem_fullStar X) h1
  refine (mem_wallSpaceUniv r).2 ⟨h3, ?_, h2⟩
  rintro (i | i) hi x y hxy
  · exact isAdmissible_of_mem_fermionRegion r h3 i hi x y hxy
  · refine wallEnergy_congr i fun v hv ↦ ?_
    by_contra h0
    exact hxy (apply_eq_zero_of_mem_fermionRegion h1 ⟨_, fun hX ↦ hi
      (scaleSupport_subset_starHull ⟨_, Finset.mem_inter.2 ⟨hv, hX⟩⟩), fun h ↦ h0 (by rw [h])⟩)

include hb htr in
/-- **The functions of the fluxes and of the numbers of the fermions in a set of the class** are
local operators. -/
theorem diagonal_mem_wallSpace (hX : X ∈ connectedUnions (fullStar Λ s))
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {e : (E ⊕ V → κ × Finset n) → ℂ} (hA : ∀ ψ x, A ψ x = e x * ψ x)
    (he : ∀ x y, (∀ g l, .inl l ∈ X → u g l (x (.inl l)).1 = u g l (y (.inl l)).1) →
      (∀ v, .inr v ∈ X → (x (.inr v)).2.card = (y (.inr v)).2.card) →
      (∀ c ∈ X, idleValue o ∅ c x = idleValue o ∅ c y) → e x = e y) :
    A ∈ wallSpace b Λ o u Ji m₀ s D₀ h W r X := by
  let _ := rankOrder r
  rw [wallSpace, classSpace_of_mem hX]
  refine diagonal_mem_symmetricSpace (Set.mem_univ _) hA (fun x y hxy ↦ ?_)
    fun U hU' x y hxy ↦ ?_
  · refine he x y (fun g l hl ↦ by rw [hxy _ hl]) (fun v hv ↦ by rw [hxy _ hv]) fun c hc ↦ ?_
    rcases c with l | v
    · change @ite ℂ ((x (.inl l)).2 = ∅) (Classical.propDecidable _) 1 (-1) =
        @ite ℂ ((y (.inl l)).2 = ∅) (Classical.propDecidable _) 1 (-1)
      rw [hxy _ hc]
    · change @ite ℂ ((x (.inr v)).1 = o) (Classical.propDecidable _) 1 (-1) =
        @ite ℂ ((y (.inr v)).1 = o) (Classical.propDecidable _) 1 (-1)
      rw [hxy _ hc]
  · have h1 := isNumberSymmetry_of_mem_freeSymmetries (Λ := Λ) (u := u) hU hb htr hU'
    exact he x y (fun g l _ ↦ h1.electric x y hxy g l) (fun v _ ↦ h1.card_eq x y hxy v)
      fun c _ ↦ h1.idle x y hxy c

end Space

/-! ### The translation -/

omit [LinearOrder n] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem isOff_of_eq {v w : V} (h : x (.inr v) = y (.inr w)) :
    isOff false x v = isOff false y w := by
  rw [isOff, isOff, h]

section Symmetry

variable (r : V ↪ ℕ) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}
  (hσ : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP) (hs : ∀ v, s (σV v) = s v)

include hU in
/-- The matrix elements of the symmetry. -/
theorem eq_of_fockSymmetry_ne_zero (hxy : fockSymmetry b Λ r σV σE (ketL2 y) x ≠ 0)
    (c : E ⊕ V) : x (MatterLattice.siteEquiv σV σE c) = y c := by
  rw [fockSymmetry_apply_eq r hU, ketL2_apply] at hxy
  by_contra h1
  exact hxy (by rw [ite_eq_right fun h2 ↦ h1 (congrFun h2 c), mul_zero])

include hσ hs

omit [Fintype V] [Fintype E] in
theorem fullEnd_symm (e : E) : fullEnd Λ s (σE e) = σV (fullEnd Λ s e) := by
  rw [fullEnd, fullEnd, hσ.src, hσ.dst, hs]; split_ifs <;> rfl

omit [Fintype V] [Fintype E] in
theorem freeEnd_symm (e : E) : freeEnd Λ s (σE e) = σV (freeEnd Λ s e) := by
  rw [freeEnd, freeEnd, hσ.src, hσ.dst, hs]; split_ifs <;> rfl

omit [Fintype V] in
/-- The numbers of the neighbours are carried along. -/
theorem fullNeighbours_symm {ν ν' : V → Bool} (hν : ∀ v, ν (σV v) = ν' v) (z : V) :
    fullNeighbours Λ s ν (σV z) = fullNeighbours Λ s ν' z := by
  refine (Finset.card_equiv σE fun e ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fullEnd_symm hσ hs,
    freeEnd_symm hσ hs, hν, σV.injective.eq_iff]

omit [Fintype V] in
/-- The supports of the energies of the second scale are carried along. -/
theorem scaleSupport_symm (i : V ⊕ V) : scaleSupport Λ s (Equiv.sumCongr σV σV i) =
    (scaleSupport Λ s i).map (MatterLattice.siteEquiv σV σE).toEmbedding := by
  rcases i with v | z
  · change ({.inr (σV v)} : Finset (E ⊕ V)) = ({.inr v} : Finset (E ⊕ V)).map _
    rw [Finset.map_singleton]
    rfl
  · change scaleStar Λ s (σV z) = (scaleStar Λ s z).map _
    have h1 := fullStar_map hσ hs z
    ext c
    rw [Finset.mem_map_equiv]
    have h2 := Finset.ext_iff.1 h1 c
    rw [Finset.mem_map_equiv] at h2
    rcases c with e | v
    · have h3 : (MatterLattice.siteEquiv σV σE).symm (.inl e) = .inl (σE.symm e) := rfl
      rw [h3]
      exact iff_of_false inl_notMem_scaleStar inl_notMem_scaleStar
    · have h3 : (MatterLattice.siteEquiv σV σE).symm (.inr v) = .inr (σV.symm v) := rfl
      rw [h3] at h2 ⊢
      rwa [inr_mem_fullStar, inr_mem_fullStar, ← inr_mem_scaleStar, ← inr_mem_scaleStar] at h2

include hU in
/-- **A symmetry of the lattice is a symmetry of the energies of both scales.** -/
theorem isEnergySymmetry_wall (hu : ∀ g e k, u g (σE e) k = u g e k) :
    PatternGap.IsEnergySymmetry
      (Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
      (Sum.elim freeSupport (scaleSupport Λ s)) (MatterLattice.siteEquiv σV σE)
      (Equiv.sumCongr (energyPerm σV σE) (Equiv.sumCongr σV σV)) (fockSymmetry b Λ r σV σE) := by
  have h1 := isEnergySymmetry_fockSymmetry (b := b) (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) r hU
    hs hu
  refine ⟨h1.mem_unitary, ?_, ?_⟩
  · rintro (i | i)
    exacts [h1.support i, scaleSupport_symm hσ hs i]
  · rintro (i | i) x y hxy
    · exact h1.energy i x y hxy
    · have h2 := eq_of_fockSymmetry_ne_zero r hU hxy
      have h3 : ∀ v, x (.inr (σV v)) = y (.inr v) := fun v ↦ h2 (.inr v)
      rcases i with v | z
      · change (if s (σV v) = false ∧ (x (.inr (σV v))).2.card ≠ 0 ∧
          (x (.inr (σV v))).2.card ≠ Fintype.card n then D₀ else 0) =
            if s v = false ∧ (y (.inr v)).2.card ≠ 0 ∧ (y (.inr v)).2.card ≠ Fintype.card n
              then D₀ else 0
        rw [hs, h3]
      · change (if s (σV z) = true then
            wallValue h W (fullNeighbours Λ s (isOff false x) (σV z)) else 0) =
          if s z = true then wallValue h W (fullNeighbours Λ s (isOff false y) z) else 0
        rw [hs, fullNeighbours_symm hσ hs (ν := isOff false x) (ν' := isOff false y)
          fun v ↦ isOff_of_eq (h3 v)]

end Symmetry

/-! ### The balanced pair -/

/-- The value `± 1`. -/
def fillSign (a : Bool) : ℝ := if a = true then 1 else -1

theorem abs_fillSign (a : Bool) : |fillSign a| = 1 := by cases a <;> simp [fillSign]

variable (Λ s) in
/-- The functions of the cells and of the stars: `± 1` for a vertex of `A` that is not empty or
empty, and `n_z - 1`. -/
def wallData (ν₀ : V → Bool) :
    BalanceData (E ⊕ V) (κ × Finset n) {v // s v = false} {z // s z = true} where
  cell v := {.inr v.val}
  d v x := fillSign (isOff false x v.val)
  sign v := fillSign (ν₀ v.val)
  star z := fullStar Λ s z.val
  g z x := (fullNeighbours Λ s (isOff false x) z.val : ℝ) - 1

theorem abs_card_sub_one_le {k : ℕ} (hk : k ≤ 2) : |(k : ℝ) - 1| ≤ 1 := by
  interval_cases k <;> norm_num

section Balance

variable [Nonempty n] {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}
  {e₁ e₂ : V → E} (hR : IsWallRing Λ s σV e₁ e₂)

include hR

omit [Nonempty n] [LinearOrder n] [Fintype n] [Fintype V] in
theorem IsWallRing.fullNeighbours_le (ν : V → Bool) {z : V} (hz : s z = true) :
    fullNeighbours Λ s ν z ≤ 2 := by
  obtain ⟨v, hv, rfl⟩ := hR.exists_eq z hz
  rw [hR.fullNeighbours_eq _ hv]
  split_ifs <;> omega

omit [Nonempty n] [LinearOrder n] in
/-- **The sum of the functions of the cells is that of the stars**: `∑_v d_v = ∑_z (n_z - 1)`. -/
theorem IsWallRing.sum_eq (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e)) (x : E ⊕ V → κ × Finset n) :
    ∑ v : {v // s v = false}, fillSign (isOff false x v.val) =
      ∑ z : {z // s z = true}, ((fullNeighbours Λ s (isOff false x) z.val : ℝ) - 1) := by
  let φ : {v // s v = false} → {z // s z = true} := fun v ↦
    ⟨fullEnd Λ s (e₁ v.val), s_fullEnd hs _⟩
  have hφ : Function.Bijective φ :=
    ⟨fun v v' h ↦ Subtype.ext (hR.injective _ _ v.property v'.property (congrArg Subtype.val h)),
      fun z ↦ by
        obtain ⟨v, hv, h⟩ := hR.exists_eq z.val z.property
        exact ⟨⟨v, hv⟩, Subtype.ext h⟩⟩
  rw [← hφ.sum_comp fun z ↦ (fullNeighbours Λ s (isOff false x) z.val : ℝ) - 1]
  let k : V → ℝ := fun v ↦ if isOff false x v = true then 1 else 0
  have h1 : ∀ v : {v // s v = false}, (fullNeighbours Λ s (isOff false x) (φ v).val : ℝ) - 1 =
      k v.val + k (σV v.val) - 1 := fun v ↦ by
    rw [show (φ v).val = fullEnd Λ s (e₁ v.val) from rfl, hR.fullNeighbours_eq _ v.property]
    push_cast
    rfl
  have h2 : ∀ v : {v // s v = false}, fillSign (isOff false x v.val) = 2 * k v.val - 1 := fun v ↦ by
    simp only [fillSign, k]
    split_ifs <;> norm_num
  have h3 : ∑ v : {v // s v = false}, k (σV v.val) = ∑ v : {v // s v = false}, k v.val :=
    Equiv.sum_comp (σV.subtypePerm fun v ↦ by rw [hR.sublattice]) fun v ↦ k v.val
  simp only [h1, h2]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, h3, ← Finset.mul_sum]
  ring

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D} {T : ι → lieAlgebra D} {ev : κ → ℝ} {c a₀ C J : ℝ}
  (r : V ↪ ℕ) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hb : IsLinkBasis μ hD hU T b ev o c)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)

include hb htr hm in
/-- **The alternating fillings of the arcs of a ring** satisfy the hypotheses on two patterns on
every small set, on the sets with fewer sites than `A` has vertices: `ν_X` alternates on `X`. The
number of the links at a vertex is at most `q`. The filling `ν₁` occurs in the data only. -/
theorem IsWallRing.isLocallyBalanced (hσ : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP) {q : ℕ}
    (hq : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q)
    (hD₀ : D₀ ≠ 0) (hh : 0 < h / 2) (hW : 0 < W - h / 2) (ν₁ : V → Bool)
    {ν : Finset (E ⊕ V) → V → Bool} (hν : ∀ X, X.card < Fintype.card {v // s v = false} →
      ∀ v, s v = false → (.inr v : E ⊕ V) ∈ X → (.inr (σV v) : E ⊕ V) ∈ X →
        ν X (σV v) = !ν X v) :
    IsLocallyBalanced (Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
      (Sum.elim freeSupport (scaleSupport Λ s)) (wallSpace b Λ o u Ji m₀ s D₀ h W r)
      (Fintype.card {v // s v = false}) (MatterLattice.siteEquiv σV σE)
      (fockSymmetry b Λ r σV σE) (fun X a ↦ alternatingState n E o s (ν X) a) (wallData Λ s ν₁)
      (σV.subtypePerm fun v ↦ by rw [hR.sublattice]) (σV.subtypePerm fun v ↦ by rw [hR.sublattice])
      (1 + q) (1 + 2 * q) := by
  have hs := hm.bipartite
  have happly : ∀ (a : Bool) (X : Finset (E ⊕ V)), X.card < Fintype.card {v // s v = false} →
      ∀ A ∈ wallSpace b Λ o u Ji m₀ s D₀ h W r X, ∀ x : E ⊕ V → κ × Finset n,
        (∀ i, Sum.elim freeSupport (scaleSupport Λ s) i ⊆ X →
          Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x = 0) →
        (∀ c ∈ X, x c = alternatingState n E o s (ν X) a c) →
        patternCut (Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
          (Sum.elim freeSupport (scaleSupport Λ s)) X (A (ketL2 x)) =
            A (ketL2 (alternatingState n E o s (ν X) a)) (alternatingState n E o s (ν X) a) •
              ketL2 x := fun a X hXc A hA x hx hxa ↦ by
    by_cases hX : X ∈ connectedUnions (fullStar Λ s)
    · obtain ⟨h1, h2, -⟩ := (mem_wallSpaceUniv r).1 (classSpace_le X hA)
      exact patternCut_apply_of_separates h1 h2 hx hxa fun y hyx hout hy ↦
        hR.exists_separates hm (hν X hXc) hD₀ hh hW hX hXc hx hy hyx hout
    · have h1 : A = 0 := by
        rwa [wallSpace, classSpace_of_notMem hX, Submodule.mem_bot] at hA
      subst h1
      refine Eq.trans (map_zero (patternCut _ _ X)) ?_
      simp
  have hdmem : ∀ v x, |fillSign (isOff (n := n) (κ := κ) (E := E) (V := V) false x v)| ≤ 1 :=
    fun v x ↦ (abs_fillSign _).le
  exact
    { energy_zero := fun X hXc _ a i hi ↦ hR.energy_alternatingState hm (hν X hXc) a i hi
      eq_or_eq := fun X hXc hX x hx ↦
        (hR.eq_or_eq_alternatingState hm (hν X hXc) hD₀ hh hW (mem_of_classSpace_ne_bot hX) hx).elim
          (fun h ↦ ⟨false, h⟩) fun h ↦ ⟨true, h⟩
      apply_eq := fun X hXc A hA a x hx hxa ↦ happly a X hXc A hA x hx hxa
      eq_of_no_cell := fun X _ hX hno e he ↦ by
        obtain ⟨Q, -, hQ⟩ := mem_of_classSpace_ne_bot hX
        rw [hQ] at he
        obtain ⟨z, hz, -⟩ := Finset.mem_biUnion.1 he
        obtain ⟨v, hv, hvz⟩ := hR.exists_free_mem hs z
        exact absurd (Finset.singleton_subset_iff.2 (hQ ▸ Finset.mem_biUnion.2 ⟨z, hz, hvz⟩))
          (hno ⟨v, hv⟩)
      d_mul_self := fun X _ _ v _ ↦ by
        change fillSign (isOff false (alternatingState n E o s (ν X) false) v.val) *
          fillSign (isOff false (alternatingState n E o s (ν X) false) v.val) = 1
        cases isOff false (alternatingState (κ := κ) n E o s (ν X) false) v.val <;> simp [fillSign]
      d_true := fun X _ _ v _ ↦ by
        change fillSign (isOff false (alternatingState n E o s (ν X) true) v.val) =
          -fillSign (isOff false (alternatingState n E o s (ν X) false) v.val)
        rw [isOff_alternatingState v.property, isOff_alternatingState v.property]
        cases ν X v.val <;> simp [fillSign]
      map_pattern := fun X a ↦ by
        obtain ⟨z, hz, h1⟩ := fockSymmetry_ketL2 (b := b) (Λ := Λ) (σV := σV) (σE := σE) r hU
          (alternatingState (κ := κ) n E o s (ν X) a ∘ (MatterLattice.siteEquiv σV σE).symm)
        refine ⟨_, z, hz, Eq.trans (congrArg _ (congrArg _ (funext fun c ↦ ?_))) h1⟩
        exact (congrArg _ ((MatterLattice.siteEquiv σV σE).symm_apply_apply c)).symm
      one_mem := fun X hX ↦ diagonal_mem_wallSpace r hU hb htr (mem_of_classSpace_ne_bot hX)
        (e := fun _ ↦ 1) (fun ψ x ↦ (one_mul _).symm) fun _ _ _ _ _ ↦ rfl
      cell_mem := fun X hX v hv ↦ diagonal_mem_wallSpace r hU hb htr
        (mem_of_classSpace_ne_bot hX) (unitDiagonal_apply (hdmem v.val)) fun x y _ h2 _ ↦ by
          rw [show (wallData Λ s ν₁).d v x = fillSign (isOff false x v.val) from rfl,
            show (wallData Λ s ν₁).d v y = fillSign (isOff false y v.val) from rfl,
            isOff_congr (h2 v.val (Finset.singleton_subset_iff.1 hv))]
      cell_nonempty := fun v ↦ Finset.singleton_nonempty _
      abs_d_le := fun v x ↦ hdmem v.val x
      d_local := fun v x y hxy ↦ congrArg fillSign
        (isOff_congr (by rw [hxy _ (Finset.mem_singleton_self _)]))
      cell_map := fun v ↦ by
        change ({.inr (σV v.val)} : Finset (E ⊕ V)) = ({.inr v.val} : Finset (E ⊕ V)).map _
        rw [Finset.map_singleton]
        rfl
      d_map := fun v x y hxy ↦ congrArg fillSign (isOff_of_eq
        (eq_of_fockSymmetry_ne_zero r hU hxy (.inr v.val)))
      transitive := fun v w ↦ by
        obtain ⟨k, hk⟩ := hR.transitive v.val w.val v.property w.property
        refine ⟨k, Subtype.ext ?_⟩
        rw [← hk]
        clear hk
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
      sum_eq := hR.sum_eq hs
      abs_g_le := fun z x ↦ abs_card_sub_one_le (hR.fullNeighbours_le _ z.property)
      star_mem := fun z ↦ diagonal_mem_wallSpace r hU hb htr (star_mem_connectedUnions z.val)
        (unitDiagonal_apply fun x ↦ abs_card_sub_one_le (hR.fullNeighbours_le _ z.property))
        fun x y _ h2 _ ↦ by
          have h3 : fullNeighbours Λ s (isOff false x) z.val =
              fullNeighbours Λ s (isOff false y) z.val := by
            refine congrArg Finset.card (Finset.filter_congr fun e _ ↦ and_congr_right fun he ↦ ?_)
            rw [isOff_congr (h2 (freeEnd Λ s e) (inr_mem_fullStar.2 (.inr ⟨e, he, rfl⟩)))]
          rw [show (wallData Λ s ν₁).g z x =
              (fullNeighbours Λ s (isOff false x) z.val : ℝ) - 1 from rfl,
            show (wallData Λ s ν₁).g z y =
              (fullNeighbours Λ s (isOff false y) z.val : ℝ) - 1 from rfl, h3]
      g_eq_zero := fun z x hx ↦ by
        obtain ⟨v, hv, h1⟩ := hR.exists_eq z.val z.property
        have h2 := hx (.inr (.inr z.val)) Finset.subset_union_left
        change wallEnergy Λ s D₀ h W (.inr z.val) x = 0 at h2
        change (fullNeighbours Λ s (isOff false x) z.val : ℝ) - 1 = 0
        rw [← h1] at h2 ⊢
        rw [hR.wallEnergy_eq hs hv] at h2
        have h3 := eq_not_of_wallValue hh hW h2
        rw [hR.fullNeighbours_eq _ hv, h3]
        cases isOff false x v <;> simp
      star_map := fun z ↦ fullStar_map hσ hR.sublattice z.val
      g_map := fun z x y hxy ↦ by
        change (fullNeighbours Λ s (isOff false x) (σV z.val) : ℝ) - 1 =
          (fullNeighbours Λ s (isOff false y) z.val : ℝ) - 1
        rw [fullNeighbours_symm hσ hR.sublattice (ν := isOff false x) (ν' := isOff false y)
          fun v ↦ isOff_of_eq (eq_of_fockSymmetry_ne_zero r hU hxy (.inr v))]
      star_card := fun z ↦ card_fullStar_le hq z.val
      star_count := fun e ↦ by
        refine le_trans ?_ (card_fullStars_le (s := s) hq e)
        refine Finset.card_le_card_of_injOn Subtype.val (fun z hz ↦ ?_)
          Subtype.val_injective.injOn
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2⟩ }

omit hR in
include hU in
omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [Nonempty n] in
/-- The translation exchanges the two alternating states. -/
theorem IsRing.map_alternatingState {ν₀ : V → Bool} (hR : IsRing Λ s σV e₁ e₂ ν₀) (a : Bool) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
    fockSymmetry b Λ r σV σE (ketL2 (alternatingState n E o s ν₀ a)) =
      z • ketL2 (alternatingState n E o s ν₀ (!a)) := by
  have h1 : alternatingState (κ := κ) n E o s ν₀ a =
      alternatingState n E o s ν₀ (!a) ∘ MatterLattice.siteEquiv σV σE := by
    funext c
    rcases c with e | v
    · rfl
    · change (o, fill n (s v || (ν₀ v ^^ a))) = (o, fill n (s (σV v) || (ν₀ (σV v) ^^ !a)))
      cases hv : s v
      · rw [hR.sublattice, hv, hR.alternating v hv]
        cases ν₀ v <;> cases a <;> rfl
      · rw [hR.sublattice, hv, Bool.true_or, Bool.true_or]
  rw [h1]
  exact fockSymmetry_ketL2 r hU _

omit hR in
include hb htr hm in
/-- **The two alternating states satisfy the hypotheses on two patterns that are different
locally**, on the sets with fewer sites than `A` has vertices. The number of the links at a vertex
is at most `q`. -/
theorem IsRing.isBalancedPair {ν₀ : V → Bool} (hR : IsRing Λ s σV e₁ e₂ ν₀)
    (hσ : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP) {q : ℕ}
    (hq : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q)
    (hD₀ : D₀ ≠ 0) (hh : 0 < h / 2) (hW : 0 < W - h / 2) :
    IsBalancedPair (Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
      (Sum.elim freeSupport (scaleSupport Λ s)) (wallSpace b Λ o u Ji m₀ s D₀ h W r)
      (Fintype.card {v // s v = false}) (MatterLattice.siteEquiv σV σE)
      (fockSymmetry b Λ r σV σE) (alternatingState n E o s ν₀ false)
      (alternatingState n E o s ν₀ true) (wallData Λ s ν₀)
      (σV.subtypePerm fun v ↦ by rw [hR.sublattice]) (σV.subtypePerm fun v ↦ by rw [hR.sublattice])
      (1 + q) (1 + 2 * q) := by
  have hL := hR.isLocallyBalanced r hU hb htr hm hσ hq hD₀ hh hW ν₀ (ν := fun _ ↦ ν₀)
    fun _ _ v hv _ _ ↦ hR.alternating v hv
  exact
    { energy_zero := fun i ↦ hR.energy_alternatingState hm (X := Finset.univ)
        (fun v hv _ _ ↦ hR.alternating v hv) false i (Finset.subset_univ _)
      energy_one := fun i ↦ hR.energy_alternatingState hm (X := Finset.univ)
        (fun v hv _ _ ↦ hR.alternating v hv) true i (Finset.subset_univ _)
      eq_or_eq := fun X hXc hX x hx ↦ by
        obtain ⟨a, ha⟩ := hL.eq_or_eq X hXc hX x hx
        cases a
        exacts [.inl ha, .inr ha]
      apply_zero := fun X hXc A hA x hx hxa ↦ hL.apply_eq X hXc A hA false x hx hxa
      apply_one := fun X hXc A hA x hx hxa ↦ hL.apply_eq X hXc A hA true x hx hxa
      eq_of_no_cell := fun X hX hno e he ↦ by
        obtain ⟨Q, -, hQ⟩ := mem_of_classSpace_ne_bot hX
        rw [hQ] at he
        obtain ⟨z, hz, -⟩ := Finset.mem_biUnion.1 he
        obtain ⟨v, hv, hvz⟩ := hR.exists_free_mem hm.bipartite z
        exact absurd (Finset.singleton_subset_iff.2 (hQ ▸ Finset.mem_biUnion.2 ⟨z, hz, hvz⟩))
          (hno ⟨v, hv⟩)
      map_zero := hR.map_alternatingState r hU false
      map_one := hR.map_alternatingState r hU true
      d_zero := fun v ↦ by
        change fillSign (isOff false (alternatingState n E o s ν₀ false) v.val) = _
        rw [isOff_alternatingState v.property, Bool.xor_false]
        rfl
      d_one := fun v ↦ by
        change fillSign (isOff false (alternatingState n E o s ν₀ true) v.val) =
          -fillSign (ν₀ v.val)
        rw [isOff_alternatingState v.property]
        cases ν₀ v.val <;> simp [fillSign]
      sign_mul_self := fun v ↦ by
        change fillSign _ * fillSign _ = 1
        cases ν₀ v.val <;> simp [fillSign]
      sign_map := fun v ↦ by
        change fillSign (ν₀ (σV v.val)) = -fillSign (ν₀ v.val)
        rw [hR.alternating _ v.property]
        cases ν₀ v.val <;> simp [fillSign]
      one_mem := hL.one_mem
      cell_mem := hL.cell_mem
      cell_nonempty := hL.cell_nonempty
      abs_d_le := hL.abs_d_le
      d_local := hL.d_local
      cell_map := hL.cell_map
      d_map := hL.d_map
      transitive := hL.transitive
      sum_eq := hL.sum_eq
      abs_g_le := hL.abs_g_le
      star_mem := hL.star_mem
      g_eq_zero := hL.g_eq_zero
      star_map := hL.star_map
      g_map := hL.g_map
      star_card := hL.star_card
      star_count := hL.star_count }

end Balance

end MatterSites

end YangMills

end LGT

end
