/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexVacuum
import LGTLean.Examples.FreeVertexWallSpace

/-!
# The Hamiltonian on a ring as energies of walls and small terms

Fermions with a free sublattice `A` on a ring, `LGTLean/Examples/FreeVertexWalls.lean`, without
plaquettes, for a gauge group whose centre contains a primitive `N`-th root of unity, `N ≥ 3`,
with a chemical potential `ξ`. Suppose that the energies of the fillings in the orders two to four
are, with the chemical potential,

`Φ(ν) - ξ N K(ν) = const + ∑_z w(n_z)`, `w(0) = h / 2`, `w(1) = 0`, `w(2) = W - h / 2`,

`n_z` the number of the full neighbours of the vertex `z` of the other sublattice.

`LGT.YangMills.MatterSites.exists_wall_terms`: **after a unitary transformation the Hamiltonian is
on the gauge-invariant states the sum of the energies of the first scale, the energies of the walls
and small local terms**, which are invariant under the translation. The terms are small if those of
the fifth order are small compared to `J₂ ≤ min(h / 2, W - h / 2)`. The number of the free vertices
may be odd.

The energies `D₀` that `LGT.YangMills.MatterSites.wallEnergy` gives to the vertices of `A` that are
neither empty nor full do not occur in the Hamiltonian. On the gauge-invariant states such a vertex
has flux on one of its links, so there the sum of these energies is a sum of local operators that
vanish without flux (`LGT.YangMills.MatterSites.sum_partialTerm_apply`), and it is subtracted.
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum LGT.UniformTrotter
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-- **The bound of a function of the configuration relative to the energy**, if the function is
bounded by the energy inside the set. -/
theorem hasEnergyColumn_mulOp {𝔼 κ B : Type*} [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
    {I : B → Finset 𝔼} {J v : ℝ} {X : Finset 𝔼} {f : (𝔼 → κ) → ℝ} {c : ℝ} (hc : ∀ x, |f x| ≤ c)
    (hv : 0 ≤ v) (hJ : 0 ≤ J) (hf : ∀ x, |f x| ≤ v * max (labelEnergy (energyLabel h I X x)) J) :
    HasEnergyColumn h I J X (mulOp f c hc) v := by
  classical
  intro l F
  have h0 : 0 ≤ v * max (labelEnergy l) J := mul_nonneg hv (hJ.trans (le_max_right _ _))
  have h1 : ∀ k, (1 : (B → ℝ) → ℝ) k * ‖labelCut (energyLabel h I X) k *
      (mulOp f c hc : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) * labelCut (energyLabel h I X) l‖ ≤
        if k = l then v * max (labelEnergy l) J else 0 := fun k ↦ by
    have hel : ∀ (ψ : ConfigL2 𝔼 κ) x, (labelCut (energyLabel h I X) k *
        (mulOp f c hc : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) * labelCut (energyLabel h I X) l) ψ x =
          if energyLabel h I X x = k ∧ energyLabel h I X x = l then (f x : ℂ) * ψ x else 0 :=
      fun ψ x ↦ by
        change labelCut (energyLabel h I X) k (mulOp f c hc (labelCut _ l ψ)) x = _
        rw [labelCut_apply, ite_and]
        refine if_congr Iff.rfl ?_ rfl
        change (f x : ℂ) * labelCut (energyLabel h I X) l ψ x = _
        rw [labelCut_apply]
        split_ifs
        exacts [rfl, mul_zero _]
    rw [Pi.one_apply, one_mul]
    split_ifs with hk
    · subst hk
      have hg : ∀ x, |if energyLabel h I X x = k then f x else 0| ≤ v * max (labelEnergy k) J :=
        fun x ↦ by
          split_ifs with hx
          · rw [← hx]; exact hf x
          · rwa [abs_zero]
      have h2 : labelCut (energyLabel h I X) k * (mulOp f c hc : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) *
          labelCut (energyLabel h I X) k = mulOp _ _ hg :=
        ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
          rw [hel]
          change _ = ((if energyLabel h I X x = k then f x else 0 : ℝ) : ℂ) * ψ x
          by_cases hx : energyLabel h I X x = k
          · rw [ite_eq_left ⟨hx, hx⟩, ite_eq_left hx]
          · rw [ite_eq_right fun h2 ↦ hx h2.1, ite_eq_right hx]
            simp)
      rw [h2]
      exact norm_mulOp_le _ _ hg h0
    · refine le_of_eq (norm_eq_zero.2 (ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)))
      rw [hel, ite_eq_right fun h2 ↦ hk (h2.1.symm.trans h2.2)]
      rfl
  refine (Finset.sum_le_sum fun k _ ↦ h1 k).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  exacts [le_rfl, h0]

end PatternGap

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- The energies of the second scale are not negative. -/
theorem wallEnergy_nonneg {n κ V E : Type*} [Fintype n] [DecidableEq V] [Fintype E]
    {Λ : Lattice V E} {s : V → Bool} {D₀ h W : ℝ} (hJ₂ : 0 ≤ D₀) (hh : D₀ ≤ h / 2)
    (hW : D₀ ≤ W - h / 2) (i : V ⊕ V) (x : E ⊕ V → κ × Finset n) :
    0 ≤ wallEnergy Λ s D₀ h W i x := by
  classical
  rcases wallEnergy_eq_zero_or_le le_rfl hh hW i x with h1 | h1
  exacts [h1.ge, hJ₂.trans h1]

section Partial

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {Ji m₀ : ℝ} {s : V → Bool} {D₀ h W J₂ : ℝ}

variable (Λ s) in
/-- The union of the stars at a vertex. -/
def vertexHull (v : V) : Finset (E ⊕ V) := starHull (fullStar Λ s) {.inr v}

open Classical in
variable (Λ o u s m₀ Ji D₀) in
/-- **The energy of a vertex of `A` that is neither empty nor full, if there is an energy of the
first scale near it**, with the opposite sign. -/
def partialEnergy (v : V) (x : E ⊕ V → κ × Finset n) : ℝ :=
  if (s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧ (x (.inr v)).2.card ≠ Fintype.card n) ∧
    energyLabel (freeEnergy o u s m₀ Ji) freeSupport (vertexHull Λ s v) x ≠ 0 then -D₀ else 0

theorem abs_partialEnergy_le (v : V) (x : E ⊕ V → κ × Finset n) :
    |partialEnergy Λ o u Ji m₀ s D₀ v x| ≤ |D₀| := by
  rw [partialEnergy]
  split_ifs
  exacts [(abs_neg D₀).le, by simp]

variable (Λ o u s m₀ Ji D₀) in
/-- The operator of the vertex `v`. -/
def partialOp (v : V) : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  mulOp (partialEnergy Λ o u Ji m₀ s D₀ v) |D₀| (abs_partialEnergy_le v)

variable (n Λ o u s m₀ Ji D₀) in
/-- **The terms that compensate the energies of the vertices that are neither empty nor full.** -/
def partialTerm : OpFamily (E ⊕ V) (κ × Finset n) := fun Y ↦
  ∑ v with vertexHull Λ s v = Y, partialOp Λ o u Ji m₀ s D₀ v


variable [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D} {T : ι → lieAlgebra D} {ev : κ → ℝ} {c a₀ C J : ℝ}
  (r : V ↪ ℕ) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hb : IsLinkBasis μ hD hU T b ev o c)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)

omit [LinearOrder n] in
theorem inr_mem_vertexHull (v : V) : (.inr v : E ⊕ V) ∈ vertexHull Λ s v :=
  subset_starHull exists_mem_fullStar _ (Finset.mem_singleton_self _)

theorem isSelfAdjoint_partialTerm (Y : Finset (E ⊕ V)) :
    IsSelfAdjoint (partialTerm (κ := κ) n Λ o u Ji m₀ s D₀ Y) :=
  isSelfAdjoint_sum _ fun _ _ ↦ isSelfAdjoint_mulOp _ _ _

include hb htr hm in
omit [Nonempty n] in
/-- The terms are local operators, with the size `|D₀| / J`: they vanish where there is no energy
of the first scale. -/
theorem isBoundedFamily_partialTerm (hJ₂ : 0 ≤ J₂) :
    IsBoundedFamily (Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
      (Sum.elim freeSupport (scaleSupport Λ s)) J₂ (wallSpace b Λ o u Ji m₀ s D₀ h W r)
      (partialTerm n Λ o u Ji m₀ s D₀) fun Y ↦ ∑ v with vertexHull Λ s v = Y, |D₀| / J := by
  classical
  have hJ := hm.pos
  have h0 : 0 ≤ |D₀| / J := div_nonneg (abs_nonneg _) hJ.le
  refine ⟨fun Y ↦ Submodule.sum_mem _ fun v hv ↦ ?_, fun Y ↦ Finset.sum_nonneg fun _ _ ↦ h0,
    fun Y ↦ ?_⟩
  · have hY := (Finset.mem_filter.1 hv).2
    rw [← hY]
    refine diagonal_mem_wallSpace r hU hb htr (starHull_mem_connectedUnions
      (isConnectedIn_singleton _ _)) (e := fun x ↦ (partialEnergy Λ o u Ji m₀ s D₀ v x : ℂ))
        (fun ψ x ↦ rfl) fun x y h1 h2 h3 ↦ ?_
    have h4 : energyLabel (freeEnergy (n := n) o u s m₀ Ji) freeSupport (vertexHull Λ s v) x =
        energyLabel (freeEnergy o u s m₀ Ji) freeSupport (vertexHull Λ s v) y := funext fun i ↦ by
      rw [energyLabel, energyLabel]
      split_ifs with hi
      swap
      · rfl
      have hi' : freeSite i ∈ vertexHull Λ s v := Finset.singleton_subset_iff.1 hi
      rcases i with ⟨e, g⟩ | w | c
      · exact h1 g e hi'
      · simp only [freeEnergy, h2 w hi']
      · simp only [freeEnergy, h3 c hi']
    have h5 : partialEnergy Λ o u Ji m₀ s D₀ v x = partialEnergy Λ o u Ji m₀ s D₀ v y := by
      simp only [partialEnergy, h4, h2 v (inr_mem_vertexHull v)]
    rw [h5]
  · refine (HasColumn.sum (fun _ ↦ zero_le_one) (Finset.univ.filter fun v ↦ vertexHull Λ s v = Y)
      (W := fun _ l ↦ |D₀| / J * max (labelEnergy l) J₂) fun v hv ↦ ?_).mono
        fun l ↦ le_of_eq (Finset.sum_mul _ _ _).symm
    rw [← (Finset.mem_filter.1 hv).2]
    refine hasEnergyColumn_mulOp (abs_partialEnergy_le v) h0 hJ₂ fun x ↦ ?_
    rw [partialEnergy]
    split_ifs with hx
    swap
    · rw [abs_zero]
      exact mul_nonneg h0 (hJ₂.trans (le_max_right _ _))
    rw [abs_neg]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.2
    have hi1 : freeSupport i ⊆ vertexHull Λ s v := by
      by_contra h1
      exact hi (ite_eq_right h1)
    have hi2 : freeEnergy o u s m₀ Ji i x ≠ 0 := by
      rwa [energyLabel, ite_eq_left hi1] at hi
    have hi3 : J ≤ freeEnergy o u s m₀ Ji i x := (hm.eq_zero_or_le i x).resolve_left hi2
    have h1 : J ≤ labelEnergy (energyLabel (Sum.elim (freeEnergy (n := n) o u s m₀ Ji)
        (wallEnergy Λ s D₀ h W)) (Sum.elim freeSupport (scaleSupport Λ s))
          (vertexHull Λ s v) x) := by
      have h2 : |energyLabel (Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
          (Sum.elim freeSupport (scaleSupport Λ s)) (vertexHull Λ s v) x (.inl i)| =
            freeEnergy o u s m₀ Ji i x := by
        rw [energyLabel]
        exact (congrArg abs (ite_eq_left hi1)).trans (abs_of_nonneg (hm.nonneg i x))
      refine hi3.trans (h2.symm.le.trans ?_)
      exact Finset.single_le_sum (f := fun j ↦ |energyLabel (Sum.elim (freeEnergy (n := n) o u s m₀
        Ji) (wallEnergy Λ s D₀ h W)) (Sum.elim freeSupport (scaleSupport Λ s))
          (vertexHull Λ s v) x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (Sum.inl i))
    calc |D₀| = |D₀| / J * J := (div_mul_cancel₀ _ hJ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) h0

omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The weight of the terms. -/
theorem hasWeight_partialTerm {q : ℕ}
    (hq : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) {a : ℝ}
    (ha : 0 ≤ a) : HasWeight 1 (fun Y ↦ ∑ v with vertexHull Λ s v = Y, a)
      (((1 + q) * (1 + 2 * q) : ℕ) * Real.exp (1 * ((1 + 2 * q) * (1 + q) : ℕ)) * a) := by
  refine hasWeight_termFamily (fun v ↦ ?_) (fun c ↦ ?_) zero_le_one ha
  · have h1 := card_starHull_le (card_fullStar_le (s := s) hq) (card_fullStars_le (s := s) hq)
      ({.inr v} : Finset (E ⊕ V))
    rwa [Finset.card_singleton, mul_one] at h1
  · obtain ⟨S, hS, h1⟩ := exists_near_of_mem_starHull (card_fullStar_le (s := s) hq)
      (card_fullStars_le (s := s) hq) c
    refine le_trans (Finset.card_le_card_of_injOn (Sum.inr : V → E ⊕ V) (fun v hv ↦ ?_)
      Sum.inr_injective.injOn) hS
    obtain ⟨c', h2, h3⟩ := h1 _ (Finset.mem_filter.1 hv).2
    rwa [Finset.mem_singleton.1 h3] at h2

include hU in
omit [Nonempty n] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The terms are invariant under the symmetries of the lattice. -/
theorem conjFamily_partialTerm {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}
    (hσ : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP) (hs : ∀ v, s (σV v) = s v)
    (hu : ∀ g e k, u g (σE e) k = u g e k) :
    conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE)
      (partialTerm n Λ o u Ji m₀ s D₀) = partialTerm n Λ o u Ji m₀ s D₀ := funext fun Y ↦ by
  classical
  have hW := isEnergySymmetry_fockSymmetry (b := b) (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) r hU
    hs hu
  have hhull : ∀ v, vertexHull Λ s (σV v) =
      (vertexHull Λ s v).map (MatterLattice.siteEquiv σV σE).toEmbedding := fun v ↦ by
    have h1 := starHull_map (fullStar_map hσ hs) ({.inr v} : Finset (E ⊕ V))
    rw [Finset.map_singleton] at h1
    exact h1
  change fockSymmetry b Λ r σV σE * (∑ v with vertexHull Λ s v =
    Y.map (MatterLattice.siteEquiv σV σE).symm.toEmbedding, partialOp Λ o u Ji m₀ s D₀ v) *
      star (fockSymmetry b Λ r σV σE) = ∑ v with vertexHull Λ s v = Y, partialOp Λ o u Ji m₀ s D₀ v
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_equiv σV (fun v ↦ ?_) fun v _ ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhull]
    constructor
    · intro h1; rw [h1, map_perm_symm]
    · rintro rfl; rw [map_symm_perm]
  · refine fockSymmetry_conj_diagonal r hU (e := fun x ↦ (partialEnergy Λ o u Ji m₀ s D₀ v x : ℂ))
      (e' := fun x ↦ (partialEnergy Λ o u Ji m₀ s D₀ (σV v) x : ℂ)) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) fun x ↦ congrArg _ ?_
    have h1 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport (vertexHull Λ s (σV v)) x = 0 ↔
        energyLabel (freeEnergy o u s m₀ Ji) freeSupport (vertexHull Λ s v)
          (x ∘ MatterLattice.siteEquiv σV σE) = 0 := by
      obtain ⟨z, hz, h2⟩ := fockSymmetry_ketL2 (b := b) (Λ := Λ) (σV := σV) (σE := σE) r hU x
      have h3 : fockSymmetry b Λ r σV σE (ketL2 (x ∘ MatterLattice.siteEquiv σV σE)) x ≠ 0 := by
        rw [h2]
        change z * ketL2 x x ≠ 0
        rw [ketL2_apply, ite_eq_left rfl, mul_one]
        exact norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
      have h4 := hW.energyLabel_eq (vertexHull Λ s (σV v)) h3
      rw [hhull, map_symm_perm] at h4
      rw [hhull]
      constructor
      · intro h5
        funext i
        rw [← h4 i, h5]
        rfl
      · intro h5
        funext i
        obtain ⟨i, rfl⟩ := (energyPerm σV σE).surjective i
        rw [h4 i, h5]
        rfl
    simp only [partialEnergy, ne_eq, h1, hs]
    rfl

include hU hb hm in
/-- **On the gauge-invariant states the terms are the energies of the vertices that are neither
empty nor full**, with the opposite sign: such a vertex has flux on one of its links. -/
theorem sum_partialTerm_apply {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (x : E ⊕ V → κ × Finset n) : (∑ Y, partialTerm n Λ o u Ji m₀ s D₀ Y) ψ x =
      ((-∑ v, if s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧ (x (.inr v)).2.card ≠ Fintype.card n
        then D₀ else 0 : ℝ) : ℂ) * ψ x := by
  classical
  have h1 : ∑ Y, partialTerm (κ := κ) n Λ o u Ji m₀ s D₀ Y = ∑ v, partialOp Λ o u Ji m₀ s D₀ v :=
    Finset.sum_fiberwise _ _ _
  rw [h1, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, ← Finset.sum_neg_distrib,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change (partialEnergy Λ o u Ji m₀ s D₀ v x : ℂ) * ψ x = _
  by_cases h0 : ψ x = 0
  · rw [h0, mul_zero, mul_zero]
  by_cases hv : s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧ (x (.inr v)).2.card ≠ Fintype.card n
  swap
  · rw [partialEnergy, ite_eq_right fun h2 ↦ hv h2.1, ite_eq_right hv, neg_zero]
  have h2 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport (vertexHull Λ s v) x ≠ 0 := fun h3 ↦ by
    have h4 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport
        (withLinks Λ ({.inr v} : Finset (E ⊕ V))) x = 0 :=
      energyLabel_eq_zero_iff.2 fun i hi ↦ energyLabel_eq_zero_iff.1 h3 i
        (hi.trans (withLinks_subset_starHull _))
    have h5 : (x (.inr v)).2 = fill n (s v || fillingOf x v) := congrArg Prod.snd
      (eq_fillingState_of_mem hm hU hb hζ hz₀ hψ h0 h4 (Finset.mem_singleton_self _))
    obtain ⟨-, h6, h7⟩ := hv
    rw [h5] at h6 h7
    revert h6 h7
    cases (s v || fillingOf x v) <;> simp [fill]
  rw [partialEnergy, ite_eq_left ⟨hv, h2⟩, ite_eq_left hv]

end Partial

/-- **The Hamiltonian on a ring as energies of walls and small terms.** See the module docstring.
For every size `a₃` there are `a₁, c₀`, which depend on the number `N`, the largest number `q` of
links at a vertex, and `a₃`. The hypotheses are:

* a lattice without plaquettes and a symmetry of it that preserves the sublattices, the hopping
  amplitudes, not only their moduli, and the electric energies;
* couplings that are a bounded family of the size `a ≤ a₁` with the exponential weight `c₀`;
* `N |ξ| ≤ a₁ J`, `0 < J₂ ≤ a₁ J`, `a⁵ J ≤ a₁ J₂` and `J₂ ≤ min(h / 2, W - h / 2)`;
* the form of the energies of the fillings. -/
theorem exists_wall_terms {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (hN : 3 ≤ Fintype.card n) (q : ℕ) {a₃ : ℝ} (ha₃ : 0 < a₃) :
    ∃ a₁ c₀ : ℝ, 0 < a₁ ∧ 0 ≤ c₀ ∧ a₁ ≤ 1 / 10 ^ 4 ∧ ∀ {V E P : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [IsEmpty P] {Λ : Lattice V E}
      {u : Bool → E → κ → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
      {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ)
      (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J),
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) →
      ∀ {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P},
      MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP → (∀ v, s (σV v) = s v) →
      (∀ g e k, u g (σE e) k = u g e k) → (∀ e, t (σE e) = t e) →
      ∀ {τ : Finset (E ⊕ V) → ℝ} {a : ℝ},
      IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
        (∑ i, couplingFamily b Λ plaq β t r i) τ → HasWeight c₀ τ a → 0 ≤ a → a ≤ a₁ →
      ∀ {ξ J₂ h W e₀ : ℝ}, Fintype.card n * |ξ| ≤ a₁ * J → 0 < J₂ → J₂ ≤ a₁ * J →
      J₂ ≤ h / 2 → J₂ ≤ W - h / 2 → a ^ 5 * J ≤ a₁ * J₂ →
      (∀ ν : V → Bool, fillingEnergy b plaq β t r hm ν - ξ * (Fintype.card n * fullNumber s ν) =
        e₀ + ∑ z, if s z = true then wallValue h W (fullNeighbours Λ s ν z) else 0) →
      ∃ (U T₁ Q : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
        (Vt : OpFamily (E ⊕ V) (κ × Finset n)) (v : Finset (E ⊕ V) → ℝ),
        IsBoundedFamily (Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W))
          (Sum.elim freeSupport (scaleSupport Λ s)) J₂ (wallSpace b Λ o u Ji m₀ s J₂ h W r) Vt v ∧
        (∀ Y, IsSelfAdjoint (Vt Y)) ∧
        conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE) Vt = Vt ∧
        HasWeight 1 v a₃ ∧
        IsEquivalent (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x) U
          (∑ i, quarkTerm b Λ plaq β t r i + Q) T₁ ∧
        IsNearlyLocal (freeSpace b Λ o u Ji m₀ s r) (7 * a) U ∧
        (∀ F : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n)),
          IsClosed (F : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) →
          (∀ X, ∀ A ∈ freeSpace b Λ o u Ji m₀ s r X, ∀ ψ ∈ F, A ψ ∈ F) →
          (∀ ψ ∈ F, U ψ ∈ F) ∧ ∀ ψ ∈ F, star U ψ ∈ F) ∧
        (∀ (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) (x : E ⊕ V → κ × Finset n),
          ((∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ) : ℝ) : ℂ) * ψ x +
            (∑ i, quarkTerm b Λ plaq β t r i) ψ x =
          ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x +
            (∑ i, quarkTerm b Λ plaq β t r i + Q) ψ x + ((0 : ℝ) : ℂ) * ψ x) ∧
        ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
          ∀ x, ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x + T₁ ψ x =
            ((∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x : ℝ) : ℂ) * ψ x +
              (∑ Y, Vt Y) ψ x + e₀ * ψ x := by
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁', H₁⟩ := exists_scaled_terms_of hb hUl hζ hz₀ hN
    ((1 + 2 * q) * (1 + q)) ((1 + q) * (1 + 2 * q)) (by nlinarith) (half_pos ha₃)
  set k₀ : ℝ := ((1 + q) * (1 + 2 * q) : ℕ) * Real.exp (1 * ((1 + 2 * q) * (1 + q) : ℕ)) with hk₀
  have hk₀0 : 0 < k₀ := by
    have h1 : (0 : ℝ) < ((1 + q) * (1 + 2 * q) : ℕ) := by exact_mod_cast (by positivity)
    exact mul_pos h1 (Real.exp_pos _)
  refine ⟨min a₁ (a₃ / 2 / k₀), c₀, by positivity, hc₀, (min_le_left _ _).trans ha₁', ?_⟩
  intro V E P _ _ _ _ _ _ Λ u plaq β t Ji m₀ a₀ C J s r hmod htr hq σV σE σP hσ hsV hu ht
    τ a hTb hτ ha0 ha ξ J₂ h W e₀ hξ hJ₂0 hJ₂J hJh hJW haJ₂ hΦ
  classical
  have hJ := hmod.pos
  have hmin : min a₁ (a₃ / 2 / k₀) ≤ a₁ := min_le_left _ _
  have hsp : HasSimplePlaquettes plaq := ⟨fun p ↦ isEmptyElim p, fun p ↦ isEmptyElim p,
    fun p ↦ isEmptyElim p⟩
  -- the couplings on connected sets
  have hTb' : IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J
      (classSpace {X | IsConnectedIn (supportGraph (fullStar Λ s)) X}
        (freeSpace b Λ o u Ji m₀ s r)) (∑ i, couplingFamily b Λ plaq β t r i) τ :=
    ⟨fun X ↦ sum_couplingFamily_mem_classSpace r (hTb.mem X), hTb.nonneg, hTb.column⟩
  obtain ⟨U, T', Vt, v, hV, hVs, hvw, hUeq, hUF, hT', hVi, hUN₁⟩ := H₁ r hmod htr hsp
    (w := wallEnergy Λ s J₂ h W) (I' := scaleSupport Λ s) (J₂ := J₂)
    (𝒞' := wallSpace b Λ o u Ji m₀ s J₂ h W r) (N := starHull (fullStar Λ s))
    (wallEnergy_nonneg hJ₂0.le hJh hJW) (fun i _ _ h ↦ wallEnergy_congr i h)
    (isPatternSpace_wall r hU hb htr)
    (fun X hX Y hY hXY ↦ IsConnectedIn.union hX hY fun h ↦
      hXY.ne_empty (Finset.disjoint_iff_inter_eq_empty.1 h))
    (fun v ↦ isConnectedIn_singleton _ _) (fun X A hA ↦ mem_wallSpace r hA)
    (fun X hX A e hA he ↦ diagonal_mem_wallSpace r hU hb htr (starHull_mem_connectedUnions hX)
      hA fun x y _ h2 _ ↦ by
        rw [he x y fun v hv ↦ h2 v (subset_starHull exists_mem_fullStar X hv)])
    withLinks_subset_starHull (card_starHull_le (card_fullStar_le hq) (card_fullStars_le hq))
    (exists_near_of_mem_starHull (card_fullStar_le hq) (card_fullStars_le hq)) hTb' hτ ha0
    (ha.trans hmin) (g := false) (ξ := ξ) (hξ.trans (mul_le_mul_of_nonneg_right hmin hJ.le)) hJ₂0
    (haJ₂.trans (mul_le_mul_of_nonneg_right hmin hJ₂0.le))
  -- the terms with the compensation
  have hG := isBoundedFamily_partialTerm (D₀ := J₂) (h := h) (W := W) r hU hb htr hmod hJ₂0.le
  have hGw := hasWeight_partialTerm (s := s) hq (div_nonneg (abs_nonneg J₂) hJ.le)
  have hsize : k₀ * (|J₂| / J) ≤ a₃ / 2 := by
    rw [abs_of_pos hJ₂0]
    have h1 : J₂ / J ≤ a₃ / 2 / k₀ :=
      (div_le_iff₀ hJ).2 (hJ₂J.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hJ.le))
    calc k₀ * (J₂ / J) ≤ k₀ * (a₃ / 2 / k₀) := mul_le_mul_of_nonneg_left h1 hk₀0.le
      _ = a₃ / 2 := by field_simp
  have hVi' := hVi hσ hsV hu (fun p ↦ isEmptyElim p) ht
    fun X ↦ starHull_map (fullStar_map hσ hsV) X
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hnum : ∀ M₁, IsClosed (numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ :
      Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_numberSubspace
  -- the number of the fermions as an operator
  have hcount : ∀ x : E ⊕ V → κ × Finset n,
      |-ξ * (totalNumber Finset.card x : ℕ)| ≤ |ξ| * (Fintype.card V * Fintype.card n) := fun x ↦ by
    rw [abs_mul, abs_neg, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : totalNumber Finset.card x ≤ Fintype.card V * Fintype.card n := by
      rw [totalNumber, ← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun v _ ↦ (x (.inr v)).2.card_le_univ
    exact_mod_cast h1
  let Q : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
    mulOp _ _ hcount
  have hQ : ∀ ψ x, Q ψ x = ((-ξ * (totalNumber Finset.card x : ℕ) : ℝ) : ℂ) * ψ x :=
    fun ψ x ↦ rfl
  -- the transformation
  have hUN : ∀ M₁, ∀ ψ ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁,
      U ψ ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ := fun M₁ ↦
    (hUF _ (hnum M₁) fun X A hA ψ hψ ↦
      freeSpace_apply_mem_numberSubspace hl r hA hψ).1
  have hUQ : Commute U Q := by
    refine ext_ketL2_apply fun x y ↦ ?_
    have h1 : Q (ketL2 y) = ((-ξ * (totalNumber Finset.card y : ℕ) : ℝ) : ℂ) • ketL2 y :=
      lp.ext (funext fun k ↦ by
        rw [hQ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
        by_cases hk : k = y
        · rw [hk]
        · rw [ite_eq_right hk, mul_zero, mul_zero])
    change U (Q (ketL2 y)) x = Q (U (ketL2 y)) x
    rw [h1, map_smul, hQ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hx : totalNumber Finset.card x = totalNumber Finset.card y
    · rw [hx]
    · have h2 := hUN (totalNumber Finset.card y) (ketL2 y) (fun z hz ↦ by
        rw [ketL2_apply]
        exact ite_eq_right fun h ↦ hz (by rw [h])) x hx
      rw [h2, mul_zero, mul_zero]
  have hagree : ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) o ∅,
      ∀ x, ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x + (T' + Q) ψ x =
      ((∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x : ℝ) : ℂ) * ψ x +
        (∑ Y, (Vt + partialTerm n Λ o u Ji m₀ s J₂) Y) ψ x + e₀ * ψ x := fun ψ hψ x ↦ by
      have h3 : ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x =
          ∑ i, freeEnergy o u s m₀ Ji i x + ((∑ v, if s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧
            (x (.inr v)).2.card ≠ Fintype.card n then J₂ else 0) + ∑ z, if s z = true then
              wallValue h W (fullNeighbours Λ s (isOff false x) z) else 0) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun i ↦
          Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) (.inr i) x)]
        rfl
      have h4 : nearFilling false x = isOff false x := funext fun v ↦ Bool.xor_false _
      have h5 := hΦ (isOff false x)
      have h6 : (∑ Y, (Vt + partialTerm n Λ o u Ji m₀ s J₂) Y) ψ x =
          (∑ Y, Vt Y) ψ x + (∑ Y, partialTerm n Λ o u Ji m₀ s J₂ Y) ψ x := by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        rfl
      change _ + (T' ψ x + Q ψ x) = _
      rw [hT' ψ hψ x, h4, h3, hQ, h6, sum_partialTerm_apply hU hb hmod hζ hz₀ hψ]
      have h7 : fillingEnergy b plaq β t r hmod (isOff false x) = e₀ + (∑ z, if s z = true then
          wallValue h W (fullNeighbours Λ s (isOff false x) z) else 0) +
            ξ * (Fintype.card n * fullNumber s (isOff false x)) := by linarith
      rw [h7]
      push_cast
      ring
  have hback : ∀ (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) (x : E ⊕ V → κ × Finset n),
      ((∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ) : ℝ) : ℂ) * ψ x +
        (∑ i, quarkTerm b Λ plaq β t r i) ψ x =
      ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x +
        (∑ i, quarkTerm b Λ plaq β t r i + Q) ψ x + ((0 : ℝ) : ℂ) * ψ x := fun ψ x ↦ by
    change _ = _ + ((∑ i, quarkTerm b Λ plaq β t r i) ψ x + Q ψ x) + _
    rw [hQ]
    push_cast
    ring
  refine ⟨U, T' + Q, Q, Vt + partialTerm n Λ o u Ji m₀ s J₂, _,
    ⟨fun Y ↦ Submodule.add_mem _ (hV.mem Y) (hG.mem Y), fun Y ↦ add_nonneg (hV.nonneg Y)
      (hG.nonneg Y), fun Y ↦ (HasColumn.add (hV.column Y) (hG.column Y)
        fun _ ↦ zero_le_one).mono fun l ↦ le_of_eq (add_mul _ _ _).symm⟩,
    fun Y ↦ (hVs Y).add (isSelfAdjoint_partialTerm Y),
    by rw [IsEnergySymmetry.conjFamily_add, hVi', conjFamily_partialTerm r hU hσ hsV hu],
    fun e ↦ ((hvw.add hGw) e).trans (by linarith), hUeq.add_commute hUQ, hUN₁, hUF, hback, hagree⟩

end MatterSites

end YangMills

end LGT

end
