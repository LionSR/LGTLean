/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupLattice.LimitStates
import LGTLean.Models.PureGauge.CompactSymmetry

/-!
# The gauge theory of a compact group on `ℤ^d` as a limit of tori

Let `G` be a compact group with a countable base, `μ` its Haar measure, `B ⊆ G` a measurable set and
`w : G → [0, 1]` a weight. The theory in two fields of
`LGTLean/Models/PureGauge/WeightedEnergy.lean` on the links of `ℤ^d` has a dynamics on the
C*-algebra of the quasi-local operators (`LGT.GroupLattice.weightedDynamics`), in the coordinates of
a Hilbert basis of `L²(G)`. If `w` is the indicator of `B` it is
`LGT.GroupLattice.compactDynamics`. The same theory on the tori `(ℤ/L)^d`, placed in `ℤ^d`,
converges term by term to it (`LGT.GroupLattice.convergesTermwise_weighted`).

The translates of a state of a torus are `LGT.GroupLattice.translates`; the mean of a local operator
over them does not change under a translation of the operator, if the torus is large
(`LGT.GroupLattice.sum_translates`).

The ground states are in `LGTLean/Examples/GroupLattice/CompactStates.lean`.
-/

open Finset Filter Topology Function MeasureTheory ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.GroupLattice

open CompactGroup FluxTail PlacedL2 TwoFieldSymmetry
open Z2 (isNearShift_addRight isNearShift_torusShift torusShift)

variable {d : ℕ}

/-! ### Means over the translations of a torus -/

section Means

variable {κ : Type*} (G : Type*) [Group G] {L : ℕ} [NeZero L]

/-- The translations of the links of the torus. -/
def torusShiftLinks (z : Fin d → ZMod L) : Equiv.Perm ((Fin d → ZMod L) × Fin d) :=
  (Equiv.addRight z).prodCongr (.refl _)

/-- **The translates of a state of the torus**, placed on the lattice. -/
def translates (hd : 0 < d) (o : κ) (φ : ConfigL2 ((Fin d → ZMod L) × Fin d) κ)
    (z : Fin d → ZMod L) : ConfigL2 ((Fin d → ℤ) × Fin d) κ :=
  placeState o (torusPlacement G hd L).link (placeState o (torusShiftLinks z).toEmbedding φ)

variable {G}

omit [NeZero L] in
theorem placeState_shift_add (o : κ) (φ : ConfigL2 ((Fin d → ZMod L) × Fin d) κ)
    (z y : Fin d → ZMod L) : placeState o (torusShiftLinks (z + y)).toEmbedding φ =
      placeState o (torusShiftLinks y).toEmbedding
        (placeState o (torusShiftLinks z).toEmbedding φ) := by
  rw [← placeState_trans]
  congr 1
  refine congrArg _ (Function.Embedding.ext fun e ↦ Prod.ext ?_ rfl)
  exact (add_assoc e.1 z y).symm

/-- A link of the torus and its translate, near the origin. -/
theorem link_shift (hd : 0 < d) {y : Fin d → ℤ} {e : (Fin d → ZMod L) × Fin d}
    (he : 2 * (size ((torusPlacement G hd L).link e).1 + size y) < L) :
    (torusPlacement G hd L).link (torusShiftLinks (fun i ↦ (y i : ZMod L)) e) =
      linkTranslation y ((torusPlacement G hd L).link e) := by
  set w := (torusPlacement G hd L).link with hw
  have hplace : ∀ (x : Fin d → ℤ) (i : Fin d), 2 * size x < L →
      w ((fun j ↦ (x j : ZMod L)), i) = (x, i) := fun x i hx ↦
    Prod.ext (funext fun j ↦ Z2.centred_intCast L (by have := natAbs_le_size x j; omega)) rfl
  have hadd : ∀ x : Fin d → ℤ, size (x + y) ≤ size x + size y := fun x ↦ by
    unfold size
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ Int.natAbs_add_le _ _
  have h1 : e = ((fun j ↦ (((w e).1 j : ℤ) : ZMod L)), e.2) :=
    w.injective (hplace (w e).1 e.2 (by omega)).symm
  have h2 := hplace ((w e).1 + y) e.2 (by have := hadd (w e).1; omega)
  rw [show linkTranslation y (w e) = ((w e).1 + y, e.2) from rfl, ← h2]
  refine congrArg w (Prod.ext (funext fun j ↦ ?_) rfl)
  change e.1 j + (y j : ZMod L) = ((((w e).1 + y) j : ℤ) : ZMod L)
  rw [Pi.add_apply, Int.cast_add]
  congr 1
  exact congrFun (congrArg Prod.fst h1) j

/-- An operator on links of the torus is a placed operator of the torus. -/
theorem exists_torusOp [Nonempty κ] (hd : 0 < d) {S : Finset ((Fin d → ℤ) × Fin d)}
    {X : ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 ((Fin d → ℤ) × Fin d) κ}
    (hX : X ∈ (configNet _ κ).region S) (hS : S ⊆ univ.map (torusPlacement G hd L).link) :
    ∃ T, placeOp (torusPlacement G hd L).link T = X := by
  obtain ⟨T, rfl⟩ := exists_placeOp_eq hX
  exact ⟨placeOp (linkIn hS) T, by rw [← placeOp_trans, linkIn_trans]⟩

/-- **The mean over the translations does not change under a translation** of a local operator, on a
large torus. -/
theorem sum_translates [Nonempty κ] (hd : 0 < d) (o : κ) {S : Finset ((Fin d → ℤ) × Fin d)}
    {X : ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 ((Fin d → ℤ) × Fin d) κ}
    (hX : X ∈ (configNet _ κ).region S) {y : Fin d → ℤ} (hS : ∀ e ∈ S, 2 * (size e.1 + size y) < L)
    (φ : ConfigL2 ((Fin d → ZMod L) × Fin d) κ) :
    ∑ z, ⟪translates G hd o φ z, relabelOperator (linkTranslation y) X (translates G hd o φ z)⟫_ℂ =
      ∑ z, ⟪translates G hd o φ z, X (translates G hd o φ z)⟫_ℂ := by
  have hS' : S ⊆ univ.map (torusPlacement G hd L).link := fun e he ↦
    mem_torusLinks hd (by have := hS e he; omega)
  obtain ⟨T, rfl⟩ := exists_placeOp_eq hX
  set τ := torusShiftLinks (d := d) (L := L) fun i ↦ (y i : ZMod L) with hτ
  set T₁ := placeOp (linkIn hS') T with hT₁
  have h1 : placeOp (.subtype (· ∈ S)) T = placeOp (torusPlacement G hd L).link T₁ := by
    rw [hT₁, ← placeOp_trans, linkIn_trans]
  have h2 : relabelOperator (linkTranslation y) (placeOp (.subtype (· ∈ S)) T) =
      placeOp (torusPlacement G hd L).link (placeOp τ.toEmbedding T₁) := by
    rw [relabelOperator_placeOp, hT₁, ← placeOp_trans, ← placeOp_trans]
    congr 1
    refine congrArg _ (Function.Embedding.ext fun e ↦ ?_)
    have h3 := map_linkIn hS' e
    have h4 := link_shift (G := G) (y := y) hd (e := linkIn hS' e) (by
      rw [h3]
      exact hS e e.property)
    rw [h3] at h4
    exact h4.symm
  rw [h2, h1]
  simp only [translates, inner_placeOp_placeState]
  rw [← Equiv.sum_comp (Equiv.addRight fun i ↦ (y i : ZMod L))]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Equiv.coe_addRight, placeState_shift_add, inner_placeOp_placeState]

end Means

/-! ### The dynamics -/

section Dynamics

variable {G κ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
  (w : G → ℝ) (B : Set G)

variable (d) in
/-- **The potential of the theory in two fields of a compact group on `ℤ^d`**, with the weight `w`
of the holonomy of the plaquettes. -/
def weightedLattice (a c J h : ℝ) : Finset ((Fin d → ℤ) × Fin d) →
    ConfigL2 ((Fin d → ℤ) × Fin d) κ →L[ℂ] ConfigL2 ((Fin d → ℤ) × Fin d) κ :=
  weightedPotential b w B (shiftSystem d (Equiv.addRight 1)) a c J h

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [μ.IsMulLeftInvariant] in
/-- The weight of a plaquette near the origin. -/
theorem latticeWeight_congr {s s' : Equiv.Perm ℤ} {R₀ : ℕ}
    (h1 : ∀ x : ℤ, x.natAbs ≤ R₀ + 1 → s x = s' x) {p : (Fin d → ℤ) × Plane d}
    (hp : size p.1 ≤ R₀ + 1) :
    latticeWeight b w (shiftSystem d s) p = latticeWeight b w (shiftSystem d s') p :=
  congrArg₂ (weightOp b) (links_congr h1 hp) (funext fun x ↦ congrArg w (holonomy_congr h1 hp x))

omit [SecondCountableTopology G] in
/-- The gauge transformations at a vertex near the origin. -/
theorem latticeChargeFree_congr {s s' : Equiv.Perm ℤ} {R₀ : ℕ}
    (h2 : ∀ x : ℤ, x.natAbs ≤ R₀ + 1 → s.symm x = s'.symm x) {v : Fin d → ℤ}
    (hv : size v ≤ R₀ + 1) :
    latticeChargeFree b (shiftSystem d s) v = latticeChargeFree b (shiftSystem d s') v :=
  invariantOp_congr b (shiftStar_congr h2 hv) (gaugeAct_congr h2 hv) _ _

omit [SecondCountableTopology G] in
/-- **The potentials of the tori converge.** -/
theorem convergesTermwise_weighted (hd : 0 < d) (a J : ℝ) {c h : ℕ → ℝ} {c₀ h₀ M' M : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) (hM' : ∀ n, |c n| ≤ M') (hh : Tendsto h atTop (𝓝 h₀))
    (hM : ∀ n, |h n| ≤ M) {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop) :
    ConvergesTermwise atTop
      (fun n ↦ weightedPotential b w B (shiftSystem d (torusShift (L n))) a (c n) J (h n))
      (fun n ↦ univ.map (torusPlacement G hd (L n)).link) (weightedLattice d b w B a c₀ J h₀)
      (fun e ↦ size e.1) 2 (2 * d + 4) (strength d |a| M' |J| M) (d * 3 ^ d) :=
  convergesTermwise_family G hd a J hc hM' hh hM hL (P := latticeFluxFree b)
    (P' := latticeAligned b B) (Q := fun s ↦ latticeWeight b w (shiftSystem d s))
    (R := fun s ↦ latticeChargeFree b (shiftSystem d s)) (isLocalFamily_invariantOp _ _ _)
    (fun _ ↦ isLocalFamily_weightOp _ _) (fun _ ↦ isLocalFamily_invariantOp _ _ _)
    (isLocalFamily_conditionOp _ _) (fun h1 _ hp ↦ latticeWeight_congr b w h1 hp) fun h2 _ hv ↦
      latticeChargeFree_congr b h2 hv

omit [SecondCountableTopology G] in
theorem isFiniteRange_weighted (a c J h : ℝ) :
    IsFiniteRange (weightedLattice d b w B a c J h) (fun e ↦ size e.1) 2 (2 * d + 4)
      (strength d |a| |c| |J| |h|) (d * 3 ^ d) :=
  isFiniteRange_shift_family isNearShift_addRight (isLocalFamily_invariantOp _ _ _)
    (isLocalFamily_weightOp _ _) (isLocalFamily_invariantOp _ _ _)
    (isLocalFamily_conditionOp _ _) le_rfl le_rfl le_rfl le_rfl

omit [SecondCountableTopology G] in
theorem isDecayingPotential_weighted (a c J h : ℝ) :
    IsDecayingPotential (weightedLattice d b w B a c J h) :=
  (isFiniteRange_weighted b w B a c J h).isDecayingPotential

variable (d) in
/-- **The dynamics of the theory in two fields of a compact group on `ℤ^d`**, with a weight of the
holonomy of the plaquettes. -/
def weightedDynamics (a c J h t : ℝ) (X : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ) :
    quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ :=
  (isDecayingPotential_weighted b w B a c J h).starDynamics (fun _ _ ↦ 0) t X

variable (d) in
/-- **The dynamics of the theory in two fields of a compact group on `ℤ^d`**, with the condition
that the holonomy of a plaquette is in `B`. -/
def compactDynamics (a c J h t : ℝ) (X : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ) :
    quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ :=
  weightedDynamics d b (B.indicator fun _ ↦ 1) B a c J h t X

/-- The operator `1 - P'_e`: the link is outside of `B`. -/
def outside (e : (Fin d → ℤ) × Fin d) : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ :=
  ⟨1 - latticeAligned b B e, LocalNet.region_le_quasiLocal _ _ (sub_mem (one_mem _)
    ((isLocalFamily_conditionOp (b := b) (fun e : (Fin d → ℤ) × Fin d ↦ {e})
      fun e ↦ {x | x e ∈ B}).mem_region e))⟩

/-- The magnetic energy `1 - w(g_p)` of a plaquette. -/
def magnetic (p : (Fin d → ℤ) × Plane d) : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ :=
  ⟨1 - latticeWeight b w (shiftSystem d (Equiv.addRight 1)) p, LocalNet.region_le_quasiLocal _ _
    (sub_mem (one_mem _) ((isLocalFamily_weightOp (b := b)
      (fun p ↦ ((shiftSystem d (Equiv.addRight 1)).plaq p).2.links)
        fun p x ↦ w (((shiftSystem d (Equiv.addRight 1)).plaq p).2.holonomy x)).mem_region p))⟩

/-- The operator `1 - Q_p`: the holonomy of the plaquette is outside of `B`. -/
def outsidePlaq (p : (Fin d → ℤ) × Plane d) : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ :=
  magnetic b (B.indicator fun _ ↦ 1) p

/-- The operator `1 - R_v`: the charge at the vertex. -/
def charged (v : Fin d → ℤ) : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) κ :=
  ⟨1 - latticeChargeFree b (shiftSystem d (Equiv.addRight 1)) v,
    LocalNet.region_le_quasiLocal _ _
      (sub_mem (one_mem _) (latticeChargeFree_mem_region b _ v))⟩

end Dynamics

end LGT.GroupLattice

end
