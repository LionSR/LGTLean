/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PureGaugeLevels
import LGTLean.Net.SiteRelabelling

/-!
# Permutations of the links in the pure gauge theory

The unitary operator `(S ψ)(k) = ψ(k ∘ τ)` of a permutation `τ` of the links
(`LGT.relabelL2`) maps the Wilson loop along a list of steps to that along the image of the
list (`LGT.YangMills.IsLinkBasis.relabelL2_loopOperator`). If `τ` belongs to a symmetry of the
lattice, it preserves the gauge-invariant states
(`LGT.YangMills.relabelL2_mem_invariantLinks`).
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.ProductVacuum
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

/-- A permutation of the sites on the basis vectors. -/
private theorem relabelL2_ketL2 {𝔼 κ : Type*} (τ : Equiv.Perm 𝔼) (y : 𝔼 → κ) :
    relabelL2 τ (ketL2 y) = ketL2 (y ∘ τ.symm) := embedL2_ketL2 _ _

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D} {κ 𝔼 : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (τ : Equiv.Perm 𝔼)

/-- The operator of a link goes to that of the image of the link. -/
theorem IsLinkBasis.relabelL2_linkOperator (t : 𝔼 × Bool) (i j : n) :
    relabelL2 τ * hb.linkOperator t i j = hb.linkOperator (Prod.map τ id t) i j * relabelL2 τ := by
  classical
  refine ext_ketL2 fun y ↦ ?_
  have h1 : ∀ (e : 𝔼) (y : 𝔼 → κ), hb.linkOperator (e, t.2) i j (ketL2 y) =
      (b.repr (stepMatrix D t.2 i j (b (y e)))).sum fun k w ↦ w • ketL2 (Function.update y e k) :=
    fun e y ↦ siteOperator_ketL2_eq_sum (hb.isIsometricMatrix t.2) e i j y
  change relabelL2 τ (hb.linkOperator (t.1, t.2) i j (ketL2 y)) =
    hb.linkOperator (τ t.1, t.2) i j (relabelL2 τ (ketL2 y))
  rw [relabelL2_ketL2, h1, h1, Function.comp_apply, Equiv.symm_apply_apply, Finsupp.sum,
    Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, relabelL2_ketL2]
  congr 2
  funext e
  by_cases he : e = τ t.1
  · subst he
    rw [Function.comp_apply, Equiv.symm_apply_apply, Function.update_self, Function.update_self]
  · rw [Function.comp_apply, Function.update_of_ne fun h ↦ he (by rw [← h, τ.apply_symm_apply]),
      Function.update_of_ne he, Function.comp_apply]

theorem IsLinkBasis.relabelL2_lineOperator (l : List (𝔼 × Bool)) (i j : n) :
    relabelL2 τ * hb.lineOperator l i j =
      hb.lineOperator (l.map (Prod.map τ id)) i j * relabelL2 τ := by
  classical
  induction l generalizing i with
  | nil =>
    simp only [lineOperator, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs
    · rw [mul_one, one_mul]
    · rw [mul_zero, zero_mul]
  | cons t l ih =>
    have h1 : ∀ (t : 𝔼 × Bool) l, hb.lineOperator (t :: l) i j =
        ∑ m, hb.linkOperator t i m * hb.lineOperator l m j := fun t l ↦ by
      rw [lineOperator, List.map_cons, List.prod_cons, Matrix.mul_apply]
      rfl
    rw [List.map_cons, h1, h1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, hb.relabelL2_linkOperator, mul_assoc, ih, mul_assoc]

/-- **The Wilson loop goes to that along the image of the path.** -/
theorem IsLinkBasis.relabelL2_loopOperator (l : List (𝔼 × Bool)) :
    relabelL2 τ * hb.loopOperator l =
      hb.loopOperator (l.map (Prod.map τ id)) * relabelL2 τ := by
  rw [loopOperator, loopOperator, Matrix.trace, Matrix.trace, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ hb.relabelL2_lineOperator τ l i i

theorem reverseSteps_map (l : List (𝔼 × Bool)) :
    reverseSteps (l.map (Prod.map τ id)) = (reverseSteps l).map (Prod.map τ id) := by
  rw [reverseSteps, reverseSteps, List.map_reverse, List.map_map, List.map_map]
  rfl

/-- **The magnetic energy of a plaquette goes to that of the image.** -/
theorem IsLinkBasis.relabelL2_magneticOperator (β : ℂ) (l : List (𝔼 × Bool)) :
    relabelL2 τ * hb.magneticOperator β l =
      hb.magneticOperator β (l.map (Prod.map τ id)) * relabelL2 τ := by
  rw [magneticOperator, magneticOperator, reverseSteps_map, mul_add, add_mul, mul_smul_comm,
    mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hb.relabelL2_loopOperator,
    hb.relabelL2_loopOperator]

variable [Fintype 𝔼] [DecidableEq 𝔼] {V : Type*} [Fintype V] [DecidableEq V] {Λ : Lattice V 𝔼}
  [μ.IsMulLeftInvariant] {σ : Equiv.Perm V}

include hb

/-- **A symmetry of the lattice permutes the gauge transformations.** -/
theorem relabelL2_linksGaugeL2 (hs : ∀ e, Λ.src (τ e) = σ (Λ.src e))
    (hd : ∀ e, Λ.dst (τ e) = σ (Λ.dst e)) (g : V → G) :
    relabelL2 τ * linksGaugeL2 b Λ (g ∘ σ) = linksGaugeL2 b Λ g * relabelL2 τ := by
  refine ext_ketL2_apply fun x y ↦ ?_
  change relabelL2 τ (linksGaugeL2 b Λ (g ∘ σ) (ketL2 y)) x =
    linksGaugeL2 b Λ g (relabelL2 τ (ketL2 y)) x
  rw [relabelL2_apply, relabelL2_ketL2, linksGaugeL2_ketL2 hb, linksGaugeL2_ketL2 hb]
  conv_rhs => rw [← Equiv.prod_comp τ]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [Function.comp_apply, hs, hd, Equiv.symm_apply_apply]

/-- **A symmetry of the lattice preserves the gauge-invariant states.** -/
theorem relabelL2_mem_invariantLinks (hs : ∀ e, Λ.src (τ e) = σ (Λ.src e))
    (hd : ∀ e, Λ.dst (τ e) = σ (Λ.dst e)) {ψ : ConfigL2 𝔼 κ} (hψ : ψ ∈ invariantLinks b Λ) :
    relabelL2 τ ψ ∈ invariantLinks b Λ := by
  refine mem_invariantLinks.2 fun g ↦ ?_
  have h1 := DFunLike.congr_fun (relabelL2_linksGaugeL2 hb τ hs hd g) ψ
  change relabelL2 τ (linksGaugeL2 b Λ (g ∘ σ) ψ) = linksGaugeL2 b Λ g (relabelL2 τ ψ) at h1
  rw [← h1, mem_invariantLinks.1 hψ]

end YangMills

end LGT

end
