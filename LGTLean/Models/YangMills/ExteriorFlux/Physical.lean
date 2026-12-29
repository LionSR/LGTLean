/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.Gauss
import LGTLean.Models.YangMills.ExteriorFlux.Rigidity
import LGTLean.Models.YangMills.HaarInner

/-!
# Electric energy of superpositions

A lower bound on representation networks gives a quadratic form
bound on the algebraic physical space. We retain the excess as a
function of the link labels. In particular we control the mean
weight of links carrying representations other than exterior powers,
and the squared norm off the shortest paths for a pair of charges.

We use the orientation in arXiv:1409.3085v2, lines 76–112.
The centre acts on the matter at a vertex by the character with
residue `-Q v`. We work in units of the electric coupling.
-/

open Matrix ManyBody LGT.CompactGroup
open scoped TensorProduct

noncomputable section

universe u

namespace LGT.RepFunctions

open YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
  {Λ : Lattice V E} {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {z : G}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type u}
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {ι : Type u} {d : ι → Type u} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {q : ι → ZMod N}
  {α : Type*} [Fintype α] {T : α → lieAlgebra D} {C : ι → ℝ} {Q : V → ZMod N}
  {A : ZMod N → ι} {w : E → ℝ}
  {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}

/-- The mean of a function of the link labels, without dividing
by the squared norm of the state. -/
def labelExpectation
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    (b : Module.Basis (Σ J, d J × d J) ℂ (Space D))
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (f : (E → ι) → ℝ) : ℝ :=
  let v := (productBasis bM fun _ : E ↦ b).repr ψ
  ∑ p ∈ v.support, f (fun e ↦ (p.2 e).1) * ‖v p‖ ^ 2

/-- An inequality for the electric energy of every assignment of
labels with the given divergence carries over to arbitrary physical
superpositions. -/
theorem labelExpectation_le_electric
    (hb : IsIrrepBasis R b) (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i)
    (hz : z ∈ Subgroup.center G) (hq : ∀ J, R.rep J z = (fluxPhase (q J) : ℂ) • 1)
    (hQ : ∀ v i, ((matter v).charge z : Module.End ℂ (MM v)) (bM v i) =
      (fluxPhase (-Q v) : ℂ) • bM v i)
    (hψ : ψ ∈ (system Λ matter).physical)
    {t : ℝ} {f : (E → ι) → ℝ}
    (hf : ∀ J : E → ι, Λ.divergence (fun e ↦ q (J e)) = Q →
      t + f J ≤ ∑ e, w e * C (J e)) :
    t * (basisInner (productBasis bM fun _ : E ↦ b) ψ ψ).re + labelExpectation bM b ψ f ≤
      (basisInner (productBasis bM fun _ : E ↦ b) ψ
        ((system Λ matter).electric (fun e ↦ (w e : ℂ) • casimir T) ψ)).re := by
  rw [basisInner_apply_of_eigenbasis _
    (electric_link_productBasis bM Λ matter (ev := fun i ↦ C i.1) hC w),
    basisInner_self_eq_sum, Complex.ofReal_re, Complex.ofReal_re, Finset.mul_sum]
  unfold labelExpectation
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hd := divergence_irrep_of_physical (ρ := fun v _ ↦ -Q v) hb hz hq hQ hψ
    (m := p.1) (j := p.2) (Finsupp.mem_support_iff.mp hp)
  simp only [neg_neg] at hd
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hf (fun e ↦ (p.2 e).1) hd) (by positivity)

/-- Each link outside the minimizing family costs at least twice
its weight in excess energy, in expectation. -/
theorem IsFluxMinimum.labelExpectation_le [DecidableEq ι] (h : IsFluxMinimum C q A)
    (hb : IsIrrepBasis R b) (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i)
    (hz : z ∈ Subgroup.center G) (hq : ∀ J, R.rep J z = (fluxPhase (q J) : ℂ) • 1)
    (hQ : ∀ v i, ((matter v).charge z : Module.End ℂ (MM v)) (bM v i) =
      (fluxPhase (-Q v) : ℂ) • bM v i)
    (hψ : ψ ∈ (system Λ matter).physical)
    (hw : ∀ e, 0 ≤ w e) :
    centralMinimum Λ w Q * (basisInner (productBasis bM fun _ : E ↦ b) ψ ψ).re +
      labelExpectation bM b ψ (fun J ↦ 2 *
        ∑ e ∈ Finset.univ.filter (fun e ↦ J e ≠ A (q (J e))), w e) ≤
      (basisInner (productBasis bM fun _ : E ↦ b) ψ
        ((system Λ matter).electric (fun e ↦ (w e : ℂ) • casimir T) ψ)).re :=
  labelExpectation_le_electric hb hC hz hq hQ hψ fun _ hJ ↦
    h.centralMinimum_add_count_le hJ hw

open LGT.Lattice

/-- The irreducible labels follow one path of length `r`. Links
traversed in reverse carry the opposite residue. -/
def FollowsPath (A : ZMod N → ι) (Λ : Lattice V E) (x y : V) (a : ZMod N)
    (r : ℕ) (J : E → ι) : Prop :=
  ∃ p : Λ.Path x y, p.length = r ∧ p.links.card = p.length ∧
    ∀ e, J e = A (p.flow e • a)

variable {x y : V} {a : ZMod N} {r : ℕ}

omit [LinearOrder V] [Fintype V] in
theorem IsFluxMinimum.sum_eq_of_followsPath (h : IsFluxMinimum C q A)
    {J : E → ι} (hJ : FollowsPath A Λ x y a r J) :
    ∑ e, C (J e) = r * fluxCost a := by
  obtain ⟨p, rfl, hp, hJ⟩ := hJ
  simpa only [hJ, h.minimum, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hp] using
    sum_fluxCost_path (fun _ ↦ 1) a p hp

open scoped Classical in
/-- The penalty controls the squared norm of the part of the state
not supported on shortest exterior strings. The paths in different
components of the wave function need not agree. -/
theorem IsFluxMinimum.offPath_le (h : IsFluxMinimum C q A)
    (hb : IsIrrepBasis R b) (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i)
    (hz : z ∈ Subgroup.center G) (hq : ∀ J, R.rep J z = (fluxPhase (q J) : ℂ) • 1)
    (hQ : ∀ v i, ((matter v).charge z : Module.End ℂ (MM v)) (bM v i) =
      (fluxPhase (-pairCharge x y a v) : ℂ) • bM v i)
    (hψ : ψ ∈ (system Λ matter).physical)
    (hN : 2 ≤ N) (ha : a ≠ 0) (hr : ∀ p : Λ.Path x y, r ≤ p.length) :
    r * fluxCost a * (basisInner (productBasis bM fun _ : E ↦ b) ψ ψ).re +
      labelExpectation bM b ψ (fun J ↦ if FollowsPath A Λ x y a r J then 0 else linkPrice N) ≤
      (basisInner (productBasis bM fun _ : E ↦ b) ψ
        ((system Λ matter).electric (fun _ ↦ casimir T) ψ)).re := by
  suffices hh : ∀ J : E → ι, Λ.divergence (fun e ↦ q (J e)) = pairCharge x y a →
      r * fluxCost a + (if FollowsPath A Λ x y a r J then 0 else linkPrice N) ≤
        ∑ e, (1 : ℝ) * C (J e) by
    simpa only [Complex.ofReal_one, one_smul] using
      labelExpectation_le_electric (Q := pairCharge x y a) (w := fun _ ↦ 1)
        hb hC hz hq hQ hψ (f := fun J ↦ if FollowsPath A Λ x y a r J then 0 else linkPrice N) hh
  intro J hJ
  simp only [one_mul]
  split_ifs with hp
  · rw [add_zero, h.sum_eq_of_followsPath hp]
  exact le_of_not_gt fun hlt ↦ hp (h.shortest_path_of_lt hN ha hJ hr hlt)

/-- In a physical eigenstate, every nonzero coefficient separately
has the prescribed energy. Below the price of an extra link only
the shortest strings occur. -/
theorem IsFluxMinimum.followsPath_of_eigenvalue (h : IsFluxMinimum C q A)
    (hb : IsIrrepBasis R b) (hC : ∀ i, casimir T (b i) = (C i.1 : ℂ) • b i)
    (hz : z ∈ Subgroup.center G) (hq : ∀ J, R.rep J z = (fluxPhase (q J) : ℂ) • 1)
    (hQ : ∀ v i, ((matter v).charge z : Module.End ℂ (MM v)) (bM v i) =
      (fluxPhase (-pairCharge x y a v) : ℂ) • bM v i)
    (hψ : ψ ∈ (system Λ matter).physical)
    (hN : 2 ≤ N) (ha : a ≠ 0) (hr : ∀ p : Λ.Path x y, r ≤ p.length)
    {g2 : ℝ} (hg : 0 < g2) {lam : ℂ}
    (hE : (system Λ matter).electric (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) ψ = lam • ψ)
    (hlt : lam.re < g2 / 2 * (r * fluxCost a + linkPrice N))
    {p : (∀ v, κM v) × (E → Σ J, d J × d J)}
    (hp : (productBasis bM fun _ : E ↦ b).repr ψ p ≠ 0) :
    lam = ((g2 / 2 * (r * fluxCost a) : ℝ) : ℂ) ∧
      FollowsPath A Λ x y a r (fun e ↦ (p.2 e).1) := by
  have he := repr_apply_of_eigenbasis _
    (electric_productBasis bM Λ matter (ev := fun i ↦ C i.1) hC g2) ψ p
  rw [hE, map_smul, Finsupp.smul_apply, smul_eq_mul] at he
  have hlam := mul_right_cancel₀ hp he
  rw [hlam, Complex.ofReal_re] at hlt
  have hd := divergence_irrep_of_physical (ρ := fun v _ ↦ -pairCharge x y a v) hb hz hq hQ hψ
    (m := p.1) (j := p.2) hp
  simp only [neg_neg] at hd
  have hs : FollowsPath A Λ x y a r (fun e ↦ (p.2 e).1) :=
    h.shortest_path_of_lt hN ha hd hr (lt_of_mul_lt_mul_left hlt (by positivity))
  exact ⟨hlam.trans (congrArg (fun t : ℝ ↦ ((g2 / 2 * t : ℝ) : ℂ))
    (h.sum_eq_of_followsPath hs)), hs⟩

end LGT.RepFunctions
