/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FlowDecomposition
import LGTLean.Realization.AbelianFluxStagger

/-!
# Gauge-invariant operators of the pure `U(1)` theory in the flux basis

On the flux basis `(E → ℤ) →₀ 𝕜` of the pure gauge theory with integer fluxes, the Gauss law at a
vertex `v` is the diagonal operator of the divergence `l ↦ div_v l` (shifted by a static charge,
which does not change the operators commuting with it). This file proves that **the operators
commuting with every Gauss law are spanned by diagonal operators followed by products of Wilson
loops**: a Wilson loop of a closed path `p` raises the fluxes by the flow of `p`.

An operator `T` on finitely supported wave functions moves the flux configuration `l` to the
configurations `l + u` with `⟨l + u| T |l⟩ ≠ 0`; the differences `u` are its *flux transfers*. An
operator with finitely many flux transfers, such as every term of a Kogut–Susskind Hamiltonian
and every product of them, is the finite sum `T = Σ_u raise u ∘ D_u` of the shifts by its
transfers after diagonal operators (`LGT.AbelianFlux.eq_sum_raise_mul_diagEnd`). If `T` commutes
with the Gauss laws, only divergence-free transfers occur, and a divergence-free `u` is a sum of
flows of closed paths (`LGT.Lattice.IsDivergenceFree.exists_eq_sum_flow`), so `raise u` is a
product of Wilson loops.

The first part holds for any additive group of configurations; the second is for integer fluxes
on a finite lattice.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 749–760 (the
Abelian Gauss law in the flux basis, without dynamical matter) and lines 807–812 ("the only two
possibilities of contracting gauge invariant operators are traces of products of group elements
along closed loops, or along open loops, bounded by two fermionic operators on the edges"), here
without matter, where only the closed loops remain. The source asserts the statement.

**Scope restriction (abelian flux basis, finitely many flux transfers):** the statement is
proved for the untruncated `U(1)` theory in the flux basis on a finite lattice, for operators
with finitely many flux transfers; the source speaks of general gauge groups and does not
restrict the operators. Documented in `docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

## Main definitions

* `LGT.AbelianFlux.loopSet` — the Wilson loops `raise (flow p)` of closed paths `p`.
* `LGT.AbelianFlux.loopDiagSet` — products of Wilson loops after diagonal operators.

## Main results

* `LGT.AbelianFlux.apply_single_apply_eq_zero_of_commute` — an operator commuting with a
  diagonal operator has no matrix elements between basis states of different eigenvalues.
* `LGT.AbelianFlux.eq_sum_raise_mul_diagEnd` — an operator with finitely many flux transfers as
  a sum of shifts after diagonal operators.
* `LGT.AbelianFlux.raise_mem_closure_loopSet` — raising by a divergence-free flux is a product
  of Wilson loops.
* `LGT.AbelianFlux.commute_divergence_iff_mem_span` — **an operator with finitely many flux
  transfers commutes with every Gauss law if and only if it is a linear combination of products
  of Wilson loops after diagonal operators**.
-/

noncomputable section

namespace LGT

namespace AbelianFlux

section Transfer

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X]

@[simp]
theorem raise_zero : raise (𝕜 := 𝕜) (0 : X) = 1 :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [raise_single, add_zero, Module.End.one_apply]

omit [AddCommGroup X] in
@[simp]
theorem diagEnd_zero : diagEnd (0 : X → 𝕜) = 0 :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [diagEnd_single, Pi.zero_apply, zero_mul, Finsupp.single_zero, LinearMap.zero_apply]

omit [AddCommGroup X] in
/-- **An operator commuting with a diagonal operator has no matrix elements between basis states
of different eigenvalues**: `⟨y| T |x⟩ = 0` when `f x ≠ f y`. -/
theorem apply_single_apply_eq_zero_of_commute [NoZeroDivisors 𝕜] {T : Module.End 𝕜 (X →₀ 𝕜)}
    {f : X → 𝕜} (h : Commute T (diagEnd f)) {x y : X} (hxy : f x ≠ f y) :
    T (Finsupp.single x 1) y = 0 := by
  have h1 := congrArg (fun A : Module.End 𝕜 (X →₀ 𝕜) ↦ A (Finsupp.single x 1) y) h.eq
  have h2 : T (Finsupp.single x (f x)) = f x • T (Finsupp.single x 1) := by
    rw [← map_smul, Finsupp.smul_single_one]
  simp only [Module.End.mul_apply, diagEnd_single, mul_one, diagEnd_apply, h2,
    Finsupp.smul_apply, smul_eq_mul] at h1
  have h3 : (f x - f y) * T (Finsupp.single x 1) y = 0 := by
    rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hxy)

/-- **An operator with finitely many flux transfers is a sum of shifts after diagonal
operators**: if every matrix element `⟨y| T |x⟩ ≠ 0` has `y - x ∈ U`, then
`T = Σ_{u ∈ U} raise u ∘ D_u` with `D_u` the diagonal operator of `x ↦ ⟨x + u| T |x⟩`. -/
theorem eq_sum_raise_mul_diagEnd (T : Module.End 𝕜 (X →₀ 𝕜)) (U : Finset X)
    (hU : ∀ x y, T (Finsupp.single x 1) y ≠ 0 → y - x ∈ U) :
    T = ∑ u ∈ U, raise u * diagEnd fun x ↦ T (Finsupp.single x 1) (x + u) := by
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply,
    Module.End.mul_apply, diagEnd_single, mul_one, raise_single]
  ext y
  rw [Finset.sum_apply']
  symm
  rw [Finset.sum_eq_single (y - x)]
  · simp
  · intro u _ hu
    refine Finsupp.single_eq_of_ne' fun h ↦ hu ?_
    rw [← h]
    abel
  · intro hy
    rw [add_sub_cancel, Finsupp.single_eq_same]
    by_contra h
    exact hy (hU x y h)

/-- A shift `|x⟩ ↦ |x + u⟩` commutes with a diagonal operator invariant under the shift. -/
theorem commute_raise_diagEnd {u : X} {f : X → 𝕜} (hf : ∀ x, f (x + u) = f x) :
    Commute (raise (𝕜 := 𝕜) u) (diagEnd f) :=
  Finsupp.lhom_ext fun x c ↦ by
    simp only [Module.End.mul_apply, diagEnd_single, raise_single, hf]

omit [AddCommGroup X] in
theorem commute_diagEnd_diagEnd (f g : X → 𝕜) : Commute (diagEnd f) (diagEnd g) := by
  change diagEnd f * diagEnd g = diagEnd g * diagEnd f
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

end Transfer

section Lattice

variable {𝕜 : Type*} [CommRing 𝕜] {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  (Λ : Lattice V E)

/-- The Wilson loops of the pure gauge theory of integer flux in the flux basis: the operators
raising the fluxes by the flow of a closed path. They are the Wilson loops of
`LGT.FluxMatter.wilsonLoop_tensorBasis` on the gauge field alone. -/
def loopSet : Set (Module.End 𝕜 ((E → ℤ) →₀ 𝕜)) :=
  {W | ∃ (x : V) (p : Λ.Path x x), W = raise p.flow}

/-- The products of Wilson loops after diagonal operators. -/
def loopDiagSet : Set (Module.End 𝕜 ((E → ℤ) →₀ 𝕜)) :=
  {T | ∃ W ∈ Submonoid.closure (loopSet (𝕜 := 𝕜) Λ), ∃ f, T = W * diagEnd f}

/-- **Raising by a divergence-free integer flux is a product of Wilson loops.** -/
theorem raise_mem_closure_loopSet [Finite V] {u : E → ℤ} (hu : Λ.IsDivergenceFree u) :
    raise u ∈ Submonoid.closure (loopSet (𝕜 := 𝕜) Λ) := by
  obtain ⟨cs, rfl, -⟩ := hu.exists_eq_sum_flow
  clear hu
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, ← raise_mul_raise]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨c.1, c.2, rfl⟩) ih

/-- A Wilson loop commutes with every function of the divergences. -/
theorem commute_of_mem_closure_loopSet {W : Module.End 𝕜 ((E → ℤ) →₀ 𝕜)}
    (hW : W ∈ Submonoid.closure (loopSet (𝕜 := 𝕜) Λ)) (v : V) :
    Commute W (diagEnd fun l ↦ (Λ.divergence l v : 𝕜)) := by
  induction hW using Submonoid.closure_induction with
  | mem W hW =>
    obtain ⟨x, p, rfl⟩ := hW
    refine commute_raise_diagEnd fun l ↦ ?_
    rw [Lattice.divergence_add, p.divergence_flow, sub_self, add_zero]
  | one => exact Commute.one_left _
  | mul W W' _ _ h h' => exact h.mul_left h'

/-- **Linear combinations of products of Wilson loops after diagonal operators commute with every
Gauss law.** -/
theorem commute_of_mem_span {T : Module.End 𝕜 ((E → ℤ) →₀ 𝕜)}
    (hT : T ∈ Submodule.span 𝕜 (loopDiagSet (𝕜 := 𝕜) Λ)) (v : V) :
    Commute T (diagEnd fun l ↦ (Λ.divergence l v : 𝕜)) := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨W, hW, f, rfl⟩ := hT
    exact (commute_of_mem_closure_loopSet Λ hW v).mul_left (commute_diagEnd_diagEnd _ _)
  | zero => exact Commute.zero_left _
  | add T T' _ _ h h' => exact h.add_left h'
  | smul a T _ h => exact h.smul_left a

/-- **Gauge-invariant operators of the pure `U(1)` theory are spanned by Wilson loops after
diagonal operators.** On a finite lattice, an operator on the flux basis with finitely many flux
transfers that commutes with the Gauss law at every vertex is a linear combination of products
of Wilson loops of closed paths after diagonal operators (functions of the electric fluxes).
Source: arXiv:1503.02312v2, lines 749–760 and 807–812. -/
theorem mem_span_of_commute [Finite V] [IsDomain 𝕜] [CharZero 𝕜]
    (T : Module.End 𝕜 ((E → ℤ) →₀ 𝕜)) (U : Finset (E → ℤ))
    (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U)
    (hT : ∀ v, Commute T (diagEnd fun l ↦ (Λ.divergence l v : 𝕜))) :
    T ∈ Submodule.span 𝕜 (loopDiagSet (𝕜 := 𝕜) Λ) := by
  rw [eq_sum_raise_mul_diagEnd T U hU]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  by_cases hu : Λ.IsDivergenceFree u
  · exact Submodule.subset_span ⟨raise u, raise_mem_closure_loopSet Λ hu, _, rfl⟩
  · obtain ⟨v, hv⟩ := not_forall.mp hu
    have h0 : (fun l ↦ T (Finsupp.single l 1) (l + u)) = 0 := funext fun l ↦ by
      refine apply_single_apply_eq_zero_of_commute (hT v) fun h ↦ hv ?_
      rw [Lattice.divergence_add, Int.cast_add] at h
      exact_mod_cast left_eq_add.mp h
    rw [h0, diagEnd_zero, mul_zero]
    exact Submodule.zero_mem _

/-- **An operator with finitely many flux transfers commutes with every Gauss law if and only if
it is a linear combination of products of Wilson loops after diagonal operators.** -/
theorem commute_divergence_iff_mem_span [Finite V] [IsDomain 𝕜] [CharZero 𝕜]
    (T : Module.End 𝕜 ((E → ℤ) →₀ 𝕜)) (U : Finset (E → ℤ))
    (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U) :
    (∀ v, Commute T (diagEnd fun l ↦ (Λ.divergence l v : 𝕜))) ↔
      T ∈ Submodule.span 𝕜 (loopDiagSet (𝕜 := 𝕜) Λ) :=
  ⟨mem_span_of_commute Λ T U hU, fun h v ↦ commute_of_mem_span Λ h v⟩

end Lattice

end AbelianFlux

end LGT
