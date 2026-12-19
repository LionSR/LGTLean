/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CycleDecomposition
import LGTLean.Gauge.FlowDecomposition
import LGTLean.Realization.AbelianFluxStagger
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Gauge-invariant operators of pure abelian gauge theories in the flux basis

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

The first part holds for any additive group of configurations. The second is proved twice: for
integer fluxes, with the conformal decomposition into closed paths, and for fluxes in any additive
commutative group `X`, with the Gauss law `l ↦ φ (div_v l)` for an injective `φ : X → 𝕜` and the
decomposition `LGT.Lattice.IsDivergenceFree.exists_eq_sum_zsmul_flow` of a divergence-free
`X`-valued flux into closed paths weighted by elements of `X`. For `ℤ_N`, `X = ZMod N`, the Gauss
law is the clock operator `l ↦ ω ^ div_v l` of a primitive `N`-th root of unity, the Gauss law
`G_n = Π P†_{l+} Π P_{l-}` of the source, and the Wilson loops raised by elements of `ZMod N` are
the powers of the Wilson loops of closed paths.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 749–760 (the
Abelian Gauss law in the flux basis, without dynamical matter) and lines 807–812 ("the only two
possibilities of contracting gauge invariant operators are traces of products of group elements
along closed loops, or along open loops, bounded by two fermionic operators on the edges"), here
without matter, where only the closed loops remain, and lines 815–887 (the `ℤ_N` theory with
static charges, its Gauss law at lines 869–876). The source asserts the statement.

**Scope restriction (abelian flux basis, finitely many flux transfers):** the statement is
proved for the untruncated `U(1)` theory and for any abelian flux group, `ℤ_N` included, in the
flux basis on a finite lattice, for operators with finitely many flux transfers; the source
speaks of general gauge groups and does not restrict the operators. Documented in
`docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

## Main definitions

* `LGT.AbelianFlux.loopSet` — the Wilson loops `raise (flow p)` of closed paths `p`.
* `LGT.AbelianFlux.loopDiagSet` — products of Wilson loops after diagonal operators.
* `LGT.AbelianFlux.fluxLoopSet`, `LGT.AbelianFlux.fluxLoopDiagSet` — the same for a flux group
  `X`: raising by `a ∈ X` times the flow of a closed path.
* `LGT.AbelianFlux.zmodLoopSet`, `LGT.AbelianFlux.zmodLoopDiagSet` — the same for `ℤ_N`:
  raising by the flow of a closed path modulo `N`.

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
* `LGT.AbelianFlux.commute_divergence_iff_mem_span_fluxLoopDiagSet` — **the same for any abelian
  flux group** and any injective Gauss law `l ↦ φ (div_v l)`.
* `LGT.AbelianFlux.commute_clock_iff_mem_span_zmodLoopDiagSet` — **the same for `ℤ_N`** with the
  clock Gauss law, the generators being the Wilson loops of closed paths.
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
    Commute W (diagEnd fun l ↦ ((Λ.divergence l v : ℤ) : 𝕜)) := by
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
    Commute T (diagEnd fun l ↦ ((Λ.divergence l v : ℤ) : 𝕜)) := by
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
    (hT : ∀ v, Commute T (diagEnd fun l ↦ ((Λ.divergence l v : ℤ) : 𝕜))) :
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
    (∀ v, Commute T (diagEnd fun l ↦ ((Λ.divergence l v : ℤ) : 𝕜))) ↔
      T ∈ Submodule.span 𝕜 (loopDiagSet (𝕜 := 𝕜) Λ) :=
  ⟨mem_span_of_commute Λ T U hU, fun h v ↦ commute_of_mem_span Λ h v⟩

end Lattice

section Group

/-! ### Any abelian flux group

For fluxes in an additive commutative group `X`, such as `ZMod N` for `ℤ_N`, the Gauss law at a
vertex `v` is a diagonal operator `l ↦ φ (div_v l)` with `φ : X → 𝕜` injective: for `ℤ_N` the
clock Gauss law `l ↦ ω ^ div_v l` of a primitive `N`-th root of unity `ω`. A Wilson loop raises
the fluxes by an element `a` of `X` times the flow of a closed path. -/

variable {𝕜 : Type*} [CommRing 𝕜] {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  (Λ : Lattice V E) (X : Type*) [AddCommGroup X]

/-- The Wilson loops of the pure gauge theory with flux group `X` in the flux basis: the
operators raising the fluxes by `a ∈ X` times the flow of a closed path. -/
def fluxLoopSet : Set (Module.End 𝕜 ((E → X) →₀ 𝕜)) :=
  {W | ∃ (x : V) (p : Λ.Path x x) (a : X), W = raise fun e ↦ p.flow e • a}

/-- The products of Wilson loops with flux group `X` after diagonal operators. -/
def fluxLoopDiagSet : Set (Module.End 𝕜 ((E → X) →₀ 𝕜)) :=
  {T | ∃ W ∈ Submonoid.closure (fluxLoopSet (𝕜 := 𝕜) Λ X), ∃ f, T = W * diagEnd f}

variable {X}

/-- **Raising by a divergence-free flux in an abelian group is a product of Wilson loops.** -/
theorem raise_mem_closure_fluxLoopSet [Finite V] {u : E → X} (hu : Λ.IsDivergenceFree u) :
    raise u ∈ Submonoid.closure (fluxLoopSet (𝕜 := 𝕜) Λ X) := by
  obtain ⟨cs, rfl, -⟩ := hu.exists_eq_sum_zsmul_flow
  clear hu
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, ← raise_mul_raise]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨c.1.1, c.1.2, c.2, rfl⟩) ih

/-- A Wilson loop commutes with every function of the divergences. -/
theorem commute_of_mem_closure_fluxLoopSet {W : Module.End 𝕜 ((E → X) →₀ 𝕜)}
    (hW : W ∈ Submonoid.closure (fluxLoopSet (𝕜 := 𝕜) Λ X)) (φ : X → 𝕜) (v : V) :
    Commute W (diagEnd fun l ↦ φ (Λ.divergence l v)) := by
  induction hW using Submonoid.closure_induction with
  | mem W hW =>
    obtain ⟨x, p, a, rfl⟩ := hW
    refine commute_raise_diagEnd fun l ↦ ?_
    rw [Lattice.divergence_add, p.isDivergenceFree_zsmul_flow a v, add_zero]
  | one => exact Commute.one_left _
  | mul W W' _ _ h h' => exact h.mul_left h'

/-- Linear combinations of products of Wilson loops after diagonal operators commute with every
function of the divergences. -/
theorem commute_of_mem_span_fluxLoopDiagSet {T : Module.End 𝕜 ((E → X) →₀ 𝕜)}
    (hT : T ∈ Submodule.span 𝕜 (fluxLoopDiagSet (𝕜 := 𝕜) Λ X)) (φ : X → 𝕜) (v : V) :
    Commute T (diagEnd fun l ↦ φ (Λ.divergence l v)) := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨W, hW, f, rfl⟩ := hT
    exact (commute_of_mem_closure_fluxLoopSet Λ hW φ v).mul_left (commute_diagEnd_diagEnd _ _)
  | zero => exact Commute.zero_left _
  | add T T' _ _ h h' => exact h.add_left h'
  | smul a T _ h => exact h.smul_left a

/-- **Gauge-invariant operators of a pure abelian gauge theory are spanned by Wilson loops after
diagonal operators.** On a finite lattice with flux group `X`, an operator on the flux basis with
finitely many flux transfers that commutes with the Gauss law `l ↦ φ (div_v l)` at every vertex,
for an injective `φ : X → 𝕜`, is a linear combination of products of Wilson loops of closed paths
raised by elements of `X`, after diagonal operators. Source: arXiv:1503.02312v2, lines 807–812,
and lines 815–887 for `ℤ_N`. -/
theorem mem_span_fluxLoopDiagSet_of_commute [Finite V] [IsDomain 𝕜] {φ : X → 𝕜}
    (hφ : Function.Injective φ) (T : Module.End 𝕜 ((E → X) →₀ 𝕜)) (U : Finset (E → X))
    (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U)
    (hT : ∀ v, Commute T (diagEnd fun l ↦ φ (Λ.divergence l v))) :
    T ∈ Submodule.span 𝕜 (fluxLoopDiagSet (𝕜 := 𝕜) Λ X) := by
  rw [eq_sum_raise_mul_diagEnd T U hU]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  by_cases hu : Λ.IsDivergenceFree u
  · exact Submodule.subset_span ⟨raise u, raise_mem_closure_fluxLoopSet Λ hu, _, rfl⟩
  · obtain ⟨v, hv⟩ := not_forall.mp hu
    have h0 : (fun l ↦ T (Finsupp.single l 1) (l + u)) = 0 := funext fun l ↦ by
      refine apply_single_apply_eq_zero_of_commute (hT v) fun h ↦ hv ?_
      rw [Lattice.divergence_add] at h
      exact left_eq_add.mp (hφ h)
    rw [h0, diagEnd_zero, mul_zero]
    exact Submodule.zero_mem _

/-- **An operator with finitely many flux transfers commutes with every Gauss law of a pure
abelian gauge theory if and only if it is a linear combination of products of Wilson loops after
diagonal operators**, for any flux group `X` and any injective `φ : X → 𝕜` giving the Gauss law
`l ↦ φ (div_v l)`. -/
theorem commute_divergence_iff_mem_span_fluxLoopDiagSet [Finite V] [IsDomain 𝕜] {φ : X → 𝕜}
    (hφ : Function.Injective φ) (T : Module.End 𝕜 ((E → X) →₀ 𝕜)) (U : Finset (E → X))
    (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U) :
    (∀ v, Commute T (diagEnd fun l ↦ φ (Λ.divergence l v))) ↔
      T ∈ Submodule.span 𝕜 (fluxLoopDiagSet (𝕜 := 𝕜) Λ X) :=
  ⟨mem_span_fluxLoopDiagSet_of_commute Λ hφ T U hU,
    fun h v ↦ commute_of_mem_span_fluxLoopDiagSet Λ h φ v⟩

end Group

section ZMod

/-! ### The `ℤ_N` theory

For `ℤ_N` the Gauss law of arXiv:1503.02312v2, lines 869–876, is
`G_n = Π_{l+} P†_{l+} Π_{l-} P_{l-}` with the clock operator `P |m⟩ = e^{imδ} |m⟩`: in the flux
basis it is the diagonal operator `l ↦ ω ^ div_n l` for the primitive `N`-th root of unity
`ω = e^{-iδ}` (`LGT.ZNClock` identifies `P` with the library's `ℤ_N` link). The Wilson loop of a
closed path raises the fluxes by its flow modulo `N`, and raising by `a` times the flow is the
`a`-th power of the Wilson loop. -/

variable {𝕜 : Type*} [CommRing 𝕜] {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  (Λ : Lattice V E) (N : ℕ)

/-- The Wilson loops of the pure `ℤ_N` theory in the flux basis: the operators raising the
fluxes by the flow of a closed path modulo `N`. -/
def zmodLoopSet : Set (Module.End 𝕜 ((E → ZMod N) →₀ 𝕜)) :=
  {W | ∃ (x : V) (p : Λ.Path x x), W = raise fun e ↦ (p.flow e : ZMod N)}

/-- The products of `ℤ_N` Wilson loops after diagonal operators. -/
def zmodLoopDiagSet : Set (Module.End 𝕜 ((E → ZMod N) →₀ 𝕜)) :=
  {T | ∃ W ∈ Submonoid.closure (zmodLoopSet (𝕜 := 𝕜) Λ N), ∃ f, T = W * diagEnd f}

omit [DecidableEq E] [Fintype E] in
theorem raise_nsmul {X : Type*} [AddCommGroup X] (n : ℕ) (u : X) :
    raise (𝕜 := 𝕜) (n • u) = raise u ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ← raise_mul_raise, ih, pow_succ]

omit [DecidableEq V] [Fintype E] in
/-- The Wilson loops raised by elements of `ZMod N` are the powers of the `ℤ_N` Wilson loops. -/
theorem closure_fluxLoopSet_zmod [NeZero N] :
    Submonoid.closure (fluxLoopSet (𝕜 := 𝕜) Λ (ZMod N)) =
      Submonoid.closure (zmodLoopSet (𝕜 := 𝕜) Λ N) := by
  refine le_antisymm (Submonoid.closure_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rintro _ ⟨x, p, a, rfl⟩
    have h : (fun e ↦ p.flow e • a) = a.val • fun e ↦ (p.flow e : ZMod N) := funext fun e ↦ by
      simp only [Pi.smul_apply, zsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    rw [h, raise_nsmul]
    exact Submonoid.pow_mem _
      (Submonoid.subset_closure (s := zmodLoopSet (𝕜 := 𝕜) Λ N) ⟨x, p, rfl⟩) _
  · rintro _ ⟨x, p, rfl⟩
    refine Submonoid.subset_closure ?_
    exact ⟨x, p, 1, by simp⟩

/-- The clock function `a ↦ ω ^ a` of a primitive `N`-th root of unity is injective on `ZMod N`. -/
theorem injective_pow_val [NeZero N] {ω : 𝕜} (hω : IsPrimitiveRoot ω N) :
    Function.Injective fun a : ZMod N ↦ ω ^ a.val :=
  fun _ _ h ↦ ZMod.val_injective N (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

/-- **Gauge-invariant operators of the pure `ℤ_N` theory are spanned by `ℤ_N` Wilson loops after
diagonal operators.** On a finite lattice, an operator on the flux basis of `ℤ_N` with finitely
many flux transfers commutes with the clock Gauss law `l ↦ ω ^ div_v l` at every vertex, for a
primitive `N`-th root of unity `ω`, if and only if it is a linear combination of products of
Wilson loops of closed paths after diagonal operators. Source: arXiv:1503.02312v2, lines 807–812
and 869–876. -/
theorem commute_clock_iff_mem_span_zmodLoopDiagSet [Finite V] [IsDomain 𝕜] [NeZero N] {ω : 𝕜}
    (hω : IsPrimitiveRoot ω N) (T : Module.End 𝕜 ((E → ZMod N) →₀ 𝕜))
    (U : Finset (E → ZMod N)) (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U) :
    (∀ v, Commute T (diagEnd fun l ↦ ω ^ (Λ.divergence l v).val)) ↔
      T ∈ Submodule.span 𝕜 (zmodLoopDiagSet (𝕜 := 𝕜) Λ N) := by
  rw [commute_divergence_iff_mem_span_fluxLoopDiagSet Λ (injective_pow_val N hω) T U hU]
  simp only [fluxLoopDiagSet, zmodLoopDiagSet, closure_fluxLoopSet_zmod]

end ZMod

end AbelianFlux

end LGT
