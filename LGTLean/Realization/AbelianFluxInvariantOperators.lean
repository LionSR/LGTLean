/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CycleDecomposition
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
flows of closed paths, so `raise u` is a product of Wilson loops.

The argument needs only the group of flux configurations, the Gauss laws `l ↦ φ (d_v l)` for an
injective `φ`, and generators of the configurations without divergence
(`LGT.AbelianFlux.commute_iff_mem_span_raiseDiagSet`). It is applied to

* the fluxes `l : E →₀ X` on finitely many links of a lattice that may be infinite, such as `ℤ^d`,
  with values in any abelian group `X`; a divergence-free one is a sum of flows of closed paths by
  `LGT.Lattice.mem_closure_flowFinsupp_iff`;
* all fluxes `l : E → X` on a finite lattice, for `X = ℤ`, for any `X`, and for `X = ZMod N`, where
  the Gauss law is the clock operator `l ↦ ω ^ div_v l` of a primitive `N`-th root of unity, the
  Gauss law `G_n = Π P†_{l+} Π P_{l-}` of the source.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 749–760 (the
Abelian Gauss law in the flux basis, without dynamical matter) and lines 807–812 ("the only two
possibilities of contracting gauge invariant operators are traces of products of group elements
along closed loops, or along open loops, bounded by two fermionic operators on the edges"), here
without matter, where only the closed loops remain, and lines 815–887 (the `ℤ_N` theory with
static charges, its Gauss law at lines 869–876). The source asserts the statement.

**Scope restriction (abelian flux basis, finitely many flux transfers):** the statement is
proved for the untruncated `U(1)` theory and for any abelian flux group, `ℤ_N` included, in the
flux basis, for operators with finitely many flux transfers; the source speaks of general gauge
groups and does not restrict the operators. Documented in
`docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

## Main definitions

* `LGT.AbelianFlux.raiseDiagSet` — products of shifts by given flux configurations after diagonal
  operators.
* `LGT.AbelianFlux.loopDiagSet`, `LGT.AbelianFlux.fluxLoopDiagSet`,
  `LGT.AbelianFlux.zmodLoopDiagSet` — products of Wilson loops after diagonal operators on a finite
  lattice, for fluxes in `ℤ`, in any abelian group and in `ZMod N`.

## Main results

* `LGT.AbelianFlux.apply_single_apply_eq_zero_of_commute` — an operator commuting with a
  diagonal operator has no matrix elements between basis states of different eigenvalues.
* `LGT.AbelianFlux.eq_sum_raise_mul_diagEnd` — an operator with finitely many flux transfers as
  a sum of shifts after diagonal operators.
* `LGT.AbelianFlux.commute_divergenceFinsupp_iff_mem_span`,
  `LGT.AbelianFlux.commute_divergenceFinsupp_iff_mem_span_one` — **on any lattice, finite or not, an
  operator with finitely many flux transfers commutes with every Gauss law if and only if it is a
  linear combination of products of Wilson loops after diagonal operators**.
* `LGT.AbelianFlux.commute_divergence_iff_mem_span`,
  `LGT.AbelianFlux.commute_divergence_iff_mem_span_fluxLoopDiagSet`,
  `LGT.AbelianFlux.commute_clock_iff_mem_span_zmodLoopDiagSet` — the same for all fluxes on a finite
  lattice.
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

/-- The products of the shifts by elements of `S` after diagonal operators. -/
def raiseDiagSet (S : Set X) : Set (Module.End 𝕜 (X →₀ 𝕜)) :=
  {T | ∃ W ∈ Submonoid.closure {W | ∃ u ∈ S, W = raise u}, ∃ f, T = W * diagEnd f}

/-- **The operators commuting with a family of diagonal operators.** Let the Gauss laws be the
diagonal operators `l ↦ φ (d_v l)` for additive maps `d_v` on the group of flux configurations and
an injective `φ`, and let `S` generate the configurations with `d_v u = 0` for all `v`. An operator
with finitely many flux transfers commutes with every Gauss law if and only if it is a linear
combination of products of shifts by elements of `S` after diagonal operators. -/
theorem commute_iff_mem_span_raiseDiagSet [IsDomain 𝕜] {A V : Type*} [AddCommGroup A]
    (d : V → X →+ A) {φ : A → 𝕜} (hφ : Function.Injective φ) {S : Set X}
    (hS : ∀ u, u ∈ AddSubmonoid.closure S ↔ ∀ v, d v u = 0) (T : Module.End 𝕜 (X →₀ 𝕜))
    (U : Finset X) (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U) :
    (∀ v, Commute T (diagEnd fun l ↦ φ (d v l))) ↔
      T ∈ Submodule.span 𝕜 (raiseDiagSet (𝕜 := 𝕜) S) := by
  constructor
  · intro hT
    rw [eq_sum_raise_mul_diagEnd T U hU]
    refine Submodule.sum_mem _ fun u _ ↦ ?_
    by_cases hu : ∀ v, d v u = 0
    · refine Submodule.subset_span ⟨raise u, ?_, _, rfl⟩
      replace hu := (hS u).mpr hu
      clear * - hu
      induction hu using AddSubmonoid.closure_induction with
      | mem u hu => exact Submonoid.subset_closure ⟨u, hu, rfl⟩
      | zero => rw [raise_zero]; exact Submonoid.one_mem _
      | add u w _ _ h h' => rw [← raise_mul_raise]; exact Submonoid.mul_mem _ h h'
    · obtain ⟨v, hv⟩ := not_forall.mp hu
      have h0 : (fun l ↦ T (Finsupp.single l 1) (l + u)) = 0 := funext fun l ↦ by
        refine apply_single_apply_eq_zero_of_commute (hT v) fun h ↦ hv ?_
        rw [map_add] at h
        exact left_eq_add.mp (hφ h)
      rw [h0, diagEnd_zero, mul_zero]
      exact Submodule.zero_mem _
  · intro hT v
    clear hU
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨W, hW, f, rfl⟩ := hT
      refine Commute.mul_left ?_ (commute_diagEnd_diagEnd _ _)
      induction hW using Submonoid.closure_induction with
      | mem W hW =>
        obtain ⟨u, hu, rfl⟩ := hW
        refine commute_raise_diagEnd fun l ↦ ?_
        rw [map_add, (hS u).mp (AddSubmonoid.subset_closure hu) v, add_zero]
      | one => exact Commute.one_left _
      | mul W W' _ _ h h' => exact h.mul_left h'
    | zero => exact Commute.zero_left _
    | add T T' _ _ h h' => exact h.add_left h'
    | smul a T _ h => exact h.smul_left a

end Transfer

section Lattice

variable {𝕜 : Type*} [CommRing 𝕜] [IsDomain 𝕜] {V E : Type*} [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) {X : Type*} [AddCommGroup X]

/-! ### Fluxes on finitely many links of any lattice -/

/-- **Gauge-invariant operators of a pure abelian gauge theory on a lattice that may be infinite.**
The basis states are the fluxes `l : E →₀ X` on finitely many links, with values in any abelian
group `X`. An operator with finitely many flux transfers commutes with the Gauss law
`l ↦ φ (div_v l)` at every vertex, for an injective `φ : X → 𝕜`, if and only if it is a linear
combination of products of Wilson loops of closed paths, raised by elements of `X`, after diagonal
operators. Source: arXiv:1503.02312v2, lines 807–812, and lines 815–887 for `ℤ_N`. -/
theorem commute_divergenceFinsupp_iff_mem_span {φ : X → 𝕜} (hφ : Function.Injective φ)
    (T : Module.End 𝕜 ((E →₀ X) →₀ 𝕜)) (U : Finset (E →₀ X))
    (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U) :
    (∀ v, Commute T (diagEnd fun l ↦ φ (Λ.divergenceFinsupp v l))) ↔
      T ∈ Submodule.span 𝕜 (raiseDiagSet (𝕜 := 𝕜)
        {u | ∃ (x : V) (p : Λ.Path x x) (a : X), u = p.flowFinsupp a}) :=
  commute_iff_mem_span_raiseDiagSet Λ.divergenceFinsupp hφ
    (fun _ ↦ Lattice.mem_closure_flowFinsupp_iff) T U hU

/-- **The same with unweighted Wilson loops**, when every flux is a multiple of one: for `U(1)`,
`X = ℤ`, and for `ℤ_N`, `X = ZMod N`, the Wilson loops are the operators raising the fluxes by the
flow of a closed path. -/
theorem commute_divergenceFinsupp_iff_mem_span_one {R : Type*} [Ring R]
    (hR : Function.Surjective (Int.cast : ℤ → R)) {φ : R → 𝕜} (hφ : Function.Injective φ)
    (T : Module.End 𝕜 ((E →₀ R) →₀ 𝕜)) (U : Finset (E →₀ R))
    (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U) :
    (∀ v, Commute T (diagEnd fun l ↦ φ (Λ.divergenceFinsupp v l))) ↔
      T ∈ Submodule.span 𝕜 (raiseDiagSet (𝕜 := 𝕜)
        {u | ∃ (x : V) (p : Λ.Path x x), u = p.flowFinsupp (1 : R)}) :=
  commute_iff_mem_span_raiseDiagSet Λ.divergenceFinsupp hφ
    (fun _ ↦ by rw [Lattice.closure_flowFinsupp_one hR]; exact Lattice.mem_closure_flowFinsupp_iff)
    T U hU

/-! ### Finite lattices -/

variable [Fintype E]

omit [DecidableEq E] in
/-- **The finite case**: on a finite lattice the basis states are all fluxes `l : E → X`. The set
`S` generates the divergence-free fluxes `E →₀ X`. -/
theorem commute_divergence_iff_mem_span_raiseDiagSet {φ : X → 𝕜} (hφ : Function.Injective φ)
    {S : Set (E →₀ X)}
    (hS : ∀ u, u ∈ AddSubmonoid.closure S ↔ ∀ v, Λ.divergenceFinsupp v u = 0)
    (T : Module.End 𝕜 ((E → X) →₀ 𝕜)) (U : Finset (E → X))
    (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U) :
    (∀ v, Commute T (diagEnd fun l ↦ φ (Λ.divergence l v))) ↔
      T ∈ Submodule.span 𝕜 (raiseDiagSet (𝕜 := 𝕜) ((fun w : E →₀ X ↦ (w : E → X)) '' S)) := by
  let d : V → (E → X) →+ X := fun v ↦
    AddMonoidHom.mk' (fun l ↦ Λ.divergence l v) fun l k ↦ Lattice.divergence_add l k v
  refine commute_iff_mem_span_raiseDiagSet d hφ (fun u ↦ ?_) T U hU
  let ι : (E →₀ X) →+ E → X := Finsupp.coeFnAddHom
  obtain ⟨w, rfl⟩ : ∃ w, ι w = u := Finsupp.equivFunOnFinite.surjective u
  have h1 : ι w ∈ AddSubmonoid.closure (ι '' S) ↔ w ∈ AddSubmonoid.closure S := by
    rw [← AddMonoidHom.map_mclosure, AddSubmonoid.mem_map]
    exact ⟨fun ⟨w', hw', h⟩ ↦ (Finsupp.ext (congrFun h) : w' = w) ▸ hw', fun h ↦ ⟨w, h, rfl⟩⟩
  exact h1.trans ((hS w).trans (forall_congr' fun v ↦ by
    rw [Lattice.divergenceFinsupp_eq_divergence]; rfl))

variable (𝕜) in
/-- The products of Wilson loops after diagonal operators, for integer fluxes on a finite lattice:
a Wilson loop raises the fluxes by the flow of a closed path, as
`LGT.FluxMatter.wilsonLoop_tensorBasis` on the gauge field alone. -/
def loopDiagSet : Set (Module.End 𝕜 ((E → ℤ) →₀ 𝕜)) :=
  raiseDiagSet {u | ∃ (x : V) (p : Λ.Path x x), u = p.flow}

variable (𝕜 X) in
/-- The same for any flux group `X`: raising by `a ∈ X` times the flow of a closed path. -/
def fluxLoopDiagSet : Set (Module.End 𝕜 ((E → X) →₀ 𝕜)) :=
  raiseDiagSet {u | ∃ (x : V) (p : Λ.Path x x) (a : X), u = fun e ↦ p.flow e • a}

variable (𝕜) in
/-- The same for `ℤ_N`: raising by the flow of a closed path modulo `N`. -/
def zmodLoopDiagSet (N : ℕ) : Set (Module.End 𝕜 ((E → ZMod N) →₀ 𝕜)) :=
  raiseDiagSet {u | ∃ (x : V) (p : Λ.Path x x), u = fun e ↦ (p.flow e : ZMod N)}

/-- **An operator with finitely many flux transfers commutes with every Gauss law of the pure
`U(1)` theory on a finite lattice if and only if it is a linear combination of products of Wilson
loops after diagonal operators** (functions of the electric fluxes). Source: arXiv:1503.02312v2,
lines 749–760 and 807–812. -/
theorem commute_divergence_iff_mem_span [CharZero 𝕜]
    (T : Module.End 𝕜 ((E → ℤ) →₀ 𝕜)) (U : Finset (E → ℤ))
    (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U) :
    (∀ v, Commute T (diagEnd fun l ↦ ((Λ.divergence l v : ℤ) : 𝕜))) ↔
      T ∈ Submodule.span 𝕜 (loopDiagSet 𝕜 Λ) := by
  rw [commute_divergence_iff_mem_span_raiseDiagSet Λ Int.cast_injective (fun _ ↦ by
    rw [Lattice.closure_flowFinsupp_one (Λ := Λ) (R := ℤ) fun n ↦ ⟨n, n.cast_id⟩]
    exact Lattice.mem_closure_flowFinsupp_iff) T U hU, loopDiagSet]
  suffices h : (fun w : E →₀ ℤ ↦ (w : E → ℤ)) '' {u | ∃ (x : V) (p : Λ.Path x x),
      u = p.flowFinsupp 1} = {u | ∃ (x : V) (p : Λ.Path x x), u = p.flow} by rw [h]
  ext u
  constructor
  · rintro ⟨_, ⟨x, p, rfl⟩, rfl⟩
    exact ⟨x, p, funext fun e ↦ by simp⟩
  · rintro ⟨x, p, rfl⟩
    exact ⟨_, ⟨x, p, rfl⟩, funext fun e ↦ by simp⟩

/-- **The same for any flux group `X`** and any injective `φ : X → 𝕜` giving the Gauss law
`l ↦ φ (div_v l)`. -/
theorem commute_divergence_iff_mem_span_fluxLoopDiagSet {φ : X → 𝕜}
    (hφ : Function.Injective φ) (T : Module.End 𝕜 ((E → X) →₀ 𝕜)) (U : Finset (E → X))
    (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U) :
    (∀ v, Commute T (diagEnd fun l ↦ φ (Λ.divergence l v))) ↔
      T ∈ Submodule.span 𝕜 (fluxLoopDiagSet 𝕜 Λ X) := by
  rw [commute_divergence_iff_mem_span_raiseDiagSet Λ hφ
    (fun _ ↦ Lattice.mem_closure_flowFinsupp_iff) T U hU, fluxLoopDiagSet]
  suffices h : (fun w : E →₀ X ↦ (w : E → X)) '' {u | ∃ (x : V) (p : Λ.Path x x) (a : X),
      u = p.flowFinsupp a} =
      {u | ∃ (x : V) (p : Λ.Path x x) (a : X), u = fun e ↦ p.flow e • a} by rw [h]
  ext u
  constructor
  · rintro ⟨_, ⟨x, p, a, rfl⟩, rfl⟩
    exact ⟨x, p, a, rfl⟩
  · rintro ⟨x, p, a, rfl⟩
    exact ⟨_, ⟨x, p, a, rfl⟩, rfl⟩

omit [IsDomain 𝕜] in
/-- The clock function `a ↦ ω ^ a` of a primitive `N`-th root of unity is injective on `ZMod N`. -/
theorem injective_pow_val {N : ℕ} [NeZero N] {ω : 𝕜} (hω : IsPrimitiveRoot ω N) :
    Function.Injective fun a : ZMod N ↦ ω ^ a.val :=
  fun _ _ h ↦ ZMod.val_injective N (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

/-- **The same for `ℤ_N`** with the clock Gauss law `l ↦ ω ^ div_v l` of a primitive `N`-th root
of unity `ω`. The Gauss law of arXiv:1503.02312v2, lines 869–876, is
`G_n = Π_{l+} P†_{l+} Π_{l-} P_{l-}` with the clock operator `P |m⟩ = e^{imδ} |m⟩`, so
`ω = e^{-iδ}` (`LGT.ZNClock` identifies `P` with the library's `ℤ_N` link). -/
theorem commute_clock_iff_mem_span_zmodLoopDiagSet (N : ℕ) [NeZero N] {ω : 𝕜}
    (hω : IsPrimitiveRoot ω N) (T : Module.End 𝕜 ((E → ZMod N) →₀ 𝕜))
    (U : Finset (E → ZMod N)) (hU : ∀ l l', T (Finsupp.single l 1) l' ≠ 0 → l' - l ∈ U) :
    (∀ v, Commute T (diagEnd fun l ↦ ω ^ (Λ.divergence l v).val)) ↔
      T ∈ Submodule.span 𝕜 (zmodLoopDiagSet 𝕜 Λ N) := by
  rw [commute_divergence_iff_mem_span_raiseDiagSet Λ (injective_pow_val hω) (fun _ ↦ by
    rw [Lattice.closure_flowFinsupp_one (Λ := Λ) (R := ZMod N) ZMod.intCast_surjective]
    exact Lattice.mem_closure_flowFinsupp_iff) T U hU, zmodLoopDiagSet]
  suffices h : (fun w : E →₀ ZMod N ↦ (w : E → ZMod N)) '' {u | ∃ (x : V) (p : Λ.Path x x),
      u = p.flowFinsupp 1} =
      {u | ∃ (x : V) (p : Λ.Path x x), u = fun e ↦ (p.flow e : ZMod N)} by rw [h]
  ext u
  constructor
  · rintro ⟨_, ⟨x, p, rfl⟩, rfl⟩
    exact ⟨x, p, funext fun e ↦ by simp⟩
  · rintro ⟨x, p, rfl⟩
    exact ⟨_, ⟨x, p, rfl⟩, funext fun e ↦ by simp⟩

end Lattice

end AbelianFlux

end LGT
