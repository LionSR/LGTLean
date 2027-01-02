/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LevelFrame
import LGTLean.Examples.FreeVertexOrder

/-!
# Bases of a space of fermion states with given vertex occupations

Consider lattice fermions with colours in a finite set `n` at the vertices `V` of a lattice with
links `E`. In the site representation a state is a square-summable function of the configurations,
which assign a set of colours to every vertex and a basis label `κ` to every link. Let `k_v ≤ |n|`
be the number of fermions at the vertex `v`.

Let `Ψ_i` and `φ_i`, `i ∈ α`, be finite families of states and `c_i : V → ℕ` lists of occupation
numbers. The property `IsNumberProfile c Ψ φ u v` says that the `φ_i` are orthonormal, lie in the
span of the `Ψ_i`, and behave in all measurements of the numbers of fermions as states with the
occupations `c_i`: for every set `S` of vertices, every function `f` of the numbers on `S` with
`|f| ≤ 1`, and all unit vectors `a`, `b` of coefficients,

`|⟨∑_i a_i φ_i, f ∑_i b_i φ_i⟩ - ∑_i conj a_i b_i f(c_i)| ≤ u |S| + v`.

This includes the matrix elements between different `φ_i`. We show that such a basis arises from a
family with the property `LGT.PatternGap.IsDiagonalBasis`, the corresponding statement, with the
error `a |S| + 3q`, for the diagonal observables, `|f| ≤ 1`, that commute with the local operators
away from a set `S` of links and vertices. Its labels are fillings of the vertices.

## Main definitions

* `LGT.YangMills.MatterSites.IsNumberProfile`: the property above.
* `LGT.YangMills.MatterSites.occupationTable`: the occupations of a filling with full or empty
  vertices.

## Main results

* `LGT.YangMills.MatterSites.numberProfile_of_filling`: the construction of such a basis.
* `LGT.YangMills.MatterSites.IsNumberProfile.entry`: the matrix elements of a single observable.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.YangMills.MatterSites

open RepFunctions GaugeSystem

variable {V E κ n α : Type*} [Fintype α] [Fintype n]

/-- The `φ_i` are an orthonormal family in the span of the `Ψ_i`, and every function `f` of the
numbers of fermions on a set `S` of vertices, `|f| ≤ 1`, acts on their span as the diagonal matrix
with entries `f(c_i)`, up to an error `u |S| + v` in operator norm. -/
structure IsNumberProfile (c : α → V → ℕ)
    (Ψ φ : α → ConfigL2 (E ⊕ V) (κ × Finset n)) (u v : ℝ) : Prop where
  /-- The family `φ` is orthonormal. -/
  orthonormal : Orthonormal ℂ φ
  /-- Every `φ_i` is a linear combination of the `Ψ_j`. -/
  mem_span : ∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)
  /-- The bound `u |S| + v` for the matrix elements of a function of the numbers on `S` between
  unit vectors of the span. -/
  near : ∀ (S : Finset V) (f : (V → ℕ) → ℝ),
    (∀ k, (∀ z, k z ≤ Fintype.card n) → |f k| ≤ 1) →
    (∀ k k' : V → ℕ, (∀ z ∈ S, k z = k' z) → f k = f k') →
    ∀ A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n),
    (∀ ψ x, A ψ x = (f fun z ↦ (x (.inr z)).2.card : ℂ) * ψ x) →
    ∀ a b : α → ℂ, ∑ i, ‖a i‖ ^ 2 = 1 → ∑ i, ‖b i‖ ^ 2 = 1 →
      ‖⟪∑ i, a i • φ i, A (∑ i, b i • φ i)⟫_ℂ -
        ∑ i, starRingEnd ℂ (a i) * (b i * f (c i))‖ ≤ u * S.card + v

/-- The property `IsNumberProfile` is preserved if the error constants `u` and `v` are increased. -/
theorem IsNumberProfile.mono {c : α → V → ℕ}
    {Ψ φ : α → ConfigL2 (E ⊕ V) (κ × Finset n)} {u v u' v' : ℝ}
    (h : IsNumberProfile c Ψ φ u v) (hu : u ≤ u') (hv : v ≤ v') :
    IsNumberProfile c Ψ φ u' v' :=
  ⟨h.orthonormal, h.mem_span, fun S f hf hl A hA a b ha hb ↦
    (h.near S f hf hl A hA a b ha hb).trans
      (add_le_add (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)) hv)⟩

/-- If the `Ψ_i` are orthonormal as well, the families `φ` and `Ψ` have the same span. -/
theorem IsNumberProfile.span_eq {c : α → V → ℕ}
    {Ψ φ : α → ConfigL2 (E ⊕ V) (κ × Finset n)} {u v : ℝ}
    (h : IsNumberProfile c Ψ φ u v) (ho : Orthonormal ℂ Ψ) :
    Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ) := by
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact h.mem_span i
  · rw [finrank_span_eq_card h.orthonormal.linearIndependent,
      finrank_span_eq_card ho.linearIndependent]

/-- For a function `f` of the numbers on `S` with `|f| ≤ 1`, the matrix element between `φ_i` and
`φ_j` differs from `f(c_i)` if `i = j`, and from zero if `i ≠ j`, by at most `u |S| + v`. -/
theorem IsNumberProfile.entry [DecidableEq α] {c : α → V → ℕ}
    {Ψ φ : α → ConfigL2 (E ⊕ V) (κ × Finset n)} {u v : ℝ}
    (h : IsNumberProfile c Ψ φ u v) (S : Finset V) (f : (V → ℕ) → ℝ)
    (hf : ∀ k, (∀ z, k z ≤ Fintype.card n) → |f k| ≤ 1)
    (hl : ∀ k k' : V → ℕ, (∀ z ∈ S, k z = k' z) → f k = f k')
    (A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
    (hA : ∀ ψ x, A ψ x = (f fun z ↦ (x (.inr z)).2.card : ℂ) * ψ x) (i j : α) :
    ‖⟪φ i, A (φ j)⟫_ℂ - if i = j then (f (c i) : ℂ) else 0‖ ≤ u * S.card + v := by
  let d := fun i k : α ↦ if k = i then (1 : ℂ) else 0
  have hd : ∀ i, ∑ k, ‖d i k‖ ^ 2 = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i (by intro j _ hj; simp [d, hj]) (by simp)]
    simp [d]
  have h1 := h.near S f hf hl A hA (d i) (d j) (hd i) (hd j)
  have he : ∀ i, ∑ k, d i k • φ k = φ i := fun i ↦ by simp [d, ite_smul]
  rw [he, he, Finset.sum_eq_single i (by intro k _ hk; simp [d, hk]) (by simp)] at h1
  simpa [d, ite_mul] using h1

/-- The occupation numbers of a filling: `N` at the vertices with `s v = true` and at those with
`p i v = true`, and `0` at the others. -/
def occupationTable (N : ℕ) (s : V → Bool) (p : α → V → Bool) (i : α) (v : V) : ℕ :=
  if s v || p i v then N else 0

/-- A family `φ` with the property `IsDiagonalBasis` with errors `a` and `q`, labelled by the
fillings `p i` of the vertices with `s v = false`, has the occupation numbers of these fillings in
the sense of `IsNumberProfile`, with errors `a` and `3q`. -/
theorem numberProfile_of_filling {G : Type*} [Group G] [LinearOrder n]
    [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {D : G →* Matrix n n ℂ}
    {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
    {Ji m₀ : ℝ} {s : V → Bool} {r : V ↪ ℕ} {p : α → V → Bool}
    {Ψ φ : α → ConfigL2 (E ⊕ V) (κ × Finset n)} {a q : ℝ}
    (h : IsDiagonalBasis (freeSpace b Λ o u Ji m₀ s r)
      (fun i ↦ fillingState n E o s (p i)) Ψ φ a q) :
    IsNumberProfile (occupationTable (Fintype.card n) s p) Ψ φ a (3 * q) := by
  refine ⟨h.orthonormal, h.mem_span, fun S f hf hl A hA x y hx hy ↦ ?_⟩
  let g := fun z : E ⊕ V → κ × Finset n ↦ f fun v ↦ (z (.inr v)).2.card
  have hg : ∀ z, |g z| ≤ 1 := fun z ↦ hf _ (fun v ↦ (z (.inr v)).2.card_le_univ)
  have he : A = mulOp g 1 hg := ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun z ↦ hA ψ z)
  have hval : ∀ i, g (fillingState n E o s (p i)) = f (occupationTable (Fintype.card n) s p i) :=
    fun i ↦ congrArg f (funext fun v ↦ by
      change (fill n (s v || p i v)).card = _
      rw [card_fill]
      rfl)
  subst A
  have h1 := h.near (S.map .inr) g hg
    (fun X hX B hB ↦ commute_of_numberFunction r hl hA hX hB) x y hx hy
  simpa only [hval, Finset.card_map] using h1

end LGT.YangMills.MatterSites
