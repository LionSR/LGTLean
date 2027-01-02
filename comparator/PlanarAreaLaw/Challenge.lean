import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.CompletePartialOrder

/-!
# A gap implies the area law in the plane, for sites with infinitely many states

A finite set `E` of degrees of freedom, called links, sits on the points of a finite connected part
`Λ` of the square lattice. Every link has the same set `K` of basis states, finite or infinite, and
the states of the system are the square-summable functions on the configurations `E → K`. The
Hamiltonian is
```
H = Σ_e u_e(k_e) + Σ_p T_p,
```
with an energy `u_e` of every link, which is a function of its basis state and is not bounded, and
with bounded terms `T_p`. Nothing is cut off.

**The statement.** There is a constant `C`, which depends on the numbers in `Bounds` and on `Δ`
only, such that for every `Λ`, every such Hamiltonian, every ground state with a gap `Δ` and every
`A ⊆ Λ`, the entanglement entropy of the links in `A` is at most `C |∂A|`.

**The gap is a hypothesis.** No gap is proved here, and nothing is said about a continuum limit.

For `q < ∞` states of a site and terms of bounded norm, a gap implies the area law by Theorem 1.1 of
OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, with a constant
that depends on `q`. The proof of the present statement uses steps of that one.
-/

open Filter

open scoped ComplexConjugate ENNReal InnerProductSpace Matrix lp

noncomputable section

namespace LGTComparator.PlanarAreaLaw

/-! ### The lattice -/

/-- **The square lattice in `Λ ⊆ ℤ²`**: edges join nearest neighbours that both belong to `Λ`. -/
def lattice (Λ : Finset (ℤ × ℤ)) : SimpleGraph Λ :=
  SimpleGraph.fromRel fun v w ↦ w.val = v.val + (1, 0) ∨ w.val = v.val + (0, 1)

open scoped Classical in
/-- **The boundary** `∂A`: the pairs of nearest neighbours `v ∈ A`, `w ∈ Λ ∖ A`. -/
def boundary {Λ : Finset (ℤ × ℤ)} (A : Finset Λ) : Finset (Λ × Λ) :=
  Finset.univ.filter fun p ↦ p.1 ∈ A ∧ p.2 ∉ A ∧ (lattice Λ).Adj p.1 p.2

/-! ### The Hamiltonian -/

open scoped Classical in
/-- The basis vector `|x⟩` of `ℓ²(X)`. -/
def ket {X : Type*} (x : X) : ℓ²(X, ℂ) := lp.single 2 x 1

/-- **The numbers on which the constant of the area law may depend**, next to the gap. -/
structure Bounds where
  /-- the number of links at a point of the lattice -/
  b : ℕ
  /-- the range of a term -/
  R : ℕ
  /-- the number of terms that act on a link -/
  n : ℕ
  /-- the norm of a term -/
  τ : ℝ
  /-- the number of products in a term -/
  N : ℕ
  /-- the coefficient of a product in a term -/
  J : ℝ
  /-- the growth of the energy of a link with the height -/
  φ : ℕ → ℝ
  /-- the coefficient in the upper bound of the energy of a link -/
  c : ℝ
  /-- the power in the upper bound of the energy of a link -/
  a : ℕ
  /-- an inverse temperature -/
  β : ℝ
  /-- the partition function of a link at this temperature -/
  Z : ℝ

variable {E K P : Type*} [Fintype E] [Fintype P]

/-- `T` is **a sum of `N` products of operators on the links in `S`**,
`T = Σ_i z_i ⨂_e O_{i,e}` with `|z_i| ≤ J`, `‖O_{i,e}‖ ≤ 1` and `O_{i,e} = 1` for `e ∉ S`. The
equation is stated for the matrix elements `⟨x| T |y⟩`. -/
def IsSumOfProducts (S : Finset E) (T : ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ)) (N : ℕ) (J : ℝ) : Prop :=
  ∃ (z : Fin N → ℂ) (O : Fin N → E → ℓ²(K, ℂ) →L[ℂ] ℓ²(K, ℂ)),
    (∀ i, ‖z i‖ ≤ J) ∧ (∀ i e, ‖O i e‖ ≤ 1) ∧ (∀ i, ∀ e ∉ S, O i e = 1) ∧
      ∀ x y : E → K, T (ket y) x = ∑ i, z i * ∏ e, O i e (ket (y e)) (x e)

open scoped Classical in
/-- **The hypotheses on the Hamiltonian** `H = Σ_e u_e(k_e) + Σ_p T_p`. The link `e` is at the point
`pos e` of `Λ`, and `T_p` acts on the links in `S_p`. A function `f : K → ℕ`, the height, measures
how far a basis state is from the state `o`, as `|l|` does for an integer electric flux `l`. -/
structure IsPlanar (D : Bounds) {Λ : Finset (ℤ × ℤ)} (pos : E → Λ) (u : E → K → ℝ)
    (T : P → ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ)) (S : P → Finset E) (f : K → ℕ) (o : K) : Prop where
  /-- At most `b` links are at the same point. -/
  card_links_le : ∀ v, (Finset.univ.filter fun e ↦ pos e = v).card ≤ D.b
  /-- The links of a term are within distance `R` of each other, in the graph of `Λ`. -/
  range_le : ∀ p, ∀ e ∈ S p, ∀ e' ∈ S p, (lattice Λ).edist (pos e) (pos e') ≤ D.R
  /-- At most `n` terms act on a link. -/
  card_terms_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ D.n
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ p, IsSelfAdjoint (T p)
  /-- The terms have norm at most `τ`. -/
  norm_le : ∀ p, ‖T p‖ ≤ D.τ
  /-- Every term is a sum of `N` products of operators on the links in `S_p`. -/
  isSumOfProducts : ∀ p, IsSumOfProducts (S p) (T p) D.N D.J
  /-- A term changes the height of a link by at most one: `⟨x| T_p |y⟩ = 0` if the height of a link
  in `x` is larger by more than one than in `y`; the terms are self-adjoint. -/
  height_le : ∀ p e (x y : E → K), f (y e) + 1 < f (x e) → T p (ket y) x = 0
  /-- The energy of a link is nonnegative. -/
  energy_nonneg : ∀ e l, 0 ≤ u e l
  /-- The energy of a link vanishes in the state `o`. -/
  energy_zero : ∀ e, u e o = 0
  /-- The energy of a link grows with the height. -/
  le_energy : ∀ e l, D.φ (f l) ≤ u e l
  /-- The energy of a link grows at most like a power of the height. -/
  energy_le : ∀ e l, u e l ≤ D.c * (1 + f l) ^ D.a
  /-- The partition function of a link is at most `Z` at one temperature. -/
  partition_le : ∀ e (s : Finset K), ∑ l ∈ s, Real.exp (-(D.β * u e l)) ≤ D.Z

/-- `Ω` is **a normalized ground state of `H = Σ_e u_e(k_e) + Σ_p T_p` with the energy `E₀` and the
gap `Δ`**: `H Ω = E₀ Ω`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for every `y` with finite support that is
orthogonal to `Ω`. -/
structure IsGappedGroundState (u : E → K → ℝ) (T : P → ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ))
    (Ω : ℓ²(E → K, ℂ)) (E₀ Δ : ℝ) : Prop where
  norm_eq_one : ‖Ω‖ = 1
  eigen : ∀ k, ((∑ e, u e (k e) : ℝ) : ℂ) * Ω k + ∑ p, T p Ω k = E₀ * Ω k
  gap : ∀ y : ℓ²(E → K, ℂ), (Function.support y).Finite → ⟪Ω, y⟫_ℂ = 0 →
    (E₀ + Δ) * ‖y‖ ^ 2 ≤ ∑' k, (∑ e, u e (k e)) * ‖y k‖ ^ 2 + ∑ p, (⟪y, T p y⟫_ℂ).re

/-! ### The entropy -/

/-- For a finite matrix `M` with `M Mᴴ = p ρ`, where `ρ` is a density matrix, the number `p S(ρ)`
with `S(ρ) = -tr ρ log ρ`. -/
def weightedEntropy {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i, Real.negMulLog ((Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues i) -
    Real.negMulLog (Matrix.trace (M * Mᴴ)).re

open scoped Classical in
/-- The configuration with the values `x` on the links in `B` and `y` on the others. -/
def glue {B : Finset E} (x : {e // e ∈ B} → K) (y : {e // e ∉ B} → K) : E → K :=
  fun e ↦ if h : e ∈ B then x ⟨e, h⟩ else y ⟨e, h⟩

/-- **The entanglement entropy** of the links in `B` in the state `ψ`, with values in `[0, ∞]`: the
supremum over all finite sets of configurations of `B` and of its complement of `p S(ρ)`, where `p`
is the weight of the restriction of `ψ` to these configurations and `ρ` the reduced density matrix
of the normalized restriction. The number `p S(ρ)` does not decrease when configurations are
added. -/
def entropy (ψ : (E → K) → ℂ) (B : Finset E) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (n : ℕ) (x : Fin m ↪ ({e // e ∈ B} → K)) (y : Fin n ↪ ({e // e ∉ B} → K)),
    ENNReal.ofReal (weightedEntropy (Matrix.of fun i j ↦ ψ (glue (x i) (y j))))

open scoped Classical in
/-- The links at the points of `A`. -/
def linksOf {Λ : Finset (ℤ × ℤ)} (pos : E → Λ) (A : Finset Λ) : Finset E :=
  Finset.univ.filter fun e ↦ pos e ∈ A

/-! ### The statement -/

/-- **A gap implies the area law in the plane, for links with any number of states.** If the energy
of a link tends to infinity with the height, then `C` depends on the bounds `D` and on the gap `Δ`
only: not on `Λ`, on the set `K` of states of a link, on the Hamiltonian, on `Ω` or on `A`. -/
theorem entropy_le_of_gap (D : Bounds) (hφ : Tendsto D.φ atTop atTop) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, ∀ {E K P : Type*} [Fintype E] [Fintype P] {Λ : Finset (ℤ × ℤ)} (pos : E → Λ)
      (u : E → K → ℝ) (T : P → ℓ²(E → K, ℂ) →L[ℂ] ℓ²(E → K, ℂ)) (S : P → Finset E) (f : K → ℕ)
      (o : K) (Ω : ℓ²(E → K, ℂ)) (E₀ : ℝ), (lattice Λ).Preconnected → IsPlanar D pos u T S f o →
      IsGappedGroundState u T Ω E₀ Δ →
      ∀ A : Finset Λ, entropy Ω (linksOf pos A) ≤ ENNReal.ofReal (C * (boundary A).card) := by
  sorry

end LGTComparator.PlanarAreaLaw
