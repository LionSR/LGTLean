/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Order.CompletePartialOrder

/-!
# The area law for compact QED in 2+1 dimensions without a cutoff, given the gap

Compact QED on the `L × L` square lattice: the electric flux of every link is an arbitrary integer,
and the Hamiltonian is
```
H = (g² / 2) Σ_e l_e² - (1 / (2 g²)) Σ_p (U_p + U_p†),
```
where `U_p` shifts the fluxes around the plaquette `p`. It is unbounded, and every link has
infinitely many states.

**The statement.** For every coupling `g ≠ 0` and every `Δ > 0` there is a constant `C` such that
for every `L`, every ground state with a gap `Δ` among the states without static charges, and every
set `A` of vertices, the entropy of the links that belong to `A` is at most `C |∂A|`. So a gap that
is uniform in the volume implies an area law with a constant that is uniform in the volume, without
a cutoff of the fluxes.

**The gap is a hypothesis.** It is proved at strong coupling only, for `g⁴ ≥ 40 e`; there the second
statement gives the area law without a hypothesis. For the other couplings nothing is proved about
the gap. Nothing is said about a continuum limit.
-/

open Matrix

open scoped ComplexConjugate ENNReal lp

noncomputable section

namespace LGTComparator.CompactQEDAreaLaw

/-! ### The lattice -/

/-- The vertices of the `L × L` square lattice. -/
abbrev Vertex (L : ℕ) : Type := Fin L × Fin L

/-- The links: every vertex `v` carries the link `(v, 0)` to the right and the link `(v, 1)`
upwards. The links at the right and at the upper side end at additional points. -/
abbrev Link (L : ℕ) : Type := Vertex L × Fin 2

/-- The points at which links start or end. -/
abbrev Point (L : ℕ) : Type := Fin (L + 1) × Fin (L + 1)

variable {L : ℕ}

/-- The start of a link. -/
def source (e : Link L) : Point L := (e.1.1.castSucc, e.1.2.castSucc)

/-- The end of a link. -/
def target (e : Link L) : Point L :=
  if e.2 = 0 then (e.1.1.succ, e.1.2.castSucc) else (e.1.1.castSucc, e.1.2.succ)

variable (L) in
/-- The plaquettes, given by the lower left corner. -/
abbrev Plaquette : Type := {v : Vertex L // (v.1 : ℕ) + 1 < L ∧ (v.2 : ℕ) + 1 < L}

/-- The lower right corner of a plaquette. -/
def Plaquette.right (p : Plaquette L) : Vertex L := (⟨p.val.1 + 1, p.property.1⟩, p.val.2)

/-- The upper left corner of a plaquette. -/
def Plaquette.up (p : Plaquette L) : Vertex L := (p.val.1, ⟨p.val.2 + 1, p.property.2⟩)

/-! ### The states and the Hamiltonian -/

variable (L) in
/-- The configurations of the electric flux: an integer on every link, without a cutoff. -/
abbrev Flux : Type := Link L → ℤ

/-- The flux of one unit around a plaquette, counterclockwise. -/
def loop (p : Plaquette L) : Flux L :=
  Pi.single (p.val, 0) 1 + Pi.single (p.right, 1) 1 - Pi.single (p.up, 0) 1 -
    Pi.single (p.val, 1) 1

/-- **Gauss's law without static charges**: at every point the flux of the outgoing links is that of
the incoming links. At the additional points this says that no flux leaves the lattice. -/
def GaussLaw (l : Flux L) : Prop :=
  ∀ x : Point L, ∑ e with source e = x, l e = ∑ e with target e = x, l e

/-- **The Hamiltonian** on functions of the flux,
`(H ψ)(l) = (g² / 2) Σ_e l_e² ψ(l) - (1 / (2 g²)) Σ_p (ψ(l + p) + ψ(l - p))`. -/
def hamiltonian (g : ℝ) (ψ : Flux L → ℂ) (l : Flux L) : ℂ :=
  ((g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * ψ l -
    ((1 / (2 * g ^ 2) : ℝ) : ℂ) * ∑ p, (ψ (l + loop p) + ψ (l - loop p))

/-- `Ω` is **a normalized ground state with the energy `E₀` and the gap `Δ` among the states without
static charges**: `Ω` satisfies Gauss's law, `H Ω = E₀ Ω`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for every
finitely supported `y` that satisfies Gauss's law and is orthogonal to `Ω`. -/
structure IsGappedGroundState (g : ℝ) (Ω : ℓ²(Flux L, ℂ)) (E₀ Δ : ℝ) : Prop where
  norm_eq_one : ‖Ω‖ = 1
  gauss_law : ∀ l, ¬ GaussLaw l → Ω l = 0
  eigen : ∀ l, hamiltonian g Ω l = E₀ * Ω l
  gap : ∀ y : Flux L →₀ ℂ, (∀ l, ¬ GaussLaw l → y l = 0) → ∑ l ∈ y.support, conj (Ω l) * y l = 0 →
    (E₀ + Δ) * ∑ l ∈ y.support, ‖y l‖ ^ 2 ≤
      (∑ l ∈ y.support, conj (y l) * hamiltonian g y l).re

/-! ### The entropy -/

/-- For a finite matrix `M` with `M Mᴴ = p ρ`, where `ρ` is a density matrix, the number `p S(ρ)`
with `S(ρ) = -tr ρ log ρ`. -/
def weightedEntropy {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i, Real.negMulLog ((isHermitian_mul_conjTranspose_self M).eigenvalues i) -
    Real.negMulLog (trace (M * Mᴴ)).re

/-- The flux configuration with the values `a` on the links in `B` and `b` on the others. -/
def glue {B : Finset (Link L)} (a : {e // e ∈ B} → ℤ) (b : {e // e ∉ B} → ℤ) : Flux L :=
  fun e ↦ if h : e ∈ B then a ⟨e, h⟩ else b ⟨e, h⟩

/-- **The entanglement entropy** of the links in `B` in the state `ψ`, with values in `[0, ∞]`: the
supremum over all finite sets of configurations of `B` and of its complement of `p S(ρ)`, where `p`
is the weight of the restriction of `ψ` to these configurations and `ρ` the reduced density matrix
of the normalized restriction. The number `p S(ρ)` does not decrease when configurations are
added. -/
def entropy (ψ : Flux L → ℂ) (B : Finset (Link L)) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (n : ℕ) (a : Fin m ↪ ({e // e ∈ B} → ℤ)) (b : Fin n ↪ ({e // e ∉ B} → ℤ)),
    ENNReal.ofReal (weightedEntropy (Matrix.of fun i j ↦ ψ (glue (a i) (b j))))

/-- The links that belong to a set of vertices: the outgoing links of its vertices. -/
def linksOf (A : Finset (Vertex L)) : Finset (Link L) := Finset.univ.filter fun e ↦ e.1 ∈ A

/-- Two vertices are nearest neighbours. -/
def Adjacent (v w : Vertex L) : Prop :=
  v.2 = w.2 ∧ ((v.1 : ℕ) + 1 = w.1 ∨ (w.1 : ℕ) + 1 = v.1) ∨
    v.1 = w.1 ∧ ((v.2 : ℕ) + 1 = w.2 ∨ (w.2 : ℕ) + 1 = v.2)

open scoped Classical in
/-- **The boundary** `∂A`: the pairs of nearest neighbours `v ∈ A`, `w ∉ A`. -/
def boundary (A : Finset (Vertex L)) : Finset (Vertex L × Vertex L) :=
  Finset.univ.filter fun p ↦ p.1 ∈ A ∧ p.2 ∉ A ∧ Adjacent p.1 p.2

/-! ### The statements -/

/-- **A gap implies the area law, without a cutoff.** `C` depends on `g` and `Δ` only. -/
theorem entropy_le_of_gap {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, ∀ (L : ℕ) (Ω : ℓ²(Flux L, ℂ)) (E₀ : ℝ), IsGappedGroundState g Ω E₀ Δ →
      ∀ A : Finset (Vertex L), entropy Ω (linksOf A) ≤ ENNReal.ofReal (C * (boundary A).card) := by
  sorry

/-- **The area law at strong coupling**, without a hypothesis on the gap: for `g⁴ ≥ 40 e` there is
for every `L` a ground state with the gap `g² / 2 - 4 e / g² > 0`, and it satisfies the area law
with a constant that does not depend on `L`. -/
theorem entropy_le_of_strong_coupling {g : ℝ} (hg : g ≠ 0) (hstrong : 40 * Real.exp 1 ≤ g ^ 4) :
    0 < g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2 ∧
    ∃ C : ℝ, ∀ L : ℕ, ∃ (Ω : ℓ²(Flux L, ℂ)) (E₀ : ℝ),
      IsGappedGroundState g Ω E₀ (g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2) ∧
      ∀ A : Finset (Vertex L), entropy Ω (linksOf A) ≤ ENNReal.ofReal (C * (boundary A).card) := by
  sorry

end LGTComparator.CompactQEDAreaLaw
