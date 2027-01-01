/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TorusReflectedSquares
import LGTLean.Models.YangMills.ReflectedLoops

/-!
# The weight of the Polyakov loops on the torus, below an energy cutoff

For the lattice gauge theory without matter on the torus `(ℤ/L)^d`, `L > 2` even, with
`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, **`β ≤ 0`**, matrices of determinant one, and links with
an electric energy of at most `r`, the weight `tr (e^{-b₀ H} Γ(g))` of the Polyakov loops `g` is a
positive definite kernel in the values on the two halves, for every reflection of the torus through
the centres of links (`LGT.YangMills.sum_trace_torusGauge_nonneg`). The reflected configuration has
the value `g_x` at the mirror image of `x`; there is no inverse and no complex conjugation.

The statement is for a cutoff `r`. The limit `r → ∞` is not contained in this file.
-/

open ManyBody MeasureTheory Matrix LGT.RepFunctions LGT.FermionFock
open scoped Kronecker ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

open MatterSites LatticeReflection

section Line

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (r : ℝ)
  {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E} [Fintype {k // ev k ≤ r}]

/-- **The Wilson line of the restricted link variables**, on the states of the links. -/
def linkLine : ∀ {v w : V}, Λ.Path v w →
    Matrix n n (Matrix (E → {k // ev k ≤ r}) (E → {k // ev k ≤ r}) ℂ)
  | _, _, .nil _ => fun i j ↦ if i = j then 1 else 0
  | _, _, .forward e p => fun i j ↦
      ∑ k, oneSite e (boxMatrix b (ev · ≤ r) (linkU D i k)) * linkLine p k j
  | _, _, .backward e p => fun i j ↦
      ∑ k, oneSite e (boxMatrix b (ev · ≤ r) (linkUrev D i k)) * linkLine p k j

/-- **A square in both orientations**, on the states of the links. -/
def linkSquare (p : Σ x : V, Λ.Path x x) : Matrix (E → {k // ev k ≤ r}) (E → {k // ev k ≤ r}) ℂ :=
  ∑ i, (linkLine b ev r p.2 i i + linkLine b ev r p.2.reverse i i)

private theorem one_kron_sum {ι X Y : Type*} [DecidableEq X] (s : Finset ι) (f : ι → Matrix Y Y ℂ) :
    (1 : Matrix X X ℂ) ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, (1 : Matrix X X ℂ) ⊗ₖ f i := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

variable [Fintype V] [DecidableEq V]

theorem boxLine_eq_kronecker {v w : V} (p : Λ.Path v w) (i j : n) :
    boxLine ev r b p i j = (1 : Matrix (V → Finset n) (V → Finset n) ℂ) ⊗ₖ
      linkLine b ev r p i j := by
  have hstep : ∀ (e : E) (A : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ)
      (B : Matrix (E → {k // ev k ≤ r}) (E → {k // ev k ≤ r}) ℂ),
      linkPart (V := V) (n := n) ev r e A * (1 ⊗ₖ B) = 1 ⊗ₖ (oneSite e A * B) := fun e A B ↦ by
    rw [linkPart, ← mul_kronecker_mul, Matrix.one_mul]
    rfl
  induction p generalizing i j with
  | nil v =>
    rw [boxLine, linkLine]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  | forward e p ih =>
    rw [boxLine, linkLine, one_kron_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ih, hstep]
  | backward e p ih =>
    rw [boxLine, linkLine, one_kron_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ih, hstep]

/-- The squares do not act on the fermions. -/
theorem squareSum_eq_kronecker (p : Σ x : V, Λ.Path x x) : squareSum b ev r p =
    (1 : Matrix (V → Finset n) (V → Finset n) ℂ) ⊗ₖ linkSquare b ev r p := by
  rw [squareSum, linkSquare, one_kron_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [boxLine_eq_kronecker, boxLine_eq_kronecker, kronecker_add]

end Line

section Torus

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {κ : Type*} [DecidableEq κ]
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {d L : ℕ} [NeZero L]

/-- **The weight of the Polyakov loops on the torus is a positive definite kernel** in the values on
the two halves, below an energy cutoff `r`: for even `L > 2`, `a` real, `b₀ ≥ 0`, **`β ≤ 0`** and
matrices of determinant one,

`Σ_{j k} c_j c̄_k tr (e^{-b₀ H} Γ(g_j, g_k)) ≥ 0`, `H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`,

where `Γ(g, h)` has the values `g_x` for `x` in the half `c + 1 ≤ x_i ≤ c + L/2` and `h_x` at the
mirror image of `x`. -/
theorem sum_trace_torusGauge_nonneg (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) (hdet : ∀ g, (D g).det = 1) (hL : 2 ∣ L) (hL2 : 2 < L)
    (r : ℝ) [Fintype {k // ev k ≤ r}] (a : ℝ) {β b₀ : ℝ} (hβ : β ≤ 0) (hb₀ : 0 ≤ b₀) (i : Fin d)
    (c : ZMod L) {m : Type*} [Fintype m] (w : m → ℂ) (g : m → HalfVertex (L := L) i c → G) :
    0 ≤ ∑ j, ∑ k, w j * star (w k) * (NormedSpace.exp (-((b₀ : ℂ) •
      (loopEnergy b ev r T (fun _ : (Fin d → ZMod L) × Fin d ↦ a) +
        (β : ℂ) • ∑ p, linkSquare b ev r (hypercubicSquares L d p)))) *
          loopGauge b ev r (hypercubicTorus L d).src (hypercubicTorus L d).dst
            ((torusReflection i c hL).joinGauge (g j) (g k))).trace := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨WL, WR, h1, h2, h3⟩ := hasReflectedSquares_torus (i := i) (c := c) (hU := hU) hL hT hTh
    hb.casimir_eq hL2 (torusReflection i c hL).adaptedRank 1 r
  rw [Finset.sum_congr rfl fun p _ ↦ squareSum_eq_kronecker b ev r (hypercubicSquares L d p),
    ← one_kron_sum] at h1
  refine (torusReflection i c hL).sum_trace_loopGauge_nonneg (hD := hD) (hU := hU)
    (torusReflection i c hL).isAdapted_adaptedRank
    (torusReflection i c hL).adaptedRank.injective (fun e he ↦ ?_) hT hTh hb.casimir_eq
    hb.haarInner_eq hdet (fun _ ↦ rfl) hβ hb₀ (fun q : CutSquare i c ↦ q.side_flip hL) h1 h2 h3 w g
  have h5 : e.val.1 = torusStep e.val.2 e.val.1 := congrArg Subtype.val he
  have h6 := congrFun h5 e.val.2
  simp only [torusStep, Pi.add_apply, Pi.single_eq_same] at h6
  exact one_ne_zero (left_eq_add.1 h6)

end Torus

end YangMills

end LGT

end
