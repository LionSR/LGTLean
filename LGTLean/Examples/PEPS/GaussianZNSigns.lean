/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.GaussianZN
import LGTLean.States.PEPS.Fermionic.SquareTorusPaths
import Mathlib.Algebra.Polynomial.Roots

/-!
# The printed signs of the `ℤ_N` wave function

Emonts, Bañuls, Cirac and Zohar print the virtual electric field
`E_0(x, k) = (-1)^x (k_+† k_+ + k_-† k_-)` and the gauging operator
`𝒰_𝒢(ℓ) = e^{i (-1)^x q(ℓ) δ E_0(x, k)}`. Together they multiply `k†_σ` by `χ(𝒢(ℓ))`, for both
signs `σ` and on both sublattices. The corrected rule multiplies it by `χ(𝒢(ℓ))^{(-1)^x σ}`
(`LGT.GaussianZN.torusWaveFunction_gaugeAct`). Two signs are to be changed, the one between the
two terms of `E_0` and one of the two factors `(-1)^x`. This file proves that none of the three
other rules,

* the printed one, `w(x, σ) = 1`,
* the corrected `E_0` with the printed `𝒰_𝒢`, `w(x, σ) = σ`,
* the printed `E_0` with the factor `(-1)^x` once, `w(x, σ) = (-1)^x`,

gives a gauge invariant wave function, on every torus `L × L` with `L ≥ 3`, for a group with an
element `a` with `χ(a)² ≠ 1`, as `ℤ_N` with `N ≥ 3` and `U(1)`
(`LGT.GaussianZN.exists_torusWaveFunction_gaugeAct_ne`). The corrected rule is the only one of the
form `w(x, σ)` that does, up to the sign of the staggering
(`LGT.GaussianZN.forall_torusWaveFunction_gaugeAct_iff`). The counterexamples have real parameters
`y, z ≠ 0`, as in the source.

The proof is the expansion of the wave function in `z` at `y = 0`. For every rule,

`Ψ(𝒢) = 1 + (z⁴/4) Σ_P Σ_σ χ₁^{w(x, σ)} χ₂^{w(x + e₁, -σ)} χ₃^{w(x + e₂, σ)} χ₄^{w(x, -σ)} + …`

with `χ_i = χ(𝒢(ℓ_i))` on the links of the plaquette `P` with corner `x`
(`LGT.GaussianZN.coeff_waveFunctionPoly_four`). For the corrected rule the term is
`χ(𝒢(P)) + χ(𝒢(P))*`.

Source: arXiv:2008.00882, `main.tex`, lines 328–337, 367–376 and 398–432.

## Main definitions

* `LGT.GaussianZN.waveFunctionPoly` — the wave function at `y = 0` as a polynomial in `z`.

## Main results

* `LGT.GaussianZN.coeff_waveFunctionPoly_four`.
* `LGT.GaussianZN.forall_torusWaveFunction_gaugeAct_iff` — the rules with a gauge invariant wave
  function.
* `LGT.GaussianZN.exists_torusWaveFunction_gaugeAct_ne` — the printed signs fail.
-/

open Matrix Polynomial

noncomputable section

namespace LGT

namespace GaussianZN

open FermionFock FermionicPEPS SquareTorus VirtualGaussLaw

variable {L : ℕ} {G : Type*} [Group G]

/-! ### The matrices between the legs -/

/-- The charge of the mode `σ` of a leg. -/
private def legCharge (P : TorusLeg) (σ : ℤˣ) : ℤˣ :=
  if P.2 then σ else -σ

/-- The position of a leg in the list `l, r, u, d`. -/
private def pos (P : TorusLeg) : Fin 4 :=
  if P.2 then (if P.1 then 2 else 1) else if P.1 then 3 else 0

/-- The corner from the leg `P` to the leg `Q` of a vertex. -/
private def corner (T : Matrix (Fin 4) (Fin 4) ℂ) (P Q : TorusLeg) : Matrix ℤˣ ℤˣ ℂ :=
  of fun σ τ ↦ (if legCharge P σ = -1 ∧ legCharge Q τ = 1 then T (pos P) (pos Q) else 0) -
    if legCharge Q τ = -1 ∧ legCharge P σ = 1 then T (pos Q) (pos P) else 0

private theorem charge_legMode (v : ZMod L × ZMod L) (Q : TorusLeg) (σ : ℤˣ) :
    PureGauge.charge (L := L) (.inr (torusLegMode ((v, Q), σ))) = legCharge Q σ := by
  obtain ⟨a, _ | _⟩ := Q <;> rfl

private theorem leg_legMode (v : ZMod L × ZMod L) (Q : TorusLeg) (σ : ℤˣ) :
    PureGauge.leg (L := L) (.inr (torusLegMode ((v, Q), σ))) = pos Q := by
  obtain ⟨_ | _, _ | _⟩ := Q <;> rfl

private theorem vertexMatrix_sub_transpose (T : Matrix (Fin 4) (Fin 4) ℂ) (v : ZMod L × ZMod L)
    (Q Q' : TorusLeg) (σ τ : ℤˣ) (h h') :
    (PureGauge.vertexMatrix T v - (PureGauge.vertexMatrix T v)ᵀ)
      ⟨.inr (torusLegMode ((v, Q), σ)), h⟩
      ⟨.inr (torusLegMode ((v, Q'), τ)), h'⟩ = corner T Q Q' σ τ := by
  simp only [Matrix.sub_apply, transpose_apply, PureGauge.vertexMatrix, corner, of_apply,
    charge_legMode, leg_legMode]

/-- The phase of the mode `σ` at the source of a link. -/
def linkPhase (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) (e : (ZMod L × ZMod L) × Bool) (σ : ℤˣ) : Circle :=
  χ (g e) ^ ((w e.1 σ : ℤˣ) : ℤ)

/-- The bond of a link in the background field. -/
private def linkBond (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) (e : (ZMod L × ZMod L) × Bool) : Matrix ℤˣ ℤˣ ℂ :=
  of fun σ τ ↦ if τ = -σ then star (linkPhase χ w g e σ : ℂ) * torusBond e else 0

private theorem gaugedBond_sub_transpose (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) (e : (ZMod L × ZMod L) × Bool) :
    gaugedBond (s := fun _ ↦ ℤˣ) (gaugingRep (squareTorus L) χ w)
        (fun e ↦ bond (torusBond e)) g e -
      (gaugedBond (s := fun _ ↦ ℤˣ) (gaugingRep (squareTorus L) χ w)
        (fun e ↦ bond (torusBond e)) g e)ᵀ =
      fromBlocks 0 (linkBond χ w g e) (-(linkBond χ w g e)ᵀ) 0 := by
  have h : gaugedBond (s := fun _ ↦ ℤˣ) (gaugingRep (squareTorus L) χ w)
      (fun e ↦ bond (torusBond e)) g e = fromBlocks 0 (linkBond χ w g e) 0 0 := by
    rw [gaugedBond, bond, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, transpose_zero,
      transpose_one, Matrix.mul_one]
    congr 1
    ext σ τ
    rw [gaugingRep, diagonalRep_apply, diagonal_conjTranspose, zero_add]
    refine (diagonal_mul _ _ _ _).trans ?_
    by_cases h : τ = -σ <;> simp [linkBond, linkPhase, h]
  rw [h, fromBlocks_transpose, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp

/-- The step along a leg followed by a corner. -/
private def turn (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) (x : ZMod L × ZMod L) (P Q : TorusLeg) :
    Matrix ℤˣ ℤˣ ℂ :=
  legBond (linkBond χ w g) x P * corner (fiducialMatrix 0 1) P.opp Q

private theorem turn_eq_zero (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) (x : ZMod L × ZMod L) (P Q : TorusLeg) (h : Q.1 = P.1) :
    turn χ w g x P Q = 0 := by
  have h1 : corner (fiducialMatrix 0 1) P.opp Q = 0 := by
    ext σ τ
    obtain ⟨_ | _, _ | _⟩ := P <;> obtain ⟨_ | _, _ | _⟩ := Q <;>
      simp_all [corner, TorusLeg.opp, pos, fiducialMatrix]
  rw [turn, h1, Matrix.mul_zero]

/-! ### The plaquettes -/

private theorem step_out (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) (x : ZMod L × ZMod L) (a : Bool) (σ τ : ℤˣ) :
    legBond (linkBond χ w g) x (a, true) σ τ =
      if τ = -σ then -((linkPhase χ w g (x, a) σ : ℂ) * torusBond (x, a)) else 0 := by
  change star (-(linkBond χ w g (x, a) σ τ)) = _
  by_cases h : τ = -σ <;> cases a <;> simp [linkBond, h, torusBond]

private theorem step_in (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) (x : ZMod L × ZMod L) (a : Bool) (σ τ : ℤˣ) :
    legBond (linkBond χ w g) x (a, false) σ τ =
      if τ = -σ then (linkPhase χ w g (x - unitVec a, a) (-σ) : ℂ) * torusBond (x, a) else 0 := by
  change star (linkBond χ w g (x - unitVec a, a) τ σ) = _
  have h' : σ = -τ ↔ τ = -σ := by rw [eq_comm, neg_eq_iff_eq_neg]
  by_cases h : τ = -σ <;> cases a <;> simp [linkBond, h, h', torusBond]

/-- The product of the phases around a plaquette, the mode at the source of the links being
alternately `σ` and `-σ`. -/
def plaquettePhase (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) (x : ZMod L × ZMod L) (σ : ℤˣ) : Circle :=
  linkPhase χ w g (x, false) σ * linkPhase χ w g (x + unitVec false, true) (-σ) *
    linkPhase χ w g (x + unitVec true, false) σ * linkPhase χ w g (x, true) (-σ)

private theorem trace_plaquette (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) (x : ZMod L × ZMod L) :
    (turn χ w g x (false, true) (true, true) *
        turn χ w g (x + unitVec false) (true, true) (false, false) *
        turn χ w g (x + unitVec false + unitVec true) (false, false) (true, false) *
        turn χ w g (x + unitVec true) (true, false) (false, true)).trace +
      (turn χ w g x (true, true) (false, true) *
        turn χ w g (x + unitVec true) (false, true) (true, false) *
        turn χ w g (x + unitVec true + unitVec false) (true, false) (false, false) *
        turn χ w g (x + unitVec false) (false, false) (true, true)).trace =
      -(1 / 2) * ∑ σ, (plaquettePhase χ w g x σ : ℂ) := by
  have hw : (1 / (√2 : ℂ)) ^ 4 = 1 / 4 := by
    have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [div_pow, one_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]
    norm_num
  have e3 : x + unitVec false + unitVec true - unitVec false = x + unitVec true := by abel
  have e4 : x + unitVec true + unitVec false - unitVec true = x + unitVec false := by abel
  have hT : fiducialMatrix 0 1 = !![0, 0, 1 / (√2 : ℂ), 1 / √2; 0, 0, -(1 / √2), 1 / √2;
      -(1 / √2), 1 / √2, 0, 0; -(1 / √2), -(1 / √2), 0, 0] := by simp [fiducialMatrix]
  have hs : ∀ f : ℤˣ → ℂ, ∑ σ, f σ = f 1 + f (-1) := fun f ↦ by
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  have h2 : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, turn, hs, step_out, step_in,
    TorusLeg.opp, corner, of_apply, legCharge, pos, hT, e3, e4, add_sub_cancel_right,
    plaquettePhase, torusBond]
  generalize (1 / (√2 : ℂ)) = r at hw
  simp [h1, h2]
  linear_combination (-2 * (((linkPhase χ w g (x, false) 1 : ℂ) *
      linkPhase χ w g (x + unitVec false, true) (-1) * linkPhase χ w g (x + unitVec true, false) 1 *
      linkPhase χ w g (x, true) (-1)) + (linkPhase χ w g (x, false) (-1) : ℂ) *
      linkPhase χ w g (x + unitVec false, true) 1 * linkPhase χ w g (x + unitVec true, false) (-1) *
      linkPhase χ w g (x, true) 1)) * hw

/-! ### The wave function at `y = 0` -/

-- the decidable equality of the modes, a sum of sigma types over the links, is a large term
set_option synthInstance.maxSize 1000

variable [NeZero L]

/-- The matrix of all bonds in the background field `g`. -/
private def bondMatrix (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) :
    Matrix (TorusVirtualMode L ℤˣ) (TorusVirtualMode L ℤˣ) ℂ :=
  (blockDiagonal' (gaugedBond (s := fun _ ↦ ℤˣ) (gaugingRep (squareTorus L) χ w)
    (fun e ↦ bond (torusBond e)) g)).submatrix (linkEquiv _ _).symm (linkEquiv _ _).symm

/-- The matrix of all vertices. -/
private def cornerMatrix (L : ℕ) (T : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix ((Σ _ : ZMod L × ZMod L, Empty) ⊕ TorusVirtualMode L ℤˣ)
      ((Σ _ : ZMod L × ZMod L, Empty) ⊕ TorusVirtualMode L ℤˣ) ℂ :=
  (blockDiagonal' (PureGauge.vertexMatrix (L := L) T)).submatrix
    (FermionicPEPS.vertexEquiv _ _ _ (squareTorus L)).symm
    (FermionicPEPS.vertexEquiv _ _ _ (squareTorus L)).symm

omit [NeZero L] in
private theorem cornerMatrix_add_smul (A B : Matrix (Fin 4) (Fin 4) ℂ) (c : ℂ) :
    cornerMatrix L (A + c • B) = cornerMatrix L A + c • cornerMatrix L B := by
  ext i j
  simp only [cornerMatrix, submatrix_apply, Matrix.add_apply, Matrix.smul_apply]
  generalize (FermionicPEPS.vertexEquiv _ _ _ (squareTorus L)).symm i = p
  generalize (FermionicPEPS.vertexEquiv _ _ _ (squareTorus L)).symm j = q
  obtain ⟨p, p'⟩ := p
  obtain ⟨q, q'⟩ := q
  by_cases h : p = q
  · subst h
    simp only [blockDiagonal'_apply_eq, PureGauge.vertexMatrix, of_apply]
    split_ifs <;> simp
  · simp only [blockDiagonal'_apply_ne _ _ _ h, smul_zero, add_zero]

private theorem torusWaveFunction_eq (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ) (y z : ℂ)
    (g : (ZMod L × ZMod L) × Bool → G) :
    torusWaveFunction χ w y z g = fockInner (Σ _ : ZMod L × ZMod L, Empty) 1
      (FermionFock.contract (gaussianState (bondMatrix χ w g))
      (gaussianState (cornerMatrix L (fiducialMatrix y z)))) :=
  waveFunction_eq χ w _ _ g

/-- **The wave function of the torus at `y = 0`**, a polynomial in `z`. -/
def waveFunctionPoly (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) : ℂ[X] :=
  amplitudePoly (bondMatrix χ w g) (cornerMatrix L (fiducialMatrix 0 1))

theorem eval_waveFunctionPoly (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ) (z : ℂ)
    (g : (ZMod L × ZMod L) × Bool → G) :
    (waveFunctionPoly χ w g).eval z = torusWaveFunction χ w 0 z g := by
  have h : fiducialMatrix 0 z = 0 + z • fiducialMatrix 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fiducialMatrix, div_eq_mul_inv]
  have h0 : cornerMatrix L 0 = 0 := by
    have := cornerMatrix_add_smul (L := L) 0 0 (-1)
    simpa using this
  rw [waveFunctionPoly, eval_amplitudePoly, torusWaveFunction_eq, h, cornerMatrix_add_smul, h0,
    zero_add]

private theorem trace_pow (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) (k : ℕ) :
    (((bondMatrix χ w g - (bondMatrix χ w g)ᵀ)ᴴ *
      (cornerMatrix L (fiducialMatrix 0 1) -
        (cornerMatrix L (fiducialMatrix 0 1))ᵀ).toBlocks₂₂) ^ k).trace =
      (hopMatrix (turn χ w g) ^ k).trace :=
  trace_pow_eq_trace_hopMatrix (K := fun _ ↦ corner (fiducialMatrix 0 1))
    (vertexMatrix_sub_transpose _) (gaugedBond_sub_transpose χ w g) k

private theorem trace_eq_zero (hL : 3 ≤ L) (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) (i : ℕ) (h1 : 0 < i) (h2 : i < 4) :
    (((bondMatrix χ w g - (bondMatrix χ w g)ᵀ)ᴴ *
      (cornerMatrix L (fiducialMatrix 0 1) -
        (cornerMatrix L (fiducialMatrix 0 1))ᵀ).toBlocks₂₂) ^ i).trace = 0 := by
  rw [trace_pow]
  interval_cases i
  · rw [pow_one, trace_hopMatrix hL]
  · exact trace_hopMatrix_pow_two hL (turn_eq_zero χ w g)
  · exact trace_hopMatrix_pow_three (turn_eq_zero χ w g)

theorem coeff_waveFunctionPoly_zero (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ)
    (g : (ZMod L × ZMod L) × Bool → G) : (waveFunctionPoly χ w g).coeff 0 = 1 :=
  coeff_amplitudePoly_zero _ _

/-- There are no corrections of the orders one, two and three. -/
theorem coeff_waveFunctionPoly_eq_zero (hL : 3 ≤ L) (χ : G →* Circle)
    (w : ZMod L × ZMod L → ℤˣ → ℤˣ) (g : (ZMod L × ZMod L) × Bool → G) {j : ℕ} (h1 : 0 < j)
    (h2 : j < 4) : (waveFunctionPoly χ w g).coeff j = 0 :=
  coeff_amplitudePoly_eq_zero (trace_eq_zero hL χ w g) h1 h2

/-- **The first correction** for a rule `w` of the signs: one quarter of the sum of the phases of
the plaquettes. -/
theorem coeff_waveFunctionPoly_four (hL : 3 ≤ L) (χ : G →* Circle)
    (w : ZMod L × ZMod L → ℤˣ → ℤˣ) (g : (ZMod L × ZMod L) × Bool → G) :
    (waveFunctionPoly χ w g).coeff 4 = 1 / 4 * ∑ x, ∑ σ, (plaquettePhase χ w g x σ : ℂ) := by
  rw [waveFunctionPoly, coeff_amplitudePoly four_pos (trace_eq_zero hL χ w g), trace_pow,
    trace_hopMatrix_pow_four hL (turn_eq_zero χ w g),
    Finset.sum_congr rfl fun x _ ↦ trace_plaquette χ w g x, ← Finset.mul_sum]
  push_cast
  ring

/-! ### The rules that give a gauge invariant wave function -/

/-- If the wave functions agree for all real `y, z ≠ 0`, the polynomials at `y = 0` agree. -/
private theorem waveFunctionPoly_eq {χ : G →* Circle} {w : ZMod L × ZMod L → ℤˣ → ℤˣ}
    {g h : (ZMod L × ZMod L) × Bool → G}
    (H : ∀ y z : ℝ, y ≠ 0 → z ≠ 0 → torusWaveFunction χ w y z g = torusWaveFunction χ w y z h) :
    waveFunctionPoly χ w g = waveFunctionPoly χ w h := by
  have hc : ∀ (z : ℂ) (g : (ZMod L × ZMod L) × Bool → G),
      Continuous fun y : ℝ ↦ torusWaveFunction χ w y z g := fun z g ↦ by
    have h1 : ∀ y : ℝ, fiducialMatrix y z = fiducialMatrix 0 z + (y : ℂ) • fiducialMatrix 1 0 :=
      fun y ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [fiducialMatrix]
    simp only [torusWaveFunction_eq, h1, cornerMatrix_add_smul]
    exact (continuous_apply_gaussianState_add_smul
      ((fockInner _ 1).comp (FermionFock.contract (gaussianState (bondMatrix χ w g)))) _ _).comp
        Complex.continuous_ofReal
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := (↑) '' {z : ℝ | z ≠ 0}) ?_
    ((Set.finite_singleton (0 : ℝ)).infinite_compl.image Complex.ofReal_injective.injOn))
  rintro _ ⟨z, hz, rfl⟩
  have h2 := congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (hc z g) (hc z h)
    fun y hy ↦ H y z hy hz) 0
  simpa [eval_waveFunctionPoly] using h2

/-- A sum of phases that is equal to the number of the phases has all phases equal to `1`. -/
private theorem eq_one_of_sum_eq_card {ι : Type*} [Fintype ι] {c : ι → Circle}
    (h : ∑ i, (c i : ℂ) = Fintype.card ι) (i : ι) : c i = 1 := by
  have h1 : ∀ i, (c i : ℂ).re ≤ 1 := fun i ↦
    (Complex.re_le_norm _).trans (Circle.norm_coe _).le
  have h2 : ∑ i, (1 - (c i : ℂ).re) = 0 := by
    have := congrArg Complex.re h
    rw [Complex.re_sum, Complex.natCast_re] at this
    rw [Finset.sum_sub_distrib, this]
    simp
  have h3 : (c i : ℂ).re = 1 :=
    (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (h1 i)).mp h2 i
      (Finset.mem_univ i))).symm
  have h4 := Circle.normSq_coe (c i)
  rw [Complex.normSq_apply, h3] at h4
  exact Circle.ext (Complex.ext h3 (by simpa using h4))

private theorem eq_neg_of_zpow {c : Circle} (hc : c ^ 2 ≠ 1) {u v : ℤˣ}
    (h : c ^ (u : ℤ) * c ^ (v : ℤ) = 1) : v = -u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · exact absurd (by simpa [pow_two] using h) hc
  · rfl
  · simp
  · refine absurd (inv_injective ?_) hc
    simpa [pow_two] using h

/-- **The corrected signs are the only ones for which the wave function is gauge invariant**, up to
a global sign, if the group has an element `a` with `χ(a)² ≠ 1`: a rule `w` gives a gauge invariant
wave function for all real `y, z ≠ 0` exactly if `w(x, σ) = s(x) σ` for signs `s` that alternate on
the links. In particular there is none on a torus of odd size. Source, corrected: arXiv:2008.00882,
lines 328–337, 367–376 and 398–432. -/
theorem forall_torusWaveFunction_gaugeAct_iff (hL : 3 ≤ L) {χ : G →* Circle}
    (hχ : ∃ a, χ a ^ 2 ≠ 1) (w : ZMod L × ZMod L → ℤˣ → ℤˣ) :
    (∀ y z : ℝ, y ≠ 0 → z ≠ 0 → ∀ k g,
      torusWaveFunction χ w y z (GroupElement.gaugeAct (Λ := squareTorus L) k g) =
        torusWaveFunction χ w y z g) ↔
      ∃ s : ZMod L × ZMod L → ℤˣ,
        (∀ e, s ((squareTorus L).dst e) = -s ((squareTorus L).src e)) ∧ w = correctedSign s := by
  obtain ⟨a, ha⟩ := hχ
  constructor
  swap
  · rintro ⟨s, hs, rfl⟩ y z - - k g
    exact torusWaveFunction_gaugeAct hs χ y z k g
  intro H
  -- all plaquettes of a pure gauge have the phase `1`
  have h1 : ∀ k x σ, plaquettePhase χ w
      (GroupElement.gaugeAct (Λ := squareTorus L) k 1) x σ = 1 := by
    intro k x σ
    have h2 := congrArg (fun p ↦ p.coeff 4) (waveFunctionPoly_eq fun y z hy hz ↦ H y z hy hz k 1)
    simp only [coeff_waveFunctionPoly_four hL, ← Fintype.sum_prod_type'
      (f := fun x σ ↦ (plaquettePhase χ w _ x σ : ℂ))] at h2
    refine eq_one_of_sum_eq_card (c := fun i : (ZMod L × ZMod L) × ℤˣ ↦ plaquettePhase χ w
      (GroupElement.gaugeAct (Λ := squareTorus L) k 1) i.1 i.2) ?_ (x, σ)
    rw [mul_left_cancel₀ (by norm_num) h2]
    simp [plaquettePhase, linkPhase]
  have : Fact (1 < L) := ⟨by lia⟩
  have n1 : ∀ (x : ZMod L × ZMod L) b, x + unitVec b ≠ x := by
    intro x b
    cases b <;> simp [unitVec]
  have n2 : ∀ x : ZMod L × ZMod L, x + unitVec false + unitVec true ≠ x := by
    intro x
    simp [unitVec, add_assoc]
  have n3 : ∀ x : ZMod L × ZMod L, x + unitVec true + unitVec false ≠ x := by
    intro x
    simp [unitVec, add_assoc]
  have n4 : ∀ x : ZMod L × ZMod L, x + unitVec true ≠ x + unitVec false := by
    intro x
    simp [unitVec]
  have n5 : ∀ (x : ZMod L × ZMod L) b, x ≠ x + unitVec b := fun x b ↦ (n1 x b).symm
  have hg : ∀ (k : ZMod L × ZMod L → G) y b,
      GroupElement.gaugeAct (Λ := squareTorus L) k 1 (y, b) = k y * (k (y + unitVec b))⁻¹ := by
    intro k y b
    change k y * 1 * (k ((squareTorus L).dst (y, b)))⁻¹ = _
    rw [squareTorus_dst, mul_one]
  -- the gauge transformation `a` at the vertex `v`
  have h2 : ∀ v x σ, plaquettePhase χ w (GroupElement.gaugeAct (Λ := squareTorus L)
      (fun v' ↦ if v' = v then a else 1) 1) x σ = 1 := fun v x σ ↦ h1 _ x σ
  have a1 : ∀ x σ, w x (-σ) = -w x σ := fun x σ ↦ by
    have h3 := h2 x x σ
    simp only [plaquettePhase, linkPhase, hg, n1, n2, n3] at h3
    exact eq_neg_of_zpow ha (by simpa using h3)
  have a2 : ∀ x σ, w (x + unitVec false) (-σ) = w x σ := fun x σ ↦ by
    have h3 := h2 (x + unitVec false) x σ
    simp only [plaquettePhase, linkPhase, hg, n1, n4, n5,
      add_right_comm x (unitVec true) (unitVec false)] at h3
    have h4 := eq_neg_of_zpow ha (u := -w x σ) (v := w (x + unitVec false) (-σ))
      (by simpa using h3)
    rwa [neg_neg] at h4
  have a3 : ∀ x σ, w (x + unitVec true) σ = w x (-σ) := fun x σ ↦ by
    have h3 := h2 (x + unitVec true) x σ
    simp only [plaquettePhase, linkPhase, hg, n1, (n4 _).symm, n5,
      add_right_comm x (unitVec false) (unitVec true)] at h3
    have h4 := eq_neg_of_zpow ha (u := -w x (-σ)) (v := w (x + unitVec true) σ)
      (by simpa [mul_comm] using h3)
    rwa [neg_neg] at h4
  refine ⟨fun x ↦ w x 1, ?_, ?_⟩
  · rintro ⟨x, _ | _⟩
    · rw [squareTorus_dst]
      change w (x + unitVec false) 1 = -w x 1
      rw [← a1, ← a2 x (-1), neg_neg]
    · rw [squareTorus_dst]
      change w (x + unitVec true) 1 = -w x 1
      rw [← a1, a3]
  · funext x σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp [correctedSign]
    · simp [correctedSign, a1]

/-- **The printed signs do not give a gauge invariant wave function**, nor do the rules in which
only one of the two signs is corrected: for a group element `a` with `χ(a)² ≠ 1` and `L ≥ 3` there
are real `y, z ≠ 0`, a configuration and a gauge transformation that changes the wave function, for

* `w(x, σ) = 1`, the printed `E_0` and `𝒰_𝒢`,
* `w(x, σ) = σ`, the corrected `E_0` and the printed `𝒰_𝒢`, with the factor `(-1)^x` twice,
* `w(x, σ) = s(x)`, the printed `E_0` and the factor `(-1)^x` once.

Source, refuted: arXiv:2008.00882, lines 328–337, 367–376 and 398–432. -/
theorem exists_torusWaveFunction_gaugeAct_ne (hL : 3 ≤ L) {χ : G →* Circle}
    (hχ : ∃ a, χ a ^ 2 ≠ 1) (s : ZMod L × ZMod L → ℤˣ) {w : ZMod L × ZMod L → ℤˣ → ℤˣ}
    (hw : w = (fun _ _ ↦ 1) ∨ w = (fun _ σ ↦ σ) ∨ w = fun x _ ↦ s x) :
    ∃ y z : ℝ, y ≠ 0 ∧ z ≠ 0 ∧ ∃ k g,
      torusWaveFunction χ w y z (GroupElement.gaugeAct (Λ := squareTorus L) k g) ≠
        torusWaveFunction χ w y z g := by
  by_contra! H
  obtain ⟨t, ht, h⟩ := (forall_torusWaveFunction_gaugeAct_iff hL hχ w).mp
    fun y z hy hz k g ↦ H y z hy hz k g
  have hne : ∀ u : ℤˣ, u ≠ -u := by decide
  have h1 : ∀ x, w x (-1) = -w x 1 := fun x ↦ by simp [h, correctedSign]
  have h2 : w ((squareTorus L).dst (0, false)) 1 = -w ((squareTorus L).src (0, false)) 1 := by
    have h3 : ∀ x, w x 1 = t x := fun x ↦ by rw [h, correctedSign, mul_one]
    rw [h3, h3, ht]
  rcases hw with rfl | rfl | rfl
  · exact hne _ (h1 0)
  · exact hne _ h2
  · exact hne _ (h1 0)

end GaussianZN

end LGT

end
