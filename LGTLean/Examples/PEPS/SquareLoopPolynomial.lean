/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.EntryAverage

/-!
# The polynomial of the `2 × 2` Wilson loop

The four plaquettes of a `2 × 2` square have a common vertex. With the group elements `X 0, …, X 3`
around them the hops around the square, from a link at the common vertex to such a link, form an
`8 × 8` matrix `ringMatrix X` with entries that are linear in the `X k` and their adjugates. This
file computes the average of `tr (X 0 X 1 X 2 X 3)` with the sum of its principal `4 × 4` minors:
the value is `39 / 2`.

## Main results

* `LGT.SquareLoop.det_one_add_smul_ringMatrix` — the characteristic determinant.
* `LGT.SquareLoop.integral_trace_mul_minorCoeff` — the average.
-/

open Finset Matrix MeasureTheory

noncomputable section

namespace LGT

namespace SquareLoop

open EntryAverage RectangleAverage SU2Half SU2Irreps PlaquetteExpansion FermionicPEPS.SU2
  FermionicPEPS.GaugedSU2

/-! ### The matrix and its minors -/

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The signs of the way around the plaquette `o` in the positive direction. -/
def posSign : Fin 4 → Fin 4 → ℤ :=
  ![![-1, 0, -1, 0], ![0, -1, 0, 1], ![1, 0, -1, 0], ![0, -1, 0, -1]]

/-- The signs of the way around the plaquette `o - 1` in the negative direction. -/
def negSign : Fin 4 → Fin 4 → ℤ :=
  ![![-1, 0, 1, 0], ![0, -1, 0, -1], ![-1, 0, -1, 0], ![0, 1, 0, -1]]

/-- The hops around the square, from a link at the common vertex to such a link. -/
def ringMatrix (X : Fin 4 → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) R :=
  of fun p q ↦ (posSign p.1 q.1 : R) * X p.1 p.2 q.2 +
    (negSign p.1 q.1 : R) * (X (p.1 + 3)).adjugate p.2 q.2

/-- The minor of the rows `1, 2, 3` and the columns `a, b, c`. -/
def rowMinor (M : Matrix (Fin 4) (Fin 4) R) (a b c : Fin 4) : R :=
  M 1 a * (M 2 b * M 3 c - M 2 c * M 3 b) - M 1 b * (M 2 a * M 3 c - M 2 c * M 3 a) +
    M 1 c * (M 2 a * M 3 b - M 2 b * M 3 a)

/-- A principal `3 × 3` minor. -/
def threeMinor (M : Matrix (Fin 4) (Fin 4) R) (a b c : Fin 4) : R :=
  M a a * (M b b * M c c - M b c * M c b) - M a b * (M b a * M c c - M b c * M c a) +
    M a c * (M b a * M c b - M b b * M c a)

/-- A principal `2 × 2` minor. -/
def twoMinor (M : Matrix (Fin 4) (Fin 4) R) (a b : Fin 4) : R :=
  M a a * M b b - M a b * M b a

/-- The sum of the principal minors of size one. -/
def sumOne (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 0 + M 1 1 + M 2 2 + M 3 3

/-- The sum of the principal minors of size two. -/
def sumTwo (M : Matrix (Fin 4) (Fin 4) R) : R :=
  twoMinor M 0 1 + twoMinor M 0 2 + twoMinor M 0 3 + twoMinor M 1 2 + twoMinor M 1 3 +
    twoMinor M 2 3

/-- The sum of the principal minors of size three. -/
def sumThree (M : Matrix (Fin 4) (Fin 4) R) : R :=
  threeMinor M 0 1 2 + threeMinor M 0 1 3 + threeMinor M 0 2 3 + threeMinor M 1 2 3

/-- The determinant. -/
def sumFour (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 0 * rowMinor M 1 2 3 - M 0 1 * rowMinor M 0 2 3 + M 0 2 * rowMinor M 0 1 3 -
    M 0 3 * rowMinor M 0 1 2

theorem det_one_add_smul_four (M : Matrix (Fin 4) (Fin 4) R) (w : R) :
    (1 + w • M).det =
      1 + w * sumOne M + w ^ 2 * sumTwo M + w ^ 3 * sumThree M + w ^ 4 * sumFour M := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Matrix.one_apply, Fin.succAbove, sumOne, sumTwo, sumThree,
    sumFour, twoMinor, threeMinor, rowMinor]
  ring

/-- The two opposite links at the common vertex, with the colours. -/
def halfIndex (b : Bool) : Fin 4 → Fin 4 × Fin 2 :=
  if b then ![(1, 0), (1, 1), (3, 0), (3, 1)] else ![(0, 0), (0, 1), (2, 0), (2, 1)]

/-- The hops between two opposite links at the common vertex. -/
def halfRing (X : Fin 4 → Matrix (Fin 2) (Fin 2) R) (b : Bool) : Matrix (Fin 4) (Fin 4) R :=
  (ringMatrix X).submatrix (halfIndex b) (halfIndex b)

/-- The sum of the principal `4 × 4` minors of the hops. -/
def minorCoeff (X : Fin 4 → Matrix (Fin 2) (Fin 2) R) : R :=
  sumFour (halfRing X false) + sumThree (halfRing X false) * sumOne (halfRing X true) +
    sumTwo (halfRing X false) * sumTwo (halfRing X true) +
    sumOne (halfRing X false) * sumThree (halfRing X true) + sumFour (halfRing X true)

theorem det_one_add_smul_ringMatrix_eq_mul (X : Fin 4 → Matrix (Fin 2) (Fin 2) R) (w : R) :
    (1 + w • ringMatrix X).det =
      (1 + w • halfRing X false).det * (1 + w • halfRing X true).det := by
  have hb : Function.Bijective (Sum.elim (halfIndex false) (halfIndex true)) := by decide +kernel
  have hs : ∀ i j, posSign (halfIndex false i).1 (halfIndex true j).1 = 0 ∧
      negSign (halfIndex false i).1 (halfIndex true j).1 = 0 ∧
      posSign (halfIndex true i).1 (halfIndex false j).1 = 0 ∧
      negSign (halfIndex true i).1 (halfIndex false j).1 = 0 := by decide +kernel
  have hi : ∀ b, (halfIndex b).Injective := by decide +kernel
  have hn : ∀ i j, halfIndex false i ≠ halfIndex true j := by decide +kernel
  rw [← det_submatrix_equiv_self (Equiv.ofBijective _ hb), ← det_fromBlocks_zero₂₁ _ 0]
  congr 1
  ext (i | i) (j | j)
  · simp [halfRing, Matrix.one_apply, (hi _).eq_iff]
  · simp [hn, ringMatrix, hs]
  · simp [(hn _ _).symm, ringMatrix, hs]
  · simp [halfRing, Matrix.one_apply, (hi _).eq_iff]

/-- **The characteristic determinant** and its coefficient of degree four. -/
theorem det_one_add_smul_ringMatrix (X : Fin 4 → Matrix (Fin 2) (Fin 2) R) :
    ∃ G : ℕ → R, G 4 = minorCoeff X ∧
      ∀ w : R, (1 + w • ringMatrix X).det = ∑ j ∈ range 9, G j * w ^ j := by
  let e : Bool → ℕ → R := fun b j ↦ match j with
    | 0 => 1
    | 1 => sumOne (halfRing X b)
    | 2 => sumTwo (halfRing X b)
    | 3 => sumThree (halfRing X b)
    | 4 => sumFour (halfRing X b)
    | _ => 0
  refine ⟨fun j ↦ ∑ i ∈ range (j + 1), e false i * e true (j - i), ?_, fun w ↦ ?_⟩
  · simp only [sum_range_succ, range_zero, sum_empty, e, minorCoeff]
    ring
  · rw [det_one_add_smul_ringMatrix_eq_mul, det_one_add_smul_four, det_one_add_smul_four]
    simp only [sum_range_succ, range_zero, sum_empty, e, Nat.sub_self, Nat.sub_zero,
      Nat.reduceSub]
    ring

/-! ### Homomorphisms and degrees -/

theorem map_minorCoeff (φ : R →+* S) (X : Fin 4 → Matrix (Fin 2) (Fin 2) R) :
    minorCoeff (fun k ↦ (X k).map φ) = φ (minorCoeff X) := by
  have h : ∀ b, halfRing (fun k ↦ (X k).map φ) b = (halfRing X b).map φ := by
    intro b
    ext i j
    have h1 : ∀ k, ((X k).map φ).adjugate = (X k).adjugate.map φ := fun k ↦
      (φ.map_adjugate (X k)).symm
    simp [halfRing, ringMatrix, h1]
  simp [minorCoeff, h, sumOne, sumTwo, sumThree, sumFour, twoMinor, threeMinor, rowMinor]

end Ring

section Degree

open MvPolynomial

/-- The generic matrices. -/
def genericMatrix (k : Fin 4) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Entry 4) ℂ) :=
  of fun a b ↦ X (k, a, b)

theorem isHomogeneous_minorCoeff : (minorCoeff genericMatrix).IsHomogeneous 4 := by
  have h : ∀ b i j, (halfRing genericMatrix b i j).IsHomogeneous 1 := by
    intro b i j
    have h1 : ∀ k a b, (genericMatrix k a b).IsHomogeneous 1 := fun k a b ↦ isHomogeneous_X _ _
    have h2 : ∀ k a b, ((genericMatrix k).adjugate a b).IsHomogeneous 1 := by
      intro k a b
      rw [adjugate_fin_two]
      fin_cases a <;> fin_cases b
      exacts [h1 _ _ _, (h1 _ _ _).neg, (h1 _ _ _).neg, h1 _ _ _]
    have h3 : ∀ n : ℤ, (n : MvPolynomial (Entry 4) ℂ).IsHomogeneous 0 := fun n ↦ by
      rw [← map_intCast (C : ℂ →+* MvPolynomial (Entry 4) ℂ)]
      exact isHomogeneous_C _ _
    exact ((h3 _).mul (h1 _ _ _)).add ((h3 _).mul (h2 _ _ _))
  have m2 : ∀ b i j, (twoMinor (halfRing genericMatrix b) i j).IsHomogeneous 2 := fun b i j ↦
    ((h _ _ _).mul (h _ _ _)).sub ((h _ _ _).mul (h _ _ _))
  have m2' : ∀ b i j i' j' k l k' l',
      (halfRing genericMatrix b i j * halfRing genericMatrix b i' j' -
        halfRing genericMatrix b k l * halfRing genericMatrix b k' l').IsHomogeneous 2 :=
    fun b i j i' j' k l k' l' ↦ ((h _ _ _).mul (h _ _ _)).sub ((h _ _ _).mul (h _ _ _))
  have m3 : ∀ b i j k, (threeMinor (halfRing genericMatrix b) i j k).IsHomogeneous 3 :=
    fun b i j k ↦ (((h _ _ _).mul (m2' ..)).sub ((h _ _ _).mul (m2' ..))).add
      ((h _ _ _).mul (m2' ..))
  have r3 : ∀ b i j k, (rowMinor (halfRing genericMatrix b) i j k).IsHomogeneous 3 :=
    fun b i j k ↦ (((h _ _ _).mul (m2' ..)).sub ((h _ _ _).mul (m2' ..))).add
      ((h _ _ _).mul (m2' ..))
  have s1 : ∀ b, (sumOne (halfRing genericMatrix b)).IsHomogeneous 1 := fun b ↦
    (((h _ _ _).add (h _ _ _)).add (h _ _ _)).add (h _ _ _)
  have s2 : ∀ b, (sumTwo (halfRing genericMatrix b)).IsHomogeneous 2 := fun b ↦
    ((((m2 _ _ _).add (m2 _ _ _)).add (m2 _ _ _)).add (m2 _ _ _)).add (m2 _ _ _) |>.add (m2 _ _ _)
  have s3 : ∀ b, (sumThree (halfRing genericMatrix b)).IsHomogeneous 3 := fun b ↦
    (((m3 _ _ _ _).add (m3 _ _ _ _)).add (m3 _ _ _ _)).add (m3 _ _ _ _)
  have s4 : ∀ b, (sumFour (halfRing genericMatrix b)).IsHomogeneous 4 := fun b ↦
    ((((h _ _ _).mul (r3 ..)).sub ((h _ _ _).mul (r3 ..))).add ((h _ _ _).mul (r3 ..))).sub
      ((h _ _ _).mul (r3 ..))
  exact (((((s4 _).add ((s3 _).mul (s1 _))).add ((s2 _).mul (s2 _)))).add
    ((s1 _).mul (s3 _))).add (s4 _)

theorem eval_minorCoeff (x : Entry 4 → ℂ) : eval x (minorCoeff genericMatrix) =
    minorCoeff fun k ↦ of fun a b ↦ x (k, a, b) := by
  rw [← map_minorCoeff (eval x)]
  congr 1
  ext k a b
  simp [genericMatrix]

end Degree

/-! ### The average -/

/-- The matrix units on which the average is evaluated. -/
def unitMatrix (R : Type*) [Zero R] [One R] (a : Fin 4 → Fin 2) (S : Finset (Fin 4)) (k : Fin 4) :
    Matrix (Fin 2) (Fin 2) R :=
  of fun i j ↦ unitPoint R a (fun k ↦ a (k + 1)) S (k, i, j)

theorem sum_minorCoeff_unitMatrix : ∑ a : Fin 4 → Fin 2, ∑ S : Finset (Fin 4),
    (-1 : ℤ) ^ (4 - S.card) * minorCoeff (unitMatrix ℤ a S) = 312 := by
  decide +kernel

/-- The trace of a product of four matrices, by the entries. -/
theorem trace_mul_four {R : Type*} [CommRing R] (X : Fin 4 → Matrix (Fin 2) (Fin 2) R) :
    (X 0 * X 1 * X 2 * X 3).trace = ∑ a : Fin 4 → Fin 2, ∏ i, X i (a i) (a (i + 1)) := by
  let e : Fin 2 × Fin 2 × Fin 2 × Fin 2 ≃ (Fin 4 → Fin 2) :=
    { toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun a := (a 0, a 1, a 2, a 3)
      left_inv _ := rfl
      right_inv a := by
        ext i
        fin_cases i <;> rfl }
  have h : ∀ p, ∏ i, X i (e p i) (e p (i + 1)) = X 0 p.1 p.2.1 * X 1 p.2.1 p.2.2.1 *
      X 2 p.2.2.1 p.2.2.2 * X 3 p.2.2.2 p.1 := fun p ↦ by
    rw [Fin.prod_univ_four]
    rfl
  rw [← e.sum_comp]
  simp only [h, Fintype.sum_prod_type, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **The average of the trace with the minors.** -/
theorem integral_trace_mul_minorCoeff :
    ∫ g : Fin 4 → SU2, (doublet (g 0 * g 1 * g 2 * g 3)).trace *
      minorCoeff (fun k ↦ doublet (g k)) ∂Measure.pi (fun _ ↦ haarSU2) = 39 / 2 := by
  have h1 : ∀ g : Fin 4 → SU2, (doublet (g 0 * g 1 * g 2 * g 3)).trace *
      minorCoeff (fun k ↦ doublet (g k)) = ∑ a : Fin 4 → Fin 2,
        (∏ i, doublet (g i) (a i) (a (i + 1))) *
          MvPolynomial.eval (fun s ↦ doublet (g s.1) s.2.1 s.2.2) (minorCoeff genericMatrix) := by
    intro g
    rw [map_mul, map_mul, map_mul, trace_mul_four fun k ↦ doublet (g k), sum_mul, eval_minorCoeff]
    rfl
  have h2 : ∀ (a : Fin 4 → Fin 2) (T : Finset (Fin 4)),
      MvPolynomial.eval (unitPoint ℂ a (fun k ↦ a (k + 1)) T) (minorCoeff genericMatrix) =
        ((minorCoeff (unitMatrix ℤ a T) : ℤ) : ℂ) := by
    intro a T
    rw [eval_minorCoeff]
    refine Eq.trans ?_ (map_minorCoeff (Int.castRingHom ℂ) (unitMatrix ℤ a T))
    congr 1
    ext k i j
    simp only [unitMatrix, unitPoint, of_apply, map_apply]
    split_ifs <;> simp
  have h3 : ∀ a : Fin 4 → Fin 2, ∏ i, entrySign (a i) * entrySign (a (i + 1)) = 1 := by
    decide +kernel
  have h4 : ∀ a : Fin 4 → Fin 2, ∏ i, (entrySign (a i) * entrySign (a (i + 1)) : ℂ) = 1 := fun a ↦
    by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (h3 a)
  simp only [h1]
  rw [integral_finsetSum]
  · simp only [integral_prod_entry_mul_eval isHomogeneous_minorCoeff, h2, h4]
    rw [← mul_sum]
    have h5 := congrArg (Int.cast : ℤ → ℂ) sum_minorCoeff_unitMatrix
    push_cast at h5
    rw [h5]
    norm_num
  · intro a _
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    have h6 : ∀ i a b, Continuous fun g : Fin 4 → SU2 ↦ doublet (g i) a b := fun i a b ↦
      (continuous_doublet.comp (continuous_apply i)).matrix_elem a b
    simp only [MvPolynomial.eval_eq']
    fun_prop

end SquareLoop

end LGT

end
