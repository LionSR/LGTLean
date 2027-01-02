/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicDistanceSum
import LGTLean.Reduction.BandCovariance
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-!
# The Hamiltonian of a band at a momentum

Let `t` be an invariant hopping matrix on the hypercubic torus, with the indices `(x, q)`, `x` a
site and `q` an internal index. `LGT.blochMatrix t k` is the matrix `∑_z e^{-i k · z} t_{(z, q), (0,
q')}` for a complex momentum `k ∈ ℂ^D`, where `z` is represented by the integers of the smallest
absolute value. If a component of `z` is half of the period there are two such representatives, and
the factor is an average over two of them; so the matrix is Hermitian at every real momentum.

* It is an entire function of `k` (`LGT.differentiable_blochMatrix`).
* At the momenta of the torus it is the matrix of the plane waves
  (`LGT.blochMatrix_eq_of_addChar`).
* For `t` Hermitian and `k` real it is Hermitian (`LGT.isHermitian_blochMatrix`).
* If `|t_{ij} - e δ_{ij}| ≤ M e^{-c dist(i, j)}`, then on the strip `∑_μ |Im k_μ| ≤ c / 2` its
  entries differ from `e δ_{q q'}` by at most `M ∑_z e^{-c |z| / 2}`, which is bounded uniformly in
  the period of the torus (`LGT.norm_blochMatrix_sub_le`).

`LGT.inner_planeWave` says that the plane waves are orthogonal.
-/

open Finset ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT

section PlaneWave

variable {A Q : Type*} [AddCommGroup A] [Fintype A] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

open Classical in
/-- **The plane waves are orthogonal**, and their square norm is the volume. -/
theorem inner_planeWave {Φ : A × Q → H} (hΦ : Orthonormal ℂ Φ) (χ χ' : AddChar A ℂ) (q q' : Q) :
    ⟪∑ y, χ y • Φ (y, q), ∑ y, χ' y • Φ (y, q')⟫_ℂ =
      if χ = χ' ∧ q = q' then (Fintype.card A : ℂ) else 0 := by
  have h1 : ∀ y y', ⟪χ y • Φ (y, q), χ' y' • Φ (y', q')⟫_ℂ =
      if y = y' then (if q = q' then starRingEnd ℂ (χ y) * χ' y else 0) else 0 := fun y y' ↦ by
    rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 hΦ]
    by_cases h : y = y'
    · subst h
      by_cases h' : q = q' <;> simp [h']
    · simp [h]
  rw [sum_inner]
  simp_rw [inner_sum, h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : q = q'
  · have h2 : ∀ y, starRingEnd ℂ (χ y) * χ' y = (χ' - χ) y := fun y ↦ by
      rw [AddChar.sub_apply', ← AddChar.map_neg_eq_conj, AddChar.map_neg_eq_inv, div_eq_mul_inv,
        mul_comm]
    simp_rw [ite_eq_left h, h2]
    rw [AddChar.sum_eq_ite]
    simp only [sub_eq_zero, h, and_true, eq_comm]
  · simp [h]

end PlaneWave

variable {L D : ℕ} {Q : Type*}

/-- The scalar product `k · z` of a complex momentum and a vector of the torus, which is represented
by the integers of the smallest absolute value. -/
def momentumPairing (k : Fin D → ℂ) (z : Fin D → ZMod L) : ℂ := ∑ μ, k μ * ((z μ).valMinAbs : ℂ)

/-- The factor `e^{-i k · z}`, averaged over the representatives of `z` and of `-z`; the second
one is the negative of the first unless a component of `z` is half of the period. -/
def blochPhase (k : Fin D → ℂ) (z : Fin D → ZMod L) : ℂ :=
  (Complex.exp (-(Complex.I * momentumPairing k z)) +
    Complex.exp (Complex.I * momentumPairing k (-z))) / 2

/-- **The Hamiltonian at the momentum** `k ∈ ℂ^D` of an invariant hopping matrix `t`. -/
def blochMatrix [NeZero L] (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ)
    (k : Fin D → ℂ) : Matrix Q Q ℂ :=
  .of fun q q' ↦ ∑ z, blochPhase k z * t (z, q) (0, q')

/-- A uniform shift and rescaling commute with the Bloch transform,
also between the torus momenta. -/
theorem blochMatrix_affine [NeZero L] [DecidableEq Q] (x y : ℂ)
    (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (k : Fin D → ℂ) :
    blochMatrix (x • 1 + y • t) k = x • 1 + y • blochMatrix t k := by
  have hz : blochPhase k (0 : Fin D → ZMod L) = 1 := by
    simp [blochPhase, momentumPairing]
  ext q q'
  simp only [blochMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, mul_add, Finset.sum_add_distrib, mul_left_comm (blochPhase k _) y,
    ← Finset.mul_sum]
  by_cases h : q = q' <;> simp [h, hz]

/-- The matrix at the momentum `k` is an entire function of `k`. -/
theorem differentiable_blochMatrix [NeZero L]
    (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (q q' : Q) :
    Differentiable ℂ fun k ↦ blochMatrix t k q q' := by
  simp only [blochMatrix, Matrix.of_apply, blochPhase, momentumPairing]
  fun_prop

/-- A character of the torus with `χ(e_μ) = e^{i k_μ}` is `z ↦ e^{i k · z}`. -/
theorem addChar_eq_exp_momentumPairing [NeZero L] {χ : AddChar (Fin D → ZMod L) ℂ}
    {k : Fin D → ℂ} (h : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (z : Fin D → ZMod L) : χ z = Complex.exp (Complex.I * momentumPairing k z) := by
  classical
  have h1 : z = ∑ μ, (z μ).valMinAbs • (Pi.single μ 1 : Fin D → ZMod L) := by
    funext ν
    rw [Finset.sum_apply, Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      simp [Pi.single_eq_of_ne hμ.symm]
    · simp
  conv_lhs => rw [h1]
  have h2 : ∀ (s : Finset (Fin D)) (f : Fin D → Fin D → ZMod L),
      χ (∑ μ ∈ s, f μ) = ∏ μ ∈ s, χ (f μ) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert μ s hμ ih => rw [sum_insert hμ, prod_insert hμ, AddChar.map_add_eq_mul, ih]
  rw [h2, momentumPairing, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [AddChar.map_zsmul_eq_zpow, h, ← Complex.exp_intCast_mul]
  congr 1
  ring

/-- **At the momenta of the torus** the matrix is that of the plane waves
(`LGT.energy_planeWave`). -/
theorem blochMatrix_eq_of_addChar [NeZero L]
    (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) {χ : AddChar (Fin D → ZMod L) ℂ}
    {k : Fin D → ℂ} (h : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (q q' : Q) :
    blochMatrix t k q q' = ∑ z, χ (-z) * t (z, q) (0, q') := by
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [blochPhase, ← addChar_eq_exp_momentumPairing h, Complex.exp_neg,
    ← addChar_eq_exp_momentumPairing h, ← AddChar.map_neg_eq_inv, add_self_div_two]

/-- **At a real momentum** the matrix is Hermitian. -/
theorem isHermitian_blochMatrix [NeZero L]
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} (ht : t.IsHermitian)
    (hinv : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q')) {k : Fin D → ℂ}
    (hk : ∀ μ, (k μ).im = 0) : (blochMatrix t k).IsHermitian := by
  ext q q'
  have h1 : ∀ z : Fin D → ZMod L, starRingEnd ℂ (momentumPairing k z) = momentumPairing k z :=
    fun z ↦ by
      rw [momentumPairing, map_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [map_mul, Complex.conj_eq_iff_im.2 (hk μ), map_intCast]
  have h2 : ∀ z : Fin D → ZMod L, starRingEnd ℂ (blochPhase k z) = blochPhase k (-z) := fun z ↦ by
    rw [blochPhase, blochPhase, map_div₀, map_add, ← Complex.exp_conj, ← Complex.exp_conj, map_neg,
      map_mul, map_mul, h1, h1, Complex.conj_I, neg_neg, neg_mul, neg_mul, neg_neg, add_comm,
      Complex.conj_ofNat]
  rw [Matrix.conjTranspose_apply]
  change starRingEnd ℂ (∑ z, _) = ∑ z, _
  rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin D → ZMod L))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h3 := hinv z (-z) q' 0 q
  rw [neg_add_cancel, zero_add] at h3
  rw [Equiv.neg_apply, map_mul, h2, neg_neg, ← h3]
  exact congrArg _ (ht.apply _ _)

/-- The components of a vector of the torus are at most its distance from `0`. -/
theorem abs_valMinAbs_le_dist [NeZero L] [Fact (1 < L)] (z : Fin D → ZMod L) (μ : Fin D) :
    (z μ).valMinAbs.natAbs ≤ (hypercubicNeighbours L D).dist z 0 := by
  obtain ⟨p, hp⟩ := (reachable_hypercubicNeighbours z 0).exists_walk_length_eq_dist
  rw [← hp]
  clear hp
  suffices H : ∀ {x y : Fin D → ZMod L} (p : (hypercubicNeighbours L D).Walk x y),
      ((x μ) - (y μ)).valMinAbs.natAbs ≤ p.length by simpa using H p
  intro x y p
  induction p with
  | nil => simp
  | @cons x y w hxy p ih =>
    obtain ⟨j, hj, hj'⟩ := hxy.2 μ
    have h1 : x μ - w μ = ((-j : ℤ) : ZMod L) + (y μ - w μ) := by
      rw [hj']; push_cast; ring
    have h2 : (((-j : ℤ) : ZMod L)).valMinAbs.natAbs ≤ 1 := by
      have h3 : (1 : ZMod L).valMinAbs.natAbs ≤ 1 := by
        rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one]
        exact min_le_left _ _
      obtain rfl | rfl | rfl : j = -1 ∨ j = 0 ∨ j = 1 := by
        rw [abs_le] at hj; omega
      · simpa using h3
      · simp
      · rw [Int.cast_neg, Int.cast_one, ZMod.natAbs_valMinAbs_neg]
        exact h3
    rw [h1, SimpleGraph.Walk.length_cons]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (by omega)

/-- The factor `e^{-i k · z}` at a complex momentum. -/
theorem norm_blochPhase_le [NeZero L] [Fact (1 < L)] (k : Fin D → ℂ) (z : Fin D → ZMod L) :
    ‖blochPhase k z‖ ≤
      Real.exp ((∑ μ, |(k μ).im|) * (hypercubicNeighbours L D).dist z 0) := by
  have h0 : (hypercubicNeighbours L D).dist (-z) 0 = (hypercubicNeighbours L D).dist z 0 := by
    have h := dist_hypercubicNeighbours_add (-z) 0 z
    rw [neg_add_cancel, zero_add, SimpleGraph.dist_comm] at h
    exact h.symm
  have h1 : ∀ w : Fin D → ZMod L, |(momentumPairing k w).im| ≤
      (∑ μ, |(k μ).im|) * (hypercubicNeighbours L D).dist w 0 := fun w ↦ by
    rw [momentumPairing, Complex.im_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
    rw [← Complex.ofReal_intCast, Complex.im_mul_ofReal, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast abs_valMinAbs_le_dist w μ
  have h2 : ‖Complex.exp (-(Complex.I * momentumPairing k z))‖ ≤
      Real.exp ((∑ μ, |(k μ).im|) * (hypercubicNeighbours L D).dist z 0) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((le_of_eq ?_).trans ((le_abs_self _).trans (h1 z)))
    simp
  have h3 : ‖Complex.exp (Complex.I * momentumPairing k (-z))‖ ≤
      Real.exp ((∑ μ, |(k μ).im|) * (hypercubicNeighbours L D).dist z 0) := by
    rw [Complex.norm_exp, ← h0]
    refine Real.exp_le_exp.2 ((le_of_eq ?_).trans ((neg_abs_le _ |> neg_le.1).trans (h1 (-z))))
    simp
  rw [blochPhase, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  linarith [norm_add_le (Complex.exp (-(Complex.I * momentumPairing k z)))
    (Complex.exp (Complex.I * momentumPairing k (-z)))]

open Classical in
/-- **The matrix on any strictly smaller strip of complex momenta**. For real momenta
one can take `b = c` and keep the full decay rate. -/
theorem norm_blochMatrix_sub_le_cubeMass [NeZero L] [Fact (1 < L)]
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {e : ℂ} {M c b : ℝ} (hb : 0 < b)
    (ht : ∀ i j, ‖t i j - if i = j then e else 0‖ ≤
      M * Real.exp (-(c * (hypercubicNeighbours L D).dist i.1 j.1)))
    {k : Fin D → ℂ} (hk : ∑ μ, |(k μ).im| ≤ c - b) (q q' : Q) :
    ‖blochMatrix t k q q' - if q = q' then e else 0‖ ≤ M * cubeMass D b := by
  have hM : 0 ≤ M := by
    have h := (norm_nonneg _).trans (ht (0, q) (0, q))
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have h1 : blochMatrix t k q q' - (if q = q' then e else 0) =
      ∑ z, blochPhase k z * (t (z, q) (0, q') -
        if ((z, q) : (Fin D → ZMod L) × Q) = (0, q') then e else 0) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp [blochPhase, momentumPairing]
    · intro z _ hz
      simp [hz]
    · simp
  rw [h1]
  calc _ ≤ ∑ z : Fin D → ZMod L,
        M * Real.exp (-(b * (hypercubicNeighbours L D).dist 0 z)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
        rw [norm_mul]
        refine (mul_le_mul (norm_blochPhase_le k z) (ht (z, q) (0, q')) (norm_nonneg _)
          (Real.exp_pos _).le).trans ?_
        rw [mul_left_comm, ← Real.exp_add, SimpleGraph.dist_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM
        have h2 := mul_le_mul_of_nonneg_right hk
          (Nat.cast_nonneg (α := ℝ) ((hypercubicNeighbours L D).dist 0 z))
        linarith
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_exp_neg_dist_le_cubeMass hb 0) hM

open Classical in
/-- **The matrix on a strip of complex momenta** whose width does not depend on the period. -/
theorem norm_blochMatrix_sub_le [NeZero L] [Fact (1 < L)]
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {e : ℂ} {M c : ℝ} (hc : 0 < c)
    (ht : ∀ i j, ‖t i j - if i = j then e else 0‖ ≤
      M * Real.exp (-(c * (hypercubicNeighbours L D).dist i.1 j.1)))
    {k : Fin D → ℂ} (hk : ∑ μ, |(k μ).im| ≤ c / 2) (q q' : Q) :
    ‖blochMatrix t k q q' - if q = q' then e else 0‖ ≤ M * distanceSum D (c / 2) := by
  have hM : 0 ≤ M :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (ht (0, q) (0, q))) (Real.exp_pos _)
  exact (norm_blochMatrix_sub_le_cubeMass (half_pos hc) ht (hk.trans (by linarith)) q q').trans
    (mul_le_mul_of_nonneg_left (cubeMass_le D (c / 2)) hM)

end LGT

end
