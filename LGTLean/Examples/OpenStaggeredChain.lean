/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Defs
import LGTLean.Realization.StaggeredVacuum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Free staggered fermions on the open chain

On the open chain of `N` sites with the hopping amplitudes `x u_e`, where `x` is real and the `u_e`
are unitary matrices, the kinetic term has the eigenvalues `2 x cos(q π / (N + 1))`, `q = 1, …, N`,
each as many times as there are colours (`LGT.OpenChain.sum_eigenvalues_kinetic`): on a chain every
background is a gauge transform of the trivial one, and there the eigenvectors are
`sin(n q π / (N + 1))`. For `N = 2 K` sites, one colour and the staggered mass `μ` the theorems of
`LGTLean.Realization.StaggeredVacuum` become

* `-Σ_{q = 1}^{N/2} √(μ² + 4 x² cos²(q π / (N + 1)))` for the vacuum energy
  (`LGT.OpenChain.freeEnergy_eq`);
* `⟨ψ†βψ⟩ = -Σ_{q = 1}^{N/2} μ / √(μ² + 4 x² cos²(q π / (N + 1)))` for the condensate
  (`LGT.OpenChain.expect_massSign`).

The first is the ground-state energy of arXiv:1310.4118, lines 152–153, without the constant
`μ N / 2`, which comes from the term `(μ / 2) Σ_n 1` of its Hamiltonian `eq:H`.

**Local fix (sign of the condensate):** with `(1 + σ^z_n) / 2 = ψ†_n ψ_n` the operator of
arXiv:1310.4118, lines 145–146, is `(√x / N) ψ†βψ`. Its expectation value has the sign `-`, where
`eq:freecond` prints `+`; see `docs/paper-gaps/bccjs13_free_condensate_sign.tex`.
-/

open Matrix Module
open scoped Kronecker

noncomputable section

namespace LGT

namespace OpenChain

/-- If `A B = B diag(d)` with `B` invertible, the numbers `d` are the eigenvalues of `A` with
their multiplicity. This mentions no gauge theory and belongs in QICLean. -/
theorem sum_eigenvalues_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : IsUnit B) {d : ι → ℝ}
    (h : A * B = B * diagonal (fun i ↦ (d i : ℂ))) {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ i, f (hA.eigenvalues i) = ∑ i, f (d i) := by
  have h2 : Finset.univ.val.map (fun i ↦ (hA.eigenvalues i : ℂ)) =
      Finset.univ.val.map fun i ↦ (d i : ℂ) := by
    refine (hA.roots_charpoly_eq_eigenvalues).symm.trans ?_
    rw [charpoly_eq_of_mul_eq_mul ((isUnit_iff_isUnit_det B).mp hB).ne_zero h, charpoly_diagonal]
    simp [Polynomial.roots_prod, Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h3 := congrArg (fun s ↦ ((s.map Complex.re).map f).sum) h2
  simpa [Multiset.map_map, Function.comp_def] using h3

variable (L : ℕ)

/-- The angle `(q + 1) π / (N + 1)` with `N = L + 1` sites. -/
def angle (q : ℕ) : ℝ :=
  (q + 1) * Real.pi / (L + 2)

/-- The standing waves `sin((v + 1) (q + 1) π / (N + 1))`. -/
def wave : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  of fun v q ↦ (Real.sin ((v + 1 : ℕ) * angle L q) : ℂ)

/-- The hopping term of the open chain with the amplitude `1`. -/
def hop : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  ∑ e : Fin L, (single e.castSucc e.succ 1 + single e.succ e.castSucc 1)

theorem hop_mul_wave : hop L * wave L =
    wave L * diagonal (fun q : Fin (L + 1) ↦ ((2 * Real.cos (angle L q) : ℝ) : ℂ)) := by
  ext v q
  set θ := angle L q with hθ
  have h0 : Real.sin ((L + 2 : ℕ) * θ) = 0 := by
    have h1 : ((L + 2 : ℕ) : ℝ) * θ = (q + 1 : ℕ) * Real.pi := by
      rw [hθ, angle]; push_cast; field_simp
    rw [h1, Real.sin_nat_mul_pi]
  have h1 : ∑ e : Fin L, (if e.castSucc = v then Real.sin ((e + 2 : ℕ) * θ) else 0) =
      Real.sin ((v + 2 : ℕ) * θ) := by
    have h2 := Fin.sum_univ_castSucc fun w : Fin (L + 1) ↦
      if w = v then Real.sin ((w + 2 : ℕ) * θ) else 0
    rw [Finset.sum_ite_eq', Fin.val_last, h0, ite_self, add_zero,
      ite_eq_left (Finset.mem_univ v)] at h2
    exact h2.symm
  have h2 : ∑ e : Fin L, (if e.succ = v then Real.sin ((e + 1 : ℕ) * θ) else 0) =
      Real.sin ((v : ℕ) * θ) := by
    have h3 := Fin.sum_univ_succ fun w : Fin (L + 1) ↦
      if w = v then Real.sin ((w : ℕ) * θ) else 0
    rw [Finset.sum_ite_eq' Finset.univ v] at h3
    simpa using h3.symm
  have hw a b : (single a b (1 : ℂ) * wave L) v q = if a = v then wave L b q else 0 := by
    split_ifs with h
    · rw [← h, single_mul_apply_same, one_mul]
    · rw [single_mul_apply_of_ne _ _ _ _ _ (Ne.symm h)]
  have h3 : Real.sin ((v + 2 : ℕ) * θ) + Real.sin ((v : ℕ) * θ) =
      Real.sin ((v + 1 : ℕ) * θ) * (2 * Real.cos θ) := by
    have h4 : ((v + 2 : ℕ) : ℝ) * θ = (v + 1 : ℕ) * θ + θ := by push_cast; ring
    have h5 : ((v : ℕ) : ℝ) * θ = (v + 1 : ℕ) * θ - θ := by push_cast; ring
    rw [h4, h5, Real.sin_add, Real.sin_sub]
    ring
  have h4 : wave L v q = (Real.sin ((v + 1 : ℕ) * θ) : ℂ) := rfl
  rw [mul_diagonal, h4, ← Complex.ofReal_mul, ← h3, ← h1, ← h2,
    ← Finset.sum_add_distrib, Complex.ofReal_sum, hop, Finset.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.add_mul, Matrix.add_apply, Complex.ofReal_add, hw, hw]
  congr 1 <;> split_ifs <;> simp [wave, hθ, add_assoc, one_add_one_eq_two]

theorem isUnit_wave : IsUnit (wave L) := by
  have hq : ∀ q : Fin (L + 1), 0 < angle L q ∧ angle L q < Real.pi := fun q ↦ by
    have h1 : ((q : ℕ) : ℝ) + 1 < L + 2 := by exact_mod_cast (by lia : (q : ℕ) + 1 < L + 2)
    refine ⟨by unfold angle; positivity, ?_⟩
    rw [angle, div_lt_iff₀ (by positivity), mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right h1 Real.pi_pos
  rw [← linearIndependent_col_iff_isUnit]
  refine Module.End.eigenvectors_linearIndependent' (toLin' (hop L))
    (fun q : Fin (L + 1) ↦ ((2 * Real.cos (angle L q) : ℝ) : ℂ)) (fun p q h ↦ ?_)
    (wave L).col fun q ↦ ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ ?_⟩
  · have h1 := Real.injOn_cos ⟨(hq p).1.le, (hq p).2.le⟩ ⟨(hq q).1.le, (hq q).2.le⟩
      (mul_left_cancel₀ two_ne_zero (Complex.ofReal_injective h))
    rw [angle, angle, div_left_inj₀ (by positivity), mul_left_inj' Real.pi_ne_zero,
      add_left_inj, Nat.cast_inj] at h1
    exact Fin.ext h1
  · ext v
    have h1 := congrFun (congrFun (hop_mul_wave L) v) q
    rw [mul_diagonal, mul_comm] at h1
    exact h1
  · have h1 := congrFun h 0
    simp only [col_apply, wave, of_apply, Pi.zero_apply, Complex.ofReal_eq_zero] at h1
    rw [Fin.val_zero, zero_add, Nat.cast_one, one_mul] at h1
    exact (Real.sin_pos_of_pos_of_lt_pi (hq q).1 (hq q).2).ne' h1

variable {L} {n : Type*} [Fintype n] [DecidableEq n]

/-- On the open chain every unitary background is a gauge transform of the trivial one. -/
theorem exists_gauge {u : Fin L → Matrix n n ℂ} (hu : ∀ e, u e ∈ unitaryGroup n ℂ) :
    ∃ W : Fin (L + 1) → Matrix n n ℂ, (∀ v, W v ∈ unitaryGroup n ℂ) ∧
      ∀ e : Fin L, W e.castSucc * (W e.succ)ᴴ = u e := by
  let W : Fin (L + 1) → Matrix n n ℂ := Fin.induction 1 fun e w ↦ (u e)ᴴ * w
  have hs : ∀ e : Fin L, W e.succ = (u e)ᴴ * W e.castSucc := fun e ↦ Fin.induction_succ ..
  have hW : ∀ v, W v ∈ unitaryGroup n ℂ := Fin.induction (one_mem _) fun e he ↦ by
    rw [hs]
    exact mul_mem (Unitary.star_mem (hu e)) he
  refine ⟨W, hW, fun e ↦ ?_⟩
  rw [hs, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp (hW _), Matrix.one_mul]

/-- **The spectrum of the hopping term on the open chain** of `N = L + 1` sites, in every unitary
background: the eigenvalues are `2 x cos(q π / (N + 1))`, `q = 1, …, N`, each as many times as there
are colours. -/
theorem sum_eigenvalues_kinetic (x : ℝ) {u : Fin L → Matrix n n ℂ}
    (hu : ∀ e, u e ∈ unitaryGroup n ℂ) {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ j, f (IsHermitian.eigenvalues (StaggeredDirac.isSelfAdjoint_kinetic (Schwinger.chain L)
        fun e ↦ (x : ℂ) • u e) j) =
      Fintype.card n • ∑ q ∈ Finset.range (L + 1), f (2 * x * Real.cos (angle L q)) := by
  obtain ⟨W, hW, hWu⟩ := exists_gauge hu
  have h1 : StaggeredDirac.kinetic (Schwinger.chain L) (fun e ↦ (x : ℂ) • u e) =
      blockDiagonal W * ((1 : Matrix n n ℂ) ⊗ₖ ((x : ℂ) • hop L)) * (blockDiagonal W)ᴴ := by
    have h2 : StaggeredDirac.kinetic (Schwinger.chain L) (fun _ ↦ (x : ℂ) • (1 : Matrix n n ℂ)) =
        1 ⊗ₖ ((x : ℂ) • hop L) := by
      ext ⟨a, v⟩ ⟨b, w⟩
      by_cases h : a = b
      · subst h
        simp [StaggeredDirac.kinetic, StaggeredDirac.hopping, hop, Matrix.sum_apply, single_apply,
          Finset.sum_add_distrib, Finset.mul_sum, mul_add, and_comm, -Finset.sum_boole,
          apply_ite (starRingEnd ℂ)]
      · simp [StaggeredDirac.kinetic, StaggeredDirac.hopping, Matrix.sum_apply, h, Ne.symm h]
    rw [← h2, ← StaggeredDirac.kinetic_gauge]
    congr 1
    funext e
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hWu]
  have hWW : (blockDiagonal W)ᴴ * blockDiagonal W = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp (hW _)]
    exact blockDiagonal_one
  have hB : IsUnit (blockDiagonal W * ((1 : Matrix n n ℂ) ⊗ₖ wave L)) :=
    (IsUnit.of_mul_eq_one_right _ hWW).mul (isUnit_one.kronecker (isUnit_wave L))
  refine (sum_eigenvalues_eq (StaggeredDirac.isSelfAdjoint_kinetic (Schwinger.chain L) _) hB
    (d := fun p ↦ 2 * x * Real.cos (angle L p.2)) ?_ f).trans ?_
  swap
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ]
    rw [Fin.sum_univ_eq_sum_range fun q ↦ f (2 * x * Real.cos (angle L q))]
  have h3 : diagonal (fun p : n × Fin (L + 1) ↦ ((2 * x * Real.cos (angle L p.2) : ℝ) : ℂ)) =
      1 ⊗ₖ ((x : ℂ) • diagonal fun q : Fin (L + 1) ↦ ((2 * Real.cos (angle L q) : ℝ) : ℂ)) := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_kronecker_diagonal]
    congr 1
    funext p
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h1, h3, Matrix.mul_assoc _ (blockDiagonal W)ᴴ, ← Matrix.mul_assoc _ (blockDiagonal W), hWW,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.smul_mul, hop_mul_wave, Matrix.mul_smul]

/-! ### The vacuum on a chain of `2 K` sites -/

theorem sign_dst (e : Fin L) :
    chainStaggering L ((Schwinger.chain L).dst e) = -chainStaggering L ((Schwinger.chain L).src e)
        := by
  simp [chainStaggering, pow_succ]

variable {K : ℕ} (hK : L + 1 = 2 * K) (x μ : ℝ) {u : Fin L → Matrix n n ℂ}
  (hu : ∀ e, u e ∈ unitaryGroup n ℂ)
include hK

variable (n) in
theorem trace_massSign : (StaggeredDirac.massSign n (chainStaggering L)).trace = 0 := by
  have h1 : ∑ v : Fin (L + 1), (((chainStaggering L v : ℤˣ) : ℤ) : ℂ) = 0 := by
    simp only [chainStaggering, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    rw [Fin.sum_univ_eq_sum_range fun i ↦ (-1 : ℂ) ^ i, hK, neg_one_geom_sum]
    simp
  rw [StaggeredDirac.massSign, trace_kronecker, trace_diagonal, h1, mul_zero]

/-- The wave numbers `q` and `N + 1 - q` contribute equally. -/
theorem sum_range_eq (g : ℝ → ℝ) :
    ∑ q ∈ Finset.range (L + 1), g (μ ^ 2 + (2 * x * Real.cos (angle L q)) ^ 2) =
      2 * ∑ q ∈ Finset.range K,
        g (μ ^ 2 + 4 * x ^ 2 * Real.cos ((q + 1) * Real.pi / (2 * K + 1)) ^ 2) := by
  have hL : (L : ℝ) + 2 = 2 * K + 1 := by exact_mod_cast (by lia : L + 2 = 2 * K + 1)
  have h1 : ∀ q ∈ Finset.range K, g (μ ^ 2 + (2 * x * Real.cos (angle L (K + q))) ^ 2) =
      g (μ ^ 2 + (2 * x * Real.cos (angle L (K - 1 - q))) ^ 2) := fun q hq ↦ by
    have hq' : K - 1 - q + (q + 1) = K := by have := Finset.mem_range.mp hq; lia
    have h2 : angle L (K + q) = Real.pi - angle L (K - 1 - q) := by
      have h3 : ((K - 1 - q : ℕ) : ℝ) + (q + 1) = K := by exact_mod_cast hq'
      rw [angle, angle, hL, eq_sub_iff_add_eq, ← add_div, div_eq_iff (by positivity)]
      push_cast
      linear_combination Real.pi * h3
    rw [h2, Real.cos_pi_sub, mul_neg, neg_sq]
  rw [hK, two_mul, Finset.sum_range_add, Finset.sum_congr rfl h1,
    Finset.sum_range_reflect (fun q ↦ g (μ ^ 2 + (2 * x * Real.cos (angle L q)) ^ 2)), ← two_mul]
  simp only [angle, hL, mul_pow]
  norm_num

include hu

/-- **The vacuum energy of the free open chain** of `N = 2 K` sites with `C` colours, in every
unitary background: `-C Σ_{q = 1}^{N/2} √(μ² + 4 x² cos²(q π / (N + 1)))`. For one colour this is
the energy of arXiv:1310.4118, lines 152–153, without the constant `μ N / 2`. -/
theorem freeEnergy_eq :
    FermionFock.freeEnergy (StaggeredDirac.isSelfAdjoint_hamiltonian (Schwinger.chain L)
        (fun e ↦ (x : ℂ) • u e) (chainStaggering L) μ) =
      -(Fintype.card n * ∑ q ∈ Finset.range K,
        √(μ ^ 2 + 4 * x ^ 2 * Real.cos ((q + 1) * Real.pi / (2 * K + 1)) ^ 2)) := by
  have h1 := StaggeredDirac.freeEnergy_eq (Schwinger.chain L) (fun e ↦ (x : ℂ) • u e) (m := μ)
    sign_dst
  rw [trace_massSign n hK, ← Complex.ofReal_sum,
    sum_eigenvalues_kinetic x hu fun y ↦ √(μ ^ 2 + y ^ 2), sum_range_eq hK x μ] at h1
  apply Complex.ofReal_injective
  rw [h1, nsmul_eq_mul]
  push_cast
  ring

/-- **The condensate of the free open chain** of `N = 2 K` sites with `C` colours, in every unitary
background: `⟨ψ†βψ⟩ = -C Σ_{q = 1}^{N/2} μ / √(μ² + 4 x² cos²(q π / (N + 1)))` in the ground state.
For one colour, `√x / N` times this is `eq:freecond` of arXiv:1310.4118 with the opposite sign. -/
theorem expect_massSign (hμ : 0 < μ) {v : FermionFock.Fock (n × Fin (L + 1))} (hv : v ≠ 0)
    (h : FermionFock.oneBody (StaggeredDirac.hamiltonian (Schwinger.chain L)
        (fun e ↦ (x : ℂ) • u e) (chainStaggering L) μ) v =
      (FermionFock.freeEnergy (StaggeredDirac.isSelfAdjoint_hamiltonian (Schwinger.chain L)
        (fun e ↦ (x : ℂ) • u e) (chainStaggering L) μ) : ℂ) • v) :
    FermionFock.expect v (FermionFock.oneBody (StaggeredDirac.massSign n (chainStaggering L))) =
      -(Fintype.card n * ∑ q ∈ Finset.range K,
        μ / √(μ ^ 2 + 4 * x ^ 2 * Real.cos ((q + 1) * Real.pi / (2 * K + 1)) ^ 2) : ℝ) := by
  have h1 := StaggeredDirac.expect_massSign _ _ sign_dst hμ hv h
  have h2 := sum_eigenvalues_kinetic x hu fun y ↦ μ / √(μ ^ 2 + y ^ 2)
  rw [sum_range_eq hK x μ fun y ↦ μ / √y] at h2
  simp only [← Complex.ofReal_div, ← Complex.ofReal_sum] at h1
  rw [h1, h2, trace_massSign n hK, nsmul_eq_mul]
  push_cast
  ring

end OpenChain

end LGT

end
