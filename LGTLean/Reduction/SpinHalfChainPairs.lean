/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SpinHalfChainGroundState

/-!
# The pseudospin of a chain of fermions of spin one half

The operator `B_v = c†_{v0} c†_{v1}` adds a pair of fermions without spin at the vertex `v`. It
commutes with all charges. With the numbers `s_k` of modulus one that satisfy
`t_k s_{k+1} + t_k^* s_k = 0` the sum `P = Σ_k s_k B_k` commutes with the hopping terms with the
amplitudes `t_k` (`LGT.SpinHalfChain.pairSum_mul_hopping`), and
`P† P = P P† + Σ_k (1 - n_k)` (`LGT.SpinHalfChain.pairRemoval_mul_pairSum`). So `P`, `P†` and the
number of fermions generate an `SU(2)`, the pseudospin of the Hubbard model. For a gauge theory with
real amplitudes on any lattice see `LGT.GaugeSystem.commute_pairSum_fermionHopping`; the amplitudes
here are complex, and there is no gauge field.

The state `LGT.SpinHalfChain.dimers` is the product of the pairs on the links `(0, 1)`, `(2, 3)`, ….
It is a singlet of the pseudospin (`LGT.SpinHalfChain.pairRemoval_dimers`), and up to the phases of
the paths it is a sum of states of paths with nonnegative coefficients
(`LGT.SpinHalfChain.pos_dimers`).

The statements mention no gauge theory; the file moves to QICLean.
-/

open ManyBody
open scoped ComplexConjugate ComplexOrder

namespace LGT

namespace SpinHalfChain

noncomputable section

variable {F V κ : Type*} [AddCommGroup F] [Module ℂ F] {cd c : V → Fin 2 → Module.End ℂ F} {Ω : F}
  {e : ℕ → V} {N : ℕ} {b : Module.Basis κ ℂ F}

/-- The operator that adds a pair at the vertex `v`. -/
def pairAdd (cd : V → Fin 2 → Module.End ℂ F) (v : V) : Module.End ℂ F := cd v 0 * cd v 1

/-- The operator that removes a pair at the vertex `v`. -/
def pairRemove (c : V → Fin 2 → Module.End ℂ F) (v : V) : Module.End ℂ F := c v 1 * c v 0

section

variable (h : IsFermion cd c Ω)
include h

theorem cd_mul_pairAdd (u v : V) (a : Fin 2) : cd u a * pairAdd cd v = pairAdd cd v * cd u a := by
  rw [pairAdd, ← mul_assoc, h.cd_cd u v a 0, neg_mul, mul_assoc, h.cd_cd u v a 1, mul_neg, neg_neg,
    mul_assoc]

theorem c_mul_pairAdd_of_ne {u v : V} (huv : u ≠ v) (a : Fin 2) :
    c u a * pairAdd cd v = pairAdd cd v * c u a := by
  rw [pairAdd, ← mul_assoc, h.c_cd u v a 0 (.inl huv), neg_mul, mul_assoc,
    h.c_cd u v a 1 (.inl huv), mul_neg, neg_neg, mul_assoc]

theorem c_zero_mul_pairAdd (v : V) : c v 0 * pairAdd cd v = pairAdd cd v * c v 0 + cd v 1 := by
  rw [pairAdd, ← mul_assoc, h.c_cd_self, sub_mul, mul_assoc, h.c_cd v v 0 1 (.inr (by decide))]
  noncomm_ring

theorem c_one_mul_pairAdd (v : V) : c v 1 * pairAdd cd v = pairAdd cd v * c v 1 - cd v 0 := by
  rw [pairAdd, ← mul_assoc, h.c_cd v v 1 0 (.inr (by decide)), neg_mul, mul_assoc, h.c_cd_self]
  noncomm_ring

theorem cd_mul_cd_self (v : V) (a : Fin 2) : cd v a * cd v a = 0 := by
  have h1 := h.cd_cd v v a a
  have h2 : (2 : ℂ) • (cd v a * cd v a) = 0 := by
    rw [two_smul]
    nth_rw 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem pairAdd_mul_pairAdd (u v : V) :
    pairAdd cd u * pairAdd cd v = pairAdd cd v * pairAdd cd u := by
  nth_rw 1 [pairAdd]
  rw [mul_assoc, cd_mul_pairAdd h, ← mul_assoc, cd_mul_pairAdd h, mul_assoc, ← pairAdd]

/-- **A hop past a pair.** -/
theorem fermionHop_mul_pairAdd [DecidableEq V] (u v w : V) :
    fermionHop cd c u v * pairAdd cd w = pairAdd cd w * fermionHop cd c u v +
      if w = v then cd u 0 * cd v 1 - cd u 1 * cd v 0 else 0 := by
  have h1 : ∀ a, cd u a * (pairAdd cd w * c v a) = pairAdd cd w * (cd u a * c v a) := fun a ↦ by
    rw [← mul_assoc, cd_mul_pairAdd h, mul_assoc]
  rw [fermionHop, add_mul, mul_assoc, mul_assoc]
  split_ifs with hw
  · subst hw
    rw [c_zero_mul_pairAdd h, c_one_mul_pairAdd h, mul_add, mul_sub, h1, h1]
    noncomm_ring
  · rw [c_mul_pairAdd_of_ne h (Ne.symm hw), c_mul_pairAdd_of_ne h (Ne.symm hw), h1, h1]
    noncomm_ring

/-- The number of the vertex and a pair. -/
theorem siteNumber_mul_pairAdd [DecidableEq V] (v w : V) :
    siteNumber cd c v * pairAdd cd w =
      pairAdd cd w * siteNumber cd c v + if w = v then 2 • pairAdd cd w else 0 := by
  have h1 := fermionHop_mul_pairAdd h v v w
  rw [siteNumber, ← fermionHop, h1]
  split_ifs with hw
  · subst hw
    rw [h.cd_cd w w 1 0, sub_neg_eq_add, two_nsmul, pairAdd]
  · rfl

/-- **The charges commute with the pairs.** -/
theorem raise_mul_pairAdd (v w : V) :
    raise (fun v ↦ cd v 0) (fun v ↦ c v 1) v * pairAdd cd w =
      pairAdd cd w * raise (fun v ↦ cd v 0) (fun v ↦ c v 1) v := by
  simp only [raise]
  rw [mul_assoc]
  rcases eq_or_ne v w with rfl | hv
  · rw [c_one_mul_pairAdd h, mul_sub, cd_mul_cd_self h, sub_zero, ← mul_assoc, cd_mul_pairAdd h,
      mul_assoc]
  · rw [c_mul_pairAdd_of_ne h hv, ← mul_assoc, cd_mul_pairAdd h, mul_assoc]

theorem lower_mul_pairAdd (v w : V) :
    lower (fun v ↦ cd v 1) (fun v ↦ c v 0) v * pairAdd cd w =
      pairAdd cd w * lower (fun v ↦ cd v 1) (fun v ↦ c v 0) v := by
  simp only [lower]
  rw [mul_assoc]
  rcases eq_or_ne v w with rfl | hv
  · rw [c_zero_mul_pairAdd h, mul_add, cd_mul_cd_self h, add_zero, ← mul_assoc, cd_mul_pairAdd h,
      mul_assoc]
  · rw [c_mul_pairAdd_of_ne h hv, ← mul_assoc, cd_mul_pairAdd h, mul_assoc]

theorem weight_mul_pairAdd (v w : V) :
    weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) (fun v ↦ c v 1) v * pairAdd cd w =
      pairAdd cd w *
        weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) (fun v ↦ c v 1) v := by
  have h1 : ∀ a, cd v a * (pairAdd cd w * c v a) = pairAdd cd w * (cd v a * c v a) := fun a ↦ by
    rw [← mul_assoc, cd_mul_pairAdd h, mul_assoc]
  simp only [weight]
  rw [sub_mul, mul_assoc, mul_assoc]
  rcases eq_or_ne v w with rfl | hv
  · rw [c_zero_mul_pairAdd h, c_one_mul_pairAdd h, mul_add, mul_sub, h1, h1, h.cd_cd v v 1 0]
    noncomm_ring
  · rw [c_mul_pairAdd_of_ne h hv, c_mul_pairAdd_of_ne h hv, h1, h1, mul_sub]

omit h in
theorem partialSum_mul_comm {r : V → Module.End ℂ F} {A : Module.End ℂ F}
    (hr : ∀ v, r v * A = A * r v) (n : ℕ) : partialSum e r n * A = A * partialSum e r n := by
  rw [partialSum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hr _

/-- **The squares of the charges commute with the pairs.** -/
theorem chargeSquare_mul_pairAdd (n : ℕ) (w : V) :
    chargeSquare cd c e n * pairAdd cd w = pairAdd cd w * chargeSquare cd c e n := by
  have h1 : Commute (partialSum e (raise (fun v ↦ cd v 0) fun v ↦ c v 1) n) (pairAdd cd w) :=
    partialSum_mul_comm (fun v ↦ raise_mul_pairAdd h v w) n
  have h2 : Commute (partialSum e (lower (fun v ↦ cd v 1) fun v ↦ c v 0) n) (pairAdd cd w) :=
    partialSum_mul_comm (fun v ↦ lower_mul_pairAdd h v w) n
  have h3 : Commute (partialSum e (weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0)
      fun v ↦ c v 1) n) (pairAdd cd w) :=
    partialSum_mul_comm (fun v ↦ weight_mul_pairAdd h v w) n
  exact (((h1.mul_left h2).add_left (h2.mul_left h1)).smul_left _).add_left
    ((h3.mul_left h3).smul_left _)

/-- `[B_v†, B_w] = 1 - n_v` for `v = w`, and zero otherwise. -/
theorem pairRemove_mul_pairAdd [DecidableEq V] (v w : V) :
    pairRemove c v * pairAdd cd w =
      pairAdd cd w * pairRemove c v + if w = v then 1 - siteNumber cd c w else 0 := by
  rw [pairRemove, mul_assoc]
  split_ifs with hw
  · subst hw
    rw [c_zero_mul_pairAdd h, mul_add, ← mul_assoc, c_one_mul_pairAdd h, h.c_cd_self, siteNumber]
    noncomm_ring
  · rw [c_mul_pairAdd_of_ne h (Ne.symm hw), ← mul_assoc, c_mul_pairAdd_of_ne h (Ne.symm hw),
      add_zero, mul_assoc]

end

/-! ### The pseudospin -/

/-- The sum of the pairs with the coefficients `s`. -/
def pairSum (cd : V → Fin 2 → Module.End ℂ F) (e : ℕ → V) (N : ℕ) (s : ℕ → ℂ) : Module.End ℂ F :=
  ∑ k ∈ Finset.range N, s k • pairAdd cd (e k)

/-- The adjoint of the sum of the pairs. -/
def pairRemoval (c : V → Fin 2 → Module.End ℂ F) (e : ℕ → V) (N : ℕ) (s : ℕ → ℂ) :
    Module.End ℂ F :=
  ∑ k ∈ Finset.range N, conj (s k) • pairRemove c (e k)

theorem isAdjoint_pairSum (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (s : ℕ → ℂ) :
    IsAdjoint b (pairSum cd e N s) (pairRemoval c e N s) :=
  IsAdjoint.sum _ fun k _ ↦ ((hb (e k) 0).symm.mul (hb (e k) 1).symm).smul (s k)

theorem mul_pairSum {A : Module.End ℂ F} (hA : ∀ v, A * pairAdd cd v = pairAdd cd v * A)
    (s : ℕ → ℂ) : A * pairSum cd e N s = pairSum cd e N s * A := by
  rw [pairSum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, smul_mul_assoc, hA]

section

variable (h : IsFermion cd c Ω) (he : Set.InjOn e (Set.Iio N))
include h he

omit [AddCommGroup F] [Module ℂ F] h in
theorem sum_ite_vertex {A : Type*} [AddCommMonoid A] [DecidableEq V] {j : ℕ} (hj : j < N)
    (f : ℕ → A) : ∑ k ∈ Finset.range N, (if e k = e j then f k else 0) = f j := by
  rw [Finset.sum_eq_single j (fun k hk hkj ↦ ite_eq_right fun h' ↦
    hkj (he (Finset.mem_range.1 hk) hj h')) fun h' ↦ absurd (Finset.mem_range.2 hj) h',
    ite_eq_left rfl]

/-- **The sum of the pairs commutes with the hopping terms** if its coefficients follow the phases
of the amplitudes. -/
theorem pairSum_mul_hopping {s t : ℕ → ℂ}
    (hs : ∀ k, k + 1 < N → t k * s (k + 1) + conj (t k) * s k = 0) :
    pairSum cd e N s * hopping cd c e N t = hopping cd c e N t * pairSum cd e N s := by
  classical
  have h1 : ∀ u, ∀ j < N, fermionHop cd c u (e j) * pairSum cd e N s =
      pairSum cd e N s * fermionHop cd c u (e j) +
        s j • (cd u 0 * cd (e j) 1 - cd u 1 * cd (e j) 0) := fun u j hj ↦ by
    rw [pairSum, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_smul_comm, smul_mul_assoc, fermionHop_mul_pairAdd h, smul_add, smul_ite,
      smul_zero, Finset.sum_add_distrib]
    rw [sum_ite_vertex he hj]
  rw [hopping, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k + 1 < N := by
    have := Finset.mem_range.1 hk
    omega
  have h2 : cd (e (k + 1)) 0 * cd (e k) 1 - cd (e (k + 1)) 1 * cd (e k) 0 =
      cd (e k) 0 * cd (e (k + 1)) 1 - cd (e k) 1 * cd (e (k + 1)) 0 := by
    rw [h.cd_cd (e (k + 1)) (e k) 0 1, h.cd_cd (e (k + 1)) (e k) 1 0]
    abel
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, h1 _ _ hk, h1 _ _ (by omega : k < N), h2,
    mul_smul_comm, mul_smul_comm, smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm,
    ← add_smul, hs k hk, zero_smul, add_zero]

/-- **The commutator of the pseudospin.** -/
theorem pairRemoval_mul_pairSum {s : ℕ → ℂ} (hs : ∀ k, ‖s k‖ = 1) :
    pairRemoval c e N s * pairSum cd e N s = pairSum cd e N s * pairRemoval c e N s +
      ∑ k ∈ Finset.range N, (1 - siteNumber cd c (e k)) := by
  classical
  have h1 : ∀ j ∈ Finset.range N, pairRemove c (e j) * pairSum cd e N s =
      pairSum cd e N s * pairRemove c (e j) + s j • (1 - siteNumber cd c (e j)) := fun j hj ↦ by
    rw [pairSum, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_smul_comm, smul_mul_assoc, pairRemove_mul_pairAdd h, smul_add, smul_ite,
      smul_zero, Finset.sum_add_distrib]
    rw [sum_ite_vertex he (Finset.mem_range.1 hj)]
  nth_rw 1 [pairRemoval]
  rw [pairRemoval, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [smul_mul_assoc, h1 j hj, smul_add, mul_smul_comm, smul_smul, mul_comm (conj (s j)),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hs, one_pow, Complex.ofReal_one, one_smul]

/-- Adding a pair with the pseudospin changes the total number by two. -/
theorem sum_siteNumber_mul_pairSum (s : ℕ → ℂ) :
    (∑ k ∈ Finset.range N, siteNumber cd c (e k)) * pairSum cd e N s =
      pairSum cd e N s * (∑ k ∈ Finset.range N, siteNumber cd c (e k)) +
        2 • pairSum cd e N s := by
  classical
  have h1 : ∀ w ∈ Finset.range N, (∑ k ∈ Finset.range N, siteNumber cd c (e k)) * pairAdd cd (e w) =
      pairAdd cd (e w) * (∑ k ∈ Finset.range N, siteNumber cd c (e k)) +
        2 • pairAdd cd (e w) := fun w hw ↦ by
    rw [Finset.sum_mul, Finset.mul_sum]
    simp only [siteNumber_mul_pairAdd h, Finset.sum_add_distrib, eq_comm (a := e w)]
    rw [sum_ite_vertex he (Finset.mem_range.1 hw) fun _ ↦ 2 • pairAdd cd (e w)]
  rw [pairSum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [mul_smul_comm, h1 w hw, smul_add, smul_mul_assoc, smul_comm (2 : ℕ)]

end

/-! ### The product of the pairs on every second link -/

/-- The coefficient of a pair at the vertex `k`: the phase of the paths of
`LGT.SpinHalfChain.pathPhase` turned back. -/
def pairPhase (t : ℕ → ℂ) (k : ℕ) : ℂ := conj (phase t k) ^ 2

/-- The coefficients of the pseudospin, with alternating signs. -/
def pseudoPhase (t : ℕ → ℂ) (k : ℕ) : ℂ := (-1) ^ k * pairPhase t k

theorem norm_pairPhase (t : ℕ → ℂ) (k : ℕ) : ‖pairPhase t k‖ = 1 := by
  rw [pairPhase, norm_pow, RCLike.norm_conj, norm_phase, one_pow]

theorem norm_pseudoPhase (t : ℕ → ℂ) (k : ℕ) : ‖pseudoPhase t k‖ = 1 := by
  rw [pseudoPhase, norm_mul, norm_pairPhase, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem pseudoPhase_succ (t : ℕ → ℂ) (k : ℕ) :
    t k * pseudoPhase t (k + 1) + conj (t k) * pseudoPhase t k = 0 := by
  have h1 := phase_mul t k
  have h2 := congrArg conj h1
  simp only [map_mul, Complex.conj_conj, map_neg, Complex.conj_ofReal] at h2
  have h3 : phase t k * conj (phase t k) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase, one_pow, Complex.ofReal_one]
  have h4 : phase t (k + 1) * conj (phase t (k + 1)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase, one_pow, Complex.ofReal_one]
  have h5 : t k * conj (phase t (k + 1)) ^ 2 = conj (t k) * conj (phase t k) ^ 2 := by
    generalize phase t k = x at *
    generalize phase t (k + 1) = y at *
    linear_combination (-(t k) * conj y ^ 2) * h3 + conj x * conj y * h1 - conj x * conj y * h2 +
      conj x ^ 2 * conj (t k) * h4
  rw [pseudoPhase, pseudoPhase, pairPhase, pairPhase, pow_succ]
  linear_combination (-(-1) ^ k) * h5

/-- **The product of the pairs** on the first `m` of the links `(0, 1)`, `(2, 3)`, …. -/
def dimers (cd : V → Fin 2 → Module.End ℂ F) (Ω : F) (e : ℕ → V) (t : ℕ → ℂ) : ℕ → F
  | 0 => Ω
  | m + 1 => (pairPhase t (2 * m) • pairAdd cd (e (2 * m)) +
      pairPhase t (2 * m + 1) • pairAdd cd (e (2 * m + 1))) (dimers cd Ω e t m)

section

variable (h : IsFermion cd c Ω) (he : Set.InjOn e (Set.Iio N))
include h he

theorem c_dimers (t : ℕ → ℂ) {m k : ℕ} (hm : 2 * m ≤ k) (hk : k < N) (a : Fin 2) :
    c (e k) a (dimers cd Ω e t m) = 0 := by
  induction m with
  | zero => exact h.vacuum _ _
  | succ m ih =>
    have hne : ∀ j < 2 * m + 2, e k ≠ e j := fun j hj h' ↦ by
      have := he hk (by omega : j < N) h'
      omega
    have h1 : ∀ j < 2 * m + 2, c (e k) a (pairAdd cd (e j) (dimers cd Ω e t m)) = 0 := fun j hj ↦ by
      rw [← mul_apply_eq_comp, c_mul_pairAdd_of_ne h (hne j hj), mul_apply_eq_comp,
        ih (by omega), map_zero]
    rw [dimers, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul,
      map_smul, h1 _ (by omega), h1 _ (by omega), smul_zero, smul_zero, add_zero]

/-- **The product of the pairs is annihilated by the pseudospin.** -/
theorem pairRemoval_dimers (t : ℕ → ℂ) {m : ℕ} (hm : 2 * m ≤ N) :
    pairRemoval c e N (pseudoPhase t) (dimers cd Ω e t m) = 0 := by
  classical
  induction m with
  | zero =>
    rw [pairRemoval, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LinearMap.smul_apply, pairRemove, mul_apply_eq_comp, dimers, h.vacuum, map_zero, smul_zero]
  | succ m ih =>
    have h1 : ∀ j, 2 * m ≤ j → j < 2 * m + 2 →
        pairRemoval c e N (pseudoPhase t) (pairAdd cd (e j) (dimers cd Ω e t m)) =
          conj (pseudoPhase t j) • dimers cd Ω e t m := fun j hj hj' ↦ by
      have h2 : pairRemoval c e N (pseudoPhase t) * pairAdd cd (e j) =
          pairAdd cd (e j) * pairRemoval c e N (pseudoPhase t) +
            conj (pseudoPhase t j) • (1 - siteNumber cd c (e j)) := by
        rw [pairRemoval, Finset.mul_sum, Finset.sum_mul]
        simp only [mul_smul_comm, smul_mul_assoc, pairRemove_mul_pairAdd h, smul_add, smul_ite,
          smul_zero, Finset.sum_add_distrib, eq_comm (a := e j)]
        rw [sum_ite_vertex he (by omega) fun k ↦
          conj (pseudoPhase t k) • (1 - siteNumber cd c (e j))]
      have h3 : siteNumber cd c (e j) (dimers cd Ω e t m) = 0 := by
        rw [siteNumber, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
          c_dimers h he t hj (by omega), c_dimers h he t hj (by omega), map_zero, map_zero,
          add_zero]
      rw [← mul_apply_eq_comp, h2, LinearMap.add_apply, mul_apply_eq_comp, ih (by omega), map_zero,
        zero_add, LinearMap.smul_apply, LinearMap.sub_apply, h3, one_apply_eq_self, sub_zero]
    have h4 : ∀ k, pairPhase t k * conj (pairPhase t k) = 1 := fun k ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pairPhase, one_pow, Complex.ofReal_one]
    rw [dimers, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul,
      map_smul, h1 _ le_rfl (by omega), h1 _ (by omega) (by omega), smul_smul, smul_smul,
      ← add_smul, pseudoPhase, pseudoPhase, map_mul, map_mul, mul_left_comm, h4, mul_left_comm, h4,
      map_pow, map_pow, map_neg, map_one, pow_succ, mul_one, mul_one, mul_neg, mul_one,
      add_neg_cancel, zero_smul]

end

/-! ### The states of the paths with pairs only -/

/-- A path without spins. -/
def IsPaired (s : ℕ → Site) : Prop := ∀ k, s k = .empty ∨ s k = .full

theorem IsPaired.spin {s : ℕ → Site} (hs : IsPaired s) (k : ℕ) : spin s k = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by rcases hs j with h1 | h1 <;> rw [h1] <;> rfl

theorem IsPaired.update {s : ℕ → Site} (hs : IsPaired s) (v : ℕ) :
    IsPaired (Function.update s v .full) := fun k ↦ by
  rcases eq_or_ne k v with rfl | hk
  · exact .inr (Function.update_self ..)
  · rw [Function.update_of_ne hk]
    exact hs k

section

variable (h : IsFermion cd c Ω)
include h

theorem pathState_succ {s : ℕ → Site} (hs : IsPaired s) (n : ℕ) :
    pathState cd Ω e (n + 1) s =
      if s n = .full then pairAdd cd (e n) (pathState cd Ω e n s) else pathState cd Ω e n s := by
  have h1 := state_eq_const h (e := e) (hs.spin n)
  rw [pathState, state, h1, hs.spin n]
  rcases hs n with h2 | h2
  · rw [h2, ite_eq_right (by simp), add, one_apply_eq_self, const_zero_zero]
  · rw [h2, ite_eq_left rfl, add, zpow_zero, one_smul, pair, mul_apply_eq_comp, lift_const,
      lift_const, const_zero_zero, pairAdd, mul_apply_eq_comp]

/-- **Adding a pair** to a path without spins. -/
theorem pathState_update {s : ℕ → Site} (hs : IsPaired s) {v : ℕ} (hv : s v = .empty) (n : ℕ) :
    pathState cd Ω e n (Function.update s v .full) =
      if v < n then pairAdd cd (e v) (pathState cd Ω e n s) else pathState cd Ω e n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pathState_succ h (hs.update v), pathState_succ h hs, ih]
    rcases lt_trichotomy v n with h1 | rfl | h1
    · rw [Function.update_of_ne h1.ne', ite_eq_left h1, ite_eq_left (by omega : v < n + 1)]
      split_ifs
      · rw [← mul_apply_eq_comp, pairAdd_mul_pairAdd h, mul_apply_eq_comp]
      · rfl
    · rw [Function.update_self, ite_eq_left rfl, ite_eq_right (lt_irrefl v),
        ite_eq_left (Nat.lt_succ_self v), hv, ite_eq_right (by simp)]
    · rw [Function.update_of_ne h1.ne, ite_eq_right (by omega : ¬v < n),
        ite_eq_right (by omega : ¬v < n + 1)]

omit h in
theorem pathPhase_update (t : ℕ → ℂ) {s : ℕ → Site} {v : ℕ} (hv : s v = .empty) (hvN : v < N) :
    pathPhase t N (Function.update s v .full) = phase t v ^ 2 * pathPhase t N s := by
  rw [pathPhase, pathPhase, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hvN),
    ← Finset.mul_prod_erase _ (fun k ↦ phase t k ^ (s k).number) (Finset.mem_range.2 hvN),
    Function.update_self, hv]
  simp only [Site.number, pow_zero, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit h in
theorem total_update {s : ℕ → Site} {v : ℕ} (hv : s v = .empty) (hvN : v < N) :
    total N (Function.update s v .full) = total N s + 2 := by
  rw [total, total, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hvN),
    ← Finset.add_sum_erase _ (fun k ↦ (s k).number) (Finset.mem_range.2 hvN),
    Function.update_self, hv]
  simp only [Site.number, zero_add]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- **The product of the pairs is a sum of states of paths with nonnegative coefficients**, up to
the phases of the paths: a linear form that is positive on these states is positive on it. -/
theorem pos_dimers (t : ℕ → ℂ) {m : ℕ} (hm : 2 * m ≤ N) {f : F →ₗ[ℂ] ℂ}
    (hf : ∀ s, IsPaired s → (∀ k, 2 * m ≤ k → s k = .empty) → total N s = 2 * m →
      0 < f (conj (pathPhase t N s) • pathState cd Ω e N s)) :
    0 < f (dimers cd Ω e t m) := by
  induction m generalizing f with
  | zero =>
    have h1 : IsPaired fun _ ↦ .empty := fun _ ↦ .inl rfl
    have h2 : ∀ n, pathState cd Ω e n (fun _ ↦ .empty) = Ω := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pathState_succ h h1, ite_eq_right (by simp), ih]
    have h3 := hf _ h1 (fun _ _ ↦ rfl) (Finset.sum_eq_zero fun _ _ ↦ rfl)
    rwa [h2, show pathPhase t N (fun _ ↦ .empty) = 1 from Finset.prod_eq_one fun _ _ ↦ pow_zero _,
      map_one, one_smul] at h3
  | succ m ih =>
    refine ih (by omega) (f := f ∘ₗ (pairPhase t (2 * m) • pairAdd cd (e (2 * m)) +
      pairPhase t (2 * m + 1) • pairAdd cd (e (2 * m + 1)))) fun s hs hs' hst ↦ ?_
    have h1 : ∀ j, 2 * m ≤ j → j < 2 * m + 2 → 0 < f (pairPhase t j • pairAdd cd (e j)
        (conj (pathPhase t N s) • pathState cd Ω e N s)) := fun j hj hj' ↦ by
      have h2 := hf _ (hs.update j) (fun k hk ↦ by
        rw [Function.update_of_ne (by omega), hs' k (by omega)])
        (by rw [total_update (hs' j hj) (by omega), hst]; ring)
      rwa [pathPhase_update t (hs' j hj) (by omega), pathState_update h hs (hs' j hj),
        ite_eq_left (by omega), map_mul, map_pow, ← pairPhase, mul_smul, ← map_smul] at h2
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      map_add]
    exact add_pos (h1 _ le_rfl (by omega)) (h1 _ (by omega) (by omega))

end

end

end SpinHalfChain

end LGT
