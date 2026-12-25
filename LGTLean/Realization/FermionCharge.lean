/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.GaussGenerator
import LGTLean.Net.OperatorFlow
import LGTLean.Realization.FermionBilinear
import LGTLean.Realization.FermionMatter
import LGTLean.Realization.RepresentativeFunctionsExp

/-!
# The colour charge of fermions

For fermions with colours `n` at a vertex (`LGT.FermionFock.matter`) the charge of a matrix `X` of
the Lie algebra of the gauge group is the one-body operator `Q(X) = ψ†Xψ`
(`LGT.FermionFock.oneBody`). It satisfies `[Q(X), ψ†] = ψ†X` and `[Q(X), ψ] = -Xψ`, represents the
commutators of matrices, commutes with the fermion parity, and generates the gauge
transformations: `d/dt Θ_{γ(t)} = Θ_{γ(t)} iQ(T)` if `D(γ(t)) = exp(itT)`.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 311–325 (`chargedef`, `NAcharge`).

## Main results

* `LGT.FermionFock.isGenerator_oneBody` — the charge in the sense of the Gauss law.
* `LGT.FermionFock.oneBody_mul_oneBody_sub` — `[ψ†Xψ, ψ†Yψ] = ψ†[X, Y]ψ`.
* `LGT.FermionFock.oneBody_one_mem_invariants` — the number of fermions is gauge invariant.
* `LGT.FermionFock.commute_hop_hop`, `LGT.FermionFock.hop_ne_zero` — products of hops `ψ†_i ψ_j`.
* `LGT.FermionFock.isFlowGenerator_charge` — the charge generates the gauge transformations.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- `ψ†_i ψ_j ψ_a = ψ_a ψ†_i ψ_j - δ_{ia} ψ_j`. -/
theorem cdag_mul_c_mul_c (i j a : n) :
    cdag i * c j * c a = c a * (cdag i * c j) - if a = i then c j else 0 := by
  have h1 : c j * c a = -(c a * c j) := eq_neg_of_add_eq_zero_left (c_c j a)
  have h2 : cdag i * c a = (if a = i then 1 else 0) - c a * cdag i :=
    eq_sub_of_add_eq' (c_cdag a i)
  rw [mul_assoc, h1, mul_neg, ← mul_assoc, h2, sub_mul, neg_sub, mul_assoc]
  split_ifs <;> simp

omit [Fintype n] in
/-- `ψ†_i ψ_j` commutes with `ψ_k` for `k ≠ i`. -/
theorem commute_c_hop {i j k : n} (h : k ≠ i) : Commute (c k) (cdag i * c j) := by
  have h1 := cdag_mul_c_mul_c i j k
  rw [ite_eq_right h, sub_zero] at h1
  exact h1.symm

omit [Fintype n] in
/-- `ψ†_i ψ_j` commutes with `ψ†_k` for `k ≠ j`. -/
theorem commute_cdag_hop {i j k : n} (h : k ≠ j) : Commute (cdag k) (cdag i * c j) := by
  have h1 := cdag_mul_c_mul_cdag i j k
  rw [ite_eq_right h.symm, add_zero] at h1
  exact h1.symm

omit [Fintype n] in
/-- Two hops commute if the final colour of neither is the initial one of the other. -/
theorem commute_hop_hop {i j k l : n} (h1 : i ≠ l) (h2 : j ≠ k) :
    Commute (cdag i * c j) (cdag k * c l) :=
  (commute_cdag_hop h1).mul_left (commute_c_hop h2)

omit [Fintype n] in
/-- A hop between distinct colours has square zero. -/
theorem hop_mul_self {i j : n} (h : j ≠ i) : cdag i * c j * (cdag i * c j) = 0 := by
  rw [mul_assoc, (commute_c_hop h).eq, mul_assoc, c_mul_self, mul_zero, mul_zero]

omit [Fintype n] in
/-- **A hop from an occupied to an empty colour does not annihilate the state.** -/
theorem hop_ne_zero {i j : n} {x : Fock n} (hx : x ≠ 0) (hi : c i x = 0)
    (hj : cdag j x = 0) : cdag i (c j x) ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun (c_cdag_self i) (c j x)
  have h2 := LinearMap.congr_fun (c_c i j) x
  have h3 := LinearMap.congr_fun (c_cdag_self j) x
  simp only [LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self, LinearMap.zero_apply,
    h, hi, hj, map_zero, zero_add, add_zero] at h1 h2 h3
  rw [h2, map_zero] at h1
  rw [← h1, map_zero] at h3
  exact hx h3.symm

/-- **The commutator of the charge with an annihilation operator**:
`[ψ†qψ, ψ_a] = -Σ_b q_{ab} ψ_b`. -/
theorem oneBody_mul_c (q : Matrix n n ℂ) (a : n) :
    oneBody q * c a = c a * oneBody q - ∑ b, q a b • c b := by
  simp only [oneBody_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    cdag_mul_c_mul_c, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
  congr 1
  rw [Finset.sum_comm]
  simp

/-- **The one-body operator of `X` is the colour charge of `X`**: `[Q, ψ†] = ψ†X` and
`[Q, ψ] = -Xψ`. Source: arXiv:1409.3085v2, lines 311–325. -/
theorem isGenerator_oneBody {G : Type*} [Group G] (D : G →* Matrix n n ℂ) (X : Matrix n n ℂ) :
    (matter D).IsGenerator X (oneBody X) where
  ψdag a := by
    refine (sub_eq_of_eq_add' (oneBody_mul_cdag X a)).trans ?_
    simp [Matrix.vecMul, dotProduct, liftMatrix_apply, Algebra.algebraMap_eq_smul_one, matter]
  ψ a := by
    refine (sub_eq_of_eq_add' ((oneBody_mul_c X a).trans (sub_eq_add_neg _ _))).trans ?_
    simp [Matrix.mulVec, dotProduct, liftMatrix_apply, Algebra.algebraMap_eq_smul_one, matter]

/-- **The colour charges represent the commutators of matrices**:
`[ψ†Xψ, ψ†Yψ] = ψ†[X, Y]ψ`. -/
theorem oneBody_mul_oneBody_sub (X Y : Matrix n n ℂ) :
    oneBody X * oneBody Y - oneBody Y * oneBody X = oneBody (X * Y - Y * X) := by
  have h : ∀ a b, oneBody X * (cdag a * c b) - cdag a * c b * oneBody X =
      ∑ i, X i a • (cdag i * c b) - ∑ j, X b j • (cdag a * c j) := fun a b ↦ by
    rw [← mul_assoc, oneBody_mul_cdag, add_mul, mul_assoc (cdag a), oneBody_mul_c, mul_sub,
      mul_assoc (cdag a), Finset.sum_mul, Finset.mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm]
    abel
  have h' : oneBody X * oneBody Y - oneBody Y * oneBody X =
      ∑ a, ∑ b, Y a b • (∑ i, X i a • (cdag i * c b) - ∑ j, X b j • (cdag a * c j)) := by
    simp only [← h, oneBody_apply Y, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, smul_sub, Finset.sum_sub_distrib]
  rw [h', map_sub, oneBody_apply, oneBody_apply]
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Finset.sum_smul]
  congr 1
  · rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [mul_comm (Y _ _)]
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- The colour charge commutes with the fermion parity. -/
theorem commute_oneBody_parity (X : Matrix n n ℂ) : Commute (oneBody X) (parity (n := n)) := by
  rw [oneBody_apply]
  refine Commute.sum_left _ _ _ fun a _ ↦ Commute.sum_left _ _ _ fun b _ ↦
    Commute.smul_left ?_ _
  rw [Commute, SemiconjBy, mul_assoc, ← neg_eq_iff_eq_neg.2 (parity_anticomm_c b), mul_neg,
    ← mul_assoc, ← neg_mul, ← neg_eq_iff_eq_neg.2 (parity_anticomm_cdag a), neg_neg, mul_assoc]

/-- **The colour charge transforms in the adjoint representation**:
`Λ(M) (ψ†qψ) = (ψ†MqNψ) Λ(M)` for `N` the inverse of `M`. -/
theorem secondQ_mul_oneBody {M N : Matrix n n ℂ} (h : N * M = 1) (q : Matrix n n ℂ) :
    secondQ M * oneBody q = oneBody (M * q * N) * secondQ M := by
  have h1 : ∀ a b, secondQ M * (cdag a * c b) =
      (∑ i, ∑ j, (M i a * N b j) • (cdag i * c j)) * secondQ M := fun a b ↦ by
    rw [← mul_assoc, secondQ_mul_cdag, mul_assoc, secondQ_mul_c h, ← mul_assoc]
    simp only [Finset.sum_mul_sum, smul_mul_smul_comm]
  have h2 : secondQ M * oneBody q =
      (∑ a, ∑ b, q a b • ∑ i, ∑ j, (M i a * N b j) • (cdag i * c j)) * secondQ M := by
    simp only [oneBody_apply, Finset.mul_sum, mul_smul_comm, h1]
    simp only [Finset.sum_mul, smul_mul_assoc]
  rw [h2]
  congr 1
  simp only [oneBody_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  calc _ = ∑ a, ∑ i, ∑ b, ∑ j, (q a b * (M i a * N b j)) • (cdag i * c j) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, (q a b * (M i a * N b j)) • (cdag i * c j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ b, ∑ a, (q a b * (M i a * N b j)) • (cdag i * c j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = _ := by
        simp only [mul_left_comm (q _ _), mul_assoc]

/-- The number of fermions `ψ†ψ = Σ_a ψ†_a ψ_a` is gauge invariant, so that the mass terms are
elements of `LGT.Matter.invariants`. -/
theorem oneBody_one_mem_invariants {G : Type*} [Group G] (D : G →* Matrix n n ℂ) :
    oneBody (1 : Matrix n n ℂ) ∈ (matter D).invariants := by
  refine (Matter.mem_invariants_iff _).2 fun g ↦ ?_
  have h1 : D g⁻¹ * D g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : D g * D g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h := secondQ_mul_oneBody h1 1
  rwa [Matrix.mul_one, h2] at h

/-- **The colour charge generates the gauge transformations of the fermions**: if
`D(γ(t)) = exp(itT)`, then `d/dt Θ_{γ(t)} x = Θ_{γ(t)} (i ψ†Tψ x)` on the Fock space, that is
`Θ = e^{iα·Q}`. Source: arXiv:1409.3085v2, lines 311–325. -/
theorem isFlowGenerator_charge {G : Type*} [Group G] {D : G →* Matrix n n ℂ} {T : Matrix n n ℂ}
    {γ : ℝ → G} (h : RepFunctions.IsOneParameter D T γ) :
    IsFlowGenerator (fun t ↦ ((matter D).charge (γ t) : Module.End ℂ (Fock n)))
      (Complex.I • oneBody T) := by
  have hγ : ∀ t, ((matter D).charge (γ t) : Module.End ℂ (Fock n)) = secondQ (D (γ t)) :=
    fun t ↦ rfl
  simp only [hγ]
  have hone : ∀ M : Matrix n n ℂ, secondQ M (1 : Fock n) = 1 := fun M ↦ by
    rw [secondQ_apply, map_one]
  have hcdag : ∀ (M : Matrix n n ℂ) (a : n) (x : Fock n),
      secondQ M (cdag a x) = ∑ b, M b a • cdag b (secondQ M x) := fun M a x ↦ by
    have := LinearMap.congr_fun (secondQ_mul_cdag M a) x
    simpa [mul_apply_eq_comp, LinearMap.sum_apply] using this
  intro x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    simpa [hone, oneBody_apply_one] using HasCurveDeriv.const (r • (1 : Fock n))
  | add x y hx hy => simpa only [map_add] using hx.add hy
  | ι_mul x m hx =>
    have hstep : ∀ a, HasCurveDeriv (fun t ↦ secondQ (D (γ t)) (cdag a x))
        fun t ↦ secondQ (D (γ t)) ((Complex.I • oneBody T) (cdag a x)) := fun a ↦ by
      have key := HasCurveDeriv.sum Finset.univ fun b _ ↦
        HasCurveDeriv.smul (RepFunctions.hasDerivAt_exp_apply T b a) (hx.map (cdag b))
      simp only [← h.apply] at key
      have h1 : ∀ t, secondQ (D (γ t)) ((Complex.I • oneBody T) (cdag a x)) =
          ∑ b, ((D (γ t) * (Complex.I • T)) b a • cdag b (secondQ (D (γ t)) x) +
            D (γ t) b a • cdag b (secondQ (D (γ t)) ((Complex.I • oneBody T) x))) := fun t ↦ by
        have h2 := LinearMap.congr_fun (oneBody_mul_cdag T a) x
        simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.smul_apply] at h2
        simp only [LinearMap.smul_apply, h2, map_smul, map_add, map_sum, hcdag, smul_add,
          Finset.sum_add_distrib, Finset.smul_sum]
        rw [add_comm]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [smul_smul, ← Finset.sum_smul, Matrix.mul_apply, Matrix.smul_apply,
            smul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun c _ ↦ by ring
        · exact Finset.sum_congr rfl fun b _ ↦ smul_comm _ _ _
      simp only [h1, hcdag]
      exact key
    have := HasCurveDeriv.sum Finset.univ fun a _ ↦ (hstep a).map (LinearMap.lsmul ℂ (Fock n) (m a))
    have hm : CliffordAlgebra.ι (0 : QuadraticForm ℂ (n → ℂ)) m * x = ∑ a, m a • cdag a x :=
      ι_mul_eq_sum_cdag m x
    rw [hm]
    simpa only [map_sum, map_smul, LinearMap.lsmul_apply] using this

end FermionFock

end LGT

end
