/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.StaggeredFermion
import QICLean.Analysis.Exponential.KroneckerExponential
import QICLean.Analysis.Isometry.CoisometricCompression

/-!
# The exponential of a fermion bilinear

For fermions with colours `n` and a matrix `q`, the one-body operator
`ψ†qψ = Σ_{ab} q_{ab} ψ†_a ψ_b` (`LGT.FermionFock.oneBody`) is the derivation of the Fock space
`Λ(ℂⁿ)` extending `q`: `[ψ†qψ, ψ†_a] = Σ_b q_{ba} ψ†_b` and `ψ†qψ |Ω⟩ = 0`. Its exponential is the
second quantization of `e^q`:

`e^{ψ†qψ} = Λ(e^q)`.

The Fock space carries no norm, so the exponential is taken of the matrix of `ψ†qψ` in a basis of
the Fock space (any basis, through `LinearMap.toMatrixAlgEquiv`), where `NormedSpace.exp` is the
matrix exponential. The proof: the matrix `V` with entries `V_{s,(a,t)} = (ψ†_a)_{st}` intertwines
`ψ†qψ` with `q ⊗ 1 + 1 ⊗ ψ†qψ`, so it intertwines their exponentials
(`Matrix.mul_exp_eq_exp_mul_of_mul_eq`), and `e^{q ⊗ 1 + 1 ⊗ X} = e^q ⊗ e^X`
(`Matrix.exp_kronecker_sum`). Hence `e^{ψ†qψ} ψ†_a = Σ_b (e^q)_{ba} ψ†_b e^{ψ†qψ}`, the law of
`Λ(e^q)` (`LGT.FermionFock.secondQ_mul_cdag`), and an operator is determined by this law and its
value on the vacuum.

The matrix statement `LGT.FermionFock.exp_mul_eq_of_mul_eq` (if `X C_a = C_a X + Σ_b q_{ba} C_b`
then `e^X C_a = Σ_b (e^q)_{ba} C_b e^X`) mentions no fermions; it belongs beside
`Matrix.exp_kronecker_sum` in QICLean and is stated here until it moves there.

With `D(g) = e^{iq}` this writes the gauge transformation of the staggered site as the source
does: `Θ_g = e^{iψ†qψ} det(D(g⁻¹))^N`.

Source: Zohar and Burrello, arXiv:1409.3085v2, `LGT.tex`, Proposition 1 (lines 165–175, the
operator `Θ^{Q,j}_g = e^{iψ†_a q_{ab}(g) ψ_b} det(g⁻¹)^N` with `q(g) = -i log D(g)`) and its
proof (lines 177–221, ending with `Θ̃ ψ†_a Θ̃† = ψ†_b (e^{iq})_{ba}`). The source takes `q` to be
a logarithm of `D(g)`; here `q` is any matrix with `D(g) = e^{iq}`.

## Main definitions

* `LGT.FermionFock.oneBody` — the one-body operator `ψ†qψ`.

## Main results

* `LGT.FermionFock.oneBody_mul_cdag` — `[ψ†qψ, ψ†_a] = Σ_b q_{ba} ψ†_b`.
* `LGT.FermionFock.oneBody_apply_one` — `ψ†qψ |Ω⟩ = 0`.
* `LGT.FermionFock.toMatrixAlgEquiv_secondQ_exp` — `Λ(e^q) = e^{ψ†qψ}`, in any basis.
* `LGT.FermionFock.toMatrixAlgEquiv_staggeredMatter_charge` — Proposition 1:
  `Θ_g = det(D(g⁻¹))^N e^{iψ†qψ}` when `D(g) = e^{iq}`.
-/

open Matrix CliffordAlgebra NormedSpace
open scoped Kronecker

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The one-body operator -/

/-- **The one-body operator** `ψ†qψ = Σ_{ab} q_{ab} ψ†_a ψ_b` of a matrix `q`, linear in `q`.
Source: arXiv:1409.3085v2, line 170. -/
def oneBody : Matrix n n ℂ →ₗ[ℂ] Module.End ℂ (Fock n) where
  toFun q := ∑ a, ∑ b, q a b • (cdag a * c b)
  map_add' q q' := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z q := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem oneBody_apply (q : Matrix n n ℂ) :
    oneBody q = ∑ a, ∑ b, q a b • (cdag a * c b) :=
  rfl

omit [Fintype n] in
/-- `ψ†_i ψ_j ψ†_a = ψ†_a ψ†_i ψ_j + δ_{ja} ψ†_i`. -/
theorem cdag_mul_c_mul_cdag (i j a : n) :
    cdag i * c j * cdag a = cdag a * (cdag i * c j) + if j = a then cdag i else 0 := by
  have h1 : c j * cdag a = (if j = a then 1 else 0) - cdag a * c j :=
    eq_sub_of_add_eq (c_cdag j a)
  have h2 : cdag i * cdag a = -(cdag a * cdag i) := eq_neg_of_add_eq_zero_left (cdag_cdag i a)
  rw [mul_assoc, h1, mul_sub, ← mul_assoc (cdag i), h2, neg_mul, sub_neg_eq_add, mul_assoc,
    add_comm]
  split_ifs <;> simp

/-- **The commutator with a creation operator**: `[ψ†qψ, ψ†_a] = Σ_b q_{ba} ψ†_b`, the
infinitesimal form of `LGT.FermionFock.secondQ_mul_cdag`. -/
theorem oneBody_mul_cdag (q : Matrix n n ℂ) (a : n) :
    oneBody q * cdag a = cdag a * oneBody q + ∑ b, q b a • cdag b := by
  simp only [oneBody_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    cdag_mul_c_mul_cdag, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq']
  simp

/-- **The one-body operator annihilates the vacuum**: `ψ†qψ |Ω⟩ = 0`. -/
theorem oneBody_apply_one (q : Matrix n n ℂ) : oneBody q 1 = 0 := by
  have h : ∀ b : n, c b (1 : Fock n) = 0 := fun b ↦ contractLeft_one (Q := 0) _
  simp [oneBody_apply, LinearMap.sum_apply, h]

/-! ### Operators with the transformation law of a second quantization -/

/-- `ι(m) x = Σ_a m_a ψ†_a x`. -/
theorem ι_mul_eq_sum_cdag (m : n → ℂ) (x : Fock n) :
    ExteriorAlgebra.ι ℂ m * x = ∑ a, m a • cdag a x := by
  conv_lhs => rw [pi_eq_sum_univ m]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, cdag_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 3
  ext j
  simp [Pi.single_apply, eq_comm]

/-- **An operator that fixes the vacuum and moves past `ψ†_a` as `Λ(M)` does is `Λ(M)`**: the
Fock space is generated from the vacuum by the creation operators. -/
theorem eq_secondQ_of_mul_cdag {E : Module.End ℂ (Fock n)} {M : Matrix n n ℂ} (h1 : E 1 = 1)
    (h : ∀ a, E * cdag a = (∑ b, M b a • cdag b) * E) : E = secondQ M := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, secondQ_apply, map_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul x m hx =>
    change E (ExteriorAlgebra.ι ℂ m * x) = secondQ M (ExteriorAlgebra.ι ℂ m * x)
    simp only [ι_mul_eq_sum_cdag, map_sum, map_smul, ← Module.End.mul_apply, h,
      secondQ_mul_cdag]
    simp only [Module.End.mul_apply, hx]

/-! ### The exponential -/

/-- If `X C_a = C_a X + Σ_b q_{ba} C_b`, then `e^X C_a = Σ_b (e^q)_{ba} C_b e^X`: the matrix with
entries `V_{s,(a,t)} = (C_a)_{st}` intertwines `X` with `q ⊗ 1 + 1 ⊗ X`. -/
theorem exp_mul_eq_of_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (C : n → Matrix ι ι ℂ) (q : Matrix n n ℂ) (h : ∀ a, X * C a = C a * X + ∑ b, q b a • C b)
    (a : n) : exp X * C a = (∑ b, exp q b a • C b) * exp X := by
  let V : Matrix ι (n × ι) ℂ := Matrix.of fun s p ↦ C p.1 s p.2
  have hV : V * (q ⊗ₖ (1 : Matrix ι ι ℂ) + (1 : Matrix n n ℂ) ⊗ₖ X) = X * V := by
    ext s ⟨a, t⟩
    have h' := congrFun (congrFun (h a) s) t
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul] at h'
    simp only [V, Matrix.mul_apply, Matrix.add_apply, kronecker_apply, Matrix.one_apply,
      Matrix.of_apply, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h', add_comm]
    conv_lhs => arg 1; rw [Fintype.sum_eq_single a fun b hb ↦ by simp [hb]]
    simp only [ite_true, one_mul, mul_comm (C _ s t)]
  have hexp := Matrix.mul_exp_eq_exp_mul_of_mul_eq V _ X hV
  rw [Matrix.exp_kronecker_sum] at hexp
  ext s t
  have h' := congrFun (congrFun hexp s) (a, t)
  simp only [V, Matrix.mul_apply, kronecker_apply, Matrix.of_apply, Fintype.sum_prod_type] at h'
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    ← h']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Module.Basis ι ℂ (Fock n))

/-- **The exponential of the one-body operator is the second quantization of the exponential**:
`Λ(e^q) = e^{ψ†qψ}`, in the matrices of any basis of the Fock space. Source: arXiv:1409.3085v2,
lines 165–175 and 219–221. -/
theorem toMatrixAlgEquiv_secondQ_exp (q : Matrix n n ℂ) :
    LinearMap.toMatrixAlgEquiv v (secondQ (exp q)) =
      exp (LinearMap.toMatrixAlgEquiv v (oneBody q)) := by
  set τ := LinearMap.toMatrixAlgEquiv v
  rw [← τ.apply_symm_apply (exp (τ (oneBody q)))]
  congr 1
  symm
  refine eq_secondQ_of_mul_cdag ?_ fun a ↦ ?_
  · let P : Module.End ℂ (Fock n) :=
      Algebra.linearMap ℂ (Fock n) ∘ₗ (ExteriorAlgebra.algebraMapInv : Fock n →ₐ[ℂ] ℂ).toLinearMap
    have hP : oneBody q * P = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      simp only [P, Module.End.mul_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
        Algebra.algebraMap_eq_smul_one, map_smul, oneBody_apply_one, smul_zero,
        LinearMap.zero_apply]
    have hτ : τ P * 0 = τ (oneBody q) * τ P := by rw [mul_zero, ← map_mul, hP, map_zero]
    have h := Matrix.mul_exp_eq_exp_mul_of_mul_eq (τ P) 0 (τ (oneBody q)) hτ
    rw [exp_zero, mul_one] at h
    have h' := congrArg (fun K ↦ τ.symm K 1) h
    simp only [map_mul, AlgEquiv.symm_apply_apply, Module.End.mul_apply] at h'
    have hP1 : P 1 = 1 := by simp [P]
    rw [hP1] at h'
    exact h'.symm
  · have h := exp_mul_eq_of_mul_eq (τ (oneBody q)) (fun a ↦ τ (cdag a)) q (fun a ↦ by
      simp only [← map_mul, oneBody_mul_cdag, map_add, map_sum, map_smul]) a
    have h' := congrArg τ.symm h
    simpa only [map_mul, map_sum, map_smul, AlgEquiv.symm_apply_apply] using h'

/-! ### Proposition 1 -/

section Staggered

variable {n : Type*} [Fintype n] [LinearOrder n] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (v : Module.Basis ι ℂ (Fock n)) {G : Type*} [Group G] (D : G →* Matrix n n ℂ) (N : ℕ)

/-- **Proposition 1**: when `D(g) = e^{iq}`, the gauge transformation of the staggered site is
`Θ_g = e^{iψ†qψ} det(D(g⁻¹))^N`, in the matrices of any basis of the Fock space. Source:
arXiv:1409.3085v2, lines 165–175. -/
theorem toMatrixAlgEquiv_staggeredMatter_charge (g : G) (q : Matrix n n ℂ)
    (hq : D g = exp (Complex.I • q)) :
    LinearMap.toMatrixAlgEquiv v ((staggeredMatter D N).charge g : Module.End ℂ (Fock n)) =
      (D g⁻¹).det ^ N • exp (Complex.I • LinearMap.toMatrixAlgEquiv v (oneBody q)) := by
  rw [staggeredMatter_charge, map_smul, hq, toMatrixAlgEquiv_secondQ_exp, map_smul, map_smul]

end Staggered

end FermionFock

end LGT
