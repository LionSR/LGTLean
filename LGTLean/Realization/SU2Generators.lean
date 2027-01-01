/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasisGenerators
import LGTLean.Realization.SU2Normalization
import Mathlib.RingTheory.Derivation.Lie
import QICLean.Algebra.SpinCover.Basic

/-!
# The left and right generators of the `SU(2)` link in the representation basis

On the link of `SU(2)` in the representation basis (`LGT.RepBasis.Space`, the block `k` carrying
spin `j = k/2`, untruncated on finitely supported wave functions or truncated at `J_max`) the left
and right translations act by `Ψ_k ↦ rep_k(g⁻¹)ᵀ Ψ_k` and `Ψ_k ↦ Ψ_k rep_k(g)ᵀ`. Their generators
are `Lgen` and `Rgen` of the source (arXiv:1409.3085v2, lines 535–552):
`L_a Ψ_k = -(T^{k/2}_a)ᵀ Ψ_k` and `R_a Ψ_k = Ψ_k (T^{k/2}_a)ᵀ`, where `T^{k/2}_a` are the generators
of spin `k/2` (`LGT.SU2Irreps.leftGen`, `LGT.SU2Irreps.rightGen`).

The generators of spin `k/2` are the images `drep k (σ_a / 2)` of the generators of the defining
representation under the infinitesimal representation `drep k`, the matrix of the derivation
`p ↦ Σ_i (Mᵀ x)_i ∂_i p` of the polynomials of degree `k`, which is the derivative of the
substitution action `rep k` (`LGT.SU2Irreps.drep`). This file proves:

* `drep k` is a homomorphism of Lie algebras and `drep 1 M = M`;
* **the commutation relations** (`algebra`, lines 113–120): `[L_a, L_b] = i ε_{abc} L_c`,
  `[R_a, R_b] = i ε_{abc} R_c`, `[L_a, R_b] = 0` (`LGT.SU2Irreps.leftGen_mul_sub`,
  `LGT.SU2Irreps.rightGen_mul_sub`, `LGT.SU2Irreps.commute_leftGen_rightGen`);
* **the Casimir** (line 416): `L² = R² = Σ_j j (j + 1) Π_j`, the sum running over the kept spins
  (`LGT.SU2Irreps.sum_leftGen_mul_self`, `LGT.SU2Irreps.sum_rightGen_mul_self`), from
  `Σ_a (T^j_a)² = j (j + 1)` on every block (`LGT.SU2Irreps.sum_spinGen_mul_self`), which is
  Euler's identity for homogeneous polynomials;
* **the relations with the link variable** (`generators`, lines 122–128):
  `[L_a, U_{mm'}] = -Σ_k (T_a)_{mk} U_{km'}` and `[R_a, U_{mm'}] = Σ_k U_{mk} (T_a)_{km'}`, with
  `T_a = σ_a / 2` (`LGT.SU2Irreps.leftGen_comm_U`, `LGT.SU2Irreps.rightGen_comm_U`), from the
  infinitesimal equivariance of the Clebsch–Gordan maps `Φ_m` and `Ψ_m`.

All of these hold for every cutoff `N = 2 J_max`, with the generators truncated to the kept
blocks (the cutoff is an element of `ℕ∞`, and `N = ⊤` is the untruncated link). In particular
the relations with the link variable hold exactly for every truncation of the link variable to
pairs of kept blocks (`LGT.SU2Irreps.leftGen_comm_U_restrict`,
`LGT.SU2Irreps.rightGen_comm_U_restrict`), on the whole link space and with no exception at the
top spin `J_max`, as the source asserts (lines 569–573: the truncated link variable keeps "all
the required transformation properties"). These relations are linear in the link variable and
hold pair of blocks by pair of blocks; what the truncation breaks at the top spins is the
unitarity of the link variable, `Tr(U† U)`, recorded in `docs/paper-gaps/zb14_truncated_trace.tex`.

**Scope restriction (normalization and basis):** the blocks are written in the monomial bases of
`LGT.SU2Irreps.coupling`, which are not orthonormal, so the block generators `T^{k/2}_a` are
similar, by the diagonal change of basis to the Wigner bases (`LGT.SU2Irreps.wigner`), to the
Hermitian generators of the source, not equal to them; on spin `½` they are `σ_a / 2` exactly. The
commutation relations, the Casimir and the relations with the link variable are invariant under
this change of basis. See `docs/paper-gaps/su2_monomial_coupling.tex`.

Like the rest of `LGT.SU2Irreps`, the infinitesimal representation mentions no gauge theory and
moves to QICLean with it.

## Main definitions

* `LGT.SU2Irreps.dsubst` — the infinitesimal substitution, a derivation of the polynomials.
* `LGT.SU2Irreps.drep` — the infinitesimal representation on degree `k`.
* `LGT.SU2Irreps.spinGen` — the generators `T^{k/2}_a` of spin `k/2`.
* `LGT.SU2Irreps.leftGen`, `LGT.SU2Irreps.rightGen` — the generators of the link with cutoff `N`.

## Main results

* `LGT.SU2Irreps.spinGen_mul_sub`, `LGT.SU2Irreps.sum_spinGen_mul_self` — `su(2)` and the Casimir
  on every block.
* `LGT.SU2Irreps.leftGen_mul_sub`, `LGT.SU2Irreps.rightGen_mul_sub`,
  `LGT.SU2Irreps.commute_leftGen_rightGen` — the commutation relations.
* `LGT.SU2Irreps.sum_leftGen_mul_self`, `LGT.SU2Irreps.sum_rightGen_mul_self`,
  `LGT.SU2Irreps.sum_leftGen_mul_self_eq` — `L² = R² = Σ_j j (j + 1) Π_j`.
* `LGT.SU2Irreps.leftGen_comm_U`, `LGT.SU2Irreps.rightGen_comm_U`,
  `LGT.SU2Irreps.leftGen_comm_U_restrict`, `LGT.SU2Irreps.rightGen_comm_U_restrict` — the
  relations with the link variable, untruncated and truncated.
-/

open MvPolynomial
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

/-! ### The infinitesimal substitution -/

/-- **The infinitesimal substitution** `p ↦ Σ_i (A x)_i ∂_i p`, the derivation of the polynomials
with `x_i ↦ Σ_j A_{ij} x_j`: the derivative at `s = 0` of the substitution `p(x) ↦ p(x + s A x)`
(`LGT.SU2Irreps.subst (1 + s A)`). -/
def dsubst (A : Matrix (Fin 2) (Fin 2) ℂ) : Derivation ℂ Poly Poly :=
  mkDerivation ℂ (linX A)

@[simp]
theorem dsubst_X (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : dsubst A (X i) = linX A i :=
  mkDerivation_X ℂ _ i

/-- The infinitesimal substitution as a first-order differential operator. -/
theorem dsubst_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (p : Poly) :
    dsubst A p = ∑ i, linX A i * pderiv i p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [derivation_C]
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [Derivation.leibniz, hp, dsubst_X, smul_eq_mul, smul_eq_mul]
    fin_cases n <;> simp [Fin.sum_univ_two, pderiv_X] <;> ring

theorem linX_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    linX (c • A) i = c • linX A i := by
  simp [linX, smul_smul]

theorem linX_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    linX (A - B) i = linX A i - linX B i := by
  simp [linX, sub_smul, Finset.sum_sub_distrib]

theorem dsubst_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : dsubst (c • A) = c • dsubst A :=
  derivation_ext fun i ↦ by simp [linX_smul]

theorem dsubst_linX (A B : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    dsubst A (linX B i) = linX (B * A) i := by
  conv_lhs => rw [linX, map_sum]
  simp only [Derivation.map_smul, dsubst_X]
  exact Matrix.sum_smul_sum_smul B A X i

/-- **The bracket of two infinitesimal substitutions**: `[D_A, D_B] = D_{BA - AB}`, the
infinitesimal form of `subst A ∘ subst B = subst (B A)` (`LGT.SU2Irreps.subst_mul`). -/
theorem dsubst_comm (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅dsubst A, dsubst B⁆ = dsubst (B * A - A * B) :=
  derivation_ext fun i ↦ by
    rw [Derivation.commutator_apply, dsubst_X, dsubst_X, dsubst_X, dsubst_linX, dsubst_linX,
      linX_sub]

/-- The infinitesimal substitution preserves every degree. -/
theorem mapsDeg_dsubst (A : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    MapsDeg k k (dsubst A).toLinearMap := fun p hp ↦ by
  rw [Derivation.coeFn_coe, dsubst_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  rcases k with _ | k
  · rw [pderiv_eq_zero_of_isHomogeneous_zero hp, mul_zero]
    exact isHomogeneous_zero _ _ _
  · simpa [add_comm] using (isHomogeneous_linX A i).mul (hp.pderiv (i := i))

/-! ### The generators of the representations of spin `k/2` -/

/-- **The infinitesimal representation** on degree `k`, spin `k/2`: the matrix of
`p ↦ D_{Mᵀ} p` in the monomial basis, the derivative of `LGT.SU2Irreps.rep k (1 + s M)` at
`s = 0`. -/
def drep (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  mat k k (dsubst Mᵀ).toLinearMap

/-- **`drep k` is a homomorphism of Lie algebras**: `[drep M, drep N] = drep [M, N]`. -/
theorem drep_mul_sub (k : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    drep k M * drep k N - drep k N * drep k M = drep k (M * N - N * M) := by
  rw [drep, drep, ← mat_comp (mapsDeg_dsubst _ k), ← mat_comp (mapsDeg_dsubst _ k), ← mat_sub,
    drep]
  congr 1
  refine LinearMap.ext fun p ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  rw [← Derivation.commutator_apply, dsubst_comm, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul]

theorem drep_smul (k : ℕ) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    drep k (c • M) = c • drep k M := by
  rw [drep, Matrix.transpose_smul, dsubst_smul, Derivation.coe_smul_linearMap, mat_smul, drep]

/-- On spin `½` the infinitesimal representation is the identity, as `rep 1 M = M`. -/
theorem drep_spinHalf (M : Matrix (Fin 2) (Fin 2) ℂ) : drep 1 M = M := by
  ext a b
  have hb : mono 1 b = X b := by fin_cases b <;> simp [mono, expo, X]
  rw [drep, mat_apply, hb, Derivation.coeFn_coe, dsubst_X]
  fin_cases a <;> fin_cases b <;>
    simp [linX, Fin.sum_univ_two, expo, X, coeff_monomial, Finsupp.single_eq_single_iff]

/-- **The Casimir on polynomials**: `Σ_a D_{σ_aᵀ}² p = k (k + 2) p` for `p` homogeneous of
degree `k`, the Pauli matrices `σ_a` (`SpinCover.pauli`). The second-order part is
`Σ_{ij} x_i x_j ∂_i ∂_j p = k (k - 1) p` and the first-order part `3 Σ_i x_i ∂_i p = 3 k p`, by
Euler's identity. -/
theorem sum_dsubst_pauli (k : ℕ) {p : Poly} (hp : p.IsHomogeneous k) :
    ∑ a, dsubst (SpinCover.pauli a)ᵀ (dsubst (SpinCover.pauli a)ᵀ p) =
      ((k : Poly) * ((k : Poly) + 2)) * p := by
  simp only [dsubst_apply, Fin.sum_univ_three, Fin.sum_univ_two, linX, SpinCover.pauli_zero,
    SpinCover.pauli_one, SpinCover.pauli_two]
  simp only [Fin.isValue, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, zero_smul, Matrix.cons_val_one, one_smul,
    zero_add, add_zero, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, ne_eq, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne, mul_zero, Pi.single_eq_same, mul_one,
    pderiv_comm 1 0 p, zero_ne_one, smul_eq_C_mul, neg_smul, neg_mul, derivation_C, map_neg,
    neg_add_rev]
  rcases k with _ | n
  · simp [pderiv_eq_zero_of_isHomogeneous_zero hp]
  have hc : C Complex.I * C Complex.I = (-1 : Poly) := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have h1 := euler hp
  have h2 := euler (hp.pderiv (i := 0))
  have h3 := euler (hp.pderiv (i := 1))
  rw [pderiv_comm 1 0 p] at h2
  simp only [Nat.add_sub_cancel] at h2 h3
  push_cast at h1 h2 h3 ⊢
  linear_combination (X 1 ^ 2 * pderiv 0 (pderiv 0 p) - 2 * X 0 * X 1 * pderiv 0 (pderiv 1 p) +
    X 0 ^ 2 * pderiv 1 (pderiv 1 p) - X 1 * pderiv 1 p - X 0 * pderiv 0 p) * hc +
    X 0 * h2 + X 1 * h3 + ((n : Poly) + 3) * h1


/-- **Infinitesimal equivariance of `Φ_m`**: `[Φ_m, D_B] = Σ_i B_{im} Φ_i` for traceless `B`,
the derivative of `LGT.SU2Irreps.phiMap_subst`. -/
theorem phiMap_dsubst {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.trace = 0) (m : Fin 2) (p : Poly) :
    phiMap m (dsubst B p) - dsubst B (phiMap m p) = ∑ i, B i m • phiMap i p := by
  have h11 : B 1 1 = -B 0 0 := by
    rw [Matrix.trace_fin_two] at hB
    linear_combination hB
  fin_cases m <;>
  simp [phiMap_apply, dsubst_apply, Fin.sum_univ_two, linX, eps_apply_zero_zero,
    eps_apply_zero_one, eps_apply_one_zero, eps_apply_one_one, smul_eq_C_mul,
    pderiv_comm 1 0 p, h11] <;> ring

/-- **Infinitesimal equivariance of `Ψ_m`**: `[D_B, Ψ_m] = Σ_k B_{mk} Ψ_k` for traceless `B`,
the derivative of `LGT.SU2Irreps.psiMap_subst`. -/
theorem psiMap_dsubst {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.trace = 0) (m : Fin 2) (p : Poly) :
    dsubst B (psiMap m p) - psiMap m (dsubst B p) = ∑ k, B m k • psiMap k p := by
  have h11 : B 1 1 = -B 0 0 := by
    rw [Matrix.trace_fin_two] at hB
    linear_combination hB
  fin_cases m <;>
  simp [psiMap_apply, dsubst_apply, Fin.sum_univ_two, linX, eps_apply_zero_zero,
    eps_apply_zero_one, eps_apply_one_zero, eps_apply_one_one, smul_eq_C_mul,
    pderiv_comm 1 0 p, h11] <;> ring


/-- **The generators `T^j_a` of spin `j = k/2`**: `drep k (σ_a / 2)`, the images of the
generators `σ_a / 2` of the defining representation. -/
def spinGen (k : ℕ) (a : Fin 3) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  drep k ((1 / 2 : ℂ) • SpinCover.pauli a)

/-- The generators of spin `½` are `σ_a / 2`. -/
theorem spinGen_one (a : Fin 3) : spinGen 1 a = (1 / 2 : ℂ) • SpinCover.pauli a :=
  drep_spinHalf _

/-- **The commutation relations of `su(2)`** on spin `k/2`: `[T_a, T_{a+1}] = i T_{a+2}`, the
indices taken modulo `3`, that is `[T_a, T_b] = i ε_{abc} T_c`. -/
theorem spinGen_mul_sub (k : ℕ) (a : Fin 3) :
    spinGen k a * spinGen k (a + 1) - spinGen k (a + 1) * spinGen k a =
      Complex.I • spinGen k (a + 2) := by
  rw [spinGen, spinGen, spinGen, drep_mul_sub, ← drep_smul]
  congr 1
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- `Σ_a drep(σ_a)² = k (k + 2)` on degree `k`. -/
theorem sum_drep_pauli_mul_self (k : ℕ) :
    ∑ a, drep k (SpinCover.pauli a) * drep k (SpinCover.pauli a) =
      ((k : ℂ) * ((k : ℂ) + 2)) • 1 := by
  simp only [drep, ← mat_comp (mapsDeg_dsubst _ k), ← mat_sum]
  rw [mat_congr (L' := ((k : ℂ) * ((k : ℂ) + 2)) • LinearMap.id) fun p hp ↦ ?_, mat_smul, mat_id]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    sum_dsubst_pauli k hp, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_C_mul]
  simp [map_ofNat C 2]

/-- **The Casimir of spin `j = k/2`**: `Σ_a T_a² = j (j + 1)`. -/
theorem sum_spinGen_mul_self (k : ℕ) :
    ∑ a, spinGen k a * spinGen k a = ((k : ℂ) / 2 * ((k : ℂ) / 2 + 1)) • 1 := by
  simp only [spinGen, drep_smul, smul_mul_smul_comm, ← Finset.smul_sum, sum_drep_pauli_mul_self,
    smul_smul]
  congr 1
  ring

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-- **Infinitesimal covariance of the Clebsch–Gordan coupling** under the generators of every
traceless matrix `M`: the blocks of `Φ_m` and `Ψ_m` intertwine `drep J M`, `drep K M` and `M`. -/
theorem isGenCovariant_coupling {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) :
    (coupling D hD).IsGenCovariant (fun k ↦ drep k M) M where
  φ_eq m J K := by
    apply Matrix.transpose_injective
    simp only [coupling, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_sum, Matrix.transpose_smul, drep]
    rw [← mat_comp (mapsDeg_dsubst _ K), ← mat_comp_left (fun s ↦ mapsDeg_dsubst _ s),
      ← mat_sub]
    simp_rw [← mat_smul, ← mat_sum]
    congr 1
    refine LinearMap.ext fun p ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
      phiMap_dsubst (by rwa [Matrix.trace_transpose]), LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.transpose_apply]
  ψ_eq m J K := by
    apply Matrix.transpose_injective
    simp only [coupling, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_sum, Matrix.transpose_smul, drep]
    rw [← mat_comp (mapsDeg_dsubst _ J), ← mat_comp_left (fun s ↦ mapsDeg_dsubst _ s),
      ← mat_sub]
    simp_rw [← mat_smul, ← mat_sum]
    congr 1
    refine LinearMap.ext fun p ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
      psiMap_dsubst (by rwa [Matrix.trace_transpose]), LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.transpose_apply]


/-- The generators `σ_a / 2` are traceless. -/
theorem trace_half_pauli (a : Fin 3) : ((1 / 2 : ℂ) • SpinCover.pauli a).trace = 0 := by
  rw [Matrix.trace_smul, SpinCover.trace_pauli, smul_zero]

/-- **Infinitesimal covariance of the normalized coupling** under the generators `T_a`. -/
theorem isGenCovariant_normCoupling (a : Fin 3) :
    (normCoupling D hD).IsGenCovariant (fun k ↦ spinGen k a) (spinGen 1 a) := by
  rw [spinGen_one]
  exact (isGenCovariant_coupling hD (trace_half_pauli a)).restrict _ _ fun _ _ _ ↦ ⟨rfl, rfl⟩

/-! ### The generators of the link, truncated or not -/

/-- The generators of the blocks kept by the cutoff `N`: `T^{k/2}_a` on the blocks `k ≤ N`, `0`
on the others. For `N = ⊤` no block is discarded. -/
def cutGen (N : ℕ∞) (a : Fin 3) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  if (k : ℕ∞) ≤ N then spinGen k a else 0

/-- Without cutoff the generators are those of every block. -/
theorem cutGen_top (a : Fin 3) : cutGen ⊤ a = fun k ↦ spinGen k a := by
  funext k
  simp [cutGen]

/-- **The left generators `L_a` of the `SU(2)` link** with cutoff `N` on the doubled spin
(`N = 2 J_max`; `N = ⊤` for the untruncated link): `Ψ_k ↦ -(T^{k/2}_a)ᵀ Ψ_k` on the blocks
`k ≤ N`. Source: arXiv:1409.3085v2, `Lgen`, line 547, and lines 569–573 for the truncation. -/
def leftGen (N : ℕ∞) (a : Fin 3) : Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  RepBasis.leftGen (cutGen N a)

/-- **The right generators `R_a` of the `SU(2)` link** with cutoff `N`: `Ψ_k ↦ Ψ_k (T^{k/2}_a)ᵀ`
on the blocks `k ≤ N`. Source: arXiv:1409.3085v2, `Rgen`, line 551. -/
def rightGen (N : ℕ∞) (a : Fin 3) : Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  RepBasis.rightGen (cutGen N a)

/-- The commutation relations of the truncated block generators. -/
theorem cutGen_mul_sub (N : ℕ∞) (a : Fin 3) :
    (fun k ↦ cutGen N a k * cutGen N (a + 1) k - cutGen N (a + 1) k * cutGen N a k) =
      fun k ↦ Complex.I • cutGen N (a + 2) k := by
  funext k
  simp only [cutGen]
  split_ifs
  · exact spinGen_mul_sub k a
  · simp

/-- **`[L_a, L_b] = i ε_{abc} L_c`**, for every cutoff. Source: arXiv:1409.3085v2, `algebra`,
lines 113–120, and line 553. -/
theorem leftGen_mul_sub (N : ℕ∞) (a : Fin 3) :
    leftGen N a * leftGen N (a + 1) - leftGen N (a + 1) * leftGen N a =
      Complex.I • leftGen N (a + 2) := by
  rw [leftGen, leftGen, leftGen, RepBasis.leftGen_mul_sub, cutGen_mul_sub, RepBasis.leftGen_smul]

/-- **`[R_a, R_b] = i ε_{abc} R_c`**, for every cutoff. Source: arXiv:1409.3085v2, `algebra`,
lines 113–120, and line 553. -/
theorem rightGen_mul_sub (N : ℕ∞) (a : Fin 3) :
    rightGen N a * rightGen N (a + 1) - rightGen N (a + 1) * rightGen N a =
      Complex.I • rightGen N (a + 2) := by
  rw [rightGen, rightGen, rightGen, RepBasis.rightGen_mul_sub, cutGen_mul_sub,
    RepBasis.rightGen_smul]

/-- **`[L_a, R_b] = 0`**. Source: arXiv:1409.3085v2, `algebra`, lines 113–120. -/
theorem commute_leftGen_rightGen (N N' : ℕ∞) (a b : Fin 3) :
    Commute (leftGen N a) (rightGen N' b) :=
  RepBasis.commute_leftGen_rightGen _ _

/-- The Casimir of the truncated block generators. -/
theorem sum_cutGen_mul_self (N : ℕ∞) (k : ℕ) :
    ∑ a, cutGen N a k * cutGen N a k =
      (if (k : ℕ∞) ≤ N then (k : ℂ) / 2 * ((k : ℂ) / 2 + 1) else 0) • 1 := by
  simp only [cutGen]
  split_ifs
  · exact sum_spinGen_mul_self k
  · simp

/-- **`L² = Σ_{j ≤ N/2} j (j + 1) Π_j`**, for every cutoff `N`. Source: arXiv:1409.3085v2,
line 416 and `HESUN`, lines 409–417. -/
theorem sum_leftGen_mul_self (N : ℕ∞) :
    ∑ a, leftGen N a * leftGen N a =
      RepBasis.electric fun k : ℕ ↦ if (k : ℕ∞) ≤ N then (k : ℂ) / 2 * ((k : ℂ) / 2 + 1) else 0 :=
  RepBasis.sum_leftGen_mul_self _ _ (sum_cutGen_mul_self N)

/-- **`R² = Σ_{j ≤ N/2} j (j + 1) Π_j`**, for every cutoff `N`. Source: arXiv:1409.3085v2,
line 416. -/
theorem sum_rightGen_mul_self (N : ℕ∞) :
    ∑ a, rightGen N a * rightGen N a =
      RepBasis.electric fun k : ℕ ↦ if (k : ℕ∞) ≤ N then (k : ℂ) / 2 * ((k : ℂ) / 2 + 1) else 0 :=
  RepBasis.sum_rightGen_mul_self _ _ (sum_cutGen_mul_self N)

/-- **`L² = R²`**, the Casimir `E²` of the link. Source: arXiv:1409.3085v2, line 416. -/
theorem sum_leftGen_mul_self_eq (N : ℕ∞) :
    ∑ a, leftGen N a * leftGen N a = ∑ a, rightGen N a * rightGen N a := by
  rw [sum_leftGen_mul_self, sum_rightGen_mul_self]

/-- **The untruncated Casimir**: `L² = Σ_j j (j + 1) Π_j` over all spins `j = k/2`. -/
theorem sum_leftGen_top_mul_self :
    ∑ a, leftGen ⊤ a * leftGen ⊤ a =
      RepBasis.electric fun k : ℕ ↦ (k : ℂ) / 2 * ((k : ℂ) / 2 + 1) := by
  simp [sum_leftGen_mul_self]

/-- Every truncation of the normalized coupling to blocks below the cutoff `N` is covariant
under the truncated generators. -/
theorem isGenCovariant_restrict (N : ℕ∞) (a : Fin 3) (S : ℕ → ℕ → Prop)
    [∀ J K, Decidable (S J K)] (c : ℕ → ℕ → ℂ)
    (hS : ∀ J K, S J K → (J : ℕ∞) ≤ N ∧ (K : ℕ∞) ≤ N) :
    ((normCoupling D hD).restrict S c).IsGenCovariant (cutGen N a) (spinGen 1 a) :=
  (isGenCovariant_normCoupling hD a).restrict S c fun J K h ↦ by
    simp [cutGen, (hS J K h).1, (hS J K h).2]

/-- **`[L_a, U_{mm'}] = -Σ_k (T_a)_{mk} U_{km'}`** on the untruncated link, `T_a = σ_a / 2`.
Source: arXiv:1409.3085v2, `generators`, lines 122–128, and line 553. -/
theorem leftGen_comm_U (a : Fin 3) (m m' : Fin 2) :
    leftGen ⊤ a * (normCoupling D hD).U m m' - (normCoupling D hD).U m m' * leftGen ⊤ a =
      -∑ k, spinGen 1 a m k • (normCoupling D hD).U k m' := by
  rw [leftGen, cutGen_top]
  exact (isGenCovariant_normCoupling hD a).leftGen_comm_U m m'

/-- **`[R_a, U_{mm'}] = Σ_k U_{mk} (T_a)_{km'}`** on the untruncated link. Source:
arXiv:1409.3085v2, `generators`, lines 122–128, and line 553. -/
theorem rightGen_comm_U (a : Fin 3) (m m' : Fin 2) :
    rightGen ⊤ a * (normCoupling D hD).U m m' - (normCoupling D hD).U m m' * rightGen ⊤ a =
      ∑ k, spinGen 1 a k m' • (normCoupling D hD).U m k := by
  rw [rightGen, cutGen_top]
  exact (isGenCovariant_normCoupling hD a).rightGen_comm_U m m'

/-- **`[L_a, U_{mm'}] = -Σ_k (T_a)_{mk} U_{km'}` on every truncated link**: for the restriction
of the coupling to pairs of blocks below the cutoff `N`, with any weights, and the generators
truncated at `N`, the relation holds exactly, on the whole link space. With
`S J K = (J ≤ N ∧ K ≤ N)` and unit weights this is the link truncated at `J_max = N/2`.
Source: arXiv:1409.3085v2, lines 569–573. -/
theorem leftGen_comm_U_restrict (N : ℕ∞) (a : Fin 3) (S : ℕ → ℕ → Prop)
    [∀ J K, Decidable (S J K)] (c : ℕ → ℕ → ℂ)
    (hS : ∀ J K, S J K → (J : ℕ∞) ≤ N ∧ (K : ℕ∞) ≤ N) (m m' : Fin 2) :
    leftGen N a * ((normCoupling D hD).restrict S c).U m m' -
        ((normCoupling D hD).restrict S c).U m m' * leftGen N a =
      -∑ k, spinGen 1 a m k • ((normCoupling D hD).restrict S c).U k m' :=
  (isGenCovariant_restrict hD N a S c hS).leftGen_comm_U m m'

/-- **`[R_a, U_{mm'}] = Σ_k U_{mk} (T_a)_{km'}` on every truncated link**. Source:
arXiv:1409.3085v2, lines 569–573. -/
theorem rightGen_comm_U_restrict (N : ℕ∞) (a : Fin 3) (S : ℕ → ℕ → Prop)
    [∀ J K, Decidable (S J K)] (c : ℕ → ℕ → ℂ)
    (hS : ∀ J K, S J K → (J : ℕ∞) ≤ N ∧ (K : ℕ∞) ≤ N) (m m' : Fin 2) :
    rightGen N a * ((normCoupling D hD).restrict S c).U m m' -
        ((normCoupling D hD).restrict S c).U m m' * rightGen N a =
      ∑ k, spinGen 1 a k m' • ((normCoupling D hD).restrict S c).U m k :=
  (isGenCovariant_restrict hD N a S c hS).rightGen_comm_U m m'

end SU2Irreps

end LGT

end
