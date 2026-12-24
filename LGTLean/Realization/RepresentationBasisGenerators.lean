/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasis

/-!
# Generators and functions of the representation on the link in the representation basis

On the link space `⊕_J V_J ⊗ V_J^*` (`LGT.RepBasis.Space`) the left and right translations act on
the block `J` by `Ψ_J ↦ D_J(g⁻¹)ᵀ Ψ_J` and `Ψ_J ↦ Ψ_J D_J(g)ᵀ`. For a compact Lie group, with
`D_J(e^{iαT}) = e^{iα t_J}` on the block `J`, their generators are the block-diagonal operators
`L Ψ_J = -t_Jᵀ Ψ_J` and `R Ψ_J = Ψ_J t_Jᵀ`: this is `Lgen` and `Rgen` of the source,
`L = -Σ_j a†ʲ_{ml} T^j_{nm} aʲ_{nl}` and `R = Σ_j a†ʲ_{lm} T^j_{mn} aʲ_{ln}`
(arXiv:1409.3085v2, lines 535–552), in which the creation and annihilation operators of the
single particle on the link act on the matrix `Ψ_J` of the block `J` by matrix multiplication on
the first and on the second index.

This file proves, for arbitrary block generators `t_J`, the statements of the source about them
that hold block by block:

* the commutation relations (`algebra`, arXiv:1409.3085v2, lines 111–122): the brackets of left
  generators and of right generators are the left and right generators of the brackets
  (`LGT.RepBasis.leftGen_mul_sub`, `LGT.RepBasis.rightGen_mul_sub`), and left and right
  generators commute (`LGT.RepBasis.commute_leftGen_rightGen`);
* the Casimir (arXiv:1409.3085v2, line 416): if `Σ_a t_{a,J}² = c_J` on every block, then
  `Σ_a L_a² = Σ_a R_a² = Σ_J c_J Π_J`, the function `c` of the representation
  (`LGT.RepBasis.sum_leftGen_mul_self`, `LGT.RepBasis.sum_rightGen_mul_self`);
* the relations with the link variable (`generators`, arXiv:1409.3085v2, lines 123–129):
  `[L, U_{mm'}] = -Σ_k τ_{mk} U_{km'}` and `[R, U_{mm'}] = Σ_k U_{mk} τ_{km'}`, where `τ` is the
  generator of the representation of the link variable, as soon as the intertwiners of the
  coupling are infinitesimally covariant (`LGT.RepBasis.Coupling.IsGenCovariant`,
  `LGT.RepBasis.Coupling.IsGenCovariant.leftGen_comm_U`,
  `LGT.RepBasis.Coupling.IsGenCovariant.rightGen_comm_U`).

Since all three hold block by block, they survive every truncation of the coupling
(`LGT.RepBasis.Coupling.IsGenCovariant.restrict`), with the generators truncated accordingly
(arXiv:1409.3085v2, lines 569–573): a truncation keeping the pairs of blocks `(J, K)` with both
blocks kept satisfies the relations with the link variable exactly, on the whole link space.

The file also holds the functions of the representation `Σ_J f_J Π_J` (`LGT.RepBasis.electric`),
the electric energy of arXiv:1409.3085v2, `electricp` (lines 403–406), and the projections
`Π_J` onto single blocks (`LGT.RepBasis.blockProj`, line 561).

## Main definitions

* `LGT.RepBasis.electric`, `LGT.RepBasis.blockProj` — functions of the representation.
* `LGT.RepBasis.leftGen`, `LGT.RepBasis.rightGen` — the left and right generators.
* `LGT.RepBasis.Coupling.IsGenCovariant` — infinitesimal covariance of a coupling.

## Main results

* `LGT.RepBasis.leftGen_mul_sub`, `LGT.RepBasis.rightGen_mul_sub`,
  `LGT.RepBasis.commute_leftGen_rightGen` — the commutation relations.
* `LGT.RepBasis.commute_leftGen_electric`, `LGT.RepBasis.commute_rightGen_electric` — the
  generators commute with the projections `Π_J`.
* `LGT.RepBasis.sum_leftGen_mul_self`, `LGT.RepBasis.sum_rightGen_mul_self` — the Casimir.
* `LGT.RepBasis.Coupling.IsGenCovariant.leftGen_comm_U`,
  `LGT.RepBasis.Coupling.IsGenCovariant.rightGen_comm_U` — the relations with the link variable.
* `LGT.RepBasis.Coupling.IsGenCovariant.restrict` — they hold for every truncation.
-/

open Matrix

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]

/-! ### Functions of the representation -/

/-- The electric operator `f(J)`, a function of the representation of the link: the scalar
`f J` on the block `J`. For `SU(2)` and `f J = J(J + 1)` it is the Casimir `J² = L² = R²`. -/
def electric (f : ι → ℂ) : Module.End ℂ (Space d) :=
  DFinsupp.mapRange.linearMap fun J ↦ f J • LinearMap.id

omit [DecidableEq ι] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
@[simp]
theorem electric_apply (f : ι → ℂ) (Ψ : Space d) (J : ι) : electric f Ψ J = f J • Ψ J := by
  simp [electric]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem electric_single (f : ι → ℂ) (J : ι) (X : Matrix (d J) (d J) ℂ) :
    electric f (DFinsupp.single J X) = DFinsupp.single J (f J • X) := by
  simp [electric, DFinsupp.mapRange_single]

omit [DecidableEq ι] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem electric_mul_electric (f f' : ι → ℂ) :
    electric (d := d) f * electric f' = electric (f * f') := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  simp [smul_smul]

omit [DecidableEq ι] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- Two functions of the representation commute. -/
theorem commute_electric (f f' : ι → ℂ) : Commute (electric (d := d) f) (electric f') := by
  rw [Commute, SemiconjBy, electric_mul_electric, electric_mul_electric, mul_comm]

variable (d) in
/-- The projection onto the block `J₀`, the function of the representation equal to `1` on `J₀`
and `0` elsewhere. For the trivial representation `J₀` it projects onto the link without flux,
the state `|0⟩` of arXiv:1503.02312v2, lines 1095–1104. -/
def blockProj (J₀ : ι) : Module.End ℂ (Space d) :=
  electric fun J ↦ if J = J₀ then 1 else 0

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem blockProj_single (J₀ J : ι) (X : Matrix (d J) (d J) ℂ) :
    blockProj d J₀ (DFinsupp.single J X) = if J = J₀ then DFinsupp.single J X else 0 := by
  rw [blockProj, electric_single]
  split_ifs <;> simp

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- A function of the representation that vanishes on `J₀` annihilates the block `J₀`. -/
theorem electric_mul_blockProj {f : ι → ℂ} {J₀ : ι} (hf : f J₀ = 0) :
    electric f * blockProj d J₀ = 0 := by
  rw [blockProj, electric_mul_electric]
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  by_cases hJ : J = J₀
  · subst hJ
    simp [hf]
  · simp [hJ]

omit [∀ J, DecidableEq (d J)] in
/-- **A function of the representation after a block operator on one block.** If the block
operator couples the block `J₀` only to the block `K₀`, then `f(J) A P_{J₀} = f(K₀) A P_{J₀}`:
the states of the block `J₀` are sent into the block `K₀`, where `f(J)` is the scalar `f(K₀)`.
This is `L² U |0⟩ = C₂ U |0⟩` of arXiv:1503.02312v2, lines 1106–1127, for `J₀` trivial. -/
theorem electric_mul_blockOp_mul_blockProj (f : ι → ℂ) (nbr : ι → Finset ι)
    (a : ∀ J K, Matrix (d K) (d J) ℂ) (b : ∀ J K, Matrix (d J) (d K) ℂ) {J₀ K₀ : ι}
    (ha : ∀ K ∈ nbr J₀, K ≠ K₀ → a J₀ K = 0) :
    electric f * blockOp nbr a b * blockProj d J₀ =
      f K₀ • (blockOp nbr a b * blockProj d J₀) := by
  refine ext_single fun J X K ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, DFinsupp.smul_apply, electric_apply,
    blockProj_single]
  by_cases hJ : J = J₀
  · subst hJ
    simp only [ite_true, blockOp_single_apply]
    by_cases hK : K = K₀
    · rw [hK]
    · by_cases hmem : K ∈ nbr J
      · simp [hmem, ha K hmem hK]
      · simp [hmem]
  · simp [hJ]


/-! ### The left and right generators -/

/-- **The left generator** of block generators `t`: `Ψ_J ↦ -t_Jᵀ Ψ_J` on every block, the
operator `L = -Σ_j a†ʲ_{ml} T^j_{nm} aʲ_{nl}` of arXiv:1409.3085v2, `Lgen`, line 547. -/
def leftGen (t : ∀ J, Matrix (d J) (d J) ℂ) : Module.End ℂ (Space d) :=
  DFinsupp.mapRange.linearMap fun J ↦ LinearMap.mulLeft ℂ (-(t J)ᵀ)

/-- **The right generator** of block generators `t`: `Ψ_J ↦ Ψ_J t_Jᵀ` on every block, the
operator `R = Σ_j a†ʲ_{lm} T^j_{mn} aʲ_{ln}` of arXiv:1409.3085v2, `Rgen`, line 551. -/
def rightGen (t : ∀ J, Matrix (d J) (d J) ℂ) : Module.End ℂ (Space d) :=
  DFinsupp.mapRange.linearMap fun J ↦ LinearMap.mulRight ℂ (t J)ᵀ

omit [DecidableEq ι] in
@[simp]
theorem leftGen_apply (t : ∀ J, Matrix (d J) (d J) ℂ) (Ψ : Space d) (J : ι) :
    leftGen t Ψ J = -(t J)ᵀ * Ψ J := by
  simp [leftGen]

omit [DecidableEq ι] in
@[simp]
theorem rightGen_apply (t : ∀ J, Matrix (d J) (d J) ℂ) (Ψ : Space d) (J : ι) :
    rightGen t Ψ J = Ψ J * (t J)ᵀ := by
  simp [rightGen]

theorem leftGen_single (t : ∀ J, Matrix (d J) (d J) ℂ) (J : ι) (X : Matrix (d J) (d J) ℂ) :
    leftGen t (DFinsupp.single J X) = DFinsupp.single J (-(t J)ᵀ * X) := by
  simp [leftGen, DFinsupp.mapRange_single]

theorem rightGen_single (t : ∀ J, Matrix (d J) (d J) ℂ) (J : ι) (X : Matrix (d J) (d J) ℂ) :
    rightGen t (DFinsupp.single J X) = DFinsupp.single J (X * (t J)ᵀ) := by
  simp [rightGen, DFinsupp.mapRange_single]

omit [DecidableEq ι] in
theorem leftGen_smul (c : ℂ) (t : ∀ J, Matrix (d J) (d J) ℂ) :
    leftGen (fun J ↦ c • t J) = c • leftGen t := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  simp

omit [DecidableEq ι] in
theorem rightGen_smul (c : ℂ) (t : ∀ J, Matrix (d J) (d J) ℂ) :
    rightGen (fun J ↦ c • t J) = c • rightGen t := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  simp

omit [DecidableEq ι] in
/-- **The bracket of two left generators** is the left generator of the brackets:
`[L_t, L_s] = L_{[t, s]}`. -/
theorem leftGen_mul_sub (t s : ∀ J, Matrix (d J) (d J) ℂ) :
    leftGen t * leftGen s - leftGen s * leftGen t = leftGen fun J ↦ t J * s J - s J * t J := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, DFinsupp.sub_apply, leftGen_apply,
    Matrix.transpose_sub, Matrix.transpose_mul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.sub_mul, ← Matrix.mul_assoc]
  abel

omit [DecidableEq ι] in
/-- **The bracket of two right generators** is the right generator of the brackets:
`[R_t, R_s] = R_{[t, s]}`. -/
theorem rightGen_mul_sub (t s : ∀ J, Matrix (d J) (d J) ℂ) :
    rightGen t * rightGen s - rightGen s * rightGen t = rightGen fun J ↦ t J * s J - s J * t J := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, DFinsupp.sub_apply, rightGen_apply,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- **Left and right generators commute**: `[L_t, R_s] = 0`. -/
theorem commute_leftGen_rightGen (t s : ∀ J, Matrix (d J) (d J) ℂ) :
    Commute (leftGen t) (rightGen s) := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  simp [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- The left generators are block diagonal: they commute with every function of the
representation, in particular with the projections `Π_J`. -/
theorem commute_leftGen_electric (t : ∀ J, Matrix (d J) (d J) ℂ) (f : ι → ℂ) :
    Commute (leftGen t) (electric f) := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  simp

omit [DecidableEq ι] in
/-- The right generators are block diagonal: they commute with every function of the
representation. -/
theorem commute_rightGen_electric (t : ∀ J, Matrix (d J) (d J) ℂ) (f : ι → ℂ) :
    Commute (rightGen t) (electric f) := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  simp

omit [DecidableEq ι] in
/-- **The left Casimir is a function of the representation**: if `Σ_a t_{a,J}² = c_J` on every
block, then `Σ_a L_a² = Σ_J c_J Π_J`. -/
theorem sum_leftGen_mul_self {κ : Type*} [Fintype κ] (t : κ → ∀ J, Matrix (d J) (d J) ℂ)
    (c : ι → ℂ) (h : ∀ J, ∑ a, t a J * t a J = c J • 1) :
    ∑ a, leftGen (t a) * leftGen (t a) = electric c := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  have h' : ∑ a, (t a J)ᵀ * (t a J)ᵀ = c J • 1 := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_smul, ← h J, Matrix.transpose_sum]
    simp [Matrix.transpose_mul]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, DFinsupp.finsetSum_apply, leftGen_apply,
    electric_apply, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, ← Matrix.sum_mul,
    h', Matrix.smul_mul, Matrix.one_mul]

omit [DecidableEq ι] in
/-- **The right Casimir is a function of the representation**: if `Σ_a t_{a,J}² = c_J` on every
block, then `Σ_a R_a² = Σ_J c_J Π_J`. -/
theorem sum_rightGen_mul_self {κ : Type*} [Fintype κ] (t : κ → ∀ J, Matrix (d J) (d J) ℂ)
    (c : ι → ℂ) (h : ∀ J, ∑ a, t a J * t a J = c J • 1) :
    ∑ a, rightGen (t a) * rightGen (t a) = electric c := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  have h' : ∑ a, (t a J)ᵀ * (t a J)ᵀ = c J • 1 := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_smul, ← h J, Matrix.transpose_sum]
    simp [Matrix.transpose_mul]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, DFinsupp.finsetSum_apply, rightGen_apply,
    electric_apply, Matrix.mul_assoc, ← Matrix.mul_sum, h', Matrix.mul_smul, Matrix.mul_one]

/-! ### The generators and the link variable -/

/-- The bracket of a left generator with a block operator. -/
theorem leftGen_mul_blockOp_sub (t : ∀ J, Matrix (d J) (d J) ℂ) (nbr : ι → Finset ι)
    {a a' : ∀ J K, Matrix (d K) (d J) ℂ} (b : ∀ J K, Matrix (d J) (d K) ℂ)
    (h : ∀ J K, (t K)ᵀ * a J K - a J K * (t J)ᵀ = a' J K) :
    leftGen t * blockOp nbr a b - blockOp nbr a b * leftGen t = -blockOp nbr a' b := by
  refine ext_single fun J X K ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply, DFinsupp.sub_apply,
    DFinsupp.neg_apply, leftGen_single, leftGen_apply, blockOp_single_apply]
  split_ifs
  · rw [← h]
    simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  · simp

/-- The bracket of a right generator with a block operator. -/
theorem rightGen_mul_blockOp_sub (t : ∀ J, Matrix (d J) (d J) ℂ) (nbr : ι → Finset ι)
    (a : ∀ J K, Matrix (d K) (d J) ℂ) {b b' : ∀ J K, Matrix (d J) (d K) ℂ}
    (h : ∀ J K, b J K * (t K)ᵀ - (t J)ᵀ * b J K = b' J K) :
    rightGen t * blockOp nbr a b - blockOp nbr a b * rightGen t = blockOp nbr a b' := by
  refine ext_single fun J X K ↦ ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, DFinsupp.sub_apply, rightGen_single,
    rightGen_apply, blockOp_single_apply]
  split_ifs
  · rw [← h]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  · simp

section Invariance

variable {D : ∀ J, G →* Matrix (d J) (d J) ℂ} {n : Type*} [Fintype n] [DecidableEq n]
  {Dj : G →* Matrix n n ℂ}

/-- **Electric terms are gauge invariant**: a function of the representation commutes with the
left and right translations. -/
theorem electric_mem_invariants (C : Coupling D Dj) (f : ι → ℂ) :
    electric f ∈ C.gaugeLink.invariants := by
  refine (GaugeLink.mem_invariants_iff _).mpr ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;>
    refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_ <;>
    simp [Coupling.gaugeLink]

end Invariance

namespace Coupling

variable {D : ∀ J, G →* Matrix (d J) (d J) ℂ} {n : Type*} [Fintype n] [DecidableEq n]
  {Dj : G →* Matrix n n ℂ}

/-- **Infinitesimal covariance of a coupling**: the intertwiners of the link variable are
covariant under the block generators `t` and the generator `τ` of the representation of the link
variable, `t_Kᵀ φ^m_{JK} - φ^m_{JK} t_Jᵀ = Σ_i τ_{mi} φ^i_{JK}` and
`ψ^m_{JK} t_Kᵀ - t_Jᵀ ψ^m_{JK} = Σ_i τ_{im} ψ^i_{JK}`. These are the derivatives of the
intertwining laws `LGT.RepBasis.Coupling.φ_eq` and `LGT.RepBasis.Coupling.ψ_eq` at `g = e^{iαT}`,
`D_J(g) = e^{iα t_J}`, `Dj(g) = e^{iατ}`. -/
structure IsGenCovariant (C : Coupling D Dj) (t : ∀ J, Matrix (d J) (d J) ℂ)
    (τ : Matrix n n ℂ) : Prop where
  φ_eq : ∀ m J K, (t K)ᵀ * C.φ m J K - C.φ m J K * (t J)ᵀ = ∑ i, τ m i • C.φ i J K
  ψ_eq : ∀ m J K, C.ψ m J K * (t K)ᵀ - (t J)ᵀ * C.ψ m J K = ∑ i, τ i m • C.ψ i J K

namespace IsGenCovariant

variable {C : Coupling D Dj} {t : ∀ J, Matrix (d J) (d J) ℂ} {τ : Matrix n n ℂ}

/-- **`[L, U_{mm'}] = -Σ_k τ_{mk} U_{km'}`**, the relation of the left generator with the link
variable. Source: arXiv:1409.3085v2, `generators`, lines 123–129, and lines 553–554. -/
theorem leftGen_comm_U (h : C.IsGenCovariant t τ) (m m' : n) :
    leftGen t * C.U m m' - C.U m m' * leftGen t = -∑ k, τ m k • C.U k m' := by
  rw [U, leftGen_mul_blockOp_sub t C.nbr _ fun J K ↦ h.φ_eq m J K]
  simp only [U, sum_smul_blockOp_left]

/-- **`[R, U_{mm'}] = Σ_k U_{mk} τ_{km'}`**, the relation of the right generator with the link
variable. Source: arXiv:1409.3085v2, `generators`, lines 123–129, and lines 553–554. -/
theorem rightGen_comm_U (h : C.IsGenCovariant t τ) (m m' : n) :
    rightGen t * C.U m m' - C.U m m' * rightGen t = ∑ k, τ k m' • C.U m k := by
  rw [U, rightGen_mul_blockOp_sub t C.nbr _ fun J K ↦ h.ψ_eq m' J K]
  simp only [U, sum_smul_blockOp_right]

omit [DecidableEq ι] in
/-- **Truncations keep the infinitesimal covariance**: the restriction of a covariant coupling to
the pairs of blocks in `S`, with any weights, is covariant under any block generators `t'` that
agree with `t` on the two blocks of every kept pair, for instance the generators truncated to the
kept blocks. Source: arXiv:1409.3085v2, lines 569–573. -/
theorem restrict (h : C.IsGenCovariant t τ) (S : ι → ι → Prop) [∀ J K, Decidable (S J K)]
    (c : ι → ι → ℂ) {t' : ∀ J, Matrix (d J) (d J) ℂ}
    (ht : ∀ J K, S J K → t' J = t J ∧ t' K = t K) : (C.restrict S c).IsGenCovariant t' τ where
  φ_eq m J K := by
    simp only [Coupling.restrict]
    split_ifs with hS
    · rw [(ht J K hS).1, (ht J K hS).2, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
        h.φ_eq m J K, Finset.smul_sum]
      simp only [smul_comm (c J K)]
    · simp
  ψ_eq m J K := by
    simp only [Coupling.restrict]
    split_ifs with hS
    · rw [(ht J K hS).1, (ht J K hS).2]
      exact h.ψ_eq m J K
    · simp

end IsGenCovariant

end Coupling

end RepBasis

end LGT

end
