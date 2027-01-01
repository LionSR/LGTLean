/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.System
import LGTLean.Realization.FermionPairingGauged

/-!
# The virtual Gauss law of a fermionic PEPS vertex and its gauging

The fermions at a vertex of a projected entangled pair state for a gauge group `G` with a matrix
representation `D` transform in one of two ways. The modes of a *right* leg, in `R`, transform as
`α_m† ↦ Σ_n α_n† D(g⁻¹)_{nm}` at an even vertex, those of a *left* leg, in `L`, as
`α_m† ↦ Σ_n D(g)_{mn} α_n†`; at an odd vertex the two laws are exchanged. For the square lattice of
the source the right legs are the matter fermion `ψ` and the incoming legs `l, d`, the left legs
the outgoing legs `r, u`. Here `R` and `L` are arbitrary finite sets, and the group and the
representation are arbitrary; `LGT.FermionicPEPS.SU2` specializes to `SU(2)`.

* `LGT.FermionicPEPS.forall_commute_evenLeg_iff` — Statement 1 of the source: the even and the odd
  Gauss law select the same operators, when `D(G)` is closed under transposition.
* `LGT.FermionicPEPS.commute_gaugedOp` — multiplying the creation operators of the left legs by the
  link variables turns the virtual Gauss law into a law with the transformations of the links in
  place of those of the left legs.
* `LGT.FermionicPEPS.commute_gaugedOp_even`, `LGT.FermionicPEPS.commute_gaugedOp_odd` — the same for
  the link variables of a gauge system on a lattice, at an even and an odd vertex.
* `LGT.FermionicPEPS.exists_mul_gaugedOp_eq` — a transformation of a link acts as a transformation
  of the virtual modes of its leg, which is what carries the right translations of the links to the
  neighbouring vertices.

**The matter transformation at an odd vertex.** In
`LGT.FermionicPEPS.commute_gaugedOp_odd` the matter fermion transforms by `Θ̃^p_g` together with
`Θ̃^s_g Θ̃^t_g`, in agreement with lines 937–939 of the source, where the inverses of all five
transformations are printed, and with line 966. The definition of the local Gauss transformation at
an odd vertex (lines 866–872) prints `Θ̃^p†_g` in this place; with the
inverse in the virtual Gauss law the matter fermion would decouple from the other modes
(`LGT.FermionicPEPS.SU2.eq_of_forall_inverse_matter`).

The transformation of the incoming links, and the projection of the virtual fermions on the bonds,
concern neighbouring vertices and are not treated here.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 330–361 and
883–944.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock

/-! ### The virtual Gauss transformations of a gauge group -/

section Vertex

variable {G : Type*} [Group G] {m : Type*} [Fintype m] [DecidableEq m] {R L : Type*}

variable (R L) in
/-- **The virtual Gauss transformation `Θ̂_g` of an even vertex**, leg by leg: the modes of a right
leg `x : R` transform as `α_m† ↦ Σ_n α_n† D(g⁻¹)_{nm}`, those of a left leg `x : L` as
`α_m† ↦ Σ_n D(g)_{mn} α_n†`. In the source the right modes are `ψ, l, d` and the left ones `r, u`.
Source: arXiv:1607.08115, `hattheta` (lines 333–338) and lines 414–422. -/
def evenLeg (D : G →* Matrix m m ℂ) (g : G) : R ⊕ L → Matrix m m ℂ :=
  Sum.elim (fun _ ↦ D g⁻¹) fun _ ↦ (D g)ᵀ

variable (R L) in
/-- **The virtual Gauss transformation of an odd vertex**, leg by leg, with the two transformation
laws of `evenLeg` exchanged. Source: arXiv:1607.08115, `hatthetatilde` (lines 340–344). -/
def oddLeg (D : G →* Matrix m m ℂ) (g : G) : R ⊕ L → Matrix m m ℂ :=
  Sum.elim (fun _ ↦ (D g)ᵀ) fun _ ↦ D g⁻¹

variable [Fintype R] [Fintype L] [DecidableEq R] [DecidableEq L]

/-- **The virtual Gauss laws of even and odd vertices agree** for every operator `A` on the fermions
at a vertex, when the matrices `D(G)` are closed under transposition: `A` commutes with all `Θ̂_g`
if and only if it commutes with all the transformations of an odd vertex. For one fixed `g` the two
conditions differ. The proof of the source identifies the singlets for right and left rotations;
this is where the closure under transposition enters. Source: arXiv:1607.08115, Statement 1
(lines 333–361). -/
theorem forall_commute_evenLeg_iff {D : G →* Matrix m m ℂ} (hD : ∀ g, ∃ h, D h = (D g)ᵀ)
    (A : Module.End ℂ (Fock (m × (R ⊕ L)))) :
    (∀ g, Commute (secondQ (blockDiagonal (evenLeg R L D g))) A) ↔
      ∀ g, Commute (secondQ (blockDiagonal (oddLeg R L D g))) A := by
  have key : ∀ g, ∃ k, D k = (D g⁻¹)ᵀ ∧ D k⁻¹ = (D g)ᵀ := fun g ↦ by
    obtain ⟨k, hk⟩ := hD g⁻¹
    refine ⟨k, hk, ?_⟩
    have e1 : D k * D k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have e2 : (D g)ᵀ * D k = 1 := by
      rw [hk, ← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]
    calc D k⁻¹ = (D g)ᵀ * D k * D k⁻¹ := by rw [e2, one_mul]
      _ = (D g)ᵀ := by rw [mul_assoc, e1, mul_one]
  constructor <;> intro hA g <;> obtain ⟨k, hk, hk'⟩ := key g <;> have h := hA k
  · rwa [evenLeg, hk, hk', Matrix.transpose_transpose] at h
  · rwa [oddLeg, hk, hk', Matrix.transpose_transpose] at h

omit [DecidableEq m] in
/-- The block of `N A Nᵀ` for a block-diagonal `N`. -/
theorem blockDiagonal_mul_mul_transpose_apply {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → Matrix m m ℂ) (A : Matrix (m × X) (m × X) ℂ) (i j : m) (x y : X) :
    (blockDiagonal N * A * (blockDiagonal N)ᵀ) (i, x) (j, y) =
      (N x * Matrix.of (fun i' j' ↦ A (i', x) (j', y)) * (N y)ᵀ) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockDiagonal_apply, Fintype.sum_prod_type,
    Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

omit [DecidableEq m] in
/-- A block-diagonal change of modes fixes `A` if and only if it fixes every block. -/
theorem blockDiagonal_mul_mul_transpose_eq_iff {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → Matrix m m ℂ) (A : Matrix (m × X) (m × X) ℂ) :
    blockDiagonal N * A * (blockDiagonal N)ᵀ = A ↔
      ∀ x y, N x * Matrix.of (fun i' j' ↦ A (i', x) (j', y)) * (N y)ᵀ =
        Matrix.of fun i' j' ↦ A (i', x) (j', y) := by
  constructor
  · intro h x y
    ext i j
    rw [← blockDiagonal_mul_mul_transpose_apply, h, Matrix.of_apply]
  · intro h
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [blockDiagonal_mul_mul_transpose_apply, h, Matrix.of_apply]

/-! ### Gauging: the link variables on the outgoing legs -/

section Gauging

variable {ℬ : Type*} [Ring ℬ] [Algebra ℂ ℬ]

variable (R) in
/-- **The link operators of the gauging**: `c†_i ↦ Σ_k V^x_{ik} c†_k` on the left leg `x`, and no
change on the right legs. Source: arXiv:1607.08115, `gauging1` (lines 886–900). -/
def linkMatrix (V : L → Matrix m m ℬ) : Matrix (m × (R ⊕ L)) (m × (R ⊕ L)) ℬ :=
  blockDiagonal (Sum.elim (fun _ ↦ 1) fun x ↦ (V x)ᵀ)

/-- The dressed creation operator of a left leg is `Σ_k V^x_{ik} c†_k`. -/
theorem dressedCdag_linkMatrix_inr (V : L → Matrix m m ℬ) (i : m) (x : L) :
    dressedCdag (linkMatrix R V) (i, .inr x) = ∑ k, cdag (k, .inr x) ⊗ₜ[ℂ] V x i k := by
  rw [dressedCdag, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (.inr x) (fun y _ hy ↦ by simp [linkMatrix, blockDiagonal_apply, hy])
    (by simp)]
  simp [linkMatrix, blockDiagonal_apply]

/-- The dressed creation operator of a right leg is the bare one. -/
theorem dressedCdag_linkMatrix_inl (V : L → Matrix m m ℬ) (i : m) (x : R) :
    dressedCdag (linkMatrix R V) (i, .inl x) = cdag (i, .inl x) ⊗ₜ[ℂ] 1 := by
  rw [dressedCdag, Finset.sum_eq_single (i, .inl x) (fun y _ hy ↦ ?_) (by simp)]
  · simp [linkMatrix, blockDiagonal_apply]
  · obtain ⟨k, y⟩ := y
    by_cases h : y = .inl x
    · subst h
      have : k ≠ i := fun h ↦ hy (by rw [h])
      simp [linkMatrix, blockDiagonal_apply, this]
    · simp [linkMatrix, blockDiagonal_apply, h]

/-- **The gauged fiducial operator** `A^G`: the exponential `exp(Σ_{ij} T_{ij} α_i† α_j†)` with the
creation operators of the left legs multiplied by the link variables. Source: arXiv:1607.08115,
`gauging1` and `GFS` (lines 886–904). -/
def gaugedOp (V : L → Matrix m m ℬ) (T : Matrix (m × (R ⊕ L)) (m × (R ⊕ L)) ℂ) :
    Module.End ℂ (Fock (m × (R ⊕ L))) ⊗[ℂ] ℬ :=
  IsNilpotent.exp (dressedPairingOf id id (linkMatrix R V) T)

omit [DecidableEq m] in
/-- The covariance hypothesis for block-diagonal matrices, block by block. -/
theorem blockDiagonal_covariance {X : Type*} [Fintype X] [DecidableEq X]
    {M N : X → Matrix m m ℂ} {θ : ℬ} {w w' : X → Matrix m m ℬ}
    (h : ∀ x k i, ∑ l, M x k l • (θ * w x l i) = (∑ j, N x j i • w' x k j) * θ)
    (k i : m × X) :
    ∑ l, blockDiagonal M k l • (θ * blockDiagonal w l i) =
      (∑ j, blockDiagonal N j i • blockDiagonal w' k j) * θ := by
  obtain ⟨k, x⟩ := k
  obtain ⟨i, y⟩ := i
  simp only [Fintype.sum_prod_type, blockDiagonal_apply, mul_ite, mul_zero, ite_smul, zero_smul,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with hxy
  · subst hxy
    exact h x k i
  · simp

/-- The transformation by `N_x` on the right legs and by `θ` on the links carries `A^G(T)` to
`A^G(N T Nᵀ)`, when `θ V^x_{ik} θ⁻¹ = Σ_j (N_x)_{ji} V^x_{jk}` for the left legs `x`. The entries of
the link variables need not commute. -/
theorem tmul_mul_gaugedOp {V : L → Matrix m m ℬ} {N : R ⊕ L → Matrix m m ℂ} {θ : ℬ}
    (hθ : ∀ x i k, θ * V x i k = (∑ j, N (.inr x) j i • V x j k) * θ)
    (T : Matrix (m × (R ⊕ L)) (m × (R ⊕ L)) ℂ) :
    (secondQ (blockDiagonal (Sum.elim (N ∘ .inl) 1)) ⊗ₜ[ℂ] θ) * gaugedOp V T =
      gaugedOp V (blockDiagonal N * T * (blockDiagonal N)ᵀ) *
        (secondQ (blockDiagonal (Sum.elim (N ∘ .inl) 1)) ⊗ₜ[ℂ] θ) := by
  refine tmul_mul_exp_dressedPairingOf (blockDiagonal_covariance ?_) T
  rintro (x | x) k i
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply, hθ]

/-- **The Gauss law of a gauged fiducial operator.** Let the matrices `N_x`, one for every leg, be a
change of modes that fixes the fiducial state `exp(Σ T α† α†) |Ω⟩`, and let `θ` transform the link
variables of the left legs as `θ V^x_{ik} θ⁻¹ = Σ_j (N_x)_{ji} V^x_{jk}`. Then the transformation by
`N_x` on the right legs and by `θ` on the links, with nothing done to the virtual modes of the left
legs, commutes with `A^G`. The entries of the link variables are assumed to commute with one
another, as they do for an untruncated link. Source: arXiv:1607.08115, `mixedgauge`
(lines 914–926). -/
theorem commute_gaugedOp {V : L → Matrix m m ℬ}
    (hV : ∀ x i k y j l, Commute (V x i k) (V y j l)) {N : R ⊕ L → Matrix m m ℂ} {θ : ℬ}
    (hθ : ∀ x i k, θ * V x i k = (∑ j, N (.inr x) j i • V x j k) * θ)
    {T : Matrix (m × (R ⊕ L)) (m × (R ⊕ L)) ℂ}
    (hT : secondQ (blockDiagonal N) (gaussianState T) = gaussianState T) :
    Commute (secondQ (blockDiagonal (Sum.elim (N ∘ .inl) 1)) ⊗ₜ[ℂ] θ) (gaugedOp V T) := by
  have hW : ∀ k i l j, Commute (linkMatrix R V k i) (linkMatrix R V l j) := by
    rintro ⟨k, x | x⟩ ⟨i, x' | x'⟩ ⟨l, y | y⟩ ⟨j, y' | y'⟩ <;>
      simp only [linkMatrix, blockDiagonal_apply, Matrix.one_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.transpose_apply] <;> split_ifs <;> simp [hV]
  have h1 := (secondQ_gaussianState_eq_iff _ T).mp hT
  have h2 : gaugedOp V (blockDiagonal N * T * (blockDiagonal N)ᵀ) = gaugedOp V T := by
    rw [gaugedOp, gaugedOp, dressedPairingOf_id_congr hW (S := T)]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      ← Matrix.sub_mul, ← Matrix.mul_sub, h1]
  have h3 := tmul_mul_gaugedOp hθ T
  rwa [h2] at h3

/-- **A transformation of a link is a transformation of the virtual modes of its leg**: if `θ`
transforms the link variable of the left leg `x` by `θ V^x_{ik} θ⁻¹ = Σ_j C_{kj} V^x_{ij}` and
commutes with the other link variables, then `θ` and the change of modes `C` on the leg `x` carry
`A^G` to the same operator. For the right translation by `g`, `C = D(g)ᵀ`. Source:
arXiv:1607.08115, `Urrel` (lines 928–931). -/
theorem exists_mul_gaugedOp_eq {V : L → Matrix m m ℬ} {C : Matrix m m ℂ} {θ : ℬ} {x : L}
    (hx : ∀ i k, θ * V x i k = (∑ j, C k j • V x i j) * θ)
    (hy : ∀ y, y ≠ x → ∀ i k, Commute θ (V y i k))
    (T : Matrix (m × (R ⊕ L)) (m × (R ⊕ L)) ℂ) :
    ∃ A' : Module.End ℂ (Fock (m × (R ⊕ L))) ⊗[ℂ] ℬ,
      (1 ⊗ₜ[ℂ] θ) * gaugedOp V T = A' * (1 ⊗ₜ[ℂ] θ) ∧
      (secondQ (blockDiagonal (Function.update 1 (.inr x) C)) ⊗ₜ[ℂ] 1) * gaugedOp V T =
        A' * (secondQ (blockDiagonal (Function.update 1 (.inr x) C)) ⊗ₜ[ℂ] 1) := by
  let w' : R ⊕ L → Matrix m m ℬ :=
    Function.update (Sum.elim (fun _ ↦ 1) fun y ↦ (V y)ᵀ) (.inr x)
      (Matrix.of fun k i ↦ ∑ j, C k j • V x i j)
  have hw1 : ∀ y, w' (.inl y) = 1 := fun y ↦ Function.update_of_ne (by simp) _ _
  have hw2 : w' (.inr x) = Matrix.of fun k i ↦ ∑ j, C k j • V x i j := Function.update_self _ _ _
  have hw3 : ∀ y, y ≠ x → w' (.inr y) = (V y)ᵀ := fun y hyx ↦
    Function.update_of_ne (by simpa using hyx) _ _
  have hC : ∀ y, (Function.update 1 (.inr x) C : R ⊕ L → Matrix m m ℂ) (.inl y) = 1 := fun y ↦
    Function.update_of_ne (by simp) _ _
  have hC' : ∀ y, y ≠ x → (Function.update 1 (.inr x) C : R ⊕ L → Matrix m m ℂ) (.inr y) = 1 :=
    fun y hyx ↦ Function.update_of_ne (by simpa using hyx) _ _
  refine ⟨IsNilpotent.exp (dressedPairingOf id id (blockDiagonal w') T), ?_, ?_⟩
  · have h := tmul_mul_exp_dressedPairingOf (M := 1) (N := 1) (θ := θ) (W := linkMatrix R V)
      (W' := blockDiagonal w') ?_ T
    · rwa [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, secondQ_one] at h
    · have h1 : (1 : Matrix (m × (R ⊕ L)) (m × (R ⊕ L)) ℂ) = blockDiagonal 1 :=
        blockDiagonal_one.symm
      rw [h1]
      refine blockDiagonal_covariance ?_
      rintro (y | y) k i
      · rw [hw1]
        simp only [Pi.one_apply, Sum.elim_inl]
        simp [Matrix.one_apply]
      · simp only [Pi.one_apply, Sum.elim_inr]
        by_cases h : y = x
        · subst h
          rw [hw2]
          simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, ite_smul, one_smul,
            zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hx]
        · rw [hw3 y h]
          simp only [Matrix.transpose_apply, Matrix.one_apply, ite_smul, one_smul,
            zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          exact (hy y h _ _).eq
  · have h := tmul_mul_exp_dressedPairingOf (M := blockDiagonal (Function.update 1 (.inr x) C))
      (N := 1) (θ := 1) (W := linkMatrix R V) (W' := blockDiagonal w') ?_ T
    · rwa [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
    · have h1 : (1 : Matrix (m × (R ⊕ L)) (m × (R ⊕ L)) ℂ) = blockDiagonal 1 :=
        blockDiagonal_one.symm
      rw [h1]
      refine blockDiagonal_covariance ?_
      rintro (y | y) k i
      · rw [hw1, hC]
        simp only [Pi.one_apply, Sum.elim_inl]
        simp [Matrix.one_apply]
      · simp only [Pi.one_apply, Sum.elim_inr, one_mul, mul_one]
        by_cases h : y = x
        · subst h
          rw [hw2, Function.update_self]
          simp [Matrix.one_apply]
        · rw [hw3 y h, hC' y h]
          simp [Matrix.one_apply]

/-! ### The links of a gauge system -/

section System

variable {V E : Type*} [DecidableEq V] [Fintype E] {Λ : Lattice V E} {D : G →* Matrix m m ℂ}
  {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] [Ring 𝒜] [Algebra ℂ 𝒜]
  (S : GaugeSystem Λ D AL AM 𝒜)

/-- The transformation of the links at `v` on the link variable of an outgoing link:
`Θ̃_g U Θ̃_g⁻¹ = D(g) U`, where `Θ̃_g` is the left translation by `g⁻¹` in the convention of this
library. -/
theorem gaugeLinks_mul_U (g : G) {v : V} {e : E} (hs : Λ.src e = v) (hd : Λ.dst e ≠ v) (i k : m) :
    S.gaugeLinks (Pi.mulSingle v g⁻¹) * S.U e i k =
      (∑ j, D g i j • S.U e j k) * S.gaugeLinks (Pi.mulSingle v g⁻¹) := by
  have h : S.linkAct e (Pi.mulSingle v g⁻¹) = (S.link e).left g⁻¹ := by
    rw [GaugeSystem.linkAct_apply, hs, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hd,
      GaugeLink.leftRight_apply, map_one, mul_one]
  have h1 := congrFun (congrFun ((S.link e).left_U g⁻¹) i) k
  rw [inv_inv, ← h] at h1
  change S.gaugeLinks _ * S.linkEmb e _ = _
  rw [GaugeSystem.gaugeLinks_mul_linkEmb]
  congr 1
  refine (congrArg (S.linkEmb e) h1).trans ?_
  simp [Matrix.mul_apply, GaugeSystem.U, Algebra.smul_def]

/-- The same for the reverse link variable: `Θ̃_g Ū_{ik} Θ̃_g⁻¹ = Σ_j D(g⁻¹)_{ji} Ū_{jk}`, with
`Ū_{ik} = (U⁻¹)_{ki}`. -/
theorem gaugeLinks_mul_Urev (g : G) {v : V} {e : E} (hs : Λ.src e = v) (hd : Λ.dst e ≠ v)
    (i k : m) :
    S.gaugeLinks (Pi.mulSingle v g⁻¹) * S.Urev e k i =
      (∑ j, D g⁻¹ j i • S.Urev e k j) * S.gaugeLinks (Pi.mulSingle v g⁻¹) := by
  have h : S.linkAct e (Pi.mulSingle v g⁻¹) = (S.link e).left g⁻¹ := by
    rw [GaugeSystem.linkAct_apply, hs, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hd,
      GaugeLink.leftRight_apply, map_one, mul_one]
  have h1 := congrFun (congrFun ((S.link e).left_Urev g⁻¹) k) i
  rw [← h] at h1
  change S.gaugeLinks _ * S.linkEmb e _ = _
  rw [GaugeSystem.gaugeLinks_mul_linkEmb]
  congr 1
  refine (congrArg (S.linkEmb e) h1).trans ?_
  simp [Matrix.mul_apply, GaugeSystem.Urev, Algebra.smul_def, Algebra.commutes]

omit [DecidableEq V] [Fintype E] in
/-- The entries of the link variables of different links commute; for one link this is assumed. -/
theorem commute_U (hU : ∀ e i k j l, Commute ((S.link e).U i k) ((S.link e).U j l))
    (e e' : E) (i k j l : m) : Commute (S.U e i k) (S.U e' j l) := by
  by_cases h : e = e'
  · subst h
    exact (hU e i k j l).map (S.linkEmb e)
  · exact S.link_commute h _ _

omit [DecidableEq V] [Fintype E] in
/-- The entries of the reverse link variables of different links commute; for one link this is
assumed. -/
theorem commute_Urev (hU : ∀ e i k j l, Commute ((S.link e).Urev i k) ((S.link e).Urev j l))
    (e e' : E) (i k j l : m) : Commute (S.Urev e i k) (S.Urev e' j l) := by
  by_cases h : e = e'
  · subst h
    exact (hU e i k j l).map (S.linkEmb e)
  · exact S.link_commute h _ _

variable {S} {v : V} {out : L → E} {T : Matrix (m × (R ⊕ L)) (m × (R ⊕ L)) ℂ} {g : G}

/-- **The Gauss law of the gauged fiducial operator at an even vertex** `v`: if the virtual Gauss
transformation `Θ̃^r_g Θ̃^u_g Θ^l†_g Θ^d†_g Θ^p†_g` fixes the fiducial state, then
`Θ̃^s_g Θ̃^t_g Θ^l†_g Θ^d†_g Θ^p†_g`, with the transformations of the outgoing legs `r, u` replaced
by those of the links `s, t`, commutes with `A^G`. Source: arXiv:1607.08115, `mixedgauge`
(lines 914–926). -/
theorem commute_gaugedOp_even
    (hU : ∀ e i k j l, Commute ((S.link e).U i k) ((S.link e).U j l))
    (hs : ∀ x, Λ.src (out x) = v) (hd : ∀ x, Λ.dst (out x) ≠ v)
    (hT : secondQ (blockDiagonal (evenLeg R L D g)) (gaussianState T) = gaussianState T) :
    Commute (secondQ (blockDiagonal (Sum.elim (fun _ ↦ D g⁻¹) 1)) ⊗ₜ[ℂ]
        S.gaugeLinks (Pi.mulSingle v g⁻¹))
      (gaugedOp (fun x ↦ S.U (out x)) T) :=
  commute_gaugedOp (N := evenLeg R L D g) (fun _ i k _ j l ↦ commute_U S hU _ _ i k j l)
    (fun x i k ↦ gaugeLinks_mul_U S g (hs x) (hd x) i k) hT

/-- **The Gauss law of the gauged fiducial operator at an odd vertex** `v`, where the link
variables are `Ū = (U⁻¹)ᵀ`: if the virtual Gauss transformation
`Θ^r†_g Θ^u†_g Θ̃^l_g Θ̃^d_g Θ̃^p_g` fixes the fiducial state, then
`Θ̃^s_g Θ̃^t_g Θ̃^l_g Θ̃^d_g Θ̃^p_g` commutes with `A^G`. The matter transformation is
`Θ̃^p_g`, not its inverse. Source: arXiv:1607.08115, `gauging1` (lines 886–900) and
lines 933–940. -/
theorem commute_gaugedOp_odd
    (hU : ∀ e i k j l, Commute ((S.link e).Urev i k) ((S.link e).Urev j l))
    (hs : ∀ x, Λ.src (out x) = v) (hd : ∀ x, Λ.dst (out x) ≠ v)
    (hT : secondQ (blockDiagonal (oddLeg R L D g)) (gaussianState T) = gaussianState T) :
    Commute (secondQ (blockDiagonal (Sum.elim (fun _ ↦ (D g)ᵀ) 1)) ⊗ₜ[ℂ]
        S.gaugeLinks (Pi.mulSingle v g⁻¹))
      (gaugedOp (fun x ↦ (S.Urev (out x))ᵀ) T) :=
  commute_gaugedOp (N := oddLeg R L D g) (fun _ i k _ j l ↦ commute_Urev S hU _ _ k i l j)
    (fun x i k ↦ gaugeLinks_mul_Urev S g (hs x) (hd x) i k) hT

end System

end Gauging

end Vertex

end FermionicPEPS

end LGT
