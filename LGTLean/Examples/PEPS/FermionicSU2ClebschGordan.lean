/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.FermionicSU2Vertex
import LGTLean.Examples.PEPS.SU2ClebschGordanVertex
import QICLean.Algebra.Word.OrderedProduct

/-!
# The fermionic fiducial operator of the `SU(2)` Clebsch–Gordan tensor

Zohar and Burrello's fermionic fiducial operator for `SU(2)` with the spins `0` and `1/2` on every
leg (`AFermSU2`) is

`𝒜 = Σ_{j, m} A^{j_p m_p}_{j_l m_l; j_r m_r; j_u m_u; j_d m_d}
  Π_{a = p, l, r, u, d} [δ_{j_a, 0} (1 + τ_a a₊† a₋†) + δ_{j_a, 1/2} a†_{m_a}]`,

with `A` the Clebsch–Gordan tensor `CGtensor` and free parameters `τ_a`. The source refers for the
Gauss law to its proof for tensors with a tensor product structure, and for the even parity to the
`z` component of the Gauss law. The argument here is that a transformation `V` of determinant one
of the two modes of a leg fixes `1 + τ a₊† a₋†` and rotates `a_m†` by `V`, so it acts on the family
of operators of the leg by the matrix `1 ⊕ V` of the spins `0` and `1/2`
(`secondQ_mul_legOp`). The operator with the tensor `A` therefore transforms into the operator with
the transformed tensor (`secondQ_mul_fiducialOp`), and the Gauss law for `𝒜` follows from that for
`A`, for every value of `τ`. The even parity is the Gauss law at the element `-1` of `SU(2)`.

The order of the factors is that of the source, `p, l, r, u, d` (`legOrder`). The legs `p, l, d`
are right legs and `r, u` left legs in `LGT.FermionicPEPS.evenLeg`. The two modes of a leg are
numbered by the basis of the defining representation, which is the index `a = j + m` of
`LGTLean/Examples/PEPS/SU2ClebschGordanVertex.lean`; exchanging the names `+` and `-` changes the
sign of `τ_a` only.

* `LGT.FermionicPEPS.SU2.commute_vertexOp` — the Gauss law for any tensor of intertwiners.
* `LGT.FermionicPEPS.SU2.commute_parity_vertexOp` — the even parity.
* `LGT.FermionicPEPS.SU2.cgVertex_apply` — the formula `CGtensor` on the spins `0` and `1/2`.
* `LGT.FermionicPEPS.SU2.commute_evenGauss_vertexOp_cgVertex`,
  `LGT.FermionicPEPS.SU2.evenGauss_vertexOp_cgVertex_one`,
  `LGT.FermionicPEPS.SU2.commute_parity_vertexOp_cgVertex` — the Gauss law of `𝒜` and of the
  fiducial state `𝒜 |Ω⟩`, and the parity of `𝒜`, for `AFermSU2`.

Source: Zohar and Burrello, arXiv:1511.08426, `GIPEPS.tex`: `AFermSU2` (lines 671–677), parity
(lines 681–683), `CGtensor` (lines 325–331).
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock

namespace SU2

open SU2Irreps LGT.PEPS LGT.PEPS.SU2CG

/-! ### The operators of a leg -/

/-- The spins of a leg in the truncation of the source: the label `0` is the spin `0` and the label
`1` the spin `1/2`, given by the doubled spin. Source: arXiv:1511.08426, line 604. -/
def legSpin : Fin 2 → ℕ :=
  ![0, 1]

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The factor of a leg in `AFermSU2`**: `1 + τ_a a₊† a₋†` for the spin `0`, which is a singlet,
and `a_m†` for the spin `1/2`. Source: arXiv:1511.08426, `AFermSU2` (lines 671–677). -/
def legOp (τ : X → ℂ) (x : X) : SpinBasis legSpin → Module.End ℂ (Fock (Fin 2 × X))
  | ⟨0, _⟩ => 1 + τ x • (cdag (0, x) * cdag (1, x))
  | ⟨1, m⟩ => cdag (m, x)

/-- The matrix `1 ⊕ V` of a transformation `V` of the two colours on the spins `0` and `1/2` of a
leg. For `V = ρ(g)` it is `LGT.PEPS.SU2CG.spinRep ρ legSpin g`. -/
def legMatrix (V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (SpinBasis legSpin) (SpinBasis legSpin) ℂ :=
  blockDiagonal' fun i ↦ wigner (legSpin i) V

/-- `1 ⊕ Vᵀ = (1 ⊕ V)ᵀ`. -/
theorem legMatrix_transpose (V : Matrix (Fin 2) (Fin 2) ℂ) : legMatrix Vᵀ = (legMatrix V)ᵀ := by
  rw [legMatrix, legMatrix, blockDiagonal'_transpose]
  simp only [wigner_transpose]

omit [Fintype X] [DecidableEq X] in
/-- The column of `1 ⊕ V` at the spin `0`. -/
theorem sum_legMatrix_smul_zero {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (V : Matrix (Fin 2) (Fin 2) ℂ) (f : SpinBasis legSpin → A) :
    ∑ k, legMatrix V k ⟨0, (0 : Fin 1)⟩ • f k = f ⟨0, (0 : Fin 1)⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two]
  have h1 : ∀ y, legMatrix V ⟨1, y⟩ ⟨0, (0 : Fin 1)⟩ = 0 := fun y ↦
    blockDiagonal'_apply_ne (fun i ↦ wigner (legSpin i) V) _ _ one_ne_zero
  have h0 : ∀ y : Fin 1, legMatrix V ⟨0, y⟩ ⟨0, (0 : Fin 1)⟩ = 1 := fun y ↦ by
    obtain rfl := Subsingleton.elim y 0
    exact (blockDiagonal'_apply_eq (fun i ↦ wigner (legSpin i) V) _ _ _).trans
      (congrFun (congrFun (wigner_zero V) 0) 0)
  simp only [h1, zero_smul, Finset.sum_const_zero, add_zero]
  exact (Fin.sum_univ_one (fun y : Fin 1 ↦
    legMatrix V ⟨0, y⟩ ⟨0, (0 : Fin 1)⟩ • f ⟨0, y⟩)).trans (by rw [h0, one_smul])

/-- A column of `1 ⊕ V` at the spin `1/2`. -/
theorem sum_legMatrix_smul_one {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (V : Matrix (Fin 2) (Fin 2) ℂ) (f : SpinBasis legSpin → A) (m : Fin 2) :
    ∑ k, legMatrix V k ⟨1, m⟩ • f k = V 0 m • f ⟨1, (0 : Fin 2)⟩ + V 1 m • f ⟨1, (1 : Fin 2)⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two]
  have h1 : ∀ y, legMatrix V ⟨0, y⟩ ⟨1, m⟩ = 0 := fun y ↦
    blockDiagonal'_apply_ne (fun i ↦ wigner (legSpin i) V) _ _ zero_ne_one
  have h0 : ∀ y : Fin 2, legMatrix V ⟨1, y⟩ ⟨1, m⟩ = V y m := fun y ↦
    (blockDiagonal'_apply_eq (fun i ↦ wigner (legSpin i) V) _ _ _).trans
      (congrFun (congrFun (wigner_spinHalf V) y) m)
  simp only [h1, zero_smul, Finset.sum_const_zero, zero_add]
  exact (Fin.sum_univ_two (fun y : Fin 2 ↦ legMatrix V ⟨1, y⟩ ⟨1, m⟩ • f ⟨1, y⟩)).trans
    (by rw [h0, h0])

/-- **The operators of a leg transform as the spins `0` and `1/2`**: for `det V = 1`,
`1 + τ a₊† a₋†` is fixed, and `a_m† ↦ Σ_n V_{nm} a_n†`. Source: arXiv:1511.08426, line 656. -/
theorem secondQ_mul_legOp (τ : X → ℂ) {N : X → Matrix (Fin 2) (Fin 2) ℂ} (hN : ∀ x, (N x).det = 1)
    (x : X) (k : SpinBasis legSpin) :
    secondQ (blockDiagonal N) * legOp τ x k =
      (∑ k', legMatrix (N x) k' k • legOp τ x k') * secondQ (blockDiagonal N) := by
  have h : ∀ m, secondQ (blockDiagonal N) * cdag (m, x) =
      (N x 0 m • cdag (0, x) + N x 1 m • cdag (1, x)) * secondQ (blockDiagonal N) := fun m ↦ by
    rw [secondQ_mul_cdag, Fintype.sum_prod_type]
    simp [blockDiagonal_apply, ite_smul, Fin.sum_univ_two]
  obtain ⟨i, m⟩ := k
  fin_cases i
  · obtain rfl : m = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans ?_ (congrArg (· * _) (sum_legMatrix_smul_zero (N x) (legOp τ x)).symm)
    change secondQ (blockDiagonal N) * (1 + τ x • (cdag (0, x) * cdag (1, x))) =
      (1 + τ x • (cdag (0, x) * cdag (1, x))) * secondQ (blockDiagonal N)
    have h01 : (N x 0 0 • cdag (0, x) + N x 1 0 • cdag (1, x)) *
        (N x 0 1 • cdag (0, x) + N x 1 1 • cdag (1, x)) =
          (cdag (0, x) * cdag (1, x) : Module.End ℂ (Fock (Fin 2 × X))) := by
      have hs : (cdag (1, x) * cdag (0, x) : Module.End ℂ (Fock (Fin 2 × X))) =
          -(cdag (0, x) * cdag (1, x)) := eq_neg_of_add_eq_zero_left (cdag_cdag _ _)
      have hd := hN x
      rw [det_fin_two] at hd
      simp only [add_mul, mul_add, smul_mul_smul_comm, cdag_mul_self, hs, smul_zero, zero_add,
        add_zero, smul_neg]
      rw [← neg_smul, ← add_smul]
      convert one_smul ℂ _ using 2
      linear_combination hd
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, h,
      mul_assoc, h, ← mul_assoc, h01]
  · exact (h m).trans (congrArg (· * _) (sum_legMatrix_smul_one (N x) (legOp τ x) m).symm)

/-- **The fiducial operator with the tensor `A`**: `Σ_q A(q) O_{e(0)}(q_0) ⋯ O_{e(N-1)}(q_{N-1})`,
with `O_x` the operators of the leg `x` and `e` the order of the legs in the product. Source:
arXiv:1511.08426, `AFermSU2` (lines 671–677). -/
def fiducialOp {N : ℕ} (e : Fin N → X) (τ : X → ℂ) (A : (Fin N → SpinBasis legSpin) → ℂ) :
    Module.End ℂ (Fock (Fin 2 × X)) :=
  ∑ q, A q • (List.ofFn fun i ↦ legOp τ (e i) (q i)).prod

/-- Moving an operator through an ordered product, factor by factor. -/
theorem mul_prod_ofFn {A : Type*} [Ring A] {S : A} {N : ℕ} {f f' : Fin N → A}
    (h : ∀ i, S * f i = f' i * S) : S * (List.ofFn f).prod = (List.ofFn f').prod * S := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc, h, mul_assoc,
      ih fun i ↦ h i.succ, mul_assoc]

/-- **A transformation of the modes acts on the tensor of the fiducial operator**: with
transformations `N_x` of determinant one on the legs, `Λ(N) 𝒜[A] = 𝒜[(⊗ (1 ⊕ N)) A] Λ(N)`. -/
theorem secondQ_mul_fiducialOp {n : ℕ} (e : Fin n → X) (τ : X → ℂ)
    {N : X → Matrix (Fin 2) (Fin 2) ℂ} (hN : ∀ x, (N x).det = 1)
    (A : (Fin n → SpinBasis legSpin) → ℂ) :
    secondQ (blockDiagonal N) * fiducialOp e τ A =
      fiducialOp e τ (fun q' ↦ ∑ q, (∏ i, legMatrix (N (e i)) (q' i) (q i)) * A q) *
        secondQ (blockDiagonal N) := by
  have h : ∀ q : Fin n → SpinBasis legSpin,
      secondQ (blockDiagonal N) * (List.ofFn fun i ↦ legOp τ (e i) (q i)).prod =
        (∑ q' : Fin n → SpinBasis legSpin, (∏ i, legMatrix (N (e i)) (q' i) (q i)) •
          (List.ofFn fun i ↦ legOp τ (e i) (q' i)).prod) * secondQ (blockDiagonal N) := fun q ↦ by
    rw [mul_prod_ofFn fun i ↦ secondQ_mul_legOp τ hN (e i) (q i), List.prod_ofFn_sum]
    simp only [List.prod_ofFn_smul]
  simp only [fiducialOp, Finset.mul_sum, mul_smul_comm, h, Finset.sum_mul, Finset.sum_smul,
    smul_mul_assoc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-! ### The fiducial operator of a vertex -/

/-- The legs `p, l, r, u, d` in the order of the product in `AFermSU2`. The right legs are
`p = inl 0`, `l = inl 1`, `d = inl 2`, the left legs `r = inr 0` and `u = inr 1`. Source:
arXiv:1511.08426, lines 671–677. -/
def legOrder : Fin 5 → Fin 3 ⊕ Fin 2 :=
  ![.inl 0, .inl 1, .inr 0, .inr 1, .inl 2]

/-- The configuration of the legs `p, l, r, u, d` as `(((l, d), p), (r, u))`, the row and column of
the Clebsch–Gordan tensor. -/
def configEquiv (S : Type*) : (Fin 5 → S) ≃ ((S × S) × S) × (S × S) where
  toFun q := (((q 1, q 4), q 0), (q 2, q 3))
  invFun y := ![y.1.2, y.1.1.1, y.2.1, y.2.2, y.1.1.2]
  left_inv q := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- **The operator `𝒜` of `AFermSU2`**, for a tensor `A` with the row `((l, d), p)` and the column
`(r, u)`. Source: arXiv:1511.08426, `AFermSU2` (lines 671–677). -/
def vertexOp (τ : Fin 3 ⊕ Fin 2 → ℂ)
    (A : Matrix ((SpinBasis legSpin × SpinBasis legSpin) × SpinBasis legSpin)
      (SpinBasis legSpin × SpinBasis legSpin) ℂ) :
    Module.End ℂ (Fock (Fin 2 × (Fin 3 ⊕ Fin 2))) :=
  fiducialOp legOrder τ fun q ↦ A (configEquiv _ q).1 (configEquiv _ q).2

variable {G : Type*} [Group G] {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ}

/-- The virtual Gauss law of a tensor of intertwiners, in the form in which the Gauss transformation
of the fermions acts on it. Source: arXiv:1511.08426, `eqsym1` (lines 306–311). -/
theorem sum_legMatrix_mul (g : G)
    {A : Matrix ((SpinBasis legSpin × SpinBasis legSpin) × SpinBasis legSpin)
      (SpinBasis legSpin × SpinBasis legSpin) ℂ}
    (hA : ∀ g, ((spinRep ρ legSpin g ⊗ₖ spinRep ρ legSpin g) ⊗ₖ spinRep ρ legSpin g) * A =
      A * (spinRep ρ legSpin g ⊗ₖ spinRep ρ legSpin g)) (q' : Fin 5 → SpinBasis legSpin) :
    ∑ q, (∏ i, legMatrix (evenLeg (Fin 3) (Fin 2) ρ g (legOrder i)) (q' i) (q i)) *
        A (configEquiv _ q).1 (configEquiv _ q).2 =
      A (configEquiv _ q').1 (configEquiv _ q').2 := by
  have h1 : ((spinRep ρ legSpin g⁻¹ ⊗ₖ spinRep ρ legSpin g⁻¹) ⊗ₖ spinRep ρ legSpin g⁻¹) * A *
      (spinRep ρ legSpin g ⊗ₖ spinRep ρ legSpin g) = A := by
    rw [hA, Matrix.mul_assoc, ← mul_kronecker_mul, ← map_mul, inv_mul_cancel, map_one,
      one_kronecker_one, Matrix.mul_one]
  have hD : ∀ g, legMatrix (ρ g) = spinRep ρ legSpin g := fun _ ↦ rfl
  conv_rhs => rw [← h1]
  rw [← (configEquiv _).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Equiv.apply_symm_apply, Fin.prod_univ_five]
  change legMatrix (ρ g⁻¹) (q' 0) x.2 * legMatrix (ρ g⁻¹) (q' 1) x.1.1 *
      legMatrix (ρ g)ᵀ (q' 2) y.1 * legMatrix (ρ g)ᵀ (q' 3) y.2 *
      legMatrix (ρ g⁻¹) (q' 4) x.1.2 * A x y =
    spinRep ρ legSpin g⁻¹ (q' 1) x.1.1 * spinRep ρ legSpin g⁻¹ (q' 4) x.1.2 *
      spinRep ρ legSpin g⁻¹ (q' 0) x.2 * A x y *
      (spinRep ρ legSpin g y.1 (q' 2) * spinRep ρ legSpin g y.2 (q' 3))
  rw [legMatrix_transpose, hD, hD, transpose_apply, transpose_apply]
  ring

/-- **The Gauss law of the fermionic fiducial operator**: when the tensor `A` intertwines the
representation of the legs `l, d, p` with that of the legs `r, u`, the operator `𝒜` commutes with
the virtual Gauss transformations, for all parameters `τ_a`. Source: arXiv:1511.08426, `AFermSU2`
(lines 671–677). -/
theorem commute_vertexOp (hρ : ∀ g, (ρ g).det = 1) (τ : Fin 3 ⊕ Fin 2 → ℂ)
    {A : Matrix ((SpinBasis legSpin × SpinBasis legSpin) × SpinBasis legSpin)
      (SpinBasis legSpin × SpinBasis legSpin) ℂ}
    (hA : ∀ g, ((spinRep ρ legSpin g ⊗ₖ spinRep ρ legSpin g) ⊗ₖ spinRep ρ legSpin g) * A =
      A * (spinRep ρ legSpin g ⊗ₖ spinRep ρ legSpin g)) (g : G) :
    Commute (secondQ (blockDiagonal (evenLeg (Fin 3) (Fin 2) ρ g))) (vertexOp τ A) := by
  have hN : ∀ x, (evenLeg (Fin 3) (Fin 2) ρ g x).det = 1 := by
    rintro (x | x)
    · exact hρ _
    · exact (det_transpose _).trans (hρ _)
  refine (secondQ_mul_fiducialOp legOrder τ hN _).trans ?_
  simp only [sum_legMatrix_mul g hA]
  rfl

/-- **The fiducial operator has even fermionic parity**, when the group contains an element
represented by `-1`. Source: arXiv:1511.08426, lines 681–683. -/
theorem commute_parity_vertexOp (hρ : ∀ g, (ρ g).det = 1) (τ : Fin 3 ⊕ Fin 2 → ℂ)
    {A : Matrix ((SpinBasis legSpin × SpinBasis legSpin) × SpinBasis legSpin)
      (SpinBasis legSpin × SpinBasis legSpin) ℂ}
    (hA : ∀ g, ((spinRep ρ legSpin g ⊗ₖ spinRep ρ legSpin g) ⊗ₖ spinRep ρ legSpin g) * A =
      A * (spinRep ρ legSpin g ⊗ₖ spinRep ρ legSpin g)) {g : G} (hg : ρ g = -1) :
    Commute parity (vertexOp τ A) := by
  have hi : ρ g⁻¹ = -1 := by
    have h := map_mul ρ g⁻¹ g
    rw [inv_mul_cancel, map_one, hg, mul_neg, mul_one] at h
    rw [h, neg_neg]
  have h : blockDiagonal (evenLeg (Fin 3) (Fin 2) ρ g) = -1 := by
    rw [← blockDiagonal_one, ← blockDiagonal_neg]
    congr 1
    ext1 x
    rcases x with x | x
    · exact hi
    · exact (congrArg Matrix.transpose hg).trans (by simp)
  have h2 := commute_vertexOp hρ τ hA g
  rwa [h, secondQ_neg_one] at h2

/-! ### Clebsch–Gordan tensors -/

section ClebschGordan

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
  (t₁ : κ₁ → ℕ) (t₂ : κ₂ → ℕ)

/-- **The Clebsch–Gordan tensor `CGtensor` on the spins `0` and `1/2`**, with weights
`α^{p k₁ k₂}_{l r u d}` and intermediate spins `j₁`, `j₂` from the families `t₁`, `t₂`. By the
triangle rule only the intermediate spins `0`, `1/2` and `1` contribute, so these families may be
taken to be `![0, 1, 2]` in doubled spins. Source: arXiv:1511.08426, `CGtensor` (lines 325–331). -/
def cgVertex (α : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → κ₁ → κ₂ → ℂ) :
    Matrix ((SpinBasis legSpin × SpinBasis legSpin) × SpinBasis legSpin)
      (SpinBasis legSpin × SpinBasis legSpin) ℂ :=
  RepBasis.cgMatrix (fun x ↦ (x.1.1, x.2.1)) Sigma.fst Sigma.fst Sigma.fst
    (fun x ↦ (x.1.1, x.2.1)) (fun a p k₁ k₂ b ↦ α p a.1 b.1 b.2 a.2 k₁ k₂)
    (cgPair legSpin legSpin t₁) (cgPair t₁ legSpin t₂) (cgPair legSpin legSpin t₂)ᵀ

/-- **The explicit formula** `CGtensor`. Source: arXiv:1511.08426, lines 325–331. -/
theorem cgVertex_apply (α : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → κ₁ → κ₂ → ℂ)
    (l d p r u : SpinBasis legSpin) :
    cgVertex t₁ t₂ α ((l, d), p) (r, u) =
      ∑ k₁, ∑ k₂, α p.1 l.1 r.1 u.1 d.1 k₁ k₂ *
        ∑ m₁ : Fin (t₁ k₁ + 1), ∑ m₂ : Fin (t₂ k₂ + 1),
          (TauCeti.SU2.clebschGordan (legSpin l.1) (legSpin d.1) (t₁ k₁) l.2 d.2 m₁ *
            TauCeti.SU2.clebschGordan (t₁ k₁) (legSpin p.1) (t₂ k₂) m₁ p.2 m₂ *
            TauCeti.SU2.clebschGordan (legSpin r.1) (legSpin u.1) (t₂ k₂) r.2 u.2 m₂ : ℂ) := by
  simp only [cgVertex, RepBasis.cgMatrix, of_apply, Fintype.sum_sigma, cgPair, transpose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_comm]

/-- The Clebsch–Gordan tensor intertwines the representation of the legs `l, d, p` with that of the
legs `r, u`. Source: arXiv:1511.08426, Appendix A (lines 788–866). -/
theorem cgVertex_intertwines (hρ : ∀ g, (ρ g).det = 1)
    (α : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → κ₁ → κ₂ → ℂ) (g : G) :
    ((spinRep ρ legSpin g ⊗ₖ spinRep ρ legSpin g) ⊗ₖ spinRep ρ legSpin g) * cgVertex t₁ t₂ α =
      cgVertex t₁ t₂ α * (spinRep ρ legSpin g ⊗ₖ spinRep ρ legSpin g) := by
  classical
  have hD : RepBasis.PreservesLabels Sigma.fst (spinRep ρ legSpin g) := preservesLabels_spinRep g
  exact RepBasis.cgMatrix_intertwines _ (hD.kronecker hD) hD (preservesLabels_spinRep g)
    (preservesLabels_spinRep g) (hD.kronecker hD) (spinRep_kronecker_mul_cgPair hρ g)
    (spinRep_kronecker_mul_cgPair hρ g) (spinRep_mul_transpose_cgPair hρ g)

/-- The defining representation of `SU(2)` has determinant one. -/
theorem det_subtype (g : SU2) :
    ((Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ) : SU2 →* _) g).det = 1 :=
  g.property.2

/-- **The operator `AFermSU2` satisfies the Gauss law**: it commutes with the virtual Gauss
transformation of every `g ∈ SU(2)`, for all weights `α` and all `τ_a`. Source: arXiv:1511.08426,
`AFermSU2` (lines 671–677). -/
theorem commute_evenGauss_vertexOp_cgVertex (τ : Fin 3 ⊕ Fin 2 → ℂ)
    (α : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → κ₁ → κ₂ → ℂ) (g : SU2) :
    Commute (secondQ (evenGauss (Fin 3) (Fin 2) g)) (vertexOp τ (cgVertex t₁ t₂ α)) :=
  commute_vertexOp det_subtype τ (cgVertex_intertwines t₁ t₂ det_subtype α) g

/-- **The fiducial state `𝒜 |Ω⟩` of `AFermSU2` satisfies the Gauss law.** Source: arXiv:1511.08426,
`eqsym1` (lines 306–311) and `AFermSU2` (lines 671–677). -/
theorem evenGauss_vertexOp_cgVertex_one (τ : Fin 3 ⊕ Fin 2 → ℂ)
    (α : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → κ₁ → κ₂ → ℂ) (g : SU2) :
    secondQ (evenGauss (Fin 3) (Fin 2) g) (vertexOp τ (cgVertex t₁ t₂ α) 1) =
      vertexOp τ (cgVertex t₁ t₂ α) 1 := by
  have h := LinearMap.congr_fun (commute_evenGauss_vertexOp_cgVertex t₁ t₂ τ α g).eq 1
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, secondQ_apply_one] at h

/-- **The operator `AFermSU2` has even fermionic parity.** Source: arXiv:1511.08426,
lines 681–683. -/
theorem commute_parity_vertexOp_cgVertex (τ : Fin 3 ⊕ Fin 2 → ℂ)
    (α : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → κ₁ → κ₂ → ℂ) :
    Commute parity (vertexOp τ (cgVertex t₁ t₂ α)) := by
  have h : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ :=
    ⟨Matrix.mem_unitaryGroup_iff.2 (by simp), by simp [Matrix.det_fin_two]⟩
  exact commute_parity_vertexOp det_subtype τ (cgVertex_intertwines t₁ t₂ det_subtype α)
    (g := ⟨-1, h⟩) rfl

end ClebschGordan

end SU2

end FermionicPEPS

end LGT
