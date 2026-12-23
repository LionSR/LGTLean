/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.ClebschGordanVertex
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Realization.SU2Schur

/-!
# The `SU(2)` Clebsch–Gordan vertex tensor

Zohar and Burrello's vertex tensor (`CGtensor`) with the Clebsch–Gordan coefficients of `SU(2)`:

`A^{j_p m_p}_{l r u d} = Σ_{j₁ j₂} α^{j_p j₁ j₂}_{j_l j_r j_u j_d}
  ⟨j_l m_l j_d m_d | j₁ m₁⟩ ⟨j₁ m₁ j_p m_p | j₂ m₂⟩ ⟨j₂ m₂ | j_r m_r j_u m_u⟩`.

The coefficients are those of Racah's formula (`TauCeti.SU2.clebschGordan`, Condon–Shortley
phases, real), in the doubled-spin indices `a = j + m`; the representation of spin `j` is the
Wigner matrix `D^j(g)` of `LGTLean/Realization/SU2Wigner.lean`. A virtual leg carries a direct sum
`⊕_i V_{s i}` of irreducible representations, possibly with repetitions (`SpinBasis s`), and so
does the matter at a vertex; the intermediate spins `j₁` and `j₂` range over all spins.

The intertwining property of the coefficients for all spins
(`LGT.SU2Irreps.sum_clebschGordan_mul_wigner_mul_wigner`) gives the three intertwining
hypotheses of `LGT.PEPS.RepBasis.cgMatrix_intertwines`: `⟨j_l j_d | j₁⟩` and `⟨j₁ j_p | j₂⟩`
map the coupled representation into the product one, and `⟨j₂ | j_r j_u⟩` maps the product
representation onto the coupled one. Hence the tensor satisfies the virtual Gauss law `eqsym1`,
and with the link tensors of `eqBten2` (which satisfy `eqsym2`) it gives a state invariant under
every local gauge transformation, for the group `SU(2)` itself and more generally for any group
mapped into the `2 × 2` matrices of determinant one.

The legs are ordered as in the source: the two legs at the targets of their links are `l` and
`d`, coupled in this order, and the two at the sources are `r` and `u`
(`LGT.PEPS.SU2CG.LegOrder`). On the square lattice of the source, links point right and up.

Nothing is truncated: the legs, the links and the matter carry families `s : ι → ℕ` and
`sP : ιP → ℕ` of spins of any size, such as all spins (`ι = ℕ`, `s J = J`). By the triangle rule
only finitely many intermediate spins `j₁`, `j₂` contribute to an entry of the tensor
(`LGT.PEPS.SU2CG.finite_support_cgTerm`), and the gauge transformations preserve the finitely many
spins of a configuration of the legs, so `eqsym1` for all spins follows from its proof for finite
families. The state is given by its coefficients, of which infinitely many may be nonzero; the
vectors are in `LGTLean/Examples/PEPS/SU2Untruncated.lean`. The theorems for finite families, with
the bond dimension of the source (line 254), are the instances in which the matrices are finite.

Source: Zohar and Burrello, arXiv:1511.08426, `CGtensor` (lines 325–331), `eqsym1`
(lines 306–311), Appendix A (lines 788–866), `eqBten2` (lines 434–437).

## Main definitions

* `LGT.PEPS.SU2CG.spinMatrix` — the matrix `⊕_i D^{s i}(ρ g)` on `SpinBasis s`, for any family of
  spins; `LGT.PEPS.SU2CG.spinRep` is the representation for a finite family.
* `LGT.PEPS.SU2CG.cgPair` — the matrix `⟨j₁ m₁ j₂ m₂ | j m⟩` on sums of spins.
* `LGT.PEPS.SU2CG.vertexTensor` — `CGtensor` with any finite families of intermediate spins.
* `LGT.PEPS.SU2CG.cgTensor` — `CGtensor` with the sum over all intermediate spins, for any
  families of spins on the legs and the matter; `LGT.PEPS.SU2CG.cgTerm` is its summand.

## Main results

* `LGT.PEPS.SU2CG.spinRep_kronecker_mul_cgPair`, `LGT.PEPS.SU2CG.spinRep_mul_transpose_cgPair` —
  the Clebsch–Gordan matrices are intertwiners.
* `LGT.PEPS.SU2CG.vertexTensor_apply` — the explicit formula of `CGtensor`.
* `LGT.PEPS.SU2CG.finite_support_cgTerm`, `LGT.PEPS.SU2CG.cgTensor_eq_sum` — the sum over all
  intermediate spins is finite, by the triangle rule.
* `LGT.PEPS.SU2CG.cgTensor_of_lowestWeight` — the entries at lowest weight are the weights `α`.
* `LGT.PEPS.SU2CG.cgTensor_rowSym` — `eqsym1` for any families of spins, such as all spins;
  `LGT.PEPS.SU2CG.vertexTensor_sym`, `LGT.PEPS.SU2CG.cgTensor_sym` for finite families.
* `LGT.PEPS.SU2CG.gpeps_cgTensor_rowInvariant` — **gauge invariance of the state** without
  truncation, for arbitrary weights.
* `LGT.PEPS.SU2CG.gpeps_cgTensor_invariant`, `LGT.PEPS.SU2CG.gpeps_cgTensor_invariant_SU2` —
  the case of finitely many spins, for any group mapped into `SL(2, ℂ)` and for `SU(2)`.
* `LGT.PEPS.SU2CG.gpeps_cgTensor_invariant_squareTorus` — the same on the square lattice of the
  source (`LGT.PEPS.SU2CG.squareLegOrder`), with periodic boundary conditions.
-/

open Matrix TauCeti.SU2 LGT.SU2Irreps
open scoped Kronecker

noncomputable section

namespace LGT

namespace PEPS

namespace SU2CG

/-! ### Sums of irreducible representations -/

section Rep

variable {G : Type*} [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) ℂ)

/-- The basis `|i, a⟩` of a direct sum `⊕_i V_{s i}` of irreducible representations of `SU(2)`,
`V_J` of doubled spin `J` with basis `a = j + m ∈ {0, …, J}`; a label `i` may repeat a spin.
Source: arXiv:1511.08426, the states `|j m⟩` of lines 279–281, with copies of a representation
(line 333). -/
abbrev SpinBasis {ι : Type*} (s : ι → ℕ) : Type _ :=
  Σ i : ι, Fin (s i + 1)

section AnySet

variable {ι : Type*} [DecidableEq ι] (s : ι → ℕ)

/-- The matrix `⊕_i D^{s i}(ρ g)` on `SpinBasis s`, by the Wigner matrices, for a set of labels of
any size, such as all spins. Source: arXiv:1511.08426, the Wigner matrices `D^j(g)` of lines
282–285. -/
def spinMatrix (g : G) : Matrix (SpinBasis s) (SpinBasis s) ℂ :=
  blockDiagonal' fun i ↦ wigner (s i) (ρ g)

variable {ρ s}

/-- The entries of `spinMatrix` within one sector are those of the Wigner matrix `D^j(g)`.
Source: arXiv:1511.08426, lines 282–285. -/
theorem spinMatrix_apply_same (g : G) (i : ι) (a b : Fin (s i + 1)) :
    spinMatrix ρ s g ⟨i, a⟩ ⟨i, b⟩ = wigner (s i) (ρ g) a b :=
  blockDiagonal'_apply_eq (fun i ↦ wigner (s i) (ρ g)) _ _ _

/-- `spinMatrix` does not mix sectors: a group element acts within each representation `j`.
Source: arXiv:1511.08426, lines 279–285. -/
theorem spinMatrix_apply_ne (g : G) {i i' : ι} (a : Fin (s i + 1)) (b : Fin (s i' + 1))
    (h : i ≠ i') : spinMatrix ρ s g ⟨i, a⟩ ⟨i', b⟩ = 0 :=
  blockDiagonal'_apply_ne (fun i ↦ wigner (s i) (ρ g)) _ _ h

/-- `spinMatrix` does not mix sectors, in the form of `RepBasis.PreservesLabels`. Source:
arXiv:1511.08426, lines 279–285. -/
theorem preservesLabels_spinMatrix (g : G) :
    RepBasis.PreservesLabels Sigma.fst (spinMatrix ρ s g) := by
  rintro ⟨i, a⟩ ⟨i', b⟩ h
  by_contra h'
  exact h (spinMatrix_apply_ne g a b h')

omit [DecidableEq ι] in
/-- Every sector of `SpinBasis s` is finite: it is the basis of one irreducible representation. -/
theorem finite_sector (i : ι) : (Sigma.fst ⁻¹' {i} : Set (SpinBasis s)).Finite :=
  (Set.finite_range (Sigma.mk i)).subset fun x hx ↦ by
    obtain ⟨i', a⟩ := x
    obtain rfl : i' = i := hx
    exact ⟨a, rfl⟩

/-- A row of `spinMatrix` contracted with a vector: only the sector of the row contributes, as in
the sums over `m'` of arXiv:1511.08426, Appendix A (lines 801–809). -/
theorem finsum_spinMatrix_mul (g : G) (i : ι) (a : Fin (s i + 1)) (f : SpinBasis s → ℂ) :
    ∑ᶠ y, spinMatrix ρ s g ⟨i, a⟩ y * f y = ∑ b, wigner (s i) (ρ g) a b * f ⟨i, b⟩ := by
  rw [← finsum_comp_injective (sigma_mk_injective (i := i)), finsum_eq_sum_of_fintype]
  · simp only [spinMatrix_apply_same]
  · rintro ⟨i', b⟩ h
    obtain rfl : i = i' := preservesLabels_spinMatrix g _ _ (left_ne_zero_of_mul h)
    exact ⟨b, rfl⟩

/-- **The matrices `spinMatrix` form a representation**, for any set of labels. -/
theorem finMul_spinMatrix (g h : G) :
    finMul (spinMatrix ρ s g) (spinMatrix ρ s h) = spinMatrix ρ s (g * h) := by
  ext ⟨i, a⟩ ⟨i', b⟩
  rw [finMul, finsum_spinMatrix_mul]
  by_cases hi : i = i'
  · subst hi
    simp only [spinMatrix_apply_same]
    rw [map_mul, wigner_mul, Matrix.mul_apply]
  · simp [spinMatrix_apply_ne _ _ _ hi]

theorem spinMatrix_one : spinMatrix ρ s 1 = 1 := by
  simp_rw [spinMatrix, map_one, wigner_one]
  exact blockDiagonal'_one

/-- The matrices of a sum of representations restrict to those of a subfamily. -/
theorem spinMatrix_sigmaMap {ι' : Type*} [DecidableEq ι'] {f : ι' → ι} (hf : f.Injective) (g : G)
    (x y : SpinBasis (s ∘ f)) :
    spinMatrix ρ s g (Sigma.map f (fun _ ↦ id) x) (Sigma.map f (fun _ ↦ id) y) =
      spinMatrix ρ (s ∘ f) g x y := by
  obtain ⟨i, a⟩ := x
  obtain ⟨i', b⟩ := y
  by_cases h : i = i'
  · subst h
    exact (spinMatrix_apply_same g (f i) a b).trans
      (spinMatrix_apply_same (s := s ∘ f) g i a b).symm
  · exact (spinMatrix_apply_ne g _ _ (hf.ne h)).trans
      (spinMatrix_apply_ne (s := s ∘ f) g _ _ h).symm

end AnySet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)

/-- The representation `g ↦ ⊕_i D^{s i}(ρ g)` on `SpinBasis s`, for finitely many labels.
Source: arXiv:1511.08426, the Wigner matrices `D^j(g)` of lines 282–285. -/
def spinRep : G →* Matrix (SpinBasis s) (SpinBasis s) ℂ where
  toFun := spinMatrix ρ s
  map_one' := spinMatrix_one
  map_mul' g h := by rw [← finMul_spinMatrix, finMul_eq_mul]

variable {ρ s}

/-- `spinRep` does not mix sectors, in the form of `RepBasis.PreservesLabels`. Source:
arXiv:1511.08426, lines 279–285. -/
theorem preservesLabels_spinRep (g : G) :
    RepBasis.PreservesLabels Sigma.fst (spinRep ρ s g) :=
  preservesLabels_spinMatrix g

/-- A row of `spinRep` contracted with a vector: only the sector of the row contributes, as in
the sums over `m'` of arXiv:1511.08426, Appendix A (lines 801–809). -/
theorem sum_spinRep_mul (g : G) (i : ι) (a : Fin (s i + 1)) (f : SpinBasis s → ℂ) :
    ∑ y, spinRep ρ s g ⟨i, a⟩ y * f y = ∑ b, wigner (s i) (ρ g) a b * f ⟨i, b⟩ := by
  rw [← finsum_spinMatrix_mul, finsum_eq_sum_of_fintype]
  rfl

/-- A column of `spinRep` contracted with a vector: only the sector of the column
contributes, as in the sums over `m'` of arXiv:1511.08426, Appendix A (lines 801–809). -/
theorem sum_mul_spinRep (g : G) (i : ι) (a : Fin (s i + 1)) (f : SpinBasis s → ℂ) :
    ∑ y, f y * spinRep ρ s g y ⟨i, a⟩ = ∑ b, f ⟨i, b⟩ * wigner (s i) (ρ g) b a := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun b _ ↦ congrArg (f ⟨i, b⟩ * ·) (spinMatrix_apply_same g i b a)
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun b _ ↦
      mul_eq_zero_of_right _ (spinMatrix_apply_ne (ρ := ρ) g b a hi')
  · simp

end Rep

/-! ### The Clebsch–Gordan coefficients as intertwiners -/

section ClebschGordan

/-- **The Clebsch–Gordan coefficients map the coupled representation into the product**: for
every `2 × 2` matrix of determinant one,
`Σ_{a₁' a₂'} D^{j₁}_{a₁ a₁'} D^{j₂}_{a₂ a₂'} ⟨a₁' a₂' | b⟩ = Σ_{b'} ⟨a₁ a₂ | b'⟩ D^j_{b' b}`;
from `LGT.SU2Irreps.sum_clebschGordan_mul_wigner_mul_wigner` at the transpose. Source:
arXiv:1511.08426, Appendix A, the Clebsch–Gordan series (lines 810–814, 838–842). -/
theorem sum_wigner_mul_wigner_mul_clebschGordan (J₁ J₂ K : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.det = 1) (a₁ : Fin (J₁ + 1)) (a₂ : Fin (J₂ + 1)) (b : Fin (K + 1)) :
    ∑ a₁' : Fin (J₁ + 1), ∑ a₂' : Fin (J₂ + 1),
        wigner J₁ M a₁ a₁' * wigner J₂ M a₂ a₂' * clebschGordan J₁ J₂ K a₁' a₂' b =
      ∑ b' : Fin (K + 1), (clebschGordan J₁ J₂ K a₁ a₂ b' : ℂ) * wigner K M b' b := by
  have h := sum_clebschGordan_mul_wigner_mul_wigner J₁ J₂ K (M := Mᵀ)
    (by rw [det_transpose, hM]) b a₁ a₂
  simp only [wigner_transpose, transpose_apply] at h
  calc _ = ∑ a₁' : Fin (J₁ + 1), ∑ a₂' : Fin (J₂ + 1),
        (clebschGordan J₁ J₂ K a₁' a₂' b : ℂ) * wigner J₁ M a₁ a₁' * wigner J₂ M a₂ a₂' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [h]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable {G : Type*} [Group G] {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ}
  {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ]

variable (s₁ : α → ℕ) (s₂ : β → ℕ) (t : γ → ℕ) in
/-- **The Clebsch–Gordan matrix** `⟨j₁ m₁ j₂ m₂ | j m⟩` from `⊕_k V_{t k}` to
`(⊕_i V_{s₁ i}) ⊗ (⊕_i V_{s₂ i})`, each block the coefficients of Racah's formula
(`TauCeti.SU2.clebschGordan`). Source: arXiv:1511.08426, the coefficients
`⟨j_a m_a j_b m_b | j_c m_c⟩` of `CGtensor` (lines 325–331). -/
def cgPair : Matrix (SpinBasis s₁ × SpinBasis s₂) (SpinBasis t) ℂ :=
  Matrix.of fun x k ↦ (clebschGordan (s₁ x.1.1) (s₂ x.2.1) (t k.1) x.1.2 x.2.2 k.2 : ℂ)

variable {s₁ : α → ℕ} {s₂ : β → ℕ} {t : γ → ℕ}

/-- A row of `spinRep ⊗ spinRep` contracted with a vector, as for the legs `l, d` in
arXiv:1511.08426, Appendix A (lines 801–809). -/
theorem sum_kronecker_spinRep_mul (g : G) (x : SpinBasis s₁ × SpinBasis s₂)
    (f : SpinBasis s₁ × SpinBasis s₂ → ℂ) :
    ∑ y, (spinRep ρ s₁ g ⊗ₖ spinRep ρ s₂ g) x y * f y =
      ∑ a₁, ∑ a₂, wigner (s₁ x.1.1) (ρ g) x.1.2 a₁ * wigner (s₂ x.2.1) (ρ g) x.2.2 a₂ *
        f (⟨x.1.1, a₁⟩, ⟨x.2.1, a₂⟩) := by
  obtain ⟨⟨i₁, a₁⟩, ⟨i₂, a₂⟩⟩ := x
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, mul_assoc]
  simp_rw [← Finset.mul_sum]
  rw [sum_spinRep_mul]
  simp_rw [sum_spinRep_mul]

/-- A column of `spinRep ⊗ spinRep` contracted with a vector, as for the legs `r, u` in
arXiv:1511.08426, Appendix A (lines 801–809). -/
theorem sum_mul_kronecker_spinRep (g : G) (x : SpinBasis s₁ × SpinBasis s₂)
    (f : SpinBasis s₁ × SpinBasis s₂ → ℂ) :
    ∑ y, f y * (spinRep ρ s₁ g ⊗ₖ spinRep ρ s₂ g) y x =
      ∑ a₁, ∑ a₂, f (⟨x.1.1, a₁⟩, ⟨x.2.1, a₂⟩) * wigner (s₁ x.1.1) (ρ g) a₁ x.1.2 *
        wigner (s₂ x.2.1) (ρ g) a₂ x.2.2 := by
  obtain ⟨⟨i₁, a₁⟩, ⟨i₂, a₂⟩⟩ := x
  simp only [Fintype.sum_prod_type, kroneckerMap_apply]
  have h : ∀ y₁ : SpinBasis s₁, ∑ y₂, f (y₁, y₂) * (spinRep ρ s₁ g y₁ ⟨i₁, a₁⟩ *
      spinRep ρ s₂ g y₂ ⟨i₂, a₂⟩) = ∑ y₂, (f (y₁, y₂) * spinRep ρ s₁ g y₁ ⟨i₁, a₁⟩) *
      spinRep ρ s₂ g y₂ ⟨i₂, a₂⟩ := fun y₁ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h, sum_mul_spinRep]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_mul_spinRep, Finset.sum_mul]
  rw [Finset.sum_comm]

variable (hρ : ∀ g, (ρ g).det = 1)
include hρ

/-- **The Clebsch–Gordan matrix is an intertwiner** from the coupled representation into the
product: `(D(g) ⊗ D(g)) C = C D(g)`. Source: arXiv:1511.08426, Appendix A (lines 810–814,
838–842). -/
theorem spinRep_kronecker_mul_cgPair (g : G) :
    (spinRep ρ s₁ g ⊗ₖ spinRep ρ s₂ g) * cgPair s₁ s₂ t = cgPair s₁ s₂ t * spinRep ρ t g := by
  ext x ⟨k, b⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_kronecker_spinRep_mul, sum_mul_spinRep]
  simp only [cgPair, of_apply]
  exact sum_wigner_mul_wigner_mul_clebschGordan _ _ _ (hρ g) _ _ _

/-- **The transposed Clebsch–Gordan matrix is an intertwiner** from the product representation
onto the coupled one: `D(g) Cᵀ = Cᵀ (D(g) ⊗ D(g))`. Source: arXiv:1511.08426, Appendix A
(lines 815–820). -/
theorem spinRep_mul_transpose_cgPair (g : G) :
    spinRep ρ t g * (cgPair s₁ s₂ t)ᵀ = (cgPair s₁ s₂ t)ᵀ * (spinRep ρ s₁ g ⊗ₖ spinRep ρ s₂ g) := by
  ext ⟨k, b⟩ x
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_spinRep_mul, sum_mul_kronecker_spinRep]
  simp only [cgPair, transpose_apply, of_apply]
  exact (sum_clebschGordan_mul_wigner_mul_wigner _ _ _ (hρ g) _ _ _).symm

end ClebschGordan

/-! ### The vertex tensor -/

section Vertex

/-- The equivalence `η ↦ (η (σ 0), η (σ 1))` of configurations on a two-element set with
pairs, as the configurations `(l, d)` and `(r, u)` of arXiv:1511.08426, `phindef`
(lines 248–251). -/
def pairEquiv {S X : Type*} (σ : Fin 2 ≃ S) : (S → X) ≃ X × X :=
  (Equiv.arrowCongr σ.symm (Equiv.refl X)).trans (piFinTwoEquiv fun _ ↦ X)

/-- `pairEquiv σ η = (η (σ 0), η (σ 1))`; arXiv:1511.08426, `phindef` (lines 248–251). -/
@[simp]
theorem pairEquiv_apply {S X : Type*} (σ : Fin 2 ≃ S) (η : S → X) :
    pairEquiv σ η = (η (σ 0), η (σ 1)) :=
  rfl

/-- The Kronecker power of a matrix over a two-element set is the Kronecker square, the
action `Θ^l Θ^d` on the two legs `l, d` (or `r, u`) of arXiv:1511.08426, Appendix A
(lines 801–809). -/
theorem piKronecker_eq_submatrix {S X : Type*} [Fintype S] (σ : Fin 2 ≃ S)
    (A : Matrix X X ℂ) :
    Matrix.piKronecker (fun _ : S ↦ A) = (A ⊗ₖ A).submatrix (pairEquiv σ) (pairEquiv σ) := by
  ext η η'
  rw [piKronecker_apply, ← σ.prod_comp]
  simp [Fin.prod_univ_two]

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

open TNLean.Network.DependentBondNetwork

/-- **The order of the legs at the vertices**: at every vertex the two legs at the targets of
their links, `l` (`inLeg v 0`) and `d` (`inLeg v 1`), and the two at their sources, `r`
(`outLeg v 0`) and `u` (`outLeg v 1`). On the square lattice links point right and up. Source:
arXiv:1511.08426, the legs `l, r, u, d` of `phindef` (lines 248–254) and the link orientation
of lines 351 and 370. -/
structure LegOrder where
  /-- The legs at the targets of their links: `l` and `d`. -/
  inLeg : (v : V) → Fin 2 ≃ RepBasis.InLeg Λ v
  /-- The legs at the sources of their links: `r` and `u`. -/
  outLeg : (v : V) → Fin 2 ≃ RepBasis.OutLeg Λ v

variable {Λ} (o : LegOrder Λ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
  {ιP : Type*} [Fintype ιP] [DecidableEq ιP] (sP : ιP → ℕ)
  {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  (t₁ : κ₁ → ℕ) (t₂ : κ₂ → ℕ)

/-- `⟨j_l m_l j_d m_d | j₁ m₁⟩`, from the legs at the targets to the first coupled spins.
Source: arXiv:1511.08426, `CGtensor`, lines 325–331. -/
def cgIn (v : V) : Matrix (RepBasis.InLeg Λ v → SpinBasis s) (SpinBasis t₁) ℂ :=
  (cgPair s s t₁).submatrix (pairEquiv (o.inLeg v)) id

/-- `⟨j₂ m₂ | j_r m_r j_u m_u⟩`, from the second coupled spins to the legs at the sources.
Source: arXiv:1511.08426, `CGtensor`, lines 325–331. -/
def cgOut (v : V) : Matrix (SpinBasis t₂) (RepBasis.OutLeg Λ v → SpinBasis s) ℂ :=
  (cgPair s s t₂)ᵀ.submatrix id (pairEquiv (o.outLeg v))

/-- **The `SU(2)` Clebsch–Gordan vertex tensor**, with the intermediate spins `j₁`, `j₂` ranging
over the families `t₁`, `t₂`:
`A^{p}_{l r u d} = Σ_{k₁ k₂} α^{p k₁ k₂}_{l r u d} ⟨l d | k₁⟩ ⟨k₁ p | k₂⟩ ⟨k₂ | r u⟩`, the weights
`α` depending on the sectors only (`vertexTensor_apply`). Source: arXiv:1511.08426, `CGtensor`,
lines 325–331. -/
def vertexTensor (α : V → ι → ι → ι → ι → ιP → κ₁ → κ₂ → ℂ) (v : V) :
    LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v → SpinBasis sP → ℂ :=
  RepBasis.ofSplit Λ v (RepBasis.cgMatrix (fun a ↦ Sigma.fst ∘ a) Sigma.fst Sigma.fst Sigma.fst
    (fun b ↦ Sigma.fst ∘ b)
    (fun a p k₁ k₂ b ↦ α v (a (o.inLeg v 0)) (b (o.outLeg v 0)) (b (o.outLeg v 1))
      (a (o.inLeg v 1)) p k₁ k₂)
    (cgIn o s t₁ v) (cgPair t₁ sP t₂) (cgOut o s t₂ v))

omit [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype ι] [DecidableEq ι] [Fintype ιP]
  [DecidableEq ιP] [DecidableEq κ₁] [DecidableEq κ₂] in
/-- **The explicit formula** `CGtensor`: with `l, d` the legs at the targets and `r, u` those at
the sources,
`A^{p}_{l r u d} = Σ_{k₁ k₂} α^{p k₁ k₂}_{l r u d} Σ_{m₁ m₂} ⟨l d | k₁ m₁⟩ ⟨k₁ m₁ p | k₂ m₂⟩
⟨r u | k₂ m₂⟩`. Source: arXiv:1511.08426, `CGtensor`, lines 325–331. -/
theorem vertexTensor_apply (α : V → ι → ι → ι → ι → ιP → κ₁ → κ₂ → ℂ) (v : V)
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v) (p : SpinBasis sP) :
    vertexTensor o s sP t₁ t₂ α v η p =
      let l := η (o.inLeg v 0).val
      let d := η (o.inLeg v 1).val
      let r := η (o.outLeg v 0).val
      let u := η (o.outLeg v 1).val
      ∑ k₁, ∑ k₂, α v l.1 r.1 u.1 d.1 p.1 k₁ k₂ *
        ∑ m₁ : Fin (t₁ k₁ + 1), ∑ m₂ : Fin (t₂ k₂ + 1),
          (clebschGordan (s l.1) (s d.1) (t₁ k₁) l.2 d.2 m₁ *
            clebschGordan (t₁ k₁) (sP p.1) (t₂ k₂) m₁ p.2 m₂ *
            clebschGordan (s r.1) (s u.1) (t₂ k₂) r.2 u.2 m₂ : ℂ) := by
  simp only [vertexTensor, RepBasis.ofSplit, RepBasis.cgMatrix, of_apply, Fintype.sum_sigma, cgIn,
    cgOut, cgPair, submatrix_apply, pairEquiv_apply, id, transpose_apply, Function.comp_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_comm]

variable {G : Type*} [Group G] {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ}
  (hρ : ∀ g, (ρ g).det = 1)

omit [DecidableEq κ₁] [DecidableEq κ₂] in
include hρ in
/-- **The `SU(2)` Clebsch–Gordan vertex tensor satisfies the virtual Gauss law** `eqsym1`, for
any weights and any families of intermediate spins:
`Θ^p_g |A⟩ = Θ^{l†}_g Θ̃^r_g Θ̃^u_g Θ^{d†}_g |A⟩`, with the Wigner matrices on the matter and the
legs. Source: arXiv:1511.08426, `eqsym1` (lines 306–311), proved in Appendix A
(lines 788–866). -/
theorem vertexTensor_sym (α : V → ι → ι → ι → ι → ιP → κ₁ → κ₂ → ℂ) (v : V) (g : G)
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v) (p : SpinBasis sP) :
    ∑ p', spinRep ρ sP g p p' * vertexTensor o s sP t₁ t₂ α v η p' =
      ∑ η', RepBasis.legAction (spinRep ρ s) Λ g v η η' * vertexTensor o s sP t₁ t₂ α v η' p := by
  classical
  refine RepBasis.ofSplit_sym Λ (spinRep ρ sP) v _ (fun g ↦ ?_) g η p
  have hD : RepBasis.PreservesLabels Sigma.fst (spinRep ρ s g) := preservesLabels_spinRep g
  refine RepBasis.cgMatrix_intertwines _ hD.piKronecker (preservesLabels_spinRep g)
    (preservesLabels_spinRep g) (preservesLabels_spinRep g) hD.piKronecker ?_
    (spinRep_kronecker_mul_cgPair hρ g) ?_
  · rw [piKronecker_eq_submatrix (o.inLeg v), cgIn, submatrix_mul_equiv,
      spinRep_kronecker_mul_cgPair hρ g]
    rfl
  · rw [piKronecker_eq_submatrix (o.outLeg v), cgOut, submatrix_mul_equiv,
      ← spinRep_mul_transpose_cgPair hρ g]
    rfl

end Vertex

/-! ### The vertex tensor of the source, for all spins -/

/-- The Clebsch–Gordan coefficients vanish above the sum of the two spins (the triangle rule),
so the sum over `j₁ j₂` of arXiv:1511.08426, `CGtensor` (lines 325–331) is finite. -/
theorem clebschGordan_eq_zero_of_add_lt {d₁ d₂ d : ℕ} (h : d₁ + d₂ < d) (i₁ i₂ i : ℕ) :
    clebschGordan d₁ d₂ d i₁ i₂ i = 0 := by
  refine clebschGordan_eq_zero_of_not_isTriad (fun ⟨k, hk⟩ ↦ ?_) i₁ i₂ i
  omega

section AllSpins

open TNLean.Network.DependentBondNetwork

variable {V E : Type*} {Λ : Lattice V E} (o : LegOrder Λ) {ι : Type*} (s : ι → ℕ) {ιP : Type*}
  (sP : ιP → ℕ)

/-- The term of `CGtensor` with the intermediate spins `j₁ = J₁ / 2`, `j₂ = J₂ / 2`:
`α^{p J₁ J₂}_{l r u d} Σ_{m₁ m₂} ⟨j_l m_l j_d m_d | j₁ m₁⟩ ⟨j₁ m₁ j_p m_p | j₂ m₂⟩
⟨j₂ m₂ | j_r m_r j_u m_u⟩`. Source: arXiv:1511.08426, `CGtensor`, lines 325–331. -/
def cgTerm (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ) (v : V)
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v) (p : SpinBasis sP) (J₁ J₂ : ℕ) : ℂ :=
  let l := η (o.inLeg v 0).val
  let d := η (o.inLeg v 1).val
  let r := η (o.outLeg v 0).val
  let u := η (o.outLeg v 1).val
  α v l.1 r.1 u.1 d.1 p.1 J₁ J₂ *
    ∑ m₁ : Fin (J₁ + 1), ∑ m₂ : Fin (J₂ + 1),
      (clebschGordan (s l.1) (s d.1) J₁ l.2 d.2 m₁ * clebschGordan J₁ (sP p.1) J₂ m₁ p.2 m₂ *
        clebschGordan (s r.1) (s u.1) J₂ r.2 u.2 m₂ : ℂ)

/-- **The `SU(2)` Clebsch–Gordan vertex tensor of the source**, with the sum over all
intermediate spins `j₁ = J₁ / 2`, `j₂ = J₂ / 2`:
`A^{j_p m_p}_{l r u d} = Σ_{J₁ J₂} α^{p J₁ J₂}_{l r u d} Σ_{m₁ m₂} ⟨j_l m_l j_d m_d | j₁ m₁⟩
⟨j₁ m₁ j_p m_p | j₂ m₂⟩ ⟨j₂ m₂ | j_r m_r j_u m_u⟩`. The legs and the matter carry families of
spins of any size, such as all spins. Only finitely many terms are nonzero
(`finite_support_cgTerm`). Source: arXiv:1511.08426, `CGtensor`, lines 325–331. -/
def cgTensor (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ) (v : V)
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v) (p : SpinBasis sP) : ℂ :=
  ∑ᶠ (J₁ : ℕ) (J₂ : ℕ), cgTerm o s sP α v η p J₁ J₂

variable (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ) (v : V)

section Triangle

variable {o s sP α v} {η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v}
  {p : SpinBasis sP} {J₁ J₂ : ℕ}

/-- **The triangle rule at the first coupling**: `j₁ ≤ j_l + j_d`. -/
theorem le_of_cgTerm_ne_zero_left (h : cgTerm o s sP α v η p J₁ J₂ ≠ 0) :
    J₁ ≤ s (η (o.inLeg v 0).val).1 + s (η (o.inLeg v 1).val).1 := by
  by_contra! hJ
  refine h ?_
  simp [cgTerm, clebschGordan_eq_zero_of_add_lt hJ]

/-- **The triangle rule at the last coupling**: `j₂ ≤ j_r + j_u`. -/
theorem le_of_cgTerm_ne_zero_right (h : cgTerm o s sP α v η p J₁ J₂ ≠ 0) :
    J₂ ≤ s (η (o.outLeg v 0).val).1 + s (η (o.outLeg v 1).val).1 := by
  by_contra! hJ
  refine h ?_
  simp [cgTerm, clebschGordan_eq_zero_of_add_lt hJ]

/-- **The triangle rule at the coupling with the matter**: `j_p ≤ j₁ + j₂`. -/
theorem le_of_cgTerm_ne_zero_matter (h : cgTerm o s sP α v η p J₁ J₂ ≠ 0) :
    sP p.1 ≤ J₁ + J₂ := by
  by_contra! hJ
  refine h ?_
  have h0 : ∀ i₁ i₂ i, clebschGordan J₁ (sP p.1) J₂ i₁ i₂ i = 0 :=
    clebschGordan_eq_zero_of_not_isTriad fun hT ↦ by
      have := (isTriad_iff.mp hT).2.2.1
      omega
  simp [cgTerm, h0]

variable (o s sP α v η p) in
/-- **Finitely many intermediate spins contribute** to every entry of the vertex tensor, by the
triangle rule. Source: arXiv:1511.08426, `CGtensor`, lines 325–331. -/
theorem finite_support_cgTerm :
    {J : ℕ × ℕ | cgTerm o s sP α v η p J.1 J.2 ≠ 0}.Finite :=
  ((Set.finite_Iic _).prod (Set.finite_Iic _)).subset fun _ hJ ↦
    ⟨le_of_cgTerm_ne_zero_left hJ, le_of_cgTerm_ne_zero_right hJ⟩

/-- **The sum over all intermediate spins is finite**: for every configuration of the legs it is
the sum over the doubled spins `J < N`, for `N` above the sums of the spins of `l`, `d` and of `r`,
`u`. Source: arXiv:1511.08426, `CGtensor`, lines 325–331. -/
theorem cgTensor_eq_sum {N : ℕ}
    (hin : s (η (o.inLeg v 0).val).1 + s (η (o.inLeg v 1).val).1 < N)
    (hout : s (η (o.outLeg v 0).val).1 + s (η (o.outLeg v 1).val).1 < N) :
    cgTensor o s sP α v η p = ∑ J₁ : Fin N, ∑ J₂ : Fin N, cgTerm o s sP α v η p J₁ J₂ := by
  have h2 : ∀ J₁, ∑ᶠ J₂, cgTerm o s sP α v η p J₁ J₂ =
      ∑ J₂ : Fin N, cgTerm o s sP α v η p J₁ J₂ := fun J₁ ↦ by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N), Finset.sum_range]
    exact fun J₂ hJ ↦ by simpa using (le_of_cgTerm_ne_zero_right hJ).trans_lt hout
  simp_rw [cgTensor, h2]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N), Finset.sum_range]
  intro J₁ hJ
  obtain ⟨J₂, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  simpa using (le_of_cgTerm_ne_zero_left h).trans_lt hin

/-- **The triangle rule for the matter**: an entry of the vertex tensor vanishes unless the spin of
the matter is at most the sum of the spins of the four legs. -/
theorem le_of_cgTensor_ne_zero (h : cgTensor o s sP α v η p ≠ 0) :
    sP p.1 ≤ s (η (o.inLeg v 0).val).1 + s (η (o.inLeg v 1).val).1 +
      (s (η (o.outLeg v 0).val).1 + s (η (o.outLeg v 1).val).1) := by
  obtain ⟨J₁, J₂, h2⟩ : ∃ J₁ J₂, cgTerm o s sP α v η p J₁ J₂ ≠ 0 := by
    by_contra! h0
    exact h (by simp [cgTensor, h0])
  exact (le_of_cgTerm_ne_zero_matter h2).trans
    (add_le_add (le_of_cgTerm_ne_zero_left h2) (le_of_cgTerm_ne_zero_right h2))

variable (o s α v η) in
/-- **The vertex tensor takes finitely supported values** on the matter, when the matter carries
every spin finitely often. The spins of the matter may be unbounded. -/
theorem finite_support_cgTensor (hsP : ∀ N, {i | sP i ≤ N}.Finite) :
    (Function.support (cgTensor o s sP α v η)).Finite := by
  refine ((hsP _).biUnion fun i _ ↦ finite_sector (s := sP) i).subset fun p hp ↦
    Set.mem_biUnion (x := p.1) (le_of_cgTensor_ne_zero hp) rfl

/-- **The vertex tensor at lowest weight**: if the four legs and the matter are in their states
`m = -j` and `j_l + j_d + j_p = j_r + j_u`, one pair of intermediate spins contributes,
`j₁ = j_l + j_d` and `j₂ = j_r + j_u`, with the Clebsch–Gordan coefficients equal to one, and the
entry is the weight. It includes the case of spin zero on the legs and the matter. -/
theorem cgTensor_of_lowestWeight (hη : ∀ q, ((η q).2 : ℕ) = 0) (hp : (p.2 : ℕ) = 0)
    (hJ : s (η (o.inLeg v 0).val).1 + s (η (o.inLeg v 1).val).1 + sP p.1 =
      s (η (o.outLeg v 0).val).1 + s (η (o.outLeg v 1).val).1) :
    cgTensor o s sP α v η p =
      α v (η (o.inLeg v 0).val).1 (η (o.outLeg v 0).val).1 (η (o.outLeg v 1).val).1
        (η (o.inLeg v 1).val).1 p.1 (s (η (o.inLeg v 0).val).1 + s (η (o.inLeg v 1).val).1)
        (s (η (o.outLeg v 0).val).1 + s (η (o.outLeg v 1).val).1) := by
  have hlow : ∀ {d₁ d₂ d i : ℕ}, clebschGordan d₁ d₂ d 0 0 i ≠ 0 → d = d₁ + d₂ ∧ i = 0 :=
    fun h ↦ by
      have := clebschGordan_support h
      omega
  have hone : ∀ d₁ d₂ : ℕ, clebschGordan d₁ d₂ (d₁ + d₂) 0 0 0 = 1 := fun d₁ d₂ ↦ by
    have h := clebschGordan_stretched (Nat.zero_le d₁) (Nat.zero_le d₂)
    rw [add_zero] at h
    rw [h]
    simp only [Nat.sub_zero, Nat.factorial_zero, mul_one]
    rw [mul_comm (d₁.factorial * d₂.factorial), ← mul_assoc, div_self (by positivity),
      Real.sqrt_one]
  -- the only intermediate state that contributes
  have hz : ∀ (J₁ J₂ : ℕ) (m₁ : Fin (J₁ + 1)) (m₂ : Fin (J₂ + 1)),
      (clebschGordan (s (η (o.inLeg v 0).val).1) (s (η (o.inLeg v 1).val).1) J₁ 0 0 m₁ *
        clebschGordan J₁ (sP p.1) J₂ m₁ 0 m₂ *
        clebschGordan (s (η (o.outLeg v 0).val).1) (s (η (o.outLeg v 1).val).1) J₂ 0 0 m₂ : ℂ) ≠ 0 →
      (J₁ = s (η (o.inLeg v 0).val).1 + s (η (o.inLeg v 1).val).1 ∧ (m₁ : ℕ) = 0) ∧
        J₂ = s (η (o.outLeg v 0).val).1 + s (η (o.outLeg v 1).val).1 ∧ (m₂ : ℕ) = 0 :=
    fun J₁ J₂ m₁ m₂ h ↦
      ⟨hlow (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul h))),
        hlow (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul h))⟩
  have hzero : ∀ J₁ J₂, ¬(J₁ = s (η (o.inLeg v 0).val).1 + s (η (o.inLeg v 1).val).1 ∧
      J₂ = s (η (o.outLeg v 0).val).1 + s (η (o.outLeg v 1).val).1) →
      cgTerm o s sP α v η p J₁ J₂ = 0 := fun J₁ J₂ h ↦ by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_)
    rw [hη, hη, hη, hη, hp]
    by_contra h'
    exact h ⟨(hz J₁ J₂ m₁ m₂ h').1.1, (hz J₁ J₂ m₁ m₂ h').2.1⟩
  rw [cgTensor, finsum_eq_single _ (s (η (o.inLeg v 0).val).1 + s (η (o.inLeg v 1).val).1)
    fun J₁ h ↦ by simp [hzero J₁ _ fun h' ↦ h h'.1],
    finsum_eq_single _ (s (η (o.outLeg v 0).val).1 + s (η (o.outLeg v 1).val).1)
    fun J₂ h ↦ hzero _ J₂ fun h' ↦ h h'.2]
  simp only [cgTerm, hη, hp]
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · rw [← hJ]
    simp only [Fin.val_zero, hone]
    rw [hJ, hone]
    simp
  · intro m₂ _ h
    by_contra h'
    exact h (Fin.ext (hz _ _ _ m₂ h').2.2)
  · simp
  · intro m₁ _ h
    refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
    by_contra h'
    exact h (Fin.ext (hz _ _ m₁ m₂ h').1.2)
  · simp

end Triangle

/-- **With the intermediate spins `J < N`** the vertex tensor of the source is `vertexTensor`, when
every virtual spin is less than `N / 2`. Source: arXiv:1511.08426, `CGtensor`, lines 325–331. -/
theorem cgTensor_eq_vertexTensor {N : ℕ} (hN : ∀ i, 2 * s i < N) :
    cgTensor o s sP α v = vertexTensor o s sP (fun J : Fin N ↦ (J : ℕ)) (fun J : Fin N ↦ (J : ℕ))
      (fun v a b c e p J₁ J₂ ↦ α v a b c e p J₁ J₂) v := by
  funext η p
  have h := fun q ↦ hN (η q).1
  rw [vertexTensor_apply, cgTensor_eq_sum (N := N)]
  · rfl
  · have := h (o.inLeg v 0).val
    have := h (o.inLeg v 1).val
    omega
  · have := h (o.outLeg v 0).val
    have := h (o.outLeg v 1).val
    omega

variable [Fintype E] [DecidableEq V] [DecidableEq ι] [DecidableEq ιP]
  {G : Type*} [Group G] {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ} (hρ : ∀ g, (ρ g).det = 1)
include hρ

/-- **The vertex tensor of the source satisfies the virtual Gauss law** `eqsym1`, for any weights
and any families of spins on the legs and on the matter, such as all spins:
`Θ^p_g |A⟩ = Θ^{l†}_g Θ̃^r_g Θ̃^u_g Θ^{d†}_g |A⟩`. Both sides are finite sums. The spins of a fixed
configuration of the legs are finitely many, and `vertexTensor_sym` applies to them. Source:
arXiv:1511.08426, `CGtensor` (lines 325–331) and `eqsym1` (lines 306–311), Appendix A (lines
788–866). -/
theorem cgTensor_rowSym (g : G) (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v)
    (p : SpinBasis sP) :
    ∑ᶠ p', spinMatrix ρ sP g p p' * cgTensor o s sP α v η p' =
      ∑ᶠ η', gaugeAction Λ (fun _ : E ↦ SpinBasis s) (fun _ g ↦ (spinMatrix ρ s g⁻¹)ᵀ)
        (fun _ g ↦ (spinMatrix ρ s g)ᵀ) g v η η' * cgTensor o s sP α v η' p := by
  classical
  -- the representations on the legs in the configuration `η`
  let T := Set.range fun q ↦ (η q).1
  let f : T → ι := Subtype.val
  have hf : f.Injective := Subtype.val_injective
  have : Fintype T := Fintype.ofFinite _
  let emb : SpinBasis (s ∘ f) → SpinBasis s := Sigma.map f fun _ ↦ id
  have hemb : emb.Injective := hf.sigma_map fun _ ↦ Function.injective_id
  have hrange : ∀ η' : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v,
      (∀ q, (η' q).1 = (η q).1) → ∃ ξ : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis (s ∘ f)) v,
        (fun q ↦ emb (ξ q)) = η' := fun η' h ↦
    ⟨fun q ↦ ⟨⟨(η' q).1, q, (h q).symm⟩, (η' q).2⟩, rfl⟩
  obtain ⟨ξ, hξ⟩ := hrange η fun _ ↦ rfl
  -- the finite statement
  let N := 2 * ∑ i : T, s i + 1
  have hN : ∀ i : T, 2 * (s ∘ f) i < N := fun i ↦ by
    have := Finset.single_le_sum (f := fun i : T ↦ s i) (fun i _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    simp only [Function.comp_apply, N, f]
    omega
  let α' : V → T → T → T → T → Unit → ℕ → ℕ → ℂ := fun v a b c e _ J₁ J₂ ↦
    α v a b c e p.1 J₁ J₂
  have hfin := vertexTensor_sym o (s ∘ f) (fun _ : Unit ↦ sP p.1) (fun J : Fin N ↦ (J : ℕ))
    (fun J : Fin N ↦ (J : ℕ)) hρ (fun v a b c e p J₁ J₂ ↦ α' v a b c e p J₁ J₂) v g ξ ⟨(), p.2⟩
  rw [← cgTensor_eq_vertexTensor o (s ∘ f) (fun _ : Unit ↦ sP p.1) α' v hN, sum_spinRep_mul] at hfin
  have hL : ∑ᶠ p', spinMatrix ρ sP g p p' * cgTensor o s sP α v η p' =
      ∑ b, wigner (sP p.1) (ρ g) p.2 b * cgTensor o s sP α v η ⟨p.1, b⟩ :=
    finsum_spinMatrix_mul g p.1 p.2 _
  rw [hL, ← finsum_comp_injective (f := fun (ξ' : LocalConfig Λ.src Λ.dst
    (fun _ : E ↦ SpinBasis (s ∘ f)) v) q ↦ emb (ξ' q)) (fun a b h ↦ funext fun q ↦
      hemb (congrFun h q)), finsum_eq_sum_of_fintype]
  · rw [← hξ]
    refine hfin.trans (Finset.sum_congr rfl fun ξ' _ ↦ ?_)
    congr 1
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    simp only [transpose_apply]
    split_ifs
    · exact (spinMatrix_sigmaMap hf g⁻¹ (ξ q) (ξ' q)).symm
    · exact (spinMatrix_sigmaMap hf g (ξ' q) (ξ q)).symm
  · intro η' hη'
    refine hrange η' fun q ↦ ?_
    have h := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hη') q (Finset.mem_univ q)
    simp only [transpose_apply] at h
    split_ifs at h
    · exact (preservesLabels_spinMatrix _ _ _ h).symm
    · exact preservesLabels_spinMatrix _ _ _ h

/-! ### Gauge invariance -/

variable [Fintype V]

omit [DecidableEq V] in
/-- **Gauge invariance of the `SU(2)` Clebsch–Gordan PEPS without truncation**: the vertex tensors
of the source with any weights `α`, and the link tensors `B^{m n} = β^j |n)(m|` of `eqBten2` with
any weights `β`, give a state invariant under every local gauge transformation. The virtual legs,
the links and the matter carry families of spins of any size, such as all spins; all sums are
finite, and infinitely many coefficients may be nonzero. The gauge group is any group mapped into
the `2 × 2` matrices of determinant one. Source: arXiv:1511.08426, `CGtensor` (lines 325–331),
Appendix A, `eqBten2` (lines 434–437) and lines 414–432. -/
theorem gpeps_cgTensor_rowInvariant (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ) (β : E → ι → ℂ)
    (k : V → G) :
    rowGaugeOp Λ (fun _ ↦ spinMatrix ρ sP) (fun _ ↦ RepBasis.leftMatrix (spinMatrix ρ s))
        (fun _ ↦ RepBasis.rightMatrix (spinMatrix ρ s)) k
        (gpeps Λ (fun _ ↦ SpinBasis s) (cgTensor o s sP α)
          fun e ↦ RepBasis.linkTensor Sigma.fst (β e)) =
      gpeps Λ (fun _ ↦ SpinBasis s) (cgTensor o s sP α)
        fun e ↦ RepBasis.linkTensor Sigma.fst (β e) := by
  classical
  exact RepBasis.gpeps_rowInvariant Λ finite_sector (fun g ↦ preservesLabels_spinMatrix g)
    (fun g ↦ by rw [finMul_spinMatrix, mul_inv_cancel, spinMatrix_one]) _
    (fun _ ↦ RepBasis.rowFinite_of_preserves finite_sector fun g ↦ preservesLabels_spinMatrix g)
    (cgTensor_rowSym o s sP α · hρ) β k

end AllSpins

/-! ### Finite families of spins -/

section FiniteSpins

open TNLean.Network.DependentBondNetwork

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}
  (o : LegOrder Λ) {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ) {ιP : Type*} [Fintype ιP]
  [DecidableEq ιP] (sP : ιP → ℕ) {G : Type*} [Group G] {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ}
  (hρ : ∀ g, (ρ g).det = 1)

include hρ in
/-- **The virtual Gauss law** `eqsym1` for finitely many spins on every leg and on the matter: the
case of `cgTensor_rowSym` in which the sums run over finite sets. Source: arXiv:1511.08426,
`CGtensor` (lines 325–331) and `eqsym1` (lines 306–311), Appendix A (lines 788–866). -/
theorem cgTensor_sym (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ) (v : V) (g : G)
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v) (p : SpinBasis sP) :
    ∑ p', spinRep ρ sP g p p' * cgTensor o s sP α v η p' =
      ∑ η', RepBasis.legAction (spinRep ρ s) Λ g v η η' * cgTensor o s sP α v η' p := by
  have h := cgTensor_rowSym o s sP α v hρ g η p
  rwa [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h

/-- The defining representation of `SU(2)` on `ℂ²`, the inclusion into the `2 × 2` matrices; its
Wigner matrices `D^j(g)` are the representations of spin `j` (`D^{1/2}(g) = g`,
`LGT.SU2Irreps.wigner_spinHalf`). Source: arXiv:1511.08426, the Wigner matrices of
lines 282–285. -/
def fundamentalRep : SU2 →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype

variable [Fintype V]

omit [DecidableEq V] [DecidableEq E] in
include hρ in
/-- **Gauge invariance of the `SU(2)` Clebsch–Gordan PEPS** with finitely many spins on every leg
and on the matter, for any group mapped into the `2 × 2` matrices of determinant one: the case of
`gpeps_cgTensor_rowInvariant` in which the transformations are finite matrices. Source:
arXiv:1511.08426, `CGtensor` (lines 325–331), Appendix A, `eqBten2` (lines 434–437) and lines
414–432. -/
theorem gpeps_cgTensor_invariant (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ) (β : E → ι → ℂ)
    (k : V → G) :
    gaugeOp Λ (fun _ ↦ spinRep ρ sP) (fun _ ↦ RepBasis.leftHom (spinRep ρ s))
        (fun _ ↦ RepBasis.rightHom (spinRep ρ s)) k
        (gpeps Λ (fun _ ↦ SpinBasis s) (cgTensor o s sP α)
          fun e ↦ RepBasis.linkTensor Sigma.fst (β e)) =
      gpeps Λ (fun _ ↦ SpinBasis s) (cgTensor o s sP α)
        fun e ↦ RepBasis.linkTensor Sigma.fst (β e) := by
  classical
  exact gpeps_cgTensor_rowInvariant o s sP hρ α β k

omit [DecidableEq V] [DecidableEq E] in
/-- **Gauge invariance of the `SU(2)` Clebsch–Gordan PEPS for `SU(2)`**: the gauge group is
`SU(2)` itself, acting by the Wigner matrices `D^j(g)` on the legs, the matter and both ends of
the links. Source: arXiv:1511.08426, `CGtensor` (lines 325–331), Appendix A, `eqBten2`
(lines 434–437) and lines 414–432. -/
theorem gpeps_cgTensor_invariant_SU2 (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ)
    (β : E → ι → ℂ) (k : V → SU2) :
    gaugeOp Λ (fun _ ↦ spinRep fundamentalRep sP)
        (fun _ ↦ RepBasis.leftHom (spinRep fundamentalRep s))
        (fun _ ↦ RepBasis.rightHom (spinRep fundamentalRep s)) k
        (gpeps Λ (fun _ ↦ SpinBasis s) (cgTensor o s sP α)
          fun e ↦ RepBasis.linkTensor Sigma.fst (β e)) =
      gpeps Λ (fun _ ↦ SpinBasis s) (cgTensor o s sP α)
        fun e ↦ RepBasis.linkTensor Sigma.fst (β e) :=
  gpeps_cgTensor_invariant o s sP (fun g ↦ g.property.2) α β k

end FiniteSpins

/-! ### The square lattice -/

section Square

open TNLean.Network.DependentBondNetwork

variable {L : ℕ}

/-- The legs at the targets of their links at a vertex `v` of the square torus: `l` on the
horizontal link from `v - (1, 0)` and `d` on the vertical link from `v - (0, 1)`. Source:
arXiv:1511.08426, lines 248–254 and 351. -/
def squareInLeg (v : ZMod L × ZMod L) : Fin 2 ≃ RepBasis.InLeg (squareTorus L) v where
  toFun a := if a = 0 then ⟨⟨(((v.1 - 1, v.2), false), true), by simp [endpointVertex]⟩, rfl⟩
    else ⟨⟨(((v.1, v.2 - 1), true), true), by simp [endpointVertex]⟩, rfl⟩
  invFun p := if p.val.val.1.2 then 1 else 0
  left_inv a := by fin_cases a <;> rfl
  right_inv := by
    rintro ⟨⟨⟨⟨x, b⟩, c⟩, hp⟩, hc⟩
    simp only at hc
    subst hc
    cases b
    · change (x.1 + 1, x.2) = v at hp
      subst hp
      simp
    · change (x.1, x.2 + 1) = v at hp
      subst hp
      simp

/-- The legs at the sources of their links at a vertex `v` of the square torus: `r` on the
horizontal and `u` on the vertical link from `v`. Source: arXiv:1511.08426, lines 248–254 and
351. -/
def squareOutLeg (v : ZMod L × ZMod L) : Fin 2 ≃ RepBasis.OutLeg (squareTorus L) v where
  toFun a := if a = 0 then ⟨⟨((v, false), false), by simp [endpointVertex]⟩, by simp⟩
    else ⟨⟨((v, true), false), by simp [endpointVertex]⟩, by simp⟩
  invFun p := if p.val.val.1.2 then 1 else 0
  left_inv a := by fin_cases a <;> rfl
  right_inv := by
    rintro ⟨⟨⟨⟨x, b⟩, c⟩, hp⟩, hc⟩
    simp only [Bool.not_eq_true] at hc
    subst hc
    change x = v at hp
    subst hp
    cases b <;> rfl

variable (L) in
/-- **The legs `l, r, u, d` of the square lattice** of the source, on the `L × L` torus. Source:
arXiv:1511.08426, `phindef` (lines 248–254) and the links emanating rightwards or upwards
(line 351). -/
def squareLegOrder : LegOrder (squareTorus L) where
  inLeg := squareInLeg
  outLeg := squareOutLeg

variable [NeZero L] {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
  {ιP : Type*} [Fintype ιP] [DecidableEq ιP] (sP : ιP → ℕ)

/-- **Gauge invariance of the `SU(2)` Clebsch–Gordan PEPS on the square lattice**, the setting
of the source with periodic boundary conditions: the vertex tensors `CGtensor` with the
Clebsch–Gordan coefficients of `SU(2)`, any weights `α` and the sum over all intermediate spins,
and the link tensors of `eqBten2`, give a state invariant under every `SU(2)` gauge
transformation. Source: arXiv:1511.08426, `CGtensor` (lines 325–331), Appendix A (lines
788–866), `eqBten2` (lines 434–437) and lines 414–432. -/
theorem gpeps_cgTensor_invariant_squareTorus
    (α : ZMod L × ZMod L → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ)
    (β : (ZMod L × ZMod L) × Bool → ι → ℂ) (k : ZMod L × ZMod L → SU2) :
    gaugeOp (squareTorus L) (fun _ ↦ spinRep fundamentalRep sP)
        (fun _ ↦ RepBasis.leftHom (spinRep fundamentalRep s))
        (fun _ ↦ RepBasis.rightHom (spinRep fundamentalRep s)) k
        (gpeps (squareTorus L) (fun _ ↦ SpinBasis s) (cgTensor (squareLegOrder L) s sP α)
          fun e ↦ RepBasis.linkTensor Sigma.fst (β e)) =
      gpeps (squareTorus L) (fun _ ↦ SpinBasis s) (cgTensor (squareLegOrder L) s sP α)
        fun e ↦ RepBasis.linkTensor Sigma.fst (β e) :=
  gpeps_cgTensor_invariant_SU2 (squareLegOrder L) s sP α β k

end Square

end SU2CG

end PEPS

end LGT
