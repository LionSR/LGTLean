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

**Scope restriction (finite virtual and physical alphabets):** each virtual leg and the matter at
each vertex carry finitely many spins (`ι`, `ιP` finite), as the finite bond dimension `D` and
physical dimension `d` of the source (line 254) require; see
`docs/paper-gaps/zb15_finite_alphabets.tex`. The intermediate spins `j₁`, `j₂` are not truncated
(`LGT.PEPS.SU2CG.cgTensor`).

Source: Zohar and Burrello, arXiv:1511.08426, `CGtensor` (lines 325–331), `eqsym1`
(lines 306–311), Appendix A (lines 788–866), `eqBten2` (lines 434–437).

## Main definitions

* `LGT.PEPS.SU2CG.spinRep` — `g ↦ ⊕_i D^{s i}(ρ g)` on `SpinBasis s`.
* `LGT.PEPS.SU2CG.cgPair` — the matrix `⟨j₁ m₁ j₂ m₂ | j m⟩` on sums of spins.
* `LGT.PEPS.SU2CG.vertexTensor` — `CGtensor` with any finite families of intermediate spins.
* `LGT.PEPS.SU2CG.cgTensor` — `CGtensor` with the sum over all intermediate spins.

## Main results

* `LGT.PEPS.SU2CG.spinRep_kronecker_mul_cgPair`, `LGT.PEPS.SU2CG.spinRep_mul_transpose_cgPair` —
  the Clebsch–Gordan matrices are intertwiners.
* `LGT.PEPS.SU2CG.vertexTensor_apply` — the explicit formula of `CGtensor`.
* `LGT.PEPS.SU2CG.cgTensor_eq_vertexTensor` — the sum over all intermediate spins is finite.
* `LGT.PEPS.SU2CG.vertexTensor_sym`, `LGT.PEPS.SU2CG.cgTensor_sym` — `eqsym1`.
* `LGT.PEPS.SU2CG.gpeps_cgTensor_invariant`, `LGT.PEPS.SU2CG.gpeps_cgTensor_invariant_SU2` —
  gauge invariance of the state, for any group mapped into `SL(2, ℂ)` and for `SU(2)`.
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

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)

/-- The representation `g ↦ ⊕_i D^{s i}(ρ g)` on `SpinBasis s`, by the Wigner matrices.
Source: arXiv:1511.08426, the Wigner matrices `D^j(g)` of lines 282–285. -/
def spinRep : G →* Matrix (SpinBasis s) (SpinBasis s) ℂ where
  toFun g := blockDiagonal' fun i ↦ wigner (s i) (ρ g)
  map_one' := by
    simp_rw [map_one, wigner_one]
    exact blockDiagonal'_one
  map_mul' g h := by
    simp_rw [map_mul, wigner_mul]
    exact blockDiagonal'_mul _ _

variable {ρ s}

/-- The entries of `spinRep` within one sector are those of the Wigner matrix `D^j(g)`.
Source: arXiv:1511.08426, lines 282–285. -/
theorem spinRep_apply_same (g : G) (i : ι) (a b : Fin (s i + 1)) :
    spinRep ρ s g ⟨i, a⟩ ⟨i, b⟩ = wigner (s i) (ρ g) a b :=
  blockDiagonal'_apply_eq (fun i ↦ wigner (s i) (ρ g)) _ _ _

/-- `spinRep` does not mix sectors: a group element acts within each representation `j`.
Source: arXiv:1511.08426, lines 279–285. -/
theorem spinRep_apply_ne (g : G) {i i' : ι} (a : Fin (s i + 1)) (b : Fin (s i' + 1))
    (h : i ≠ i') : spinRep ρ s g ⟨i, a⟩ ⟨i', b⟩ = 0 :=
  blockDiagonal'_apply_ne (fun i ↦ wigner (s i) (ρ g)) _ _ h

/-- `spinRep` does not mix sectors, in the form of `RepBasis.PreservesLabels`. Source:
arXiv:1511.08426, lines 279–285. -/
theorem preservesLabels_spinRep (g : G) :
    RepBasis.PreservesLabels Sigma.fst (spinRep ρ s g) := by
  rintro ⟨i, a⟩ ⟨i', b⟩ h
  by_contra h'
  exact h (spinRep_apply_ne g a b h')

/-- A row of `spinRep` contracted with a vector: only the sector of the row contributes, as in
the sums over `m'` of arXiv:1511.08426, Appendix A (lines 801–809). -/
theorem sum_spinRep_mul (g : G) (i : ι) (a : Fin (s i + 1)) (f : SpinBasis s → ℂ) :
    ∑ y, spinRep ρ s g ⟨i, a⟩ y * f y = ∑ b, wigner (s i) (ρ g) a b * f ⟨i, b⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [spinRep_apply_same]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun b _ ↦ by rw [spinRep_apply_ne g a b (Ne.symm hi'), zero_mul]
  · simp

/-- A column of `spinRep` contracted with a vector: only the sector of the column
contributes, as in the sums over `m'` of arXiv:1511.08426, Appendix A (lines 801–809). -/
theorem sum_mul_spinRep (g : G) (i : ι) (a : Fin (s i + 1)) (f : SpinBasis s → ℂ) :
    ∑ y, f y * spinRep ρ s g y ⟨i, a⟩ = ∑ b, f ⟨i, b⟩ * wigner (s i) (ρ g) b a := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [spinRep_apply_same]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun b _ ↦ by rw [spinRep_apply_ne g b a hi', mul_zero]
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
  rw [mul_apply, mul_apply, sum_kronecker_spinRep_mul, sum_mul_spinRep]
  simp only [cgPair, of_apply]
  exact sum_wigner_mul_wigner_mul_clebschGordan _ _ _ (hρ g) _ _ _

/-- **The transposed Clebsch–Gordan matrix is an intertwiner** from the product representation
onto the coupled one: `D(g) Cᵀ = Cᵀ (D(g) ⊗ D(g))`. Source: arXiv:1511.08426, Appendix A
(lines 815–820). -/
theorem spinRep_mul_transpose_cgPair (g : G) :
    spinRep ρ t g * (cgPair s₁ s₂ t)ᵀ = (cgPair s₁ s₂ t)ᵀ * (spinRep ρ s₁ g ⊗ₖ spinRep ρ s₂ g) := by
  ext ⟨k, b⟩ x
  rw [mul_apply, mul_apply, sum_spinRep_mul, sum_mul_kronecker_spinRep]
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
      let l := η (o.inLeg v 0).1
      let d := η (o.inLeg v 1).1
      let r := η (o.outLeg v 0).1
      let u := η (o.outLeg v 1).1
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

/-! ### The sum over all intermediate spins -/

/-- **The `SU(2)` Clebsch–Gordan vertex tensor of the source**, with the sum over all
intermediate spins `j₁ = J₁ / 2`, `j₂ = J₂ / 2`:
`A^{j_p m_p}_{l r u d} = Σ_{J₁ J₂} α^{p J₁ J₂}_{l r u d} Σ_{m₁ m₂} ⟨j_l m_l j_d m_d | j₁ m₁⟩
⟨j₁ m₁ j_p m_p | j₂ m₂⟩ ⟨j₂ m₂ | j_r m_r j_u m_u⟩`. Only finitely many terms are nonzero
(`cgTensor_eq_vertexTensor`). Source: arXiv:1511.08426, `CGtensor`, lines 325–331. -/
def cgTensor (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ) (v : V)
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v) (p : SpinBasis sP) : ℂ :=
  let l := η (o.inLeg v 0).1
  let d := η (o.inLeg v 1).1
  let r := η (o.outLeg v 0).1
  let u := η (o.outLeg v 1).1
  ∑ᶠ (J₁ : ℕ) (J₂ : ℕ), α v l.1 r.1 u.1 d.1 p.1 J₁ J₂ *
    ∑ m₁ : Fin (J₁ + 1), ∑ m₂ : Fin (J₂ + 1),
      (clebschGordan (s l.1) (s d.1) J₁ l.2 d.2 m₁ * clebschGordan J₁ (sP p.1) J₂ m₁ p.2 m₂ *
        clebschGordan (s r.1) (s u.1) J₂ r.2 u.2 m₂ : ℂ)

/-- The Clebsch–Gordan coefficients vanish above the sum of the two spins (the triangle rule),
so the sum over `j₁ j₂` of arXiv:1511.08426, `CGtensor` (lines 325–331) is finite. -/
theorem clebschGordan_eq_zero_of_lt {d₁ d₂ d : ℕ} (h : d₁ + d₂ < d) (i₁ i₂ i : ℕ) :
    clebschGordan d₁ d₂ d i₁ i₂ i = 0 := by
  refine clebschGordan_eq_zero_of_not_isTriad (fun ⟨k, hk⟩ ↦ ?_) i₁ i₂ i
  omega

omit [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype ι] [DecidableEq ι] [Fintype ιP]
  [DecidableEq ιP] in
/-- **The sum over all intermediate spins is finite**: when every virtual spin is less than
`N / 2`, the vertex tensor of the source is that with the intermediate spins `J < N`. Source:
arXiv:1511.08426, `CGtensor`, lines 325–331. -/
theorem cgTensor_eq_vertexTensor {N : ℕ} (hN : ∀ i, 2 * s i < N)
    (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ) (v : V) :
    cgTensor o s sP α v = vertexTensor o s sP (fun J : Fin N ↦ (J : ℕ)) (fun J : Fin N ↦ (J : ℕ))
      (fun v a b c e p J₁ J₂ ↦ α v a b c e p J₁ J₂) v := by
  funext η p
  rw [vertexTensor_apply]
  simp only [cgTensor]
  set l := η (o.inLeg v 0).1
  set d := η (o.inLeg v 1).1
  set r := η (o.outLeg v 0).1
  set u := η (o.outLeg v 1).1
  have hl := hN l.1
  have hd := hN d.1
  have hr := hN r.1
  have hu := hN u.1
  have hin : ∀ J₁ : ℕ, (∑ᶠ J₂ : ℕ, α v l.1 r.1 u.1 d.1 p.1 J₁ J₂ *
      ∑ m₁ : Fin (J₁ + 1), ∑ m₂ : Fin (J₂ + 1),
        (clebschGordan (s l.1) (s d.1) J₁ l.2 d.2 m₁ * clebschGordan J₁ (sP p.1) J₂ m₁ p.2 m₂ *
          clebschGordan (s r.1) (s u.1) J₂ r.2 u.2 m₂ : ℂ)) =
      ∑ J₂ : Fin N, α v l.1 r.1 u.1 d.1 p.1 J₁ J₂ *
        ∑ m₁ : Fin (J₁ + 1), ∑ m₂ : Fin ((J₂ : ℕ) + 1),
          (clebschGordan (s l.1) (s d.1) J₁ l.2 d.2 m₁ *
            clebschGordan J₁ (sP p.1) J₂ m₁ p.2 m₂ *
            clebschGordan (s r.1) (s u.1) J₂ r.2 u.2 m₂ : ℂ) := by
    intro J₁
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N), Finset.sum_range]
    intro J₂ hJ₂
    by_contra hJ
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hJ
    refine hJ₂ ?_
    have h0 : clebschGordan (s r.1) (s u.1) J₂ r.2 u.2 = fun _ ↦ 0 :=
      funext (clebschGordan_eq_zero_of_lt (by omega) _ _)
    simp [h0]
  simp_rw [hin]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N), Finset.sum_range]
  intro J₁ hJ₁
  by_contra hJ
  simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hJ
  refine hJ₁ ?_
  have h0 : clebschGordan (s l.1) (s d.1) J₁ l.2 d.2 = fun _ ↦ 0 :=
    funext (clebschGordan_eq_zero_of_lt (by omega) _ _)
  simp [h0]

include hρ in
/-- **The vertex tensor of the source satisfies the virtual Gauss law** `eqsym1` for any
weights. Source: arXiv:1511.08426, `CGtensor` (lines 325–331) and `eqsym1` (lines 306–311),
Appendix A (lines 788–866). -/
theorem cgTensor_sym (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ) (v : V) (g : G)
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v) (p : SpinBasis sP) :
    ∑ p', spinRep ρ sP g p p' * cgTensor o s sP α v η p' =
      ∑ η', RepBasis.legAction (spinRep ρ s) Λ g v η η' * cgTensor o s sP α v η' p := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, 2 * s i < N :=
    ⟨2 * ∑ i, s i + 1, fun i ↦ by
      have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (s i)) (Finset.mem_univ i)
      omega⟩
  rw [cgTensor_eq_vertexTensor o s sP hN]
  exact vertexTensor_sym o s sP _ _ hρ _ v g η p

/-! ### Gauge invariance -/

/-- The defining representation of `SU(2)` on `ℂ²`, the inclusion into the `2 × 2` matrices; its
Wigner matrices `D^j(g)` are the representations of spin `j` (`D^{1/2}(g) = g`,
`LGT.SU2Irreps.wigner_spinHalf`). Source: arXiv:1511.08426, the Wigner matrices of
lines 282–285. -/
def fundamentalRep : SU2 →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype

variable [Fintype V]

omit [DecidableEq V] [DecidableEq E] in
include hρ in
/-- **Gauge invariance of the `SU(2)` Clebsch–Gordan PEPS**: the vertex tensors of the source,
with any weights `α`, and the link tensors `B^{m n} = β^j |n)(m|` of `eqBten2` give a state
invariant under every local gauge transformation, for any group mapped into the `2 × 2` matrices
of determinant one. Source: arXiv:1511.08426, `CGtensor` (lines 325–331), Appendix A,
`eqBten2` (lines 434–437) and lines 414–432. -/
theorem gpeps_cgTensor_invariant (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ) (β : E → ι → ℂ)
    (k : V → G) :
    gaugeOp Λ (fun _ ↦ spinRep ρ sP) (fun _ ↦ RepBasis.leftHom (spinRep ρ s))
        (fun _ ↦ RepBasis.rightHom (spinRep ρ s)) k
        (gpeps Λ (fun _ ↦ SpinBasis s) (cgTensor o s sP α)
          fun e ↦ RepBasis.linkTensor Sigma.fst (β e)) =
      gpeps Λ (fun _ ↦ SpinBasis s) (cgTensor o s sP α)
        fun e ↦ RepBasis.linkTensor Sigma.fst (β e) := by
  classical
  exact RepBasis.gpeps_invariant Λ (fun g x y h ↦ preservesLabels_spinRep g x y h) _ _
    (fun v g η p ↦ cgTensor_sym o s sP hρ α v g η p) β k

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
  gpeps_cgTensor_invariant o s sP (fun g ↦ g.2.2) α β k

end Vertex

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
  invFun p := if p.1.1.1.2 then 1 else 0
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
  invFun p := if p.1.1.1.2 then 1 else 0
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
