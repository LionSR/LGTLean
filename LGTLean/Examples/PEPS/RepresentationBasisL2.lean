/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.RepresentationBasis
import LGTLean.States.PEPS.SquareSummable

/-!
# Square-summable gauge-invariant PEPS in the representation basis

The gauge-invariant states of `LGTLean/Examples/PEPS/RepresentationBasis.lean`, with the link
tensors `B^{m n} = β^j |n)(m|` of Zohar and Burrello (`eqBten2`) and any vertex tensors satisfying
`eqsym1`, as vectors of the Hilbert space of square-summable functions of the configurations. The
set of labels `X` of the virtual legs may be infinite, as for all irreducible representations of a
compact group: it is divided into finite sectors, and the gauge group acts on it by unitary matrices
with finite rows that do not mix the sectors. The states of a link are the pairs `|m n⟩` of labels
in one sector.

* The transformations `D(g⁻¹)ᵀ ⊗ 1` and `1 ⊗ D(g)` of a link are then commuting unitary
  representations by matrices with finite rows, so the gauge transformations of the lattice are
  unitary operators on the Hilbert space.
* If the coefficients are square summable, the state is a physical vector
  (`LGT.PEPS.RepBasis.l2State_mem_physicalL2`).
* The coefficients are square summable if for every link the sum of `|β_e^j|²` over the states of
  the link is finite, and for every vertex the vector `A_v(η)` of the matter has a norm bounded
  independently of the configuration `η` of the legs
  (`LGT.PEPS.RepBasis.memℓp_gpeps_linkTensor`). For the link space `⊕_j V_j ⊗ V_j^*` the first
  condition is `Σ_j (dim V_j)² |β_e^j|² < ∞`. The conditions are sufficient; for the
  Clebsch–Gordan tensors of `SU(2)` a condition that is also necessary is in
  `LGTLean/Examples/PEPS/SU2Normalizable.lean`.

Source: Zohar and Burrello, arXiv:1511.08426, lines 306–311 (`eqsym1`), 393–432 and 434–437
(`eqBten2`). The source does not discuss normalizability; see
`docs/paper-gaps/zb15_finite_alphabets.tex`.
-/

open Matrix TNLean.Network.DependentBondNetwork
open scoped Kronecker lp

noncomputable section

namespace LGT

namespace PEPS

namespace RepBasis

/-! ### The unitary transformations of a link -/

section Link

variable {G : Type*} [Group G] {X ι K : Type*} [DecidableEq X] {j : X → ι}
  (D : G →* RowFiniteUnitary X) {p : K → X × X}

private theorem finMul_transpose_inv (g h : G) :
    finMul (D g⁻¹).matrixᵀ (D h⁻¹).matrixᵀ = (D (g * h)⁻¹).matrixᵀ := by
  rw [← transpose_finMul, ← RowFiniteUnitary.matrix_mul, ← map_mul, _root_.mul_inv_rev]

private theorem conjTranspose_transpose_inv (g : G) :
    (D g⁻¹).matrixᵀᴴ = (D g).matrixᵀ := by
  rw [map_inv, RowFiniteUnitary.matrix_inv]
  ext x y
  simp

private theorem rowFinite_transpose (g : G) : RowFinite (D g).matrixᵀ := fun x ↦
  ((D g).rowFinite_conjTranspose x).subset fun _ hy h ↦ hy (star_eq_zero.mp h)

section

variable {D} (hpr : ∀ x : X × X, x ∈ Set.range p ↔ j x.1 = j x.2)
  (hD : ∀ g x y, (D g).matrix x y ≠ 0 → j x = j y)
include hpr hD

private theorem leftMatrix_mem_range (g : G) (t : K) (y : X × X)
    (h : leftMatrix (fun g ↦ (D g).matrix) g (p t) y ≠ 0) : y ∈ Set.range p := by
  have h1 := hD _ _ _ (left_ne_zero_of_mul h)
  have h2 : (p t).2 = y.2 := by
    by_contra h'
    exact right_ne_zero_of_mul h (one_apply_ne h')
  exact (hpr y).mpr (h1.trans (((hpr _).mp ⟨t, rfl⟩).trans (congrArg j h2)))

private theorem rightMatrix_mem_range (g : G) (t : K) (y : X × X)
    (h : rightMatrix (fun g ↦ (D g).matrix) g (p t) y ≠ 0) : y ∈ Set.range p := by
  have h1 := hD _ _ _ (right_ne_zero_of_mul h)
  have h2 : (p t).1 = y.1 := by
    by_contra h'
    exact left_ne_zero_of_mul h (one_apply_ne h')
  exact (hpr y).mpr ((congrArg j h2).symm.trans (((hpr _).mp ⟨t, rfl⟩).trans h1))

end

variable [DecidableEq K] (hp : Function.Injective p)
  (hpr : ∀ x : X × X, x ∈ Set.range p ↔ j x.1 = j x.2)
  (hD : ∀ g x y, (D g).matrix x y ≠ 0 → j x = j y)

/-- **The transformation of a link at its source**, `D(g⁻¹)ᵀ` on `m` in the states `|m n⟩`, as a
unitary representation. The states of the link are labelled by `K`, through the injective map `p`
onto the pairs of labels in one sector. Source: arXiv:1511.08426, lines 371–380 and 403–411. -/
def leftUnitary : G →* RowFiniteUnitary K :=
  RowFiniteUnitary.ofHom (fun g ↦ (leftMatrix (fun g ↦ (D g).matrix) g).submatrix p p)
    (fun g t ↦ (rowFinite_leftMatrix (rowFinite_transpose D) g (p t)).preimage hp.injOn)
    (by simp [leftMatrix, submatrix_one p hp])
    (fun g h ↦ by
      rw [finMul_submatrix hp (leftMatrix_mem_range hpr hD g), leftMatrix, leftMatrix,
        finMul_kronecker (rowFinite_transpose D _) .one, finMul_transpose_inv, one_finMul]
      rfl)
    (fun g ↦ by
      rw [conjTranspose_submatrix, leftMatrix, conjTranspose_kronecker, conjTranspose_one,
        conjTranspose_transpose_inv, leftMatrix, inv_inv])

/-- **The transformation of a link at its target**, `D(g)` on `n` in the states `|m n⟩`, as a
unitary representation. Source: arXiv:1511.08426, lines 371–380 and 403–411. -/
def rightUnitary : G →* RowFiniteUnitary K :=
  RowFiniteUnitary.ofHom (fun g ↦ (rightMatrix (fun g ↦ (D g).matrix) g).submatrix p p)
    (fun g t ↦ (rowFinite_rightMatrix (fun g ↦ (D g).rowFinite) g (p t)).preimage hp.injOn)
    (by simp [rightMatrix, submatrix_one p hp])
    (fun g h ↦ by
      rw [finMul_submatrix hp (rightMatrix_mem_range hpr hD g), rightMatrix, rightMatrix,
        finMul_kronecker .one (D g).rowFinite, one_finMul, ← RowFiniteUnitary.matrix_mul, ← map_mul]
      rfl)
    (fun g ↦ by
      rw [conjTranspose_submatrix, rightMatrix, conjTranspose_kronecker, conjTranspose_one,
        ← RowFiniteUnitary.matrix_inv, ← map_inv]
      rfl)

@[simp]
theorem matrix_leftUnitary (g : G) : (leftUnitary D hp hpr hD g).matrix =
    (leftMatrix (fun g ↦ (D g).matrix) g).submatrix p p :=
  rfl

@[simp]
theorem matrix_rightUnitary (g : G) : (rightUnitary D hp hpr hD g).matrix =
    (rightMatrix (fun g ↦ (D g).matrix) g).submatrix p p :=
  rfl

/-- The transformations of a link at its two ends commute. -/
theorem commute_leftUnitary_rightUnitary (g h : G) :
    Commute (leftUnitary D hp hpr hD g) (rightUnitary D hp hpr hD h) := by
  refine RowFiniteUnitary.ext ?_
  rw [RowFiniteUnitary.matrix_mul, RowFiniteUnitary.matrix_mul, matrix_leftUnitary,
    matrix_rightUnitary, finMul_submatrix hp (leftMatrix_mem_range hpr hD g),
    finMul_submatrix hp (rightMatrix_mem_range hpr hD h), leftMatrix, rightMatrix,
    finMul_kronecker (rowFinite_transpose D _) .one, finMul_kronecker .one (D h).rowFinite,
    one_finMul, one_finMul, finMul_one, finMul_one]

end Link

/-! ### Physical vectors -/

section Physical

variable {G : Type*} [Group G] {X ι K : Type*} [DecidableEq X] [DecidableEq ι] [DecidableEq K]
  {j : X → ι} (D : G →* RowFiniteUnitary X) {p : K → X × X} (hp : Function.Injective p)
  (hpr : ∀ x : X × X, x ∈ Set.range p ↔ j x.1 = j x.2)
  (hD : ∀ g x y, (D g).matrix x y ≠ 0 → j x = j y)
  {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (Λ : Lattice V E) {P : V → Type*}
  [∀ v, DecidableEq (P v)] (Q : (v : V) → G →* RowFiniteUnitary (P v))

/-- **Square-summable gauge-invariant PEPS are physical vectors of the Hilbert space**: with the
link tensors of `eqBten2`, vertex tensors satisfying the virtual Gauss law `eqsym1` and
square-summable coefficients, the state is a vector fixed by every gauge transformation. Every
sector is finite; there may be infinitely many. Source: arXiv:1511.08426, `Lsym` (lines 341–345)
and lines 403–437. -/
theorem l2State_mem_physicalL2 (hj : ∀ i, (j ⁻¹' {i}).Finite)
    (A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ)
    (hA : ∀ v g η s, ∑ᶠ s', (Q v g).matrix s s' * A v η s' =
      ∑ᶠ η', gaugeAction Λ (fun _ : E ↦ X) (fun _ g ↦ (D g⁻¹).matrixᵀ)
        (fun _ g ↦ (D g).matrixᵀ) g v η η' * A v η' s)
    (β : E → ι → ℂ)
    (h : Memℓp (fun q : ((v : V) → P v) × (E → K) ↦
      gpeps Λ (fun _ ↦ X) A (fun e t ↦ linkTensor j (β e) (p t)) q.1 q.2) 2) :
    l2State (gpeps Λ (fun _ ↦ X) A fun e t ↦ linkTensor j (β e) (p t)) h ∈
      physicalL2 Λ Q (fun _ ↦ leftUnitary D hp hpr hD) (fun _ ↦ rightUnitary D hp hpr hD)
        fun _ ↦ commute_leftUnitary_rightUnitary D hp hpr hD :=
  (l2State_mem_physicalL2_iff Λ Q _ _ _ h).mpr fun k ↦
    gpeps_rowInvariant_of_sectorPairs Λ hp (fun x y h ↦ (hpr (x, y)).mpr h) hj hD
      (fun g ↦ by
        rw [← RowFiniteUnitary.matrix_mul, ← map_mul, mul_inv_cancel, map_one,
          RowFiniteUnitary.matrix_one]) A (fun v g ↦ (Q v g).rowFinite) hA β k

end Physical

/-! ### A sufficient condition for square summability -/

section Summable

variable {X ι K : Type*} [DecidableEq X] [DecidableEq ι] {j : X → ι} {p : K → X × X}
  {V E : Type*} [Fintype V] [Fintype E] (Λ : Lattice V E) {P : V → Type*}

/-- **A sufficient condition for a normalizable state.** With the link tensors of `eqBten2`, the
coefficients of the state are square summable if

* for every link `e` the sum of `|β_e^{j(t)}|²` over the states `t` of the link is finite, which
  for the link space `⊕_j V_j ⊗ V_j^*` is `Σ_j (dim V_j)² |β_e^j|² < ∞`, and
* for every vertex `v` the squared norms `Σ_s |A_v(η, s)|²` of the values of the vertex tensor are
  bounded by a constant `C v` that does not depend on the configuration `η` of the legs. -/
theorem memℓp_gpeps_linkTensor (hp : ∀ t, j (p t).1 = j (p t).2)
    {A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ} {C : V → ℝ}
    (hA : ∀ v η, ∀ s : Finset (P v), ∑ x ∈ s, ‖A v η x‖ ^ 2 ≤ C v) {β : E → ι → ℂ}
    (hβ : ∀ e, Summable fun t : K ↦ ‖β e (j (p t).1)‖ ^ 2) :
    Memℓp (fun q : ((v : V) → P v) × (E → K) ↦
      gpeps Λ (fun _ ↦ X) A (fun e t ↦ linkTensor j (β e) (p t)) q.1 q.2) 2 := by
  classical
  have hcoef : ∀ q : ((v : V) → P v) × (E → K),
      ‖gpeps Λ (fun _ ↦ X) A (fun e t ↦ linkTensor j (β e) (p t)) q.1 q.2‖ ^ 2 =
        (∏ e, ‖β e (j (p (q.2 e)).1)‖ ^ 2) *
          ∏ v, ‖A v (pairConfig Λ (fun e ↦ p (q.2 e)) v) (q.1 v)‖ ^ 2 := fun q ↦ by
    have h : gpeps Λ (fun _ ↦ X) A (fun e t ↦ linkTensor j (β e) (p t)) q.1 q.2 =
        (∏ e, β e (j (p (q.2 e)).1)) *
          ∏ v, A v (pairConfig Λ (fun e ↦ p (q.2 e)) v) (q.1 v) :=
      gpeps_linkTensor_apply Λ A β q.1 (τ := fun e ↦ p (q.2 e)) fun e ↦ hp (q.2 e)
    rw [h, norm_mul, norm_prod, norm_prod, mul_pow, Finset.prod_pow, Finset.prod_pow]
  rw [LGT.FluxTail.memℓp_two_iff]
  simp_rw [hcoef]
  refine summable_of_sum_le (c := (∏ e, ∑' t : K, ‖β e (j (p t).1)‖ ^ 2) * ∏ v, max (C v) 0)
    (fun q ↦ by positivity) fun s ↦ ?_
  calc _ ≤ ∑ q ∈ s.image Prod.fst ×ˢ s.image Prod.snd,
        (∏ e, ‖β e (j (p (q.2 e)).1)‖ ^ 2) *
          ∏ v, ‖A v (pairConfig Λ (fun e ↦ p (q.2 e)) v) (q.1 v)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product fun q _ _ ↦ by positivity
    _ = ∑ τ ∈ s.image Prod.snd, (∏ e, ‖β e (j (p (τ e)).1)‖ ^ 2) *
        ∑ σ ∈ s.image Prod.fst, ∏ v, ‖A v (pairConfig Λ (fun e ↦ p (τ e)) v) (σ v)‖ ^ 2 := by
        rw [Finset.sum_product_right]
        exact Finset.sum_congr rfl fun τ _ ↦ by rw [Finset.mul_sum]
    _ ≤ ∑ τ ∈ s.image Prod.snd, (∏ e, ‖β e (j (p (τ e)).1)‖ ^ 2) * ∏ v, max (C v) 0 := by
        gcongr with τ
        exact sum_prod_le (f := fun v x ↦ ‖A v (pairConfig Λ (fun e ↦ p (τ e)) v) x‖ ^ 2)
          (fun _ _ ↦ by positivity) (fun v s ↦ (hA v _ s).trans (le_max_left _ _)) _
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        gcongr
        exact sum_prod_le (f := fun e (t : K) ↦ ‖β e (j (p t).1)‖ ^ 2) (fun _ _ ↦ by positivity)
          (fun e s ↦ (hβ e).sum_le_tsum s fun _ _ ↦ by positivity) _

end Summable

end RepBasis

end PEPS

end LGT

end
