/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.GaugeInvariance
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Gauge-invariant PEPS of a non-abelian group in the representation basis

The construction of Zohar and Burrello for an arbitrary gauge group. The virtual legs carry a
representation `D` of the gauge group on a space with basis `X`, decomposed into sectors by a
labelling `j : X → ι` (the irreducible representations, with `m ∈ X` the state within the
sector); `D(g)` does not mix sectors. A link carries the states `|m n⟩` of pairs in the same
sector, the representation basis, transformed by `D(g⁻¹)ᵀ` on `m` at the source of the link
(`Θ̃^{L†}`) and by `D(g)` on `n` at its target (`Θ^R`).

* The link tensor `B^{m n} = β^{j} |n)(m|` (`eqBten2`) satisfies the link conditions `eqsym2`
  with `D(g⁻¹)ᵀ` on its virtual leg at the source and `D(g)ᵀ` on that at the target.
* Then every vertex tensor satisfying the virtual Gauss law `eqsym1` gives a gauge-invariant
  state.
* For a finite group, averaging any tensor over the group gives a vertex tensor satisfying
  `eqsym1`, and a tensor satisfying `eqsym1` is its own average: these are all the vertex
  tensors. The Clebsch–Gordan tensor of the source (`CGtensor`) is one of them, for any
  intertwiners and weights (`LGTLean/Examples/PEPS/ClebschGordanVertex.lean`).

The physical link space is here the span of all pairs `|m n⟩`; the link tensor vanishes on pairs
in different sectors, so the state lies in the representation basis. In
`LGT.PEPS.RepBasis.gpeps_rowInvariant_of_sectorPairs` the link carries only the pairs in the same
sector.

The set of labels `X` may be infinite in `LGT.PEPS.RepBasis.gpeps_rowInvariant`, as when the
virtual legs and the links carry all irreducible representations of a compact group: each sector is
finite, so `D(g)` is row finite, and the link tensor has one nonzero entry for every state of
the link.

**Scope restriction (finite virtual and physical alphabets):** for the average over a finite group
(`LGT.PEPS.RepBasis.twirl`) and `LGT.PEPS.RepBasis.gpeps_invariant`, `X` and the matter alphabets
are finite; see `docs/paper-gaps/zb15_finite_alphabets.tex`.

Source: Zohar and Burrello, arXiv:1511.08426, lines 306–311 (`eqsym1`), 372–384 (the
transformations of the link), 403–411 (`eqsym2`) and 434–437 (`eqBten2`, "straightforward").

## Main definitions

* `LGT.PEPS.RepBasis.linkTensor` — `eqBten2`.
* `LGT.PEPS.RepBasis.twirl` — the average of a vertex tensor over a finite group.

## Main results

* `LGT.PEPS.RepBasis.leftMatrix_linkTensor`, `LGT.PEPS.RepBasis.rightMatrix_linkTensor` — `eqsym2`.
* `LGT.PEPS.RepBasis.gpeps_linkTensor_apply` — the coefficients of the state.
* `LGT.PEPS.RepBasis.gpeps_rowInvariant` — gauge invariance from `eqsym1`, for infinitely many
  sectors; `LGT.PEPS.RepBasis.gpeps_rowInvariant_of_sectorPairs` when the states of a link are
  only the pairs in the same sector.
* `LGT.PEPS.RepBasis.gpeps_invariant` — the same for a finite set of labels.
* `LGT.PEPS.RepBasis.twirl_sym`, `LGT.PEPS.RepBasis.twirl_eq_self` — the averaged tensors are
  exactly those satisfying `eqsym1`.
* `LGT.PEPS.RepBasis.gpeps_twirl_invariant` — the averaged tensors give gauge-invariant
  states.
-/

open Matrix
open scoped Kronecker

namespace LGT

namespace PEPS

namespace RepBasis

open TNLean.Network.DependentBondNetwork

variable {G : Type*} [Group G] {X ι : Type*} [DecidableEq X] [DecidableEq ι] (j : X → ι)

/-- The matrix `D(g⁻¹)ᵀ` on the first state of a pair, for matrices `D(g)` on a set of labels of any
size: the transformation of a link at its source. -/
def leftMatrix (D : G → Matrix X X ℂ) (g : G) : Matrix (X × X) (X × X) ℂ :=
  (D g⁻¹)ᵀ ⊗ₖ 1

/-- The matrix `D(g)` on the second state of a pair, for matrices `D(g)` on a set of labels of any
size: the transformation of a link at its target. -/
def rightMatrix (D : G → Matrix X X ℂ) (g : G) : Matrix (X × X) (X × X) ℂ :=
  1 ⊗ₖ D g

section Reps

variable [Fintype X] (D : G →* Matrix X X ℂ)

/-- The transformation of a link at its source, `D(g⁻¹)ᵀ` on the first state of the pair. -/
def leftHom : G →* Matrix (X × X) (X × X) ℂ where
  toFun := leftMatrix D
  map_one' := by simp [leftMatrix]
  map_mul' g h := by
    rw [leftMatrix, leftMatrix, leftMatrix, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.transpose_mul, ← map_mul, mul_inv_rev]

/-- The transformation of a link at its target, `D(g)` on the second state of the pair. -/
def rightHom : G →* Matrix (X × X) (X × X) ℂ where
  toFun := rightMatrix D
  map_one' := by simp [rightMatrix]
  map_mul' g h := by
    rw [rightMatrix, rightMatrix, rightMatrix, ← Matrix.mul_kronecker_mul, Matrix.mul_one, map_mul]

end Reps

/-- The link tensor `B^{m n} = β^{j} |n)(m|` of `eqBten2`, zero on pairs in different sectors;
the row is the virtual leg at the target of the link. Source: arXiv:1511.08426, `eqBten2`,
lines 434–437. -/
def linkTensor (β : ι → ℂ) (τ : X × X) : Matrix X X ℂ :=
  Matrix.of fun a b ↦ if a = τ.2 ∧ b = τ.1 ∧ j τ.1 = j τ.2 then β (j τ.1) else 0

/-! ### The link conditions -/

section Link

variable {j} {D : G → Matrix X X ℂ}

omit [Group G] [DecidableEq X] [DecidableEq ι] in
/-- Matrices that do not mix sectors are row finite when every sector is finite. -/
theorem rowFinite_of_preserves (hj : ∀ i, (j ⁻¹' {i}).Finite)
    (hD : ∀ g x y, D g x y ≠ 0 → j x = j y) (g : G) : RowFinite (D g) := fun x ↦
  (hj (j x)).subset fun y hy ↦ (hD g x y hy).symm

omit [Group G] [DecidableEq X] [DecidableEq ι] in
/-- Matrices that do not mix sectors are column finite when every sector is finite. -/
theorem rowFinite_transpose_of_preserves (hj : ∀ i, (j ⁻¹' {i}).Finite)
    (hD : ∀ g x y, D g x y ≠ 0 → j x = j y) (g : G) : RowFinite (D g)ᵀ := fun x ↦
  (hj (j x)).subset fun y hy ↦ hD g y x hy

omit [DecidableEq ι] in
theorem rowFinite_leftMatrix (h : ∀ g, RowFinite (D g)ᵀ) (g : G) :
    RowFinite (leftMatrix D g) := fun τ ↦
  ((h g⁻¹ τ.1).prod (Set.finite_singleton τ.2)).subset fun τ' hτ ↦ by
    simp only [leftMatrix, kroneckerMap_apply, Matrix.one_apply, Function.mem_support, mul_ite,
      mul_one, mul_zero, ne_eq, ite_eq_right_iff, Classical.not_imp] at hτ
    exact ⟨hτ.2, hτ.1.symm⟩

omit [Group G] [DecidableEq ι] in
theorem rowFinite_rightMatrix (h : ∀ g, RowFinite (D g)) (g : G) :
    RowFinite (rightMatrix D g) := fun τ ↦
  ((Set.finite_singleton τ.1).prod (h g τ.2)).subset fun τ' hτ ↦ by
    simp only [rightMatrix, kroneckerMap_apply, Matrix.one_apply, Function.mem_support, ite_mul,
      one_mul, zero_mul, ne_eq, ite_eq_right_iff, Classical.not_imp] at hτ
    exact ⟨hτ.1.symm, hτ.2⟩

/-- The link tensor has at most one nonzero entry for every state of the link. -/
theorem finite_linkTensor (β : ι → ℂ) (τ : X × X) :
    {p : X × X | linkTensor j β τ p.1 p.2 ≠ 0}.Finite :=
  (Set.finite_singleton (τ.2, τ.1)).subset fun p hp ↦ by
    simp only [linkTensor, of_apply, Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff,
      Classical.not_imp] at hp
    exact Prod.ext hp.1.1 hp.1.2.1

/-- **`eqsym2` at the source**, for a set of labels of any size: `Θ̃^{L†}_g B = B D(g⁻¹)ᵀ`. Source:
arXiv:1511.08426, `eqsym2`. -/
theorem leftMatrix_linkTensor (hD : ∀ g x y, D g x y ≠ 0 → j x = j y) (β : ι → ℂ) (g : G)
    (τ : X × X) (a b : X) :
    ∑ᶠ τ', leftMatrix D g τ τ' * linkTensor j β τ' a b =
      finMul (linkTensor j β τ) (D g⁻¹)ᵀ a b := by
  rw [finsum_eq_single _ (b, a) fun τ' hτ ↦ ?_, finMul, finsum_eq_single _ τ.1 fun c hc ↦ ?_]
  · simp only [leftMatrix, linkTensor, kroneckerMap_apply, transpose_apply, Matrix.one_apply,
      of_apply]
    by_cases hz : D g⁻¹ b τ.1 = 0
    · simp [hz]
    · simp only [true_and, hD _ _ _ hz, eq_comm (a := a)]
      split_ifs <;> simp_all [mul_comm]
  · simp [linkTensor, hc]
  · have : ¬ (a = τ'.2 ∧ b = τ'.1 ∧ j τ'.1 = j τ'.2) := fun h ↦
      hτ (Prod.ext h.2.1.symm h.1.symm)
    simp [linkTensor, this]

omit [Group G] in
/-- **`eqsym2` at the target**, for a set of labels of any size: `Θ^R_g B = D(g)ᵀ B`. Source:
arXiv:1511.08426, `eqsym2`. -/
theorem rightMatrix_linkTensor (hD : ∀ g x y, D g x y ≠ 0 → j x = j y) (β : ι → ℂ) (g : G)
    (τ : X × X) (a b : X) :
    ∑ᶠ τ', rightMatrix D g τ τ' * linkTensor j β τ' a b =
      finMul (D g)ᵀ (linkTensor j β τ) a b := by
  rw [finsum_eq_single _ (b, a) fun τ' hτ ↦ ?_, finMul, finsum_eq_single _ τ.2 fun c hc ↦ ?_]
  · simp only [rightMatrix, linkTensor, kroneckerMap_apply, transpose_apply, Matrix.one_apply,
      of_apply]
    by_cases hz : D g τ.2 a = 0
    · simp [hz]
    · by_cases hb : τ.1 = b
      · subst hb
        simp [← hD _ _ _ hz]
      · simp [hb, Ne.symm hb]
  · simp [linkTensor, hc]
  · have : ¬ (a = τ'.2 ∧ b = τ'.1 ∧ j τ'.1 = j τ'.2) := fun h ↦
      hτ (Prod.ext h.2.1.symm h.1.symm)
    simp [linkTensor, this]

end Link

/-! ### The coefficients of the state -/

section Coefficients

variable {V E : Type*} (Λ : Lattice V E) {P : V → Type*}

/-- The labels that a configuration `|m_e n_e⟩` of the links puts on the virtual legs at a vertex:
`n_e` on the leg at the target of `e` and `m_e` on that at its source, by `eqBten2`. -/
def pairConfig (τ : E → X × X) (v : V) : LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v :=
  fun q ↦ if q.val.2 then (τ q.val.1).2 else (τ q.val.1).1

variable [Fintype V] [Fintype E] {j}

/-- **The coefficients of the state** for the link tensor `eqBten2`: every link copies its state to
its virtual legs, so the contraction has one term, the product of the weights of the links and of
the entries of the vertex tensors. Source: arXiv:1511.08426, lines 382–390 and 434–437. -/
theorem gpeps_linkTensor_apply
    (A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ) (β : E → ι → ℂ)
    (σ : (v : V) → P v) {τ : E → X × X} (hτ : ∀ e, j (τ e).1 = j (τ e).2) :
    gpeps Λ (fun _ ↦ X) A (fun e ↦ linkTensor j (β e)) σ τ =
      (∏ e, β e (j (τ e).1)) * ∏ v, A v (pairConfig Λ τ v) (σ v) := by
  unfold gpeps contraction bondProd
  rw [finsum_eq_single _ (fun q ↦ if q.2 then (τ q.1).2 else (τ q.1).1)]
  · congr 1
    exact Finset.prod_congr rfl fun e _ ↦ by simp [linkTensor, hτ e]
  · intro b hb
    obtain ⟨⟨e, c⟩, hc⟩ := Function.ne_iff.mp hb
    rw [Finset.prod_eq_zero (Finset.mem_univ e), zero_mul]
    simp only [linkTensor, of_apply, ite_eq_right_iff]
    rintro ⟨h1, h2, -⟩
    cases c
    · exact absurd h2 hc
    · exact absurd h1 hc

end Coefficients

/-! ### Gauge invariance -/

section RowGauge

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (Λ : Lattice V E) {P : V → Type*}
  {j}

/-- **Gauge invariance without truncation, on the pairs of a link in one sector.** The states of a
link are labelled by a set `K` with an injective map `p` to the pairs `|m n⟩`, whose image contains
all pairs of states in the same sector, as for the link space `⊕_J V_J ⊗ V_J^*` in the
representation basis. With the link tensors of `eqBten2`, every vertex tensor satisfying the virtual
Gauss law `eqsym1` gives a gauge-invariant state. The virtual legs carry a set of labels `X` of any
size, such as the matrix elements of all irreducible representations of a compact group, divided
into finite sectors that the matrices `D(g)` do not mix; the matter carries row-finite matrices. No
condition is placed on the weights `β`. Source: arXiv:1511.08426, lines 403–437. -/
theorem gpeps_rowInvariant_of_sectorPairs {K : Type*} {p : K → X × X}
    (hp : Function.Injective p) (hpj : ∀ x y, j x = j y → (x, y) ∈ Set.range p)
    (hj : ∀ i, (j ⁻¹' {i}).Finite) {D : G → Matrix X X ℂ}
    (hD : ∀ g x y, D g x y ≠ 0 → j x = j y) (hinv : ∀ g, finMul (D g) (D g⁻¹) = 1)
    (A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ)
    {Q : (v : V) → G → Matrix (P v) (P v) ℂ} (hQ : ∀ v g, RowFinite (Q v g))
    (hA : ∀ v g η s, ∑ᶠ s', Q v g s s' * A v η s' =
      ∑ᶠ η', gaugeAction Λ (fun _ : E ↦ X) (fun _ g ↦ (D g⁻¹)ᵀ) (fun _ g ↦ (D g)ᵀ) g v η η' *
        A v η' s)
    (β : E → ι → ℂ) (k : V → G) :
    rowGaugeOp Λ Q (fun _ g ↦ (leftMatrix D g).submatrix p p)
        (fun _ g ↦ (rightMatrix D g).submatrix p p) k
        (gpeps Λ (fun _ ↦ X) A fun e t ↦ linkTensor j (β e) (p t)) =
      gpeps Λ (fun _ ↦ X) A fun e t ↦ linkTensor j (β e) (p t) := by
  have hr := rowFinite_of_preserves hj hD
  have hc := rowFinite_transpose_of_preserves hj hD
  have hinv' : ∀ g, finMul (D g⁻¹)ᵀ (D g)ᵀ = 1 := fun g ↦ by
    rw [← Matrix.transpose_one, ← hinv g]
    ext x y
    exact finsum_congr fun z ↦ mul_comm _ _
  -- the link tensor vanishes on the pairs that are not states of the link
  have hsum : ∀ (e : E) (M : Matrix (X × X) (X × X) ℂ) (t : K) (a b : X),
      ∑ᶠ t', M.submatrix p p t t' * linkTensor j (β e) (p t') a b =
        ∑ᶠ τ', M (p t) τ' * linkTensor j (β e) τ' a b := fun e M t a b ↦
    finsum_comp_injective hp (fun τ' ↦ M (p t) τ' * linkTensor j (β e) τ' a b) fun τ' hτ ↦ by
      have h := right_ne_zero_of_mul hτ
      simp only [linkTensor, of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
      exact hpj τ'.1 τ'.2 h.1.2.2
  exact rowGaugeOp_gpeps Λ _ A (B := fun e t ↦ linkTensor j (β e) (p t))
    (fun e t ↦ finite_linkTensor (β e) (p t)) hQ
    (fun _ g t ↦ (rowFinite_leftMatrix hc g (p t)).preimage hp.injOn)
    (fun _ g t ↦ (rowFinite_rightMatrix hr g (p t)).preimage hp.injOn)
    (Lk := fun _ g ↦ (leftMatrix D g).submatrix p p)
    (Rk := fun _ g ↦ (rightMatrix D g).submatrix p p)
    (Vt := fun _ g ↦ (D g⁻¹)ᵀ) (Wt := fun _ g ↦ (D g)ᵀ) (Vh := fun _ g ↦ (D g)ᵀ)
    (Wh := fun _ g ↦ (D g⁻¹)ᵀ) (fun _ g ↦ hc g⁻¹) (fun _ g ↦ hc g) (fun _ g ↦ hr g)
    (fun _ g ↦ hr g⁻¹) (fun _ g ↦ hinv' g) (fun _ g ↦ hinv' g)
    (fun e g t a b ↦ (hsum e _ t a b).trans (leftMatrix_linkTensor hD (β e) g (p t) a b))
    (fun e g t a b ↦ (hsum e _ t a b).trans (rightMatrix_linkTensor hD (β e) g (p t) a b)) hA k

/-- **Gauge invariance without truncation**, with all pairs `|m n⟩` as states of a link: the case
of `LGT.PEPS.RepBasis.gpeps_rowInvariant_of_sectorPairs` in which `K` is `X × X`. Source:
arXiv:1511.08426, lines 403–437. -/
theorem gpeps_rowInvariant (hj : ∀ i, (j ⁻¹' {i}).Finite) {D : G → Matrix X X ℂ}
    (hD : ∀ g x y, D g x y ≠ 0 → j x = j y) (hinv : ∀ g, finMul (D g) (D g⁻¹) = 1)
    (A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ)
    {Q : (v : V) → G → Matrix (P v) (P v) ℂ} (hQ : ∀ v g, RowFinite (Q v g))
    (hA : ∀ v g η s, ∑ᶠ s', Q v g s s' * A v η s' =
      ∑ᶠ η', gaugeAction Λ (fun _ : E ↦ X) (fun _ g ↦ (D g⁻¹)ᵀ) (fun _ g ↦ (D g)ᵀ) g v η η' *
        A v η' s)
    (β : E → ι → ℂ) (k : V → G) :
    rowGaugeOp Λ Q (fun _ ↦ leftMatrix D) (fun _ ↦ rightMatrix D) k
        (gpeps Λ (fun _ ↦ X) A fun e ↦ linkTensor j (β e)) =
      gpeps Λ (fun _ ↦ X) A fun e ↦ linkTensor j (β e) :=
  gpeps_rowInvariant_of_sectorPairs Λ (p := id) Function.injective_id (fun _ _ _ ↦ ⟨_, rfl⟩) hj hD
    hinv A hQ hA β k

end RowGauge

variable [Fintype X] {j} {D : G →* Matrix X X ℂ} {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) {P : V → Type*} [∀ v, Fintype (P v)]
  [∀ v, DecidableEq (P v)]

variable (D) in
/-- The action of a gauge transformation on the virtual legs at a vertex: `D(g⁻¹)ᵀ` at the
targets and `D(g)ᵀ` at the sources of the links. -/
abbrev legAction (g : G) (v : V) :=
  gaugeAction Λ (fun _ : E ↦ X) (fun _ g ↦ (D g⁻¹)ᵀ) (fun _ g ↦ (D g)ᵀ) g v

/-- **Gauge invariance**: with the link tensors of `eqBten2`, every vertex tensor satisfying the
virtual Gauss law `eqsym1` gives a gauge-invariant state; for finite sets of labels. Source:
arXiv:1511.08426, lines 403–437. -/
theorem gpeps_invariant (hD : ∀ g x y, D g x y ≠ 0 → j x = j y)
    (A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ)
    (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' = ∑ η', legAction D Λ g v η η' * A v η' s)
    (β : E → ι → ℂ) (k : V → G) :
    gaugeOp Λ Q (fun _ ↦ leftHom D) (fun _ ↦ rightHom D) k
        (gpeps Λ (fun _ ↦ X) A fun e ↦ linkTensor j (β e)) =
      gpeps Λ (fun _ ↦ X) A fun e ↦ linkTensor j (β e) := by
  refine gpeps_rowInvariant Λ (fun _ ↦ Set.toFinite _) hD (fun g ↦ ?_) A (fun _ _ ↦ .of_finite _)
    (fun v g η s ↦ by simpa only [finsum_eq_sum_of_fintype] using hA v g η s) β k
  rw [finMul_eq_mul, ← map_mul, mul_inv_cancel, map_one]

/-! ### Vertex tensors of a finite group -/

omit [Fintype V] [DecidableEq ι] in
/-- The action on the virtual legs is an anti-homomorphism. -/
theorem legAction_mul (a b : G) (v : V) :
    legAction D Λ (a * b) v = legAction D Λ b v * legAction D Λ a v := by
  unfold legAction gaugeAction
  erw [endpointAction_mul]
  congr 1
  · funext e
    simp only [mul_inv_rev, map_mul, Matrix.transpose_mul]
  · funext e
    rw [← Matrix.transpose_mul, ← map_mul]

omit [Fintype V] [DecidableEq E] [DecidableEq ι] in
theorem legAction_one (v : V) : legAction D Λ 1 v = 1 := by
  ext η η'
  simp only [legAction, gaugeAction, endpointAction, inv_one, map_one, Matrix.transpose_one]
  by_cases h : η = η'
  · subst h
    simp
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    rw [one_apply_ne h]
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    have h1 : (1 : Matrix X X ℂ) (η' p) (η p) = 0 := one_apply_ne (Ne.symm hp)
    have h2 : (1 : Matrix X X ℂ) (η p) (η' p) = 0 := one_apply_ne hp
    split_ifs <;> assumption

variable [Fintype G]

variable (D) in
/-- The average of a vertex tensor over the group: `Σ_h D(h⁻¹)-legs ⊗ Q(h)` applied to `A₀`. -/
def twirl (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (A₀ : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ) (v : V) :
    LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ :=
  ∑ h, legAction D Λ h⁻¹ v * Matrix.of (A₀ v) * (Q v h)ᵀ

omit [Fintype V] [DecidableEq ι] [Fintype G] in
/-- The virtual Gauss law `eqsym1` in matrix form: `A Q(g)ᵀ = legAction(g) A`. -/
theorem sym_iff (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ) (v : V) (g : G) :
    (∀ η s, ∑ s', Q v g s s' * A v η s' = ∑ η', legAction D Λ g v η η' * A v η' s) ↔
      Matrix.of (A v) * (Q v g)ᵀ = legAction D Λ g v * Matrix.of (A v) := by
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, mul_comm (A v _ _)]

omit [Fintype V] [DecidableEq ι] in
/-- **The average satisfies the virtual Gauss law** `eqsym1`. -/
theorem twirl_sym (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (A₀ : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ) (v : V) (g : G)
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v) (s : P v) :
    ∑ s', Q v g s s' * twirl D Λ Q A₀ v η s' =
      ∑ η', legAction D Λ g v η η' * twirl D Λ Q A₀ v η' s := by
  revert η s
  rw [sym_iff (D := D) Λ Q (twirl D Λ Q A₀)]
  change (∑ h, legAction D Λ h⁻¹ v * Matrix.of (A₀ v) * (Q v h)ᵀ) * (Q v g)ᵀ =
    legAction D Λ g v * ∑ h, legAction D Λ h⁻¹ v * Matrix.of (A₀ v) * (Q v h)ᵀ
  rw [Matrix.sum_mul, Matrix.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [Equiv.coe_mulLeft, map_mul, Matrix.transpose_mul, ← Matrix.mul_assoc]
  rw [← legAction_mul, mul_inv_rev, inv_mul_cancel_right]

omit [Fintype V] [DecidableEq ι] in
/-- **A vertex tensor satisfying `eqsym1` is its own average**, up to the order of the group:
the averaged tensors are all the vertex tensors of gauge-invariant states. -/
theorem twirl_eq_self (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' = ∑ η', legAction D Λ g v η η' * A v η' s)
    (v : V) : twirl D Λ Q A v = (Fintype.card G : ℂ) • A v := by
  have h : ∀ g, legAction D Λ g⁻¹ v * Matrix.of (A v) * (Q v g)ᵀ = Matrix.of (A v) := fun g ↦ by
    rw [Matrix.mul_assoc, (sym_iff (D := D) Λ Q A v g).mp (hA v g), ← Matrix.mul_assoc,
      ← legAction_mul, mul_inv_cancel, legAction_one, Matrix.one_mul]
  change (∑ g, legAction D Λ g⁻¹ v * Matrix.of (A v) * (Q v g)ᵀ :
    Matrix (LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v) (P v) ℂ) =
      (Fintype.card G : ℂ) • Matrix.of (A v)
  rw [Finset.sum_congr rfl fun g _ ↦ h g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ]

/-- **Gauge-invariant states of a finite group from arbitrary tensors**: averaging any vertex
tensors over the group and taking the link tensors of `eqBten2` gives a gauge-invariant state. -/
theorem gpeps_twirl_invariant (hD : ∀ g x y, D g x y ≠ 0 → j x = j y)
    (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (A₀ : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ) (β : E → ι → ℂ)
    (k : V → G) :
    gaugeOp Λ Q (fun _ ↦ leftHom D) (fun _ ↦ rightHom D) k
        (gpeps Λ (fun _ ↦ X) (twirl D Λ Q A₀) fun e ↦ linkTensor j (β e)) =
      gpeps Λ (fun _ ↦ X) (twirl D Λ Q A₀) fun e ↦ linkTensor j (β e) :=
  gpeps_invariant Λ hD _ Q (twirl_sym Λ Q A₀) β k

end RepBasis

end PEPS

end LGT
