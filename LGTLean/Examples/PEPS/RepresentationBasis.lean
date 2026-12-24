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
in different sectors, so the state lies in the representation basis.

The link space here is the finite one spanned by the pairs of the sectors on the virtual legs; the
state on the untruncated link space of all irreducible representations is
`LGT.PEPS.UntruncatedRep.tensorState_mem_physical`.

Source: Zohar and Burrello, arXiv:1511.08426, lines 306–311 (`eqsym1`), 372–384 (the
transformations of the link), 403–411 (`eqsym2`) and 434–437 (`eqBten2`, "straightforward").

## Main definitions

* `LGT.PEPS.RepBasis.linkTensor` — `eqBten2`.
* `LGT.PEPS.RepBasis.twirl` — the average of a vertex tensor over a finite group.

## Main results

* `LGT.PEPS.RepBasis.leftHom_linkTensor`, `LGT.PEPS.RepBasis.rightHom_linkTensor` — `eqsym2`.
* `LGT.PEPS.RepBasis.gpeps_invariant` — gauge invariance from `eqsym1`.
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

variable {G : Type*} [Group G] {X ι : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι]
  (j : X → ι) (D : G →* Matrix X X ℂ)

/-- The transformation of a link at its source, `D(g⁻¹)ᵀ` on the first state of the pair. -/
def leftHom : G →* Matrix (X × X) (X × X) ℂ where
  toFun g := (D g⁻¹)ᵀ ⊗ₖ 1
  map_one' := by simp
  map_mul' g h := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.transpose_mul, ← map_mul,
      mul_inv_rev]

/-- The transformation of a link at its target, `D(g)` on the second state of the pair. -/
def rightHom : G →* Matrix (X × X) (X × X) ℂ where
  toFun g := 1 ⊗ₖ D g
  map_one' := by simp
  map_mul' g h := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, map_mul]

/-- The link tensor `B^{m n} = β^{j} |n)(m|` of `eqBten2`, zero on pairs in different sectors;
the row is the virtual leg at the target of the link. Source: arXiv:1511.08426, `eqBten2`,
lines 434–437. -/
def linkTensor (β : ι → ℂ) (τ : X × X) : Matrix X X ℂ :=
  Matrix.of fun a b ↦ if a = τ.2 ∧ b = τ.1 ∧ j τ.1 = j τ.2 then β (j τ.1) else 0

variable {j D}

omit [DecidableEq ι] in
theorem sum_leftHom_smul (M : X × X → Matrix X X ℂ) (g : G) (τ : X × X) :
    ∑ τ', leftHom D g τ τ' • M τ' = ∑ m, D g⁻¹ m τ.1 • M (m, τ.2) := by
  simp only [leftHom, MonoidHom.coe_mk, OneHom.coe_mk, kroneckerMap_apply, transpose_apply,
    one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq ι] in
theorem sum_rightHom_smul (M : X × X → Matrix X X ℂ) (g : G) (τ : X × X) :
    ∑ τ', rightHom D g τ τ' • M τ' = ∑ n, D g τ.2 n • M (τ.1, n) := by
  simp only [rightHom, MonoidHom.coe_mk, OneHom.coe_mk, kroneckerMap_apply, one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_smul, zero_smul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **`eqsym2` at the source**: `Θ̃^{L†}_g B = B D(g⁻¹)ᵀ`. Source: arXiv:1511.08426, `eqsym2`. -/
theorem leftHom_linkTensor (hD : ∀ g x y, D g x y ≠ 0 → j x = j y) (β : ι → ℂ) (g : G)
    (τ : X × X) :
    ∑ τ', leftHom D g τ τ' • linkTensor j β τ' = linkTensor j β τ * (D g⁻¹)ᵀ := by
  rw [sum_leftHom_smul]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, linkTensor, of_apply, mul_apply,
    transpose_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [Ne.symm hc]) (by simp),
    Finset.sum_eq_single τ.1 (fun c _ hc ↦ by simp [hc]) (by simp)]
  by_cases hz : D g⁻¹ b τ.1 = 0
  · simp [hz]
  · simp only [true_and, hD _ _ _ hz]
    split_ifs <;> ring

/-- **`eqsym2` at the target**: `Θ^R_g B = D(g)ᵀ B`. Source: arXiv:1511.08426, `eqsym2`. -/
theorem rightHom_linkTensor (hD : ∀ g x y, D g x y ≠ 0 → j x = j y) (β : ι → ℂ) (g : G)
    (τ : X × X) :
    ∑ τ', rightHom D g τ τ' • linkTensor j β τ' = (D g)ᵀ * linkTensor j β τ := by
  rw [sum_rightHom_smul]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, linkTensor, of_apply, mul_apply,
    transpose_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [Ne.symm hc]) (by simp),
    Finset.sum_eq_single τ.2 (fun c _ hc ↦ by simp [hc]) (by simp)]
  by_cases hz : D g τ.2 a = 0
  · simp [hz]
  · simp only [true_and, ← hD _ _ _ hz]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) {P : V → Type*} [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)]

variable (D) in
/-- The action of a gauge transformation on the virtual legs at a vertex: `D(g⁻¹)ᵀ` at the
targets and `D(g)ᵀ` at the sources of the links. -/
abbrev legAction (g : G) (v : V) :=
  gaugeAction Λ (fun _ : E ↦ X) (fun _ g ↦ (D g⁻¹)ᵀ) (fun _ g ↦ (D g)ᵀ) g v

/-- **Gauge invariance**: with the link tensors of `eqBten2`, every vertex tensor satisfying the
virtual Gauss law `eqsym1` gives a gauge-invariant state. Source: arXiv:1511.08426,
lines 403–437. -/
theorem gpeps_invariant (hD : ∀ g x y, D g x y ≠ 0 → j x = j y)
    (A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ)
    (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' = ∑ η', legAction D Λ g v η η' * A v η' s)
    (β : E → ι → ℂ) (k : V → G) :
    gaugeOp Λ Q (fun _ ↦ leftHom D) (fun _ ↦ rightHom D) k
        (gpeps Λ (fun _ ↦ X) A fun e ↦ linkTensor j (β e)) =
      gpeps Λ (fun _ ↦ X) A fun e ↦ linkTensor j (β e) := by
  have hinv : ∀ g : G, (D g⁻¹)ᵀ * (D g)ᵀ = 1 := fun g ↦ by
    rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.transpose_one]
  exact gaugeOp_gpeps Λ _ _ _ _ _ _ (Vt := fun _ g ↦ (D g⁻¹)ᵀ) (Wt := fun _ g ↦ (D g)ᵀ)
    (Vh := fun _ g ↦ (D g)ᵀ) (Wh := fun _ g ↦ (D g⁻¹)ᵀ) (fun _ g ↦ hinv g) (fun _ g ↦ hinv g)
    (fun e g τ ↦ leftHom_linkTensor hD (β e) g τ) (fun e g τ ↦ rightHom_linkTensor hD (β e) g τ)
    hA k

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
