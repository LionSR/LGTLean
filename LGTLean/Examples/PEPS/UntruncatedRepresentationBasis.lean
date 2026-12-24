/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationBasis
import LGTLean.States.PEPS.TensorState

/-!
# Gauge-invariant PEPS on the untruncated representation basis

The link tensor `eqBten2` of Zohar and Burrello, `B = Σ β^j |j m n⟩ ⊗ |j m) ⊗ |j n)`, with values in
the link space `⊕_J V_J ⊗ V_J^*` of all irreducible representations (`LGT.RepBasis.Space`), for
an arbitrary gauge group; for `SU(2)`, `J` runs over all spins. The virtual leg of a link carries a
finite direct sum `⊕_i V_{s i}`, the bond space of dimension `D` of the source, with repetitions
allowed (`LGT.PEPS.UntruncatedRep.Leg`). The tensor satisfies `eqsym2` for the translations of
the untruncated link, so every family of vertex tensors with `eqsym1` gives a state in the
gauge-invariant subspace of the untruncated theory. The matter spaces are arbitrary.

Source: Zohar and Burrello, arXiv:1511.08426, `eqsym1` (lines 306–311), `eqsym2` (lines 403–411)
and `eqBten2` (lines 434–437).

## Main definitions

* `LGT.PEPS.UntruncatedRep.legRep` — the representation `⊕_i D^{s i}` on a virtual leg.
* `LGT.PEPS.UntruncatedRep.linkTensor` — `eqBten2`.

## Main results

* `LGT.PEPS.UntruncatedRep.leftHom_linkTensor`, `LGT.PEPS.UntruncatedRep.rightHom_linkTensor` —
  `eqsym2`.
* `LGT.PEPS.UntruncatedRep.tensorState_mem_physical` — **the state is gauge invariant**.
-/

open Matrix TNLean.Network.DependentBondNetwork
open scoped TensorProduct

namespace LGT

namespace PEPS

namespace UntruncatedRep

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] (D : ∀ J, G →* Matrix (d J) (d J) ℂ)
  {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ → ι)

variable (d) in
/-- The basis of a virtual leg that carries the representations `s i`, for `i` in a finite set. -/
abbrev Leg : Type _ :=
  Σ i, d (s i)

/-- The representation `⊕_i D^{s i}` on a virtual leg. -/
def legRep : G →* Matrix (Leg d s) (Leg d s) ℂ where
  toFun g := blockDiagonal' fun i ↦ D (s i) g
  map_one' := by simp only [map_one]; exact blockDiagonal'_one
  map_mul' g h := by simp [← blockDiagonal'_mul]

/-- **The link tensor of `eqBten2`** in the untruncated representation basis: `β_i |s i; m n⟩` if
the virtual legs at the source and at the target are in the states `m`, `n` of the same summand
`i`, and zero otherwise. Source: arXiv:1511.08426, lines 434–437. -/
def linkTensor (β : κ → ℂ) (h t : Leg d s) : RepBasis.Space d :=
  if e : t.1 = h.1 then
    DFinsupp.single (s h.1) (Matrix.single (cast (by rw [e]) t.2) h.2 (β h.1)) else 0

omit [∀ J, Fintype (d J)] [Fintype κ] in
variable {s} in
@[simp]
theorem linkTensor_same (β : κ → ℂ) (i : κ) (n m : d (s i)) :
    linkTensor s β ⟨i, n⟩ ⟨i, m⟩ = DFinsupp.single (s i) (Matrix.single m n (β i)) := by
  simp [linkTensor]

omit [∀ J, Fintype (d J)] [Fintype κ] in
variable {s} in
theorem linkTensor_of_ne (β : κ → ℂ) {h t : Leg d s} (hne : t.1 ≠ h.1) :
    linkTensor s β h t = 0 :=
  dite_eq_right hne

/-- **`eqsym2` at the source of the link.** Source: arXiv:1511.08426, lines 403–411. -/
theorem leftHom_linkTensor (β : κ → ℂ) (g : G) (h t : Leg d s) :
    RepBasis.leftHom D g (linkTensor s β h t) =
      ∑ t', (legRep D s g⁻¹)ᵀ t' t • linkTensor s β h t' := by
  obtain ⟨i, n⟩ := h
  obtain ⟨k, m⟩ := t
  rw [Fintype.sum_sigma, Fintype.sum_eq_single k fun k' hk ↦ Finset.sum_eq_zero fun m' _ ↦ by
    simp [legRep, blockDiagonal'_apply_ne _ _ _ hk.symm]]
  by_cases hik : k = i
  · subst hik
    simp only [linkTensor_same, RepBasis.leftHom_single, legRep, MonoidHom.coe_mk, OneHom.coe_mk,
      transpose_apply, blockDiagonal'_apply_eq, ← DFinsupp.single_smul]
    simp only [← DFinsupp.singleAddHom_apply, ← map_sum]
    congr 1
    ext a b
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and, mul_comm]
  · simp [linkTensor_of_ne β (h := ⟨i, n⟩) (t := ⟨k, _⟩) hik]

/-- **`eqsym2` at the target of the link.** Source: arXiv:1511.08426, lines 403–411. -/
theorem rightHom_linkTensor (β : κ → ℂ) (g : G) (h t : Leg d s) :
    RepBasis.rightHom D g (linkTensor s β h t) =
      ∑ h', (legRep D s g)ᵀ h h' • linkTensor s β h' t := by
  obtain ⟨i, n⟩ := h
  obtain ⟨k, m⟩ := t
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun i' hi ↦ Finset.sum_eq_zero fun n' _ ↦ by
    simp [legRep, blockDiagonal'_apply_ne _ _ _ hi]]
  by_cases hik : k = i
  · subst hik
    simp only [linkTensor_same, RepBasis.rightHom_single, legRep, MonoidHom.coe_mk, OneHom.coe_mk,
      transpose_apply, blockDiagonal'_apply_eq, ← DFinsupp.single_smul]
    simp only [← DFinsupp.singleAddHom_apply, ← map_sum]
    congr 1
    ext a b
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and, mul_comm]
  · simp [linkTensor_of_ne β (h := ⟨i, _⟩) (t := ⟨k, m⟩) hik]

/-- **The state is gauge invariant in the untruncated theory**: with the link tensors of `eqBten2`,
every family of vertex tensors that satisfies the virtual Gauss law `eqsym1` gives a vector of the
gauge-invariant subspace, for an arbitrary gauge group, all irreducible representations on the
links, and arbitrary matter. Source: arXiv:1511.08426, `Lsym` (lines 341–345), lines 403–437. -/
theorem tensorState_mem_physical {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (Λ : Lattice V E) {n : Type*} [Fintype n] [DecidableEq n]
    {R : G →* Matrix n n ℂ} (C : RepBasis.Coupling D R) {MM : V → Type*}
    [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter R (Module.End ℂ (MM v))) (β : E → κ → ℂ)
    (A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ Leg d s) v → MM v)
    (hA : ∀ v g η, ((matter v).charge g : Module.End ℂ (MM v)) (A v η) =
      ∑ η', gaugeAction Λ (fun _ : E ↦ Leg d s) (fun _ g ↦ (legRep D s g⁻¹)ᵀ)
        (fun _ g ↦ (legRep D s g)ᵀ) g v η η' • A v η') :
    tensorState Λ (fun _ ↦ Leg d s) A (fun e ↦ linkTensor s (β e)) ∈
      (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).physical :=
  PEPS.tensorState_mem_physical Λ _ _ matter A _ (Vt := fun _ g ↦ (legRep D s g⁻¹)ᵀ)
    (Vh := fun _ g ↦ (legRep D s g)ᵀ)
    (fun _ g ↦ by rw [← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one])
    (fun _ g ↦ by rw [← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one])
    (fun e ↦ leftHom_linkTensor D s (β e)) (fun e ↦ rightHom_linkTensor D s (β e)) hA

end UntruncatedRep

end PEPS

end LGT
