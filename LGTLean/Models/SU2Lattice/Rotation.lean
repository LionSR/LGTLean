/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.FluxTail
import LGTLean.Realization.SU2Rotation
import LGTLean.Reduction.FluxTailRotation

/-!
# Gauge transformations rotate the electric field of an `SU(2)` lattice gauge theory

For a group represented by matrices of `SU(2)` every gauge transformation of the untruncated
theory with fermions is unitary (`LGT.SU2Lattice.Untruncated.isAdjoint_gauge`). A global gauge
transformation, equal to `g` at every vertex, rotates the left electric field of every link: if
`D(g⁻¹) σ_z = σ_a D(g⁻¹)`, then `L_z Θ_g = Θ_g L_a`
(`LGT.SU2Lattice.Untruncated.linkEmb_fluxOp_mul_gauge`). It commutes with the Casimir `L²` of the
link and with the Hamiltonian.

Source of the gauge transformations: arXiv:1409.3085v2, `gaugetr`, lines 356–358.

## Main results

* `LGT.SU2Lattice.Untruncated.isAdjoint_gauge` — gauge transformations are unitary.
* `LGT.SU2Lattice.Untruncated.linkEmb_fluxOp_mul_gauge` — the rotation of the electric field.
* `LGT.SU2Lattice.Untruncated.sum_rotated_fluxOp_sq` — the three rotated components add up to the
  Casimir.
-/

open scoped TensorProduct
open ManyBody Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

/-- The second quantization of the adjoint matrix is the adjoint. -/
theorem isAdjoint_secondQ (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsAdjoint siteBasis (SU2Fermion.secondQ M) (SU2Fermion.secondQ Mᴴ) := by
  rw [isAdjoint_iff_repr]
  rintro (_ | i | _) (_ | j | _) <;>
    simp [siteBasis, Matrix.det_conjTranspose, Matrix.conjTranspose_apply]

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem linkEmb_mem_basisUnitary [Finite V] [Finite E] (e : E)
    {A : Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    (h : A ∈ basisUnitary linkBasis) :
    (RepBasis.system D (normCoupling D hD) Λ).linkEmb e A ∈ basisUnitary (orthoBasis V E) := by
  obtain ⟨A', hA, h1, h2⟩ := h
  exact ⟨_, isAdjoint_linkEmb hA e, by rw [← map_mul, h1, map_one],
    by rw [← map_mul, h2, map_one]⟩

omit [Fintype V] [Fintype E] in
theorem matterEmb_mem_basisUnitary [Finite V] [Finite E] (v : V) {A : Module.End ℂ SU2Fermion.Site}
    (h : A ∈ basisUnitary siteBasis) :
    (RepBasis.system D (normCoupling D hD) Λ).matterEmb v A ∈ basisUnitary (orthoBasis V E) := by
  obtain ⟨A', hA, h1, h2⟩ := h
  exact ⟨_, isAdjoint_matterEmb hA v, by rw [← map_mul, h1, map_one],
    by rw [← map_mul, h2, map_one]⟩

/-- **Gauge transformations are unitary**, for a group represented by unitary matrices. -/
theorem isAdjoint_gauge (hU : ∀ g, (D g)ᴴ * D g = 1) (g : V → G) :
    IsAdjoint (orthoBasis V E)
      ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
      ((RepBasis.system D (normCoupling D hD) Λ).gauge g⁻¹ : (Module.End ℂ _)ˣ) := by
  refine GaugeSystem.isAdjoint_gauge _ (fun e g ↦ linkEmb_mem_basisUnitary e ?_)
    (fun v g ↦ matterEmb_mem_basisUnitary v ?_) g
  · have h1 : LGT.RepBasis.leftHom (irrep D) (g (Λ.src e)) ∈ basisUnitary linkBasis :=
      ⟨_, isAdjoint_leftHom hU _, by rw [← map_mul, inv_mul_cancel, map_one],
        by rw [← map_mul, mul_inv_cancel, map_one]⟩
    have h2 : LGT.RepBasis.rightHom (irrep D) (g (Λ.dst e)) ∈ basisUnitary linkBasis :=
      ⟨_, isAdjoint_rightHom hU _, by rw [← map_mul, inv_mul_cancel, map_one],
        by rw [← map_mul, mul_inv_cancel, map_one]⟩
    exact mul_mem h1 h2
  · refine ⟨SU2Fermion.chargeHom D (g v)⁻¹, ?_, ?_, ?_⟩
    · have h : D (g v)⁻¹ = (D (g v))ᴴ := by
        calc D (g v)⁻¹ = (D (g v))ᴴ * D (g v) * D (g v)⁻¹ := by rw [hU, one_mul]
          _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      change IsAdjoint siteBasis (SU2Fermion.secondQ (D (g v)))
        (SU2Fermion.secondQ (D (g v)⁻¹))
      rw [h]
      exact isAdjoint_secondQ _
    · change SU2Fermion.chargeHom D (g v)⁻¹ * SU2Fermion.chargeHom D (g v) = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    · change SU2Fermion.chargeHom D (g v) * SU2Fermion.chargeHom D (g v)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]

/-- A gauge transformation moves through a link operator by the translations of the link. -/
theorem linkEmb_mul_gauge (g : V → G) (e : E)
    {A B : Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    (h : A * (LGT.RepBasis.leftHom (irrep D) (g (Λ.src e)) *
          LGT.RepBasis.rightHom (irrep D) (g (Λ.dst e))) =
        LGT.RepBasis.leftHom (irrep D) (g (Λ.src e)) *
          LGT.RepBasis.rightHom (irrep D) (g (Λ.dst e)) * B) :
    (RepBasis.system D (normCoupling D hD) Λ).linkEmb e A *
        ((RepBasis.system D (normCoupling D hD) Λ).gauge g : Module.End ℂ _) =
      ((RepBasis.system D (normCoupling D hD) Λ).gauge g : Module.End ℂ _) *
        (RepBasis.system D (normCoupling D hD) Λ).linkEmb e B := by
  have h1 := (RepBasis.system D (normCoupling D hD) Λ).conj_gauge_linkEmb g e B
  have h2 : conjAlgEquiv ℂ ((RepBasis.system D (normCoupling D hD) Λ).linkAct e g) B = A :=
    conjAlgEquiv_eq_of_mul_eq h.symm
  rw [h2, conjAlgEquiv_apply] at h1
  rw [← h1, mul_assoc, Units.inv_mul, mul_one]

/-- **A global gauge transformation rotates the electric field of every link**: if
`D(g⁻¹) σ_z = σ_a D(g⁻¹)`, then `L_z Θ_g = Θ_g L_a`. -/
theorem linkEmb_fluxOp_mul_gauge {g : G} {a : Fin 3}
    (h : D g⁻¹ * SpinCover.pauli 2 = SpinCover.pauli a * D g⁻¹) (e : E) :
    (RepBasis.system D (normCoupling D hD) Λ).linkEmb e fluxOp *
        ((RepBasis.system D (normCoupling D hD) Λ).gauge (fun _ ↦ g) : Module.End ℂ _) =
      ((RepBasis.system D (normCoupling D hD) Λ).gauge (fun _ ↦ g) : Module.End ℂ _) *
        (RepBasis.system D (normCoupling D hD) Λ).linkEmb e ((2 : ℂ) • leftGen ⊤ a) := by
  refine linkEmb_mul_gauge _ e ?_
  have hr : Commute (leftGen ⊤ a) (LGT.RepBasis.rightHom (irrep D) g) := by
    refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun k ↦ ?_
    simp only [Module.End.mul_apply, leftGen, LGT.RepBasis.leftGen_apply,
      LGT.RepBasis.rightHom_apply, Matrix.mul_assoc]
  rw [smul_mul_assoc, ← mul_assoc, leftGen_mul_leftHom h, mul_smul_comm, mul_assoc, hr.eq,
    mul_assoc]

/-- The Casimir `4 L² = K (K + 2)`, `K = 2j`, of a link. -/
abbrev casimirNumber (x : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) : ℝ :=
  x.1 * (x.1 + 2)

theorem fluxNumber_sq_le (x : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    (fluxNumber x : ℝ) ^ 2 ≤ casimirNumber x := by
  obtain ⟨K, i, j⟩ := x
  have hi : ((i : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have h0 : (0 : ℝ) ≤ (i : ℕ) := by positivity
  simp only [fluxNumber, casimirNumber]
  push_cast
  nlinarith

/-! ### The three components and the Casimir -/

open FluxTail in
omit [Fintype V] [Fintype E] in
theorem linkEmb_fluxOp_eq_diagOp [Finite V] [Finite E] (e : E) :
    (RepBasis.system D (normCoupling D hD) Λ).linkEmb e fluxOp =
      diagOp (orthoBasis V E) fun x ↦ (fluxNumber (x.2 e) : ℝ) :=
  (orthoBasis V E).ext fun x ↦ by
    rw [linkEmb_fluxOp_orthoBasis, diagOp_basis]
    push_cast
    rfl

open FluxTail in
omit [Fintype V] [Fintype E] in
/-- The Casimir of a link is diagonal in the orthonormal basis. -/
theorem linkEmb_electric_eq_diagOp [Finite V] [Finite E] (e : E) :
    (RepBasis.system D (normCoupling D hD) Λ).linkEmb e
        (LGT.RepBasis.electric fun k : ℕ ↦ (k : ℂ) * (k + 2)) =
      diagOp (orthoBasis V E) fun x ↦ casimirNumber (x.2 e) :=
  (orthoBasis V E).ext fun x ↦ by
    rw [diagOp_basis, orthoBasis_apply]
    refine GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
      (fun _ ↦ SU2Fermion.matter D) e _ _ _ ?_
    obtain ⟨K, i, j⟩ := x.2 e
    rw [linkBasis_apply, LGT.RepBasis.electric_single, DFinsupp.single_smul, casimirNumber]
    push_cast
    rfl

/-- The Casimir of a link is gauge invariant. -/
theorem linkEmb_electric_mul_gauge (f : ℕ → ℂ) (g : V → G) (e : E) :
    Commute ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e (LGT.RepBasis.electric f))
      ((RepBasis.system D (normCoupling D hD) Λ).gauge g : Module.End ℂ _) :=
  linkEmb_mul_gauge g e (by
    refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun k ↦ ?_
    simp only [Module.End.mul_apply, LGT.RepBasis.electric_apply, LGT.RepBasis.leftHom_apply,
      LGT.RepBasis.rightHom_apply, Matrix.mul_smul, Matrix.smul_mul])

/-- **The three rotated components add up to the Casimir**: if the global gauge transformations
`g_a` rotate the third axis to the axis `a`, then `Σ_a Θ_a⁻¹ (2 L_z)² Θ_a = 4 L²`. -/
theorem sum_rotated_fluxOp_sq {g : Fin 3 → G}
    (h : ∀ a, D (g a)⁻¹ * SpinCover.pauli 2 = SpinCover.pauli a * D (g a)⁻¹) (e : E) :
    ∑ a, ((RepBasis.system D (normCoupling D hD) Λ).gauge (fun _ ↦ g a)⁻¹ : Module.End ℂ _) *
        ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e fluxOp *
          (RepBasis.system D (normCoupling D hD) Λ).linkEmb e fluxOp) *
        ((RepBasis.system D (normCoupling D hD) Λ).gauge (fun _ ↦ g a) : Module.End ℂ _) =
      (RepBasis.system D (normCoupling D hD) Λ).linkEmb e
        (LGT.RepBasis.electric fun k : ℕ ↦ (k : ℂ) * (k + 2)) := by
  have h1 : ∀ a, ((RepBasis.system D (normCoupling D hD) Λ).gauge (fun _ ↦ g a)⁻¹ :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) *
        ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e fluxOp *
          (RepBasis.system D (normCoupling D hD) Λ).linkEmb e fluxOp) *
        ((RepBasis.system D (normCoupling D hD) Λ).gauge (fun _ ↦ g a) : Module.End ℂ _) =
      (RepBasis.system D (normCoupling D hD) Λ).linkEmb e
        ((4 : ℂ) • (leftGen ⊤ a * leftGen ⊤ a)) := fun a ↦ by
    have hr := linkEmb_fluxOp_mul_gauge (D := D) (hD := hD) (Λ := Λ) (h a) e
    rw [mul_assoc, mul_assoc, hr, ← mul_assoc _ _ ((RepBasis.system D (normCoupling D hD) Λ).linkEmb
      e _), hr, map_inv, mul_assoc, Units.inv_mul_cancel_left, ← map_mul, smul_mul_smul_comm]
    norm_num
  rw [Finset.sum_congr rfl fun a _ ↦ h1 a, ← map_sum, ← Finset.smul_sum, sum_leftGen_top_mul_self]
  congr 1
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun k ↦ ?_
  rw [LinearMap.smul_apply, DFinsupp.smul_apply, LGT.RepBasis.electric_apply,
    LGT.RepBasis.electric_apply, smul_smul]
  congr 1
  ring

end Untruncated

end SU2Lattice

end LGT
