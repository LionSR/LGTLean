/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Column
import QICLean.Circuit.Model.Unitary
import QICLean.ManyBody.Sites.Product.ProductVector
import LGTLean.Net.RegisterStates

/-!
# Preparing product vectors with single-site unitaries

Let `V` be a finite set of sites with product basis `Config X`. A product vector is
`x ↦ ∏ v, p v (x v)` (`productVector p`); its factors need not be normalized and may vanish. At
each site there is a unitary that maps a given basis vector to a multiple of the given factor, and
single-site unitaries do not count towards the depth of a circuit. So if `c` is a unitary circuit
and `a` a configuration, there is a circuit `d` of the same depth with

    c.op (productVector p) = z • d.op e_a   for some complex number z.

If a multiple `v` of this vector has norm one, then `‖⟪v, w⟫‖ = ‖(d.opᴴ w) a‖` for all `w`. Bounds
for outputs of circuits on basis states thus apply to product inputs, at the same depth.

## Main results

* `ManyBody.Visibility.realize`: product inputs replaced by basis states.
* `ManyBody.Visibility.realize_unit`: the version for normalized outputs.
-/

open Finset Matrix ManyBody.SpectralFlow
open QuantumCircuit QuantumCircuit.UnitaryCircuit
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {S K : Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {U O : Matrix (Config X) (Config X) ℂ} {a : Config X}
  {v w : EuclideanSpace ℂ (Config X)} {m d : ℕ} {ε : ℝ}

local notation "𝒳" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

variable {Γ : QuantumCircuit.Geometry V}

/-- For every unitary circuit `c`, product vector and configuration `a` there are a circuit `d` of
the same depth and a complex number `z` with `c.op (productVector p) = z • d.op e_a`. -/
theorem realize (c : UnitaryCircuit Γ X) (p : ∀ v, X v → ℂ) (a : 𝒳) :
    ∃ d : UnitaryCircuit Γ X, d.depth = c.depth ∧ ∃ z : ℂ,
      c.op *ᵥ productVector p = z • (d.op *ᵥ Pi.single a 1) := by
  choose M hM s hs using fun i ↦ Registers.unitary_column (a i) (p i)
  refine ⟨(onsite (Γ := Γ) M hM).comp c, by rw [depth_comp, depth_onsite, zero_add],
    ∏ i, s i, ?_⟩
  have hh := piKronecker_mulVec_productVector M (fun i ↦ s i • Pi.single (a i) (1 : ℂ))
  simp only [hs, productVector_pi_smul, productVector_single, mulVec_smul] at hh
  rw [op_comp, op_onsite, ← mulVec_mulVec, ← hh, mulVec_smul]

variable [∀ i, Nonempty (X i)]

/-- Let `v` be a unit vector proportional to the output of the circuit `c` on a product vector.
Then there are a circuit `d` of the same depth and a configuration `a` with
`‖⟪v, w⟫‖ = ‖(d.opᴴ w) a‖` for all vectors `w`. -/
theorem realize_unit (c : UnitaryCircuit Γ X) (p : ∀ v, X v → ℂ) (α : ℂ)
    (h : v.ofLp = α • (c.op *ᵥ productVector p)) (hn : ‖v‖ = 1) :
    ∃ (d : UnitaryCircuit Γ X) (a : 𝒳), d.depth = c.depth ∧
      ∀ w : ℋ, ‖⟪v, w⟫_ℂ‖ = ‖(toEuclideanLin d.opᴴ w) a‖ := by
  let a : 𝒳 := Classical.arbitrary _
  obtain ⟨d, hd, z, hz⟩ := realize c p a
  have he : v = (α * z) • toEuclideanLin d.op (EuclideanSpace.single a (1 : ℂ)) := by
    apply WithLp.ofLp_injective 2
    rw [h, hz, smul_smul]
    rfl
  have hu : ‖α * z‖ = 1 := by
    rw [he, norm_smul, norm_toEuclideanLin_of_unitary d.op_mem_unitaryGroup] at hn
    simpa using hn
  refine ⟨d, a, hd, fun w ↦ ?_⟩
  rw [he, inner_smul_left, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, EuclideanSpace.inner_single_left,
    map_one, one_mul, norm_mul, RCLike.norm_conj, hu, one_mul]

end ManyBody.Visibility

end
