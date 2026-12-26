/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionSign
import LGTLean.Models.YangMills.SignIsometry
import LGTLean.Net.BranchEntropy
import LGTLean.Reduction.BoxEntropyBasis

/-!
# The characters of sets of links

The signs `(-1)^{Σ_e z_e ε_e}` of sets of links and their sums over the closed sets `ε`. The sum
vanishes unless `z_e = θ(src e) + θ(dst e)` for some set `θ` of vertices
(`LGT.YangMills.MatterSites.closedSum_eq_zero`). This gives the components of a state with an
auxiliary `ℤ₂` field in the other basis of the qubits, for the comparison of entropies in
`LGTLean/Reduction/PositionParityEntropy.lean`.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy
open scoped TensorProduct lp InnerProductSpace ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

/-! ### The characters of sets of links -/

section Characters

variable {E : Type*}

/-- The sign `(-1)^{z w}` of two bits. -/
def bitChar (z w : Bool) : ℝ := if z && w then -1 else 1

theorem bitChar_xor (z w w' : Bool) : bitChar z (xor w w') = bitChar z w * bitChar z w' := by
  cases z <;> cases w <;> cases w' <;> simp [bitChar]

theorem bitChar_comm (z w : Bool) : bitChar z w = bitChar w z := by
  rw [bitChar, bitChar, Bool.and_comm]

theorem sum_bitChar (z z' : Bool) :
    ∑ w, bitChar z w * bitChar z' w = if z = z' then 2 else 0 := by
  cases z <;> cases z' <;> simp [bitChar, one_add_one_eq_two]

variable [Fintype E]

/-- The character `ε ↦ (-1)^{Σ_e z_e ε_e}` of the sets of links. -/
def linkChar (z ε : E → Bool) : ℝ := ∏ e, bitChar (z e) (ε e)

theorem linkChar_addBits (z ε ε' : E → Bool) :
    linkChar z (addBits ε ε') = linkChar z ε * linkChar z ε' := by
  rw [linkChar, linkChar, linkChar, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ bitChar_xor _ _ _

theorem linkChar_comm (z ε : E → Bool) : linkChar z ε = linkChar ε z :=
  Finset.prod_congr rfl fun _ _ ↦ bitChar_comm _ _

variable [DecidableEq E]

/-- The orthogonality of the characters. -/
theorem sum_linkChar (z z' : E → Bool) :
    ∑ ε, linkChar z ε * linkChar z' ε = if z = z' then 2 ^ Fintype.card E else 0 := by
  have h1 : ∀ ε : E → Bool, linkChar z ε * linkChar z' ε =
      ∏ e, bitChar (z e) (ε e) * bitChar (z' e) (ε e) := fun ε ↦
    Finset.prod_mul_distrib.symm
  rw [Finset.sum_congr rfl fun ε _ ↦ h1 ε,
    ← Fintype.prod_sum fun e w ↦ bitChar (z e) w * bitChar (z' e) w,
    Finset.prod_congr rfl fun e _ ↦ sum_bitChar (z e) (z' e)]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

end Characters

variable {κ m V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### The sum over the closed sets -/

/-- The differences `θ(src e) + θ(dst e)` of a set of vertices. -/
def coboundary (Λ : Lattice V E) (θ : V → Bool) : E → Bool :=
  fun e ↦ xor (θ (Λ.src e)) (θ (Λ.dst e))

variable {Λ : Lattice V E}

omit [DecidableEq E] in
/-- The signs of the boundary of `ε` at the vertices of `θ`. -/
theorem prod_vertexSign_coboundary [Fintype V] (θ : V → Bool) (ε : E → Bool) :
    ∏ v, (if θ v then vertexSign Λ ε v else 1) = (linkChar (coboundary Λ θ) ε : ℂ) := by
  have h1 : ∀ v, (if θ v then vertexSign Λ ε v else 1) = ∏ e,
      ((if Λ.src e = v then (bitChar (θ (Λ.src e)) (ε e) : ℂ) else 1) *
        if Λ.dst e = v then (bitChar (θ (Λ.dst e)) (ε e) : ℂ) else 1) := fun v ↦ by
    by_cases hv : θ v
    · rw [ite_eq_left hv, vertexSign]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      congr 1 <;> split_ifs with h2 <;> first
        | rfl
        | (rw [h2, hv]; cases ε e <;> simp [bitChar, bitSign])
    · rw [ite_eq_right hv]
      refine (Finset.prod_eq_one fun e _ ↦ ?_).symm
      have h3 : θ v = false := by simpa using hv
      split_ifs with h2 h4 h4
      · rw [h2, h4, h3]; simp [bitChar]
      · rw [h2, h3]; simp [bitChar]
      · rw [h4, h3]; simp [bitChar]
      · rw [one_mul]
  rw [Finset.prod_congr rfl fun v _ ↦ h1 v, Finset.prod_comm, linkChar, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq,
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), coboundary,
    bitChar_comm (xor _ _), bitChar_xor, bitChar_comm (ε e), bitChar_comm (ε e)]
  push_cast
  ring

open Classical in
variable (Λ) in
/-- The sum of a character over the closed sets of links. -/
def closedSum (z : E → Bool) : ℝ :=
  ∑ ζ ∈ Finset.univ.filter fun ζ : E → Bool ↦ ∀ v, vertexSign Λ ζ v = 1, linkChar z ζ

/-- **The sum vanishes unless the character is a coboundary.** -/
theorem closedSum_eq_zero [Fintype V] {z : E → Bool} (hz : ∀ θ, coboundary Λ θ ≠ z) :
    closedSum Λ z = 0 := by
  classical
  -- the condition to be closed as a mean over the sets of vertices
  have h1 : ∀ ζ : E → Bool, (if ∀ v, vertexSign Λ ζ v = 1 then (1 : ℂ) else 0) =
      (2 ^ Fintype.card V)⁻¹ * ∑ θ : V → Bool, (linkChar (coboundary Λ θ) ζ : ℂ) := fun ζ ↦ by
    have h2 : ∑ θ : V → Bool, (linkChar (coboundary Λ θ) ζ : ℂ) =
        ∏ v, (vertexSign Λ ζ v + 1) := by
      rw [Finset.sum_congr rfl fun θ _ ↦ (prod_vertexSign_coboundary (Λ := Λ) θ ζ).symm,
        ← Fintype.prod_sum fun v (t : Bool) ↦ if t then vertexSign Λ ζ v else 1]
      exact Finset.prod_congr rfl fun v _ ↦ by simp
    rw [h2]
    split_ifs with h3
    · rw [Finset.prod_congr rfl fun v _ ↦ by rw [h3 v, one_add_one_eq_two], Finset.prod_const,
        Finset.card_univ, inv_mul_cancel₀ (by positivity)]
    · obtain ⟨v, hv⟩ := not_forall.1 h3
      have h4 := (mul_self_eq_one_iff.1 (vertexSign_mul_self (Λ := Λ) ζ v)).resolve_left hv
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [h4]; norm_num), mul_zero]
  have h5 : (closedSum Λ z : ℂ) = 0 := by
    rw [closedSum, Finset.sum_filter, Complex.ofReal_sum]
    have h6 : ∀ ζ : E → Bool, (((if ∀ v, vertexSign Λ ζ v = 1 then linkChar z ζ else 0 : ℝ)) : ℂ) =
        (2 ^ Fintype.card V)⁻¹ * ∑ θ : V → Bool,
          ((linkChar z ζ * linkChar (coboundary Λ θ) ζ : ℝ) : ℂ) := fun ζ ↦ by
      have h7 := congrArg ((linkChar z ζ : ℂ) * ·) (h1 ζ)
      rw [mul_left_comm, Finset.mul_sum] at h7
      push_cast
      rw [← h7]
      split_ifs <;> simp
    refine (Finset.sum_congr rfl fun ζ _ ↦ by convert h6 ζ).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun θ _ ↦ ?_)
    rw [← Complex.ofReal_sum, sum_linkChar, ite_eq_right (Ne.symm (hz θ)), Complex.ofReal_zero]
  exact_mod_cast h5

/-- The sum of the squares. -/
theorem sum_closedSum_sq :
    ∑ z, closedSum Λ z ^ 2 = 2 ^ Fintype.card E * closedCard Λ := by
  classical
  set 𝒵 := Finset.univ.filter fun ζ : E → Bool ↦ ∀ v, vertexSign Λ ζ v = 1 with h𝒵
  have h1 : ∀ z, closedSum Λ z ^ 2 = ∑ ζ ∈ 𝒵, ∑ ζ' ∈ 𝒵, linkChar ζ z * linkChar ζ' z := fun z ↦ by
    rw [sq, closedSum, Finset.sum_mul_sum]
    refine Finset.sum_congr (by rw [h𝒵]) fun ζ _ ↦ Finset.sum_congr (by rw [h𝒵]) fun ζ' _ ↦ ?_
    rw [linkChar_comm z, linkChar_comm z]
  rw [Finset.sum_congr rfl fun z _ ↦ h1 z, Finset.sum_comm]
  have h2 : ∀ ζ ∈ 𝒵, ∑ z, ∑ ζ' ∈ 𝒵, linkChar ζ z * linkChar ζ' z = 2 ^ Fintype.card E :=
    fun ζ hζ ↦ by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun ζ' _ ↦ sum_linkChar ζ ζ', Finset.sum_ite_eq,
        ite_eq_left hζ]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1

end MatterSites

end YangMills

end LGT

end
