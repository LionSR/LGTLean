/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutantNet

/-!
# The symmetries of a net of local algebras

`ManyBody.LocalNet.symmetryHom`: **a unitary operator `W` that carries the operators of every region
to operators of another region** gives the `*`-homomorphism `A ↦ W A W^*` of the C*-algebra of the
net.
-/

open Filter Topology

noncomputable section

namespace ManyBody

namespace LocalNet

variable {V 𝒜 : Type*} [CStarAlgebra 𝒜] {𝔄 : LocalNet ℂ V 𝒜} (h : 𝔄.IsCommutantNet) {W : 𝒜}
  (hW : W ∈ unitary 𝒜) (hWr : ∀ Y, ∀ A ∈ 𝔄.region Y, ∃ Y', W * A * star W ∈ 𝔄.region Y')
include hWr

theorem conj_mem_starQuasiLocal {A : 𝒜} (hA : A ∈ starQuasiLocal h) :
    W * A * star W ∈ starQuasiLocal h := by
  have h1 : Continuous fun A : 𝒜 ↦ W * A * star W := by fun_prop
  have h2 : A ∈ closure {B | ∃ Y, B ∈ 𝔄.region Y} := Metric.mem_closure_iff.2 fun ε hε ↦ by
    obtain ⟨Y, B, hB, hAB⟩ := exists_norm_sub_lt h hA hε
    exact ⟨B, ⟨Y, hB⟩, by rwa [dist_eq_norm]⟩
  have h3 := map_mem_closure h1 h2 (t := (starQuasiLocal h : Set 𝒜)) fun B ⟨Y, hB⟩ ↦ by
    obtain ⟨Y', hY'⟩ := hWr Y B hB
    exact mem_starQuasiLocal_of_mem_region h hY'
  rwa [(isClosed_starQuasiLocal h).closure_eq] at h3

/-- **The symmetry of the C*-algebra of the net** that a unitary operator gives. -/
def symmetryHom : starQuasiLocal h →⋆ₐ[ℂ] starQuasiLocal h where
  toFun A := ⟨W * A * star W, conj_mem_starQuasiLocal h hWr A.property⟩
  map_one' := Subtype.ext (by
    change W * 1 * star W = 1
    rw [mul_one, (Unitary.mem_iff.1 hW).2])
  map_mul' A B := Subtype.ext (by
    change W * ((A : 𝒜) * B) * star W = W * A * star W * (W * B * star W)
    calc _ = W * A * 1 * B * star W := by simp only [mul_assoc, one_mul]
      _ = W * A * (star W * W) * B * star W := by rw [(Unitary.mem_iff.1 hW).1]
      _ = _ := by simp only [mul_assoc])
  map_zero' := Subtype.ext (by
    change W * 0 * star W = 0
    rw [mul_zero, zero_mul])
  map_add' A B := Subtype.ext (by
    change W * ((A : 𝒜) + B) * star W = W * A * star W + W * B * star W
    rw [mul_add, add_mul])
  commutes' z := Subtype.ext (by
    change W * (algebraMap ℂ 𝒜 z) * star W = algebraMap ℂ 𝒜 z
    rw [← Algebra.commutes, mul_assoc, (Unitary.mem_iff.1 hW).2, mul_one])
  map_star' A := Subtype.ext (by
    change W * star (A : 𝒜) * star W = star (W * A * star W)
    rw [star_mul, star_mul, star_star, mul_assoc])

theorem coe_symmetryHom_apply (A : starQuasiLocal h) :
    (symmetryHom h hW hWr A : 𝒜) = W * A * star W := rfl

end LocalNet

end ManyBody

end
