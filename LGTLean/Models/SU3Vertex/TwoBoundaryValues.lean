/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.WeightedEnergy

/-!
# Transfer of multiplicities from the product of two matrices, and the bound two

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`. The chain spans
`sector (Q.weight n t s)`, and every nonzero sector is of this form.

Let `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) and `e_j = (-1)^j ket_j`. In the sector with
`n + 2` kets, `Q.lift s n t ξ = ∑ j, ξ_j (e_j - e_{j+1})` maps `ℂ^(n+1)` bijectively onto the
orthogonal complement of the one-dimensional kernel of `C_T`, and
`N • C_T (Q.lift s n t ξ) = Q.lift s n t (A B ξ)`. Here `A = Q.mat false n t` and
`B = Q.mat true n t` are the real five-diagonal matrices of `T_A T_A†` and `T_B T_B†`, with
denominators cleared, in chains of `n + 1` signed kets, which have `t` unpaired determinants for `A`
and `t + 1` for `B`. Their off-diagonal entries are nonpositive, and `N = Q.totalScale n t > 0`.

The file has two results.

* **Transfer.** If every eigenspace of `A B` for a real eigenvalue `r > 0` has dimension at most
  `d`, `d ≥ 1`, then every eigenspace of `C_T` in the sector with `n + 2` kets has dimension at
  most `d`, for every complex eigenvalue. For the eigenvalue zero the dimension is one. Any other
  eigenvalue `μ` is a positive real number, its eigenvectors lie in the image of `Q.lift`, and
  they correspond to the eigenvectors of `A B` for `r = N μ`.
* **The bound two.** An eigenvector `v` of `A B` for a real eigenvalue vanishes if `v_0 = 0` and
  `(B v)_0 = 0`. This comes from an energy estimate for weighted matrices (`WeightedEnergy.lean`).
  So the eigenspaces of `A B`, and those of `C_T`, have dimension at most two.

This addresses the nondegeneracy conjecture before Eq. (76) in arXiv:2407.19181v2. The bound one
is proved in `SingleObservation.lean` and `SeventhSpectrum.lean` with the shooting argument, and
uses the transfer result with `d = 1`.

In the statements, `PerronFor (Fin (n + 1))` is the Perron–Frobenius theorem for nonnegative
matrices of this order, proved as `perronFor`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.realLevel` — the eigenspace of `A B` in `ℂ^(n+1)` for a real
  number `r`.
* `LGT.SU3Vertex.LoopChart.LoopChain.boundaryMap` — the map `v ↦ (v_0, (B v)_0)`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.rank_transfer` — the transfer of multiplicity bounds.
* `LGT.SU3Vertex.LoopChart.LoopChain.boundary_injective`,
  `LGT.SU3Vertex.LoopChart.LoopChain.rank_le_two` — the bound two.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open Matrix ManyBody.InversePositive

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The eigenspace of `A B` in `ℂ^(n+1)` for the real number `r`. -/
def realLevel (r : ℝ) :=
  Module.End.eigenspace ((Q.product n t).map Complex.ofRealHom).mulVecLin (r : ℂ)

/-- The linear map `v ↦ (v_0, (B v)_0)` from `ℂ^(n+1)` to `ℂ²`, where `B = Q.mat true n t`. -/
def boundaryMap : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ × ℂ :=
  (LinearMap.proj 0).prod
    ((LinearMap.proj 0).comp ((Q.mat true n t).map Complex.ofRealHom).mulVecLin)

/-- The map `v ↦ (v_0, (B v)_0)` is injective on the eigenspace of `A B` for every real `r`. -/
theorem boundary_injective (pf : PerronFor (Fin (n + 1))) (r : ℝ) :
    Function.Injective ((Q.boundaryMap n t).comp (Q.realLevel n t r).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have he := Module.End.mem_eigenspace_iff.mp v.property
  have hb := LinearMap.mem_ker.mp hv
  exact Subtype.ext (Q.two_boundary n t pf he (congrArg Prod.fst hb) (congrArg Prod.snd hb))

/-- Every eigenspace of `A B` for a real eigenvalue has dimension at most two. -/
theorem rank_realLevel (pf : PerronFor (Fin (n + 1))) (r : ℝ) :
    Module.finrank ℂ (Q.realLevel n t r) ≤ 2 := by
  simpa [Module.finrank_prod] using
    LinearMap.finrank_le_finrank_of_injective (Q.boundary_injective n t pf r)

/-- Let `d ≥ 1`. If the eigenspaces of `A B` for all real `r > 0` have dimension at most `d`, then
for every complex `μ` the eigenspace of the seventh Casimir operator in the sector with `n + 2`
kets has dimension at most `d`. -/
theorem rank_transfer {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ r : ℝ, 0 < r → Module.finrank ℂ (Q.realLevel n t r) ≤ d) (μ : ℂ) :
    Module.finrank ℂ ↥(sector (Q.weight (n + 1) t s) ⊓
      Module.End.eigenspace seventhCasimir μ) ≤ d := by
  let W := sector (Q.weight (n + 1) t s)
  by_cases h₀ : μ = 0
  · have hW : W ≠ ⊥ := by
      intro h
      have hd : Module.finrank ℂ W = n + 2 := Q.dimension _ _ _
      rw [h, finrank_bot] at hd
      omega
    rw [h₀, Module.End.eigenspace_zero, finrank_sector_inf_ker hW]
    exact hd
  by_cases hn : W ⊓ Module.End.eigenspace seventhCasimir μ = ⊥
  · rw [hn, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨p, hp, hp'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨r, hr, rfl⟩ := nonneg_of_seventhCasimir_eq_smul (sector_le_harmonic _ hp.1)
    hp' (Module.End.mem_eigenspace_iff.mp hp.2)
  have hp₀ : 0 < r := lt_of_le_of_ne hr (fun e ↦ h₀ (by rw [← e, Complex.ofReal_zero]))
  apply le_trans _ (h _ (mul_pos (Q.totalScale_pos n t) hp₀))
  apply le_trans _ (Submodule.finrank_map_le (Q.lift s n t) _)
  apply Submodule.finrank_mono
  intro z hz
  have he := Module.End.mem_eigenspace_iff.mp hz.2
  obtain ⟨v, rfl⟩ := Q.exists_lift_of_eigen s n t hz.1 h₀ he
  exact ⟨v, Module.End.mem_eigenspace_iff.mpr ((Q.scaled_eigen_iff _ _ _ _ _).mp he), rfl⟩

/-- Every eigenspace of the seventh Casimir operator in the sector with `n + 2` kets has dimension
at most two. -/
theorem rank_le_two (pf : PerronFor (Fin (n + 1))) (μ : ℂ) :
    Module.finrank ℂ ↥(sector (Q.weight (n + 1) t s) ⊓
      Module.End.eigenspace seventhCasimir μ) ≤ 2 :=
  Q.rank_transfer s n t (by decide) (fun r _ ↦ Q.rank_realLevel n t pf r) μ

end LoopChain

end LGT.SU3Vertex.LoopChart

end
