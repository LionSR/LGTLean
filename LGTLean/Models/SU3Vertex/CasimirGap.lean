/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.FactorSpectrum
import LGTLean.Net.InversePositive.NextLevel

/-!
# Simple eigenvalues of the seventh Casimir operator from a real matrix

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

The seventh Casimir operator is `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`). On the sector with
`n + 2` kets, an injective linear map `D = Q.lift s n t` from `ℂ^{n+1}` to the sector satisfies
`D P = H C_T D`, with the real matrix `P = Q.product n t` of order `n + 1` and the number
`H = Q.totalScale n t > 0`. Every eigenvector of `C_T` with nonzero eigenvalue is in the range of
`D`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.IsSimpleLevel`: `r` is the least eigenvalue of `C_T` on a sector that is
  greater than `a`, and its eigenspace has dimension one.
* `LGT.SU3Vertex.LoopChart.IsSimpleGap`: the case `a = 0`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.simpleLevel`: if `a ≥ 0` and `l` is the least real eigenvalue
  of `P` greater than `a`, and simple over `ℝ` (`ManyBody.InversePositive.IsNext`), then `l/H` is
  the least eigenvalue of `C_T` on the sector greater than `a/H`, and simple.
* `LGT.SU3Vertex.LoopChart.LoopChain.simpleGap`: if `l` is the least positive eigenvalue of `P`,
  with a positive eigenvector and simple (`ManyBody.InversePositive.IsBottom`), then `l/H` is the
  least positive eigenvalue of `C_T` on the sector, and simple.

That such eigenvalues of `P` exist is not proved here, see `SecondLevel.lean`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open Matrix ManyBody.InversePositive

/-- The real number `r > a` is an eigenvalue of `C_T` on the sector with labels `w`, its eigenspace
has dimension one, and no eigenvalue of `C_T` on the sector lies in `(a, r)`. -/
structure IsSimpleLevel (w : Bool × Fin 3 → ℕ) (a r : ℝ) : Prop where
  /-- The eigenvalue is greater than `a`. -/
  lt : a < r
  /-- The eigenspace of `C_T` for `r` in the sector has complex dimension one. -/
  simple : Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace seventhCasimir (r : ℂ)) = 1
  /-- Every real eigenvalue `u > a` of `C_T` on the sector is at least `r`. -/
  least : ∀ (u : ℝ), a < u → ∀ v ∈ sector w, v ≠ 0 → seventhCasimir v = (u : ℂ) • v → r ≤ u

/-- The number `r` is the least positive eigenvalue of `C_T` on the sector, and it is simple. -/
abbrev IsSimpleGap (w : Bool × Fin 3 → ℕ) (r : ℝ) := IsSimpleLevel w 0 r

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- For real `r`, `C_T (D v) = r D v` if and only if `P v = H r v`. -/
theorem scaled_eigen_iff (v : Fin (n + 1) → ℂ) (r : ℝ) :
    seventhCasimir (Q.lift s n t v) = (r : ℂ) • Q.lift s n t v ↔
      (Q.product n t).map Complex.ofRealHom *ᵥ v =
        ((Q.totalScale n t * r : ℝ) : ℂ) • v := by
  rw [lift_eigen_iff, Q.map_product, Complex.ofReal_mul,
    ← Q.map_totalScale n t Complex.ofRealHom]
  rfl

variable {Q n t} {a l : ℝ} {v : Fin (n + 1) → ℝ}

/-- If `v` is a real eigenvector of `P` for the eigenvalue `l`, then `D v` is an eigenvector of
`C_T` for `l/H`. -/
theorem level_lift (h : IsNext (Q.product n t) a l v) :
    seventhCasimir (Q.lift s n t (fun i ↦ (v i : ℂ))) =
      ((l / Q.totalScale n t : ℝ) : ℂ) • Q.lift s n t (fun i ↦ (v i : ℂ)) := by
  rw [scaled_eigen_iff, mul_div_cancel₀ l (Q.totalScale_pos n t).ne']
  exact complex_eigen h.eigen

/-- The image `D v` of a real eigenvector `v` of `P` is not zero. -/
theorem level_lift_ne_zero (h : IsNext (Q.product n t) a l v) :
    Q.lift s n t (fun i ↦ (v i : ℂ)) ≠ 0 := by
  exact fun hz ↦ complex_ne_zero h.nonzero (Q.lift_injective s n t (hz.trans (map_zero _).symm))

/-- Let `a ≥ 0` and let `l` be the least eigenvalue of `P` greater than `a`, simple with
eigenvector `v`. The eigenspace of `C_T` in the sector for `l/H` is spanned by `D v`. -/
theorem level_eigenspace (ha : 0 ≤ a) (h : IsNext (Q.product n t) a l v) :
    sector (Q.weight (n + 1) t s) ⊓
      Module.End.eigenspace seventhCasimir ((l / Q.totalScale n t : ℝ) : ℂ) =
      Submodule.span ℂ {Q.lift s n t (fun i ↦ (v i : ℂ))} := by
  have hD := Q.totalScale_pos n t
  apply le_antisymm
  · intro p hp
    have he := Module.End.mem_eigenspace_iff.mp hp.2
    have hn : ((l / Q.totalScale n t : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos (ha.trans_lt h.lt) hD).ne'
    obtain ⟨x, rfl⟩ := Q.exists_lift_of_eigen s n t hp.1 hn he
    rw [Q.scaled_eigen_iff, mul_div_cancel₀ l hD.ne'] at he
    obtain ⟨z, rfl⟩ := simple_complex h.simple he
    exact Submodule.mem_span_singleton.mpr ⟨z, (map_smul _ _ _).symm⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨Q.lift_mem _ _ _ _, Module.End.mem_eigenspace_iff.mpr (level_lift s h)⟩

/-- **Transfer of a simple eigenvalue.** Let `a ≥ 0` and let `l` be the least real eigenvalue of
`P` greater than `a`, simple over `ℝ`. Then `l/H` is the least eigenvalue of `C_T` on the sector
greater than `a/H`, and its eigenspace has complex dimension one. -/
theorem simpleLevel (ha : 0 ≤ a) (h : IsNext (Q.product n t) a l v) :
    IsSimpleLevel (Q.weight (n + 1) t s) (a / Q.totalScale n t) (l / Q.totalScale n t) := by
  have hD := Q.totalScale_pos n t
  refine ⟨(div_lt_div_iff_of_pos_right hD).mpr h.lt, ?_, ?_⟩
  · rw [level_eigenspace s ha h, finrank_span_singleton (level_lift_ne_zero s h)]
  · intro r hr p hp hn he
    have hp' := (div_nonneg ha hD.le).trans_lt hr
    obtain ⟨x, rfl⟩ := Q.exists_lift_of_eigen s n t hp (Complex.ofReal_ne_zero.mpr hp'.ne') he
    rw [Q.scaled_eigen_iff] at he
    apply (div_le_iff₀' hD).mpr
    exact least_complex (h.least _ ((div_lt_iff₀' hD).mp hr))
      (fun hz ↦ hn (by rw [hz, map_zero])) he

/-- A least positive eigenvalue with a positive eigenvector is the next eigenvalue after zero. -/
theorem firstLevel (h : IsBottom (Q.product n t) l v) : IsNext (Q.product n t) 0 l v :=
  ⟨h.pos, fun e ↦ (h.strict 0).ne' (congrFun e 0), h.eigen, h.least, h.simple⟩

/-- If `l` is the least positive eigenvalue of `P`, simple and with a positive eigenvector, then
`l/H` is the least positive eigenvalue of `C_T` on the sector, and simple. -/
theorem simpleGap (h : IsBottom (Q.product n t) l v) :
    IsSimpleGap (Q.weight (n + 1) t s) (l / Q.totalScale n t) := by
  simpa only [zero_div] using simpleLevel s le_rfl (firstLevel h)

end LoopChain

end LGT.SU3Vertex.LoopChart

end
