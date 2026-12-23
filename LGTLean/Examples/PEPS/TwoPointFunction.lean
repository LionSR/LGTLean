/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner

/-!
# The two-point function and the covariance matrix

Zohar and Cirac describe a Gaussian state of fermions by the covariance matrix
`ℛ_{ab} = (i/2) ⟨[ψ_a, ψ†_b]⟩`, `a` and `b` standing for a vertex and a component, and evaluate the
mesons `ψ†_a (∏ U)_{ab} ψ_b` through the two-point function `⟨ψ†_a ψ_b⟩`.

**Local fix (sign and constant of the two-point function):** the source prints
`⟨ψ†_a ψ_b⟩ = -i ℛ_{ba}`. The canonical anticommutation relations give
`⟨ψ†_a ψ_b⟩ = i ℛ_{ba} + ½ δ_{ab}`, in every state, Gaussian or not. The printed identity holds in a
normalized state exactly when `⟨ψ†_a ψ_b⟩ = ¼ δ_{ab}`; for a meson between two different vertices
the printed value is minus the true one. See `docs/paper-gaps/zc17_two_point_sign.tex`.

Source: arXiv:1710.11013 (`MC.tex`), line 107 (the covariance matrix) and lines 536–549 (the
two-point function and the estimator of the mesons).

## Main definitions

* `LGT.TwoPointFunction.covariance` — `ℛ_{ab} = (i/2) ⟨m, [ψ_a, ψ†_b] m⟩`, not divided by `⟨m, m⟩`.

## Main results

* `LGT.TwoPointFunction.inner_cdag_mul_c` — the corrected identity.
* `LGT.TwoPointFunction.inner_cdag_mul_c_eq_printed_iff` — when the printed identity holds.
* `LGT.TwoPointFunction.exists_inner_cdag_mul_c_ne_printed` — for two distinct modes the printed
  identity fails in the one-particle state `(ψ†_a + ψ†_b) |Ω⟩`.
-/

open ManyBody Complex

noncomputable section

namespace LGT

namespace TwoPointFunction

open FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The covariance matrix `ℛ_{ab} = (i/2) ⟨m, [ψ_a, ψ†_b] m⟩` of a state, not divided by `⟨m, m⟩`.
Source: arXiv:1710.11013, line 107. -/
def covariance (m : Fock n) (a b : n) : ℂ :=
  I / 2 * basisInner (basis n) m ((c a * cdag b - cdag b * c a) m)

/-- **`⟨ψ†_a ψ_b⟩ = i ℛ_{ba} + ½ δ_{ab}`** in every state. Source, corrected: arXiv:1710.11013,
lines 536–540. -/
theorem inner_cdag_mul_c (m : Fock n) (a b : n) :
    basisInner (basis n) m (cdag a (c b m)) =
      I * covariance m b a + (if a = b then 1 / 2 else 0) * basisInner (basis n) m m := by
  have h := congrArg (basisInner (basis n) m) (LinearMap.congr_fun (two_smul_cdag_mul_c a b) m)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, map_smul, map_sub,
    smul_eq_mul] at h
  simp only [covariance, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  have hI : I * I = -1 := I_mul_I
  split_ifs at h ⊢ with hab
  · rw [Module.End.one_apply] at h
    linear_combination (1 / 2) * h - (1 / 2) * (basisInner (basis n) m (c b (cdag a m)) -
      basisInner (basis n) m (cdag a (c b m))) * hI
  · rw [LinearMap.zero_apply, map_zero] at h
    linear_combination (1 / 2) * h - (1 / 2) * (basisInner (basis n) m (c b (cdag a m)) -
      basisInner (basis n) m (cdag a (c b m))) * hI

/-- **The printed identity `⟨ψ†_a ψ_b⟩ = -i ℛ_{ba}` holds exactly when
`⟨ψ†_a ψ_b⟩ = ¼ δ_{ab} ⟨1⟩`**; for two distinct modes, exactly when the two-point function vanishes.
-/
theorem inner_cdag_mul_c_eq_printed_iff (m : Fock n) (a b : n) :
    basisInner (basis n) m (cdag a (c b m)) = -I * covariance m b a ↔
      basisInner (basis n) m (cdag a (c b m)) =
        (if a = b then 1 / 4 else 0) * basisInner (basis n) m m := by
  have h := inner_cdag_mul_c m a b
  split_ifs at h ⊢
  · constructor <;> intro h'
    · linear_combination (1 / 2) * h + (1 / 2) * h'
    · linear_combination 2 * h' - h
  · constructor <;> intro h'
    · linear_combination (1 / 2) * h + (1 / 2) * h'
    · linear_combination 2 * h' - h

/-- **The printed identity fails**: in the one-particle state `(ψ†_a + ψ†_b) |Ω⟩`, `a ≠ b`,
`⟨ψ†_a ψ_b⟩ = 1` and `-i ℛ_{ba} = -1`. Source, refuted: arXiv:1710.11013, lines 536–540. -/
theorem exists_inner_cdag_mul_c_ne_printed {a b : n} (hab : a ≠ b) :
    ∃ m : Fock n, basisInner (basis n) m (cdag a (c b m)) = 1 ∧ -I * covariance m b a = -1 := by
  have h1 : basisInner (basis n) (cdag a 1 + cdag b 1) (cdag a (c b (cdag a 1 + cdag b 1))) =
      1 := by
    simp [c_cdag_apply, hab.symm, inner_cdag]
  refine ⟨cdag a 1 + cdag b 1, h1, ?_⟩
  have h := inner_cdag_mul_c (cdag a 1 + cdag b 1) a b
  rw [h1, ite_eq_right hab] at h
  linear_combination h

end TwoPointFunction

end LGT

end
