/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Observables
import LGTLean.Net.SpectralFlow.Distance

/-!
# Orthogonal states with the same restriction to a region

Let `V` be a finite set of sites with product basis `Config X`, let `W` be a subspace of the
Hilbert space and let `K` be a set of sites. For a vector `v` let `density v = |v⟩⟨v|`, and let
`retain X K` be the partial trace onto `K`.

Let `U` be a unitary supported on sites disjoint from `K`. Then `v` and `U v` have the same
partial trace onto `K`. Suppose that `W` contains orthogonal unit vectors `v` and `w` with
`U v = v` and `U w = -w`. The vectors

    x = (v + w) / ‖v + w‖,   U x = (v - w) / ‖v + w‖

are orthogonal unit vectors of `W` with the same partial trace onto `K`. So these two states
cannot be distinguished by any observation in `K`.

## Main definitions

* `ManyBody.Registers.density`: the matrix `|v⟩⟨v|`.

## Main results

* `ManyBody.Registers.retain_disjoint`: invariance of the partial trace.
* `ManyBody.Registers.collision`: the pair of orthogonal states.
-/

open Finset Matrix ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Registers

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {C K S : Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {U O : Matrix (Config X) (Config X) ℂ}
  {z : EuclideanSpace ℂ (ComplConfig X C)}

local notation "𝑴 " X:max => Matrix X X ℂ
local notation "𝒜" => RegionConfig X C
local notation "𝒯" => Config X
local notation "𝒆" => cutEquiv X C

/-- The matrix `|v⟩⟨v|`. The vector `v` is not required to be normalized. -/
def density {T : Type} (v : EuclideanSpace ℂ T) := vecMulVec v.ofLp (star v.ofLp)

/-- If the unitary `U` is supported on sites disjoint from `K`, then `|x⟩⟨x|` and `|U x⟩⟨U x|`
have the same partial trace onto `K`. -/
theorem retain_disjoint (hU : U ∈ unitaryGroup _ ℂ) (hs : U ∈ supportedOperators X S)
    (hd : Disjoint K S) (x : EuclideanSpace ℂ 𝒯) :
    retain X K (density x) = retain X K (density (toEuclideanLin U x)) := by
  have he : density (toEuclideanLin U x) = singleKrausMap U (density x) := by
    rw [singleKrausMap_apply, density, density, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
    rfl
  rw [he]
  apply Matrix.ext_iff_trace_mul_right.2
  intro A
  have h := commute_of_mem_supportedOperators_of_disjoint (place_mem_supportedOperators A) hs hd
  change _ = (read K U _ * A).trace
  rw [read_trace, retain_trace, pull, Matrix.mul_assoc Uᴴ, h.eq, ← Matrix.mul_assoc Uᴴ,
    show Uᴴ * U = 1 from hU.1, Matrix.one_mul]

/-- Let the unitary `U` be supported on sites disjoint from `K`, and let `v, w ∈ W` be orthogonal
unit vectors with `U v = v` and `U w = -w`. Then `W` contains two orthogonal unit vectors whose
states have the same partial trace onto `K`. -/
theorem collision (hU : U ∈ unitaryGroup _ ℂ) (hs : U ∈ supportedOperators X S)
    (hd : Disjoint K S)
    {v w : EuclideanSpace ℂ 𝒯} (hv : v ∈ W) (hw : w ∈ W)
    (vn : ‖v‖ = 1) (wn : ‖w‖ = 1) (ho : ⟪v, w⟫_ℂ = 0)
    (ev : toEuclideanLin U v = v) (ew : toEuclideanLin U w = -w) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ ∃ y ∈ W, ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧
      retain X K (density x) = retain X K (density y) := by
  let a : ℂ := (‖v + w‖ : ℂ)⁻¹
  let x := a • (v + w)
  have hn : v + w ≠ 0 := by
    intro h
    have he := norm_add_sq (𝕜 := ℂ) v w
    norm_num [h, vn, wn, ho] at he
  have he : toEuclideanLin U x = a • (v - w) := by simp [x, ev, ew, sub_eq_add_neg]
  have hx : ‖x‖ = 1 := by
    unfold x
    rw [norm_smul]
    simp [a, hn]
  refine ⟨x, W.smul_mem _ (W.add_mem hv hw), hx, toEuclideanLin U x,
    by rw [he]; exact W.smul_mem _ (W.sub_mem hv hw),
    (norm_toEuclideanLin_of_unitary hU x).trans hx, ?_, retain_disjoint hU hs hd _⟩
  have ho' : ⟪w, v⟫_ℂ = 0 := by rw [← inner_conj_symm, ho, map_zero]
  rw [he]
  simp [x, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
    inner_self_eq_norm_sq_to_K, ho, ho', vn, wn]

end ManyBody.Registers

end
