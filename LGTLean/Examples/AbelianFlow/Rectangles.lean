/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.CodeDistance
import LGTLean.Examples.AbelianFlow.DepthScaling
import LGTLean.Examples.AbelianFlow.ThinRecovery
import LGTLean.Net.SpectralFlow.WindowBasis

/-!
# Codes from spectral windows in a rectangle of couplings

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. The Hamiltonian is `twoFieldMatrix G L a b J h = a ∑ e, (1 - P_e) + b ∑ v, (1 - Q_v) + J ∑
v, (1 - R_v) + h ∑ e, (1 - S_e)`. Here `P_e` averages over the group element on the link `e`, `Q_v`
projects onto trivial flux through the plaquette at `v`, `R_v` averages over the gauge
transformations at the vertex `v`, and `S_e` projects onto `g e = 1`.

`HasFieldWindow G L a b J h δ g` says that `|G| ^ 2` eigenvalues of this matrix, counted with
multiplicity, lie within `δ` of some number `e`, and all others are at least `e + g`. If this holds
for all `0 < a ≤ a₀`, then it also holds for `a = 0` with the same constants, by continuity of the
eigenvalues.

Suppose that it holds for all `a ∈ [0, a₀]` and `h ∈ [0, h₀]`, with `0 ≤ 8 δ ≤ g`, `g > 0`, and that
`G` is nontrivial. Then for every point of the rectangle and every orthonormal family of `|G| ^ 2`
low eigenfunctions at this point, the span `W` satisfies `HasDressedCode W a b J h g M` with
`M = a₀ + |b| + |J| + h₀`. This property consists of the bound `|a| + |b| + |J| + |h| ≤ M` and

* the gap along the ray from `(0, b, J, 0)` to the given point, `HasRayGap w a b J h (g / 4)`: bands
  of `|G| ^ 2` levels in an interval `[e, e + g / 4]` with all others at least `e + g`;
* the estimates of `HasUniformCodeBounds W g M`: for every filter index `p ≥ 1`, near-scalarity of
  local operators on `W`, bounds on the overlap with short-range correlated states, and local
  decoders. The constants depend only on `p`, `g` and `M`.

## Main definitions

* `LGT.AbelianFields.HasFieldWindow`: the spectral hypothesis at one point.
* `LGT.AbelianFields.HasUniformCodeBounds`, `LGT.AbelianFields.HasDressedCode`: the conclusions.

## Main results

* `LGT.AbelianFields.HasFieldWindow.close_left`: the limit `a → 0`.
* `LGT.AbelianFields.HasRayGap.dressedCode`: the conclusion from a gap along one ray.
* `LGT.AbelianFields.dressedCode_of_rectangle`: the conclusion for a rectangle.
-/

open Filter Matrix ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {a b J h a₀ h₀ δ g M : ℝ}

/-- Estimates for a subspace `W` of the link space, for every filter index `p ≥ 1`, with constants
depending only on `p`, the spectral threshold `g > 0` and the bound `M ≥ 0` on the total size of the
couplings. -/
structure HasUniformCodeBounds (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (g M : ℝ) : Prop where
  /-- The spectral threshold is positive. -/
  gap_pos : 0 < g
  /-- The bound on the couplings is nonnegative. -/
  coupling_nonneg : 0 ≤ M
  /-- For every `p ≥ 1`, the estimates `HasCodeBounds` on local operators, strips and preparation,
  with the exponent `p / (p + 1)`. -/
  code : ∀ p : ℕ, 1 ≤ p → HasCodeBounds W (codePrefactor p (g / 4) M)
    (rate p (g / 4) 8 2 M / 2) (kernelExponent p)
  /-- For every `p ≥ 1`, the decoders `HasCutDecoder` on regions that contain a cross, with the
  exponent `p / (p + 1)`. -/
  decoder : ∀ p : ℕ, 1 ≤ p → HasCutDecoder W (decoderCost (g / 4) M)
    (rate p (g / 4) 8 2 M) (kernelExponent p)

variable [CommGroup G]

/-- The Hamiltonian `twoFieldMatrix G L a b J h` has `|G| ^ 2` eigenvalues within `δ` of some `e`,
counted with multiplicity, and all others are at least `e + g`. -/
def HasFieldWindow (G : Type*) [Fintype G] [DecidableEq G] [CommGroup G]
    (L : ℕ) [NeZero L] (a b J h δ g : ℝ) : Prop :=
  HasLowWindow (twoFieldMatrix_hermitian G L a b J h) (Fintype.card G ^ 2) δ g

/-- **The window at the end point `a = 0`.** If the window with the parameters `δ`, `g` exists for
all `0 < a ≤ a₀`, `a₀ > 0`, then it exists for all `0 ≤ a ≤ a₀`, with the same parameters. -/
theorem HasFieldWindow.close_left (ha₀ : 0 < a₀)
    (H : ∀ a ∈ Set.Ioc 0 a₀, HasFieldWindow G L a b J h δ g) :
    ∀ a ∈ Set.Icc 0 a₀, HasFieldWindow G L a b J h δ g := by
  intro a ha
  rcases ha.1.eq_or_lt with he | ha'
  · subst a
    have ht : Tendsto (fun u ↦ twoFieldMatrix G L u b J h) (𝓝[>] 0)
        (𝓝 (twoFieldMatrix G L 0 b J h)) := by
      refine Continuous.continuousWithinAt (f := fun u ↦ twoFieldMatrix G L u b J h) ?_
      unfold twoFieldMatrix
      fun_prop
    refine HasLowWindow.of_tendsto (fun u ↦ twoFieldMatrix_hermitian G L u b J h)
      (twoFieldMatrix_hermitian G L 0 b J h) ht (by positivity) ?_
    apply Eventually.frequently
    filter_upwards [Ioc_mem_nhdsGT ha₀] with u hu
    exact H u hu
  · exact H a ⟨ha', ha.2⟩

/-- Let `ψ` be an orthonormal low family of `twoFieldMatrix G L a b J h` with the parameters `δ`,
`g`, `0 ≤ 8 δ ≤ g`, and let the Hamiltonians with the couplings `(t a, b, J, t h)`, `0 < t < 1`,
have windows with these parameters. Then `HasRayGap ψ a b J h (g / 4)`. -/
theorem rayGap_of_windows {e : ℝ}
    {ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ}
    (hf : IsLowFamily (twoFieldMatrix G L a b J h) ψ e δ g)
    (hδ : 0 ≤ δ) (hsmall : 8 * δ ≤ g)
    (H : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasFieldWindow G L (t * a) b J (t * h) δ g) :
    HasRayGap (fun i ↦ WithLp.toLp 2 (ψ i)) a b J h (g / 4) := by
  have hw : 2 * δ ≤ g / 4 := by linarith
  have hg : 4 * (g / 4) ≤ g + δ := by linarith
  refine ⟨⟨_, hf.vacua (twoFieldMatrix_hermitian G L ..) hw hg⟩, fun t ht ↦ ?_⟩
  obtain ⟨e', ψ', hf'⟩ := HasLowWindow.exists_family (H t ht)
  exact ⟨_, _, hf'.vacua (twoFieldMatrix_hermitian G L ..) hw hg⟩

/-- Let `G` be nontrivial, `HasRayGap w a b J h (g / 4)`, `g > 0` and `|a| + |b| + |J| + |h| ≤ M`.
The span of the `w i` satisfies `HasUniformCodeBounds` with `g` and `M`. -/
theorem HasRayGap.uniformCodeBounds [Nontrivial G]
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}
    (H : HasRayGap w a b J h (g / 4)) (hg : 0 < g) (hM : |a| + |b| + |J| + |h| ≤ M) :
    HasUniformCodeBounds (Submodule.span ℂ (Set.range w)) g M :=
  ⟨hg, le_trans (by positivity) hM, fun _ hp ↦ H.codeBounds hp (by positivity) hM,
    fun _ hp ↦ H.cutDecoder hp (by positivity) hM⟩

/-- The estimates of `HasUniformCodeBounds W g M`, together with their origin: `W` is the span of a
band of `|G| ^ 2` states of `twoFieldMatrix G L a b J h` with a gap along the ray from
`(0, b, J, 0)`, and the couplings have total size at most `M`. -/
structure HasDressedCode (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (a b J h g M : ℝ) : Prop extends HasUniformCodeBounds W g M where
  /-- The bound on the couplings. -/
  strength : |a| + |b| + |J| + |h| ≤ M
  /-- The subspace is the span of a band with a gap along the ray, in the sense of `HasRayGap` with
  the width `g / 4`. -/
  path : ∃ w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G),
    HasRayGap w a b J h (g / 4) ∧ W = Submodule.span ℂ (Set.range w)

/-- Let `G` be nontrivial, `HasRayGap w a b J h (g / 4)`, `g > 0` and `|a| + |b| + |J| + |h| ≤ M`.
Then the span of the `w i` satisfies `HasDressedCode` with these parameters. -/
theorem HasRayGap.dressedCode [Nontrivial G]
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}
    (H : HasRayGap w a b J h (g / 4)) (hg : 0 < g) (hM : |a| + |b| + |J| + |h| ≤ M) :
    HasDressedCode (Submodule.span ℂ (Set.range w)) a b J h g M :=
  ⟨H.uniformCodeBounds hg hM, hM, w, H, rfl⟩

/-- **Codes at every point of a rectangle.** Let `G` be nontrivial, `g > 0` and `0 ≤ 8 δ ≤ g`, and
let all Hamiltonians with first field in `[0, a₀]` and second field in `[0, h₀]` have windows with
the parameters `δ`, `g`. For `a ∈ [0, a₀]`, `h ∈ [0, h₀]` and every orthonormal low family `ψ` of
`twoFieldMatrix G L a b J h`, the span of `ψ` satisfies `HasDressedCode` with `g` and
`M = a₀ + |b| + |J| + h₀`. -/
theorem dressedCode_of_rectangle [Nontrivial G] {e : ℝ}
    {ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ}
    (hf : IsLowFamily (twoFieldMatrix G L a b J h) ψ e δ g)
    (hδ : 0 ≤ δ) (hsmall : 8 * δ ≤ g) (hg : 0 < g)
    (H : ∀ u ∈ Set.Icc 0 a₀, ∀ v ∈ Set.Icc 0 h₀, HasFieldWindow G L u b J v δ g)
    (ha : a ∈ Set.Icc 0 a₀) (hh : h ∈ Set.Icc 0 h₀) :
    HasDressedCode (Submodule.span ℂ (Set.range fun i ↦ WithLp.toLp 2 (ψ i)))
      a b J h g (a₀ + |b| + |J| + h₀) := by
  have h1 (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      HasFieldWindow G L (t * a) b J (t * h) δ g :=
    H _ ⟨mul_nonneg ht.1.le ha.1, (mul_le_of_le_one_left ha.1 ht.2.le).trans ha.2⟩
      _ ⟨mul_nonneg ht.1.le hh.1, (mul_le_of_le_one_left hh.1 ht.2.le).trans hh.2⟩
  refine (rayGap_of_windows hf hδ hsmall h1).dressedCode hg ?_
  rw [abs_of_nonneg ha.1, abs_of_nonneg hh.1]
  linarith [ha.2, hh.2]

end LGT.AbelianFields

end
