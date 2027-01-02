/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandSeparation
import LGTLean.Reduction.BlochIsolation

/-!
# Energy bounds above a band on the torus with a symmetry of the internal indices

Let `H = d + T` on `ℓ²(X)`, with `d` the multiplication by a real function, possibly unbounded, and
`T` bounded and self-adjoint. `IsIsolatedBand F d T Ψ E Φ t γ` (`LGTLean/Reduction/SilentBand.lean`)
says that `Ψ 0, …, Ψ m` are orthonormal eigenvectors of `H` in the subspace `F` with the eigenvalues
`E k`, that `H ≥ γ` on the vectors of `F` orthogonal to all of them, and that `Φ` is another
orthonormal basis of the span of `Ψ 1, …, Ψ m` (the band), in which `H` has the matrix `t`.

Here `Φ` is indexed by `(ℤ/L)^D × Q`, `t` is translation invariant, and a symmetry `U` of `H`
permutes the internal indices by an involution `ρ`. Let `a ∈ {1, -1}` and `s : Q → {1, -1}` satisfy
`s i * a = s (ρ i)`, and let `φ` be a normalized multiple of `∑_{x,i} s i • Φ (x, i)` with the
energy `e`. Suppose that `δ ≥ 0` and that at every torus momentum `k` the form of the Bloch matrix
in the signed basis is at least `(e + δ momentumWeight k) ‖v‖² + δ ∑_{i,j} |v_i - v_j|²`, where
`momentumWeight k = ∑_μ (1 - cos k_μ)`. Then the energy is at least

* `min γ (e + δ (1 - cos (2π/L)))` on the vectors of `F` orthogonal to `Ψ 0` and `φ`;
* `min γ (e + 2 |Q| δ)` on the vectors `w` of `F` orthogonal to `Ψ 0` with `U w = -a w`.

The first bound comes from the least nonzero momentum, the second from the variance term, as the
signed sum of the components of an eigenvector vanishes in the opposite sector.

## Main results

* `LGT.PatternGap.IsIsolatedBand.torus_separation`.
-/

open Matrix
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.PatternGap

variable {X Q : Type*} [Fintype Q] {m : ℕ} {F : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ}
  {T U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ψ : Fin (m + 1) → ℓ²(X, ℂ)}
  {E : Fin (m + 1) → ℝ} {γ : ℝ} {L D : ℕ} [NeZero L]
  {Φ : (Fin D → ZMod L) × Q → ℓ²(X, ℂ)}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}

/-- **Energy bounds above the state at rest.** If the Bloch matrices in the signed basis satisfy
`HasRayleighBounds` with the lower constants `e + δ * momentumWeight k` and `δ`, then `H` is at
least `min γ (e + δ * firstMomentumWeight L)` on the vectors of `F` orthogonal to `Ψ 0` and `φ`, and
at least `min γ (e + 2 |Q| δ)` on the vectors orthogonal to `Ψ 0` on which the symmetry `U` is `-a`.
Here `φ` is a normalized multiple of the signed sum of the basis `Φ`, with the energy `e`. -/
theorem IsIsolatedBand.torus_separation (h : IsIsolatedBand F d T Ψ E Φ t γ)
    (hT : IsSelfAdjoint T) (hU : IsEnergySymmetry d T F U)
    (hshift : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q'))
    (ρ : Equiv.Perm Q) (hρ : Function.Involutive ρ) (hΦ : ∀ x i, U (Φ (x, i)) = Φ (x, ρ i))
    {s : Q → ℝ} (hs : ∀ i, s i * s i = 1) {a : ℝ} (ha : a * a = 1)
    (hsa : ∀ i, s i * a = s (ρ i))
    {δ e : ℝ} (hδ : 0 ≤ δ) {u : (Fin D → ℝ) → ℝ}
    (hform : ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
      HasRayleighBounds (signedMatrix s (blochMatrix t fun μ ↦ k μ))
        (e + δ * momentumWeight k) (u k) δ)
    {z : ℂ} (hz : z ≠ 0) {φ : ℓ²(X, ℂ)}
    (hφ : φ = z • restVector Φ (fun i ↦ (s i : ℂ))) (hn : ‖φ‖ = 1)
    (he : ∀ x, (d x : ℂ) * φ x + T φ x = e * φ x) :
    HasExcitationSeparation F d T U (Ψ 0) φ a (min γ (e + δ * firstMomentumWeight L))
      (min γ (e + 2 * Fintype.card Q * δ)) := by
  have hm : φ ∈ Submodule.span ℂ (Set.range Φ) := by
    rw [hφ]
    exact Submodule.smul_mem _ z (restVector_mem_span _ _)
  have hc {v : ℓ²(X, ℂ)} {e' : ℝ} := bloch_eigenvalue_separation (w := v) (e' := e')
    hT h.frame_orthonormal h.hopping h.isHermitian hshift hs hδ hform
  constructor
  · intro w hw h₀ ho y hy
    refine h.le_inner_of_orthogonal_pair hT hm hn he (fun v hv hv' e' he' ho' ↦ ?_) hw h₀ ho hy
    rw [hφ, inner_smul_left] at ho'
    exact (hc hv hv' he').1 ((mul_eq_zero.mp ho').resolve_left ((map_ne_zero _).2 hz))
  intro w hw h₀ hu y hy
  refine h.le_inner_of_opposite hT hU (fun i ↦ (i.1, ρ i.2))
    (fun ⟨x, i⟩ ↦ Prod.ext rfl (hρ i)) (fun ⟨x, i⟩ ↦ hΦ x i) ha
    (fun v hv hv' e' he' hop ↦ ?_) hw h₀ hu hy
  exact (hc hv hv' he').2 (sum_blochComponent_eq_zero hU.inner ρ hΦ hsa hop)

end LGT.PatternGap
