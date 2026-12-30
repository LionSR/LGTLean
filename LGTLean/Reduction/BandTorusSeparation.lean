/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandSeparation
import LGTLean.Reduction.BlochIsolation

/-!
# Variational separation on the torus

An involution may permute the internal indices of an isolated band. The
first momentum and the variance in a signed basis then give two different
energy bounds, one above the span of the vacuum and the chosen state at
rest and one in the opposite symmetry sector orthogonal to the vacuum.
Both are capped at the threshold for the complement of the band.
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
