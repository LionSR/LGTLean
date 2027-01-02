/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.TorusTranslations
import LGTLean.Reduction.BandCoordinates
import LGTLean.Reduction.GramEquation

/-!
# States of the torus in two Hilbert spaces, and the limit of their correlations

On the torus `(ℤ/L)^D` with a pure gauge theory there are two descriptions of a state: a
square-summable function of the labels of the links (`ConfigL2`, with labels in `κ`), and a
square-summable function of the labels of the links and of a trivial one-dimensional matter space
at every vertex. The second one is the description used for the local observables. The isometry
`linkEquiv o` identifies them. The vacuum `Ω` of the second description corresponds to `z Ψ_0`,
where `Ψ_0` is the ground state among the orthonormal eigenvectors `Ψ_0, …, Ψ_m` of the first and
`z` is a phase, and `liftTorusVector o z` is the inverse isometry multiplied by `z`.

This file transfers orthonormal bases, norms and scalar products by this isometry. The *band* is
the span `bandSpan Ψ` of the excited eigenvectors `Ψ_1, …, Ψ_m`. It then shows that, if vectors on
tori of growing period converge locally (`TendstoLocally`) and their correlations decay
exponentially, uniformly in the torus, then the correlations converge to those of the limit
vectors.

## Main definitions

* `LGT.YangMills.torusCorrelation`: the scalar products `⟨v(0, r), w(x, q)⟩` on a torus.

## Main results

* `LGT.YangMills.exists_torusVector_basis`: the isometry transfers an orthonormal basis of the
  band.
* `LGT.YangMills.isKernelLimit_of_torus`: convergence of the correlations.
-/

open Filter ManyBody MeasureTheory Topology
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

variable {D L m : ℕ} {κ Q : Type*} {o : κ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}

/-- If an orthonormal family `Φ` of functions of the links spans the band of `Ψ`, then there is an
orthonormal family indexed in the same way that spans the band of the vectors corresponding to `Ψ`
under the isometry `linkEquiv o`. -/
theorem exists_torusVector_basis (o : κ)
    {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hΦ : Orthonormal ℂ Φ)
    (he : Submodule.span ℂ (Set.range Φ) = bandSpan Ψ) :
    ∃ f : (Fin D → ZMod L) × Q →
      ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ),
      Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) =
        bandSpan (fun j ↦ (linkEquiv o (Fin D → ZMod L) _).symm (Ψ j)) := by
  let U := (linkEquiv o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)).symm
  refine ⟨U ∘ Φ, hΦ.comp_linearIsometryEquiv U, ?_⟩
  have h := congrArg (Submodule.map U.toLinearEquiv.toLinearMap) he
  rw [bandSpan, Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp] at h
  exact h

/-- Let the vacuum `Ω` correspond to `z Ψ_0`, with `Ψ` orthonormal. For every vector `x`, the
difference between `x` and the centered vector `x - ⟨Ω, x⟩ Ω` is orthogonal to the band, that is,
to the vectors corresponding to `Ψ_1, …, Ψ_m`. -/
theorem sub_centeredVector_mem (hΨ : Orthonormal ℂ Ψ)
    {Ω : ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ)} {z : ℂ}
    (hΩ : linkFunctions o (Fin D → ZMod L) _ Ω = z • Ψ 0)
    (x : ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ)) :
    x - centeredVector Ω x ∈
      (bandSpan fun j ↦ (linkEquiv o (Fin D → ZMod L) _).symm (Ψ j))ᗮ := by
  rw [centeredVector, sub_sub_cancel]
  refine Submodule.smul_mem _ _ ((Submodule.mem_orthogonal _ _).2 fun y hy ↦ ?_)
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
  rw [sum_inner]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_smul_left, ← (linkFunctions o (Fin D → ZMod L) _).inner_map_map,
    linkFunctions_symm, hΩ, inner_smul_right, hΨ.2 (Fin.succ_ne_zero j), mul_zero, mul_zero]

/-- For `|z| = 1`, the lift `w ↦ z • linkEquiv⁻¹ w` preserves the norms of linear combinations:
`‖∑ r_p lift(w_p)‖ = ‖∑ r_p w_p‖`. -/
theorem norm_sum_liftTorusVector [NeZero L] [Fintype Q] (o : κ) {z : ℂ} (hz : ‖z‖ = 1)
    (w : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (r : (Fin D → ZMod L) × Q → ℂ) :
    ‖∑ p, r p • liftTorusVector o z (w p)‖ = ‖∑ p, r p • w p‖ := by
  rw [← (linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)).norm_map]
  have he : ∑ p, r p • (z • w p) = z • ∑ p, r p • w p := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  simp only [map_sum, map_smul, linkFunctions_liftTorusVector, he, norm_smul, hz, one_mul]

/-- For `|z| = 1`, the lift `w ↦ z • linkEquiv⁻¹ w` preserves scalar products. -/
theorem inner_liftTorusVector (o : κ) {z : ℂ} (hz : ‖z‖ = 1)
    (v w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :
    ⟪liftTorusVector o z v, liftTorusVector o z w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [liftTorusVector, liftTorusVector, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', hz, LinearIsometryEquiv.inner_map_map]
  simp

/-- The correlation `⟨v(0, r), w(x, q)⟩` of two families of vectors on the torus of period `L`, as
a function of the displacement `x ∈ ℤ^D`, reduced modulo `L`, and of the indices `r`, `q`. -/
def torusCorrelation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v w : (Fin D → ZMod L) × Q → H) (r q : Q) (x : Fin D → ℤ) : ℂ :=
  ⟪v (torusPoint L 0, r), w (torusPoint L x, q)⟫_ℂ

/-- **Convergence of the correlations of the tori.** Let `g_i` and `w_i` be families of vectors on
the tori of period `P_i` whose lifts, with phases `z_i`, converge locally to `p` and `y`. If
`‖X Ω_i‖ → ‖X Ω‖` for the local operators `X`, and if
`|⟨g_i(0, r), w_i(x, q)⟩| ≤ C exp(-max_j |x_j| / 8)`, with `C` independent of `i` and `x` the
shortest representative, then the correlations of `g_i` and `w_i` converge to those of `p` and `y`
in the sense of `IsKernelLimit`. -/
theorem isKernelLimit_of_torus {I : Type*} {l : Filter I} [l.NeBot] {P : I → ℕ}
    [∀ i, NeZero (P i)] {z : I → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    {v : ∀ i, 𝒜 →ₗ[ℂ] ℓ²(((Fin D → ZMod (P i)) → Unit) × ((Fin D → ZMod (P i)) × Fin D → κ), ℂ)}
    {u : 𝒜 →ₗ[ℂ] H} (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖))
    {g w : ∀ i, (Fin D → ZMod (P i)) × Q → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) κ}
    {p y : (Fin D → ℤ) × Q → H}
    (hp : ∀ k, TendstoLocally l v u
      (fun i ↦ liftTorusVector o (z i) (g i (plaquettePosition (P i) k))) (p k))
    (hy : ∀ k, TendstoLocally l v u
      (fun i ↦ liftTorusVector o (z i) (w i (plaquettePosition (P i) k))) (y k))
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i r q (x : Fin D → ZMod (P i)),
      ‖torusCorrelation (g i) (w i) r q (minRep x)‖ ≤
        C * Real.exp (-(1 / 8 * intNorm (minRep x)))) :
    IsKernelLimit l P (fun i ↦ torusCorrelation (g i) (w i)) (bandCorrelation p y) := by
  refine ⟨⟨C, hC, hd⟩, fun r q x ↦ ?_⟩
  exact ((hp (0, r)).tendsto_inner hu (hy (x, q))).congr fun i ↦ inner_liftTorusVector o (hz i) _ _

end LGT.YangMills

end
