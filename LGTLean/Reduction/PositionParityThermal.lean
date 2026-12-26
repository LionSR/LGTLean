/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThermalFamily
import LGTLean.Reduction.PositionParityGap

/-!
# The Gibbs state of a system with an auxiliary `ℤ₂` field

Let `J` be the isometry into the system with an auxiliary `ℤ₂` field on the edges of a graph of
positions (`LGT.PositionParity.lift`), and `W` the sign of the edges (`LGT.PositionParity.dress`).
The operator `W J` (`LGT.PositionParity.encode`) maps a Gibbs state of `u + T` on a subspace `K` to
the Gibbs state of `u' + T'` on the states without strings, if `T' W J = W J T` and `u'` is `u` for
every value of the field (`LGT.PositionParity.isThermalFamily_encode`): the image of an orthonormal
basis of eigenvectors of `K` is one of the states without strings.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.YangMills.MatterSites
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PositionParity

variable {S α P F : Type*} [Fintype F] [DecidableEq F] [LinearOrder P] [Fintype P]
  {Γ : Lattice P F} {w : P → (S → α) → ℂ} {o : α}

/-- **The operator `W J`** into the system with an auxiliary field. -/
def encode (Γ : Lattice P F) (w : P → (S → α) → ℂ) (o : α) :
    ConfigL2 S α →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool) :=
  dress Γ ∘L lift Γ w o

theorem encode_apply (ψ : ConfigL2 S α) : encode Γ w o ψ = dress Γ (lift Γ w o ψ) := rfl

/-- **`W J` is an isometry on the sector.** -/
theorem inner_encode {ψ : ConfigL2 S α} (hψ : ψ ∈ sector Γ w) (φ : ConfigL2 S α) :
    ⟪encode Γ w o ψ, encode Γ w o φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [encode_apply, encode_apply, inner_dress, inner_lift hψ]

theorem norm_encode {ψ : ConfigL2 S α} (hψ : ψ ∈ sector Γ w) : ‖encode Γ w o ψ‖ = ‖ψ‖ := by
  have h4 := inner_encode (o := o) hψ ψ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h4
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h4)

/-- The functions of the states of the sites after the encoding. -/
theorem encode_diag {d : (S → α) → ℝ} {d' : (S ⊕ F → α × Bool) → ℝ}
    (hd : ∀ ε k, d' (addEdges o ε k) = d k) {ψ η : ConfigL2 S α} (h : ∀ k, η k = d k * ψ k)
    (K : S ⊕ F → α × Bool) : encode Γ w o η K = d' K * encode Γ w o ψ K := by
  rw [encode_apply, encode_apply, dress_apply, dress_apply, lift_diag hd h]
  ring

variable {I Q N : Type*} {plaq : Q → Σ x : P, Γ.Path x x} {U : I → ConfigL2 S α →L[ℂ] ConfigL2 S α}
  {U' : I → ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool)}

/-- **The encoded Gibbs state is a Gibbs state**, `u' + T'` with `T' W J = W J T`. -/
theorem isThermalFamily_encode_family {u : (S → α) → ℝ}
    {u' : (S ⊕ F → α × Bool) → ℝ} (hu : ∀ ε k, u' (addEdges o ε k) = u k)
    {T : ConfigL2 S α →L[ℂ] ConfigL2 S α}
    {T' : ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool)}
    (hT : ∀ ψ, T' (encode Γ w o ψ) = encode Γ w o (T ψ)) {β z : ℝ} {ψ : N → ConfigL2 S α}
    {lam p : N → ℝ} (h : IsThermalFamily u T β ψ lam p z) (hsec : ∀ k, ψ k ∈ sector Γ w) :
    IsThermalFamily u' T' β (fun k ↦ encode Γ w o (ψ k)) lam p z := by
  classical
  refine { orthonormal := ?_, eigen := fun k K ↦ ?_, pos := h.pos, weight_eq := h.weight_eq,
           hasSum := h.hasSum }
  · rw [orthonormal_iff_ite]
    intro i j
    rw [inner_encode (hsec i)]
    exact orthonormal_iff_ite.1 h.orthonormal i j
  · have h1 := encode_diag (Γ := Γ) (w := w) hu (ψ := ψ k) (η := (lam k : ℂ) • ψ k - T (ψ k))
      (fun j ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        linear_combination -h.eigen k j) K
    rw [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul] at h1
    rw [hT, ← h1]
    ring

/-- **The Gibbs state of the system with an auxiliary field.** Let `ψ_k` be an orthonormal basis of
eigenvectors of `u + T` for the functions that the `U_i` fix, all in the sector, with the Gibbs
weights. Then the `W J ψ_k` are such a basis for `u' + T'` and the states without strings, with the
same eigenvalues and weights. -/
theorem isThermalFamily_encode (hfill : IsFilledBy Γ plaq)
    (hU : ∀ i ψ, U' i (lift Γ w o ψ) = lift Γ w o (U i ψ))
    (hs : ∀ i, ShiftsParity Γ w (fun _ ↦ false) (U i)) {u : (S → α) → ℝ}
    {u' : (S ⊕ F → α × Bool) → ℝ} (hu : ∀ ε k, u' (addEdges o ε k) = u k)
    {T : ConfigL2 S α →L[ℂ] ConfigL2 S α}
    {T' : ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool)}
    (hT : ∀ ψ, T' (encode Γ w o ψ) = encode Γ w o (T ψ)) {β z : ℝ} {ψ : N → ConfigL2 S α}
    {lam p : N → ℝ} (h : IsThermalFamily u T β ψ lam p z) (hsec : ∀ k, ψ k ∈ sector Γ w)
    (hψ : ∀ k i, U i (ψ k) = ψ k)
    (hcomp : ∀ x, (∀ i, U i x = x) → HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) :
    IsThermalFamily u' T' β (fun k ↦ encode Γ w o (ψ k)) lam p z ∧
      (∀ k, encode Γ w o (ψ k) ∈ dressedSubspace Γ w o plaq U') ∧
      ∀ x ∈ dressedSubspace Γ w o plaq U',
        HasSum (fun k ↦ ‖⟪encode Γ w o (ψ k), x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  classical
  refine ⟨isThermalFamily_encode_family hu hT h hsec, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · change dress Γ (dress Γ (lift Γ w o (ψ k))) ∈ liftedSubspace Γ w o plaq U'
    rw [dress_dress]
    exact lift_mem_liftedSubspace hU (hψ k)
  · have h2 := colift_of_mem_liftedSubspace hfill hU hs (show dress Γ x ∈ _ from hx)
    set y := colift Γ w o (dress Γ x) with hy
    have h3 : encode Γ w o y = x := by rw [encode_apply, h2.2, dress_dress]
    have h4 := hcomp y h2.1
    rw [← norm_encode (o := o) (colift_mem (o := o) (dress Γ x)), ← hy, h3] at h4
    refine h4.congr_fun fun k ↦ ?_
    rw [← inner_encode (o := o) (hsec k), h3]

end PositionParity

end LGT

end
