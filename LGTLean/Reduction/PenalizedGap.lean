/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.TrialGroundState

/-!
# Sectors and the gap of a matrix

Let `H` be a Hermitian matrix on the functions on a finite set `X` that does not connect the points
with a property `Q` with the others, as a gauge-invariant Hamiltonian does not connect the
configurations that obey Gauss' law with those that do not.

* If `H` has a unique ground state and this ground state does not vanish at a point of a sector, it
  belongs to that sector (`LGT.eq_of_groundSpace_eq_span`).
* If the ground state energy of `H` is attained in the sector `Q`, with a gap `Δ` among the states
  of this sector, then `H` plus a diagonal term that is zero on `Q` and at least `Δ` elsewhere has
  the same ground state, unique among all states, with the gap `Δ`
  (`LGT.isGapped_add_penalty`). A gap among the gauge-invariant states is so a gap of a Hamiltonian
  on all states: the additional term is a sum over the vertices of projections to the violation of
  Gauss' law, which is as local as Gauss' law.

The statements are elementary linear algebra and mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix ManyBody
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace LGT

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Matrix X X ℂ} {E₀ Δ : ℝ}
  {Ω : EuclideanSpace ℂ X}

/-- **A gap from the variational principle**: an eigenvector with the eigenvalue `E₀` such that the
energy of every orthogonal vector is at least `E₀ + Δ` is the unique ground state, with the gap
`Δ`. -/
theorem isGapped_of_eigenvector (hH : H.IsHermitian) (hΔ : 0 < Δ) (hΩ : ‖Ω‖ = 1)
    (h1 : toEuclideanLin H Ω = (E₀ : ℂ) • Ω)
    (h2 : ∀ v : EuclideanSpace ℂ X, ⟪Ω, v⟫_ℂ = 0 →
      (E₀ + Δ) * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin H v⟫_ℂ).re) :
    IsGapped H E₀ Δ ∧ groundSpace H E₀ = Submodule.span ℂ {Ω} := by
  obtain ⟨E, Φ, -, hΦ, hgap, hspan, hdist⟩ := exists_isGapped_of_trial_state hH hΔ hΩ
    (by rw [h1, sub_self, norm_zero]) h2
  rw [mul_zero, zero_div] at hdist
  obtain rfl : Ω = Φ := sub_eq_zero.1 (norm_le_zero_iff.1 hdist)
  have h3 : toEuclideanLin H Ω = (E : ℂ) • Ω :=
    mem_groundSpace_iff.1 (hspan ▸ Submodule.mem_span_singleton_self Ω)
  have h4 : E₀ = E := by
    have h5 : ((E₀ : ℂ) - E) • Ω = 0 := by rw [sub_smul, ← h1, ← h3, sub_self]
    have h6 : Ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hΩ]; exact one_ne_zero)
    exact_mod_cast sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right h6)
  subst h4
  rw [sub_zero] at hgap
  exact ⟨hgap, hspan⟩

omit [DecidableEq X] in
/-- A matrix that does not connect `Q` with its complement, applied to a vector that vanishes on one
of the two. -/
theorem mulVec_apply_eq_zero {Q : X → Prop} (hQ : ∀ x y, H x y ≠ 0 → (Q x ↔ Q y))
    {v : X → ℂ} {x : X} (hv : ∀ y, (Q x ↔ Q y) → v y = 0) : (H *ᵥ v) x = 0 :=
  sum_eq_zero fun y _ ↦ by
    by_cases h : H x y = 0
    · exact (congrArg (· * v y) h).trans (zero_mul _)
    · exact (congrArg (H x y * ·) (hv y (hQ x y h))).trans (mul_zero _)

/-- **The sector of a unique ground state.** Let `H` connect only points with the same value of `χ`,
and let its ground space be spanned by `Ω` with `Ω x₀ ≠ 0`. Then `Ω` vanishes unless `χ` has the
value `χ x₀`. -/
theorem eq_of_groundSpace_eq_span {Y : Type*} {χ : X → Y} (hχ : ∀ x y, H x y ≠ 0 → χ x = χ y)
    (hspan : groundSpace H E₀ = Submodule.span ℂ {Ω}) {x₀ : X} (hx₀ : Ω x₀ ≠ 0) {x : X}
    (hx : Ω x ≠ 0) : χ x = χ x₀ := by
  classical
  let v : EuclideanSpace ℂ X := WithLp.toLp 2 fun x ↦ if χ x = χ x₀ then Ω x else 0
  have h1 : H *ᵥ WithLp.ofLp Ω = (E₀ : ℂ) • WithLp.ofLp Ω :=
    mem_groundSpace_iff_mulVec.1 (hspan ▸ Submodule.mem_span_singleton_self Ω)
  have h2 (x y) (h : H x y ≠ 0) : (χ x = χ x₀ ↔ χ y = χ x₀) := by rw [hχ x y h]
  have hv : v ∈ groundSpace H E₀ := by
    refine mem_groundSpace_iff_mulVec.2 (funext fun x ↦ ?_)
    by_cases h : χ x = χ x₀
    · have h3 : (H *ᵥ (WithLp.ofLp Ω - WithLp.ofLp v)) x = 0 :=
        mulVec_apply_eq_zero h2 fun y hy ↦ by
          change Ω y - (if χ y = χ x₀ then Ω y else 0) = 0
          rw [ite_eq_left (hy.1 h), sub_self]
      rw [mulVec_sub, Pi.sub_apply, sub_eq_zero, h1] at h3
      rw [← h3]
      change (E₀ : ℂ) * Ω x = E₀ * (if χ x = χ x₀ then Ω x else 0)
      rw [ite_eq_left h]
    · rw [mulVec_apply_eq_zero h2 fun y hy ↦ ite_eq_right fun h3 ↦ h (hy.2 h3)]
      change 0 = (E₀ : ℂ) * (if χ x = χ x₀ then Ω x else 0)
      rw [ite_eq_right h, mul_zero]
  rw [hspan, Submodule.mem_span_singleton] at hv
  obtain ⟨c, hc⟩ := hv
  have h3 (x) : c * Ω x = if χ x = χ x₀ then Ω x else 0 :=
    congrArg (fun u : EuclideanSpace ℂ X ↦ u x) hc
  have hc1 : c = 1 := mul_right_cancel₀ hx₀ (by rw [h3, ite_eq_left rfl, one_mul])
  by_contra h
  exact hx (by have := h3 x; rwa [hc1, one_mul, ite_eq_right h] at this)

/-- **A penalty for leaving a sector.** Let `H` not connect the points with the property `Q` with
the others, let its energy be at least `E₀`, and let `Ω`, with support in `Q`, be an eigenvector
with the eigenvalue `E₀` such that the energy of the orthogonal vectors with support in `Q` is at
least `E₀ + Δ`. Add to `H` a diagonal term `f` that vanishes on `Q` and is at least `Δ` elsewhere.
Then `Ω` is the unique ground state among all vectors, with the gap `Δ`. -/
theorem isGapped_add_penalty (hH : H.IsHermitian) (hΔ : 0 < Δ) {Q : X → Prop}
    (hQ : ∀ x y, H x y ≠ 0 → (Q x ↔ Q y)) {f : X → ℝ} (hf0 : ∀ x, Q x → f x = 0)
    (hf : ∀ x, ¬Q x → Δ ≤ f x)
    (hE : ∀ v : EuclideanSpace ℂ X, E₀ * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin H v⟫_ℂ).re)
    (hΩ : ‖Ω‖ = 1) (hΩQ : ∀ x, Ω x ≠ 0 → Q x) (h1 : toEuclideanLin H Ω = (E₀ : ℂ) • Ω)
    (h2 : ∀ v : EuclideanSpace ℂ X, (∀ x, v x ≠ 0 → Q x) → ⟪Ω, v⟫_ℂ = 0 →
      (E₀ + Δ) * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin H v⟫_ℂ).re) :
    IsGapped (H + diagonal fun x ↦ (f x : ℂ)) E₀ Δ ∧
      groundSpace (H + diagonal fun x ↦ (f x : ℂ)) E₀ = Submodule.span ℂ {Ω} := by
  classical
  have hdiag : (diagonal fun x ↦ (f x : ℂ)).IsHermitian :=
    isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _
  have happ (v : EuclideanSpace ℂ X) (x) : toEuclideanLin (H + diagonal fun x ↦ (f x : ℂ)) v x =
      toEuclideanLin H v x + f x * v x := by
    simp only [toLpLin_apply, add_mulVec, WithLp.ofLp_toLp, Pi.add_apply, mulVec_diagonal]
  refine isGapped_of_eigenvector (hH.add hdiag) hΔ hΩ ?_ fun v hv ↦ ?_
  · ext x
    rw [happ, h1]
    by_cases hx : Ω x = 0
    · rw [hx, mul_zero, add_zero]
    · rw [hf0 x (hΩQ x hx), Complex.ofReal_zero, zero_mul, add_zero]
  -- the two parts of the vector
  let v₁ : EuclideanSpace ℂ X := WithLp.toLp 2 fun x ↦ if Q x then v x else 0
  let v₂ : EuclideanSpace ℂ X := WithLp.toLp 2 fun x ↦ if Q x then 0 else v x
  have hv₁ (x) (hx : Q x) : v₁ x = v x := ite_eq_left hx
  have hv₁' (x) (hx : ¬Q x) : v₁ x = 0 := ite_eq_right hx
  have hv₂ (x) (hx : Q x) : v₂ x = 0 := ite_eq_left hx
  have hv₂' (x) (hx : ¬Q x) : v₂ x = v x := ite_eq_right hx
  have hsum : v = v₁ + v₂ := by
    ext x
    change v x = v₁ x + v₂ x
    by_cases hx : Q x
    · rw [hv₁ x hx, hv₂ x hx, add_zero]
    · rw [hv₁' x hx, hv₂' x hx, zero_add]
  have hnorm : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : Q x
    · rw [hv₁ x hx, hv₂ x hx, norm_zero]
      ring
    · rw [hv₁' x hx, hv₂' x hx, norm_zero]
      ring
  have h3 : ⟪Ω, v₁⟫_ℂ = 0 := by
    rw [← hv, PiLp.inner_apply, PiLp.inner_apply]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : Ω x = 0
    · rw [hx, inner_zero_left, inner_zero_left]
    · rw [hv₁ x (hΩQ x hx)]
  have h4 := h2 v₁ (fun x hx ↦ by_contra fun h ↦ hx (hv₁' x h)) h3
  have h5 := hE v₂
  -- the energy has no terms between the two parts
  have hH1 (x) (hx : ¬Q x) : toEuclideanLin H v₁ x = 0 := by
    rw [toLpLin_apply]
    exact mulVec_apply_eq_zero hQ fun y hy ↦ hv₁' y (hy.not.1 hx)
  have hH2 (x) (hx : Q x) : toEuclideanLin H v₂ x = 0 := by
    rw [toLpLin_apply]
    exact mulVec_apply_eq_zero hQ fun y hy ↦ hv₂ y (hy.1 hx)
  have h6 : ⟪v, toEuclideanLin (H + diagonal fun x ↦ (f x : ℂ)) v⟫_ℂ =
      ⟪v₁, toEuclideanLin H v₁⟫_ℂ + ⟪v₂, toEuclideanLin H v₂⟫_ℂ +
        ((∑ x, f x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    have h7 : ⟪v x, (f x : ℂ) * v x⟫_ℂ = ((f x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [happ, inner_add_right, h7]
    congr 1
    rw [show toEuclideanLin H v x = toEuclideanLin H v₁ x + toEuclideanLin H v₂ x by
      conv_lhs => rw [hsum, map_add]
      rfl]
    by_cases hx : Q x
    · rw [hH2 x hx, add_zero, hv₁ x hx, inner_zero_right, add_zero]
    · rw [hH1 x hx, zero_add, hv₂' x hx, inner_zero_right, zero_add]
  have h7 : Δ * ‖v₂‖ ^ 2 ≤ ∑ x, f x * ‖v x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hx : Q x
    · rw [hv₂ x hx, hf0 x hx, norm_zero]
      simp
    · rw [hv₂' x hx]
      exact mul_le_mul_of_nonneg_right (hf x hx) (sq_nonneg _)
  rw [h6, Complex.add_re, Complex.add_re, Complex.ofReal_re, hnorm]
  linarith

end LGT
