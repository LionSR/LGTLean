/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.UniformTrotter.StrangStep

/-!
# The conjugation of an unbounded diagonal operator by a bounded evolution

Let `f` and `ξ_e`, `e` in a finite set, be functions on `X`, unbounded in general, and `B` a bounded
operator on `ℓ²(X)` with

`[ξ_e, B] = L_e` and `[f, B] = Σ_e G_e ξ_e + G₀`,

`L_e`, `G_e` and `G₀` bounded. In the application `ξ_e` is the flux of a link, `f` the electric
energy, of second order in the fluxes, and `B` the magnetic energy and the hopping terms: the
commutator `[f, B]` is unbounded, but only of first order in the fluxes. Then

* `e^{-i s B}` maps the common domain of `f` and the `ξ_e` into itself
  (`LGT.UniformTrotter.exists_conjugation`): the triples `(ψ, (ξ_e ψ)_e, f ψ)` form a closed
  subspace of `ℓ²(X) × ℓ²(X)^E × ℓ²(X)`, invariant under a bounded operator that extends `B`, hence
  under its exponential;
* to second order in `s`, `e^{i s B} f e^{-i s B} χ = f χ - i s [f, B] χ + O(s²/2) [B, [f, B]]`, the
  double commutator being evaluated on the states `e^{-i σ B} χ`, `0 ≤ σ ≤ s`
  (`LGT.UniformTrotter.exists_conjugation_sub_le`). The bound uses the state and not the norm of an
  operator.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.UniformTrotter.exists_conjugation` — the evolution of `ξ_e ψ` and `f ψ`.
* `LGT.UniformTrotter.exists_conjugation_sub_le` — the expansion to second order.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace UniformTrotter

open FluxTail

variable {X : Type*}

/-! ### The domain is a closed subspace -/

/-- The graph of the multiplication by `f` is closed. -/
theorem isClosed_isMul {𝓕 : Type*} [TopologicalSpace 𝓕] (f : X → ℝ) {a b : 𝓕 → ℓ²(X, ℂ)}
    (ha : Continuous a) (hb : Continuous b) : IsClosed {p | IsMul f (a p) (b p)} := by
  have hx : ∀ x, Continuous fun ψ : ℓ²(X, ℂ) ↦ ψ x := fun x ↦
    (lp.evalCLM (E := fun _ : X ↦ ℂ) (p := 2) ℂ x).continuous
  simp only [IsMul, Set.ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_eq ((hx x).comp hb)
    (continuous_const.mul ((hx x).comp ha))

/-- **The flow of a bounded operator in a closed invariant subspace.** If the bounded operator `T`
maps the closed subspace `S` into itself, the solution of `c' = -i T c` with `c(0) ∈ S` stays
in `S`. -/
theorem exists_curve_mem {𝓕 : Type*} [NormedAddCommGroup 𝓕] [NormedSpace ℂ 𝓕] [CompleteSpace 𝓕]
    {S : Submodule ℂ 𝓕} (hS : IsClosed (S : Set 𝓕)) {T : 𝓕 →L[ℂ] 𝓕} (hT : ∀ p ∈ S, T p ∈ S) {p : 𝓕}
    (hp : p ∈ S) :
    ∃ c : ℝ → 𝓕, c 0 = p ∧ (∀ s, c s ∈ S) ∧ ∀ s, HasDerivAt c (-Complex.I • T (c s)) s := by
  refine ⟨fun s ↦ NormedSpace.exp ((s : ℂ) • (-Complex.I • T)) p, ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
    rfl
  · have h1 := (ContinuousLinearMap.apply ℂ 𝓕 p).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((s : ℂ) • (-Complex.I • T)))
    have h2 : ∀ n : ℕ, (((s : ℂ) • (-Complex.I • T)) ^ n) p ∈ S := fun n ↦ by
      induction n with
      | zero => exact hp
      | succ n ih =>
        rw [pow_succ']
        exact S.smul_mem _ (S.smul_mem _ (hT _ ih))
    exact hS.mem_of_tendsto h1 (Eventually.of_forall fun s ↦
      S.sum_mem fun n _ ↦ S.smul_mem _ (h2 n))
  · have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • (-Complex.I • T)))
        ((-Complex.I • T) * NormedSpace.exp ((s : ℂ) • (-Complex.I • T))) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-Complex.I • T) (s : ℂ)).scomp s
          (Complex.ofRealCLM.hasDerivAt (x := s))
    exact ((ContinuousLinearMap.apply ℂ 𝓕 p).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1

/-! ### The evolution as a differentiable curve -/

variable {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem expI_neg (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (s : ℝ) :
    expI B (-s) = NormedSpace.exp ((s : ℂ) • (Complex.I • B)) := by
  rw [expI, Complex.ofReal_neg, neg_neg]

theorem expI_apply_expI_neg (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (s : ℝ) (ψ : ℓ²(X, ℂ)) :
    expI B s (expI B (-s) ψ) = ψ := by
  have h : expI B s * expI B (-s) = 1 := by
    let : NormedAlgebra ℚ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := .restrictScalars ℚ ℂ _
    rw [expI_neg, expI, ← NormedSpace.exp_add_of_commute
      ((Commute.refl _).smul_left _ |>.smul_right _), ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  exact congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A ψ) h

/-- The product rule for `e^{i s B} y(s)`. -/
theorem hasDerivAt_expI_neg_apply (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {y : ℝ → ℓ²(X, ℂ)}
    {y' : ℓ²(X, ℂ)} {s : ℝ} (hy : HasDerivAt y y' s) :
    HasDerivAt (fun s ↦ expI B (-s) (y s)) (expI B (-s) (Complex.I • B (y s) + y')) s := by
  simp only [expI_neg]
  exact hasDerivAt_exp_apply (Complex.I • B) hy

/-- A solution of `y' = -i B y` is `e^{-i s B} y(0)`. -/
theorem eq_expI_apply_of_hasDerivAt {y : ℝ → ℓ²(X, ℂ)}
    (hy : ∀ s, HasDerivAt y (-Complex.I • B (y s)) s) (s : ℝ) : y s = expI B s (y 0) := by
  have h1 : ∀ s, HasDerivAt (fun s ↦ expI B (-s) (y s)) 0 s := fun s ↦
    (hasDerivAt_expI_neg_apply B (hy s)).congr_deriv (by
      rw [neg_smul, add_neg_cancel, map_zero])
  have h2 := is_const_of_deriv_eq_zero (fun s ↦ (h1 s).differentiableAt) (fun s ↦ (h1 s).deriv) s 0
  have h3 : expI B (-s) (y s) = y 0 := by
    rw [h2, neg_zero, expI_zero]
    rfl
  rw [← h3, expI_apply_expI_neg]

/-- An operator that commutes with `B` has the same norm on `χ` and on `e^{-i s B} χ`. -/
theorem norm_apply_expI_of_commute (hB : IsSelfAdjoint B) {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : Commute A B) (s : ℝ) (χ : ℓ²(X, ℂ)) : ‖A (expI B s χ)‖ = ‖A χ‖ := by
  have hc : Commute A (expI B s) := by
    let : NormedAlgebra ℚ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := .restrictScalars ℚ ℂ _
    exact ((h.smul_right _).smul_right _).exp_right
  rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, norm_expI_apply hB]

variable {E : Type*} [Fintype E] {f : X → ℝ} {ξ : E → X → ℝ}
  {L G : E → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {G₀ : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **The evolution preserves the domain.** Let `[ξ_e, B] = L_e` and `[f, B] = Σ_e G_e ξ_e + G₀`
with bounded `L_e`, `G_e`, `G₀`, and let `χ` lie in the domain of `f` and of every `ξ_e`. Then
`y(s) = e^{-i s B} χ` does so for every `s`, and `η_e(s) = ξ_e y(s)`, `φ(s) = f y(s)` solve
`η_e' = -i (B η_e + L_e y)` and `φ' = -i (B φ + Σ_e G_e η_e + G₀ y)`. -/
theorem exists_conjugation
    (hL : ∀ e ψ η, IsMul (ξ e) ψ η → IsMul (ξ e) (B ψ) (B η + L e ψ))
    (hG : ∀ ψ (η : E → ℓ²(X, ℂ)) φ, (∀ e, IsMul (ξ e) ψ (η e)) → IsMul f ψ φ →
      IsMul f (B ψ) (B φ + (∑ e, G e (η e) + G₀ ψ)))
    {χ φ : ℓ²(X, ℂ)} {η : E → ℓ²(X, ℂ)} (hη : ∀ e, IsMul (ξ e) χ (η e)) (hφ : IsMul f χ φ) :
    ∃ (η' : ℝ → E → ℓ²(X, ℂ)) (φ' : ℝ → ℓ²(X, ℂ)), η' 0 = η ∧ φ' 0 = φ ∧
      (∀ s e, IsMul (ξ e) (expI B s χ) (η' s e)) ∧ (∀ s, IsMul f (expI B s χ) (φ' s)) ∧
      (∀ s e, HasDerivAt (fun s ↦ η' s e)
        (-Complex.I • (B (η' s e) + L e (expI B s χ))) s) ∧
      ∀ s, HasDerivAt φ'
        (-Complex.I • (B (φ' s) + (∑ e, G e (η' s e) + G₀ (expI B s χ)))) s := by
  -- the bounded operator on the triples `(ψ, ξ ψ, f ψ)`
  let p₁ : ℓ²(X, ℂ) × (E → ℓ²(X, ℂ)) × ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := ContinuousLinearMap.fst ℂ _ _
  let p₂ : E → ℓ²(X, ℂ) × (E → ℓ²(X, ℂ)) × ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
    fun e ↦ (ContinuousLinearMap.proj e).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
  let p₃ : ℓ²(X, ℂ) × (E → ℓ²(X, ℂ)) × ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
  obtain ⟨T, hT₁, hT₂, hT₃⟩ : ∃ T : ℓ²(X, ℂ) × (E → ℓ²(X, ℂ)) × ℓ²(X, ℂ) →L[ℂ]
      ℓ²(X, ℂ) × (E → ℓ²(X, ℂ)) × ℓ²(X, ℂ), (∀ p, p₁ (T p) = B (p₁ p)) ∧
        (∀ p e, p₂ e (T p) = B (p₂ e p) + L e (p₁ p)) ∧
          ∀ p, p₃ (T p) = B (p₃ p) + (∑ e, G e (p₂ e p) + G₀ (p₁ p)) := by
    refine ⟨(B.comp p₁).prod ((ContinuousLinearMap.pi fun e ↦ B.comp (p₂ e) + (L e).comp p₁).prod
      (B.comp p₃ + (∑ e, (G e).comp (p₂ e) + G₀.comp p₁))), fun p ↦ rfl, fun p e ↦ rfl,
      fun p ↦ ?_⟩
    change (B.comp p₃ + (∑ e, (G e).comp (p₂ e) + G₀.comp p₁)) p = _
    rw [add_apply, add_apply, sum_apply]
    rfl
  -- the closed subspace
  let S : Submodule ℂ (ℓ²(X, ℂ) × (E → ℓ²(X, ℂ)) × ℓ²(X, ℂ)) :=
    { carrier := {p | (∀ e, IsMul (ξ e) (p₁ p) (p₂ e p)) ∧ IsMul f (p₁ p) (p₃ p)}
      add_mem' := fun h h' ↦ ⟨fun e ↦ (h.1 e).add (h'.1 e), h.2.add h'.2⟩
      zero_mem' := ⟨fun e ↦ IsMul.zero _, IsMul.zero _⟩
      smul_mem' := fun c _ h ↦ ⟨fun e ↦ (h.1 e).smul c, h.2.smul c⟩ }
  have hS : IsClosed (S : Set (ℓ²(X, ℂ) × (E → ℓ²(X, ℂ)) × ℓ²(X, ℂ))) := by
    have : (S : Set (ℓ²(X, ℂ) × (E → ℓ²(X, ℂ)) × ℓ²(X, ℂ))) =
        (⋂ e, {p | IsMul (ξ e) (p₁ p) (p₂ e p)}) ∩ {p | IsMul f (p₁ p) (p₃ p)} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [this]
    exact (isClosed_iInter fun e ↦ isClosed_isMul _ p₁.continuous (p₂ e).continuous).inter
      (isClosed_isMul _ p₁.continuous p₃.continuous)
  have hTS : ∀ p ∈ S, T p ∈ S := fun p hp ↦
    ⟨fun e ↦ by rw [hT₁, hT₂]; exact hL e _ _ (hp.1 e),
      by rw [hT₁, hT₃]; exact hG _ _ _ hp.1 hp.2⟩
  obtain ⟨c, hc0, hcS, hcd⟩ := exists_curve_mem hS hTS (p := (χ, η, φ)) ⟨hη, hφ⟩
  have hp : ∀ (p : ℓ²(X, ℂ) × (E → ℓ²(X, ℂ)) × ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) s,
      HasDerivAt (fun s ↦ p (c s)) (-Complex.I • p (T (c s))) s := fun p s ↦ by
    rw [← map_smul]
    exact (p.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hcd s)
  have h1 : ∀ s, p₁ (c s) = expI B s χ := fun s ↦ by
    have h := eq_expI_apply_of_hasDerivAt (y := fun s ↦ p₁ (c s))
      (fun s ↦ by rw [← hT₁]; exact hp p₁ s) s
    rwa [hc0] at h
  refine ⟨fun s e ↦ p₂ e (c s), fun s ↦ p₃ (c s), ?_, ?_, fun s e ↦ ?_, fun s ↦ ?_, fun s e ↦ ?_,
    fun s ↦ ?_⟩
  · simp only [hc0]
    rfl
  · simp only [hc0]
    rfl
  · rw [← h1]
    exact (hcS s).1 e
  · rw [← h1]
    exact (hcS s).2
  · rw [← h1, ← hT₂]
    exact hp (p₂ e) s
  · rw [← h1, ← hT₃]
    exact hp p₃ s

/-- A curve whose derivative is at most `c s` or at most `c` on `[0, s]`. -/
private theorem norm_le_of_hasDerivAt {y y' : ℝ → ℓ²(X, ℂ)} (h0 : y 0 = 0)
    (hy : ∀ s, HasDerivAt y (y' s) s) {b b' : ℝ → ℝ} (hb0 : b 0 = 0)
    (hb : ∀ s, HasDerivAt b (b' s) s) {s : ℝ} (hs : 0 ≤ s)
    (hbound : ∀ σ, 0 ≤ σ → σ ≤ s → ‖y' σ‖ ≤ b' σ) : ‖y s‖ ≤ b s :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := s)
    (fun σ _ ↦ (hy σ).continuousAt.continuousWithinAt) (fun σ _ ↦ (hy σ).hasDerivWithinAt)
    (by simp [h0, hb0]) hb (fun σ hσ ↦ hbound σ hσ.1 hσ.2.le) (Set.right_mem_Icc.2 hs)

private theorem norm_sub_le_of_hasDerivAt {y y' : ℝ → ℓ²(X, ℂ)}
    (hy : ∀ s, HasDerivAt y (y' s) s) {c s : ℝ} (hs : 0 ≤ s)
    (hbound : ∀ σ, 0 ≤ σ → σ ≤ s → ‖y' σ‖ ≤ c) : ‖y s - y 0‖ ≤ s * c :=
  norm_le_of_hasDerivAt (y := fun s ↦ y s - y 0) (b := fun s ↦ s * c) (b' := fun _ ↦ c)
    (sub_self _) (fun s ↦ (hy s).sub_const _) (zero_mul _)
    (fun s ↦ by simpa using (hasDerivAt_id s).mul_const c) hs hbound

/-- **The conjugation of `f` to second order.** In the situation of
`LGT.UniformTrotter.exists_conjugation`, with `B` self-adjoint, let `y(σ) = e^{-i σ B} χ` and let
`W` bound the double commutator `[B, [f, B]] y(σ)`, `0 ≤ σ ≤ s`, where the bound may use
`‖ξ_e y(σ)‖ ≤ ‖ξ_e χ‖ + σ ℓ_e` for a bound `ℓ_e` of `L_e y(σ)`. Then
`f e^{-i s B} χ = e^{-i s B} (f χ + z)` with `‖z + i s [f, B] χ‖ ≤ (s²/2) W`. -/
theorem exists_conjugation_sub_le (hB : IsSelfAdjoint B)
    (hL : ∀ e ψ η, IsMul (ξ e) ψ η → IsMul (ξ e) (B ψ) (B η + L e ψ))
    (hG : ∀ ψ (η : E → ℓ²(X, ℂ)) φ, (∀ e, IsMul (ξ e) ψ (η e)) → IsMul f ψ φ →
      IsMul f (B ψ) (B φ + (∑ e, G e (η e) + G₀ ψ)))
    {χ φ : ℓ²(X, ℂ)} {η : E → ℓ²(X, ℂ)} (hη : ∀ e, IsMul (ξ e) χ (η e)) (hφ : IsMul f χ φ)
    {s : ℝ} (hs : 0 ≤ s) {ℓ : E → ℝ} (hℓ : ∀ e σ, 0 ≤ σ → σ ≤ s → ‖L e (expI B σ χ)‖ ≤ ℓ e) {W : ℝ}
    (hW : ∀ σ, 0 ≤ σ → σ ≤ s → ∀ η' : E → ℓ²(X, ℂ), (∀ e, IsMul (ξ e) (expI B σ χ) (η' e)) →
      (∀ e, ‖η' e‖ ≤ ‖η e‖ + σ * ℓ e) →
        ‖∑ e, (B (G e (η' e)) - G e (B (η' e)) - G e (L e (expI B σ χ))) +
          (B (G₀ (expI B σ χ)) - G₀ (B (expI B σ χ)))‖ ≤ W) :
    ∃ z, IsMul f (expI B s χ) (expI B s (φ + z)) ∧
      ‖z + (Complex.I * s) • (∑ e, G e (η e) + G₀ χ)‖ ≤ s ^ 2 / 2 * W := by
  obtain ⟨η', φ', hη0, hφ0, hη', hφ', hdη, hdφ⟩ := exists_conjugation hL hG hη hφ
  have hB' : ∀ s ψ, ‖expI B s ψ‖ = ‖ψ‖ := norm_expI_apply hB
  have h0 : ∀ ψ, expI B (-0) ψ = ψ := fun ψ ↦ by rw [neg_zero, expI_zero]; rfl
  set y : ℝ → ℓ²(X, ℂ) := fun s ↦ expI B s χ with hy
  have hdy : ∀ σ, HasDerivAt y (-Complex.I • B (y σ)) σ := hasDerivAt_expI_apply B χ
  have hy0 : y 0 = χ := by simp only [hy, expI_zero]; rfl
  have hmap : ∀ (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {u : ℝ → ℓ²(X, ℂ)} {u' : ℓ²(X, ℂ)} {σ : ℝ},
      HasDerivAt u u' σ → HasDerivAt (fun σ ↦ A (u σ)) (A u') σ := fun A u u' σ h ↦
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt σ h
  -- the first commutator along the evolution
  set C : ℝ → ℓ²(X, ℂ) := fun σ ↦ ∑ e, G e (η' σ e) + G₀ (y σ) with hC
  have hC0 : C 0 = ∑ e, G e (η e) + G₀ χ := by simp only [hC, hη0, hy0]
  have hdC : ∀ σ, HasDerivAt C (-Complex.I •
      (∑ e, G e (B (η' σ e) + L e (y σ)) + G₀ (B (y σ)))) σ := fun σ ↦ by
    refine ((HasDerivAt.fun_sum fun e _ ↦ hmap (G e) (hdη σ e)).add
      (hmap G₀ (hdy σ))).congr_deriv ?_
    simp only [map_smul, map_add, smul_add, Finset.smul_sum]
    rfl
  -- the fluxes along the evolution
  have hηn : ∀ σ, 0 ≤ σ → σ ≤ s → ∀ e, ‖η' σ e‖ ≤ ‖η e‖ + σ * ℓ e := fun σ hσ0 hσ e ↦ by
    have h1 := norm_sub_le_of_hasDerivAt (y := fun s ↦ expI B (-s) (η' s e))
      (fun s ↦ hasDerivAt_expI_neg_apply B (hdη s e)) (c := ℓ e) hσ0 fun σ' h h' ↦ by
        rw [hB', neg_smul, smul_add, neg_add, add_neg_cancel_left, norm_neg, norm_smul,
          Complex.norm_I, one_mul]
        exact hℓ e σ' h (h'.trans hσ)
    rw [h0, hη0] at h1
    calc ‖η' σ e‖ = ‖expI B (-σ) (η' σ e)‖ := (hB' _ _).symm
      _ = ‖η e + (expI B (-σ) (η' σ e) - η e)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right h1 _)
  -- the first commutator in the interaction picture
  have h1 : ∀ σ, 0 ≤ σ → σ ≤ s → ‖expI B (-σ) (C σ) - C 0‖ ≤ σ * W := fun σ hσ0 hσ ↦ by
    have h := norm_sub_le_of_hasDerivAt (y := fun s ↦ expI B (-s) (C s))
      (fun s ↦ hasDerivAt_expI_neg_apply B (hdC s)) (c := W) hσ0 fun σ' h h' ↦ by
        rw [hB', neg_smul, ← sub_eq_add_neg, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
        refine le_of_eq_of_le (congrArg _ ?_)
          (hW σ' h (h'.trans hσ) (η' σ') (hη' σ') (hηn σ' h (h'.trans hσ)))
        simp only [hC, map_add, map_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        abel
    rwa [h0] at h
  -- the operator `f` in the interaction picture
  refine ⟨expI B (-s) (φ' s) - φ, ?_, ?_⟩
  · rw [add_sub_cancel, expI_apply_expI_neg]
    exact hφ' s
  · rw [← hC0]
    refine norm_le_of_hasDerivAt
      (y := fun s ↦ expI B (-s) (φ' s) - φ + (Complex.I * s) • C 0)
      (y' := fun s ↦ -Complex.I • (expI B (-s) (C s) - C 0)) ?_ (fun σ ↦ ?_)
      (b := fun s ↦ s ^ 2 / 2 * W) (b' := fun s ↦ s * W) (by simp) (fun σ ↦ ?_) hs
      fun σ hσ0 hσ ↦ ?_
    · simp only [h0, hφ0, sub_self, Complex.ofReal_zero, mul_zero, zero_smul, add_zero]
    · have h2 : HasDerivAt (fun s : ℝ ↦ (Complex.I * s) • C 0) (Complex.I • C 0) σ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := σ)).const_mul Complex.I).smul_const (C 0)
      refine (((hasDerivAt_expI_neg_apply B (hdφ σ)).sub_const φ).add h2).congr_deriv ?_
      rw [show ∀ a c : ℓ²(X, ℂ), Complex.I • a + -Complex.I • (a + c) = -Complex.I • c from
        fun a c ↦ by module, map_smul, smul_sub, neg_smul Complex.I (C 0), sub_neg_eq_add]
    · have := ((hasDerivAt_pow 2 σ).div_const 2).mul_const W
      refine this.congr_deriv ?_
      push_cast
      ring
    · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact h1 σ hσ0 hσ

end UniformTrotter

end LGT
