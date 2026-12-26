/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMax

/-!
# The distance of the two lowest levels

* `LGT.HasFirstGap W T δ` — on the subspace `W` the operator `T` has a lowest energy `E₀` with an
  eigenvector `Ω`, a second eigenvector, linearly independent of `Ω`, with the energy `E₀ + δ`, and
  no eigenvector outside of the line of `Ω` has a lower energy than `E₀ + δ`. So `δ` is the distance
  of the two lowest energies, counted with multiplicity; `δ = 0` if the lowest energy is degenerate.
* `LGT.hasFirstGap_level` — a symmetric operator on a space of finite dimension, at least two, has a
  first gap, the difference of the levels `0` and `1` of `LGT.Feshbach.level`.
* `LGT.lipschitzWith_level` — the levels are Lipschitz continuous functions of the operator.
* `LGT.HasFirstGap.le_of_levels`, `LGT.HasFirstGap.ge_of_unique` — the first gap is at most `2 ε` if
  there are two independent eigenvectors with energies within `ε` of each other and of the lowest
  energy, and at least `g` if there is one ground state with a gap `g`.
* `LGT.HasFirstGap.map` — the first gap under an injective map that intertwines two operators.

The file mentions no gauge theory; it belongs in QICLean.
-/

open scoped InnerProductSpace NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

section Module

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

/-- **The distance of the two lowest energies** of `T` on `W`, with multiplicity, is `δ`. -/
def HasFirstGap (W : Submodule ℂ A) (T : Module.End ℂ A) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∃ (E₀ : ℝ) (Ω φ₁ : A), Ω ∈ W ∧ φ₁ ∈ W ∧ Ω ≠ 0 ∧ φ₁ ∉ Submodule.span ℂ {Ω} ∧
    T Ω = (E₀ : ℂ) • Ω ∧ T φ₁ = ((E₀ + δ : ℝ) : ℂ) • φ₁ ∧
    ∀ φ ∈ W, φ ≠ 0 → ∀ μ : ℂ, T φ = μ • φ →
      ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ {Ω} ∨ E₀ + δ ≤ x)

variable {W : Submodule ℂ A} {T : Module.End ℂ A} {δ : ℝ}

/-- An eigenvector on the line of another one has the same energy. -/
theorem eigenvalue_eq_of_mem_span {Ω φ : A} (hφ : φ ≠ 0) (h : φ ∈ Submodule.span ℂ {Ω}) {x y : ℝ}
    (hΩ : T Ω = (x : ℂ) • Ω) (h1 : T φ = (y : ℂ) • φ) : y = x := by
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 h
  rw [map_smul, hΩ, smul_comm] at h1
  exact_mod_cast (smul_left_injective ℂ hφ h1).symm

/-- Two vectors on the same line are not independent. -/
theorem mem_span_singleton_of_mem {Ω φ ψ : A} (hφ : φ ≠ 0) (h1 : φ ∈ Submodule.span ℂ {Ω})
    (h2 : ψ ∈ Submodule.span ℂ {Ω}) : ψ ∈ Submodule.span ℂ {φ} := by
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨w, rfl⟩ := Submodule.mem_span_singleton.1 h2
  have hz : z ≠ 0 := fun h ↦ hφ (by rw [h, zero_smul])
  exact Submodule.mem_span_singleton.2 ⟨w * z⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ hz]⟩

/-- **Two low levels**: if two independent eigenvectors have energies at most `E + ε`, and every
energy is at least `E - ε`, the first gap is at most `2 ε`. -/
theorem HasFirstGap.le_of_levels (H : HasFirstGap W T δ) {E ε : ℝ} {ψ₀ ψ₁ : A} (h₀ : ψ₀ ∈ W)
    (h₁ : ψ₁ ∈ W) (hψ₀ : ψ₀ ≠ 0) (hψ : ψ₁ ∉ Submodule.span ℂ {ψ₀}) {x₀ x₁ : ℝ}
    (hx₀ : T ψ₀ = (x₀ : ℂ) • ψ₀) (hx₁ : T ψ₁ = (x₁ : ℂ) • ψ₁) (h2 : x₀ ≤ E + ε) (h3 : x₁ ≤ E + ε)
    (hlow : ∀ φ ∈ W, φ ≠ 0 → ∀ x : ℝ, T φ = (x : ℂ) • φ → E - ε ≤ x) : δ ≤ 2 * ε := by
  obtain ⟨-, E₀, Ω, φ₁, hΩW, -, hΩ, -, hE, -, hgap⟩ := H
  have h4 := hlow Ω hΩW hΩ E₀ hE
  have hψ₁ : ψ₁ ≠ 0 := fun h ↦ hψ (h ▸ zero_mem _)
  obtain ⟨y₀, hy₀, h5⟩ := hgap ψ₀ h₀ hψ₀ _ hx₀
  obtain ⟨y₁, hy₁, h6⟩ := hgap ψ₁ h₁ hψ₁ _ hx₁
  have hy₀' : x₀ = y₀ := by exact_mod_cast hy₀
  have hy₁' : x₁ = y₁ := by exact_mod_cast hy₁
  rcases h5 with h5 | h5
  · rcases h6 with h6 | h6
    · exact absurd (mem_span_singleton_of_mem hψ₀ h5 h6) hψ
    · linarith
  · linarith

/-- **One ground state with a gap `g`**: the first gap is at least `g`. -/
theorem HasFirstGap.ge_of_unique (H : HasFirstGap W T δ) {E g : ℝ} (hg : 0 < g) {Ω' : A}
    (hW : Ω' ∈ W) (hΩ' : Ω' ≠ 0) (hE' : T Ω' = (E : ℂ) • Ω')
    (hgap' : ∀ φ ∈ W, φ ≠ 0 → ∀ μ : ℂ, T φ = μ • φ →
      ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ {Ω'} ∨ E + g ≤ x)) : g ≤ δ := by
  obtain ⟨hδ, E₀, Ω, φ₁, hΩW, hφ₁W, hΩ, hφ₁, hE, hE₁, hgap⟩ := H
  have h0 : E₀ ≤ E := by
    obtain ⟨x, hx, h1⟩ := hgap Ω' hW hΩ' _ hE'
    have hx' : E = x := by exact_mod_cast hx
    rcases h1 with h1 | h1
    · exact (eigenvalue_eq_of_mem_span hΩ' h1 hE hE').ge
    · linarith
  have hφ₁0 : φ₁ ≠ 0 := fun h ↦ hφ₁ (h ▸ zero_mem _)
  obtain ⟨x, hx, h1⟩ := hgap' Ω hΩW hΩ _ hE
  obtain ⟨y, hy, h2⟩ := hgap' φ₁ hφ₁W hφ₁0 _ hE₁
  have hx' : E₀ = x := by exact_mod_cast hx
  have hy' : E₀ + δ = y := by exact_mod_cast hy
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd (mem_span_singleton_of_mem hΩ h1 h2) hφ₁
    · linarith
  · linarith

/-- **The first gap under an injective map `U`** onto `W'` that intertwines two operators. -/
theorem HasFirstGap.map {W' : Submodule ℂ B} {T' : Module.End ℂ B} (H : HasFirstGap W T δ)
    (U : A →ₗ[ℂ] B) (hU : Function.Injective U) (hW : W.map U = W')
    (hT : ∀ φ, T' (U φ) = U (T φ)) : HasFirstGap W' T' δ := by
  subst hW
  obtain ⟨hδ, E₀, Ω, φ₁, hΩW, hφ₁W, hΩ, hφ₁, hE, hE₁, hgap⟩ := H
  have hspan : ∀ φ, U φ ∈ Submodule.span ℂ {U Ω} ↔ φ ∈ Submodule.span ℂ {Ω} := fun φ ↦ by
    simp only [Submodule.mem_span_singleton, ← map_smul, hU.eq_iff]
  refine ⟨hδ, E₀, U Ω, U φ₁, Submodule.mem_map_of_mem hΩW, Submodule.mem_map_of_mem hφ₁W,
    fun h ↦ hΩ (hU (by rw [h, map_zero])), fun h ↦ hφ₁ ((hspan _).1 h), by rw [hT, hE, map_smul],
    by rw [hT, hE₁, map_smul], ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩ hφ0 μ hμ
  rw [hT, ← map_smul, hU.eq_iff] at hμ
  obtain ⟨x, hx, h1⟩ := hgap φ hφ (fun h ↦ hφ0 (by rw [h, map_zero])) μ hμ
  exact ⟨x, hx, h1.imp_left (hspan φ).2⟩

end Module

section FiniteDimensional

open Feshbach

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **A symmetric operator has a first gap**, the difference of its two lowest levels. -/
theorem hasFirstGap_level {T : F →ₗ[ℂ] F} (hT : T.IsSymmetric) (hF : 2 ≤ Module.finrank ℂ F) :
    HasFirstGap ⊤ T (level T 1 - level T 0) := by
  set n := Module.finrank ℂ F with hn
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  let i₁ : Fin n := ⟨n - 2, by omega⟩
  have hne : i₁ ≠ i₀ := fun h ↦ by
    have := congrArg Fin.val h
    simp only [i₀, i₁] at this
    omega
  have h0 : level T 0 = hT.eigenvalues hn.symm i₀ := by
    rw [← level_eq_eigenvalues hT hn.symm i₀]
    congr 1
    simp [i₀]
  have h1 : level T 1 = hT.eigenvalues hn.symm i₁ := by
    rw [← level_eq_eigenvalues hT hn.symm i₁]
    congr 1
    simp only [i₁]
    omega
  set b := hT.eigenvectorBasis hn.symm with hb
  have hanti := hT.eigenvalues_antitone hn.symm
  have hbi : ∀ i, T (b i) = (hT.eigenvalues hn.symm i : ℂ) • b i :=
    hT.apply_eigenvectorBasis hn.symm
  have hle : hT.eigenvalues hn.symm i₀ ≤ hT.eigenvalues hn.symm i₁ :=
    hanti (by simp only [i₀, i₁, Fin.mk_le_mk]; omega)
  refine ⟨by rw [h0, h1]; linarith, level T 0, b i₀, b i₁, trivial, trivial, b.toBasis.ne_zero i₀,
    fun h ↦ ?_, by rw [h0, hbi], by rw [add_sub_cancel, h1, hbi], fun φ _ hφ μ hμ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h
    have h2 : ⟪b i₁, z • b i₀⟫_ℂ = 0 := by
      rw [inner_smul_right, b.inner_eq_zero hne, mul_zero]
    rw [hz, inner_self_eq_zero] at h2
    exact b.toBasis.ne_zero i₁ h2
  · -- the coefficients of an eigenvector
    have hcoef : ∀ i, ⟪b i, φ⟫_ℂ ≠ 0 → μ = (hT.eigenvalues hn.symm i : ℂ) := fun i hi ↦ by
      have h2 : ⟪T (b i), φ⟫_ℂ = ⟪b i, T φ⟫_ℂ := hT _ _
      rw [hbi, hμ, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h2
      exact (mul_right_cancel₀ hi h2).symm
    by_cases h2 : ∃ i ≠ i₀, ⟪b i, φ⟫_ℂ ≠ 0
    · obtain ⟨i, hi, h3⟩ := h2
      refine ⟨_, hcoef i h3, .inr ?_⟩
      rw [add_sub_cancel, h1]
      refine hanti ?_
      have := i.isLt
      have h4 : (i : ℕ) ≠ n - 1 := fun h ↦ hi (Fin.ext h)
      change (i : ℕ) ≤ n - 2
      omega
    · push Not at h2
      have h3 : φ = ⟪b i₀, φ⟫_ℂ • b i₀ := by
        conv_lhs => rw [← b.sum_repr φ]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [b.repr_apply_apply, h2 i hi, zero_smul])
          fun h ↦ absurd (Finset.mem_univ _) h, b.repr_apply_apply]
      have h4 : ⟪b i₀, φ⟫_ℂ ≠ 0 := fun h ↦ hφ (by rw [h3, h, zero_smul])
      exact ⟨_, hcoef i₀ h4, .inl (Submodule.mem_span_singleton.2 ⟨_, h3.symm⟩)⟩

/-- **The levels are Lipschitz continuous** in the operator. -/
theorem lipschitzWith_level {k : ℕ} (hk : k < Module.finrank ℂ F) :
    LipschitzWith 1 fun A : F →L[ℂ] F ↦ level (A : F →ₗ[ℂ] F) k := by
  have key : ∀ A B : F →L[ℂ] F, level (B : F →ₗ[ℂ] F) k ≤ level (A : F →ₗ[ℂ] F) k + ‖A - B‖ :=
    fun A B ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨W, hW, h1⟩ := exists_of_level_lt (exists_lt_finrank hk) (lt_add_of_pos_right _ hε)
      refine level_le (b := -‖B‖) (fun x ↦ ?_) hW fun x hx ↦ ?_
      · have := (abs_le.1 (abs_re_inner_apply_le (B.le_opNorm x))).1
        rwa [neg_mul]
      · have h2 := h1 x hx
        have h3 := (abs_le.1 (abs_re_inner_apply_le ((A - B).le_opNorm x))).1
        have h4 : RCLike.re ⟪x, (A - B) x⟫_ℂ = RCLike.re ⟪x, A x⟫_ℂ - RCLike.re ⟪x, B x⟫_ℂ := by
          rw [sub_apply, inner_sub_right, map_sub]
        change RCLike.re ⟪x, B x⟫_ℂ ≤ _
        change RCLike.re ⟪x, A x⟫_ℂ ≤ _ at h2
        change _ ≤ RCLike.re ⟪x, (A - B) x⟫_ℂ at h3
        rw [h4] at h3
        nlinarith
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have h1 := key A B
  have h2 := key B A
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- The difference of the two lowest levels of a continuous family of operators is continuous. -/
theorem continuous_level_sub {X : Type*} [TopologicalSpace X] {A : X → F →L[ℂ] F}
    (hA : Continuous A) (hF : 2 ≤ Module.finrank ℂ F) :
    Continuous fun x ↦ level (A x : F →ₗ[ℂ] F) 1 - level (A x : F →ₗ[ℂ] F) 0 :=
  ((lipschitzWith_level (by omega)).continuous.comp hA).sub
    ((lipschitzWith_level (by omega)).continuous.comp hA)

end FiniteDimensional

end LGT

end
