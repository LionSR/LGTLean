/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ToricGeometry
import LGTLean.Examples.Z2Square.InsertedTrace

/-!
# The toric code in two fields as a sum of local terms along a straight path

Let `M(κ, s)` be the matrix `LGT.Z2.fieldMatrix`, which is minus the Hamiltonian of the toric code
in two fields `κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - s Σ_e Z_e` on the link configurations of
the `L × L` torus. We write the path `-M(tκ, ts)`, `0 ≤ t ≤ 1`, from the toric code without
fields, as a sum `Σ_i h(t, i)` over the links `i`. The term of a link consists of
`t (κ (1 - X_i) - s Z_i)` and, for the horizontal link from `v`, the plaquette at `v`, for the
vertical link from `v`, the operator `A_v`. Then

* `h(t, i)` is Hermitian and supported on the links whose starting points have distance at most
  two from that of `i`;
* `‖h(t, i)‖ ≤ B` and `‖h(t, i) - h(u, i)‖ ≤ B |t - u|`,

with a constant `B` that depends on `b`, `J` and bounds `κ₀`, `s₀` of the fields, but not on `L`.
These are the hypotheses on the terms in `LGT.IsTorusPath`.

## Main results

* `LGT.Z2.exists_uniform_fieldMatrix_path`: the decomposition.
-/

open Matrix Finset ManyBody
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.Z2

open GroupElement Ising
open AbelianFields (termSupport torusDist_termSupport_le_one insMatrix linkPhase_one
  norm_insMatrix_le insMatrix_mem_supported)

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝒞" => ℰ → ℤˣ
local notation "𝒳" => (fun _ : ℰ ↦ ℤˣ)
local notation "ℬ" => (fun e : ℰ ↦
  univ.filter fun f : ℰ ↦ AbelianDuality.torusDist (Prod.fst e) (Prod.fst f) ≤ 2)
local notation "𝒊" => (Complex.ofRealCLM.toLinearMap.mapMatrix :
  Matrix 𝒞 𝒞 ℝ →ₗ[ℝ] Matrix 𝒞 𝒞 ℂ)

omit [NeZero L] in
private theorem image_hermitian {A : Matrix 𝒞 𝒞 ℝ} (h : A.IsHermitian) :
    (𝒊 A).IsHermitian :=
  h.map ((↑) : ℝ → ℂ) fun x ↦ by simp

private theorem image_sign {D : Finset ℰ} (f : 𝒞 → ℤˣ)
    (hf : ∀ g g', (∀ e ∈ D, g e = g' e) → f g = f g') :
    let A := 𝒊 (diagonal fun g ↦ sgnR (f g))
    A.IsHermitian ∧ A ∈ supportedOperators 𝒳 D ∧ ‖A‖ ≤ 1 := by
  refine ⟨image_hermitian (isHermitian_diagonal _), ?_⟩
  have heq : 𝒊 (diagonal fun g ↦ sgnR (f g)) = diagonal fun g ↦ (sgnR (f g) : ℂ) :=
    diagonal_map (f := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  rw [heq]
  refine ⟨ManyBody.diagonal_mem_supportedOperators (X := 𝒳)
    (f := fun g ↦ (sgnR (f g) : ℂ)) fun g g' h ↦ by rw [hf g g' h], ?_⟩
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun g ↦ ?_
  rcases sgnR_eq (f g) with h | h <;> simp [h]

private theorem image_flip {D : Finset ℰ} (f : 𝒞)
    (hf : ∀ e ∉ D, f e = 1) :
    let A := 𝒊 (flipMatrix f)
    A.IsHermitian ∧ A ∈ supportedOperators 𝒳 D ∧ ‖A‖ ≤ 1 := by
  refine ⟨image_hermitian (isHermitian_iff_isSymm.mpr (transpose_flipMatrix _)), ?_⟩
  have heq : 𝒊 (flipMatrix f) = insMatrix 1 f := by
    ext g g'
    change (flipMatrix f g g' : ℂ) = _
    simp [insMatrix, flipMatrix_apply, linkPhase_one, apply_ite ((↑) : ℝ → ℂ)]
  rw [heq]
  exact ⟨insMatrix_mem_supported hf, norm_insMatrix_le f⟩

private theorem term_subset (i : (𝒱) ⊕ (𝒱)) (d : Bool) :
    termSupport L i ⊆ ℬ (i.elim id id, d) := by
  intro e he
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [AbelianDuality.torusDist_comm]
  exact (torusDist_termSupport_le_one _ _ he).trans (by decide)

private theorem image_plaquette (p : 𝒱) :
    let A := 𝒊 (diagonal fun g ↦ sgnR (plaquetteSign g p))
    A.IsHermitian ∧ A ∈ supportedOperators 𝒳 (ℬ (p, false)) ∧ ‖A‖ ≤ 1 := by
  refine image_sign (D := ℬ (p, false)) (fun g ↦ plaquetteSign g p) ?_
  intro g g' h
  have hh (e) (he : e ∈ termSupport L (.inl p)) := h e (term_subset (.inl p) false he)
  rw [plaquetteSign, plaquetteSign,
    hh (p, false) (by simp [termSupport, AbelianFields.plaquetteSupport]),
    hh ((p.1 + 1, p.2), true) (by simp [termSupport, AbelianFields.plaquetteSupport]),
    hh ((p.1, p.2 + 1), false) (by simp [termSupport, AbelianFields.plaquetteSupport]),
    hh (p, true) (by simp [termSupport, AbelianFields.plaquetteSupport])]

private theorem image_star (p : 𝒱) :
    let A := 𝒊 (gaugeMatrix (Pi.mulSingle p (-1)))
    A.IsHermitian ∧ A ∈ supportedOperators 𝒳 (ℬ (p, true)) ∧ ‖A‖ ≤ 1 := by
  have heq : gaugeMatrix (Pi.mulSingle p (-1)) =
      flipMatrix (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle p (-1)) 1) := by
    ext g g'
    rw [gaugeMatrix_apply, flipMatrix_apply, rectangularTorus_self, gaugeAct_eq_mul, mul_comm]
  rw [heq]
  refine image_flip (D := ℬ (p, true))
    (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle p (-1)) 1) ?_
  intro e he
  have hn : e ∉ termSupport L (.inr p) := fun h ↦ he (term_subset (.inr p) true h)
  simp only [termSupport, Sum.elim_inr, AbelianFields.starSupport, mem_insert, mem_singleton,
    not_or] at hn
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hn
  rw [AbelianFields.gaugeAct_single]
  simp [h₁, h₂, h₃, h₄]

private theorem image_X (e : ℰ) :
    let A := 𝒊 (flipMatrix (Pi.mulSingle e (-1)))
    A.IsHermitian ∧ A ∈ supportedOperators 𝒳 (ℬ e) ∧ ‖A‖ ≤ 1 := by
  apply image_flip
  intro f hf
  exact Pi.mulSingle_eq_of_ne (show f ≠ e from fun h ↦ hf
    (mem_filter.mpr ⟨mem_univ _, by rw [h, AbelianDuality.torusDist_self]; decide⟩)) _

private theorem image_Z (e : ℰ) :
    let A := 𝒊 (linkZMatrix e)
    A.IsHermitian ∧ A ∈ supportedOperators 𝒳 (ℬ e) ∧ ‖A‖ ≤ 1 := by
  exact image_sign (D := ℬ e) (fun g ↦ g e) fun _ _ h ↦
    h e (mem_filter.mpr ⟨mem_univ _, by rw [AbelianDuality.torusDist_self]; decide⟩)

private theorem smul_supported {D : Finset ℰ} {A : Matrix 𝒞 𝒞 ℂ}
    (h : A ∈ supportedOperators 𝒳 D) (t : ℝ) :
    t • A ∈ supportedOperators 𝒳 D := by
  exact (supportedOperators 𝒳 D).smul_mem h (t : ℂ)

private theorem exists_static (b J : ℝ) :
    ∃ a : ℰ → Matrix 𝒞 𝒞 ℂ,
      (∑ e, a e) = (-J) • (∑ p : 𝒱, 𝒊 (gaugeMatrix (Pi.mulSingle p (-1)))) +
        (-b) • (∑ p : 𝒱, 𝒊 (diagonal fun g ↦ sgnR (plaquetteSign g p))) ∧
      ∀ e, (a e).IsHermitian ∧ a e ∈ supportedOperators 𝒳 (ℬ e) ∧ ‖a e‖ ≤ |b| + |J| := by
  let a := fun e : ℰ ↦ if e.2 then (-J) • 𝒊 (gaugeMatrix (Pi.mulSingle e.1 (-1)))
    else (-b) • 𝒊 (diagonal fun g ↦ sgnR (plaquetteSign g e.1))
  refine ⟨a, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, smul_sum, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.sum_bool]
    rfl
  · rintro ⟨p, _ | _⟩
    · obtain ⟨hh, hm, hn⟩ := image_plaquette p
      refine ⟨hh.smul (star_trivial (-b)), smul_supported hm _, ?_⟩
      simp only [a, Bool.false_eq_true, ite_false, norm_smul, norm_neg, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg b) hn).trans (le_add_of_nonneg_right (abs_nonneg J))
    · obtain ⟨hh, hm, hn⟩ := image_star p
      refine ⟨hh.smul (star_trivial (-J)), smul_supported hm _, ?_⟩
      simp only [a, ite_true, norm_smul, norm_neg, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg J) hn).trans (le_add_of_nonneg_left (abs_nonneg b))

private theorem exists_linear (κ s : ℝ) :
    ∃ f : ℰ → Matrix 𝒞 𝒞 ℂ,
      (∑ e, f e) = κ • ((Fintype.card ℰ : ℝ) • (1 : Matrix 𝒞 𝒞 ℂ) -
        ∑ e : ℰ, 𝒊 (flipMatrix (Pi.mulSingle e (-1)))) - s • (∑ e : ℰ, 𝒊 (linkZMatrix e)) ∧
      ∀ e, (f e).IsHermitian ∧ f e ∈ supportedOperators 𝒳 (ℬ e) ∧ ‖f e‖ ≤ 2 * |κ| + |s| := by
  let f := fun e : ℰ ↦
    κ • (1 - 𝒊 (flipMatrix (Pi.mulSingle e (-1)))) - s • 𝒊 (linkZMatrix e)
  refine ⟨f, ?_, ?_⟩
  · unfold f
    rw [sum_sub_distrib, ← smul_sum, ← smul_sum, sum_sub_distrib, sum_const, card_univ,
      Nat.cast_smul_eq_nsmul]
  · intro e
    obtain ⟨hX, hXm, hXn⟩ := image_X e
    obtain ⟨hZ, hZm, hZn⟩ := image_Z e
    refine ⟨((isHermitian_one.sub hX).smul (star_trivial κ)).sub (hZ.smul (star_trivial s)),
      sub_mem (smul_supported (sub_mem (one_mem _) hXm) _) (smul_supported hZm _), ?_⟩
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm 2]
    apply add_le_add _ (mul_le_of_le_one_right (abs_nonneg _) hZn)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith

private theorem fieldMatrix_path_eq (b J κ s t : ℝ) :
    -((fieldMatrix L (t * κ) b J (t * s)).map ((↑) : ℝ → ℂ)) =
      ((-J) • (∑ p : 𝒱, 𝒊 (gaugeMatrix (Pi.mulSingle p (-1)))) +
        (-b) • (∑ p : 𝒱, 𝒊 (diagonal fun g ↦ sgnR (plaquetteSign g p)))) +
      t • (κ • ((Fintype.card ℰ : ℝ) • (1 : Matrix 𝒞 𝒞 ℂ) -
        ∑ e : ℰ, 𝒊 (flipMatrix (Pi.mulSingle e (-1)))) - s • (∑ e : ℰ, 𝒊 (linkZMatrix e))) := by
  have hd : (diagonal (diagonalPart b (t * s)) : Matrix 𝒞 𝒞 ℝ) =
      b • (∑ p : 𝒱, diagonal fun g ↦ sgnR (plaquetteSign g p)) +
        (t * s) • (∑ e, linkZMatrix e) := by
    ext g g'
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, linkZMatrix,
      diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [diagonalPart]
  have h1 : 𝒊 (1 : Matrix 𝒞 𝒞 ℝ) = 1 := map_one Complex.ofRealHom.mapMatrix
  change -𝒊 (fieldMatrix L (t * κ) b J (t * s)) = _
  rw [fieldMatrix, chargedMatrix_add_eq, hd, flipPart]
  simp only [map_sub, map_add, map_smul, map_sum, h1]
  module

/-- For all `b`, `J`, `κ₀`, `s₀` there is `B > 0` such that for all `L` and all fields
`0 ≤ κ ≤ κ₀`, `0 ≤ s ≤ s₀` the matrices `-fieldMatrix` along the straight path `(tκ, ts)`,
`0 ≤ t ≤ 1`, are sums over the links of Hermitian terms supported on balls of radius two, with
norms at most `B` and Lipschitz constant `B` in `t`. One may take
`B = 1 + |b| + |J| + 2|κ₀| + |s₀|`. -/
theorem exists_uniform_fieldMatrix_path (b J κ₀ s₀ : ℝ) :
    ∃ B > (0 : ℝ), ∀ (L : ℕ) [NeZero L], ∀ κ ∈ Set.Icc 0 κ₀, ∀ s ∈ Set.Icc 0 s₀,
      ∃ h : ℝ → ((ZMod L × ZMod L) × Bool) →
          Matrix ((ZMod L × ZMod L) × Bool → ℤˣ) ((ZMod L × ZMod L) × Bool → ℤˣ) ℂ,
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (∑ i, h t i) = -((fieldMatrix L (t * κ) b J (t * s)).map ((↑) : ℝ → ℂ)) ∧
          (∀ i, (h t i).IsHermitian ∧ h t i ∈ supportedOperators (fun _ ↦ ℤˣ)
            (univ.filter fun j ↦ AbelianDuality.torusDist i.1 j.1 ≤ 2) ∧ ‖h t i‖ ≤ B) ∧
          ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, ‖h t i - h u i‖ ≤ B * |t - u| := by
  refine ⟨1 + |b| + |J| + 2 * |κ₀| + |s₀|, by positivity, fun L _ κ hκ s hs ↦ ?_⟩
  obtain ⟨a, ha, ha'⟩ := exists_static (L := L) b J
  obtain ⟨f, hf, hf'⟩ := exists_linear (L := L) κ s
  have hκ' : |κ| ≤ |κ₀| := by rw [abs_of_nonneg hκ.1]; exact hκ.2.trans (le_abs_self _)
  have hs' : |s| ≤ |s₀| := by rw [abs_of_nonneg hs.1]; exact hs.2.trans (le_abs_self _)
  refine ⟨fun t i ↦ a i + t • f i, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [sum_add_distrib, ← smul_sum, ha, hf, fieldMatrix_path_eq]
  · intro i
    obtain ⟨h₁, h₂, h₃⟩ := ha' i
    obtain ⟨h₄, h₅, h₆⟩ := hf' i
    refine ⟨h₁.add (h₄.smul (star_trivial t)), add_mem h₂ (smul_supported h₅ t), ?_⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [mul_le_of_le_one_left (norm_nonneg (f i)) ht.2]
  · intro u _ i
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hf' i).2.2.trans
      (by linarith [abs_nonneg b, abs_nonneg J])) (abs_nonneg _)

end LGT.Z2
