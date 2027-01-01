/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternMassTerms
import LGTLean.Examples.PatternVacua
import LGTLean.Reduction.VacuumDensity

/-!
# The filling of a vertex in a state of low energy

For a two-colouring `s` of a lattice let `δ_v` be the number of the holes at `v` if `s v`, and that
of the fermions otherwise (`LGT.YangMills.MatterSites.defect`); `δ_v = 0` at all vertices for the
filling of one sublattice.

`LGT.YangMills.MatterSites.IsPatternEnergy.tsum_defect_le`: **the mean of `δ_v / N` is small in
every state that two successive transformations, one nearly local and the other quasi-local, bring
to a state of low energy.** This is `LGT.PatternGap.tsum_density_le` for the density at a vertex.
-/

open ManyBody LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {n : Type*} [Fintype n] {κ V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] {Λ : Lattice V E}

/-- The energies inside a set of sites are at most four for each site. -/
theorem card_massSupport_le (X : Finset (E ⊕ V)) :
    ((Finset.univ.filter fun b ↦ massSupport Λ b ⊆ X).card : ℝ) ≤ 4 * X.card := by
  have h1 : (Finset.univ.filter fun b ↦ massSupport Λ b ⊆ X).card =
      (Finset.univ.filter fun b ↦ patternSupport Λ b ⊆ X).card + (supportVertices X).card := by
    rw [supportVertices, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      Fintype.sum_sum_type]
    refine congrArg _ (Finset.sum_congr rfl fun v _ ↦ if_congr ?_ rfl rfl)
    exact Finset.singleton_subset_iff
  have h2 : ((supportVertices X).card : ℝ) ≤ X.card := by exact_mod_cast card_supportVertices_le X
  rw [h1, Nat.cast_add]
  linarith [card_patternSupport_le (Λ := Λ) X]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The wrong fermions and holes for the opposite colouring. -/
theorem defect_xor (s : V → Bool) (f : Bool) (v : V) (x : E ⊕ V → κ × Finset n) :
    defect (fun v ↦ s v ^^ f) v x =
      if f then (Fintype.card n : ℝ) - defect s v x else defect s v x := by
  rw [defect, defect]
  cases f <;> cases s v <;> simp

variable [LinearOrder n] [Nonempty n] {o : κ} {u : Bool → E → κ → ℝ} {J Ji Je m : ℝ} {s : V → Bool}
  {𝒲 : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
  {C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
  {q : V → Finset n → ℂ} {r : V ↪ ℕ}

/-- **The filling of a vertex**, from the mean of `δ_v / N` in the state `U₂ χ` and the mean of
every single energy there. The energy of the whole state may be large. -/
theorem IsPatternEnergy.tsum_defect_le_of_local [Nontrivial V] (hE : IsPatternEnergy n o u J Ji Je)
    (h𝒲 : ∀ U ∈ 𝒲, IsNumberSymmetry o u U) (hC : IsConjugationOp o u C)
    (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    (hm : 0 < m) {U₁ U₂ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {c c' ρ t D M₀ : ℝ} (hc : 0 ≤ c) (hc' : 0 < c') (hρ : 0 ≤ ρ) (ht : 0 ≤ t)
    (hU₂ : U₂ ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)))
    (hQ : IsQuasiLocal (massEnergy Λ o u J Ji m s) (massSupport Λ) (J / Fintype.card n)
      (massSpace Λ o u J Ji q r 𝒲 C) c c' ρ U₂)
    (hU₁ : U₁ ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)))
    {B : Type*} {h : B → (E ⊕ V → κ × Finset n) → ℝ} {I : B → Finset (E ⊕ V)}
    {𝒮 : Set (Finset (E ⊕ V))}
    {𝒲₁ : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
    (hN : letI := rankOrder r
      IsNearlyLocal (symmetricSpace h I (vertexParity (E := E) (κ := κ) q ∅) vertexRel 𝒮 𝒲₁) t U₁)
    {χ : ConfigL2 (E ⊕ V) (κ × Finset n)} (hχ : ‖χ‖ = 1)
    (hD0 : 0 ≤ D)
    (hbs : ∀ b, Summable fun x ↦ massEnergy Λ o u J Ji m s b x * ‖U₂ χ x‖ ^ 2)
    (hD : ∀ b, ∑' x, massEnergy Λ o u J Ji m s b x * ‖U₂ χ x‖ ^ 2 ≤ D) (f : Bool) (v : V)
    (hM : ∑' x, defect (fun v ↦ s v ^^ f) v x / Fintype.card n * ‖U₂ χ x‖ ^ 2 ≤ M₀) :
    ∑' x, defect (fun v ↦ s v ^^ f) v x / Fintype.card n * ‖star U₁ χ x‖ ^ 2 ≤ M₀ +
      ρ * Real.exp (c * 3) * (4 * D / (c' * (J / Fintype.card n)) + 1) + t := by
  classical
  let _ := rankOrder r
  have hN0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hJ := hE.div_pos
  have hCC := Unitary.mem_iff.1 hC.mem_unitary
  have hspace := hE.isVacuumSpace (Λ := Λ) (q := q) (r := r) h𝒲 hC hs hconn hm
  have hpos : ∀ (b : (E × Bool ⊕ (E ⊕ V)) ⊕ V) (x : E ⊕ V → κ × Finset n),
      0 ≤ massEnergy Λ o u J Ji m s b x := by
    rintro (b | v) x
    exacts [hE.nonneg b x, mul_nonneg hm.le (defect_nonneg v x)]
  set s' : V → Bool := fun v ↦ s v ^^ f with hs'
  have hg0 : ∀ x : E ⊕ V → κ × Finset n, 0 ≤ defect s' v x / Fintype.card n := fun x ↦
    div_nonneg (defect_nonneg v x) hN0.le
  have hg1 : ∀ x : E ⊕ V → κ × Finset n, defect s' v x / Fintype.card n ≤ 1 := fun x ↦
    (div_le_one hN0).2 (defect_le v x)
  have hb1 : ∀ x : E ⊕ V → κ × Finset n, |defect s' v x / Fintype.card n| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hg0 x)]; exact hg1 x
  have hb2 : ∀ x : E ⊕ V → κ × Finset n, |((x (.inr v)).2.card / Fintype.card n : ℝ)| ≤ 1 :=
    fun x ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one hN0).2 (by exact_mod_cast (x (.inr v)).2.card_le_univ)
  set A := mulOp (fun x : E ⊕ V → κ × Finset n ↦ defect s' v x / Fintype.card n) 1 hb1 with hAdef
  have hA : ∀ ψ x, A ψ x = ((defect s' v x / Fintype.card n : ℝ) : ℂ) * ψ x := fun ψ x ↦
    mulOp_apply _ _ _ _ _
  set A' := mulOp (fun x : E ⊕ V → κ × Finset n ↦ ((x (.inr v)).2.card / Fintype.card n : ℝ)) 1 hb2
    with hAdef'
  have hA' : ∀ ψ x, A' ψ x = (((x (.inr v)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x := fun ψ x ↦
    mulOp_apply _ _ _ _ _
  have hAA' : A = A' ∨ A = 1 - A' := by
    cases hsv : s' v
    · refine .inl (ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_))
      rw [hA, hA', defect, hsv, ite_eq_right Bool.false_ne_true]
    · refine .inr (ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_))
      change _ = ψ x - A' ψ x
      rw [hA, hA', defect, hsv, ite_eq_left rfl, sub_div, div_self hN0.ne']
      push_cast
      ring
  obtain ⟨e, he⟩ := exists_link_of_connected hconn v
  have hv : (.inr v : E ⊕ V) ∈ hopSites Λ e := inr_mem_hopSites.2 he
  have hmem : A ∈ massSpace Λ o u J Ji q r 𝒲 C (hopSites Λ e) := by
    have h1 := hspace.diagonal_mul (hopSites Λ e) 1
      (one_mem_massSpace hCC.2 (hopSites_mem_linkSupports e)) A
      (fun l ↦ ((if f then 1 - l (.inr v) / (m * Fintype.card n) else
        l (.inr v) / (m * Fintype.card n) : ℝ) : ℂ)) fun ψ x ↦ by
        rw [hA, massLabel_inr, ite_eq_left hv, mul_div_mul_left _ _ hm.ne', hs', defect_xor]
        cases f
        · rfl
        · simp only [ite_true, sub_div, div_self hN0.ne']
    rwa [mul_one] at h1
  refine (tsum_density_le_of_local (k := 3) (q := 4) hJ hpos hc hc' hρ ht (by norm_num)
    card_massSupport_le hU₂ hQ hU₁ hN hA hg0 hg1 ⟨_, hv⟩ Finset.card_le_three hmem (e := .inr v)
    (fun X hX O hO ↦ ?_) hχ hD0 hbs hD hM).trans (le_of_eq (by norm_num))
  have h1 := (commute_density r hA' hX hO).symm
  rcases hAA' with h2 | h2 <;> rw [h2]
  exacts [h1, (Commute.one_right O).sub_right h1]

/-- **The filling of a vertex in a state of low energy.** Let `U₂ χ` have at most the energy `D`,
and let the energy be at least `Δ₀` on the configurations of `U₂ χ` other than one of the two
fillings of the sublattices, `s` for `f = false` and the opposite one for `f = true`. Then the mean
of `δ_v / N` for this filling in the state `U₁* χ` is at most `D / Δ₀`, up to the sizes `ρ` and
`t` of the two transformations. -/
theorem IsPatternEnergy.tsum_defect_le [Nontrivial V] (hE : IsPatternEnergy n o u J Ji Je)
    (h𝒲 : ∀ U ∈ 𝒲, IsNumberSymmetry o u U) (hC : IsConjugationOp o u C)
    (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    (hm : 0 < m) {U₁ U₂ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {c c' ρ t D Δ₀ : ℝ} (hc : 0 ≤ c) (hc' : 0 < c') (hρ : 0 ≤ ρ) (ht : 0 ≤ t)
    (hU₂ : U₂ ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)))
    (hQ : IsQuasiLocal (massEnergy Λ o u J Ji m s) (massSupport Λ) (J / Fintype.card n)
      (massSpace Λ o u J Ji q r 𝒲 C) c c' ρ U₂)
    (hU₁ : U₁ ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)))
    {B : Type*} {h : B → (E ⊕ V → κ × Finset n) → ℝ} {I : B → Finset (E ⊕ V)}
    {𝒮 : Set (Finset (E ⊕ V))}
    {𝒲₁ : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
    (hN : letI := rankOrder r
      IsNearlyLocal (symmetricSpace h I (vertexParity (E := E) (κ := κ) q ∅) vertexRel 𝒮 𝒲₁) t U₁)
    {χ : ConfigL2 (E ⊕ V) (κ × Finset n)} (hχ : ‖χ‖ = 1)
    (hsum : Summable fun x ↦ (∑ b, massEnergy Λ o u J Ji m s b x) * ‖U₂ χ x‖ ^ 2)
    (hD : ∑' x, (∑ b, massEnergy Λ o u J Ji m s b x) * ‖U₂ χ x‖ ^ 2 ≤ D) (hΔ₀ : 0 < Δ₀)
    (f : Bool) (hgap : ∀ x, U₂ χ x ≠ 0 → x ≠ pattern o (fun v ↦ s v ^^ f) →
      Δ₀ ≤ ∑ b, massEnergy Λ o u J Ji m s b x) (v : V) :
    ∑' x, defect (fun v ↦ s v ^^ f) v x / Fintype.card n * ‖star U₁ χ x‖ ^ 2 ≤ D / Δ₀ +
      ρ * Real.exp (c * 3) * (4 * D / (c' * (J / Fintype.card n)) + 1) + t := by
  classical
  have hN0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hpos : ∀ (b : (E × Bool ⊕ (E ⊕ V)) ⊕ V) (x : E ⊕ V → κ × Finset n),
      0 ≤ massEnergy Λ o u J Ji m s b x := by
    rintro (b | v) x
    exacts [hE.nonneg b x, mul_nonneg hm.le (defect_nonneg v x)]
  have hE0 : ∀ x : E ⊕ V → κ × Finset n, 0 ≤ ∑ b, massEnergy Λ o u J Ji m s b x := fun x ↦
    Finset.sum_nonneg fun b _ ↦ hpos b x
  have hD0 : 0 ≤ D := (tsum_nonneg fun x ↦ mul_nonneg (hE0 x) (sq_nonneg _)).trans hD
  have hle : ∀ b x, massEnergy Λ o u J Ji m s b x * ‖U₂ χ x‖ ^ 2 ≤
      (∑ b, massEnergy Λ o u J Ji m s b x) * ‖U₂ χ x‖ ^ 2 := fun b x ↦
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun b _ ↦ hpos b x) (Finset.mem_univ b))
      (sq_nonneg _)
  have hbs : ∀ b, Summable fun x ↦ massEnergy Λ o u J Ji m s b x * ‖U₂ χ x‖ ^ 2 := fun b ↦
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hpos b x) (sq_nonneg _)) (hle b) hsum
  refine hE.tsum_defect_le_of_local h𝒲 hC hs hconn hm hc hc' hρ ht hU₂ hQ hU₁ hN hχ hD0 hbs
    (fun b ↦ ((hbs b).tsum_le_tsum (hle b) hsum).trans hD) f v
    (tsum_mul_le_div hsum hD hΔ₀ hE0 (fun x ↦ div_nonneg (defect_nonneg v x) hN0.le)
      (fun x ↦ (div_le_one hN0).2 (defect_le v x)) fun x hx ↦ ?_)
  by_cases hxp : x = pattern o (fun v ↦ s v ^^ f)
  · refine .inl ?_
    rw [hxp, defect_pattern, zero_div]
  · exact .inr (hgap x hx hxp)

end MatterSites

end YangMills

end LGT

end
