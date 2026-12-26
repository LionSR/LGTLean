/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MasslessVacua

/-!
# A lower bound of the Hamiltonian of massless quarks by the energy of the walls

Let `H = a ∑_e E_e² + ∑_i t_i` be the Hamiltonian with one species of massless fermions on a finite
connected lattice with two colours at strong coupling, as in
`LGT.YangMills.IsLinkBasis.exists_vacua_of_isQuarkModel`, and `u₀ = ∑_b h_b` the electric energy
plus the energy `J w_e` of the walls (`LGT.YangMills.MatterSites.patternEnergy`). There are a
unitary operator `U` that is nearly local and preserves the gauge-invariant states, and a number
`E₀`, with

`⟨ψ, H ψ⟩ ≥ (E₀ - δ) ‖ψ‖² + (1 - B w) ⟨U ψ, u₀ U ψ⟩`

for every gauge-invariant `ψ` in the domain of `H`
(`LGT.YangMills.IsLinkBasis.exists_relative_bound`), and a gauge-invariant unit vector `χ` with
`‖H χ - E₀ χ‖ ≤ δ`, where `δ` is exponentially small in the number of vertices. In contrast to the
theorem on the gap this is a bound for all states, for example for those of a positive density of
walls and of electric flux. It is the input of the bounds at positive temperature
(`LGTLean/Examples/MasslessThermal.lean`).

*Proof.* `U = U₂ U₁`, where `U₁` removes the flux
(`LGT.YangMills.MatterSites.IsQuarkModel.exists_wall_form_of_le`) and `U₂` makes the remaining local
terms diagonal with respect to the patterns (`LGT.PatternGap.exists_transform`).
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites RepFunctions GaugeSystem

/-- **The relative bound of the Hamiltonian of massless quarks.** The setting is that of
`LGT.YangMills.IsLinkBasis.exists_vacua_of_isQuarkModel`, without the condition on the energies of
the configurations. Let `j = θ²/(a C)`, `J = N j`, `u₀ = ∑_b h_b` the energy of
`LGT.YangMills.MatterSites.patternEnergy`, `y = 6 (|E| + |V|) e^{-κ₀ |V|/2}` and
`τ = termConstant · θ / a`. There are a unitary operator `U` and a number `E₀` such that

* `U` preserves the gauge-invariant states;
* `(1 - B w) ⟨U ψ, u₀ U ψ⟩ ≤ ⟨ψ, H ψ⟩ - E₀ ‖ψ‖² + (y j / 2) ‖ψ‖²` for all gauge-invariant `ψ` in the
  domain of `H`;
* there is a gauge-invariant unit vector `χ` with `‖H χ - E₀ χ‖ ≤ y j / 2`;
* `‖U A - A U‖ ≤ (B w + 8 τ) |X₀| ‖A‖` for every bounded function `A` of the states of the sites in
  `X₀`. -/
theorem IsLinkBasis.exists_relative_bound {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {M : ℕ} {u₀ : κ → ℝ} (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ w₀ B : ℝ, 0 < w₀ ∧ 0 ≤ B ∧ B * w₀ ≤ 1 ∧ ∀ {V E P : Type*} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype P] [Nontrivial V] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {s : V → Bool}
      {u : Bool → E → κ → ℝ} {J j a C θ K w τ δ : ℝ} {k d : ℕ}
      {Cj : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} (r : V ↪ ℕ),
      IsQuarkModel n T plaq o ev (fun _ ↦ a) u C (a * c / 4) → (∀ e k, u true e k = a * u₀ k) →
      (∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
        Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g)) →
      (∀ e, s (Λ.dst e) = !s (Λ.src e)) →
      (∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A) →
      (∀ p, (plaq p).2.steps.length = 4) → IsConjugationOp o u Cj →
      (∀ i, Commute Cj (quarkTerm b Λ plaq β t r i)) →
      0 < a → 0 < θ → (∀ e, ‖t e‖ = θ) → (∀ p, ‖β p‖ ≤ K * θ) → 1 ≤ K →
      (∀ i, (quarkSites Λ plaq i).card ≤ k) →
      (∀ s, (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ d) →
      wallConstant (Fintype.card n) M k d c C K κ₀ * θ ≤ w * a → w ≤ 1 → w ≤ w₀ →
      J = Fintype.card n * θ ^ 2 / (a * C) → j = θ ^ 2 / (a * C) → j ≤ a * c / 4 →
      δ = 3 * j * Fintype.card (E ⊕ V) * Real.exp (-(κ₀ / 2 * Fintype.card V)) →
      τ = termConstant (Fintype.card n) M k d c K κ₀ * (θ / a) →
      ∃ (U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) (E₀ : ℝ),
        U ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) ∧
        (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
          U ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
            o ∅) ∧
        (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
          ∀ φ : ConfigL2 (E ⊕ V) (κ × Finset n),
          (∀ x, φ x = MatterLattice.latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x * ψ x) →
          Summable (fun x ↦ (∑ i, patternEnergy Λ o u J (a * c / 4) i x) * ‖U ψ x‖ ^ 2) ∧
          (1 - B * w) * ∑' x, (∑ i, patternEnergy Λ o u J (a * c / 4) i x) * ‖U ψ x‖ ^ 2 ≤
            (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re - E₀ * ‖ψ‖ ^ 2 +
              δ * ‖ψ‖ ^ 2) ∧
        (∃ χ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
          ‖χ‖ = 1 ∧ ∃ φ : ConfigL2 (E ⊕ V) (κ × Finset n), ‖φ‖ ≤ δ ∧
          ∀ x, MatterLattice.latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x * χ x +
            (∑ i, quarkTerm b Λ plaq β t r i) χ x = E₀ * χ x + φ x) ∧
        ∀ (X₀ : Finset (E ⊕ V)) (f : (E ⊕ V → κ × Finset n) → ℂ)
          (A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)),
          (∀ ψ x, A ψ x = f x * ψ x) → (∀ x y, (∀ s ∈ X₀, x s = y s) → f x = f y) →
          ‖U * A - A * U‖ ≤ (B * w + 8 * τ) * X₀.card * ‖A‖ := by
  obtain ⟨w₀, B, hw₀, hB, hBw, H⟩ := exists_transform hκ
  refine ⟨w₀, B, hw₀, hB, hBw.trans (by norm_num), ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq β t s u J j a C θ K w τ δ k d Cj r hm hut htr hs hconn hp
    hCj hCt ha hθ ht hβ hK hk hd hwall hw1 hw hJ hj hje hδ hτ
  classical
  let _ := rankOrder r
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hC := hm.flux_pos
  have hj0 : 0 < j := by rw [hj]; positivity
  have hJ0 : 0 < J := by rw [hJ]; positivity
  have hJN : J / Fintype.card n = j := by rw [hJ, hj]; field_simp
  have hE : IsPatternEnergy n o u J (a * c / 4) (a * c / 4) :=
    ⟨hm.vacuum, hm.le_electric, hJ0, hJN.trans_le hje, hJN.trans_le hje⟩
  have hne : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by
    have h1 := hs e
    rw [← h] at h1
    cases h2 : s (Λ.src e) <;> simp [h2] at h1
  obtain ⟨U₁, Q, W, v, E', hW, hWs, hWw, hU₁eq, hQx, hU₁F, -, hU₁N⟩ :=
    hm.exists_wall_form_of_le (Ji := a * c / 4) hb hc hUl r hu hM hut htr hQ hne hp hCj hCt ha hθ ht
      hβ hK le_rfl hk hd hκ.le hw1 hwall
  rw [← hJ] at hW hQx hU₁F hU₁N
  rw [← hτ] at hU₁N
  have hw0 : 0 ≤ w := by
    have h1 : 0 ≤ wallConstant (Fintype.card n) M k d c C K κ₀ := by
      have h2 := termConstant_nonneg (Fintype.card n) M k d κ₀ hc (zero_le_one.trans hK)
      rw [wallConstant]
      positivity
    exact nonneg_of_mul_nonneg_left ((mul_nonneg h1 hθ.le).trans hwall) ha
  set F := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅
    with hF
  set 𝒞 := symmetricSpace (patternEnergy Λ o u J (a * c / 4)) (patternSupport Λ)
    (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
      (energySymmetries b Λ o Cj) with h𝒞
  have h𝒲 := isEnergySymmetry_of_mem (Λ := Λ) hl hr hU htr hCj
  have hspace := hCj.isPatternSpace hE h𝒲 (Set.mem_insert _ _) hs hconn (fockSign V n) r
  have h𝒞W : ∀ X, ∀ O ∈ 𝒞 X, ∀ U ∈ energySymmetries b Λ o Cj, Commute U O := fun X O hO U hU' ↦ by
    by_cases hX : X ∈ linkSupports Λ
    · exact ((mem_symmetricSpace hX).1 hO).2.2 U hU'
    · rw [eq_zero_of_mem_symmetricSpace hX hO]
      exact Commute.zero_right _
  have h𝒞F : ∀ X, ∀ O ∈ 𝒞 X, ∀ ψ ∈ F, O ψ ∈ F := fun X O hO ψ hψ ↦
    apply_mem_physicalSubspace hl hr hU (h𝒞W X O hO) hψ
  obtain ⟨U₂, E₂, hU₂, hU₂F, hlow, hform, -, hU₂N⟩ := H (hE.div_pos) Fintype.card_pos
    hE.eq_zero_or_le patternSupport_nonempty hspace hW hWs hWw hw0 hw
  rw [hJN] at hlow hform
  have hFc : IsClosed (F : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_physicalSubspace
  have hU₁u := hU₁eq.mem_unitary
  have h11 : ∀ ψ, U₁ (star U₁ ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU₁u).2
  have h12 : ∀ ψ, star U₁ (U₁ ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU₁u).1
  have h21 : ∀ ψ, U₂ (star U₂ ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU₂).2
  have hin : ∀ ψ φ, ⟪U₁ ψ, U₁ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun ψ φ ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg _ (h12 φ)
  have hn₁ : ∀ ψ, ‖U₁ ψ‖ = ‖ψ‖ := fun ψ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hin]
  -- the electric energy of a gauge-invariant state
  have hlat : ∀ ψ ∈ F, ∀ x, ((MatterLattice.latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x : ℝ) : ℂ) *
      ψ x = ((∑ i, patternEnergy Λ o u 0 (a * c / 4) i x : ℝ) : ℂ) * ψ x := fun ψ hψ x ↦ by
    by_cases hx : ψ x = 0
    · rw [hx, mul_zero, mul_zero]
    congr 2
    have h3 : ∀ s, patternEnergy Λ o u 0 (a * c / 4) (.inr s) x = 0 := fun s ↦
      ite_eq_left (by_contra fun h0 ↦ hx (hψ.2 x s h0))
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (E ⊕ V)))
      (fun s _ ↦ h3 s), add_zero, Fintype.sum_prod_type, MatterLattice.latticeEnergy,
      Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fintype.sum_bool, ← hm.add_eq]
    change _ = u true e _ + (u false e _ + 0 * _)
    ring
  refine ⟨U₂ * U₁, E₂ + E', mul_mem hU₂ hU₁u, fun ψ hψ ↦ ?_, fun ψ hψ φ hφ ↦ ?_, ?_,
    fun X₀ f A hA hf ↦ ?_⟩
  · exact hU₂F F hFc h𝒞F _ (hU₁F F hFc h𝒞F ψ hψ)
  · -- the lower bound
    have h1 := hU₁eq.isConjugate ψ φ fun x ↦ (hφ x).trans (hlat ψ hψ x)
    set χ := U₁ ψ with hχ
    set ζ : ConfigL2 (E ⊕ V) (κ × Finset n) :=
      U₁ (φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ) - (∑ X, W X) χ - (E' : ℂ) • χ with hζ
    have h2 : ∀ x, ζ x = (∑ i, patternEnergy Λ o u J (a * c / 4) i x : ℝ) * χ x := fun x ↦ by
      have h3 : U₁ (φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ) x =
          (∑ i, patternEnergy Λ o u 0 (a * c / 4) i x : ℝ) * χ x +
            ((∑ X, W X) χ x + Q χ x) := by
        rw [map_add]
        exact h1 x
      rw [hQx] at h3
      change U₁ (φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ) x - (∑ X, W X) χ x - E' * χ x = _
      rw [h3]
      push_cast
      ring
    obtain ⟨h3, h4⟩ := hform χ ζ h2
    refine ⟨h3, h4.trans (le_of_eq ?_)⟩
    have h5 : ζ + (∑ X, W X) χ = U₁ (φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ) - (E' : ℂ) • χ := by
      rw [hζ]; abel
    have h6 : (⟪χ, (E' : ℂ) • χ⟫_ℂ).re = E' * ‖ψ‖ ^ 2 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hχ, hn₁]
      change ((E' : ℂ) * ((‖ψ‖ : ℝ) : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h5, inner_sub_right, Complex.sub_re, h6, hχ, hin, hn₁, hδ]
    ring
  · -- the approximate eigenvector
    set p : E ⊕ V → κ × Finset n := pattern o s with hp'
    set ψ₂ := star U₂ (ketL2 p) with hψ₂
    obtain ⟨φ₂, hφ₂, h1⟩ := hlow ψ₂ fun x ⟨i, hi⟩ ↦ by
      rw [hψ₂, h21, ketL2_apply, ite_eq_right]
      rintro rfl
      exact hi (hE.pattern_eq_zero hs i)
    have hn2 : ‖ψ₂‖ = 1 := (norm_star_apply (Unitary.mem_iff.1 hU₂).2 _).trans (by
      rw [@norm_eq_sqrt_re_inner ℂ, inner_ketL2, ketL2_apply]; simp)
    have hψ₂F : ψ₂ ∈ F := star_apply_mem_of_forall hspace.star_mem hU₂F hFc h𝒞F _
      (ketL2_pattern_mem_physicalSubspace hl hr hU hdet hb.vacuum _)
    have hχF : star U₁ ψ₂ ∈ F := star_apply_mem_of_forall hspace.star_mem hU₁F hFc h𝒞F _ hψ₂F
    have hn₁' := norm_star_apply (Unitary.mem_iff.1 hU₁u).2
    refine ⟨star U₁ ψ₂, hχF, (hn₁' _).trans hn2, star U₁ φ₂, ?_, fun x ↦ ?_⟩
    · rw [hn₁', hδ]
      rw [hn2, mul_one] at hφ₂
      exact hφ₂
    · set ξ : ConfigL2 (E ⊕ V) (κ × Finset n) :=
        ((E₂ + E' : ℝ) : ℂ) • ψ₂ + φ₂ - (∑ X, W X + Q) ψ₂ with hξ
      have h2 : ∀ x, ξ x = (∑ i, patternEnergy Λ o u 0 (a * c / 4) i x : ℝ) * ψ₂ x := fun x ↦ by
        have h3 := h1 x
        change ((E₂ + E' : ℝ) : ℂ) * ψ₂ x + φ₂ x - ((∑ X, W X) ψ₂ x + Q ψ₂ x) = _
        rw [hQx]
        push_cast at h3 ⊢
        linear_combination -h3
      have h3 := hU₁eq.star_apply h2 x
      rw [hξ, sub_add_cancel, map_add, map_smul] at h3
      rw [hlat _ hχF]
      exact h3
  · refine (hU₂N.mul hU₁N (norm_le_one_of_mem_unitary hU₁u) (norm_le_one_of_mem_unitary hU₂)
      X₀ A fun X hX O hO ↦ ?_).trans (le_of_eq (by ring))
    exact (commute_of_diagonal r hA hf (Finset.disjoint_iff_inter_eq_empty.2
      ((Finset.inter_comm _ _).trans (Finset.not_nonempty_iff_eq_empty.1 hX))) hO).symm

end YangMills

end LGT

end
