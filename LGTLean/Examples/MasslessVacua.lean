/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternVacua
import LGTLean.Examples.PatternWallsUniform
import LGTLean.Reduction.PatternTransport

/-!
# Two vacua of massless quarks, for the original Hamiltonian

`LGT.YangMills.IsLinkBasis.exists_vacua_of_isQuarkModel` puts together

* the transformation of `H = a ∑_e E_e² + ∑_i t_i` to the energy of the walls with small local terms
  (`LGT.YangMills.MatterSites.IsQuarkModel.exists_wall_form_of_le`),
* the two low states in the transformed frame
  (`LGT.YangMills.IsLinkBasis.exists_vacua_of_isBoundedFamily`),
* the way back to `H` (`LGT.FluxTail.IsGappedGroundSpaceOn.of_isEquivalent`,
  `LGT.PatternGap.IsQuasiLocal.tsum_labelEnergy_le`, `LGT.PatternGap.IsNearlyLocal`),

with explicit bounds. `LGTLean/Examples/MasslessVacuaTorus.lean` chooses the constants.
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace FluxTail

variable {X ι : Type*} {d d' : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : ι → ℓ²(X, ℂ)} {E : ι → ℝ} {E₀ δ Δ : ℝ}

/-- The diagonal part matters only on the configurations that occur in `K`. -/
theorem IsGappedGroundSpaceOn.congr_diagonal (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ)
    (hd : ∀ ψ ∈ K, ∀ x, ψ x ≠ 0 → d x = d' x) : IsGappedGroundSpaceOn K d' T Ψ E E₀ δ Δ where
  mem := h.mem
  orthonormal := h.orthonormal
  eigen j x := by
    rw [← h.eigen j x]
    by_cases h0 : Ψ j x = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hd _ (h.mem j) x h0]
  le_energy := h.le_energy
  energy_le := h.energy_le
  gap y hy hfin h0 := by
    refine (h.gap y hy hfin h0).trans_eq (congrArg (· + _) (tsum_congr fun x ↦ ?_))
    by_cases h0 : y x = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · rw [hd y hy x h0]

/-- A bounded operator that preserves a closed space and its orthogonal complement: so does the
adjoint. -/
theorem star_mem_of_forall_mem {F : Submodule ℂ ℓ²(X, ℂ)} (hF : IsClosed (F : Set ℓ²(X, ℂ)))
    {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hU : ∀ ψ ∈ Fᗮ, U ψ ∈ Fᗮ) {ψ : ℓ²(X, ℂ)} (hψ : ψ ∈ F) :
    star U ψ ∈ F := by
  have : CompleteSpace F := hF.completeSpace_coe
  rw [← F.orthogonal_orthogonal, Submodule.mem_orthogonal']
  intro φ hφ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  exact (Submodule.mem_orthogonal _ _).1 (hU φ hφ) ψ hψ

theorem span_range_apply (U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (Ψ : ι → ℓ²(X, ℂ)) :
    Submodule.span ℂ (Set.range fun i ↦ U (Ψ i)) =
      (Submodule.span ℂ (Set.range Ψ)).map (U : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem inner_star_apply {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hU : U * star U = 1) (ψ φ : ℓ²(X, ℂ)) :
    ⟪star U ψ, star U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have h1 : U (star U φ) = φ := DFunLike.congr_fun hU φ
  nth_rw 1 [ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.adjoint_inner_left, h1]

theorem norm_star_apply {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hU : U * star U = 1) (ψ : ℓ²(X, ℂ)) :
    ‖star U ψ‖ = ‖ψ‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ ψ, inner_star_apply hU]

/-- A basis that diagonalizes `U A U*`, transformed back. -/
theorem exists_diagonal_of_conj [DecidableEq ι] {U A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hU : U * star U = 1) {φ : ι → ℓ²(X, ℂ)} {m : ι → ℝ} (hφ : Orthonormal ℂ φ)
    (hs : Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ))
    (hA : ∀ i j, ⟪φ i, (U * A * star U) (φ j)⟫_ℂ = if i = j then (m j : ℂ) else 0) :
    Orthonormal ℂ (fun i ↦ star U (φ i)) ∧
      Submodule.span ℂ (Set.range fun i ↦ star U (φ i)) =
        Submodule.span ℂ (Set.range fun i ↦ star U (Ψ i)) ∧
      ∀ i j, ⟪star U (φ i), A (star U (φ j))⟫_ℂ = if i = j then (m j : ℂ) else 0 := by
  refine ⟨⟨fun i ↦ (norm_star_apply hU _).trans (hφ.1 i), fun i j hij ↦
    (inner_star_apply hU _ _).trans (hφ.2 hij)⟩, ?_, fun i j ↦ ?_⟩
  · rw [span_range_apply, span_range_apply, hs]
  · rw [← hA i j]
    nth_rw 1 [ContinuousLinearMap.star_eq_adjoint]
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl

/-- The conjugate `U A U*` of a self-adjoint contraction `A` that `U` almost commutes with, and a
symmetry `Q` that commutes with `U`. -/
theorem conj_properties {U A Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hU : U * star U = 1)
    (hU' : star U * U = 1) (hA : IsSelfAdjoint A) {ε : ℝ} (hUA : ‖U * A - A * U‖ ≤ ε)
    (hUQ : U * Q = Q * U) (hAQ : A * Q = Q * (1 - A)) :
    IsSelfAdjoint (U * A * star U) ∧ ‖U * A * star U - A‖ ≤ ε ∧
      U * A * star U * Q = Q * (1 - U * A * star U) := by
  have hn : ‖star U‖ ≤ 1 := (star U).opNorm_le_bound zero_le_one fun ψ ↦ by
    rw [one_mul, norm_star_apply hU]
  have hUQ' : star U * Q = Q * star U := by
    calc star U * Q = star U * (Q * U) * star U := by rw [mul_assoc, mul_assoc, hU, mul_one]
      _ = star U * U * Q * star U := by rw [← hUQ]; simp only [mul_assoc]
      _ = Q * star U := by rw [hU', one_mul]
  refine ⟨by rw [IsSelfAdjoint, star_mul, star_mul, star_star, hA.star_eq, mul_assoc], ?_, ?_⟩
  · have h4 : U * A * star U - A = (U * A - A * U) * star U := by
      rw [sub_mul, mul_assoc A, hU, mul_one]
    rw [h4]
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ ε * 1 := mul_le_mul hUA hn (norm_nonneg _) ((norm_nonneg _).trans hUA)
      _ = ε := mul_one _
  · calc U * A * star U * Q = U * (A * Q) * star U := by
          rw [mul_assoc, hUQ']; simp only [mul_assoc]
      _ = U * Q * (1 - A) * star U := by rw [hAQ]; simp only [mul_assoc]
      _ = Q * (U * star U - U * A * star U) := by rw [hUQ]; noncomm_ring
      _ = _ := by rw [hU]

end FluxTail

namespace YangMills

open MatterSites RepFunctions GaugeSystem

/-- **Two vacua of massless quarks, with explicit bounds.** For a rate `κ₀ > 0` there are `w₀ > 0`
and `B ≥ 0` with the following property. Let `H = a ∑_e E_e² + ∑_i t_i` be the Hamiltonian with one
species of massless fermions on a finite connected lattice with two colours, `|t_e| = θ`,
`|β_p| ≤ K θ`, and let `wallConstant · θ ≤ w a` with `w ≤ w₀`, `w ≤ 1`. Let `j = θ²/(a C)`, and let
the energy of the patterns be at least `Δ₀ j` on the configurations other than the two patterns
that occur in gauge-invariant states. With `y = 6 (|E| + |V|) e^{-κ₀ |V|/2}`,
`ρ = e^{3 κ₀} (B w + 3 y)` and `τ = termConstant · θ / a`, if `y < (1 - B w) Δ₀`, then

* on the gauge-invariant states `H` has two orthonormal eigenvectors with energies in
  `[E₀, E₀ + y j]` and the gap `(1 - B w) Δ₀ j` above `E₀`;
* the mean of `a E_e²` is bounded in every normalized state of their span, by a number of the order
  `ρ j + τ a`;
* the span has one orthonormal basis `φ_0`, `φ_1` in which for every vertex `v` the matrix of the
  density `n_v / N` is that of the two patterns up to `B w + 4 y / ((1 - B w) Δ₀) + 8 τ`;
* for every vertex the span has an orthonormal basis in which the form of the density `n_v / N` is
  diagonal, and its two values `m`, `1 - m` satisfy
  `(2 m - 1)² ≥ 1 - 4 ((2 (1 + 3 ρ/κ₀) w + y) / ((1 - B w) Δ₀) + ρ + 24 τ)`. -/
theorem IsLinkBasis.exists_vacua_of_isQuarkModel {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {M : ℕ} {u₀ : κ → ℝ} (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ w₀ B : ℝ, 0 < w₀ ∧ 0 ≤ B ∧ B * w₀ ≤ 1 ∧ ∀ {V E P : Type*} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype P] [Nontrivial V] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {s : V → Bool}
      {u : Bool → E → κ → ℝ} {J j a C θ K Δ₀ y ρ w τ : ℝ} {k d : ℕ}
      {Cj : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} (r : V ↪ ℕ),
      IsQuarkModel n T plaq o ev (fun _ ↦ a) u C (a * c / 4) → (∀ e k, u true e k = a * u₀ k) →
      (∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
        Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g)) →
      (∀ e, s (Λ.dst e) = !s (Λ.src e)) →
      (∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A) →
      (∀ p, (plaq p).2.steps.length = 4) → IsConjugationOp o u Cj →
      (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
        Cj ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) →
      (∀ i, Commute Cj (quarkTerm b Λ plaq β t r i)) →
      0 < a → 0 < θ → (∀ e, ‖t e‖ = θ) → (∀ p, ‖β p‖ ≤ K * θ) → 1 ≤ K →
      (∀ i, (quarkSites Λ plaq i).card ≤ k) →
      (∀ s, (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ d) →
      wallConstant (Fintype.card n) M k d c C K κ₀ * θ ≤ w * a → w ≤ 1 → w ≤ w₀ →
      J = Fintype.card n * θ ^ 2 / (a * C) → j = θ ^ 2 / (a * C) → j ≤ a * c / 4 → 0 ≤ Δ₀ →
      (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
        ∀ x, ψ x ≠ 0 → (∃ b, patternEnergy Λ o u J (a * c / 4) b x ≠ 0) →
          Δ₀ * j ≤ ∑ b, patternEnergy Λ o u J (a * c / 4) b x) →
      y = 6 * Fintype.card (E ⊕ V) * Real.exp (-(κ₀ / 2 * Fintype.card V)) →
      y < (1 - B * w) * Δ₀ → ρ = Real.exp (κ₀ * 3) * (B * w + 3 * y) →
      τ = termConstant (Fintype.card n) M k d c K κ₀ * (θ / a) →
      ∃ (Ψ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n)) (En : Bool → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
          (∑ i, quarkTerm b Λ plaq β t r i) Ψ En E₀ (y * j) ((1 - B * w) * Δ₀ * j) ∧
        (∀ φ ∈ Submodule.span ℂ (Set.range Ψ), ‖φ‖ = 1 → ∀ e,
          Summable (fun x : E ⊕ V → κ × Finset n ↦ ev (x (.inl e)).1 * ‖φ x‖ ^ 2) ∧
          a * ∑' x : E ⊕ V → κ × Finset n, ev (x (.inl e)).1 * ‖φ x‖ ^ 2 ≤
            9 * (ρ * j) + 1100 * τ * Real.exp (wallRate (Fintype.card n) κ₀ * 3) *
              (3 * (ρ * j) / (wallRate (Fintype.card n) κ₀ - 4) + a * c / 4)) ∧
        (∃ φ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n), Orthonormal ℂ φ ∧
          (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
          ∀ (v : V) {N₀ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)},
            (∀ ψ x, N₀ ψ x = (((x (.inr v)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x) → ∀ i j,
              ‖⟪φ i, N₀ (φ j)⟫_ℂ - if i = j ∧ (s v ^^ i) = true then 1 else 0‖ ≤
                B * w + 4 * y / ((1 - B * w) * Δ₀) + 8 * τ) ∧
        ∀ (v₀ : V) {N₀ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)},
          (∀ ψ x, N₀ ψ x = (((x (.inr v₀)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x) →
          ∃ (φ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n)) (m : Bool → ℝ), Orthonormal ℂ φ ∧
            Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ) ∧
            (∀ i j, ⟪φ i, N₀ (φ j)⟫_ℂ = if i = j then (m j : ℂ) else 0) ∧
            ∀ i j, i ≠ j → m i + m j = 1 ∧
              1 - 4 * ((2 * (1 + ρ * 3 / κ₀) * w + y) / ((1 - B * w) * Δ₀) + ρ + 24 * τ) ≤
                |m i - m j| ^ 2 := by
  obtain ⟨w₀, B, hw₀, hB, hBw, H⟩ := hb.exists_vacua_of_isBoundedFamily hT hc.le hdet hκ
  refine ⟨w₀, B, hw₀, hB, hBw, ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq β t s u J j a C θ K Δ₀ y ρ w τ k d Cj r hm hut htr hs hconn hp
    hCj hCjF hCt ha hθ ht hβ hK hk hd hwall hw1 hw hJ hj hje hΔ₀ hΔ hy hyΔ hρ hτ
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
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.le.trans (hb.le_ev k hk)
  have hne : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by
    have h1 := hs e
    rw [← h] at h1
    cases h2 : s (Λ.src e) <;> simp [h2] at h1
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    exact mul_nonneg (termConstant_nonneg _ _ _ _ _ hc (zero_le_one.trans hK)) (by positivity)
  obtain ⟨U, Q, W, v, E', hW, hWs, hWw, hUeq, hQx, hUF, hUQ, hUN, -⟩ :=
    hm.exists_wall_form_of_le (Ji := a * c / 4) hb hc hUl r hu hM hut htr hQ hne hp hCj hCt ha hθ ht
      hβ hK le_rfl hk hd hκ.le hw1 hwall
  rw [← hJ] at hW hQx hUF hUQ hUN
  rw [← hτ] at hUQ hUN
  have hw0 : 0 ≤ w := by
    have h1 : 0 ≤ wallConstant (Fintype.card n) M k d c C K κ₀ := by
      have h2 := termConstant_nonneg (Fintype.card n) M k d κ₀ hc (zero_le_one.trans hK)
      rw [wallConstant]
      positivity
    exact nonneg_of_mul_nonneg_left ((mul_nonneg h1 hθ.le).trans hwall) ha
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  obtain ⟨Ψ, En, E₀, hΨ, hloc, ⟨χ, hχ, hχs, hbas⟩, hord⟩ := H (α := a) (η := y * j / 2)
    (Δ₀ := Δ₀ * j) (fockSign V n) r hE hs hconn htr ha (fun e k ↦ by rw [hm.add_eq]) hCj hCjF hW hWs
    hWw hw0 hw (by positivity) hΔ (by rw [hJN, hy]; ring) (by
      have := mul_lt_mul_of_pos_right hyΔ hj0
      linarith)
  rw [hJN] at hloc hord
  have hρ' : Real.exp (κ₀ * 3) * (B * w + 6 * (y * j / 2) / j) = ρ := by
    rw [hρ]; field_simp; ring
  rw [hρ'] at hloc hord
  have h2y : 2 * (y * j / 2) = y * j := by ring
  rw [h2y, ← mul_assoc] at hΨ
  have hword : (2 * j * (1 + ρ * 3 / κ₀) * w + 2 * (y * j / 2)) / ((1 - B * w) * (Δ₀ * j)) =
      (2 * (1 + ρ * 3 / κ₀) * w + y) / ((1 - B * w) * Δ₀) := by
    rw [← mul_div_mul_right (2 * (1 + ρ * 3 / κ₀) * w + y) ((1 - B * w) * Δ₀) hj0.ne']
    congr 1 <;> ring
  rw [hword] at hord
  set F := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅
    with hF
  set 𝒞 := symmetricSpace (patternEnergy Λ o u J (a * c / 4)) (patternSupport Λ)
    (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
      (energySymmetries b Λ o Cj) with h𝒞
  have h𝒲 := isEnergySymmetry_of_mem (Λ := Λ) hl hr hU htr hCj
  have hspace := isPatternSpace_electric (Λ := Λ) (J := J) (Ji := a * c / 4) h𝒲
    (a * c / 4) (fockSign V n) r
  have h𝒞W : ∀ X, ∀ O ∈ 𝒞 X, ∀ U ∈ energySymmetries b Λ o Cj, Commute U O := fun X O hO U hU' ↦ by
    by_cases hX : X ∈ linkSupports Λ
    · exact ((mem_symmetricSpace hX).1 hO).2.2 U hU'
    · rw [eq_zero_of_mem_symmetricSpace hX hO]
      exact Commute.zero_right _
  have h𝒞F : ∀ X, ∀ O ∈ 𝒞 X, ∀ ψ ∈ F, O ψ ∈ F := fun X O hO ψ hψ ↦
    apply_mem_physicalSubspace hl hr hU (h𝒞W X O hO) hψ
  -- `U` and its inverse preserve the physical states
  have hUF1 : ∀ ψ ∈ F, U ψ ∈ F := hUF F isClosed_physicalSubspace h𝒞F
  have hUF2 : ∀ ψ ∈ F, star U ψ ∈ F := fun ψ hψ ↦
    star_mem_of_forall_mem isClosed_physicalSubspace
      (hUF Fᗮ F.isClosed_orthogonal fun X O hO ψ hψ ↦ by
        rw [Submodule.mem_orthogonal]
        intro φ hφ
        have h2 := (Submodule.mem_orthogonal _ _).1 hψ _
          (h𝒞F X _ (hspace.star_mem X O hO) φ hφ)
        rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at h2) hψ
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hM' := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  have hUu := Unitary.mem_iff.1 hUeq.mem_unitary
  have hUnorm := norm_star_apply (U := U) hUu.2
  -- the low states of the original Hamiltonian
  have h1 := (hΨ.of_diagonal_add (d := fun x ↦ ∑ b, patternEnergy Λ o u 0 (a * c / 4) b x)
    (Q := ∑ X, W X + Q) (E' := E') fun ψ x ↦ by
      change (∑ X, W X) ψ x + Q ψ x = _
      rw [hQx, add_comm]
      congr 3
      ring).of_isEquivalent hUeq hUF1 hUF2 hfin MatterLattice.monotone_energyBox
        (MatterLattice.exists_mem_energyBox hev) fun M ψ hψ ↦
          MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hM' hT hb.casimir_eq M hψ
  have h2 := h1.congr_diagonal (d' := MatterLattice.latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
    fun ψ hψ x hx ↦ by
      have h3 : ∀ s, patternEnergy Λ o u 0 (a * c / 4) (.inr s) x = 0 := fun s ↦
        ite_eq_left (by_contra fun h0 ↦ hx (hψ.2 x s h0))
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (E ⊕ V)))
        (fun s _ ↦ h3 s), add_zero, Fintype.sum_prod_type, MatterLattice.latticeEnergy,
        Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Fintype.sum_bool, ← hm.add_eq]
      change u true e _ + (u false e _ + 0 * _) = _
      ring
  have hspan : ∀ φ ∈ Submodule.span ℂ (Set.range fun i ↦ star U (Ψ i)),
      ∃ χ ∈ Submodule.span ℂ (Set.range Ψ), star U χ = φ := fun φ hφ ↦ by
    rw [span_range_apply] at hφ
    exact hφ
  -- the densities in the transformed frame
  have hUC : U * Cj = Cj * U := by
    have h3 := hUN ∅ Cj fun X _ O hO ↦ (h𝒞W X O hO Cj (Set.mem_insert _ _)).symm
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] at h3
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  have hdens : ∀ (v₀ : V)
      {N₀ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)},
      (∀ ψ x, N₀ ψ x = (((x (.inr v₀)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x) →
      IsSelfAdjoint (U * N₀ * star U) ∧ ‖U * N₀ * star U - N₀‖ ≤ 8 * τ ∧
        U * N₀ * star U * Cj = Cj * (1 - U * N₀ * star U) := by
    intro v₀ N₀ hN₀
    have hNC : N₀ * Cj = Cj * (1 - N₀) := mul_eq_mul_one_sub hN₀ fun x y hxy ↦ by
      rw [← add_div, div_eq_one_iff_eq hN.ne']
      exact_mod_cast hCj.card_add x y hxy v₀
    have hUN' : ‖U * N₀ - N₀ * U‖ ≤ 8 * τ := by
      have h3 := hUN {.inr v₀} N₀ fun X hX O hO ↦
        (commute_density r hN₀ (fun h0 ↦ hX ⟨_, Finset.mem_inter.2
          ⟨h0, Finset.mem_singleton_self _⟩⟩) hO).symm
      rw [Finset.card_singleton, Nat.cast_one, mul_one] at h3
      exact h3.trans (mul_le_of_le_one_right (by positivity) (norm_le_one_of_density hN₀))
    exact conj_properties hUu.2 hUu.1 (isSelfAdjoint_of_density hN₀) hUN' hUC hNC
  refine ⟨_, _, _, h2, fun φ hφ hφ1 e ↦ ?_, ⟨fun i ↦ star U (χ i),
    ⟨fun i ↦ (hUnorm _).trans (hχ.1 i), fun i j hij ↦
      (inner_star_apply hUu.2 _ _).trans (hχ.2 hij)⟩, fun i ↦ ?_, fun v₀ N₀ hN₀ i j ↦ ?_⟩,
    fun v₀ N₀ hN₀ ↦ ?_⟩
  · obtain ⟨χ, hχ, rfl⟩ := hspan φ hφ
    rw [hUnorm] at hφ1
    set ρJ := ρ * j
    have hρJ : 0 ≤ ρJ := by positivity
    have hnn : ∀ J' : ℝ, 0 ≤ J' → ∀ b' x, 0 ≤ patternEnergy (n := n) Λ o u J' (a * c / 4) b' x := by
      rintro J' hJ' (⟨e', _ | _⟩ | s') x
      · exact add_nonneg (hm.nonneg _ _ _) (mul_nonneg hJ'
          (wallEnergy_nonneg (Finset.card_le_univ _) (Finset.card_le_univ _)))
      · exact hm.nonneg _ _ _
      · rw [patternEnergy]; split_ifs; exacts [le_rfl, hm.pos.le]
    have hle : ∀ b' x, patternEnergy (n := n) Λ o u 0 (a * c / 4) b' x ≤
        patternEnergy Λ o u J (a * c / 4) b' x := by
      rintro (⟨e', _ | _⟩ | s') x
      · change _ + 0 * _ ≤ _ + J * _
        rw [zero_mul]
        exact add_le_add le_rfl (mul_nonneg hJ0.le
          (wallEnergy_nonneg (Finset.card_le_univ _) (Finset.card_le_univ _)))
      · exact le_rfl
      · exact le_rfl
    have h3 : ∀ b', Summable (fun x ↦ patternEnergy Λ o u 0 (a * c / 4) b' x * ‖χ x‖ ^ 2) ∧
        ∑' x, patternEnergy Λ o u 0 (a * c / 4) b' x * ‖χ x‖ ^ 2 ≤ ρJ * ‖χ‖ ^ 2 := fun b' ↦ by
      obtain ⟨h4, h5⟩ := hloc χ hχ hφ1 b'
      have h6 := fun x ↦ mul_le_mul_of_nonneg_right (hle b' x) (sq_nonneg ‖χ x‖)
      have h7 := Summable.of_nonneg_of_le
        (fun x ↦ mul_nonneg (hnn 0 le_rfl b' x) (sq_nonneg _)) h6 h4
      refine ⟨h7, (h7.tsum_le_tsum h6 h4).trans ?_⟩
      rw [hφ1, one_pow, mul_one]
      exact h5
    have hcard : ((hopSites Λ e).card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
    have hrate := wallRate_nonneg (Fintype.card n) hκ.le
    have hrate' : 0 < wallRate (Fintype.card n) κ₀ - 4 := by
      have h1 : 0 ≤ Real.log ((Fintype.card n + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
      rw [wallRate]; linarith
    obtain ⟨h4, h5⟩ := (hUQ.isQuasiLocal hspace.toIsLocalSpace).tsum_labelEnergy_le hm.pos
      (hnn 0 le_rfl) hrate'
      (fun X O hO D' g hD' ↦ hspace.diagonal_mul X O hO D' g hD') card_patternSupport_le
      (X₀ := hopSites Λ e) ⟨.inl e, inl_mem_hopSites.2 rfl⟩ (one_mem_symmetricSpace_hopSites e)
      hρJ (fun b' ↦ (h3 b').1) fun b' ↦ (h3 b').2
    have h6 : ∀ x : E ⊕ V → κ × Finset n, a * ev (x (.inl e)).1 ≤
        ∑ b', if patternSupport Λ b' ⊆ hopSites Λ e then
          patternEnergy Λ o u 0 (a * c / 4) b' x else 0 := by
      intro x
      have h7 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({.inl (e, true), .inl (e, false)} : Finset (E × Bool ⊕ (E ⊕ V))))
        (f := fun b' ↦ if patternSupport Λ b' ⊆ hopSites Λ e then
          patternEnergy Λ o u 0 (a * c / 4) b' x else 0) fun b' _ _ ↦ by
            split_ifs
            exacts [hnn 0 le_rfl b' x, le_rfl]
      rw [Finset.sum_pair (by simp)] at h7
      refine le_trans (le_of_eq ?_) h7
      rw [ite_eq_left (show patternSupport Λ (.inl (e, true)) ⊆ hopSites Λ e from subset_rfl),
        ite_eq_left (show patternSupport Λ (.inl (e, false)) ⊆ hopSites Λ e from subset_rfl),
        ← hm.add_eq]
      change _ = u true e _ + (u false e _ + 0 * _)
      ring
    have h7 := fun x ↦ mul_le_mul_of_nonneg_right (h6 x) (sq_nonneg ‖star U χ x‖)
    have h8 := Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (mul_nonneg
      ha.le (hev _)) (sq_nonneg _)) h7 h4
    have h9 : Summable (fun x : E ⊕ V → κ × Finset n ↦
        ev (x (.inl e)).1 * ‖star U χ x‖ ^ 2) := by
      refine (h8.mul_left a⁻¹).congr fun x ↦ ?_
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    refine ⟨h9, ?_⟩
    rw [← tsum_mul_left]
    simp only [← mul_assoc]
    refine (h8.tsum_le_tsum h7 h4).trans (h5.trans ?_)
    rw [hφ1, one_pow, mul_one]
    have h10 : ((Finset.univ.filter fun b' ↦ patternSupport Λ b' ⊆ hopSites Λ e).card : ℝ) ≤ 9 :=
      (card_patternSupport_le _).trans (by linarith)
    have h11 : 0 ≤ 3 * ρJ / (wallRate (Fintype.card n) κ₀ - 4) + a * c / 4 := by positivity
    refine add_le_add (mul_le_mul_of_nonneg_right h10 hρJ) ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (by positivity)) h11
    exact mul_le_mul_of_nonneg_left hcard (by linarith)
  · rw [span_range_apply]
    exact ⟨_, hχs i, rfl⟩
  · -- the basis near the patterns
    have h3 : ⟪star U (χ i), N₀ (star U (χ j))⟫_ℂ =
        ⟪χ i, N₀ (χ j)⟫_ℂ + ⟪χ i, (U * N₀ * star U - N₀) (χ j)⟫_ℂ := by
      rw [← inner_add_right, sub_apply, add_sub_cancel]
      exact ContinuousLinearMap.adjoint_inner_left U _ _
    have h4 : ‖⟪χ i, (U * N₀ * star U - N₀) (χ j)⟫_ℂ‖ ≤ 8 * τ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hχ.1 i, one_mul]
      refine ((U * N₀ * star U - N₀).le_opNorm _).trans ?_
      rw [hχ.1 j, mul_one]
      exact (hdens v₀ hN₀).2.1
    rw [h3, add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add ((hbas v₀ hN₀ i j).trans (le_of_eq ?_)) h4)
    rw [← mul_div_mul_right (4 * y) ((1 - B * w) * Δ₀) hj0.ne']
    congr 2 <;> ring
  · obtain ⟨h3, h4, h5⟩ := hdens v₀ hN₀
    obtain ⟨φ, m, hφ, hφs, hφN, hφm⟩ := hord v₀ hN₀ h3 h4 h5
    obtain ⟨h6, h7, h8⟩ := exists_diagonal_of_conj hUu.2 hφ hφs hφN
    refine ⟨_, m, h6, h7, h8, fun i j hij ↦ ⟨(hφm i j hij).1,
      le_trans (le_of_eq ?_) (hφm i j hij).2⟩⟩
    ring

end YangMills

end LGT

end
