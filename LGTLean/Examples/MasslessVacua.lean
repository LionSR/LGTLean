/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternVacua
import LGTLean.Examples.PatternWalls
import LGTLean.Reduction.PatternTransport

/-!
# Two vacua of massless quarks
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

/-- doc -/
theorem IsLinkBasis.exists_vacua_of_isQuarkModel {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 ≤ c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {M : ℕ} {u₀ : κ → ℝ} (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) {κ₀ δ : ℝ} (hκ : 0 < κ₀) (hδ : 0 < δ) :
    ∃ a₀ K : ℝ, 0 < a₀ ∧ 0 ≤ K ∧ K * a₀ ≤ 1 ∧ ∀ {V E P : Type*} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype P] [Nontrivial V] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {a : E → ℝ} {s : V → Bool}
      {u : Bool → E → κ → ℝ} {J Je C θ σ₀ A c₀ α Δ₀ η w : ℝ} {k d : ℕ}
      {Cj : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} (r : V ↪ ℕ),
      IsQuarkModel n T plaq o ev a u C Je → (∀ e k, u true e k = a e * u₀ k) →
      (∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
        Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g)) →
      (∀ e, s (Λ.dst e) = !s (Λ.src e)) →
      (∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A) →
      (∀ p, (plaq p).2.steps.length = 4) → IsConjugationOp o u Cj →
      (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
        Cj ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) →
      (∀ i, Commute Cj (quarkTerm b Λ plaq β t r i)) →
      (∀ p, ‖β p‖ ≤ θ) → (∀ e, ‖t e‖ ≤ θ) → 0 ≤ θ → 0 < J →
      (∀ e, ‖t e‖ ^ 2 * Fintype.card n / (a e * C) = J) → 0 ≤ σ₀ →
      (∀ i (x : E ⊕ V → κ × Finset n),
        |quarkSq (Λ := Λ) β t i x / quarkEnergy Λ plaq C a i| ≤ σ₀) →
      (∀ i, (quarkSites Λ plaq i).card ≤ k) →
      (∀ s, (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ d) →
      A = d * Real.exp (c₀ * k) *
        ((((M + 1) ^ 4 : ℕ) : ℝ) ^ (3 * k) * (2 * Fintype.card n * θ) / Je) →
      1100 * A / δ ≤ 1 / 2 →
      c₀ = κ₀ + 4 * δ + 2 * Real.log ((Fintype.card n + 1 : ℕ) : ℝ) →
      7 * A + 5 * ((1100 * A / δ) ^ 2 * A) * Je / (J / Fintype.card n) +
        d * Real.exp (c₀ * k) * σ₀ / Je ≤ w → w ≤ a₀ →
      0 < α → (∀ e, α ≤ a e) → J / Fintype.card n ≤ Je → 0 ≤ Δ₀ →
      (∀ x : E ⊕ V → κ × Finset n, (∃ b, patternEnergy Λ o u J Je b x ≠ 0) →
        Δ₀ ≤ ∑ b, patternEnergy Λ o u J Je b x) →
      η = 3 * (J / Fintype.card n) * Fintype.card (E ⊕ V) *
        Real.exp (-(κ₀ / 2 * Fintype.card V)) →
      2 * η < (1 - K * w) * Δ₀ →
      ∃ (Ψ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n)) (En : Bool → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (MatterLattice.latticeEnergy ev a fun _ _ ↦ 0) (∑ i, quarkTerm b Λ plaq β t r i)
          Ψ En E₀ (2 * η) ((1 - K * w) * Δ₀) ∧
        (∀ φ ∈ Submodule.span ℂ (Set.range Ψ), ‖φ‖ = 1 → ∀ e,
          Summable (fun x : E ⊕ V → κ × Finset n ↦ ev (x (.inl e)).1 * ‖φ x‖ ^ 2) ∧
          a e * ∑' x : E ⊕ V → κ × Finset n, ev (x (.inl e)).1 * ‖φ x‖ ^ 2 ≤
            9 * (Real.exp (κ₀ * 3) * (K * w + 6 * η / (J / Fintype.card n)) *
              (J / Fintype.card n)) + 1100 * A / δ * Real.exp (c₀ * 3) *
              (3 * (Real.exp (κ₀ * 3) * (K * w + 6 * η / (J / Fintype.card n)) *
                (J / Fintype.card n)) / (c₀ - 4 * δ) + Je)) ∧
        ∀ (v₀ : V) {N₀ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)},
          (∀ ψ x, N₀ ψ x = (((x (.inr v₀)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x) →
          ∃ (φ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n)) (m : Bool → ℝ), Orthonormal ℂ φ ∧
            Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ) ∧
            (∀ i j, ⟪φ i, N₀ (φ j)⟫_ℂ = if i = j then (m j : ℂ) else 0) ∧
            ∀ i j, i ≠ j → 1 - 4 * ((2 * (J / Fintype.card n) *
              (1 + Real.exp (κ₀ * 3) * (K * w + 6 * η / (J / Fintype.card n)) * 3 / κ₀) * w +
                2 * η) / ((1 - K * w) * Δ₀) +
              Real.exp (κ₀ * 3) * (K * w + 6 * η / (J / Fintype.card n)) + 3 * (8 * A)) ≤
                |m i - m j| ^ 2 := by
  obtain ⟨a₀, K, ha₀, hK, hKa, H⟩ := hb.exists_vacua_of_isBoundedFamily hT hc hdet hκ
  refine ⟨a₀, K, ha₀, hK, hKa, ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq β t a s u J Je C θ σ₀ A c₀ α Δ₀ η w k d Cj r hm hut htr hs hconn hp
    hCj hCjF hCt hβ ht hθ hJ0 hJ hσ0 hσ hk hd hA hAδ hc₀ hw hwa hα hαa hJe hΔ₀ hΔ hη hηΔ
  classical
  let _ := rankOrder r
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hJN : 0 < J / Fintype.card n := div_pos hJ0 hN
  have hlog : 0 ≤ Real.log ((Fintype.card n + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by push_cast; linarith)
  have hE : IsPatternEnergy n o u J Je Je :=
    ⟨hm.vacuum, hm.le_electric, hJ0, hJe, hJe⟩
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.trans (hb.le_ev k hk)
  have hne : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by
    have h1 := hs e
    rw [← h] at h1
    cases h2 : s (Λ.src e) <;> simp [h2] at h1
  have hA0 : 0 ≤ A := by
    have := hm.pos
    rw [hA]; positivity
  obtain ⟨U, Q, W, v, E', hW, hWs, hWw, hUeq, hQx, hUF, hUQ, hUN⟩ :=
    hm.exists_wall_form (σ₀ := σ₀) (c₀ := c₀) hb hUl r hu hM hut htr hQ hne hp hCj hCt hβ ht hθ hJ0
      hJ le_rfl hσ0 hσ hk hd hA hδ hAδ (by linarith)
  have hrate : c₀ - 4 * δ - 2 * Real.log ((Fintype.card n + 1 : ℕ) : ℝ) = κ₀ := by rw [hc₀]; ring
  rw [hrate] at hWw
  have hw0 : 0 ≤ w := by
    refine le_trans ?_ hw
    have := hm.pos
    positivity
  obtain ⟨Ψ, En, E₀, hΨ, hloc, hord⟩ := H (α := α) (fockSign V n) r hE hs hconn htr hα
    (fun e k ↦ by rw [hm.add_eq]; exact mul_le_mul_of_nonneg_right (hαa e) (hev k)) hCj hCjF hW hWs
    (hWw.mono hW.nonneg le_rfl hw) hw0 hwa hΔ₀ hΔ hη hηΔ
  set F := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅
    with hF
  set 𝒞 := symmetricSpace (patternEnergy Λ o u J Je) (patternSupport Λ)
    (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
      (energySymmetries b Λ o Cj) with h𝒞
  have h𝒲 := isEnergySymmetry_of_mem (Λ := Λ) hl hr hU htr hCj
  have hspace := isPatternSpace_electric (Λ := Λ) (J := J) (Ji := Je) h𝒲 Je (fockSign V n) r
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
  have h1 := (hΨ.of_diagonal_add (d := fun x ↦ ∑ b, patternEnergy Λ o u 0 Je b x)
    (Q := ∑ X, W X + Q) (E' := E') fun ψ x ↦ by
      change (∑ X, W X) ψ x + Q ψ x = _
      rw [hQx, add_comm]
      congr 3
      ring).of_isEquivalent hUeq hUF1 hUF2 hfin MatterLattice.monotone_energyBox
        (MatterLattice.exists_mem_energyBox hev) fun M ψ hψ ↦
          MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hM' hT hb.casimir_eq M hψ
  have h2 := h1.congr_diagonal (d' := MatterLattice.latticeEnergy ev a fun _ _ ↦ 0)
    fun ψ hψ x hx ↦ by
      have h3 : ∀ s, patternEnergy Λ o u 0 Je (.inr s) x = 0 := fun s ↦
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
  refine ⟨_, _, _, h2, fun φ hφ hφ1 e ↦ ?_, fun v₀ N₀ hN₀ ↦ ?_⟩
  · obtain ⟨χ, hχ, rfl⟩ := hspan φ hφ
    rw [hUnorm] at hφ1
    set ρJ := Real.exp (κ₀ * 3) * (K * w + 6 * η / (J / Fintype.card n)) * (J / Fintype.card n)
    have hη0 : 0 ≤ η := by rw [hη]; positivity
    have hρJ : 0 ≤ ρJ := by positivity
    have hnn : ∀ J' : ℝ, 0 ≤ J' → ∀ b' x, 0 ≤ patternEnergy (n := n) Λ o u J' Je b' x := by
      rintro J' hJ' (⟨e', _ | _⟩ | s') x
      · exact add_nonneg (hm.nonneg _ _ _) (mul_nonneg hJ'
          (wallEnergy_nonneg (Finset.card_le_univ _) (Finset.card_le_univ _)))
      · exact hm.nonneg _ _ _
      · rw [patternEnergy]; split_ifs; exacts [le_rfl, hm.pos.le]
    have hle : ∀ b' x, patternEnergy (n := n) Λ o u 0 Je b' x ≤ patternEnergy Λ o u J Je b' x := by
      rintro (⟨e', _ | _⟩ | s') x
      · change _ + 0 * _ ≤ _ + J * _
        rw [zero_mul]
        exact add_le_add le_rfl (mul_nonneg hJ0.le
          (wallEnergy_nonneg (Finset.card_le_univ _) (Finset.card_le_univ _)))
      · exact le_rfl
      · exact le_rfl
    have h3 : ∀ b', Summable (fun x ↦ patternEnergy Λ o u 0 Je b' x * ‖χ x‖ ^ 2) ∧
        ∑' x, patternEnergy Λ o u 0 Je b' x * ‖χ x‖ ^ 2 ≤ ρJ * ‖χ‖ ^ 2 := fun b' ↦ by
      obtain ⟨h4, h5⟩ := hloc χ hχ hφ1 b'
      have h6 := fun x ↦ mul_le_mul_of_nonneg_right (hle b' x) (sq_nonneg ‖χ x‖)
      have h7 := Summable.of_nonneg_of_le
        (fun x ↦ mul_nonneg (hnn 0 le_rfl b' x) (sq_nonneg _)) h6 h4
      refine ⟨h7, (h7.tsum_le_tsum h6 h4).trans ?_⟩
      rw [hφ1, one_pow, mul_one]
      exact h5
    have hcard : ((hopSites Λ e).card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
    obtain ⟨h4, h5⟩ := hUQ.tsum_labelEnergy_le hm.pos (hnn 0 le_rfl) (by linarith)
      (fun X O hO D' g hD' ↦ hspace.diagonal_mul X O hO D' g hD') card_patternSupport_le
      (X₀ := hopSites Λ e) ⟨.inl e, inl_mem_hopSites.2 rfl⟩ (one_mem_symmetricSpace_hopSites e)
      hρJ (fun b' ↦ (h3 b').1) fun b' ↦ (h3 b').2
    have h6 : ∀ x : E ⊕ V → κ × Finset n, a e * ev (x (.inl e)).1 ≤
        ∑ b', if patternSupport Λ b' ⊆ hopSites Λ e then patternEnergy Λ o u 0 Je b' x else 0 := by
      intro x
      have h7 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({.inl (e, true), .inl (e, false)} : Finset (E × Bool ⊕ (E ⊕ V))))
        (f := fun b' ↦ if patternSupport Λ b' ⊆ hopSites Λ e then
          patternEnergy Λ o u 0 Je b' x else 0) fun b' _ _ ↦ by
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
      (hm.coupling_pos e).le (hev _)) (sq_nonneg _)) h7 h4
    have h9 : Summable (fun x : E ⊕ V → κ × Finset n ↦
        ev (x (.inl e)).1 * ‖star U χ x‖ ^ 2) := by
      refine (h8.mul_left (a e)⁻¹).congr fun x ↦ ?_
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hm.coupling_pos e).ne', one_mul]
    refine ⟨h9, ?_⟩
    rw [← tsum_mul_left]
    simp only [← mul_assoc]
    refine (h8.tsum_le_tsum h7 h4).trans (h5.trans ?_)
    rw [hφ1, one_pow, mul_one]
    have h10 : ((Finset.univ.filter fun b' ↦ patternSupport Λ b' ⊆ hopSites Λ e).card : ℝ) ≤ 9 :=
      (card_patternSupport_le _).trans (by linarith)
    have hc₀' : 0 < c₀ - 4 * δ := by linarith
    have h11 : 0 ≤ 3 * ρJ / (c₀ - 4 * δ) + Je := by have := hm.pos; positivity
    refine add_le_add (mul_le_mul_of_nonneg_right h10 hρJ) ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (by positivity)) h11
    exact mul_le_mul_of_nonneg_left hcard (by linarith)
  · -- the density in the transformed frame
    have hf0 : ∀ x : E ⊕ V → κ × Finset n, 0 ≤ ((x (.inr v₀)).2.card / Fintype.card n : ℝ) :=
      fun x ↦ by positivity
    have hf1 : ∀ x : E ⊕ V → κ × Finset n, ((x (.inr v₀)).2.card / Fintype.card n : ℝ) ≤ 1 :=
      fun x ↦ (div_le_one hN).2 (by exact_mod_cast (x (.inr v₀)).2.card_le_univ)
    have hN1 : ‖N₀‖ ≤ 1 := by
      refine N₀.opNorm_le_bound zero_le_one fun ψ ↦ ?_
      rw [one_mul]
      refine lp.norm_mono two_ne_zero fun x ↦ ?_
      rw [hN₀, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hf1 x)
    have hNs : IsSelfAdjoint N₀ := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro ψ χ
      change ⟪N₀ ψ, χ⟫_ℂ = ⟪ψ, N₀ χ⟫_ℂ
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun x ↦ ?_
      rw [hN₀, hN₀]
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have hUC : U * Cj = Cj * U := by
      have h3 := hUN ∅ Cj fun X _ O hO ↦ (h𝒞W X O hO Cj (Set.mem_insert _ _)).symm
      rw [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] at h3
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
    have hNC : N₀ * Cj = Cj * (1 - N₀) := mul_eq_mul_one_sub hN₀ fun x y hxy ↦ by
      rw [← add_div, div_eq_one_iff_eq hN.ne']
      exact_mod_cast hCj.card_add x y hxy v₀
    have hUN' : ‖U * N₀ - N₀ * U‖ ≤ 8 * A := by
      have h3 := hUN {.inr v₀} N₀ fun X hX O hO ↦
        (commute_density r hN₀ (fun h0 ↦ hX ⟨_, Finset.mem_inter.2
          ⟨h0, Finset.mem_singleton_self _⟩⟩) hO).symm
      rw [Finset.card_singleton, Nat.cast_one, mul_one] at h3
      exact h3.trans (mul_le_of_le_one_right (by positivity) hN1)
    obtain ⟨h3, h4, h5⟩ := conj_properties hUu.2 hUu.1 hNs hUN' hUC hNC
    obtain ⟨φ, m, hφ, hφs, hφN, hφm⟩ := hord v₀ hN₀ h3 h4 h5
    obtain ⟨h6, h7, h8⟩ := exists_diagonal_of_conj hUu.2 hφ hφs hφN
    exact ⟨_, m, h6, h7, h8, hφm⟩

end YangMills

end LGT

end
