/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.StrongFields
import LGTLean.Models.PureGauge.TwoFieldCurvature
import LGTLean.Net.GroundStateClustering
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# The gauge theory in two fields: a gap gives exponential clustering

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` for a finite group `G`,
abelian or not, on the links of a finite graph with plaquettes.

* `LGT.GroupElement.isGapped_strongMatrix`: one ground state with a gap `g` in the sense of
  `LGT.GroupElement.HasGapTwoField` is a gap of the matrix
  `LGT.GroupElement.StrongFields.strongMatrix`.
* `LGT.GroupElement.exists_clustering_twoField`: **let the plaquettes and the stars of the vertices
  have at most `k` links and every link be in at most `D - 2` plaquettes, `|b|, |J| ≤ v`, and let
  there be one ground state `f` with a gap `g`. Then for operators `B` and `X` on sets of links at
  the distance `r`, `|⟨B X⟩ - ⟨B⟩ ⟨X⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{- κ r}`, `|Z|` the number of the
  links of `X`.** `C` and `κ > 0` depend on `g`, `v`, `k` and `D` only, and not on the couplings `a`
  and `h`, the group or the size of the graph.
-/

open Finset Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace LGT.GroupElement

open StrongFields

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {V E P : Type} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}
  {a b J h g : ℝ}

/-- **The gap above any lowest state.** -/
theorem HasGapTwoField.le_of_isLowest (H : HasGapTwoField G Λ plaq a b J h g) (hg : 0 < g) {E₀ : ℝ}
    {f : EuclideanSpace ℂ (E → G)} (hf : IsLowestTwoField Λ plaq a b J h E₀ f)
    {f' : EuclideanSpace ℂ (E → G)} (hf' : ⟪f, f'⟫_ℂ = 0) :
    (E₀ + g) * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ := by
  obtain ⟨E₁, f₁, hf₁, hgap⟩ := H
  obtain rfl := hf.energy_unique hf₁
  have hn : ⟪f₁, f₁⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hf₁.ne_zero
  set c := ⟪f₁, f⟫_ℂ / ⟪f₁, f₁⟫_ℂ with hc
  have h1 : f = c • f₁ := sub_eq_zero.1 (by_contra fun hne ↦ by
    have h2 : ⟪f₁, f - c • f₁⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ hn, sub_self]
    have h3 := hgap _ h2
    have h4 : twoFieldHamiltonian Λ plaq a b J h (f - c • f₁) = (E₀ : ℂ) • (f - c • f₁) := by
      rw [map_sub, map_smul, hf.energy, hf₁.energy, smul_sub, smul_comm]
    rw [eigenvalue_mul_norm h4] at h3
    have h5 : 0 < ‖f - c • f₁‖ ^ 2 := by have := norm_pos_iff.2 hne; positivity
    nlinarith)
  have hc0 : c ≠ 0 := fun h0 ↦ hf.ne_zero (by rw [h1, h0, zero_smul])
  refine hgap f' ?_
  rw [h1, inner_smul_left] at hf'
  exact (mul_eq_zero.1 hf').resolve_left ((map_ne_zero _).2 hc0)

/-- The constant that is added to the Hamiltonian. -/
def strongShift (G : Type) [Fintype G] (V E P : Type) [Fintype V] [Fintype E] [Fintype P]
    (a b J h : ℝ) : ℝ :=
  (linkGap (Fintype.card G) a h - a - h) / 2 * Fintype.card E - b * Fintype.card P -
    J * Fintype.card V

theorem toEuclideanLin_strongMatrix (f : EuclideanSpace ℂ (E → G)) :
    toEuclideanLin (strongMatrix G Λ plaq a b J h) f =
      twoFieldHamiltonian Λ plaq a b J h f + (strongShift G V E P a b J h : ℂ) • f := by
  refine WithLp.ofLp_injective 2 ?_
  change strongMatrix G Λ plaq a b J h *ᵥ f.ofLp = _
  rw [strongMatrix_mulVec]
  rfl

/-- **The gap of the matrix.** -/
theorem isGapped_strongMatrix {E₀ : ℝ} {f : EuclideanSpace ℂ (E → G)}
    (hf : IsLowestTwoField Λ plaq a b J h E₀ f)
    (hgap : ∀ f' : EuclideanSpace ℂ (E → G), ⟪f, f'⟫_ℂ = 0 →
      (E₀ + g) * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ) (hg : 0 < g) :
    IsGapped (strongMatrix G Λ plaq a b J h) (E₀ + strongShift G V E P a b J h) g ∧
      groundSpace (strongMatrix G Λ plaq a b J h) (E₀ + strongShift G V E P a b J h) =
        Submodule.span ℂ {f} := by
  set T := twoFieldHamiltonian (G := G) Λ plaq a b J h with hT
  set s := strongShift G V E P a b J h with hs
  have hsym : T.IsSymmetric := isSymmetric_twoFieldHamiltonian Λ plaq a b J h
  have hmem : ∀ φ : EuclideanSpace ℂ (E → G), ∀ μ : ℂ,
      toEuclideanLin (strongMatrix G Λ plaq a b J h) φ = μ • φ ↔ T φ = (μ - s) • φ := fun φ μ ↦ by
    rw [toEuclideanLin_strongMatrix, sub_smul, ← eq_sub_iff_add_eq]
  have hnf : ⟪f, f⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hf.ne_zero
  have hf0 : f ∈ groundSpace (strongMatrix G Λ plaq a b J h) (E₀ + s) := by
    rw [mem_groundSpace_iff, hmem, hT, hf.energy]
    push_cast
    rw [add_sub_cancel_right]
  have hreal : ∀ φ : EuclideanSpace ℂ (E → G), φ ≠ 0 → ∀ μ : ℂ, T φ = μ • φ → ∃ x : ℝ, μ = x :=
    fun φ hφ μ hμ ↦ ⟨μ.re, (Complex.conj_eq_iff_re.1
      (hsym.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 hμ, hφ⟩))).symm⟩
  -- an eigenvector orthogonal to `f` has a large eigenvalue
  have horth : ∀ φ : EuclideanSpace ℂ (E → G), φ ≠ 0 → ∀ x : ℝ, T φ = (x : ℂ) • φ → ⟪f, φ⟫_ℂ = 0 →
      E₀ + g ≤ x := fun φ hφ x hx h0 ↦ by
    have h1 := hgap φ h0
    rw [eigenvalue_mul_norm hx] at h1
    exact le_of_mul_le_mul_right h1 (by have := norm_pos_iff.2 hφ; positivity)
  refine ⟨⟨fun h0 ↦ hf.ne_zero (by rw [h0] at hf0; exact (Submodule.mem_bot ℂ).1 hf0),
    fun μ hμ ↦ ?_⟩, le_antisymm (fun φ hφ ↦ ?_) ?_⟩
  · obtain ⟨φ, hφ, hφ0⟩ := hμ.exists_hasEigenvector
    have h1 := (hmem φ μ).1 (Module.End.mem_eigenspace_iff.1 hφ)
    obtain ⟨x, hx⟩ := hreal φ hφ0 _ h1
    have hμx : μ = ((x + s : ℝ) : ℂ) := by rw [Complex.ofReal_add, ← hx, sub_add_cancel]
    rw [hx] at h1
    by_cases h2 : x = E₀
    · exact .inl (by rw [hμx, h2])
    · refine .inr ?_
      rw [hμx]
      have h3 : ⟪f, φ⟫_ℂ = 0 := by
        have h4 : ⟪T f, φ⟫_ℂ = ⟪f, T φ⟫_ℂ := hsym f φ
        rw [h1, hT, hf.energy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h4
        have h5 : ((E₀ : ℂ) - x) * ⟪f, φ⟫_ℂ = 0 := by rw [sub_mul, h4, sub_self]
        exact (mul_eq_zero.1 h5).resolve_left fun h6 ↦ h2
          (Complex.ofReal_injective (sub_eq_zero.1 h6)).symm
      exact Complex.real_le_real.2 (by linarith [horth φ hφ0 x h1 h3])
  · rw [mem_groundSpace_iff, hmem] at hφ
    push_cast at hφ
    rw [add_sub_cancel_right] at hφ
    set c := ⟪f, φ⟫_ℂ / ⟪f, f⟫_ℂ with hc
    refine Submodule.mem_span_singleton.2 ⟨c, (sub_eq_zero.1 (by_contra fun hne ↦ ?_)).symm⟩
    have h1 : ⟪f, φ - c • f⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ hnf, sub_self]
    have h2 : T (φ - c • f) = (E₀ : ℂ) • (φ - c • f) := by
      rw [map_sub, map_smul, hφ, hT, hf.energy, smul_sub, smul_comm]
    linarith [horth _ hne E₀ h2 h1]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hf0

omit [Fintype P] in
theorem isHermitian_strongTerms (b J : ℝ) (i : P ⊕ V) :
    ((strongTerms G Λ plaq b J).term i).IsHermitian := by
  have hs : ∀ (c : ℝ) {A : Matrix (E → G) (E → G) ℂ}, A.IsHermitian →
      ((-c : ℂ) • A).IsHermitian := fun c A hA ↦ by
    rw [IsHermitian, conjTranspose_smul, hA.eq, star_neg, Complex.star_def, Complex.conj_ofReal]
  rcases i with p | v
  · refine hs b ?_
    rw [flatMatrix]
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun g ↦ ?_)
    rw [Pi.star_apply]
    split_ifs <;> simp
  · refine hs J (Matrix.isSymmetric_toEuclideanLin_iff.1 ?_)
    have h1 : toEuclideanLin (vertexMatrix (G := G) Λ v) = vertexAverage Λ v := by
      refine LinearMap.ext fun f ↦ WithLp.ofLp_injective 2 (funext fun g ↦ ?_)
      change (vertexMatrix Λ v *ᵥ f.ofLp) g = _
      rw [vertexMatrix, smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        vertexAverage_apply]
      exact congrArg _ (sum_congr rfl fun k _ ↦ by
        rw [StrongFields.permMatrix_mulVec, linkPerm_apply])
    rw [h1]
    exact isSymmetric_vertexAverage Λ v

/-- **Exponential clustering from a gap.** -/
theorem exists_clustering_twoField {v : ℝ} (hg : 0 < g) (hv : 0 < v) {k D : ℕ} (hk : 0 < k)
    (hD0 : 0 < D) : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] {V E P : Type} [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Fintype P] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x),
      (∀ p, #(plaq p).2.links ≤ k) → (∀ v, #(starLinks Λ v) ≤ k) →
      (∀ e, #{p | e ∈ (plaq p).2.links} + 2 ≤ D) → ∀ {a b J h : ℝ}, |b| ≤ v → |J| ≤ v →
      ∀ {E₀ : ℝ} {f : EuclideanSpace ℂ (E → G)}, IsLowestTwoField Λ plaq a b J h E₀ f → ‖f‖ = 1 →
      (∀ f' : EuclideanSpace ℂ (E → G), ⟪f, f'⟫_ℂ = 0 →
        (E₀ + g) * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ) →
      ∀ {d : E → ℕ}, (∀ i, ∀ x ∈ termLinks Λ plaq i, ∀ y ∈ termLinks Λ plaq i, d x ≤ d y + 1) →
      ∀ {Y Z : Finset E}, (∀ y ∈ Y, d y = 0) → ∀ {r : ℕ}, 1 ≤ r → (∀ z ∈ Z, r ≤ d z) →
      ∀ {B X : Matrix (E → G) (E → G) ℂ}, B ∈ supportedOperators (fun _ : E ↦ G) Y →
        X ∈ supportedOperators (fun _ : E ↦ G) Z →
        ‖⟪f, toEuclideanCLM (𝕜 := ℂ) (B * X) f⟫_ℂ -
          ⟪f, toEuclideanCLM (𝕜 := ℂ) B f⟫_ℂ * ⟪f, toEuclideanCLM (𝕜 := ℂ) X f⟫_ℂ‖ ≤
          C * (#Z + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ * r) := by
  have hkD : 0 < (k * D : ℕ) * v := mul_pos (Nat.cast_pos.2 (Nat.mul_pos hk hD0)) hv
  obtain ⟨C, κ, hC, hκ, H⟩ := exists_clustering_onsite hg hkD
  refine ⟨C, κ, hC, hκ, fun {G} _ _ _ {V E P} _ _ _ _ _ Λ plaq hplaq hstar hD {a b J h} hb hJ
    {E₀ f} hf hn hgap {d} hd {Y Z} hY {r} hr hZ {B X} hB hX ↦ ?_⟩
  classical
  obtain ⟨h1, h2⟩ := isGapped_strongMatrix hf hgap hg
  set A : Matrix G G ℂ := (linkMatrix G a h).map ((↑) : ℝ → ℂ) with hA
  have hAh : A.IsHermitian := by
    ext x y
    have h3 : linkMatrix G a h y x = linkMatrix G a h x y := by
      simp only [linkMatrix, of_apply, eq_comm (a := y) (b := x), and_comm (a := y = 1)]
    rw [hA, conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, h3, Complex.star_def,
      Complex.conj_ofReal]
  have hplace : ∀ e : E, piKronecker (Pi.mulSingle e A) = placeAt (X := fun _ : E ↦ G) e A :=
    fun e ↦ (placeAt_eq_piKronecker (X := fun _ : E ↦ G) e A).symm
  refine H (𝒳 := fun _ : E ↦ G) (S := termLinks Λ plaq)
    (D := fun e ↦ piKronecker (Pi.mulSingle e A)) (h := (strongTerms G Λ plaq b J).term)
    (fun e ↦ ?_) (fun e ↦ ?_) (strongTerms G Λ plaq b J).mem (fun i ↦ ?_) (fun j ↦ ?_)
    h1 h2 hn hd hY hr hZ hB hX
  · rw [hplace]
    exact placeAt_mem_supportedOperators (X := fun _ : E ↦ G) _ _
  · rw [hplace]
    exact isHermitian_placeAt hAh
  · exact isHermitian_strongTerms b J i
  · refine (sum_le_card_nsmul _ _ v fun i _ ↦
      (norm_strongTerms_le Λ plaq b J i).trans (max_le hb hJ)).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hv.le
    have h3 : near (termLinks Λ plaq) j ⊆
        (termLinks Λ plaq j).biUnion fun e ↦ {i | e ∈ termLinks Λ plaq i} := fun i hi ↦ by
      obtain ⟨e, he, he'⟩ := not_disjoint_iff.1 (mem_near.1 hi)
      exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, he'⟩⟩
    refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ D fun e _ ↦ card_termLinks_filter_le Λ plaq hD e).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by rcases j with p | v; exacts [hplaq p, hstar v])

end LGT.GroupElement

end
