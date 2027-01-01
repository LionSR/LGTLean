/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SelectedVacuumAreaLaw
import LGTLean.Examples.TorusAddedInteraction
import LGTLean.Examples.TorusHeavyQuarks
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The area law for a selected vacuum on the torus

The theorem of `LGTLean/Examples/SelectedVacuumAreaLaw.lean` on the `L × L` torus, for every compact
matrix group with canonical fermions, on the untruncated link spaces.

* `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_selected_torus`: let `H` have a gap on the
  gauge-invariant states above finitely many nearly degenerate states with the span `W`, let the
  mean of the electric energy of every link be bounded in every state of `W`, and let a local order
  parameter be diagonal in an orthonormal basis `v_j` of `W` with separate values. Then for every
  `j` there is a bounded local term `h` such that `H + h` has a unique gauge-invariant ground state
  `χ` near `v_j`, with a gap, and the entropy of every `a' × b'` rectangle in `χ` is at most
  `C (a' + b')`.
* `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_selected_torus_pair`: **two vacua.** It is
  enough that the order parameter has expectation values that differ by at least `ε` in two
  normalized states of `W`. The basis `v_j` is then a conclusion.

The hypotheses on the low states have the form of the conclusions of
`LGT.PatternGap.exists_isGappedGroundSpaceOn`.

**The entropy of the `v_j` is not bounded here**, only that of the ground states `χ` of `H + h`. For
the states of `W` see `LGTLean/Examples/VacuumAreaLawTorus.lean`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks LGT.TorusFolding
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

/-! ### The basis in which an order parameter is diagonal -/

section Basis

variable {F J : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype J]
  [DecidableEq J]

/-- **The compression of a self-adjoint operator to a finite-dimensional space is diagonal** in an
orthonormal basis of the space. -/
theorem FluxTail.exists_diagonal_basis {Ψ : J → F} (hΨ : Orthonormal ℂ Ψ) {A : F →L[ℂ] F}
    (hA : IsSelfAdjoint A) :
    ∃ (v : J → F) (m : J → ℝ), Orthonormal ℂ v ∧
      Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range Ψ) ∧
      ∀ i j, ⟪v i, A (v j)⟫_ℂ = if i = j then (m j : ℂ) else 0 := by
  set W := Submodule.span ℂ (Set.range Ψ) with hW
  have hfd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  have hdim : Module.finrank ℂ W = Fintype.card J := finrank_span_eq_card hΨ.linearIndependent
  -- the compression
  let B : W →ₗ[ℂ] W := (W.orthogonalProjectionOnto.toLinearMap ∘ₗ A.toLinearMap) ∘ₗ W.subtype
  have hBi : ∀ x y : W, ⟪x, B y⟫_ℂ = ⟪(x : F), A y⟫_ℂ := fun x y ↦ by
    change ⟪x, W.orthogonalProjectionOnto (A y)⟫_ℂ = _
    rw [Submodule.coe_inner, ← Submodule.starProjection_apply]
    have h1 := (Submodule.mem_orthogonal _ _).1 (W.sub_starProjection_mem_orthogonal (A y)) x
      x.property
    rw [inner_sub_right, sub_eq_zero] at h1
    exact h1.symm
  have hB : B.IsSymmetric := fun x y ↦ by
    rw [← inner_conj_symm, hBi, inner_conj_symm, hBi]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA) x y
  let σ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let e := hB.eigenvectorBasis hdim
  refine ⟨fun j ↦ (e (σ j) : F), fun j ↦ hB.eigenvalues hdim (σ j), ?_, ?_, fun i j ↦ ?_⟩
  · have h1 : Orthonormal ℂ fun j ↦ (e j : F) := e.orthonormal.comp_linearIsometry W.subtypeₗᵢ
    exact h1.comp σ σ.injective
  · have h1 : Set.range (fun j ↦ (e (σ j) : F)) = W.subtype '' Set.range e := by
      rw [← Set.range_comp]
      exact σ.surjective.range_comp fun j ↦ (e j : F)
    rw [h1, Submodule.span_image, ← e.coe_toBasis, e.toBasis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  · rw [← hBi, hB.apply_eigenvectorBasis, inner_smul_right,
      orthonormal_iff_ite.1 e.orthonormal]
    simp only [σ.injective.eq_iff, mul_ite, mul_one, mul_zero]
    rfl

/-- **Two vacua**: if a self-adjoint operator has expectation values that differ by at least `ε` in
two normalized vectors of a space of dimension two, its values in the diagonal basis differ by at
least `ε`. -/
theorem FluxTail.exists_separated_basis (hJ : Fintype.card J = 2) {Ψ : J → F}
    (hΨ : Orthonormal ℂ Ψ) {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) {w₁ w₂ : F}
    (h₁ : w₁ ∈ Submodule.span ℂ (Set.range Ψ)) (h₂ : w₂ ∈ Submodule.span ℂ (Set.range Ψ))
    (hn₁ : ‖w₁‖ = 1) (hn₂ : ‖w₂‖ = 1) {ε : ℝ}
    (hε : ε ≤ (⟪w₁, A w₁⟫_ℂ).re - (⟪w₂, A w₂⟫_ℂ).re) :
    ∃ (v : J → F) (m : J → ℝ), Orthonormal ℂ v ∧
      Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range Ψ) ∧
      (∀ i j, ⟪v i, A (v j)⟫_ℂ = if i = j then (m j : ℂ) else 0) ∧
      ∀ i j, i ≠ j → ε ≤ |m i - m j| := by
  obtain ⟨v, m, hv, hvΨ, hdiag⟩ := FluxTail.exists_diagonal_basis hΨ hA
  refine ⟨v, m, hv, hvΨ, hdiag, fun i j hij ↦ ?_⟩
  -- an expectation value is a mean of the two values
  have huniv : (Finset.univ : Finset J) = {i, j} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, hJ, Finset.card_pair hij]
  have key : ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 → ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (⟪w, A w⟫_ℂ).re = s * m i + (1 - s) * m j := fun w hw hw1 ↦ by
    rw [← hvΨ] at hw
    have h3 := eq_sum_inner_of_mem_span hv hw
    set c : J → ℂ := fun l ↦ ⟪v l, w⟫_ℂ with hc
    have h4 : ∑ l, ‖c l‖ ^ 2 = 1 := by
      rw [← norm_sq_sum_smul_of_orthonormal hv, ← h3, hw1, one_pow]
    have h5 : ⟪w, A w⟫_ℂ = ∑ l, ((‖c l‖ ^ 2 * m l : ℝ) : ℂ) := by
      conv_lhs => rw [h3]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single l]
      · rw [map_smul, inner_smul_left, inner_smul_right, hdiag, ite_eq_left rfl, ← mul_assoc,
          Complex.conj_mul']
        push_cast
        rfl
      · intro l' _ hl
        rw [map_smul, inner_smul_left, inner_smul_right, hdiag, ite_eq_right hl.symm, mul_zero,
          mul_zero]
      · exact fun h0 ↦ absurd (Finset.mem_univ l) h0
    rw [huniv, Finset.sum_pair hij] at h4 h5
    refine ⟨‖c i‖ ^ 2, sq_nonneg _, by nlinarith [sq_nonneg ‖c j‖], ?_⟩
    rw [h5, ← Complex.ofReal_add, Complex.ofReal_re]
    linear_combination m j * h4
  obtain ⟨s, hs0, hs1, h3⟩ := key w₁ h₁ hn₁
  obtain ⟨s', hs'0, hs'1, h4⟩ := key w₂ h₂ hn₂
  have h5 : ε ≤ (s - s') * (m i - m j) := by rw [h3, h4] at hε; linarith
  refine h5.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

end Basis

/-! ### The torus -/

namespace YangMills

open RepFunctions MatterSites MatterLattice

section Torus

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
  (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
  {a₀ a₁ B M₁ Δ ε θ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (hε : 0 < ε)
  (hθ : 0 < θ) (n₀ R₀ : ℕ) (εE : ℝ)

/-- The links and vertices of the torus. -/
local notation "𝐄" L => (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L

include hb hT hTh ha₀ ha₁ hB hΔ hε hθ

/-- **The area law for a selected vacuum on the torus.** For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`,
`Δ > 0`, `q`, `n₀`, `R₀`, `ε > 0`, `ε_E` and `θ > 0` there are `C ≥ 0`, `J₀`, `N` and `δ₀ > 0` with
the following property. Let `L ≥ 2`, and let the couplings and the matter be as in
`LGT.YangMills.MatterLattice.IsLinkBasis.exists_fermionEntropy_le_add_torus`. Let

* `H` have a gap `Δ` on the gauge-invariant states above at most `q` states `Ψ_j` with energies in
  `[E₀, E₀ + δ]`, `δ ≤ δ₀`, and let `W` be their span;
* the mean of the energy `ev(k_e)` of every link be at most `ε_E ‖w‖²` for every `w` in `W`;
* `A`, `‖A‖ ≤ 1`, be self-adjoint, gauge invariant and even on `n₀` links and vertices `Y` that
  paths of at most `R₀` links connect, and diagonal in an orthonormal basis `v_j` of `W`, with
  values at mutual distances of at least `ε`.

Then for every `j` there are a self-adjoint, gauge-invariant and even operator `h` on at most `N`
links and vertices, `‖h‖ ≤ J₀`, and a normalized ground state `χ` of `H + h` on the gauge-invariant
states with the gap `Δ / 2`, such that `1 - |⟨v_j, χ⟩|² ≤ θ`, and for every `a' × b'` rectangle,
`1 ≤ a', b' ≤ L`, the entropy in `χ` of the fermions at its vertices and of the links that begin
there is at most `C (a' + b')`.

**The gap, the bound of the electric energies and the order parameter are hypotheses.** The theorem
does not bound the entropy of `v_j`. -/
theorem IsLinkBasis.exists_fermionEntropy_le_selected_torus (q : ℕ) :
    ∃ (C J₀ δ₀ : ℝ) (N : ℕ), 0 ≤ C ∧ 0 < δ₀ ∧
      ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {J : Type} [Fintype J] [DecidableEq J]
      {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)}
      {a : (ZMod L × ZMod L) × Bool → ℝ} {β : ZMod L × ZMod L → ℂ}
      {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
      {τ : ZMod L × ZMod L → Module.End ℂ Mm} {qf : ZMod L × ZMod L → m → ℂ}
      {Ψ : J → ConfigL2 (𝐄 L) (κ × m)} {En : J → ℝ} {E₀ δ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ qf →
      ∀ r : ZMod L × ZMod L ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ i, couplingTerm
          (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
          (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t i)
        Ψ En E₀ δ Δ →
      δ ≤ δ₀ → Fintype.card J ≤ q →
      (∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ),
        Summable (fun x : (𝐄 L) → κ × m ↦ ev (x (.inl e)).1 * ‖w x‖ ^ 2) ∧
          ∑' x : (𝐄 L) → κ × m, ev (x (.inl e)).1 * ‖w x‖ ^ 2 ≤ εE * ‖w‖ ^ 2) →
      ∀ {Y : Finset (𝐄 L)}
        {A : ConfigL2 (𝐄 L) (κ × m) →L[ℂ] ConfigL2 (𝐄 L) (κ × m)},
        Y.card = n₀ → (∀ s ∈ Y, ∀ s' ∈ Y, ∃ p : (squareTorus L).Path (siteVertex (squareTorus L) s)
          (siteVertex (squareTorus L) s'), p.length ≤ R₀) →
        A ∈ (evenNet κ qf μ₀ r).region Y →
        IsPhysicalOperator b bm (squareTorus L) matter o μ₀ A → IsSelfAdjoint A → ‖A‖ ≤ 1 →
      ∀ {v : J → ConfigL2 (𝐄 L) (κ × m)} {mv : J → ℝ}, Orthonormal ℂ v →
        Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range Ψ) →
        (∀ i j, ⟪v i, A (v j)⟫_ℂ = if i = j then (mv j : ℂ) else 0) →
        (∀ i j, i ≠ j → ε ≤ |mv i - mv j|) → ∀ j,
        ∃ (Z : Finset (𝐄 L))
          (h : ConfigL2 (𝐄 L) (κ × m) →L[ℂ] ConfigL2 (𝐄 L) (κ × m))
          (χ : ConfigL2 (𝐄 L) (κ × m)) (E₁ : ℝ),
          (Z.card ≤ N ∧ h ∈ (evenNet κ qf μ₀ r).region Z ∧ IsSelfAdjoint h ∧
            IsPhysicalOperator b bm (squareTorus L) matter o μ₀ h ∧ ‖h‖ ≤ J₀) ∧
          IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
            (latticeEnergy ev a M)
            (∑ i, couplingTerm
              (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
              (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t i +
              h) χ E₁ (Δ / 2) ∧
          1 - ‖⟪v j, χ⟫_ℂ‖ ^ 2 ≤ θ ∧
          ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
            fermionEntropy (squareTorus L) qf r χ (torusRectangle s a' b') ≤
              ENNReal.ofReal (C * (a' + b')) := by
  classical
  have hev (x : κ) : 0 ≤ ev x :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq x
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ εE ≤ ε' :=
    ⟨max εE 1, lt_max_of_lt_right one_pos, le_max_left _ _⟩
  obtain ⟨R, N, J₀, ε₁, ε₂, δ₀, hδ₀, H⟩ := hb.exists_selected_vacuum hT hTh bm μ₀ 4 hB hΔ
    ha₀ hε hθ q n₀ (4 * ε')
  obtain ⟨C, hC, HA⟩ := hb.exists_fermionEntropy_le_add_torus (M₁ := M₁) hT hTh bm μ₀
    ha₀ ha₁ hB (half_pos hΔ) ε₂ J₀ ε₁ N 1 (8 * R + (R₀ + 8 * R))
  refine ⟨C, J₀, δ₀, N, hC, hδ₀, ?_⟩
  intro L _ hL J _ _ matter a β t M τ qf Ψ En E₀ δ h hF r hΨ hδ hJ hM Y A hY hYp hA hAp hAs hA1 v mv
    hv hvΨ hdiag hsep j
  have hΛ := MatterLattice.isSquareLattice_squareTorus hL
  -- a bound of the mean is a bound of the probabilities
  have hM' : ∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
      ‖cut {x : (𝐄 L) → κ × m | 4 * ε' < ev (x (.inl e)).1} w‖ ^ 2 ≤ 1 / 4 := fun e w hw hw1 ↦ by
    obtain ⟨h1, h2⟩ := hM e w hw
    rw [hw1, one_pow, mul_one] at h2
    have h3 := norm_cut_sq_le_of_mean_energy (Ω := w) (w := fun x : κ × m ↦ ev x.1) (ε := ε') hε'0
      (fun x ↦ hev _) (.inl e) h1 (h2.trans hε') (B := {x | 4 * ε' < ev x.1})
      fun x hx ↦ le_of_lt hx
    exact h3
  obtain ⟨hZ, hop, ch, χ, E₁, ⟨h1, h2, h3, h4, h5, h6⟩, hχ, hov, hen⟩ := H h hF
    (fun i ↦ card_loopSites_le hΛ i) (fun x ↦ card_filter_fermionSites_squareTorus_le x) hΛ.nodup r
    hΨ hδ hJ hM' hY hA hAp hAs hA1 hv hvΨ hdiag hsep j
  refine ⟨_, hop, χ, E₁, ⟨hZ, h1, h2, h3, h4⟩, hχ, hov, ?_⟩
  refine HA hL (I := Unit) (E₀ := E₁) (hh := fun _ ↦ hop) (ch := fun _ ↦ ch)
    (S := fun _ ↦ Y ∪ (ball (fermionSites (squareTorusPlaquettes L)) Y R).biUnion
      (fermionSites (squareTorusPlaquettes L))) h hF r
    { mem := fun _ ↦ h1
      isSelfAdjoint := fun _ ↦ h2
      norm_le := fun _ ↦ h4
      physical := fun _ ↦ h3
      card_le := fun _ ↦ hZ
      card_filter_le := fun _ ↦ (Finset.card_filter_le _ _).trans (by simp)
      exists_path := fun _ s hs s' hs' ↦ exists_path_of_mem_ball hΛ hYp R hs hs'
      constant_le := fun _ ↦ h5
      energy_le := fun _ x y hxy e he ↦ ⟨(h6 x y hxy).1 _ he, (h6 x y hxy).2 _ he⟩ } ?_ hen
  have h7 : ∑ _i : Unit, hop = hop := Fintype.sum_unique _
  rw [h7]
  exact hχ

/-- **The area law for two vacua on the torus, each selected by a local term.** Let `L ≥ 2`, the
couplings, the matter, the low states `Ψ_1`, `Ψ_2`, their span `W` and the bound of the mean
electric energies be as in `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_selected_torus`. Let
the order parameter `A`, `‖A‖ ≤ 1`, be self-adjoint, gauge invariant and even on `n₀` links and
vertices that paths of at most `R₀` links connect, and let `⟨w₁, A w₁⟩ - ⟨w₂, A w₂⟩ ≥ ε` for two
normalized vectors `w₁`, `w₂` of `W`. Then there is an orthonormal basis `v_1`, `v_2` of `W` in
which the compression of `A` is diagonal, and for each `j` a bounded local term `h` as there, such
that the ground state `χ` of `H + h` has the gap `Δ / 2`, is near `v_j`, and satisfies the area law
for all rectangles. -/
theorem IsLinkBasis.exists_fermionEntropy_le_selected_torus_pair :
    ∃ (C J₀ δ₀ : ℝ) (N : ℕ), 0 ≤ C ∧ 0 < δ₀ ∧
      ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {J : Type} [Fintype J] [DecidableEq J]
      {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)}
      {a : (ZMod L × ZMod L) × Bool → ℝ} {β : ZMod L × ZMod L → ℂ}
      {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
      {τ : ZMod L × ZMod L → Module.End ℂ Mm} {qf : ZMod L × ZMod L → m → ℂ}
      {Ψ : J → ConfigL2 (𝐄 L) (κ × m)} {En : J → ℝ} {E₀ δ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ qf →
      ∀ r : ZMod L × ZMod L ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ i, couplingTerm
          (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
          (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t i)
        Ψ En E₀ δ Δ →
      δ ≤ δ₀ → Fintype.card J = 2 →
      (∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ),
        Summable (fun x : (𝐄 L) → κ × m ↦ ev (x (.inl e)).1 * ‖w x‖ ^ 2) ∧
          ∑' x : (𝐄 L) → κ × m, ev (x (.inl e)).1 * ‖w x‖ ^ 2 ≤ εE * ‖w‖ ^ 2) →
      ∀ {Y : Finset (𝐄 L)}
        {A : ConfigL2 (𝐄 L) (κ × m) →L[ℂ] ConfigL2 (𝐄 L) (κ × m)},
        Y.card = n₀ → (∀ s ∈ Y, ∀ s' ∈ Y, ∃ p : (squareTorus L).Path (siteVertex (squareTorus L) s)
          (siteVertex (squareTorus L) s'), p.length ≤ R₀) →
        A ∈ (evenNet κ qf μ₀ r).region Y →
        IsPhysicalOperator b bm (squareTorus L) matter o μ₀ A → IsSelfAdjoint A → ‖A‖ ≤ 1 →
      ∀ {w₁ w₂ : ConfigL2 (𝐄 L) (κ × m)}, w₁ ∈ Submodule.span ℂ (Set.range Ψ) →
        w₂ ∈ Submodule.span ℂ (Set.range Ψ) → ‖w₁‖ = 1 → ‖w₂‖ = 1 →
        ε ≤ (⟪w₁, A w₁⟫_ℂ).re - (⟪w₂, A w₂⟫_ℂ).re →
        ∃ (v : J → ConfigL2 (𝐄 L) (κ × m)) (mv : J → ℝ), Orthonormal ℂ v ∧
          Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range Ψ) ∧
          (∀ i j, ⟪v i, A (v j)⟫_ℂ = if i = j then (mv j : ℂ) else 0) ∧
          (∀ i j, i ≠ j → ε ≤ |mv i - mv j|) ∧ ∀ j,
          ∃ (Z : Finset (𝐄 L))
            (h : ConfigL2 (𝐄 L) (κ × m) →L[ℂ] ConfigL2 (𝐄 L) (κ × m))
            (χ : ConfigL2 (𝐄 L) (κ × m)) (E₁ : ℝ),
            (Z.card ≤ N ∧ h ∈ (evenNet κ qf μ₀ r).region Z ∧ IsSelfAdjoint h ∧
              IsPhysicalOperator b bm (squareTorus L) matter o μ₀ h ∧ ‖h‖ ≤ J₀) ∧
            IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
              (latticeEnergy ev a M)
              (∑ i, couplingTerm
                (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
                (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t
                  i + h) χ E₁ (Δ / 2) ∧
            1 - ‖⟪v j, χ⟫_ℂ‖ ^ 2 ≤ θ ∧
            ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
              fermionEntropy (squareTorus L) qf r χ (torusRectangle s a' b') ≤
                ENNReal.ofReal (C * (a' + b')) := by
  obtain ⟨C, J₀, δ₀, N, hC, hδ₀, H⟩ := hb.exists_fermionEntropy_le_selected_torus (M₁ := M₁) hT hTh
    bm μ₀ ha₀ ha₁ hB hΔ hε hθ n₀ R₀ εE 2
  refine ⟨C, J₀, δ₀, N, hC, hδ₀, ?_⟩
  intro L _ hL J _ _ matter a β t M τ qf Ψ En E₀ δ h hF r hΨ hδ hJ hM Y A hY hYp hA hAp hAs hA1 w₁
    w₂ h₁ h₂ hn₁ hn₂ hw
  obtain ⟨v, mv, hv, hvΨ, hdiag, hsep⟩ := FluxTail.exists_separated_basis hJ hΨ.orthonormal hAs h₁
    h₂ hn₁ hn₂ hw
  exact ⟨v, mv, hv, hvΨ, hdiag, hsep, H hL h hF r hΨ hδ hJ.le hM hY hYp hA hAp hAs hA1 hv hvΨ hdiag
    hsep⟩

end Torus

end YangMills

end LGT

end
