/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpecialUnitaryLightFermionAreaLaw
import LGTLean.Reduction.DegenerateGroundSpace

/-!
# The area law for nearly degenerate ground states in different parity sectors

The area laws for fermions of any mass ask for a unique ground state with a gap. Here there are
several low states `Ψ_j` with energies in `[E₀, E₀ + δ]`, `δ < Δ`, and the gauge-invariant states
that are orthogonal to all of them have an energy of at least `E₀ + Δ`
(`LGT.FluxTail.IsGappedGroundSpaceOn`). **If the `Ψ_j` lie in different sectors of the fermion
parity, every normalized vector in their span satisfies the area law**, up to the factor `q` and the
additional entropy `q log q`, with the number `q` of the low states:

* `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_parity_sectors`: compact matrix groups for
  which the sign is a representative function (`LGT.RepFunctions.HasSign`);
* `LGT.YangMills.exists_fermionEntropy_le_of_parity_sectors_specialUnitary`: `SU(N)`, `N ≥ 2`.

The gap above the `Ψ_j` and a bound of the electric energy of every link in every `Ψ_j` are
hypotheses. There is no condition on the energies of the sectors relative to each other except
`δ < Δ`; the splitting need not go to zero.

**What this does not cover.** Vacua that are exchanged by a symmetry that is not a product of
operators of single sites. For massless staggered fermions the symmetry that is expected to be
broken contains a translation, and the vacua are not distinguished by the parity of the fermions.
See `docs/conjectures/degenerate_vacua.md`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED GaugeSystem MatterLattice MatterSites

section General

variable {κ m V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Λ : Lattice V E}

/-- **Different parity sectors are orthogonal**: if the products of the signs over a set of vertices
that no link leaves are different, the functions of the two sectors live on different
configurations. -/
theorem inner_eq_zero_of_mem_paritySector {σ σ' : V → ℂ} {q : V → m → ℂ}
    (hσ : ∀ v, σ v * σ v = 1) (hσ' : ∀ v, σ' v * σ' v = 1) {A : Finset V}
    (hA : ∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) (hne : ∏ v ∈ A, σ v ≠ ∏ v ∈ A, σ' v)
    {x y : ConfigL2 (E ⊕ V) (κ × m)} (hx : x ∈ paritySector κ Λ σ q)
    (hy : y ∈ paritySector κ Λ σ' q) : ⟪x, y⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  by_cases h1 : x k = 0
  · rw [h1, inner_zero_left]
  · by_cases h2 : y k = 0
    · rw [h2, inner_zero_right]
    · exact absurd ((prod_eq_of_mem_paritySector hσ hA hx h1).symm.trans
        (prod_eq_of_mem_paritySector hσ' hA hy h2)) hne

/-- **The entropy of a region with fermions in a superposition** of `q` orthonormal states, each of
entropy at most `s`: at most `q s + q log q`. -/
theorem fermionEntropy_le_of_mem_span [Fintype J] [Nonempty J] {q : V → m → ℂ}
    (hq : ∀ v ν, q v ν * q v ν = 1) (r : V ↪ ℕ) {Ψ : J → ConfigL2 (E ⊕ V) (κ × m)}
    (hΨ : Orthonormal ℂ Ψ) (A : Finset V) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ j, fermionEntropy Λ q r (Ψ j) A ≤ ENNReal.ofReal s) {φ : ConfigL2 (E ⊕ V) (κ × m)}
    (hφ : φ ∈ Submodule.span ℂ (Set.range Ψ)) (hφ1 : ‖φ‖ = 1) :
    fermionEntropy Λ q r φ A ≤
      ENNReal.ofReal (Fintype.card J * s + Fintype.card J * Real.log (Fintype.card J)) := by
  classical
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hφ
  have hz : ∑ j, ‖z j‖ ^ 2 ≤ 1 := by
    have h1 := hΨ.inner_sum z z Finset.univ
    rw [inner_self_eq_norm_sq_to_K, hφ1] at h1
    have h2 : ((∑ j, ‖z j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have h3 : (1 : ℂ) = ∑ j, (starRingEnd ℂ) (z j) * z j := by simpa using h1
      rw [h3, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.conj_mul', Complex.ofReal_pow]
    exact (by exact_mod_cast h2 : ∑ j, ‖z j‖ ^ 2 = 1).le
  have hv : ∀ k : E ⊕ V → κ × m, ‖orderValue q r (firstRank r A) k‖ = 1 := fun k ↦ by
    have h1 := congrArg norm (orderValue_mul_self hq r (firstRank r A) k)
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg (orderValue q r (firstRank r A) k)]
  have h1 := SiteEntropy.entanglementEntropy_sum_smul_le hz
    (fun j ↦ splitMatrix (fun k ↦ orderValue q r (firstRank r A) k * Ψ j k) (regionSites Λ A))
    fun j s ↦ by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_))
        (sum_norm_sq_splitMatrix_prod_le (hΨ.1 j).le (regionSites Λ A) s)
      simp only [splitMatrix, norm_mul, hv, one_mul]
  have h2 : fermionEntropy Λ q r (∑ j, z j • Ψ j : ConfigL2 (E ⊕ V) (κ × m)) A =
      SiteEntropy.entanglementEntropy fun x y ↦ ∑ j, z j *
        splitMatrix (fun k ↦ orderValue q r (firstRank r A) k * Ψ j k) (regionSites Λ A) x y := by
    rw [fermionEntropy, configEntropy]
    congr 1
    funext x y
    simp only [splitMatrix, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2]
  have hlog : 0 ≤ (Fintype.card J : ℝ) * Real.log (Fintype.card J) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J)))
  refine h1.trans ?_
  rw [ENNReal.ofReal_add (by positivity) hlog]
  refine add_le_add ((Finset.sum_le_sum fun j _ ↦ h j).trans ?_) le_rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

end General

/-- **The area law for several nearly degenerate ground states in different parity sectors**, for
fermions coupled to a compact matrix group. Let the sign be a representative function of `G × ℤ₂`
(`LGT.RepFunctions.HasSign`). For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, all `δ < Δ` and every `ε`
there is `C ≥ 0` with the following property. Let `L` be any size, let the couplings and the matter
satisfy the bounds and let the matter be canonical fermions. Let `Ψ_j`, `j ∈ J`, be orthonormal
gauge-invariant eigenvectors of the Hamiltonian with energies in `[E₀, E₀ + δ]`, and let every
gauge-invariant state that is orthogonal to all of them have an energy of at least `E₀ + Δ`. Let

* the `Ψ_j` lie in the parity sectors of signs `σ_j`, and let these sectors be different: the
  products of the signs differ on a set of vertices that no link leaves;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e` in every `Ψ_j`.

Then for every normalized `φ` in the span of the `Ψ_j` and every set `A` of vertices the entropy of
the fermions at the vertices in `A` and of the links that begin there is at most
`q C |∂A| + q log q`, `q` the number of the `Ψ_j`.

**The gap above the `Ψ_j`, the sectors and the bound of the electric energy are hypotheses.** -/
theorem IsLinkBasis.exists_fermionEntropy_le_of_parity_sectors
    {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
    {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (hsign : HasSign D) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B M₁ δ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hδ : δ < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {q : Vertex L → m → ℂ} {J : Type} [Fintype J] [Nonempty J] {σ : J → Vertex L → ℂ}
      {Ψ : J → ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E : J → ℝ} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      (∀ j v, σ j v * σ j v = 1) →
      (∀ i j, i ≠ j → ∃ S : Finset (Vertex L), (∀ e, (squareLinks L).src e ∈ S ↔
        (squareLinks L).dst e ∈ S) ∧ ∏ v ∈ S, σ i v ≠ ∏ v ∈ S, σ j v) →
      (∀ j, Ψ j ∈ paritySector κ (squareLinks L) (σ j) q) → ∀ r : Vertex L ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
        Ψ E E₀ δ Δ →
      (∀ j, ∀ e : Link L,
        ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} (Ψ j)‖ ^ 2 ≤ 1 / 4) →
      ∀ φ ∈ Submodule.span ℂ (Set.range Ψ), ‖φ‖ = 1 →
      ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
        fermionEntropy (squareLinks L) q r φ (vertexSet A) ≤ ENNReal.ofReal
          (Fintype.card J *
            (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) +
            Fintype.card J * Real.log (Fintype.card J)) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_sector_gap hT hTh hsign bm μ₀ (M₁ := M₁)
    ha₀ ha₁ hB (sub_pos.2 hδ) ε
  refine ⟨C, hC, ?_⟩
  intro L matter a β t M τ q J _ _ σ Ψ E E₀ hbd hF hσ hne hmem r hΨ hε φ hφ hφ1 A
  refine fermionEntropy_le_of_mem_span
    (string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self) r hΨ.orthonormal
    (vertexSet A) (by positivity) (fun j ↦ ?_) hφ hφ1
  refine H hbd hF (hσ j) r (hΨ.isGappedGroundStateOn_inf (hmem j) fun i hij y hy ↦ ?_) (hε j) A
  obtain ⟨S, hS, h1⟩ := hne i j hij
  exact inner_eq_zero_of_mem_paritySector (hσ i) (hσ j) hS h1 (hmem i) hy

/-- **`SU(N)` with fermions of any mass and nearly degenerate ground states in different parity
sectors.** This is `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_parity_sectors` for the
Kogut–Susskind Hamiltonian

`(g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

of `SU(N)`, `N ≥ 2`, `g ≠ 0`, with `|t_e| ≤ t₀` and `|m_v| ≤ m₁`. For even `N` the Gauss law fixes
the parity, so there is only one sector; for odd `N` a state with an even and one with an odd number
of baryons are in different sectors. **The gap above the low states and the bound of the electric
energy are hypotheses.** -/
theorem exists_fermionEntropy_le_of_parity_sectors_specialUnitary {n : Type*} [Fintype n]
    [LinearOrder n] [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g δ Δ : ℝ} (t₀ m₁ ε : ℝ) (hg : g ≠ 0) (hδ : δ < Δ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ} {t : Link L → ℂ} {m : Vertex L → ℝ}, (∀ e, ‖t e‖ ≤ t₀) → (∀ v, |m v| ≤ m₁) →
        ∀ {J : Type} [Fintype J] [Nonempty J] {σ : J → Vertex L → ℂ},
        (∀ j v, σ j v * σ j v = 1) →
        (∀ i j, i ≠ j → ∃ S : Finset (Vertex L), (∀ e, (squareLinks L).src e ∈ S ↔
          (squareLinks L).dst e ∈ S) ∧ ∏ v ∈ S, σ i v ≠ ∏ v ∈ S, σ j v) →
        ∀ (r : Vertex L ↪ ℕ) {Ψ : J → ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)} {E : J → ℝ}
          {E₀ : ℝ},
        let matter := fun _ : Vertex L ↦ FermionFock.matter (specialUnitaryHom n)
        (∀ j, Ψ j ∈ paritySector κ (squareLinks L) (σ j) fun _ (s : Finset n) ↦ (-1) ^ s.card) →
        IsGappedGroundSpaceOn (physicalSubspace b (FermionFock.basis n) (squareLinks L) matter o ∅)
          (latticeEnergy ev (fun _ ↦ g ^ 2 / 2) fun v s ↦ m v * s.card)
          (∑ p, couplingTerm
            (fermionEnd b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r)
            (fermionEndAdjoint b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r)
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t p) Ψ E E₀ δ Δ →
        (∀ j, ∀ e : Link L,
          ‖cut {k : Link L ⊕ Vertex L → κ × Finset n | ε < ev (k (.inl e)).1} (Ψ j)‖ ^ 2 ≤ 1 / 4) →
        ∀ φ ∈ Submodule.span ℂ (Set.range Ψ), ‖φ‖ = 1 →
        ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
          fermionEntropy (squareLinks L) (fun _ (s : Finset n) ↦ (-1) ^ s.card) r φ
            (vertexSet A) ≤ ENNReal.ofReal (Fintype.card J * (C *
              (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) +
              Fintype.card J * Real.log (Fintype.card J)) := by
  obtain ⟨κ, b, ev, o, hb, C, hC, H⟩ :=
    exists_lightFermions_areaLaw_specialUnitary_of_sector_gap μ hT hTh t₀ m₁ ε hg (sub_pos.2 hδ)
  refine ⟨κ, b, ev, o, hb, C, hC, ?_⟩
  intro L t m ht hm J _ _ σ hσ hne r Ψ E E₀ matter hmem hΨ hε φ hφ hφ1 A
  refine fermionEntropy_le_of_mem_span (fun _ s ↦ by rw [← mul_pow]; norm_num) r hΨ.orthonormal
    (vertexSet A) (by positivity) (fun j ↦ ?_) hφ hφ1
  refine H ht hm (hσ j) r (hΨ.isGappedGroundStateOn_inf (hmem j) fun i hij y hy ↦ ?_) (hε j) A
  obtain ⟨S, hS, h1⟩ := hne i j hij
  exact inner_eq_zero_of_mem_paritySector (hσ i) (hσ j) hS h1 (hmem i) hy

end YangMills

end LGT

end
