/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OpenSquareLightFermions
import LGTLean.Reduction.DegenerateGroundSpace

/-!
# The area law for two nearly degenerate ground states of different parity

The area laws for fermions of any mass ask for a unique ground state with a gap. Here there are
several low states `Ψ_j` with energies in `[E₀, E₀ + δ]`, `δ < Δ`, and the gauge-invariant states
that are orthogonal to all of them have an energy of at least `E₀ + Δ`
(`LGT.FluxTail.IsGappedGroundSpaceOn`). **If the `Ψ_j` have different parities `s_j` of the number
of the fermions, every normalized vector in their span satisfies the area law**, up to the factor
`q` and the additional entropy `q log q`, with the number `q` of the low states. Since `s_j = ±1` there
are at most two of them; they need not have the same energy.

* `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_parities`: compact matrix groups, on a
  lattice that is placed in the plane;
* `LGT.YangMills.exists_fermionEntropy_le_openSquare_of_parities`: `SU(N)`, `N ≥ 2`, on the open
  `L × L` square.

The gap above the `Ψ_j` and a bound of the electric energy of every link in every `Ψ_j` are
hypotheses. The splitting need not go to zero.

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

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **States with different parities of the number of the fermions are orthogonal.** -/
theorem inner_eq_zero_of_mem_fermionParity {q : V → m → ℂ} {s s' : ℂ} (hne : s ≠ s')
    {x y : ConfigL2 (E ⊕ V) (κ × m)} (hx : x ∈ fermionParity κ q s)
    (hy : y ∈ fermionParity κ q s') : ⟪x, y⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  by_cases h1 : ∏ v, q v (k (.inr v)).2 = s
  · rw [hy k (h1.trans_ne hne), inner_zero_right]
  · rw [hx k h1, inner_zero_left]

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

/-- **The area law for nearly degenerate ground states of different parity**, for fermions coupled
to a compact matrix group on a lattice that is placed in the plane. For all bounds
`0 < a₀ ≤ a₁`, `B`, `M₁`, all `δ < Δ` and every `ε` there is `C ≥ 0` with the following property.
Let the lattice, the couplings and the matter be as in
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph_of_parity`. Let `Ψ_j`, `j ∈ J`,
be orthonormal gauge-invariant eigenvectors of the Hamiltonian with energies in `[E₀, E₀ + δ]`, and
let every gauge-invariant state that is orthogonal to all of them have an energy of at least
`E₀ + Δ`. Let

* the number of the fermions in `Ψ_j` have the parity `s_j = ±1`, with different `s_j`;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e` in every `Ψ_j`.

Then for every normalized `χ` in the span of the `Ψ_j` and every set `A` of positions the entropy of
the fermions and the links in `A` is at most `q C |∂A| + q log q`, `q` the number of the `Ψ_j`.

**The gap above the `Ψ_j`, their parities and the bound of the electric energy are hypotheses.** -/
theorem IsLinkBasis.exists_fermionEntropy_le_of_parities
    {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
    {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d d' : ℕ)
    {a₀ a₁ B M₁ δ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hδ : δ < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq P F Q : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] [DecidableEq P] [Fintype P] [Fintype F]
      [DecidableEq F] [Fintype Q]
      {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {φ : P ≃ ↥Λ'} {Γ : Lattice P F} {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {J : Type} [Fintype J] [Nonempty J] {s : J → ℂ}
      {Ψ : J → ConfigL2 (E ⊕ V) (κ × m)} {En : J → ℝ} {E₀ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl pos b₀ d →
      IsPlaneGraph φ Γ plaq ctr d' →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      (∀ j, s j * s j = 1) → Function.Injective s → (∀ j, Ψ j ∈ fermionParity κ q (s j)) →
      ∀ r : V ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ψ En E₀ δ Δ →
      (∀ j, ∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} (Ψ j)‖ ^ 2 ≤ 1 / 4) →
      ∀ χ ∈ Submodule.span ℂ (Set.range Ψ), ‖χ‖ = 1 →
      ∀ A : Finset ↥Λ', fermionEntropy Λ q r χ (Finset.univ.filter fun v ↦ pos (.inr v) ∈ A) ≤
        ENNReal.ofReal (Fintype.card J * (C * (edgeBoundary (planeDomainGraph Λ') A).card) +
          Fintype.card J * Real.log (Fintype.card J)) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_isPlaneGraph_of_parity hT hTh bm μ₀ b₀ d d'
    (M₁ := M₁) ha₀ ha₁ hB (sub_pos.2 hδ) ε
  refine ⟨C, hC, ?_⟩
  intro V E Pq P F Q _ _ _ _ _ _ _ _ _ _ _ Λ pl Λ' pos φ Γ plaq ctr matter a β t M τ q J _ _ s Ψ
    En E₀ hconn hΛ hΓ hbd hF hs hinj hmem r hΨ hε χ hχ hχ1 A
  refine fermionEntropy_le_of_mem_span
    (string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self) r hΨ.orthonormal
    _ (by positivity) (fun j ↦ ?_) hχ hχ1
  exact H hconn hΛ hΓ hbd hF (hs j) r (hΨ.isGappedGroundStateOn_inf (hmem j) fun i hij y hy ↦
    inner_eq_zero_of_mem_fermionParity (fun h1 ↦ hij (hinj h1)) (hmem i) hy) (hε j) A

/-- **`SU(N)` with fermions of any mass and nearly degenerate ground states of different parity** on
the open `L × L` square, `L ≥ 2`. This is
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_parities` for the Kogut–Susskind Hamiltonian

`(g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

of `SU(N)`, `N ≥ 2`, `g ≠ 0`, with `|t_e| ≤ t₀` and `|m_v| ≤ m₁`. For even `N` every gauge-invariant
state has an even number of fermions, so there is only one `Ψ_j`; for odd `N` a state with an even
and one with an odd number of baryons have different parities. **The gap above the low states and
the bound of the electric energy are hypotheses.** -/
theorem exists_fermionEntropy_le_openSquare_of_parities {n : Type*} [Fintype n]
    [LinearOrder n] [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g δ Δ : ℝ} (t₀ m₁ ε : ℝ) (hg : g ≠ 0) (hδ : δ < Δ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ}, 2 ≤ L → ∀ {t : HypercubicOpenLink L 2 → ℂ} {m : (Fin 2 → Fin L) → ℝ},
        (∀ e, ‖t e‖ ≤ t₀) → (∀ v, |m v| ≤ m₁) →
        ∀ {J : Type} [Fintype J] [Nonempty J] {s : J → ℂ}, (∀ j, s j * s j = 1) →
        Function.Injective s → ∀ (r : (Fin 2 → Fin L) ↪ ℕ)
          {Ψ : J → ConfigL2 (HypercubicOpenLink L 2 ⊕ (Fin 2 → Fin L)) (κ × Finset n)}
          {En : J → ℝ} {E₀ : ℝ},
        let matter := fun _ : Fin 2 → Fin L ↦ FermionFock.matter (specialUnitaryHom n)
        let parity := fun _ : Fin 2 → Fin L ↦ FermionFock.parity (n := n)
        (∀ j, Ψ j ∈ fermionParity κ (fun _ (S : Finset n) ↦ (-1) ^ S.card) (s j)) →
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) (hypercubicOpen L 2) matter o ∅)
          (latticeEnergy ev (fun _ ↦ g ^ 2 / 2) fun v s ↦ m v * s.card)
          (∑ p, couplingTerm
            (fermionTerm b (FermionFock.basis n) (hypercubicOpen L 2) matter parity r
              (hypercubicOpenSquares L 2))
            (fermionTermAdjoint b (FermionFock.basis n) (hypercubicOpen L 2) matter parity r
              (hypercubicOpenSquares L 2))
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t p) Ψ En E₀ δ Δ →
        (∀ j, ∀ e : HypercubicOpenLink L 2, ‖cut {k : HypercubicOpenLink L 2 ⊕ (Fin 2 → Fin L) →
          κ × Finset n | ε < ev (k (.inl e)).1} (Ψ j)‖ ^ 2 ≤ 1 / 4) →
        ∀ χ ∈ Submodule.span ℂ (Set.range Ψ), ‖χ‖ = 1 →
        ∀ A : Finset ↥(rectangularDomain L L),
          fermionEntropy (hypercubicOpen L 2) (fun _ (s : Finset n) ↦ (-1) ^ s.card) r χ
            (Finset.univ.filter fun v ↦ openVertexPos v ∈ A) ≤
              ENNReal.ofReal (Fintype.card J *
                (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) +
                Fintype.card J * Real.log (Fintype.card J)) := by
  obtain ⟨κ, b, ev, o, hb, C, hC, H⟩ :=
    exists_lightFermions_areaLaw_openSquare_of_parity μ hT hTh t₀ m₁ ε hg (sub_pos.2 hδ)
  refine ⟨κ, b, ev, o, hb, C, hC, ?_⟩
  intro L hL t m ht hm J _ _ s hs hinj r Ψ En E₀ matter parity hmem hΨ hε χ hχ hχ1 A
  refine fermionEntropy_le_of_mem_span (fun _ s ↦ by rw [← mul_pow]; norm_num) r hΨ.orthonormal
    _ (by positivity) (fun j ↦ ?_) hχ hχ1
  exact H hL ht hm (hs j) r (hΨ.isGappedGroundStateOn_inf (hmem j) fun i hij y hy ↦
    inner_eq_zero_of_mem_fermionParity (fun h1 ↦ hij (hinj h1)) (hmem i) hy) (hε j) A

end YangMills

end LGT

end
