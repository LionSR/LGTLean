/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupGap
import LGTLean.Models.YangMills.CenterLines
import LGTLean.Reduction.ConfigClustering

/-!
# Exponential clustering for a compact gauge group, without a cutoff

Let `H = ∑_e a_e E_e² + ∑_p (β_p tr W_p + β̄_p tr W_p†)` be the Hamiltonian of a compact matrix
group without matter on a finite lattice of any shape and dimension, with `a_e ≥ a₀ > 0`, `|β_p| ≤
β₀`, at most `n_v` link ends at a vertex, plaquettes of at most `q` steps, and at most `n_p`
plaquettes at a link. Let `Ω` be a normalized gauge-invariant ground state with a gap `Δ` **on the
gauge-invariant states**. Let `d` be a function of the links that changes by at most one between
links of one plaquette and between links at one vertex. Then for bounded operators `B` on links
with `d = 0` and `X` on the links of a set `Z` with `d ≥ r ≥ 1`

`|⟨Ω, B X Ω⟩ - ⟨Ω, B Ω⟩ ⟨Ω, X Ω⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ₀ r}`

(`LGT.YangMills.IsLinkBasis.exists_clustering`), with `C` and `κ₀ > 0` that depend on the group and
on `Δ`, `a₀`, `β₀`, `n_v`, `q`, `n_p`, and neither on the lattice nor on the other data. The
electric energies are unbounded, there is no cutoff, and the `a_e` need not be bounded above. The
operators need not be gauge invariant.

**The gap is a hypothesis**, and so is the uniqueness of `Ω` that it contains. On a torus both fail
if the theory has several sectors of nearly equal energy.

*Proof.* With a penalty for static charges, a sum of operators at the vertices, the gap holds on all
states (`LGT.YangMills.IsLinkBasis.exists_finset_isGappedGroundState`), and
`LGT.FluxTail.exists_clustering` applies.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open scoped TensorProduct Matrix lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)}

/-- The links at a vertex. -/
def linksAt {V E : Type*} [Fintype E] [DecidableEq V] (Λ : Lattice V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v

theorem mem_linksAt {V E : Type*} [Fintype E] [DecidableEq V] {Λ : Lattice V E} {v : V} {e : E} :
    e ∈ linksAt Λ v ↔ Λ.src e = v ∨ Λ.dst e = v := by simp [linksAt]

theorem card_linksAt_le {V E : Type*} [Fintype E] [DecidableEq V] (Λ : Lattice V E) (v : V) :
    (linksAt Λ v).card ≤ Λ.linkDegree Finset.univ v := by
  classical
  rw [linksAt, Finset.filter_or, Lattice.linkDegree]
  exact Finset.card_union_le _ _

/-- The links of the terms of the Hamiltonian with the penalty: the plaquettes and the vertices. -/
def termLinks {V E P : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
    (plaq : P → Σ x : V, Λ.Path x x) : P ⊕ V → Finset E :=
  Sum.elim (fun p ↦ ((plaq p).2.steps.map Prod.fst).toFinset) (linksAt Λ)

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **Exponential clustering for a compact gauge group, without a cutoff**, on every finite lattice.
For all bounds `n_v`, `q`, `n_p`, `a₀ > 0`, `β₀` and every `Δ > 0` there are `C` and `κ₀ > 0` with
the following property. Let `Λ` be a finite lattice with at most `n_v` link ends at a vertex, with
plaquettes of at most `q` steps and at most `n_p` of them at a link, and let `a_e ≥ a₀` and
`|β_p| ≤ β₀`. Let `Ω` be a normalized gauge-invariant vector with `H Ω = E₀ Ω` and
**(hypothesis)** the gap `Δ` on the gauge-invariant states. Let `d` change by at most one between
two links of a plaquette and two links at a vertex. For `B` on links with `d = 0` and `X` on links
`Z` with `d ≥ r ≥ 1`,
`|⟨Ω, B X Ω⟩ - ⟨Ω, B Ω⟩ ⟨Ω, X Ω⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ₀ r}`. -/
theorem IsLinkBasis.exists_clustering (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (nv q np : ℕ) {a₀ β₀ Δ : ℝ} (ha₀ : 0 < a₀) (hβ₀ : 0 ≤ β₀)
    (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype P] (Λ : Lattice V E) {a : E → ℝ} {β : P → ℂ}
      (plaq : P → Σ x : V, Λ.Path x x) {Ω : ConfigL2 E κ} {E₀ : ℝ}, (∀ e, a₀ ≤ a e) →
      (∀ p, ‖β p‖ ≤ β₀) → (∀ v, Λ.linkDegree Finset.univ v ≤ nv) →
      (∀ p, (plaq p).2.steps.length ≤ q) →
      (∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.steps.map Prod.fst).card ≤ np) →
      ‖Ω‖ = 1 → (∀ v g, vertexGaugeL2 b Λ v g Ω = Ω) →
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) Ω k = E₀ * Ω k) →
      (∀ y ∈ (system Λ (noMatter V D)).physical,
        E₀ * ‖toL2 (configBasis b V E) y‖ ^ 2 + Δ * (‖toL2 (configBasis b V E) y‖ ^ 2 -
          ‖⟪Ω, toL2 (configBasis b V E) y⟫_ℂ‖ ^ 2) ≤
            energyForm (fun k ↦ ∑ e, a e * ev (k e))
              (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 (configBasis b V E) y)) →
      ∀ {d : E → ℕ}, (∀ t, ∀ x ∈ termLinks Λ plaq t, ∀ y ∈ termLinks Λ plaq t, d x ≤ d y + 1) →
      ∀ {Y Z : Finset E}, (∀ y ∈ Y, d y = 0) → ∀ {r : ℕ}, 1 ≤ r → (∀ z ∈ Z, r ≤ d z) →
      ∀ {B X : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}, B ∈ (configNet E κ).region Y →
        X ∈ (configNet E κ).region Z →
        ‖⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ₀ * r) := by
  classical
  obtain ⟨s, hs⟩ := hb.exists_finset_isGappedGroundState hT hTh nv ha₀ hΔ.le
  set N : ℝ := (Fintype.card n : ℝ) with hN
  set M : ℝ := 2 * β₀ * (N + 1) ^ (q + 1) with hM
  set R : ℝ := 2 * (32 * Δ) * s.card with hR
  have hM0 : 0 ≤ M := by positivity
  have hR0 : 0 ≤ R := by positivity
  set v₀ : ℝ := (q + nv) * (np * M + 2 * R) + 1 with hv₀
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := FluxTail.exists_clustering hΔ (v := v₀) (by positivity)
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro V E P _ _ _ _ _ Λ a β plaq Ω E₀ ha hβ hdeg hq hnp hΩ1 hΩg hΩe hgap d hd Y Z hY r hr hZ B X
    hB hX
  have h1 := (hs Λ ha hdeg β plaq le_rfl hΩ1 hΩg hΩe hgap).2
  set F : P ⊕ V → ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
    Sum.elim (fun p ↦ hb.magneticOperator (β p) (plaq p).2.steps)
      (vertexPenaltyL2 b Λ s (32 * Δ)) with hF
  have hFsum : ∑ t, F t = ∑ p, hb.magneticOperator (β p) (plaq p).2.steps +
      penaltyOperator b Λ s (32 * Δ) := by
    rw [Fintype.sum_sum_type, ← hb.sum_vertexPenaltyL2]
    rfl
  rw [← hFsum] at h1
  have hr0 : 0 ≤ 32 * Δ := by positivity
  have hFp (p : P) : ‖F (.inl p)‖ ≤ M := by
    refine (hb.norm_magneticOperator_le (β p) (plaq p).2.steps).trans ?_
    have h2 : N ^ ((plaq p).2.steps.length + 1) ≤ (N + 1) ^ (q + 1) :=
      (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg _ : 0 ≤ N)]) (by have := hq p; omega))
    have h3 := hβ p
    rw [hM]
    gcongr
  have hFv (v : V) : ‖F (.inr v)‖ ≤ R := hb.norm_vertexPenaltyL2_le Λ s hr0 v
  have hcard (t : P ⊕ V) : ((termLinks Λ plaq t).card : ℝ) ≤ q + nv := by
    have h2 : (termLinks Λ plaq t).card ≤ q + nv := by
      rcases t with p | v
      · refine (List.toFinset_card_le _).trans ?_
        rw [List.length_map]
        exact (hq p).trans (Nat.le_add_right _ _)
      · exact ((card_linksAt_le Λ v).trans (hdeg v)).trans (Nat.le_add_left _ _)
    exact_mod_cast h2
  have hsite (e : E) : ∑ t with e ∈ termLinks Λ plaq t, ‖F t‖ ≤ np * M + 2 * R := by
    rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_card_nsmul _ _ M fun p _ ↦ hFp p).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hM0
      refine le_trans ?_ (Nat.cast_le.2 (hnp e))
      refine Nat.cast_le.2 (Finset.card_le_card fun p hp ↦ ?_)
      simpa [termLinks] using hp
    · refine (Finset.sum_le_card_nsmul _ _ R fun v _ ↦ hFv v).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hR0
      have h2 : (Finset.univ.filter fun v ↦ e ∈ termLinks Λ plaq (.inr v)) ⊆
          {Λ.src e, Λ.dst e} := fun v hv ↦ by
        have h3 := mem_linksAt.1 (Finset.mem_filter.1 hv).2
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact h3.imp Eq.symm Eq.symm
      exact_mod_cast (Finset.card_le_card h2).trans Finset.card_le_two
  refine H (S := termLinks Λ plaq) (T := F) (u := fun e l ↦ a e * ev l) ?_ ?_ (fun t ↦ ?_) h1 hd hY
    hr hZ hB hX
  · rintro (p | v)
    · exact hb.magneticOperator_mem (fun t ht ↦ List.mem_toFinset.2 (List.mem_map_of_mem ht)) _
    · exact (hb.hasSiteProducts_vertexPenaltyL2 Λ s hr0 fun e he ↦ mem_linksAt.2 he).mem_region
  · rintro (p | v)
    · exact hb.isSelfAdjoint_magneticOperator _ _
    · exact hb.isSelfAdjoint_vertexPenaltyL2 Λ s _ v
  · have h2 : ∑ k ∈ near (termLinks Λ plaq) t, ‖F k‖ ≤
        ∑ e ∈ termLinks Λ plaq t, ∑ k with e ∈ termLinks Λ plaq k, ‖F k‖ :=
      sum_near_le_sum_sites (fun k ↦ norm_nonneg (F k)) t
    refine h2.trans ((Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hsite e).trans ?_)
    rw [nsmul_eq_mul, hv₀]
    have h3 := mul_le_mul_of_nonneg_right (hcard t) (by positivity : 0 ≤ np * M + 2 * R)
    linarith

end YangMills

end LGT
