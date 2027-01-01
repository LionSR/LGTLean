/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PlaquetteVariance
import LGTLean.Reduction.LocalTail

/-!
# The magnetic energy of a compact gauge group as a local interaction

Let `G` be a compact matrix group, and expand the wave functions of the links in an orthonormal
eigenbasis `b` of the electric energy of a link, `E² b_k = ev_k b_k`
(`LGT.YangMills.IsLinkBasis`). The Hamiltonian of the pure theory is

`Σ_e a_e ev(k_e) + Σ_p (β_p tr W_p + β̄_p tr W_p†)` on `ℓ²(𝔼 → κ)`.

* **The plaquette terms are a local interaction** in the sense of
  `LGT.LocalCutoff.IsLocalInteraction`: they act on the links of the plaquette, have norm at most
  `2 N |β_p|`, and raise the height `⌈√(E²/C)⌉` of a link by at most one, if a plaquette visits a
  link at most once (`LGT.YangMills.IsLinkBasis.isLocalInteraction_magneticOperator`). They are not
  permutations of the basis vectors, unless `G` is abelian.
* **The electric energy of a link in the ground state decays faster than every exponential in
  `√(E²)`**, with constants that do not depend on the lattice
  (`LGT.YangMills.IsLinkBasis.exists_norm_cut_casimirHeight_le`). The bound for eigenvectors of the
  closed Hamiltonian, with an explicit product in place of the exponential, is
  `LGT.YangMills.infDist_link_le`; here the ground state is a vector of `ℓ²(𝔼 → κ)`, the form in
  which the cutoffs of `LGTLean/Reduction/LocalCutoff.lean` use it.

**No gap of the electric energy of a link is needed.** Both statements hold for
`LGT.YangMills.IsLinkBasis` with every value of its lower bound `c`, and with `c = 0` such a basis
exists for every compact matrix group, also with several components
(`LGT.YangMills.exists_isLinkBasis_zero`).
-/

open ManyBody MeasureTheory Filter LGT.FluxTail LGT.LocalCutoff
open scoped Matrix lp

noncomputable section

namespace LGT

/-- An operator that raises the heights by at most one, in the form of the cutoffs of one site. -/
theorem RaisesHeights.cut_eq_zero {𝔼 κ : Type*} {f : κ → ℕ}
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (h : RaisesHeights f 1 A) (e : 𝔼) (N : ℕ)
    (ψ : ConfigL2 𝔼 κ) :
    cut {k : 𝔼 → κ | N < f (k e)} (A (cut {k | f (k e) < N} ψ)) = 0 := by
  refine lp.ext (funext fun k ↦ ?_)
  by_cases hk : N < f (k e)
  · rw [cut_apply_of_mem (show k ∈ {k : 𝔼 → κ | N < f (k e)} from hk)]
    rcases N.eq_zero_or_pos with rfl | hN
    · have h0 : cut {k : 𝔼 → κ | f (k e) < 0} ψ = 0 :=
        lp.ext (funext fun x ↦ cut_apply_of_notMem (Nat.not_lt_zero (f (x e))) ψ)
      rw [h0, map_zero]
    · refine h {e} (N - 1) _ (fun x hx ↦ cut_apply_of_notMem (fun h1 : f (x e) < N ↦
        hx fun y hy ↦ ?_) ψ) k fun h1 ↦ ?_
      · rw [Finset.mem_singleton.1 hy]
        exact Nat.le_sub_one_of_lt h1
      · have h2 : f (k e) ≤ N - 1 + 1 := h1 e (Finset.mem_singleton_self e)
        omega
  · exact cut_apply_of_notMem (show k ∉ {k : 𝔼 → κ | N < f (k e)} from hk) _

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

/-- **The plaquette terms of a compact gauge group are a local interaction**, for a height of the
states of a link that the link variable raises by at most one. The plaquettes are given by the lists
`l p` of their steps; they visit a link at most once, and at most `m` of them contain a link. -/
theorem IsLinkBasis.isLocalInteraction_magneticOperator {𝔼 P : Type*} [DecidableEq 𝔼] [Fintype P]
    {f : κ → ℕ} (h : IsUnitaryLink b f (linkU D) (linkUrev D)) {β : P → ℂ} {B : ℝ}
    (hβ : ∀ p, ‖β p‖ ≤ B) {l : P → List (𝔼 × Bool)} (hl : ∀ p, ((l p).map Prod.fst).Nodup) {m : ℕ}
    (hm : ∀ e, (Finset.univ.filter fun p ↦ e ∈ ((l p).map Prod.fst).toFinset).card ≤ m) :
    IsLocalInteraction (fun p ↦ hb.magneticOperator (β p) (l p))
      (fun p ↦ ((l p).map Prod.fst).toFinset) f (2 * Fintype.card n * B) m where
  mem p := hb.magneticOperator_mem
    (fun _ ht ↦ List.mem_toFinset.2 (List.mem_map_of_mem ht)) _
  isSelfAdjoint p := hb.isSelfAdjoint_magneticOperator _ _
  norm_le p := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_star]
    have h1 := hb.norm_loopOperator_le (l p)
    have h2 := hb.norm_loopOperator_le (reverseSteps (l p))
    have h3 := mul_le_mul (hβ p) h1 (norm_nonneg _) ((norm_nonneg _).trans (hβ p))
    have h4 := mul_le_mul (hβ p) h2 (norm_nonneg _) ((norm_nonneg _).trans (hβ p))
    linarith
  card_le := hm
  raises p e N ψ := by
    have h1 (x : 𝔼) : ((l p).map Prod.fst).count x ≤ 1 := List.nodup_iff_count_le_one.1 (hl p) x
    have h2 := hb.raisesHeights_loopOperator h h1
    have h3 := hb.raisesHeights_loopOperator h (l := reverseSteps (l p)) fun x ↦
      (count_map_fst_reverseSteps (l p) x).trans_le (h1 x)
    exact ((h2.smul (β p)).add (h3.smul (star (β p)))).cut_eq_zero e N ψ

/-- **A link basis exists for every compact matrix group**, with the bound `0` in place of a gap of
the electric energy above the constant function. For a group with several components the electric
energy vanishes on more functions than the constants, and there is no gap. -/
theorem exists_isLinkBasis_zero [DecidableEq ι] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {T : ι → lieAlgebra D} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ hD hU T b ev o 0 := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  obtain ⟨κ, b, ev, s, h⟩ := exists_isAdaptedBasis μ hD hU hTh (isCutoff_span_one D)
  have hcas := h.casimir_eq
  rw [casimir_eq_casimir hT hT'] at hcas
  have hs : s.Nonempty := by
    refine Finset.ne_empty_iff_nonempty.1 ?_
    rintro rfl
    have h1 := h.span_eq
    rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty] at h1
    have h2 : (1 : Space D) ∈ (⊥ : Submodule ℂ (Space D)) :=
      h1 ▸ Submodule.mem_span_singleton_self _
    simpa using congrArg (fun f : Space D ↦ f.val 1) ((Submodule.mem_bot ℂ).1 h2)
  obtain ⟨o, ho⟩ := hs
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h.basis_mem ⟨o, ho⟩)
  have hvac : b o = algebraMap ℂ (Space D) r := by rw [Algebra.algebraMap_eq_smul_one, hr]
  refine ⟨κ, b, ev, o, h.haarInner_eq, hcas, ⟨r, hvac⟩, ?_, fun k _ ↦
    casimir_eigenvalue_nonneg hD hU μ hTh h.haarInner_eq h.casimir_eq k,
    finite_setOf_casimir_le hD hU hT hcas⟩
  have h2 := hcas o
  rw [hvac, casimir_algebraMap, ← hvac, eq_comm, smul_eq_zero] at h2
  exact_mod_cast h2.resolve_right (b.ne_zero o)

/-- The electric energy of a link grows with the square of the height. -/
theorem mul_sq_le_of_casimirHeight {C a₀ a x : ℝ} (hC : 0 < C) (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a)
    (hx : 0 ≤ x) : a₀ * C * ((casimirHeight C x : ℝ) - 1) ^ 2 - a₀ * C ≤ a * x := by
  set N := casimirHeight C x with hN
  have hax : a₀ * x ≤ a * x := mul_le_mul_of_nonneg_right ha hx
  have hCa : 0 ≤ a₀ * C := by positivity
  rcases N.eq_zero_or_pos with h0 | h0
  · rw [h0]
    have : 0 ≤ a₀ * x := by positivity
    norm_num
    linarith
  · have h1 : ¬ casimirHeight C x ≤ N - 1 := by omega
    rw [casimirHeight_le_iff hC, not_le, Nat.cast_sub h0, Nat.cast_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1.le ha₀
    linarith

theorem tendsto_mul_sq_casimirHeight {C a₀ : ℝ} (hC : 0 < C) (ha₀ : 0 < a₀) :
    Tendsto (fun N : ℕ ↦ a₀ * C * ((N : ℝ) - 1) ^ 2 - a₀ * C) atTop atTop := by
  refine tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by positivity) ?_)
  exact (tendsto_pow_atTop two_ne_zero).comp
    (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop)

/-- **The electric energy of a link in the ground state decays faster than every exponential in
`√(E²)`, uniformly in the lattice**, for every compact gauge group and at every coupling. For given
`C`, `a₀ > 0`, `B`, `m` and every rate `A` there is `M₀` with the following property. Let
`H = Σ_e a_e E_e² + Σ_p (β_p tr W_p + β̄_p tr W_p†)`, `a_e ≥ a₀`, `|β_p| ≤ B`, on finitely many
links, with at most `m` plaquettes at a link, and let `H Ω = E₀ Ω` for a lower bound `E₀` of `H` on
all states. Then the part of `Ω` with `⌈√(E_e²/C)⌉ > M`, `M ≥ M₀`, has norm at most
`e^{-A M} ‖Ω‖`. -/
theorem IsLinkBasis.exists_norm_cut_casimirHeight_le (hev : ∀ k, 0 ≤ ev k) {C : ℝ} (hC : 0 < C)
    (h : IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D)) {a₀ B : ℝ}
    (ha₀ : 0 < a₀) (hB : 0 ≤ B) (m : ℕ) (A : ℝ) :
    ∃ M₀ : ℕ, ∀ {𝔼 P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P] {a : 𝔼 → ℝ} {β : P → ℂ}
      {l : P → List (𝔼 × Bool)} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}, (∀ e, a₀ ≤ a e) →
      (∀ p, ‖β p‖ ≤ B) → (∀ p, ((l p).map Prod.fst).Nodup) →
      (∀ e, (Finset.univ.filter fun p ↦ e ∈ ((l p).map Prod.fst).toFinset).card ≤ m) →
      (∀ y : ConfigL2 𝔼 κ, (Function.support y).Finite → E₀ * ‖y‖ ^ 2 ≤
        energyForm (fun k ↦ ∑ e, a e * ev (k e)) (∑ p, hb.magneticOperator (β p) (l p)) y) →
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (l p)) Ω k = E₀ * Ω k) →
      ∀ (e : 𝔼) (M : ℕ), M₀ ≤ M →
        ‖cut {k : 𝔼 → κ | M < casimirHeight C (ev (k e))} Ω‖ ≤ Real.exp (-(A * M)) * ‖Ω‖ := by
  obtain ⟨M₀, hM₀⟩ := exists_norm_cut_height_le (tendsto_mul_sq_casimirHeight hC ha₀) 0
    (τ := 2 * Fintype.card n * B) (by positivity) m A
  refine ⟨M₀, fun {𝔼 P _ _ _ a β l Ω E₀} ha hβ hl hm hE hΩ ↦ ?_⟩
  have hT := hb.isLocalInteraction_magneticOperator h hβ hl hm
  have hu (e : 𝔼) (k : κ) := mul_sq_le_of_casimirHeight hC ha₀.le (ha e) (hev k)
  have ho (e : 𝔼) : a e * ev o ≤ 0 := by rw [hb.ev_vacuum, mul_zero]
  have h1 := hM₀ (u := fun e k ↦ a e * ev k) (o := o) hT hu ho hE hΩ
  exact h1

end YangMills

end LGT

end
