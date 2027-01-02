/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HopParts
import LGTLean.Models.YangMills.ColourConfig

/-!
# The second order of the hopping of a meson

The setting is that of `LGTLean/Examples/MesonStates.lean`: `|e⟩` is the meson on the link `e`, a
quark and a hole at the ends and one flux quantum between them, with the energy `ε = 2 M + a C_F`.
Let `T` be the sum of the hopping terms, `τ_e` the amplitude of the hop that creates the meson on
`e`, and `N` the number of the colours. This file computes the second order of perturbation theory
(`LGT.PatternGap.secondForm`), minus that of the state without energy.

* **Between different links** it is `τ_e τ̄_{e'} k_{e e'} / ε` with the number `k_{e e'} ∈ {0, 1}`
  of the common vertices. There
  are two ways from `e'` to `e`: the meson on `e'` is annihilated and then the one on `e` is
  created, `N τ_e τ̄_{e'} / ε`, or the other way round, `-(N - k_{e e'}) τ_e τ̄_{e'} / ε`.
* **On one link** it is the sum of the contributions of the neighbours, `|t_f|² k_{e f} / ε`, of
  `2 N |t_e|² / ε`, and of `-2 (N - 1) |t_e|² / σ` with the energy
  `σ = 2 M + a (C₂ - C_F)` of a second quark and a second hole at the ends of `e`, where
  `C₂ = (N + 1) (N - 2) / N` belongs to the antisymmetric tensors of the second rank.

Both are `LGT.YangMills.MatterSites.IsFreeModel.secondForm_mesonState`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-- **The resolvent on a sum of eigenvectors** of the energy. -/
theorem resolventForm_sum_eigenvectors {X ι : Type*} [Fintype ι] {d : X → ℝ} {ε : ℝ}
    {φ : ℓ²(X, ℂ)} {ψ : ι → ℓ²(X, ℂ)} {w : ι → ℝ} (hψ : ∀ i x, ψ i x ≠ 0 → d x = w i) :
    resolventForm d ε φ (∑ i, ψ i) = ∑ i, (((w i - ε)⁻¹ : ℝ) : ℂ) * ⟪φ, ψ i⟫_ℂ := by
  have h1 : resolventForm d ε φ (∑ i, ψ i) =
      ⟪φ, ∑ i, (((w i - ε)⁻¹ : ℝ) : ℂ) • ψ i⟫_ℂ := by
    rw [lp.inner_eq_tsum, resolventForm]
    refine tsum_congr fun x ↦ ?_
    rw [RCLike.inner_apply, lp.coeFn_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = (((w i - ε)⁻¹ : ℝ) : ℂ) * ψ i x * _
    by_cases hx : ψ i x = 0
    · simp [hx]
    · rw [hψ i x hx]
      ring
  rw [h1, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inner_smul_right _ _ _

end PatternGap

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji M : ℝ}
  {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ}
  [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : MeasureTheory.Measure G}
  [MeasureTheory.IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji M s a₀ C ev n T Λ J)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hb : IsLinkBasis μ hD hU T b ev o c)

variable (Λ s) in
/-- The number of the common vertices of two different links, counted in each sublattice. -/
def commonEnds (e e' : E) : ℝ :=
  (if fullEnd Λ s e = fullEnd Λ s e' then 1 else 0) +
    if freeEnd Λ s e = freeEnd Λ s e' then 1 else 0

omit [DecidableEq E] [Fintype V] [Fintype E] in
theorem commonEnds_comm (e e' : E) : commonEnds Λ s e e' = commonEnds Λ s e' e := by
  simp only [commonEnds, eq_comm]

/-! ### The state without energy -/

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Nonempty n] in
theorem staggeredVacuum_free (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e)) (e : E) :
    (staggeredVacuum n E (κ := κ) o s (.inr (freeEnd Λ s e))).2 = ∅ := by
  change fill n (s _ || false) = ∅
  rw [s_freeEnd hs]
  rfl

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Nonempty n] in
theorem staggeredVacuum_full (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e)) (e : E) :
    (staggeredVacuum n E (κ := κ) o s (.inr (fullEnd Λ s e))).2 = Finset.univ := by
  change fill n (s _ || false) = Finset.univ
  rw [s_fullEnd hs]
  rfl

theorem eq_of_ketL2_ne_zero {X : Type*} {y x : X} (h : (ketL2 y : ℓ²(X, ℂ)) x ≠ 0) : x = y := by
  classical
  rw [ketL2_apply] at h
  by_contra h0
  exact h (ite_eq_right h0)

include hm hU hUl

/-- No quark returns in the state without energy. -/
theorem IsFreeModel.downHop_vacuum (e : E) :
    downHop b Λ s r e (ketL2 (staggeredVacuum n E o s)) = 0 :=
  downHop_eq_zero hm.bipartite hU hUl r fun ξ hξ ↦ by
    rw [eq_of_ketL2_ne_zero hξ]
    exact .inl (staggeredVacuum_free hm.bipartite e)

/-- `h_e† h_e = N` on the state without energy. -/
theorem IsFreeModel.downHop_upHop_vacuum (e : E) :
    downHop b Λ s r e (upHop b Λ s r e (ketL2 (staggeredVacuum n E o s))) =
      (Fintype.card n : ℂ) • ketL2 (staggeredVacuum n E o s) := by
  rw [downHop_upHop hU hUl r (q := Fintype.card n) fun ξ hξ ↦ ?_, hm.downHop_vacuum r hU hUl,
    map_zero, zero_add, Complex.ofReal_natCast]
  rw [eq_of_ketL2_ne_zero hξ, staggeredVacuum_free hm.bipartite, staggeredVacuum_full hm.bipartite,
    Finset.card_empty, Finset.card_univ]
  simp

/-- **The meson is created by the hop** `h_e`, with the norm `√N`. -/
theorem IsFreeModel.upHop_vacuum (e : E) :
    upHop b Λ s r e (ketL2 (staggeredVacuum n E o s)) =
      ((Real.sqrt (Fintype.card n) : ℝ) : ℂ) • mesonState b Λ o s r e := by
  have h1 : hoppedVacuum (n := n) b Λ o s r e =
      upHop b Λ s r e (ketL2 (staggeredVacuum n E o s)) := by
    have h2 : hopAmplitude Λ s (fun _ ↦ 1) e = 1 := by
      rw [hopAmplitude]; split_ifs <;> simp
    rw [hoppedVacuum, quarkTerm_hop_eq (s := s) hU hUl r e, h2, star_one, one_smul, one_smul,
      _root_.add_apply, hm.downHop_vacuum r hU hUl, add_zero]
  have h3 : ‖hoppedVacuum (n := n) b Λ o s r e‖ = Real.sqrt (Fintype.card n) := by
    refine (Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg _) (norm_nonneg _)).2 ?_ |>.symm
    have h4 : ((‖hoppedVacuum (n := n) b Λ o s r e‖ ^ 2 : ℝ) : ℂ) = Fintype.card n := by
      rw [Complex.ofReal_pow]
      refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hoppedVacuum (n := n) b Λ o s r e)).symm.trans ?_
      rw [h1, inner_upHop_left hU hUl, hm.downHop_upHop_vacuum r hU hUl, inner_smul_right,
        inner_self_eq_norm_sq_to_K, norm_ketL2_eq_one]
      simp
    rw [← sq]
    exact_mod_cast h4.symm
  have h5 : 0 < Real.sqrt (Fintype.card n) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  rw [mesonState, h3, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h5.ne', Complex.ofReal_one,
    one_smul, h1]

/-! ### The hops of a meson -/

include hb

/-- The numbers of the quarks in a meson at the ends of another link, or of the same one. -/
theorem IsFreeModel.card_mesonState {e : E} {x : E ⊕ V → κ × Finset n}
    (hx : mesonState b Λ o s r e x ≠ 0) (g : E) :
    ((x (.inr (freeEnd Λ s g))).2.card : ℝ) = (if freeEnd Λ s e = freeEnd Λ s g then 1 else 0) ∧
      ((x (.inr (fullEnd Λ s g))).2.card : ℝ) =
        Fintype.card n - if fullEnd Λ s e = fullEnd Λ s g then 1 else 0 := by
  have h := hm.isMesonConfig r hU hUl hb hx
  have hs := hm.bipartite
  constructor
  · split_ifs with h1
    · rw [← h1, h.quark, Nat.cast_one]
    · rw [h.vertex _ (Ne.symm h1) (fullEnd_ne_freeEnd hs e g).symm, staggeredVacuum_free hs]
      simp
  · split_ifs with h1
    · rw [← h1, eq_sub_iff_add_eq]
      exact_mod_cast h.hole
    · rw [h.vertex _ (fullEnd_ne_freeEnd hs g e) (Ne.symm h1), staggeredVacuum_full hs,
        Finset.card_univ, sub_zero]

/-- The meson on `e` is annihilated along `e` only, on a lattice without double links. -/
theorem IsFreeModel.downHop_mesonState
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (e g : E) : downHop b Λ s r g (mesonState (n := n) b Λ o s r e) =
      if g = e then ((Real.sqrt (Fintype.card n) : ℝ) : ℂ) • ketL2 (staggeredVacuum n E o s)
        else 0 := by
  have h5 : 0 < Real.sqrt (Fintype.card n) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  split_ifs with hge
  · subst hge
    have h1 := hm.downHop_upHop_vacuum (b := b) r hU hUl g
    rw [hm.upHop_vacuum r hU hUl, map_smul] at h1
    have h2 : ((Real.sqrt (Fintype.card n) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h5.ne'
    refine (smul_right_injective _ h2) ?_
    beta_reduce
    rw [h1, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  · refine downHop_eq_zero hm.bipartite hU hUl r fun ξ hξ ↦ ?_
    obtain ⟨h1, h2⟩ := hm.card_mesonState r hU hUl hb hξ g
    by_cases h3 : freeEnd Λ s e = freeEnd Λ s g
    · right
      have h4 : fullEnd Λ s e ≠ fullEnd Λ s g := fun h ↦ hge (hΛ _ _ h h3).symm
      rw [ite_eq_right h4, sub_zero] at h2
      exact Finset.eq_univ_of_card _ (by exact_mod_cast h2)
    · left
      rw [ite_eq_right h3] at h1
      exact Finset.card_eq_zero.1 (by exact_mod_cast h1)

/-- **The square norm after a hop of a meson**: `N` minus the number of the common vertices. -/
theorem IsFreeModel.inner_upHop_mesonState
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    {e g : E} (hge : g ≠ e) (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) :
    ⟪upHop b Λ s r g ψ, upHop b Λ s r g (mesonState b Λ o s r e)⟫_ℂ =
      ((Fintype.card n - commonEnds Λ s e g : ℝ) : ℂ) * ⟪ψ, mesonState b Λ o s r e⟫_ℂ := by
  rw [inner_upHop_left hU hUl, downHop_upHop hU hUl r (q := Fintype.card n - commonEnds Λ s e g)
    fun ξ hξ ↦ ?_, hm.downHop_mesonState r hU hUl hb hΛ, ite_eq_right hge, map_zero, zero_add,
    inner_smul_right]
  obtain ⟨h1, h2⟩ := hm.card_mesonState r hU hUl hb hξ g
  rw [h1, h2, commonEnds]
  ring

/-- **A second quark and a second hole at the ends of the same link**: the square norm is
`2 (N - 1)`. -/
theorem IsFreeModel.inner_upHop_mesonState_self
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (e : E) : ⟪upHop b Λ s r e (mesonState (n := n) b Λ o s r e),
      upHop b Λ s r e (mesonState b Λ o s r e)⟫_ℂ = ((2 * (Fintype.card n - 1) : ℝ) : ℂ) := by
  rw [inner_upHop_left hU hUl, downHop_upHop hU hUl r (q := Fintype.card n - 2)
    fun ξ hξ ↦ ?_, hm.downHop_mesonState r hU hUl hb hΛ, ite_eq_left rfl, map_smul,
    hm.upHop_vacuum r hU hUl, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), ← add_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hm.norm_mesonState r hU hUl]
  · push_cast
    ring
  · obtain ⟨h1, h2⟩ := hm.card_mesonState r hU hUl hb hξ e
    rw [h1, h2, ite_eq_left rfl, ite_eq_left rfl]
    ring

/-! ### The energies -/

omit hb in
/-- **The energy after a hop**: the energy of a quark, of a hole and the change of the flux. -/
theorem IsFreeModel.sum_quarkHoleEnergy_upHop {e : E} {x ξ : E ⊕ V → κ × Finset n}
    (h : upHop b Λ s r e (ketL2 ξ) x ≠ 0) : ∑ i, quarkHoleEnergy o u s M Ji i x =
      ∑ i, quarkHoleEnergy o u s M Ji i ξ + 2 * M +
        a₀ * (ev (x (.inl e)).1 - ev (ξ (.inl e)).1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := of_upHop hm.bipartite hU hUl r (o := o) h
  have hs := hm.bipartite
  have hne := fullEnd_ne_freeEnd hs e e
  rw [sum_quarkHoleEnergy hm.add_eq, sum_quarkHoleEnergy hm.add_eq]
  have k1 : ∑ e, a₀ * ev (x (.inl e)).1 - ∑ e, a₀ * ev (ξ (.inl e)).1 =
      a₀ * (ev (x (.inl e)).1 - ev (ξ (.inl e)).1) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single e fun e' he' ↦ by rw [h4 e' he', sub_self]]
    ring
  have k2 : ∑ v, (if s v then M * (Fintype.card n - ((x (.inr v)).2.card : ℝ))
        else M * (x (.inr v)).2.card) -
      ∑ v, (if s v then M * (Fintype.card n - ((ξ (.inr v)).2.card : ℝ))
        else M * (ξ (.inr v)).2.card) = 2 * M := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add (fullEnd Λ s e) (freeEnd Λ s e) hne
      fun v hv ↦ by rw [h3 v hv.2 hv.1, sub_self]]
    simp only [s_fullEnd hs, s_freeEnd hs, ite_true, Bool.false_eq_true, ite_false]
    rw [h1, ← h2]
    push_cast
    ring
  have k3 : ∑ c, (if idleValue o ∅ c x = 1 then (0 : ℝ) else Ji) =
      ∑ c, if idleValue o ∅ c ξ = 1 then 0 else Ji :=
    Finset.sum_congr rfl fun c _ ↦ by rw [h5]
  linarith

omit [Fintype V] [Fintype E] hm hU hUl hb [Nonempty n] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [DecidableEq V] [DecidableEq E]
  [LinearOrder n] [Fintype n] in
/-- States without common configurations are orthogonal. -/
theorem inner_eq_zero_of_forall {X : Type*} {φ ψ : ℓ²(X, ℂ)} (h : ∀ x, φ x ≠ 0 → ψ x ≠ 0 → False) :
    ⟪φ, ψ⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hx : φ x = 0
  · rw [hx, inner_zero_left]
  · rw [not_not.1 fun h' ↦ h x hx h', inner_zero_right]

/-- The energy of a second quark and a second hole at the ends of the link of a meson. -/
def doublePairEnergy (N : ℕ) (M a₀ C : ℝ) : ℝ := 2 * M + a₀ * (antisymmetricCasimir N - C)

/-- **Two mesons on different links**: the links with flux and the energy. -/
theorem IsFreeModel.of_upHop_mesonState {e g : E} (hge : g ≠ e) {x : E ⊕ V → κ × Finset n}
    (hx : upHop b Λ s r g (mesonState b Λ o s r e) x ≠ 0) :
    (∀ e', (x (.inl e')).1 ≠ o ↔ e' = g ∨ e' = e) ∧
      ∑ i, quarkHoleEnergy o u s M Ji i x = 2 * (2 * M + a₀ * C) := by
  obtain ⟨ξ, hξ, h1⟩ := LGT.exists_ne_zero_of_apply_ne_zero hx
  have h2 := hm.isMesonConfig r hU hUl hb hξ
  have h3 : (ξ (.inl g)).1 = o := congrArg Prod.fst (h2.link g hge)
  have h4 := energy_of_upHop (s := s) hU hUl r hb hm.casimir h3 h1
  have h5 := (of_upHop hm.bipartite hU hUl r (o := o) h1).2.2.2.1
  refine ⟨fun e' ↦ ?_, ?_⟩
  · by_cases h6 : e' = g
    · rw [h6]
      exact ⟨fun _ ↦ .inl rfl, fun _ ↦ hm.ev_ne hU hb h4⟩
    · rw [h5 e' h6]
      by_cases h7 : e' = e
      · rw [h7]
        exact ⟨fun _ ↦ .inr rfl, fun _ ↦ hm.ev_ne hU hb h2.energy⟩
      · rw [h2.link e' h7]
        simp [h6, h7]
  · rw [hm.sum_quarkHoleEnergy_upHop r hU hUl h1, hm.sum_quarkHoleEnergy_meson hU hb h2, h4, h3,
      hb.ev_vacuum]
    ring

/-- **Two quarks and two holes at the ends of one link**: the links with flux, the numbers of the
quarks and the energy. -/
theorem IsFreeModel.of_upHop_mesonState_self [DecidableEq ι] (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) {e : E} {x : E ⊕ V → κ × Finset n}
    (hx : upHop b Λ s r e (mesonState b Λ o s r e) x ≠ 0) :
    (∀ e' ≠ e, (x (.inl e')).1 = o) ∧ (∀ g, (x (.inr (freeEnd Λ s g))).2.card =
        if freeEnd Λ s e = freeEnd Λ s g then 2 else 0) ∧
      (∀ g, (x (.inr (fullEnd Λ s g))).2.card + (if fullEnd Λ s e = fullEnd Λ s g then 2 else 0) =
        Fintype.card n) ∧ ∑ i, quarkHoleEnergy o u s M Ji i x =
          2 * M + a₀ * C + doublePairEnergy (Fintype.card n) M a₀ C := by
  have hs := hm.bipartite
  obtain ⟨ξ, hξ, h1⟩ := LGT.exists_ne_zero_of_apply_ne_zero hx
  have h2 := hm.isMesonConfig r hU hUl hb hξ
  obtain ⟨c1, c2, c3, h5, -⟩ := of_upHop hs hU hUl r (o := o) h1
  have h4 : ev (x (.inl e)).1 = antisymmetricCasimir (Fintype.card n) := by
    refine energy_of_upHop_upHop hs hU hUl r hb hT hD0
      (ξ := staggeredVacuum n E o s) rfl ?_
    rw [hm.upHop_vacuum r hU hUl, map_smul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne') hx
  have hc := fun g ↦ hm.card_mesonState r hU hUl hb hξ g
  refine ⟨fun e' he' ↦ by rw [h5 e' he', h2.link e' he'], fun g ↦ ?_, fun g ↦ ?_, ?_⟩
  · split_ifs with h
    · rw [← h, c1, h2.quark]
    · rw [c3 _ (Ne.symm h) (fullEnd_ne_freeEnd hs e g).symm]
      have h6 := (hc g).1
      rw [ite_eq_right h] at h6
      exact_mod_cast h6
  · split_ifs with h
    · rw [← h]
      have h6 := h2.hole
      omega
    · rw [c3 _ (fullEnd_ne_freeEnd hs g e) (Ne.symm h), add_zero]
      have h6 := (hc g).2
      rw [ite_eq_right h, sub_zero] at h6
      exact_mod_cast h6
  · rw [hm.sum_quarkHoleEnergy_upHop r hU hUl h1, hm.sum_quarkHoleEnergy_meson hU hb h2, h4,
      h2.energy, doublePairEnergy]
    ring

/-- The order of two hops is irrelevant. -/
theorem IsFreeModel.upHop_mesonState_comm {e g : E} (hge : g ≠ e) :
    upHop b Λ s r g (mesonState (n := n) b Λ o s r e) =
      upHop b Λ s r e (mesonState b Λ o s r g) := by
  have h2 : ((Real.sqrt (Fintype.card n) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  refine smul_right_injective _ h2 ?_
  beta_reduce
  rw [← map_smul, ← map_smul, ← hm.upHop_vacuum r hU hUl, ← hm.upHop_vacuum r hU hUl]
  exact upHop_comm hm.bipartite hU hUl r hge _

/-- **The scalar products of the states after a hop of a meson.** -/
theorem IsFreeModel.inner_upHop_upHop [DecidableEq ι] (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (g e g' e' : E) : ⟪upHop b Λ s r g (mesonState (n := n) b Λ o s r e),
      upHop b Λ s r g' (mesonState b Λ o s r e')⟫_ℂ =
        ((if g = g' ∧ e = e' then (if g = e then 2 * (Fintype.card n - 1)
            else Fintype.card n - commonEnds Λ s e g)
          else if g = e' ∧ g' = e then Fintype.card n - commonEnds Λ s e g else 0 : ℝ) : ℂ) := by
  have hself : ∀ e, ⟪mesonState (n := n) b Λ o s r e, mesonState b Λ o s r e⟫_ℂ = 1 := fun e ↦ by
    rw [inner_self_eq_norm_sq_to_K, hm.norm_mesonState r hU hUl]; simp
  by_cases h1 : g = g' ∧ e = e'
  · obtain ⟨rfl, rfl⟩ := h1
    rw [ite_eq_left ⟨rfl, rfl⟩]
    by_cases h2 : g = e
    · subst h2
      rw [ite_eq_left rfl, hm.inner_upHop_mesonState_self r hU hUl hb hΛ]
    · rw [ite_eq_right h2, hm.inner_upHop_mesonState r hU hUl hb hΛ h2, hself, mul_one]
  rw [ite_eq_right h1]
  by_cases h2 : g = e' ∧ g' = e
  · obtain ⟨rfl, rfl⟩ := h2
    have h3 : g ≠ g' := fun h ↦ h1 ⟨h, h.symm⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, ← hm.upHop_mesonState_comm r hU hUl hb h3,
      hm.inner_upHop_mesonState r hU hUl hb hΛ h3, hself, mul_one]
  rw [ite_eq_right h2, Complex.ofReal_zero]
  refine inner_eq_zero_of_forall fun x hx hx' ↦ ?_
  by_cases h3 : g = e
  · subst h3
    obtain ⟨k1, k2, k3, -⟩ := hm.of_upHop_mesonState_self r hU hUl hb hT hD0 hx
    by_cases h4 : g' = e'
    · subst h4
      obtain ⟨l1, l2, l3, -⟩ := hm.of_upHop_mesonState_self r hU hUl hb hT hD0 hx'
      have h5 := (k2 g).symm.trans (l2 g)
      have h6 := (k3 g).trans (l3 g).symm
      rw [ite_eq_left rfl] at h5 h6
      refine h1 ⟨(hΛ g' g ?_ ?_).symm, (hΛ g' g ?_ ?_).symm⟩ <;> by_contra h7 <;>
        simp [h7] at h5 h6
    · have k4 := (hm.of_upHop_mesonState r hU hUl hb h4 hx').1
      by_cases h5 : g' = g
      · exact (k4 e').2 (.inr rfl) (k1 e' fun h ↦ h4 (h5.trans h.symm))
      · exact (k4 g').2 (.inl rfl) (k1 g' h5)
  · have k1 := (hm.of_upHop_mesonState r hU hUl hb h3 hx).1
    by_cases h4 : g' = e'
    · subst h4
      obtain ⟨l1, -⟩ := hm.of_upHop_mesonState_self r hU hUl hb hT hD0 hx'
      by_cases h5 : g = g'
      · exact (k1 e).2 (.inr rfl) (l1 e fun h ↦ h3 (h5.trans h.symm))
      · exact (k1 g).2 (.inl rfl) (l1 g h5)
    · have l1 := (hm.of_upHop_mesonState r hU hUl hb h4 hx').1
      have m1 := (l1 g).1 ((k1 g).2 (.inl rfl))
      have m2 := (l1 e).1 ((k1 e).2 (.inr rfl))
      rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
      · exact h3 (m1.trans m2.symm)
      · exact h1 ⟨m1, m2⟩
      · exact h2 ⟨m1, m2.symm⟩
      · exact h3 (m1.trans m2.symm)

/-! ### The second order -/

variable (b Λ o s t) in
/-- The parts of the sum of the hopping terms on a meson: the meson is annihilated, or there is a
second quark and a second hole at the ends of the link `g`. -/
def hopTerms (r : V ↪ ℕ) (e : E) : Option E → ConfigL2 (E ⊕ V) (κ × Finset n)
  | none => (star (hopAmplitude Λ s t e) * ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)) •
      ketL2 (staggeredVacuum n E o s)
  | some g => hopAmplitude Λ s t g • upHop b Λ s r g (mesonState b Λ o s r e)

/-- The energies of these states. -/
def hopEnergies (N : ℕ) (M a₀ C : ℝ) (e : E) : Option E → ℝ
  | none => 0
  | some g => if g = e then 2 * M + a₀ * C + doublePairEnergy N M a₀ C else 2 * (2 * M + a₀ * C)

theorem IsFreeModel.sum_quarkTerm_mesonState
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (e : E) : (∑ g : E, quarkTerm b Λ plaq β t r (.inr g)) (mesonState b Λ o s r e) =
      ∑ j, hopTerms (n := n) b Λ o t s r e j := by
  rw [_root_.sum_apply, Fintype.sum_option]
  have h1 : ∀ g, quarkTerm b Λ plaq β t r (.inr g) (mesonState b Λ o s r e) =
      (if g = e then hopTerms (n := n) b Λ o t s r e none else 0) +
        hopTerms b Λ o t s r e (some g) := fun g ↦ by
    rw [quarkTerm_hop_eq (s := s) hU hUl r g, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, hm.downHop_mesonState r hU hUl hb hΛ, add_comm]
    congr 1
    split_ifs with h
    · rw [h, smul_smul]; rfl
    · rw [smul_zero]
  rw [Finset.sum_congr rfl fun g _ ↦ h1 g, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ e)]

theorem IsFreeModel.energy_hopTerms [DecidableEq ι] (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) {e : E} {j : Option E}
    {x : E ⊕ V → κ × Finset n} (hx : hopTerms b Λ o t s r e j x ≠ 0) :
    ∑ i, quarkHoleEnergy o u s M Ji i x = hopEnergies (Fintype.card n) M a₀ C e j := by
  have key : ∀ {z : ℂ} {φ : ConfigL2 (E ⊕ V) (κ × Finset n)}, (z • φ) x ≠ 0 → φ x ≠ 0 :=
    fun {z φ} h ↦ right_ne_zero_of_mul (a := z) h
  rcases j with _ | g
  · rw [eq_of_ketL2_ne_zero (key hx)]
    exact Finset.sum_eq_zero fun i _ ↦ hm.quarkHoleEnergy_vacuum i
  · by_cases h : g = e
    · subst h
      rw [(hm.of_upHop_mesonState_self r hU hUl hb hT hD0 (key hx)).2.2.2]
      exact (ite_eq_left rfl).symm
    · rw [(hm.of_upHop_mesonState r hU hUl hb h (key hx)).2]
      exact (ite_eq_right h).symm

/-- The scalar products of the parts. -/
theorem IsFreeModel.inner_hopTerms [DecidableEq ι] (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (e e' : E) (i j : Option E) :
    ⟪hopTerms (n := n) b Λ o t s r e i, hopTerms b Λ o t s r e' j⟫_ℂ = match i, j with
      | none, none => hopAmplitude Λ s t e * star (hopAmplitude Λ s t e') * Fintype.card n
      | none, some _ => 0
      | some _, none => 0
      | some g, some g' => star (hopAmplitude Λ s t g) * hopAmplitude Λ s t g' *
        ((if g = g' ∧ e = e' then (if g = e then 2 * (Fintype.card n - 1)
            else Fintype.card n - commonEnds Λ s e g)
          else if g = e' ∧ g' = e then Fintype.card n - commonEnds Λ s e g else 0 : ℝ) : ℂ) := by
  have hv : ∀ (g e : E) (x : E ⊕ V → κ × Finset n),
      upHop b Λ s r g (mesonState b Λ o s r e) x ≠ 0 →
        (ketL2 (staggeredVacuum n E o s) : ConfigL2 (E ⊕ V) (κ × Finset n)) x ≠ 0 → False :=
    fun g e x hx hx' ↦ by
      obtain ⟨ξ, -, h1⟩ := LGT.exists_ne_zero_of_apply_ne_zero hx
      have h2 := (of_upHop hm.bipartite hU hUl r (o := o) h1).1
      rw [eq_of_ketL2_ne_zero hx', staggeredVacuum_free hm.bipartite, Finset.card_empty] at h2
      omega
  have hsq : ((Real.sqrt (Fintype.card n) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card n) : ℝ) : ℂ) =
      Fintype.card n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rcases i with _ | g <;> rcases j with _ | g'
  · simp only [hopTerms, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_ketL2_eq_one, map_mul, Complex.conj_ofReal, Complex.star_def, Complex.conj_conj,
      Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one]
    linear_combination hopAmplitude Λ s t e * starRingEnd ℂ (hopAmplitude Λ s t e') * hsq
  · simp only [hopTerms, inner_smul_left, inner_smul_right]
    rw [inner_eq_zero_of_forall fun x hx hx' ↦ hv g' e' x hx' hx, mul_zero, mul_zero]
  · simp only [hopTerms, inner_smul_left, inner_smul_right]
    rw [inner_eq_zero_of_forall (hv g e), mul_zero, mul_zero]
  · simp only [hopTerms, inner_smul_left, inner_smul_right]
    rw [hm.inner_upHop_upHop r hU hUl hb hT hD0 hΛ, Complex.star_def]
    ring

/-- There is no first order, and the second order of the state without energy. -/
theorem IsFreeModel.secondForm_eq
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (hfirst : ∀ e e', ⟪mesonState (n := n) b Λ o s r e,
      (∑ g : E, quarkTerm b Λ plaq β t r (.inr g)) (mesonState b Λ o s r e')⟫_ℂ = 0)
    (hfirst0 : ⟪(ketL2 (staggeredVacuum n E o s) : ConfigL2 (E ⊕ V) (κ × Finset n)),
      (∑ g : E, quarkTerm b Λ plaq β t r (.inr g)) (ketL2 (staggeredVacuum n E o s))⟫_ℂ = 0)
    (e e' : E) :
    secondForm (fun x ↦ ∑ i, quarkHoleEnergy o u s M Ji i x) (2 * M + a₀ * C)
      (∑ g : E, quarkTerm b Λ plaq β t r (.inr g)) (staggeredVacuum n E o s)
        (mesonState b Λ o s r e) (mesonState b Λ o s r e') =
      -resolventForm (fun x ↦ ∑ i, quarkHoleEnergy o u s M Ji i x) (2 * M + a₀ * C)
        (∑ j, hopTerms b Λ o t s r e j) (∑ j, hopTerms b Λ o t s r e' j) +
      if e = e' then ((∑ g, ‖t g‖ ^ 2 * Fintype.card n / (2 * M + a₀ * C) : ℝ) : ℂ) else 0 := by
  have hvac : (∑ g : E, quarkTerm b Λ plaq β t r (.inr g)) (ketL2 (staggeredVacuum n E o s)) =
      ∑ g, (hopAmplitude Λ s t g * ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)) •
        mesonState (n := n) b Λ o s r g := by
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [quarkTerm_hop_eq (s := s) hU hUl r g, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, hm.downHop_vacuum r hU hUl, smul_zero, add_zero,
      hm.upHop_vacuum r hU hUl, smul_smul]
  have h1 := resolventForm_sum_eigenvectors
    (d := fun x ↦ ∑ i, quarkHoleEnergy o u s M Ji i x) (ε := 0)
    (φ := ∑ g, (hopAmplitude Λ s t g * ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)) •
        mesonState (n := n) b Λ o s r g)
    (ψ := fun g ↦ (hopAmplitude Λ s t g * ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)) •
        mesonState (n := n) b Λ o s r g) (w := fun _ ↦ 2 * M + a₀ * C) fun g x hx ↦
      hm.sum_quarkHoleEnergy_meson hU hb (hm.isMesonConfig r hU hUl hb (right_ne_zero_of_mul
        (a := hopAmplitude Λ s t g * ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)) hx))
  have ho := hm.orthonormal_mesonState r hU hUl hb
  rw [secondForm, hfirst, hfirst0, zero_mul, sub_zero, zero_add, hvac, h1,
    hm.sum_quarkTerm_mesonState r hU hUl hb hΛ, hm.sum_quarkTerm_mesonState r hU hUl hb hΛ,
    orthonormal_iff_ite.1 ho, mul_ite, mul_one, mul_zero]
  congr 1
  split_ifs
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [inner_smul_right, sum_inner, Finset.sum_eq_single g, inner_smul_left,
      orthonormal_iff_ite.1 ho, ite_eq_left rfl, sub_zero, ← norm_hopAmplitude (Λ := Λ) (s := s)]
    · have h2 : ((Real.sqrt (Fintype.card n) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card n) : ℝ) : ℂ) =
          Fintype.card n := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      have h3 := Complex.mul_conj' (hopAmplitude Λ s t g)
      rw [map_mul, Complex.conj_ofReal]
      push_cast
      rw [← h2, ← h3]
      ring
    · intro g' _ hg'
      rw [inner_smul_left, orthonormal_iff_ite.1 ho, ite_eq_right hg', mul_zero]
    · intro h; exact absurd (Finset.mem_univ g) h
  · rfl

/-- **The second order of the hopping of a meson.** Between different links it is
`τ_e τ̄_{e'} k_{e e'} / ε` with the number `k_{e e'}` of the common vertices, on one link it is
`2 N |t_e|² / ε - 2 (N - 1) |t_e|² / σ + ∑_{g ≠ e} |t_g|² k_{e g} / ε`, with `ε = 2 M + a₀ C` and
`σ = 2 M + a₀ (C₂ - C)`. -/
theorem IsFreeModel.secondForm_mesonState [DecidableEq ι] (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (hσ : 0 < doublePairEnergy (Fintype.card n) M a₀ C)
    (hfirst : ∀ e e', ⟪mesonState (n := n) b Λ o s r e,
      (∑ g : E, quarkTerm b Λ plaq β t r (.inr g)) (mesonState b Λ o s r e')⟫_ℂ = 0)
    (hfirst0 : ⟪(ketL2 (staggeredVacuum n E o s) : ConfigL2 (E ⊕ V) (κ × Finset n)),
      (∑ g : E, quarkTerm b Λ plaq β t r (.inr g)) (ketL2 (staggeredVacuum n E o s))⟫_ℂ = 0)
    (e e' : E) :
    secondForm (fun x ↦ ∑ i, quarkHoleEnergy o u s M Ji i x) (2 * M + a₀ * C)
      (∑ g : E, quarkTerm b Λ plaq β t r (.inr g)) (staggeredVacuum n E o s)
        (mesonState b Λ o s r e) (mesonState b Λ o s r e') =
      if e = e' then ((2 * Fintype.card n * ‖t e‖ ^ 2 / (2 * M + a₀ * C) -
          2 * (Fintype.card n - 1) * ‖t e‖ ^ 2 / doublePairEnergy (Fintype.card n) M a₀ C +
            ∑ g with g ≠ e, ‖t g‖ ^ 2 * commonEnds Λ s e g / (2 * M + a₀ * C) : ℝ) : ℂ)
        else hopAmplitude Λ s t e * star (hopAmplitude Λ s t e') * commonEnds Λ s e e' /
          ((2 * M + a₀ * C : ℝ) : ℂ) := by
  have hε : 0 < 2 * M + a₀ * C :=
    add_pos (mul_pos two_pos (hm.pos.trans_le hm.le_mass)) (mul_pos hm.coupling_pos hm.flux_pos)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card n : ℝ) := ⟨_, rfl⟩
  rw [← hN]
  set ε := 2 * M + a₀ * C with hεdef
  set σ := doublePairEnergy (Fintype.card n) M a₀ C with hσdef
  rw [hm.secondForm_eq r hU hUl hb hΛ hfirst hfirst0, resolventForm_sum_eigenvectors
    (w := hopEnergies (Fintype.card n) M a₀ C e') fun j x hx ↦
      hm.energy_hopTerms r hU hUl hb hT hD0 hx]
  simp only [sum_inner, hm.inner_hopTerms r hU hUl hb hT hD0 hΛ]
  simp only [Fintype.sum_option, Finset.sum_const_zero, add_zero, zero_add, ← hN, ← hεdef]
  have hw0 : (((hopEnergies (Fintype.card n) M a₀ C e' none - ε)⁻¹ : ℝ) : ℂ) = -(ε : ℂ)⁻¹ := by
    change (((0 - ε)⁻¹ : ℝ) : ℂ) = _
    rw [zero_sub, inv_neg]
    push_cast
    rfl
  have hw1 : ∀ g, g ≠ e' → (((hopEnergies (Fintype.card n) M a₀ C e' (some g) - ε)⁻¹ : ℝ) : ℂ) =
      (ε : ℂ)⁻¹ := fun g hg ↦ by
    change ((((if g = e' then ε + σ else 2 * ε) - ε)⁻¹ : ℝ) : ℂ) = _
    rw [ite_eq_right hg, two_mul, add_sub_cancel_right, Complex.ofReal_inv]
  have hw2 : (((hopEnergies (Fintype.card n) M a₀ C e' (some e') - ε)⁻¹ : ℝ) : ℂ) =
      (σ : ℂ)⁻¹ := by
    change ((((if e' = e' then ε + σ else 2 * ε) - ε)⁻¹ : ℝ) : ℂ) = _
    rw [ite_eq_left rfl, add_sub_cancel_left, Complex.ofReal_inv]
  rw [hw0]
  have hsq : ∀ g, star (hopAmplitude Λ s t g) * hopAmplitude Λ s t g = ((‖t g‖ ^ 2 : ℝ) : ℂ) :=
    fun g ↦ by
      rw [Complex.star_def, Complex.conj_mul', norm_hopAmplitude]
      push_cast
      rfl
  by_cases hee : e = e'
  · subst hee
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have h1 : ∀ g', (∑ g, star (hopAmplitude Λ s t g) * hopAmplitude Λ s t g' *
        ((if g = g' ∧ True then (if g = e then 2 * (N - 1) else N - commonEnds Λ s e g)
          else if g = e ∧ g' = e then N - commonEnds Λ s e g else 0 : ℝ) : ℂ)) =
        ((‖t g'‖ ^ 2 * (if g' = e then 2 * (N - 1) else N - commonEnds Λ s e g') : ℝ) : ℂ) :=
      fun g' ↦ by
        rw [Finset.sum_eq_single g' (fun g _ hg ↦ ?_) fun h ↦ absurd (Finset.mem_univ g') h,
          ite_eq_left ⟨rfl, trivial⟩, hsq, ← Complex.ofReal_mul]
        rw [ite_eq_right fun h ↦ hg h.1, ite_eq_right fun h ↦ hg (h.1.trans h.2.symm),
          Complex.ofReal_zero, mul_zero]
    simp only [h1]
    have h2 : ∑ g, (((hopEnergies (Fintype.card n) M a₀ C e (some g) - ε)⁻¹ : ℝ) : ℂ) *
        ((‖t g‖ ^ 2 * (if g = e then 2 * (N - 1) else N - commonEnds Λ s e g) : ℝ) : ℂ) =
        ((‖t e‖ ^ 2 * (2 * (N - 1)) / σ +
          ∑ g with g ≠ e, ‖t g‖ ^ 2 * (N - commonEnds Λ s e g) / ε : ℝ) : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· = e), Finset.filter_eq',
        ite_eq_left (Finset.mem_univ e), Finset.sum_singleton, hw2, ite_eq_left rfl,
        Complex.ofReal_add, Complex.ofReal_sum]
      congr 1
      · push_cast; ring
      · refine Finset.sum_congr rfl fun g hg ↦ ?_
        have hg' := (Finset.mem_filter.1 hg).2
        rw [hw1 g hg', ite_eq_right hg']
        push_cast; ring
    have h3 : ∑ g, ‖t g‖ ^ 2 * N / ε = ‖t e‖ ^ 2 * N / ε + ∑ g with g ≠ e, ‖t g‖ ^ 2 * N / ε := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· = e), Finset.filter_eq',
        ite_eq_left (Finset.mem_univ e), Finset.sum_singleton]
    have h4 : ∑ g with g ≠ e, ‖t g‖ ^ 2 * (N - commonEnds Λ s e g) / ε =
        ∑ g with g ≠ e, ‖t g‖ ^ 2 * N / ε - ∑ g with g ≠ e, ‖t g‖ ^ 2 * commonEnds Λ s e g / ε := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by ring
    have h5 : hopAmplitude Λ s t e * star (hopAmplitude Λ s t e) = ((‖t e‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, hsq]
    rw [h2, h3, h4, h5]
    push_cast
    rw [hN]
    push_cast
    ring
  · rw [ite_eq_right hee, ite_eq_right hee, add_zero]
    have h1 : ∀ g', (∑ g, star (hopAmplitude Λ s t g) * hopAmplitude Λ s t g' *
        ((if g = g' ∧ e = e' then (if g = e then 2 * (N - 1) else N - commonEnds Λ s e g)
          else if g = e' ∧ g' = e then N - commonEnds Λ s e g else 0 : ℝ) : ℂ)) =
        if g' = e then star (hopAmplitude Λ s t e') * hopAmplitude Λ s t e *
          ((N - commonEnds Λ s e e' : ℝ) : ℂ) else 0 := fun g' ↦ by
      rw [Finset.sum_eq_single e' (fun g _ hg ↦ ?_) fun h ↦ absurd (Finset.mem_univ e') h,
        ite_eq_right fun h ↦ hee h.2]
      · by_cases hg' : g' = e
        · rw [ite_eq_left ⟨rfl, hg'⟩, ite_eq_left hg', hg']
        · rw [ite_eq_right fun h ↦ hg' h.2, ite_eq_right hg', Complex.ofReal_zero, mul_zero]
      · rw [ite_eq_right fun h ↦ hee h.2, ite_eq_right fun h ↦ hg h.1, Complex.ofReal_zero,
          mul_zero]
    simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hw1 e hee]
    push_cast
    rw [hN]
    push_cast
    ring

end MatterSites

end YangMills

end LGT

end
