/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDLocalCutoff
import LGTLean.Reduction.LocalHamiltonian

/-!
# Compact QED is a planar Hamiltonian

The Hamiltonian of compact QED on the `L × L` square lattice, on all integer fluxes and with the
penalty for static charges, satisfies the hypotheses `LGT.LocalCutoff.IsPlanarHamiltonian` of the
general theory, with bounds that do not depend on `L`
(`LGT.CompactQED.isPlanarHamiltonian_planarTerm`). The links are at the position of the vertex where
they begin, the height is the flux `|l_e|`, and the terms are the plaquettes and the penalties at
the vertices. Each term is a sum of at most three products of operators on single links
(`LGT.CompactQED.hasSiteProducts_planarTerm`).

A gap `Δ` among the states without static charges is a gap of this Hamiltonian on all states
(`LGT.CompactQED.exists_isGappedGroundState_planarTerm`). **The gap is a hypothesis.**
-/

open LGT.FluxTail LGT.LocalCutoff LGT.StrongCoupling LGT.PlanarLinks Matrix ManyBody TNLean.PEPS
open Filter
open scoped lp ComplexConjugate

noncomputable section

namespace LGT

namespace CompactQED

/-! ### Diagonal operators -/

section Diagonal

variable {E : Type*} {c : (E → ℤ) → ℂ} {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C)

/-- The multiplication by a function of the states of the links in `S`. -/
theorem hopOp_refl_mem {S : Finset E} (hS : ∀ x y : E → ℤ, (∀ e ∈ S, x e = y e) → c x = c y) :
    hopOp c hc (Equiv.refl _) ∈ (configNet E ℤ).region S := by
  classical
  have h1 (x y : E → ℤ) : hopOp c hc (Equiv.refl _) (ketL2 y) x = c x * if x = y then 1 else 0 := by
    rw [hopOp_apply, ketL2_apply]; rfl
  refine mem_configNet_region_iff.2 ⟨fun x y ⟨e, _, hxy⟩ ↦ ?_, fun x y x' y' hx hy h h' ↦ ?_⟩
  · rw [h1, ite_eq_right fun h ↦ hxy (congrFun h e), mul_zero]
  · rw [h1, h1, hS x x' hx]
    congr 1
    refine if_congr ⟨fun h2 ↦ funext fun e ↦ ?_, fun h2 ↦ funext fun e ↦ ?_⟩ rfl rfl
    · by_cases he : e ∈ S
      · rw [← hx e he, ← hy e he, h2]
      · exact h' e he
    · by_cases he : e ∈ S
      · rw [hx e he, hy e he, h2]
      · exact h e he

theorem cut_hopOp_refl (U V : Set (E → ℤ)) (hUV : Disjoint U V) (ψ : ConfigL2 E ℤ) :
    cut U (hopOp c hc (Equiv.refl _) (cut V ψ)) = 0 := by
  refine lp.ext (funext fun x ↦ ?_)
  by_cases hx : x ∈ U
  · rw [cut_apply_of_mem hx, hopOp_apply]
    change c x * cut V ψ x = 0
    rw [cut_apply_of_notMem (Set.disjoint_left.1 hUV hx), mul_zero]
  · exact cut_apply_of_notMem hx _

end Diagonal

/-! ### The terms -/

variable {L : ℕ}

theorem chargeWeight_bound {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) (x : Fin (L + 1) × Fin (L + 1))
    (l : Link L → ℤ) :
    ‖((lam * (1 - (∏ e, penaltyPhase L k x e (l e)).re) : ℝ) : ℂ)‖ ≤ 2 * lam := by
  rw [Complex.norm_real, re_prod_penaltyPhase, Real.norm_of_nonneg]
  · have h := Real.neg_one_le_cos (2 * Real.pi * (squareLinks L).divergence l x / k)
    nlinarith
  · have h := Real.cos_le_one (2 * Real.pi * (squareLinks L).divergence l x / k)
    exact mul_nonneg hlam (by linarith)

/-- The penalty for a static charge at the vertex `x`, as a bounded operator. -/
def penaltyOperator {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) (x : Fin (L + 1) × Fin (L + 1)) :
    ConfigL2 (Link L) ℤ →L[ℂ] ConfigL2 (Link L) ℤ :=
  hopOp _ (chargeWeight_bound hlam k x) (Equiv.refl _)

variable (L) in
/-- **The terms of compact QED**: the plaquettes and the penalties at the vertices. -/
def planarTerm (g : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    Corner L ⊕ Fin (L + 1) × Fin (L + 1) → ConfigL2 (Link L) ℤ →L[ℂ] ConfigL2 (Link L) ℤ :=
  Sum.elim (shiftOperator (squareLinks L) (plaquettes L) g) (penaltyOperator hlam k)

variable (L) in
/-- The links on which a term acts. -/
def planarSupport : Corner L ⊕ Fin (L + 1) × Fin (L + 1) → Finset (Link L) :=
  Sum.elim (fun p ↦ (plaquette p).links) vertexStar

/-- The position of a link: the vertex where it begins. -/
def linkPos (e : Link L) : ↥(rectangularDomain L L) := rectangleSiteEquiv L L e.1

/-- The electric energy grows quadratically. -/
theorem tendsto_electric {g : ℝ} (hg : g ≠ 0) :
    Tendsto (fun m : ℕ ↦ g ^ 2 / 2 * (m : ℝ) ^ 2) atTop atTop :=
  ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (by positivity)

/-- **The bounds for compact QED.** They depend on `g` and on the penalty only. -/
def planarBounds {g : ℝ} (hg : g ≠ 0) {lam : ℝ} (_ : 0 ≤ lam) : PlanarBounds where
  b := 2
  R := 2
  n := 4
  τ := max (g ^ 2)⁻¹ (2 * lam)
  growth m := g ^ 2 / 2 * (m : ℝ) ^ 2
  c := g ^ 2 / 2
  a := 2
  β := 1
  Z := (exists_sum_exp_electric_le hg).choose
  tendsto_growth := tendsto_electric hg
  τ_nonneg := (inv_nonneg.2 (sq_nonneg g)).trans (le_max_left _ _)
  c_nonneg := by positivity
  β_nonneg := zero_le_one

theorem card_filter_mem_vertexStar_le (e : Link L) :
    (Finset.univ.filter fun x : Fin (L + 1) × Fin (L + 1) ↦ e ∈ vertexStar x).card ≤ 2 := by
  refine (Finset.card_le_card (t := {(squareLinks L).src e, (squareLinks L).dst e})
    fun x hx ↦ ?_).trans Finset.card_le_two
  have h := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).2).2
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact h.imp Eq.symm Eq.symm

theorem isLocalInteraction_planarTerm {g : ℝ} (hg : g ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    IsLocalInteraction (planarTerm L g hlam k) (planarSupport L) Int.natAbs
      (planarBounds hg hlam).τ (planarBounds hg hlam).n := by
  classical
  have h := isLocalInteraction_shiftOperator (squareLinks L) (plaquettes L) g
    (fun p e ↦ abs_flow_plaquette_le p e) fun e ↦ card_filter_mem_links_plaquette_le e
  refine ⟨?_, ?_, ?_, fun e ↦ ?_, ?_⟩
  · rintro (p | x)
    · exact h.mem p
    · refine hopOp_refl_mem (chargeWeight_bound hlam k x) fun l l' hl ↦ ?_
      have h1 : ∏ e, penaltyPhase L k x e (l e) = ∏ e, penaltyPhase L k x e (l' e) :=
        Finset.prod_congr rfl fun e _ ↦ by
          by_cases he : e ∈ vertexStar x
          · rw [hl e he]
          · rw [(isVertexPhase_penaltyPhase L k).eq_one x e he,
              (isVertexPhase_penaltyPhase L k).eq_one x e he]
      rw [h1]
  · rintro (p | x)
    · exact h.isSelfAdjoint p
    · change ContinuousLinearMap.adjoint (penaltyOperator hlam k x) = penaltyOperator hlam k x
      rw [penaltyOperator, adjoint_hopOp]
      refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun l ↦ ?_)
      rw [hopOp_apply, hopOp_apply, Complex.conj_ofReal]
      rfl
  · rintro (p | x)
    · exact (h.norm_le p).trans (le_max_left _ _)
    · refine (norm_hopOp_le _ (chargeWeight_bound hlam k x) _).trans ?_
      rw [abs_of_nonneg (by positivity)]
      exact le_max_right _ _
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun p : Corner L ↦
      e ∈ (plaquette p).links).disjSum (Finset.univ.filter fun x ↦ e ∈ vertexStar x))
        fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with p | x
      · exact Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ p, h1⟩)
      · exact Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, h1⟩)
    · rw [Finset.card_disjSum]
      exact add_le_add (card_filter_mem_links_plaquette_le e) (card_filter_mem_vertexStar_le e)
  · rintro (p | x) e N ψ
    · exact h.raises p e N ψ
    · refine cut_hopOp_refl (chargeWeight_bound hlam k x) _ _
        (Set.disjoint_left.2 fun l (h1 : N < (l e).natAbs) (h2 : (l e).natAbs < N) ↦ ?_) ψ
      omega

/-- **Compact QED with the penalty for static charges is a planar Hamiltonian**, with bounds that do
not depend on `L`. -/
theorem isPlanarHamiltonian_planarTerm {g : ℝ} (hg : g ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    IsPlanarHamiltonian (planarBounds hg hlam) (linkPos (L := L)) (planarTerm L g hlam k)
      (planarSupport L) Int.natAbs (fun _ l ↦ g ^ 2 / 2 * (l : ℝ) ^ 2) 0 where
  toIsLocalInteraction := isLocalInteraction_planarTerm hg hlam k
  card_pos_le v := by
    refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2)))
      (fun e : Link L ↦ e.2) (fun _ _ ↦ Finset.mem_univ _) fun e he e' he' h ↦ ?_
    have h1 := (Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm
    exact Prod.ext ((rectangleSiteEquiv L L).injective h1) h
  edist_le := by
    have hmem {s : Finset (Link L)} {e : Link L} (he : e ∈ s) : linkPos e ∈ vertices s :=
      Finset.mem_image_of_mem (fun e : Link L ↦ rectangleSiteEquiv L L e.1) he
    have key {X : Finset ↥(rectangularDomain L L)}
        (h : IsAdmissibleSupport (rectangularDomain L L) 2 X) {y z : ↥(rectangularDomain L L)}
        (hy : y ∈ X) (hz : z ∈ X) :
        (planeDomainGraph (rectangularDomain L L)).edist y z ≤ (2 : ℕ) := by
      obtain ⟨w, hw⟩ := h.2 y hy z hz
      exact w.edist_le.trans (by exact_mod_cast hw)
    rintro (p | x) e he e' he'
    · exact key (isAdmissibleSupport_plaquette p) (hmem he) (hmem he')
    · exact key (isAdmissibleSupport_star ⟨_, hmem he⟩) (hmem he) (hmem he')
  energy_nonneg _ _ := by positivity
  energy_vacuum _ := by simp
  growth_le _ l := le_of_eq (by
    change g ^ 2 / 2 * ((l.natAbs : ℕ) : ℝ) ^ 2 = _
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs])
  energy_le _ l := by
    change _ ≤ g ^ 2 / 2 * (1 + ((l.natAbs : ℕ) : ℝ)) ^ 2
    have h1 : ((l.natAbs : ℕ) : ℝ) ^ 2 = (l : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [← h1]
    gcongr
    linarith
  sum_exp_le _ s := (exists_sum_exp_electric_le hg).choose_spec s

/-! ### Products over the links -/

private theorem ketL2_apply_dec {A : Type*} (a b : A) [Decidable (b = a)] :
    ketL2 a b = if b = a then (1 : ℂ) else 0 := by
  rw [ketL2_apply]
  split_ifs <;> rfl

/-- **An operator that shifts and multiplies link by link** is one product over the links. -/
theorem hasSiteProducts_of_apply {E : Type*} [Fintype E] {S : Finset E}
    {O : ConfigL2 E ℤ →L[ℂ] ConfigL2 E ℤ} (z : ℂ) (φ : E → ℤ → ℂ) (w : E → ℤ)
    (hφ : ∀ e a, ‖φ e a‖ ≤ 1) (hφ1 : ∀ e ∉ S, ∀ a, φ e a = 1) (hw : ∀ e ∉ S, w e = 0)
    (hO : ∀ x y : E → ℤ, O (ketL2 y) x =
      z * ∏ e, φ e (x e) * if x e + w e = y e then 1 else 0) : HasSiteProducts S O ‖z‖ 1 := by
  refine ⟨Unit, inferInstance, fun _ ↦ z, fun _ e ↦ hopOp (φ e) (hφ e) (Equiv.addRight (w e)),
    by simp, fun _ ↦ le_rfl, fun _ e ↦ (norm_hopOp_le _ _ _).trans_eq (abs_one), fun _ e he ↦ ?_,
    fun x y ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun a ↦ ?_)
    rw [hopOp_apply, hφ1 e he, one_mul]
    change ψ (a + w e) = ψ a
    rw [hw e he, add_zero]
  · rw [hO, Fintype.sum_unique]
    refine congrArg (z * ·) (Finset.prod_congr rfl fun e _ ↦ ?_)
    rw [hopOp_apply, ketL2_apply_dec]
    rfl

private theorem prod_ite_eq {E : Type*} [Fintype E] (x y : E → ℤ) (φ : E → ℤ → ℂ) :
    ∏ e, φ e (x e) * (if x e = y e then (1 : ℂ) else 0) =
      (∏ e, φ e (x e)) * if x = y then 1 else 0 := by
  classical
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases h : x = y
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨e, he⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

/-- **Every term of compact QED is a sum of at most three products** of operators on single links,
with coefficients that depend on `g` and on the penalty only. -/
theorem hasSiteProducts_planarTerm (g : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ)
    (p : Corner L ⊕ Fin (L + 1) × Fin (L + 1)) :
    HasSiteProducts (planarSupport L p) (planarTerm L g hlam k p) (max (g ^ 2)⁻¹ lam) 3 := by
  classical
  have hg2 : 0 ≤ (g ^ 2)⁻¹ := by positivity
  rcases p with p | x
  · -- a plaquette: a shift and its adjoint
    set z : ℂ := ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) with hz
    have hz1 : ‖z‖ ≤ max (g ^ 2)⁻¹ lam := by
      rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      exact (by linarith : (g ^ 2)⁻¹ / 2 ≤ (g ^ 2)⁻¹).trans (le_max_left _ _)
    have h0 (e) (he : e ∉ (plaquette p).links) : (plaquette p).flow e = 0 :=
      (plaquette p).flow_eq_zero_of_notMem_links he
    have hprod (w : Link L → ℤ) (x y : Link L → ℤ) :
        ∏ e, (1 : ℂ) * (if x e + w e = y e then 1 else 0) =
          if (fun e ↦ x e + w e) = y then 1 else 0 := by
      have := prod_ite_eq (fun e ↦ x e + w e) y fun _ _ ↦ 1
      simpa using this
    have h1 : HasSiteProducts (plaquette p).links
        (hopOp ((hopData (squareLinks L) (plaquettes L) g).coeff p)
          ((hopData (squareLinks L) (plaquettes L) g).norm_coeff_le p)
          ((hopData (squareLinks L) (plaquettes L) g).perm p)) ‖z‖ 1 :=
      hasSiteProducts_of_apply z (fun _ _ ↦ 1) (plaquette p).flow (by simp) (by simp) h0
        fun x y ↦ by
          rw [hprod, hopOp_apply, ketL2_apply_dec]
          rfl
    have h2 : HasSiteProducts (plaquette p).links
        (ContinuousLinearMap.adjoint (hopOp ((hopData (squareLinks L) (plaquettes L) g).coeff p)
          ((hopData (squareLinks L) (plaquettes L) g).norm_coeff_le p)
          ((hopData (squareLinks L) (plaquettes L) g).perm p))) ‖z‖ 1 :=
      hasSiteProducts_of_apply z (fun _ _ ↦ 1) (fun e ↦ -(plaquette p).flow e) (by simp) (by simp)
        (fun e he ↦ by rw [h0 e he, neg_zero]) fun x y ↦ by
          rw [hprod, adjoint_hopOp, hopOp_apply, ketL2_apply_dec]
          change conj z * _ = _
          rw [hz, Complex.conj_ofReal]
          rfl
    exact (h1.add h2).mono subset_rfl hz1 (by norm_num)
  · -- a penalty: one and two products of phases
    have hφ := isVertexPhase_penaltyPhase L k
    have h1 : HasSiteProducts (vertexStar x) ((lam : ℂ) • (1 : ConfigL2 (Link L) ℤ →L[ℂ] _))
        ‖(lam : ℂ)‖ 1 :=
      hasSiteProducts_of_apply _ (fun _ _ ↦ 1) (fun _ ↦ 0) (by simp) (by simp) (by simp)
        fun l l' ↦ by
          simp only [add_zero]
          rw [prod_ite_eq l l' fun _ _ ↦ 1, Finset.prod_const_one, one_mul]
          change (lam : ℂ) * ketL2 l' l = _
          rw [ketL2_apply_dec]
    have hC (s : Link L → ℤ → ℂ) (hs : ∀ e a, ‖s e a‖ ≤ 1) (l : Link L → ℤ) :
        ‖∏ e, s e (l e)‖ ≤ 1 := by
      rw [norm_prod]
      exact (Finset.prod_induction _ (fun t : ℝ ↦ 0 ≤ t ∧ t ≤ 1)
        (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
          (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)⟩) ⟨zero_le_one, le_rfl⟩
          fun e _ ↦ ⟨norm_nonneg _, hs e (l e)⟩).2
    have h2 (s : Link L → ℤ → ℂ) (hs : ∀ e a, ‖s e a‖ ≤ 1)
        (hs1 : ∀ e ∉ vertexStar x, ∀ a, s e a = 1) :
        HasSiteProducts (vertexStar x)
          (((-(lam / 2) : ℝ) : ℂ) • hopOp (fun l : Link L → ℤ ↦ ∏ e, s e (l e)) (hC s hs)
            (Equiv.refl _)) ‖((-(lam / 2) : ℝ) : ℂ)‖ 1 :=
      hasSiteProducts_of_apply _ s (fun _ ↦ 0) hs hs1 (by simp) fun l l' ↦ by
        simp only [add_zero]
        rw [prod_ite_eq l l' s]
        change ((-(lam / 2) : ℝ) : ℂ) * (_ * ketL2 l' l) = _
        rw [ketL2_apply_dec]
    have h3 := (h1.mono subset_rfl (J' := max (g ^ 2)⁻¹ lam) (by
        rw [Complex.norm_real, Real.norm_of_nonneg hlam]; exact le_max_right _ _) le_rfl).add
      (((h2 (penaltyPhase L k x) (hφ.norm_le x) (hφ.eq_one x)).add
        (h2 (fun e a ↦ conj (penaltyPhase L k x e a))
          (fun e a ↦ by rw [RCLike.norm_conj]; exact hφ.norm_le x e a)
          fun e he a ↦ by rw [hφ.eq_one x e he, map_one])).mono subset_rfl (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
            exact (by linarith : lam / 2 ≤ lam).trans (le_max_right _ _)) le_rfl)
    refine Eq.mpr (congrArg (HasSiteProducts (vertexStar x) · _ 3) ?_) h3
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun l ↦ ?_)
    change ((lam * (1 - (∏ e, penaltyPhase L k x e (l e)).re) : ℝ) : ℂ) * ψ l =
      (lam : ℂ) * ψ l + (((-(lam / 2) : ℝ) : ℂ) * ((∏ e, penaltyPhase L k x e (l e)) * ψ l) +
        ((-(lam / 2) : ℝ) : ℂ) * ((∏ e, conj (penaltyPhase L k x e (l e))) * ψ l))
    rw [← map_prod]
    set q := ∏ e, penaltyPhase L k x e (l e)
    have h4 : q + conj q = ((2 * q.re : ℝ) : ℂ) := Complex.add_conj q
    have h5 : conj q = ((2 * q.re : ℝ) : ℂ) - q := by rw [← h4]; ring
    rw [h5]
    push_cast
    ring

/-! ### The gap -/

/-- **A gap among the states without static charges is a gap of the planar Hamiltonian on all
states**, for a penalty that depends on `g` and `Δ` only. -/
theorem exists_isGappedGroundState_planarTerm {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ), ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ Δ →
      FluxTail.IsGappedGroundState (fun l : Link L → ℤ ↦ ∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2)
        (∑ p, planarTerm L g hlam k p) Ω E₀ Δ := by
  obtain ⟨lam, k, hlam, H⟩ := exists_isGappedGroundState_penalized hg hΔ
  refine ⟨lam, hlam, k, fun L Ω E₀ hsec ↦ ?_⟩
  have h := (H L Ω E₀ hsec).isGappedGroundState
  rw [Fintype.sum_sum_type]
  refine FluxTail.IsGappedGroundState.of_add_diag
    (w := chargePenalty (squareLinks L) lam k) (fun ψ l ↦ ?_) ?_
  · rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, chargePenalty, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ((lam * (1 - (∏ e, penaltyPhase L k x e (l e)).re) : ℝ) : ℂ) * ψ l = _
    rw [re_prod_penaltyPhase]
    push_cast
    rfl
  · have hd (l : Link L → ℤ) : ∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2 =
        (hopData (squareLinks L) (plaquettes L) g).diag l := (Finset.mul_sum _ _ _).symm
    simp only [hd]
    exact h

end CompactQED

end LGT
