/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.SiteEntropy
import LGTLean.Net.ProductTerms.SubvolumeLaw
import LGTLean.Net.SiteGrouping

/-!
# The sub-volume law for several elements at a position

Let every element `e` of a finite set `𝔼` have a position `pos e` in a finite set `Λ` of the plane,
at most `b` elements having the same position, and let `Y e` be the finite set of its states. Let

`H = Σ_e w_e(k_e) + Σ_p A_p`,

where `A_p` acts on the elements in `S_p`, whose positions are within distance `R`, and is a sum of
`N` Kronecker products of contractions with coefficients at most `J`; at most `n` terms act on an
element. No bound of the energies `w_e` enters, but `w_e(o_e) = 0` for some state `o_e` and
`Σ_l exp (-β w_e(l)) ≤ Z`. If `H` has a unique ground state `Ω` with gap `Δ`, the entropy of the
elements at the positions in a rectangle of side `r` is at most `C r^(1 + e₀)`, with `e₀ < 1` and
`C` depending on `b`, `R`, `n`, `J`, `N`, `β`, `Z` and `Δ`
(`LGT.SubvolumeLaw.exists_regionEntropy_filter_le_rpow`).

The proof takes the elements at a position together (`ManyBody.groupEquiv`). The terms with the same
set `X` of positions add up to one term; if `X` has more than one point, at most `b n` terms
contribute. The terms at one position are on-site terms, which are arbitrary in
`LGT.SubvolumeLaw.exists_regionEntropy_le_rpow`. The entropy of one position is bounded by
`LGT.SiteEntropy.regionEntropy_singleton_le`, for the family that keeps the energy and every `A_p`
apart.

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix ManyBody LGT.ProductTerms
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace SubvolumeLaw

section Energy

variable {𝔼 V : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype V] [DecidableEq V] (pos : 𝔼 → V)
  {Y : 𝔼 → Type*} [∀ e, Fintype (Y e)] [∀ e, DecidableEq (Y e)]

/-- The energy of the elements at the position `v`. -/
def groupEnergy (w : ∀ e, Y e → ℝ) (v : V) (a : Fin (groupDim pos Y v)) : ℝ :=
  ∑ e : {e // pos e = v}, w e ((groupState pos Y v).symm a e)

variable {pos}

theorem sum_groupEnergy (w : ∀ e, Y e → ℝ) (c : ∀ v, Fin (groupDim pos Y v)) :
    ∑ v, groupEnergy pos w v (c v) = ∑ e, w e ((groupEquiv pos Y).symm c e) := by
  rw [← Fintype.sum_fiberwise pos]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun e _ ↦ by
    rw [groupEquiv_symm_apply]

omit [Fintype V] [∀ e, DecidableEq (Y e)] in
/-- The partition function of a position is at most `max(Z, 1)^b`. -/
theorem sum_exp_groupEnergy_le {w : ∀ e, Y e → ℝ} {β Z : ℝ}
    (hZ : ∀ e, ∑ l, Real.exp (-(β * w e l)) ≤ Z) {b : ℕ} (v : V)
    (hb : (Finset.univ.filter fun e ↦ pos e = v).card ≤ b) :
    ∑ a, Real.exp (-(β * groupEnergy pos w v a)) ≤ max Z 1 ^ b := by
  classical
  have h1 : ∑ a, Real.exp (-(β * groupEnergy pos w v a)) =
      ∏ e : {e // pos e = v}, ∑ l, Real.exp (-(β * w e l)) := by
    rw [Fintype.prod_sum, ← (groupState pos Y v).symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [groupEnergy, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [h1]
  refine (Finset.prod_le_prod₀ (fun (e : {e // pos e = v}) _ ↦
    Finset.sum_nonneg fun l _ ↦ (Real.exp_pos _).le)
    fun e _ ↦ (hZ e.val).trans (le_max_left Z 1)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
  exact pow_le_pow_right₀ (le_max_right _ _) hb

end Energy

/-- **The sub-volume law for several elements at a position.** For all `b`, `R`, `n`, `N`, `J ≥ 0`,
`Δ > 0`, `β ≥ 0` and `Z` there are `C ≥ 0` and `e₀ ∈ (0, 1)` with the following property. Let the
elements of a finite set `𝔼` have positions in a finite set `Λ` of the plane, at most `b` elements
at a position. Let `H = Σ_e w_e(k_e) + Σ_p A_p`, where

* `A_p` is Hermitian and a sum of at most `N` Kronecker products of contractions on the elements in
  `S_p`, with coefficients at most `J`; the positions of these elements are within distance `R`, and
  at most `n` terms act on an element;
* `w_e(o_e) = 0` for some state `o_e`, and `Σ_l exp (-β w_e(l)) ≤ Z`.

If `H` has a unique ground state `Ω` with gap `Δ`, the entropy of the elements with positions in
`A' ∩ Q` is at most `C r^(1 + e₀)`, for every set `A'` of positions and every rectangle `Q` of side
`r` at a distance more than `(2R + 11) r` from the boundary of `A'`. For `A' = Λ` every rectangle is
allowed (`LGT.SubvolumeLaw.isSafe_univ`). -/
theorem exists_regionEntropy_filter_le_rpow (b R n N : ℕ) {J Δ β : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hβ : 0 ≤ β) (Z : ℝ) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ {𝔼 P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Nonempty 𝔼] [Fintype P] {Y : 𝔼 → Type*}
        [∀ e, Fintype (Y e)] [∀ e, DecidableEq (Y e)] (Λ : Finset (ℤ × ℤ)) (pos : 𝔼 → ↥Λ)
        (S : P → Finset 𝔼) (A : P → Matrix (∀ e, Y e) (∀ e, Y e) ℂ) (w : ∀ e, Y e → ℝ)
        (o : ∀ e, Y e),
        (∀ v, (Finset.univ.filter fun e ↦ pos e = v).card ≤ b) →
        (∀ p, ∀ e ∈ S p, ∀ e' ∈ S p, (planeDomainGraph Λ).edist (pos e) (pos e') ≤ R) →
        (∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ n) →
        (∀ p, HasKroneckerTerms (S p) (A p) J N) → (∀ p, (A p).IsHermitian) →
        (∀ e, w e (o e) = 0) → (∀ e, ∑ l, Real.exp (-(β * w e l)) ≤ Z) →
        ∀ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (∀ e, Y e)), ‖Ω‖ = 1 →
          IsGapped (diagonal (fun k ↦ ((∑ e, w e (k e) : ℝ) : ℂ)) + ∑ p, A p) E₀ Δ →
          groundSpace (diagonal (fun k ↦ ((∑ e, w e (k e) : ℝ) : ℂ)) + ∑ p, A p) E₀ =
            Submodule.span ℂ {Ω} →
          ∀ (A' : Finset ↥Λ) (Q : IntRect), IsSafe Λ A' (2 * R + 11) Q →
            regionEntropy Ω (Finset.univ.filter fun e ↦ pos e ∈ rectRegion A' Q) ≤
              C * (Q.size : ℝ) ^ (1 + e₀) := by
  classical
  set N₁ : ℕ := b * n * N + 1 with hN₁
  set J₁ : ℝ := N₁ * (J + 1) with hJ₁
  have hJ₁0 : 0 < J₁ := by positivity
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := exists_regionEntropy_rectRegion_le_rpow R N₁ hJ₁0 hΔ
  set s : ℝ := max 0 (2 * β * ((b * n : ℕ) * (N * J)) + Real.log (max Z 1 ^ b)) with hs
  refine ⟨C * (1 + s), e₀, mul_nonneg hC (add_nonneg zero_le_one (le_max_left _ _)), h0, h1, ?_⟩
  intro 𝔼 P _ _ _ _ Y _ _ Λ pos S A w o hb hR hn hA hherm ho hZ E₀ Ω hΩ hgap hspan A' Q hQ
  obtain ⟨e₁⟩ := ‹Nonempty 𝔼›
  set G := groupEquiv pos Y
  let M : P → Matrix (∀ v, Fin (groupDim pos Y v)) (∀ v, Fin (groupDim pos Y v)) ℂ :=
    fun p ↦ reindex G G (A p)
  let D : ↥Λ → Matrix (∀ v, Fin (groupDim pos Y v)) (∀ v, Fin (groupDim pos Y v)) ℂ :=
    fun v ↦ diagonal fun σ ↦ (groupEnergy pos w v (σ v) : ℂ)
  have hM : ∀ p, HasKroneckerTerms ((S p).image pos) (M p) J N := fun p ↦ (hA p).reindex_groupEquiv
  have hMh : ∀ p, (M p).IsHermitian := fun p ↦ (hherm p).submatrix _
  have hDs : ∀ v, D v ∈ supportedOperators (fun v ↦ Fin (groupDim pos Y v)) {v} := by
    intro v
    refine mem_supportedOperators_iff.2 ⟨?_, ?_⟩
    · rintro σ τ ⟨v', -, hne⟩
      exact diagonal_apply_ne _ fun h ↦ hne (congrFun h v')
    · intro σ τ σ' τ' hσ hτ h2 h3
      have h4 := hσ v (Finset.mem_singleton_self v)
      have h5 := hτ v (Finset.mem_singleton_self v)
      by_cases h6 : σ = τ
      · subst h6
        have h7 : σ' = τ' := funext fun v' ↦ by
          by_cases hv' : v' ∈ ({v} : Finset ↥Λ)
          · rw [← hσ v' hv', hτ v' hv']
          · exact h3 v' hv'
        subst h7
        simp only [D, diagonal_apply_eq, h4]
      · have h7 : σ' ≠ τ' := fun h7 ↦ h6 (funext fun v' ↦ by
          by_cases hv' : v' ∈ ({v} : Finset ↥Λ)
          · rw [hσ v' hv', hτ v' hv', h7]
          · exact h2 v' hv')
        simp only [D, diagonal_apply_ne _ h6, diagonal_apply_ne _ h7]
  -- The support of a term, as a set of positions.
  let sup : P → AdmissibleSupport Λ R := fun p ↦
    if h : (S p).Nonempty then ⟨(S p).image pos, h.image pos, by
      intro x hx y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hy
      exact (exists_walk_length_le_iff_edist_le Λ R _ _).2 (hR p e he e' he')⟩
    else ⟨{pos e₁}, isAdmissibleSupport_singleton _ _ _⟩
  have hsup : ∀ p, (S p).image pos ⊆ (sup p).val := fun p ↦ by
    by_cases h : (S p).Nonempty
    · simp only [sup, dite_eq_left h, subset_rfl]
    · rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.image_empty]
      exact Finset.empty_subset _
  have hcount : ∀ v, (Finset.univ.filter fun p ↦ v ∈ (S p).image pos).card ≤ b * n := fun v ↦ by
    have h2 : (Finset.univ.filter fun p ↦ v ∈ (S p).image pos) ⊆
        (Finset.univ.filter fun e ↦ pos e = v).biUnion fun e ↦
          Finset.univ.filter fun p ↦ e ∈ S p := fun p hp ↦ by
      obtain ⟨e, he, hev⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hp).2
      exact Finset.mem_biUnion.2 ⟨e, by simpa using hev, by simpa using he⟩
    refine (Finset.card_le_card h2).trans ((Finset.card_biUnion_le_card_mul _ _ n
      fun e _ ↦ hn e).trans (Nat.mul_le_mul_right n (hb v)))
  let h : SiteInteraction Λ (groupDim pos Y) R :=
    { term X := ∑ v with (⟨{v}, isAdmissibleSupport_singleton _ _ _⟩ : AdmissibleSupport Λ R) = X,
          D v + ∑ p with sup p = X, M p
      mem X := by
        refine Subalgebra.add_mem _ (Subalgebra.sum_mem _ fun v hv ↦ ?_)
          (Subalgebra.sum_mem _ fun p hp ↦ ?_)
        · rw [← (Finset.mem_filter.1 hv).2]
          exact hDs v
        · rw [← (Finset.mem_filter.1 hp).2]
          exact ((hM p).mono (hsup p) le_rfl le_rfl).mem_supportedOperators }
  have hD : reindex G G (diagonal fun k ↦ ((∑ e, w e (k e) : ℝ) : ℂ)) = ∑ v, D v := by
    ext σ τ
    rw [reindex_apply, submatrix_apply, Matrix.sum_apply]
    by_cases h2 : σ = τ
    · subst h2
      simp only [D, diagonal_apply_eq]
      rw [← sum_groupEnergy, Complex.ofReal_sum]
    · rw [diagonal_apply_ne _ (G.symm.injective.ne h2)]
      exact (Finset.sum_eq_zero fun v _ ↦ diagonal_apply_ne _ h2).symm
  have hH : h.hamiltonian = reindex G G
      (diagonal (fun k ↦ ((∑ e, w e (k e) : ℝ) : ℂ)) + ∑ p, A p) := by
    have h2 : reindex G G (diagonal (fun k ↦ ((∑ e, w e (k e) : ℝ) : ℂ)) + ∑ p, A p) =
        reindex G G (diagonal fun k ↦ ((∑ e, w e (k e) : ℝ) : ℂ)) + ∑ p, M p := by
      ext σ τ
      simp only [M, reindex_apply, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
    rw [h2, hD]
    change ∑ X, (_ + _) = _
    rw [Finset.sum_add_distrib, Finset.sum_fiberwise, Finset.sum_fiberwise]
  have hterms : HasProductTerms (n := groupDim pos Y) h.term (fun X ↦ X.val) J₁ N₁ := by
    have hcross : ∀ B, ∀ X ∈ crossingTerms (fun X : AdmissibleSupport Λ R ↦ X.val) B,
        HasKroneckerTerms X.val (h.term X) J (b * n * N) := by
      intro B X hX
      obtain ⟨⟨x, hx, hxB⟩, y, hy, hyB⟩ := mem_crossingTerms.1 hX
      have hXs : ∀ v : ↥Λ, X.val ≠ {v} := fun v hv ↦ by
        rw [hv, Finset.mem_singleton] at hx hy
        exact hyB (hy ▸ hx ▸ hxB)
      have h2 : h.term X = ∑ p with sup p = X, M p := by
        change _ + _ = _
        rw [Finset.sum_eq_zero, zero_add]
        exact fun v hv ↦ absurd (congrArg Subtype.val (Finset.mem_filter.1 hv).2).symm (hXs v)
      rw [h2]
      refine (HasKroneckerTerms.sum _ fun p hp ↦ (hM p).mono
        ((hsup p).trans_eq (by rw [(Finset.mem_filter.1 hp).2])) le_rfl le_rfl).mono subset_rfl
          le_rfl (Nat.mul_le_mul_right N ((Finset.card_le_card fun p hp ↦ ?_).trans (hcount x)))
      have h3 := (Finset.mem_filter.1 hp).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩
      by_cases h4 : (S p).Nonempty
      · have h5 : (sup p).val = (S p).image pos := by simp only [sup, dite_eq_left h4]
        rw [← h5, h3]
        exact hx
      · refine absurd ?_ (hXs (pos e₁))
        rw [← h3]
        simp only [sup, dite_eq_right h4]
    have hN : ((b * n * N : ℕ) : ℝ) ≤ N₁ := by exact_mod_cast Nat.le_succ _
    have hN1 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    refine ⟨h.mem, fun X ↦ ?_, hJ₁0, Nat.succ_le_succ (Nat.zero_le _), fun B X hX ↦ ?_,
      fun B X hX ↦ ?_⟩
    · refine IsHermitian.add ?_ ?_
      · refine isSelfAdjoint_sum _ fun v _ ↦ ?_
        exact isHermitian_diagonal_of_self_adjoint _ (funext fun σ ↦ Complex.conj_ofReal _)
      · exact isSelfAdjoint_sum _ fun p _ ↦ hMh p
    · refine ((hcross B X hX).norm_le hJ).trans ?_
      exact mul_le_mul hN (by linarith) hJ (by positivity)
    · refine ((hcross B X hX).mono subset_rfl (J' := J₁) ?_ ?_).hasProductDecomposition B
      · nlinarith
      · nlinarith
  rw [← isGapped_reindex_iff G, ← hH] at hgap
  have hspan' := groundSpace_reindex_eq_span G hspan
  rw [← hH] at hspan'
  set Ω' := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ G Ω with hΩ'
  have hΩ1 : ‖Ω'‖ = 1 := by rw [hΩ', LinearIsometryEquiv.norm_map, hΩ]
  rw [← regionEntropy_groupEquiv]
  refine H Λ (groupDim pos Y) h hterms E₀ Ω' hΩ1 hgap hspan' s (le_max_left _ _) (fun v ↦ ?_)
    A' Q hQ
  -- The entropy of one position.
  have hHs : ∑ i, Sum.elim D M i = h.hamiltonian := by
    rw [Fintype.sum_sum_type, hH]
    have h2 : reindex G G (diagonal (fun k ↦ ((∑ e, w e (k e) : ℝ) : ℂ)) + ∑ p, A p) =
        reindex G G (diagonal fun k ↦ ((∑ e, w e (k e) : ℝ) : ℂ)) + ∑ p, M p := by
      ext σ τ
      simp only [M, reindex_apply, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
    rw [h2, hD]
    rfl
  have hpos := hgap.posSemidef_sub_ground
    (Interaction.isHermitian_hamiltonian (Φ := h) hterms.isHermitian) hΔ.le
  have heig := mem_groundSpace_iff.mp (hspan' ▸ Submodule.mem_span_singleton_self Ω')
  rw [← hHs] at hpos heig
  refine (SiteEntropy.regionEntropy_singleton_le (h := Sum.elim D M)
    (S := Sum.elim (fun v ↦ {v}) fun p ↦ (S p).image pos) (E₀ := E₀) (i₀ := Sum.inl v) ?_ hΩ1 heig
    hpos (o := groupState pos Y v fun e ↦ o e) (f := groupEnergy pos w v) ?_ rfl
    (k := (b * n : ℕ) * (N * J)) ?_ hβ).trans ?_
  · rintro (v' | p)
    exacts [hDs v', (hM p).mem_supportedOperators]
  · exact Finset.sum_eq_zero fun e _ ↦ by rw [Equiv.symm_apply_apply, ho]
  · rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_eq_zero, zero_add, ← Finset.sum_filter]
    · refine (Finset.sum_le_card_nsmul _ _ (N * J) fun p _ ↦ (hM p).norm_le hJ).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_le_card fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1).trans (hcount v)
    · intro v' _
      refine ite_eq_right ?_
      rintro ⟨h2, h3⟩
      exact h3 (congrArg Sum.inl (Finset.mem_singleton.1 h2).symm)
  · refine le_trans (add_le_add le_rfl (Real.log_le_log ?_ (sum_exp_groupEnergy_le hZ v (hb v))))
      (le_max_right _ _)
    have : Nonempty (Fin (groupDim pos Y v)) := ⟨groupState pos Y v fun e ↦ o e⟩
    exact Finset.sum_pos (fun a _ ↦ Real.exp_pos _) Finset.univ_nonempty

end SubvolumeLaw

end LGT

end
