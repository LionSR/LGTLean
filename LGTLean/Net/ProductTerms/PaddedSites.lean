/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EmbeddedSites
import LGTLean.Net.ProductTerms.Padding

/-!
# Grouped sites with idle factors

Let the sites `e ∈ E` have positions `pos e ∈ V`, at most `b` at every position, and let every site
have the finite set `K` of states. A position with `k` sites has `|K|^k` states, and an idle factor
with `|K|^(b - k)` states makes this number equal to `|K|^b`
(`LGT.ProductTerms.groupDim_mul_idleDim`).

The states of the sites with the idle factors in the state `0` are labels as in
`LGTLean/Net/EmbeddedSites.lean` (`LGT.ProductTerms.embedVector_padLabel`). An operator on the sites
becomes an operator on the positions that does not act on the idle factors
(`LGT.ProductTerms.siteOp`). It commutes with the restriction to the labels that are used, and to
sets of states of the single sites that it preserves (`LGT.ProductTerms.commute_siteOp_labelProj`).

This file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody Matrix
open scoped Kronecker

noncomputable section

namespace LGT

namespace ProductTerms

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] {pos : E → V}

section General

variable {X : E → Type*} [∀ e, Fintype (X e)] {m : V → ℕ} [∀ v, NeZero (m v)] {q : ℕ}
  (hq : ∀ v, groupDim X pos v * m v = q)

/-- The labels with the idle factors in the state `0`. -/
def padLabel (v : V) : (∀ e : {e // pos e = v}, X e) ↪ Fin q where
  toFun c := padSite hq v (groupState X pos v c, 0)
  inj' _ _ h := (groupState X pos v).injective (congrArg Prod.fst ((padSite hq v).injective h))

theorem embedConfig_padLabel (a : Config X) :
    embedConfig (padLabel hq) a = padConfig hq (groupEquiv X pos a) := rfl

theorem mem_range_embedConfig_padLabel {x : V → Fin q} :
    x ∈ Set.range (embedConfig (padLabel hq)) ↔ ((padEquiv hq).symm x).2 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [embedConfig_padLabel, padEquiv_symm_padConfig]
  · intro h
    refine ⟨(groupEquiv X pos).symm ((padEquiv hq).symm x).1, ?_⟩
    rw [embedConfig_padLabel, Equiv.apply_symm_apply, ← eq_padConfig_of_snd_eq_zero hq h]

variable [Fintype V]

theorem embedVector_padLabel (χ : EuclideanSpace ℂ (Config X)) :
    embedVector (padLabel hq) χ = padVector hq (groupVector pos χ) := by
  refine (eq_embedVector _ (fun a ↦ ?_) fun x hx ↦ ?_).symm
  · rw [embedConfig_padLabel, padVector_apply, padEquiv_symm_padConfig, ite_eq_left rfl]
    exact congrArg (WithLp.ofLp χ) ((groupEquiv X pos).symm_apply_apply a)
  · rw [mem_range_embedConfig_padLabel] at hx
    rw [padVector_apply, ite_eq_right hx]

/-! ### Operators -/

/-- **An operator on the sites, on the positions**, with no action on the idle factors. -/
def siteOp (M : Matrix (Config X) (Config X) ℂ) : Matrix (V → Fin q) (V → Fin q) ℂ :=
  padOp hq (reindex (groupEquiv X pos) (groupEquiv X pos) M)

omit [∀ v, NeZero (m v)] in
theorem siteOp_apply (M : Matrix (Config X) (Config X) ℂ) (x y : V → Fin q) :
    siteOp hq M x y = M ((groupEquiv X pos).symm ((padEquiv hq).symm x).1)
      ((groupEquiv X pos).symm ((padEquiv hq).symm y).1) *
        if ((padEquiv hq).symm x).2 = ((padEquiv hq).symm y).2 then 1 else 0 :=
  padOp_apply hq _ x y

omit [∀ v, NeZero (m v)] in
theorem siteOp_mem [∀ e, DecidableEq (X e)] {S : Finset E} {D : Finset V}
    (hD : ∀ e ∈ S, pos e ∈ D) {M : Matrix (Config X) (Config X) ℂ}
    (hM : M ∈ supportedOperators X S) :
    siteOp hq M ∈ supportedOperators (fun _ : V ↦ Fin q) D :=
  padOp_mem hq (reindex_groupEquiv_mem_supportedOperators hD hM)

omit [∀ v, NeZero (m v)] in
theorem conjTranspose_siteOp (M : Matrix (Config X) (Config X) ℂ) :
    (siteOp hq M)ᴴ = siteOp hq Mᴴ := by
  ext x y
  rw [conjTranspose_apply, siteOp_apply, siteOp_apply, conjTranspose_apply, star_mul', eq_comm]
  congr 1
  by_cases h : ((padEquiv hq).symm x).2 = ((padEquiv hq).symm y).2
  · simp [h]
  · simp [h, Ne.symm h]

omit [∀ v, NeZero (m v)] in
theorem siteOp_mul (M M' : Matrix (Config X) (Config X) ℂ) :
    siteOp hq (M * M') = siteOp hq M * siteOp hq M' := by
  simp only [siteOp, padOp, reindex_apply]
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, submatrix_mul_equiv, Matrix.mul_one]

omit [∀ v, NeZero (m v)] in
theorem commute_siteOp {M M' : Matrix (Config X) (Config X) ℂ} (h : Commute M M') :
    Commute (siteOp hq M) (siteOp hq M') := by
  change _ * _ = _ * _
  rw [← siteOp_mul, ← siteOp_mul, h.eq]

theorem siteOp_mulVec_embedVector (M : Matrix (Config X) (Config X) ℂ)
    (χ : EuclideanSpace ℂ (Config X)) :
    WithLp.toLp 2 (siteOp hq M *ᵥ WithLp.ofLp (embedVector (padLabel hq) χ)) =
      embedVector (padLabel hq) (WithLp.toLp 2 (M *ᵥ WithLp.ofLp χ)) := by
  classical
  have key (x : V → Fin q) : (siteOp hq M *ᵥ WithLp.ofLp (embedVector (padLabel hq) χ)) x =
      if ((padEquiv hq).symm x).2 = 0 then
        (M *ᵥ WithLp.ofLp χ) ((groupEquiv X pos).symm ((padEquiv hq).symm x).1) else 0 := by
    rw [mulVec, dotProduct]
    rw [← Finset.sum_of_injOn (s := Finset.univ) (embedConfig (padLabel hq))
      (f := fun a ↦ siteOp hq M x (embedConfig (padLabel hq) a) * χ a)
      (embedConfig (padLabel hq)).injective.injOn
      (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) (fun y _ hy ↦ ?_) fun a _ ↦ ?_]
    · simp only [siteOp_apply, embedConfig_padLabel, padEquiv_symm_padConfig,
        Equiv.symm_apply_apply]
      split_ifs with h
      · simp [mulVec, dotProduct]
      · simp
    · change _ * embedVector (padLabel hq) χ y = 0
      rw [embedVector_apply_of_notMem _ χ fun ⟨a, ha⟩ ↦
        hy ⟨a, Finset.mem_coe.2 (Finset.mem_univ _), ha⟩, mul_zero]
    · change _ = _ * embedVector (padLabel hq) χ _
      rw [embedVector_apply]
  refine eq_embedVector _ (fun a ↦ ?_) fun x hx ↦ ?_
  · refine (key _).trans ?_
    rw [embedConfig_padLabel, padEquiv_symm_padConfig, ite_eq_left rfl, Equiv.symm_apply_apply]
  · refine (key x).trans (ite_eq_right ?_)
    rwa [← mem_range_embedConfig_padLabel]

/-! ### The labels that are used -/

/-- The labels at `v` that are states of the sites at `v`, each in the set `good`. -/
def IsGoodLabel (good : ∀ e, X e → Prop) (v : V) (t : Fin q) : Prop :=
  ((padSite hq v).symm t).2 = 0 ∧
    ∀ e, good e.val ((groupState X pos v).symm ((padSite hq v).symm t).1 e)

variable {good : ∀ e, X e → Prop}

omit [Fintype V] in
theorem forall_isGoodLabel_iff {x : V → Fin q} : (∀ v, IsGoodLabel hq good v (x v)) ↔
    ∃ a : Config X, embedConfig (padLabel hq) a = x ∧ ∀ e, good e (a e) := by
  constructor
  · intro h
    have h0 : ((padEquiv hq).symm x).2 = 0 := funext fun v ↦ (h v).1
    obtain ⟨a, rfl⟩ := (mem_range_embedConfig_padLabel hq).2 h0
    refine ⟨a, rfl, fun e ↦ ?_⟩
    have h1 := (h (pos e)).2 ⟨e, rfl⟩
    rw [embedConfig_padLabel, padConfig, Equiv.symm_apply_apply] at h1
    change good e ((groupState X pos (pos e)).symm (groupState X pos (pos e) _) ⟨e, rfl⟩) at h1
    rwa [Equiv.symm_apply_apply] at h1
  · rintro ⟨a, rfl, ha⟩ v
    rw [IsGoodLabel, embedConfig_padLabel, padConfig, Equiv.symm_apply_apply]
    refine ⟨rfl, fun e ↦ ?_⟩
    change good e.val ((groupState X pos v).symm (groupState X pos v _) e)
    rw [Equiv.symm_apply_apply]
    exact ha e

open Classical in
/-- The restriction to these labels at `v`. -/
def labelProj (good : ∀ e, X e → Prop) (v : V) : Matrix (V → Fin q) (V → Fin q) ℂ :=
  diagonal fun x ↦ if IsGoodLabel hq good v (x v) then 1 else 0

theorem labelProj_mem (v : V) :
    labelProj hq good v ∈ supportedOperators (fun _ : V ↦ Fin q) {v} := by
  rw [mem_supportedOperators_iff]
  refine ⟨fun x y ⟨w, _, hne⟩ ↦ diagonal_apply_ne _ fun h ↦ hne (congrFun h w),
    fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
  have h5 : x = y ↔ x' = y' := by
    constructor
    · intro h
      funext w
      by_cases hw : w ∈ ({v} : Finset V)
      · rw [← h1 w hw, ← h2 w hw, h]
      · exact h4 w hw
    · intro h
      funext w
      by_cases hw : w ∈ ({v} : Finset V)
      · rw [h1 w hw, h2 w hw, h]
      · exact h3 w hw
  have h6 := h1 v (Finset.mem_singleton_self v)
  simp only [labelProj, diagonal_apply, h5]
  rw [h6]

theorem conjTranspose_labelProj (v : V) : (labelProj hq good v)ᴴ = labelProj hq good v := by
  rw [labelProj, diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem commute_labelProj (v w : V) : Commute (labelProj hq good v) (labelProj hq good w) := by
  change _ * _ = _ * _
  rw [labelProj, labelProj, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm]

/-- **An operator that preserves the sets of states of the sites** commutes with the restriction to
them. -/
theorem commute_siteOp_labelProj {M : Matrix (Config X) (Config X) ℂ}
    (hM : ∀ k k', M k k' ≠ 0 → ∀ e, good e (k e) ↔ good e (k' e)) (v : V) :
    Commute (siteOp hq M) (labelProj hq good v) := by
  ext x y
  rw [labelProj, mul_diagonal, diagonal_mul, mul_comm]
  by_cases h : siteOp hq M x y = 0
  · rw [h, mul_zero, mul_zero]
  rw [siteOp_apply] at h
  have h2 : ((padEquiv hq).symm x).2 = ((padEquiv hq).symm y).2 := by
    by_contra h0
    exact h (by rw [ite_eq_right h0, mul_zero])
  have h1 := hM _ _ (left_ne_zero_of_mul h)
  have h3 : IsGoodLabel hq good v (x v) ↔ IsGoodLabel hq good v (y v) := by
    rw [IsGoodLabel, IsGoodLabel, ← padEquiv_symm_snd, ← padEquiv_symm_snd, h2]
    refine and_congr_right fun _ ↦ forall_congr' fun ⟨e, he⟩ ↦ ?_
    subst he
    exact h1 e
  by_cases h4 : IsGoodLabel hq good v (y v)
  · rw [ite_eq_left h4, ite_eq_left (h3.2 h4)]
  · rw [ite_eq_right h4, ite_eq_right fun h5 ↦ h4 (h3.1 h5)]

/-- A vector is fixed by all restrictions if and only if it vanishes on the other labels. -/
theorem labelProj_mulVec_eq_iff {ψ : (V → Fin q) → ℂ} : (∀ v, labelProj hq good v *ᵥ ψ = ψ) ↔
    ∀ x, ψ x ≠ 0 → ∃ a : Config X, embedConfig (padLabel hq) a = x ∧ ∀ e, good e (a e) := by
  classical
  have h1 (v) : labelProj hq good v *ᵥ ψ = ψ ↔ ∀ x, ψ x ≠ 0 → IsGoodLabel hq good v (x v) := by
    rw [funext_iff]
    refine forall_congr' fun x ↦ ?_
    rw [labelProj, mulVec_diagonal]
    by_cases h : IsGoodLabel hq good v (x v) <;> simp [h, eq_comm]
  exact (forall_congr' h1).trans
    ⟨fun h x hx ↦ (forall_isGoodLabel_iff hq).1 fun v ↦ h v x hx,
      fun h v x hx ↦ (forall_isGoodLabel_iff hq).2 (h x hx) v⟩

end General

/-! ### At most `b` sites at a position -/

section Uniform

variable {K : Type*} [Fintype K] {b : ℕ}

/-- The number of states of the idle factor. -/
def idleDim (pos : E → V) (K : Type*) [Fintype K] (b : ℕ) (v : V) : ℕ :=
  Fintype.card K ^ (b - Fintype.card {e // pos e = v})

theorem groupDim_mul_idleDim (hb : ∀ v, Fintype.card {e // pos e = v} ≤ b) (v : V) :
    groupDim (fun _ : E ↦ K) pos v * idleDim pos K b v = Fintype.card K ^ b := by
  rw [groupDim, Fintype.card_fun, idleDim, ← pow_add, Nat.add_sub_cancel' (hb v)]

instance [Nonempty K] (v : V) : NeZero (idleDim pos K b v) :=
  ⟨(pow_pos Fintype.card_pos _).ne'⟩

omit [DecidableEq E] in
/-- **The states of the sites at every position can be labelled by numbers below `|K|^b`.** -/
theorem nonempty_labels [Nonempty K] (hb : ∀ v, Fintype.card {e // pos e = v} ≤ b) :
    Nonempty (∀ v, ({e // pos e = v} → K) ↪ Fin (Fintype.card K ^ b)) :=
  by classical exact ⟨padLabel (groupDim_mul_idleDim hb)⟩

end Uniform

end ProductTerms

end LGT

end
