/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionSign
import LGTLean.Models.YangMills.SignCharacters
import LGTLean.Net.BranchEntropy
import LGTLean.Reduction.BoxEntropyBasis
import LGTLean.Reduction.PositionParity

/-!
# The entropy of a state and of its image with a `ℤ₂` field on a graph of positions

Let `J` be the map of `LGTLean/Reduction/PositionParity.lean`, for parities `w_x` that are products
of signs of the sites at the position `x`. **For every set `A` of sites and edges the entropy of `Ψ`
on the sites of `A` is at most that of `J Ψ` on `A`** (`LGT.PositionParity.configEntropy_le_lift`).
There is no boundary term, and no condition on the graph or on `A`.

*Proof.* In the other basis of the qubits the components of `J Ψ` are multiples of `Ψ` times the
parities of the positions in some set, and these are products of signs of the two sides. So `J Ψ`
has at least the entropy of `Ψ`, since measurements on the two sides do not increase the entropy
(`LGT.SiteEntropy.entanglementEntropy_le_of_branches`), and the entropy does not depend on the basis
of a site.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.YangMills.MatterSites
open scoped lp InnerProductSpace ENNReal

noncomputable section

namespace LGT

namespace PositionParity

variable {S α P F : Type*} [Fintype S] [DecidableEq S] [Fintype F] [DecidableEq F]

/-! ### The other basis of the qubits -/

/-- The coefficients of the change of the basis of a qubit. -/
def flipCoeff [DecidableEq α] (l j : α × Bool) : ℂ :=
  if l.1 = j.1 then ((√2)⁻¹ * bitChar l.2 j.2 : ℝ) else 0

/-- The state in the other basis of the qubits. -/
def flipState (o : α) (Φ : (S ⊕ F → α × Bool) → ℂ) (K : S ⊕ F → α × Bool) : ℂ :=
  open Classical in if ∀ f, (K (.inr f)).1 = o then
    (((√2)⁻¹ ^ Fintype.card (S ⊕ F) : ℝ) : ℂ) * ∑ ε : F → Bool,
      (linkChar (fun f ↦ (K (.inr f)).2) ε : ℂ) * Φ (addEdges o ε fun s ↦ (K (.inl s)).1)
  else 0

/-- **The change of the basis of the qubits does not increase the entropy.** -/
theorem configEntropy_flipState_le {o : α} {Φ : (S ⊕ F → α × Bool) → ℂ}
    (hΦ : ∀ K, ¬IsIdle o K → Φ K = 0) (A : Finset (S ⊕ F)) :
    configEntropy (flipState o Φ) A ≤ configEntropy Φ A := by
  classical
  refine configEntropy_le_of_change (r := flipCoeff)
    (S := fun l ↦ Finset.univ.image fun t : Bool ↦ (l.1, t)) (fun s l l' hl hl' ↦ ?_)
    (fun s K hs ↦ ?_) A
  · by_cases h1 : l.1 = l'.1
    · have h2 : ∑ t : Bool, (((√2)⁻¹ * bitChar l.2 t : ℝ) : ℂ) *
          (((√2)⁻¹ * bitChar l'.2 t : ℝ) : ℂ) = if l = l' then 1 else 0 := by
        have h3 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        have h4 : ∑ t : Bool, (√2)⁻¹ * bitChar l.2 t * ((√2)⁻¹ * bitChar l'.2 t) =
            if l.2 = l'.2 then (1 : ℝ) else 0 := by
          have h5 : ∀ t : Bool, (√2)⁻¹ * bitChar l.2 t * ((√2)⁻¹ * bitChar l'.2 t) =
              2⁻¹ * (bitChar l.2 t * bitChar l'.2 t) := fun t ↦ by rw [← h3]; ring
          rw [Finset.sum_congr rfl fun t _ ↦ h5 t, ← Finset.mul_sum, sum_bitChar]
          split_ifs <;> norm_num
        have h6 : l = l' ↔ l.2 = l'.2 := ⟨fun h ↦ by rw [h], fun h ↦ Prod.ext h1 h⟩
        rw [if_congr h6 rfl rfl]
        have h7 := congrArg (fun x : ℝ ↦ (x : ℂ)) h4
        simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h7
        simp only [Complex.ofReal_mul]
        rw [h7]
        split_ifs <;> simp
      refine Eq.trans ?_ (h2.trans (by split_ifs <;> rfl))
      refine (Fintype.sum_of_injective (fun t : Bool ↦
        (⟨(l.1, t), hl (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩ : s))
        (fun t t' h ↦ (Prod.mk.inj (Subtype.ext_iff.1 h)).2) _ _
        (fun j hj ↦ ?_) fun t ↦ ?_).symm
      · rw [flipCoeff, ite_eq_right, zero_mul]
        intro h3
        exact hj ⟨j.val.2, Subtype.ext (Prod.ext h3 rfl)⟩
      · rw [flipCoeff, flipCoeff, ite_eq_left rfl, ite_eq_left h1.symm,
          Complex.star_def, Complex.conj_ofReal]
    · rw [ite_eq_right fun h ↦ h1 (by rw [h])]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h2 : l.1 = j.val.1
      · have h3 : ¬l'.1 = j.val.1 := fun h3 ↦ h1 (h2.trans h3.symm)
        rw [flipCoeff, flipCoeff, ite_eq_right h3, star_zero, mul_zero]
      · rw [flipCoeff, ite_eq_right h2, zero_mul]
  · -- a configuration with a contribution has the labels of `K`
    have hx : ∀ x : S ⊕ F → s, (∏ y, flipCoeff (K y) (x y).val) * Φ (fun y ↦ (x y).val) ≠ 0 →
        (∀ y, (K y).1 = (x y).val.1) ∧ IsIdle o fun y ↦ (x y).val := fun x h0 ↦ by
      have h2 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
      refine ⟨fun y ↦ ?_, ?_⟩
      · by_contra h4
        exact h2 y (Finset.mem_univ y) (ite_eq_right h4)
      · by_contra h4
        exact right_ne_zero_of_mul h0 (hΦ _ h4)
    rw [flipState]
    split_ifs with hK
    · set k : S → α := fun s ↦ (K (.inl s)).1 with hk
      have hmem : ∀ (ε : F → Bool) y, addEdges o ε k y ∈ s := fun ε y ↦ by
        refine hs y (Finset.mem_image.2 ⟨(addEdges o ε k y).2, Finset.mem_univ _, ?_⟩)
        rcases y with y | f
        exacts [rfl, Prod.ext (hK f) rfl]
      rw [Finset.mul_sum]
      refine Fintype.sum_of_injective (fun ε : F → Bool ↦ fun y ↦
        (⟨addEdges o ε k y, hmem ε y⟩ : s))
        (fun ε ε' h ↦ (addEdges_injective₂ (funext fun y ↦ Subtype.ext_iff.1 (congrFun h y))).1)
        _ _ (fun x hx' ↦ ?_) fun ε ↦ ?_
      · by_contra h0
        obtain ⟨h1, h2⟩ := hx x h0
        refine hx' ⟨fun f ↦ (x (.inr f)).val.2, funext fun y ↦ Subtype.ext ?_⟩
        have h7 := congrFun h2.eq_addEdges y
        refine Eq.trans ?_ h7.symm
        have h8 : k = fun s ↦ (x (.inl s)).val.1 := funext fun s ↦ h1 (.inl s)
        change addEdges o (fun f ↦ (x (.inr f)).val.2) k y = _
        rw [h8]
      · rw [← mul_assoc]
        congr 1
        have h1 : ∀ y, flipCoeff (K y) (addEdges o ε k y) =
            (((√2)⁻¹ * bitChar (K y).2 (addEdges o ε k y).2 : ℝ) : ℂ) := fun y ↦ by
          refine ite_eq_left ?_
          rcases y with y | f
          exacts [rfl, hK f]
        rw [Finset.prod_congr rfl fun y _ ↦ h1 y, ← Complex.ofReal_prod, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.prod_sum_type, linkChar,
          ← Complex.ofReal_mul]
        congr 2
        have h2 : ∀ s : S, bitChar (K (.inl s)).2 (addEdges o ε k (.inl s)).2 = 1 := fun s ↦ by
          simp [bitChar]
        rw [Finset.prod_eq_one fun s _ ↦ h2 s, one_mul]
        rfl
    · refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
      by_contra h0
      obtain ⟨h1, h2⟩ := hx x h0
      exact hK fun f ↦ (h1 _).trans (h2.2 f)

/-! ### The comparison -/

variable [DecidableEq P] {Γ : Lattice P F} {w : P → (S → α) → ℂ} {o : α}

omit [DecidableEq S] in
/-- **The components of `J Ψ`** in the other basis: products of parities applied to `Ψ`. -/
theorem flipState_lift [Fintype P] {Ψ : ConfigL2 S α} (hΨ : Ψ ∈ sector Γ w)
    {z : F → Bool} {θ : P → Bool} (hθ : closedSum Γ z ≠ 0 → coboundary Γ θ = z)
    (K : S ⊕ F → α × Bool) (hK : ∀ f, K (.inr f) = (o, z f)) :
    flipState o (lift Γ w o Ψ) K =
      (((√2)⁻¹ ^ Fintype.card (S ⊕ F) * ((√(closedCard Γ))⁻¹ * closedSum Γ z) : ℝ) : ℂ) *
        ((∏ x, if θ x then w x fun s ↦ (K (.inl s)).1 else 1) * Ψ fun s ↦ (K (.inl s)).1) := by
  classical
  set k : S → α := fun s ↦ (K (.inl s)).1 with hk
  have hz : (fun f ↦ (K (.inr f)).2) = z := funext fun f ↦ by rw [hK]
  rw [flipState, ite_eq_left fun f ↦ by rw [hK], hz, Complex.ofReal_mul, mul_assoc]
  congr 1
  rw [Finset.sum_congr rfl fun ε _ ↦ by rw [lift_addEdges]]
  by_cases h0 : ∃ ε, IsSolution Γ w ε k
  · obtain ⟨ε₀, h0⟩ := h0
    have h1 : ∑ ε : F → Bool, (linkChar z ε : ℂ) * ((((√(closedCard Γ))⁻¹ : ℝ) : ℂ) *
        if IsSolution Γ w ε k then Ψ k else 0) =
        ((√(closedCard Γ))⁻¹ : ℝ) * ((linkChar z ε₀ : ℂ) * closedSum Γ z * Ψ k) := by
      have h2 : (closedSum Γ z : ℂ) = ∑ ε : F → Bool, if IsSolution Γ w ε k then
          (linkChar z ε : ℂ) * linkChar z ε₀ else 0 := by
        rw [closedSum, Complex.ofReal_sum, Finset.sum_filter]
        refine Finset.sum_equiv (Function.Involutive.toPerm (addBits · ε₀)
          fun ε ↦ addBits_addBits_cancel ε ε₀) (fun _ ↦ by simp) fun ζ _ ↦ ?_
        change _ = if IsSolution Γ w (addBits ζ ε₀) k then
          (linkChar z (addBits ζ ε₀) : ℂ) * linkChar z ε₀ else 0
        have h3 : IsSolution Γ w (addBits ζ ε₀) k ↔ ∀ x, vertexSign Γ ζ x = 1 := by
          constructor
          · intro h4 x
            have h5 := h4.closed h0 x
            rwa [addBits_addBits_cancel] at h5
          · intro h4
            rw [addBits_comm]
            exact h0.add_closed h4
        rw [if_congr h3 rfl rfl]
        split_ifs
        · rw [← Complex.ofReal_mul, linkChar_addBits, mul_assoc, ← linkChar_addBits, addBits_self]
          simp [linkChar, bitChar]
        · rfl
      rw [h2, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      split_ifs
      · have h4 : (linkChar z ε₀ : ℂ) * linkChar z ε₀ = 1 := by
          rw [← Complex.ofReal_mul, ← linkChar_addBits, addBits_self]
          simp [linkChar, bitChar]
        linear_combination (-(linkChar z ε : ℂ) * ((√(closedCard Γ))⁻¹ : ℝ) * Ψ k) * h4
      · simp
    rw [h1, Complex.ofReal_mul]
    by_cases h2 : closedSum Γ z = 0
    · rw [h2]; simp
    · have h3 : (linkChar z ε₀ : ℂ) = ∏ x, if θ x then w x k else 1 := by
        rw [← hθ h2, ← prod_vertexSign_coboundary]
        exact Finset.prod_congr rfl fun x _ ↦ by rw [h0 x]
      rw [h3]
      ring
  · rw [hΨ k (not_exists.1 h0), mul_zero, mul_zero]
    exact Finset.sum_eq_zero fun ε _ ↦ by
      rw [ite_eq_right fun h1 ↦ h0 ⟨ε, h1⟩, mul_zero, mul_zero]

/-- **The parities of the positions**: products of constants and of signs of the sites. -/
def siteParity (c : P → ℂ) (pos : S → P) (q : S → α → ℂ) (x : P) (k : S → α) : ℂ :=
  c x * ∏ s, if pos s = x then q s (k s) else 1

omit [DecidableEq S] [Fintype F] [DecidableEq F] in
theorem prod_siteParity [Fintype P] (c : P → ℂ) (pos : S → P) (q : S → α → ℂ) (θ : P → Bool)
    (k : S → α) : ∏ x, (if θ x then siteParity c pos q x k else 1) =
      (∏ x, if θ x then c x else 1) * ∏ s, if θ (pos s) then q s (k s) else 1 := by
  have h1 : ∀ x, (if θ x then siteParity c pos q x k else 1) =
      (if θ x then c x else 1) *
        ∏ s, if pos s = x then (if θ (pos s) then q s (k s) else 1) else 1 := fun x ↦ by
    by_cases hx : θ x
    · rw [ite_eq_left hx, ite_eq_left hx, siteParity]
      congr 1
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      split_ifs with h2 h3
      · rfl
      · exact absurd (h2 ▸ hx) h3
      · rfl
    · rw [ite_eq_right hx, ite_eq_right hx, one_mul]
      refine (Finset.prod_eq_one fun s _ ↦ ?_).symm
      split_ifs with h2 h3
      · exact absurd (h2 ▸ h3) hx
      · rfl
      · rfl
  rw [Finset.prod_congr rfl fun x _ ↦ h1 x, Finset.prod_mul_distrib, Finset.prod_comm]
  congr 1
  exact Finset.prod_congr rfl fun s _ ↦ by
    rw [Finset.prod_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- **The auxiliary field does not decrease the entropy.** -/
theorem configEntropy_le_lift [Finite P] {c : P → ℂ} {pos : S → P} {q : S → α → ℂ}
    (hc : ∀ x, c x * c x = 1) (hq : ∀ s a, q s a * q s a = 1) {Ψ : ConfigL2 S α}
    (hΨ : Ψ ∈ sector Γ (siteParity c pos q)) (A : Finset (S ⊕ F)) (B : Finset S)
    (hB : ∀ s, s ∈ B ↔ .inl s ∈ A) :
    configEntropy Ψ B ≤ configEntropy (lift Γ (siteParity c pos q) o Ψ) A := by
  classical
  have _ := Fintype.ofFinite P
  refine le_trans ?_ (configEntropy_flipState_le (fun K hK ↦ lift_of_not_isIdle Ψ hK) A)
  let glue : ({s // s ∈ A} → Bool) → ({s // s ∉ A} → Bool) → S ⊕ F → Bool :=
    fun a a' s ↦ if h : s ∈ A then a ⟨s, h⟩ else a' ⟨s, h⟩
  have hex : ∀ z : F → Bool, ∃ θ : P → Bool, closedSum Γ z ≠ 0 → coboundary Γ θ = z := fun z ↦ by
    by_cases h : ∃ θ, coboundary Γ θ = z
    · obtain ⟨θ, h⟩ := h
      exact ⟨θ, fun _ ↦ h⟩
    · exact ⟨fun _ ↦ false, fun h0 ↦ (h0 (closedSum_eq_zero (not_exists.1 h))).elim⟩
  choose θ hθ using hex
  let zof : ({s // s ∈ A} → Bool) → ({s // s ∉ A} → Bool) → F → Bool :=
    fun a a' f ↦ glue a a' (.inr f)
  have hnorm : ∀ {w : ℂ}, w * w = 1 → ‖w‖ = 1 := fun {w} hw ↦ by
    rcases mul_self_eq_one_iff.1 hw with h | h <;> rw [h] <;> simp
  have hcθ : ∀ θ : P → Bool, ‖∏ x, if θ x then c x else 1‖ = 1 := fun θ ↦ by
    rw [norm_prod]
    refine Finset.prod_eq_one fun x _ ↦ ?_
    split_ifs
    exacts [hnorm (hc x), norm_one]
  refine SiteEntropy.entanglementEntropy_le_of_branches (α := {s // s ∈ A} → Bool)
    (β := {s // s ∉ A} → Bool)
    (f := fun a x s ↦ ((match s with
      | ⟨.inl s, h⟩ => x ⟨s, (hB s).2 h⟩
      | ⟨.inr _, _⟩ => o), a s))
    (g := fun a y s ↦ ((match s with
      | ⟨.inl s, h⟩ => y ⟨s, fun h' ↦ h ((hB s).1 h')⟩
      | ⟨.inr _, _⟩ => o), a s)) ?_ ?_
    (z := fun a a' ↦ (((√2)⁻¹ ^ Fintype.card (S ⊕ F) *
      ((√(closedCard Γ))⁻¹ * closedSum Γ (zof a a')) : ℝ) : ℂ) *
        ∏ x, if θ (zof a a') x then c x else 1) ?_
    (u := fun a a' x ↦ ∏ s, if h : s ∈ B then
      (if θ (zof a a') (pos s) then q s (x ⟨s, h⟩) else 1) else 1)
    (v := fun a a' y ↦ ∏ s, if h : s ∉ B then
      (if θ (zof a a') (pos s) then q s (y ⟨s, h⟩) else 1) else 1) ?_ ?_ ?_
  · rintro ⟨a, x⟩ ⟨a', x'⟩ h
    refine Prod.ext (funext fun s ↦ (Prod.mk.inj (congrFun h s)).2) (funext fun s ↦ ?_)
    exact (Prod.mk.inj (congrFun h ⟨.inl s.val, (hB s.val).1 s.property⟩)).1
  · rintro ⟨a, x⟩ ⟨a', x'⟩ h
    refine Prod.ext (funext fun s ↦ (Prod.mk.inj (congrFun h s)).2) (funext fun s ↦ ?_)
    exact (Prod.mk.inj (congrFun h ⟨.inl s.val, fun h' ↦ s.property ((hB s.val).2 h')⟩)).1
  · -- the sum of the squares
    have h1 : ∑ a : {s // s ∈ A} → Bool, ∑ a' : {s // s ∉ A} → Bool,
        closedSum Γ (zof a a') ^ 2 = ∑ ω : S ⊕ F → Bool, closedSum Γ (fun f ↦ ω (.inr f)) ^ 2 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ Bool).symm _ _
        fun p ↦ ?_
      rfl
    have h2 : ∑ ω : S ⊕ F → Bool, closedSum Γ (fun f ↦ ω (.inr f)) ^ 2 =
        2 ^ Fintype.card S * (2 ^ Fintype.card F * closedCard Γ) := by
      rw [← sum_closedSum_sq, ← (Equiv.sumArrowEquivProdArrow S F Bool).symm.sum_comp,
        Fintype.sum_prod_type]
      simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inr,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      rfl
    have h3 : (0 : ℝ) < closedCard Γ := by exact_mod_cast closedCard_pos Γ
    have h4 : ∀ (x : ℝ) (θ : P → Bool),
        ‖(((√2)⁻¹ ^ Fintype.card (S ⊕ F) * ((√(closedCard Γ))⁻¹ * x) : ℝ) : ℂ) *
          ∏ x, if θ x then c x else 1‖ ^ 2 =
        (2 ^ Fintype.card (S ⊕ F))⁻¹ * (closedCard Γ : ℝ)⁻¹ * x ^ 2 := fun x θ ↦ by
      rw [norm_mul, hcθ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
        inv_pow √(closedCard Γ : ℝ), Real.sq_sqrt h3.le, ← pow_mul, mul_comm (Fintype.card _) 2,
        pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow, mul_assoc]
    simp only [h4, ← Finset.mul_sum]
    rw [h1, h2, Fintype.card_sum, pow_add]
    field_simp
  · intro a a' x
    rw [norm_prod]
    refine Finset.prod_eq_one fun s _ ↦ ?_
    split_ifs
    exacts [hnorm (hq _ _), norm_one, norm_one]
  · intro a a' y
    rw [norm_prod]
    refine Finset.prod_eq_one fun s _ ↦ ?_
    split_ifs
    exacts [norm_one, hnorm (hq _ _), norm_one]
  · intro a a' x y
    rw [splitMatrix, flipState_lift hΨ (hθ (zof a a')) _ fun f ↦ ?_]
    · have h1 : (fun s : S ↦ ((if h : Sum.inl s ∈ A then (x ⟨s, (hB s).2 h⟩, a ⟨.inl s, h⟩) else
          (y ⟨s, fun h' ↦ h ((hB s).1 h')⟩, a' ⟨.inl s, h⟩) : α × Bool)).1) =
          fun s ↦ if h : s ∈ B then x ⟨s, h⟩ else y ⟨s, h⟩ := funext fun s ↦ by
        by_cases h : s ∈ B
        · rw [dite_eq_left h, dite_eq_left ((hB s).1 h)]
        · rw [dite_eq_right h, dite_eq_right fun h' ↦ h ((hB s).2 h')]
      refine (congrArg (fun k : S → α ↦ _ * ((∏ x, if θ (zof a a') x then
        siteParity c pos q x k else 1) * Ψ k)) h1).trans ?_
      rw [prod_siteParity, splitMatrix]
      have h2 : (∏ s, if θ (zof a a') (pos s) then
          q s (if h : s ∈ B then x ⟨s, h⟩ else y ⟨s, h⟩) else 1) =
          (∏ s, if h : s ∈ B then
            (if θ (zof a a') (pos s) then q s (x ⟨s, h⟩) else 1) else 1) *
          ∏ s, if h : s ∉ B then
            (if θ (zof a a') (pos s) then q s (y ⟨s, h⟩) else 1) else 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        by_cases hs : s ∈ B
        · simp only [dite_eq_left hs, dite_eq_right (not_not.2 hs), mul_one]
        · simp only [dite_eq_right hs, dite_eq_left hs, one_mul]
      rw [h2]
      ring
    · change (if h : Sum.inr f ∈ A then (o, a ⟨_, h⟩) else (o, a' ⟨_, h⟩) : α × Bool) =
        (o, glue a a' (.inr f))
      simp only [glue]
      split_ifs <;> rfl

end PositionParity

end LGT

end
