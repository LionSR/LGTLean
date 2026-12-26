/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VertexLegs
import LGTLean.Rep.PiKroneckerRepresentation

/-!
# Invariant tensors with two nontrivial factors

Let `ρ_x`, `x ∈ X`, be finitely many matrix representations of a group, of which all but two, `ρ_y`
and `ρ_z`, are trivial and one-dimensional, and let `ρ_y` and `ρ_z` be unitary and irreducible. The
space of the invariant tensors of `⊗_x ρ_x` has the dimension one if `ρ_y` is equivalent to the
complex conjugate of `ρ_z`, and zero otherwise (`LGT.YangMills.finrank_invariants_twoLegs`). If all
are trivial and one-dimensional, the dimension is one
(`LGT.YangMills.finrank_invariants_noLegs`).

The file mentions no gauge theory; it belongs in QICLean.
-/

open Matrix LGT.CompactGroup

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

variable {G : Type*} [Group G] {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*}
  [∀ x, Fintype (Y x)] [∀ x, DecidableEq (Y x)] {ρ : ∀ x, G →* Matrix (Y x) (Y x) ℂ}

/-- The representation of the diagonal group on the tensors. -/
def tensorRep (ρ : ∀ x, G →* Matrix (Y x) (Y x) ℂ) : G →* Matrix (∀ x, Y x) (∀ x, Y x) ℂ :=
  (piKroneckerHom ρ).comp (Pi.constMonoidHom X G)

theorem tensorRep_apply (h : G) (a a' : ∀ x, Y x) :
    tensorRep ρ h a a' = ∏ x, ρ x h (a x) (a' x) := rfl

/-- **Trivial factors only**: the space of the invariant tensors has dimension one. -/
theorem finrank_invariants_noLegs [∀ x, Unique (Y x)] (h1 : ∀ x h, ρ x h = 1) :
    Module.finrank ℂ (mulVecRepresentation (tensorRep ρ)).invariants = 1 := by
  have h2 : (mulVecRepresentation (tensorRep ρ)).invariants = ⊤ := by
    refine (Submodule.eq_top_iff').2 fun T h ↦ ?_
    rw [mulVecRepresentation_apply]
    have h3 : tensorRep ρ h = 1 := by
      ext a a'
      rw [tensorRep_apply, Subsingleton.elim a' a, Matrix.one_apply_eq]
      exact Finset.prod_eq_one fun x _ ↦ by rw [h1, Matrix.one_apply_eq]
    rw [h3, Matrix.one_mulVec]
  rw [h2, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_eq_one_iff_nonempty_unique]
  exact ⟨inferInstance⟩

section Two

variable {y z : X} (hyz : y ≠ z) (hY : ∀ x, x ≠ y → x ≠ z → Subsingleton (Y x))
  (a₀ : ∀ x, Y x)

/-- The multi-indices are the pairs of the indices of the two factors. -/
private def pairIndex : Y y × Y z ≃ ∀ x, Y x where
  toFun p := Function.update (Function.update a₀ y p.1) z p.2
  invFun a := (a y, a z)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · change Function.update (Function.update a₀ y p.1) z p.2 y = p.1
      rw [Function.update_of_ne hyz, Function.update_self]
    · change Function.update (Function.update a₀ y p.1) z p.2 z = p.2
      rw [Function.update_self]
  right_inv a := by
    funext x
    change Function.update (Function.update a₀ y (a y)) z (a z) x = a x
    by_cases hz : x = z
    · subst hz; rw [Function.update_self]
    · rw [Function.update_of_ne hz]
      by_cases hy : x = y
      · subst hy; rw [Function.update_self]
      · have := hY x hy hz
        exact Subsingleton.elim _ _

variable (h1 : ∀ x, x ≠ y → x ≠ z → ∀ h, ρ x h = 1)

include hY h1 hyz in
private theorem tensorRep_eq (h : G) (a a' : ∀ x, Y x) :
    tensorRep ρ h a a' = ρ y h (a y) (a' y) * ρ z h (a z) (a' z) := by
  rw [tensorRep_apply]
  refine Finset.prod_eq_mul y z hyz (fun x _ hx ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
    fun h ↦ (h (Finset.mem_univ _)).elim
  have := hY x hx.1 hx.2
  rw [h1 x hx.1 hx.2, Subsingleton.elim (a' x) (a x), Matrix.one_apply_eq]

variable (hyu : ∀ h, ρ y h ∈ unitaryGroup (Y y) ℂ) (hzu : ∀ h, ρ z h ∈ unitaryGroup (Y z) ℂ)

include hzu in
omit [Fintype X] [DecidableEq X] in
private theorem transpose_mul_conj (h : G) : (ρ z h)ᵀ * conjRep (ρ z) h = 1 := by
  have h2 := Matrix.mem_unitaryGroup_iff'.1 (hzu h)
  ext i j
  have h3 := congrArg star (congrFun (congrFun h2 i) j)
  simp only [Matrix.mul_apply, star_sum, star_mul', Matrix.star_apply, star_star] at h3
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, conjRep_apply]
  rw [h3]
  simp only [Matrix.one_apply]
  split_ifs <;> simp

include hyz hY h1 hzu in
/-- An invariant tensor is an intertwiner of `ρ_y` and the conjugate of `ρ_z`. -/
private theorem mem_invariants_iff (T : (∀ x, Y x) → ℂ) :
    T ∈ (mulVecRepresentation (tensorRep ρ)).invariants ↔
      ∀ h, ρ y h * Matrix.of (fun i k ↦ T (pairIndex hyz hY a₀ (i, k))) =
        Matrix.of (fun i k ↦ T (pairIndex hyz hY a₀ (i, k))) * conjRep (ρ z) h := by
  set F : Matrix (Y y) (Y z) ℂ := Matrix.of fun i k ↦ T (pairIndex hyz hY a₀ (i, k)) with hF
  have key : ∀ h i k, (tensorRep ρ h *ᵥ T) (pairIndex hyz hY a₀ (i, k)) =
      (ρ y h * F * (ρ z h)ᵀ) i k := fun h i k ↦ by
    rw [Matrix.mulVec, dotProduct, ← (pairIndex hyz hY a₀).sum_comp, Fintype.sum_prod_type,
      Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [tensorRep_eq hyz hY h1]
    have hy : ∀ p, pairIndex hyz hY a₀ p y = p.1 := fun p ↦
      congrArg Prod.fst ((pairIndex hyz hY a₀).left_inv p)
    have hz : ∀ p, pairIndex hyz hY a₀ p z = p.2 := fun p ↦
      congrArg Prod.snd ((pairIndex hyz hY a₀).left_inv p)
    rw [hy, hy, hz, hz, Matrix.transpose_apply]
    change _ * T _ = _ * T _ * _
    ring
  have hiff : T ∈ (mulVecRepresentation (tensorRep ρ)).invariants ↔
      ∀ h, ρ y h * F * (ρ z h)ᵀ = F := by
    refine ⟨fun hT h ↦ Matrix.ext fun i k ↦ ?_, fun hT h ↦ funext fun a ↦ ?_⟩
    · rw [← key]
      exact congrFun (hT h) _
    · obtain ⟨p, rfl⟩ := (pairIndex hyz hY a₀).surjective a
      rw [mulVecRepresentation_apply, key h p.1 p.2, hT h]
      rfl
  rw [hiff]
  refine forall_congr' fun h ↦ ⟨fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · conv_rhs => rw [← h2]
    rw [Matrix.mul_assoc _ (ρ z h)ᵀ, transpose_mul_conj hzu, Matrix.mul_one]
  · rw [h2, Matrix.mul_assoc, mul_eq_one_comm.1 (transpose_mul_conj hzu h), Matrix.mul_one]

open Classical in
include hyz hY h1 hyu hzu in
/-- **Two nontrivial factors**: the space of the invariant tensors has dimension one if the first
factor is equivalent to the complex conjugate of the second, and zero otherwise. -/
theorem finrank_invariants_twoLegs [∀ x, Nonempty (Y x)]
    (hyi : (mulVecRepresentation (ρ y)).IsIrreducible)
    (hzi : (mulVecRepresentation (ρ z)).IsIrreducible) :
    Module.finrank ℂ (mulVecRepresentation (tensorRep ρ)).invariants =
      if Nonempty ((mulVecRepresentation (conjRep (ρ z))).Equiv (mulVecRepresentation (ρ y)))
        then 1 else 0 := by
  let a₀ : ∀ x, Y x := fun x ↦ Classical.arbitrary _
  have hzi' := isIrreducible_conjRep hzu hzi
  have hiff := mem_invariants_iff (ρ := ρ) hyz hY a₀ h1 hzu
  split_ifs with h
  · obtain ⟨F, hF0, hF⟩ := exists_mul_eq_of_equiv h
    let T : (∀ x, Y x) → ℂ := fun a ↦ F (a y) (a z)
    have hTF : (Matrix.of fun i k ↦ T (pairIndex hyz hY a₀ (i, k))) = F := Matrix.ext fun i k ↦ by
      change F (pairIndex hyz hY a₀ (i, k) y) (pairIndex hyz hY a₀ (i, k) z) = F i k
      rw [show pairIndex hyz hY a₀ (i, k) y = i from
          congrArg Prod.fst ((pairIndex hyz hY a₀).left_inv (i, k)),
        show pairIndex hyz hY a₀ (i, k) z = k from
          congrArg Prod.snd ((pairIndex hyz hY a₀).left_inv (i, k))]
    have hT : T ∈ (mulVecRepresentation (tensorRep ρ)).invariants := (hiff T).2 (by
      rw [hTF]; exact hF)
    obtain ⟨i₀, k₀, h0⟩ : ∃ i k, F i k ≠ 0 := by
      by_contra! h0
      exact hF0 (Matrix.ext h0)
    refine finrank_eq_one (⟨T, hT⟩ : (mulVecRepresentation (tensorRep ρ)).invariants)
      (fun h2 ↦ hF0 ?_) fun ⟨T', hT'⟩ ↦ ?_
    · have h3 : T = 0 := congrArg Subtype.val h2
      rw [← hTF, h3]
      rfl
    · refine ⟨T' (pairIndex hyz hY a₀ (i₀, k₀)) / F i₀ k₀, Subtype.ext (funext fun a ↦ ?_)⟩
      obtain ⟨⟨i, k⟩, rfl⟩ := (pairIndex hyz hY a₀).surjective a
      have h3 := cross_eq hzi' hyi (conjRep_mem_unitaryGroup hzu) hyu hF ((hiff T').1 hT') i i₀ k k₀
      have h4 : T (pairIndex hyz hY a₀ (i, k)) = F i k := congrFun (congrFun hTF i) k
      change _ * T (pairIndex hyz hY a₀ (i, k)) = T' (pairIndex hyz hY a₀ (i, k))
      rw [h4, div_mul_eq_mul_div, div_eq_iff h0]
      change F i k * T' (pairIndex hyz hY a₀ (i₀, k₀)) =
        F i₀ k₀ * T' (pairIndex hyz hY a₀ (i, k)) at h3
      linear_combination h3
  · rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro T hT
    by_contra h0
    refine h (nonempty_equiv_of_mul_eq hzi' hyi ((hiff T).1 hT) fun h2 ↦ h0 (funext fun a ↦ ?_))
    obtain ⟨⟨i, k⟩, rfl⟩ := (pairIndex hyz hY a₀).surjective a
    exact congrFun (congrFun h2 i) k

end Two

end YangMills

end LGT

end
