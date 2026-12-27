/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TorusInsertion

/-!
# The mean of an insertion does not depend on the torus

The random clusters of a finite abelian group with an insertion
(`LGTLean/Net/ShellInsertion.lean`), in two finite systems that contain the same box.

* `LGT.GroupClusters.norm_cmean_ins_sub_free_le`: if a shell around the insertion cuts off with a
  large probability, the mean of the insertion is that of a function of the elements inside of the
  shell, in the system with all elements outside of the box closed, up to a small error.
* `LGT.GroupClusters.ins_map`: an insertion in the box is the same function of the open elements of
  the box in both systems.
* `LGT.CubicCells.cmean_free_eq`: **so the means with all elements outside of the box closed agree
  for two tori that contain the box.**

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.GroupClusters

open SpinClusters FactorClusters

section Free

variable {V E B : Type*} [AddCommGroup B] [Finite B] [Fintype V] [DecidableEq V] [Fintype B]
  [Fintype E] [DecidableEq E] {r : E → (V → B) →+ B} {φ : E → B} {χ : AddChar (V → B) ℂ}

open scoped Classical in
/-- **The mean of an insertion with the outside of `B'` closed.** -/
theorem norm_cmean_ins_sub_free_le {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    {K K' B' : Finset E} {Λ Λ' : Set V} {β ι : ℝ} (hKK : K ⊆ K')
    (hK : ∀ e ∈ K, ∀ σ σ' : V → B, (∀ v ∈ Λ, σ v = σ' v) → r e σ = r e σ')
    (hφ : ∀ e ∉ K, φ e = 0) (hχ : ∀ σ σ' : V → B, (∀ v ∈ Λ, σ v = σ' v) → χ σ = χ σ')
    (hbad : FactorClusters.mean (countFactor (kernels r)) p
      (fun O ↦ if HasCutoff r K K' Λ Λ' O then 0 else 1) ≤ β)
    (hι : ∀ η, ∑ e ∈ K',
      (FactorClusters.openProb (countFactor (kernels r)) (outerValues B' p η) e -
        FactorClusters.openProb (countFactor (kernels r)) (outerValues B' p ∅) e) ≤ ι) :
    ‖cmean (countFactor (kernels r)) p (ins r φ χ) -
      cmean (countFactor (kernels r)) (outerValues B' p ∅) (fun O ↦ ins r φ χ (O ∩ K'))‖ ≤
        2 * β + 4 * ι := by
  set f := countFactor (kernels r) with hf
  set I : Finset E → ℂ := fun O ↦ ins r φ χ (O ∩ K') with hI
  set b : Finset E → ℝ := fun O ↦ if HasCutoff r K K' Λ Λ' O then 0 else 1 with hb
  have hb0 : ∀ O, 0 ≤ b O := fun O ↦ by simp only [hb]; split_ifs <;> norm_num
  have hn : ∀ O, ‖I O‖ ≤ 1 := fun O ↦ norm_ins_le
  have h1 : ‖cmean f p (ins r φ χ) - cmean f p I‖ ≤ 2 * β := by
    rw [← cmean_sub]
    refine (norm_cmean_le hp hp1 (g := fun O ↦ 2 * b O) fun O ↦ ?_).trans ?_
    · by_cases h : HasCutoff r K K' Λ Λ' O
      · rw [show I O = ins r φ χ O from ins_inter h hK hφ hχ hKK, sub_self, norm_zero]
        exact mul_nonneg zero_le_two (hb0 O)
      · have : b O = 1 := ite_eq_right h
        rw [this]
        have := norm_sub_le (ins r φ χ O) (I O)
        have := hn O
        have := norm_ins_le (r := r) (φ := φ) (χ := χ) (O := O)
        linarith
    · rw [FactorClusters.mean_const_mul]
      linarith
  have hone : cmean f p (fun _ ↦ 1) = 1 := by
    have hZ := FactorClusters.sum_weight_pos_of_mem (f := f) hp hp1
    simp only [cmean, one_mul]
    rw [← Complex.ofReal_sum, div_self (Complex.ofReal_ne_zero.2 hZ.ne')]
  have h2 := norm_cmean_mul_sub_le (f := f) hp hp1 (B' := B') (F := I) (G := fun _ ↦ 1)
    (fun _ ↦ rfl) (fun _ ↦ norm_one.le) (M := cmean f (outerValues B' p ∅) I) (δ := 4 * ι)
    fun η ↦ (norm_cmean_outer_sub_le hp hp1 (K' := K')
      (fun O ↦ by simp only [hI, inter_assoc, inter_self]) hn η).trans
        (mul_le_mul_of_nonneg_left (hι η) (by norm_num))
  simp only [mul_one, hone] at h2
  calc _ ≤ ‖cmean f p (ins r φ χ) - cmean f p I‖ +
        ‖cmean f p I - cmean f (outerValues B' p ∅) I‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add h1 h2

end Free

section Map

variable {V V' V₀ E E' E₀ B : Type*} [AddCommGroup B] [Finite B] [Fintype B] [Fintype V]
  [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype E] [DecidableEq E] [Fintype E']
  [DecidableEq E'] {r : E → (V → B) →+ B} {r' : E' → (V' → B) →+ B} {φ : E → B} {φ' : E' → B}
  {χ : AddChar (V → B) ℂ} {χ' : AddChar (V' → B) ℂ}

/-- **An insertion in a box** is the same function of the open elements in two systems that contain
the box. -/
theorem ins_map (ι : E₀ ↪ E) (ι' : E₀ ↪ E') (j : V₀ ↪ V) (j' : V₀ ↪ V')
    (hr : ∀ e σ σ', σ ∘ j = σ' ∘ j' → r (ι e) σ = r' (ι' e) σ') (hφ : ∀ e, φ (ι e) = φ' (ι' e))
    (hχ : ∀ σ σ', σ ∘ j = σ' ∘ j' → χ σ = χ' σ') (A : Finset E₀) :
    ins r φ χ (A.map ι) = ins r' φ' χ' (A.map ι') := by
  classical
  have hext : ∀ σ : V → B, σ ∘ j = Function.extend j' (σ ∘ j) 0 ∘ j' := fun σ ↦
    (funext fun x ↦ j'.injective.extend_apply _ _ x).symm
  have hext' : ∀ σ' : V' → B, Function.extend j (σ' ∘ j') 0 ∘ j = σ' ∘ j' := fun σ' ↦
    funext fun x ↦ j.injective.extend_apply _ _ x
  by_cases h : ∃ σ, ∀ e ∈ A.map ι, r e σ = φ e
  · obtain ⟨σ, hσ⟩ := h
    have h1 : ∀ e ∈ A.map ι', r' e (Function.extend j' (σ ∘ j) 0) = φ' e := by
      rw [forall_mem_map] at hσ ⊢
      intro e he
      rw [← hr e σ _ (hext σ), hσ e he, hφ]
    rw [ins_eq hσ, ins_eq h1, hχ σ _ (hext σ)]
    refine if_congr ⟨fun H δ hδ ↦ ?_, fun H δ hδ ↦ ?_⟩ rfl rfl
    · rw [← hχ _ δ (hext' δ)]
      refine H _ ?_
      rw [forall_mem_map] at hδ ⊢
      intro e he
      rw [hr e _ δ (hext' δ), hδ e he]
    · rw [hχ δ _ (hext δ)]
      refine H _ ?_
      rw [forall_mem_map] at hδ ⊢
      intro e he
      rw [← hr e δ _ (hext δ), hδ e he]
  · have h1 : ¬∃ σ, ∀ e ∈ A.map ι', r' e σ = φ' e := by
      rintro ⟨σ, hσ⟩
      refine h ⟨Function.extend j (σ ∘ j') 0, ?_⟩
      rw [forall_mem_map] at hσ ⊢
      intro e he
      rw [hr e _ σ (hext' σ), hσ e he, hφ]
    rw [ins_eq_zero h, ins_eq_zero h1]

end Map

end LGT.GroupClusters

namespace LGT.CubicCells

open GroupClusters SpinClusters

variable {N N' n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B]

/-- The conditions of the box do not depend on the torus. -/
theorem torusHom_place (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N) (hn' : ∀ j, n j + 1 ≤ N' j)
    (o' : TorusVertex N') (e : BoxPlaq n ⊕ BoxLink n) (σ : TorusLink N → B) (σ' : TorusLink N' → B)
    (h : σ ∘ linkPlace hn o = σ' ∘ linkPlace hn' o') :
    torusHom N B (cellPlace hn o e) σ = torusHom N' B (cellPlace hn' o' e) σ' := by
  have key : ∀ {N : Fin 3 → ℕ} (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N) (p : BoxPlaq n)
      (σ : TorusLink N → B), torusHom N B (cellPlace hn o (.inl p)) σ =
        flux B p (σ ∘ linkPlace hn o) := fun {N} hn o p σ ↦ by
    have hB : linkPlace hn o (plaqLinkB p) =
        (torusShift (place o p.val.1) (p.val.2 + 1), p.val.2 + 2) :=
      Prod.ext (place_boxShift o _ _ p.property.1) rfl
    have hC : linkPlace hn o (plaqLinkC p) =
        (torusShift (place o p.val.1) (p.val.2 + 2), p.val.2 + 1) :=
      Prod.ext (place_boxShift o _ _ p.property.2) rfl
    change torusFlux B (place o p.val.1, p.val.2) σ = (σ (linkPlace hn o (plaqLinkA p)) -
      σ (linkPlace hn o (plaqLinkC p))) + (σ (linkPlace hn o (plaqLinkB p)) -
        σ (linkPlace hn o (plaqLinkD p)))
    rw [hB, hC]
    rfl
  rcases e with p | l
  · rw [key, key, h]
  · exact congrFun h l

variable [∀ j, NeZero (N j)] [∀ j, NeZero (N' j)] [Finite B] [Fintype B]

/-- **The means with all elements outside of the box closed** agree for two tori. -/
theorem cmean_free_eq (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N) (hn' : ∀ j, n j + 1 ≤ N' j)
    (o' : TorusVertex N') {p : (TorusVertex N × Fin 3) ⊕ TorusLink N → ℝ}
    {p' : (TorusVertex N' × Fin 3) ⊕ TorusLink N' → ℝ}
    (hp : ∀ e, p (cellPlace hn o e) = p' (cellPlace hn' o' e))
    {φ : (TorusVertex N × Fin 3) ⊕ TorusLink N → B}
    {φ' : (TorusVertex N' × Fin 3) ⊕ TorusLink N' → B}
    {χ : AddChar (TorusLink N → B) ℂ} {χ' : AddChar (TorusLink N' → B) ℂ}
    (hφ : ∀ e, φ (cellPlace hn o e) = φ' (cellPlace hn' o' e))
    (hχ : ∀ σ σ', σ ∘ linkPlace hn o = σ' ∘ linkPlace hn' o' → χ σ = χ' σ')
    (A : Finset (BoxPlaq n ⊕ BoxLink n)) :
    cmean (torusFactor N B) (outerValues (univ.map (cellPlace hn o)) p ∅)
        (fun O ↦ ins (torusHom N B) φ χ (O ∩ A.map (cellPlace hn o))) =
      cmean (torusFactor N' B) (outerValues (univ.map (cellPlace hn' o')) p' ∅)
        (fun O ↦ ins (torusHom N' B) φ' χ' (O ∩ A.map (cellPlace hn' o'))) := by
  classical
  have h1 : ∀ O : Finset (BoxPlaq n ⊕ BoxLink n),
      ins (torusHom N B) φ χ (O.map (cellPlace hn o) ∩ A.map (cellPlace hn o)) =
        ins (torusHom N' B) φ' χ' (O.map (cellPlace hn' o') ∩ A.map (cellPlace hn' o')) :=
    fun O ↦ by
    rw [← map_inter, ← map_inter]
    exact ins_map _ _ (linkPlace hn o) (linkPlace hn' o') (torusHom_place hn o hn' o') hφ hχ _
  rw [cmean_eq, cmean_eq]
  refine congrArg₂ (fun x y : ℝ ↦ (x : ℂ) + y * Complex.I) ?_ ?_
  · rw [torus_mean_free hn o (fun _ ↦ rfl) fun _ ↦ rfl,
      torus_mean_free hn' o' (fun e ↦ (hp e).symm) fun O ↦ congrArg Complex.re (h1 O).symm]
  · rw [torus_mean_free hn o (fun _ ↦ rfl) fun _ ↦ rfl,
      torus_mean_free hn' o' (fun e ↦ (hp e).symm) fun O ↦ congrArg Complex.im (h1 O).symm]

end LGT.CubicCells

end
