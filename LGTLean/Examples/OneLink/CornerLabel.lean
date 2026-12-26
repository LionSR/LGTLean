/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.SlotTrace
import Mathlib.Algebra.MvPolynomial.Funext
import QICLean.Representation.SchurWeyl.WeylCharacter

/-!
# The corner components as traces over a branch

Let `λ` be a label of `S_{m+1}` with partition `p` and `n` a label of `S_m`.  The slot trace of
`e_λ e_n ∈ ℂ[S_{m+1}]` (`branchElt`) vanishes unless `n` is obtained from `p` by removing a box, and
for the corner `r` it is `(f^λ / (m + 1))` times the corner component of `∂_i s_p`
(`slotPoly_branchElt`), because the sum over `n` is `(f^λ / (m + 1)) ∂_i s_p` and the summands are
eigenvectors of the Cherednik operator for the distinct contents of the corners.
-/

open Finset Matrix PermutationRepresentation TensorPower MvPolynomial

namespace LGT.OneLink

variable {N m k : ℕ}

/-! ### Schur polynomials -/

theorem eval_altPoly (p : Fin N → ℕ) (y : Fin N → ℂ) :
    eval y (altPoly p) = Partition.alternant (Partition.shiftedPart p) y := by
  rw [altPoly, Partition.alternant, Partition.alternant, RingHom.map_det]
  congr 1
  ext i j
  simp

theorem altPoly_zero_ne_zero : (altPoly 0 : MvPolynomial (Fin N) ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg (eval fun i : Fin N ↦ ((i : ℕ) : ℂ)) h
  have hy : Function.Injective fun i : Fin N ↦ ((i : ℕ) : ℂ) := fun a b hab ↦ by
    have hab' : ((a : ℕ) : ℂ) = (b : ℕ) := hab
    exact Fin.ext (by exact_mod_cast hab')
  have h2 : Partition.alternant (Partition.shiftedPart (0 : Fin N → ℕ))
      (fun i : Fin N ↦ ((i : ℕ) : ℂ)) =
        ((vandermonde fun i : Fin N ↦ ((i : ℕ) : ℂ)).submatrix id Fin.revPerm).det := by
    rw [Partition.alternant]
    congr 1
    ext i j
    simp only [of_apply, submatrix_apply, vandermonde_apply, id, Fin.revPerm_apply, Fin.val_rev,
      Partition.shiftedPart, Pi.zero_apply, zero_add]
    congr 1
    omega
  rw [eval_altPoly, map_zero, h2, det_permute'] at h1
  refine (mul_ne_zero ?_ (det_vandermonde_ne_zero_iff.mpr hy)) h1
  exact_mod_cast (Equiv.Perm.sign _).ne_zero

theorem schurPoly_unique {p : Fin N → ℕ} {S : MvPolynomial (Fin N) ℂ}
    (h : altPoly 0 * S = altPoly p) : schurPoly p = S := by
  classical
  have hex : ∃ S, altPoly 0 * S = altPoly p := ⟨S, h⟩
  rw [schurPoly, dite_eq_left hex]
  exact mul_left_cancel₀ altPoly_zero_ne_zero (hex.choose_spec.trans h.symm)

theorem eval_pTr (R : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (A : Fin k → Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℂ)) (y : Fin N → ℂ) :
    eval y (pTr R A) = pTr R fun c ↦ (A c).map (eval y) := by
  rw [pTr_eq_sum, pTr_eq_sum]
  simp [MvPolynomial.algebraMap_eq]

theorem ten_const_diagonal (y : Fin N → ℂ) :
    ten (fun _ : Fin k ↦ diagonal y) = tensorPow (diagonal y) := by
  ext w v
  rw [ten, of_apply, tensorPow_apply]

theorem pTr_complex (R : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (A : Fin k → Matrix (Fin N) (Fin N) ℂ) : pTr R A = (R * ten A).trace := by
  rw [pTr]; congr 2

/-- `Tr (π_λ X^{⊗k}) = f^λ s_λ`. -/
theorem pTr_labelProj {l : IrrepLabel (Equiv.Perm (Fin k))} (hl : HasRows N l) :
    pTr (labelProj (copyPerm (Fin N) k) l) (fun _ ↦ diagonal X) =
      C (l.dim : ℂ) * schurPoly (part N l) := by
  have hd : (l.dim : ℂ) ≠ 0 := by exact_mod_cast l.dim_pos.ne'
  have he : ∀ y : Fin N → ℂ, eval y (pTr (labelProj (copyPerm (Fin N) k) l)
      (fun _ ↦ diagonal X)) = l.dim * glChar N l y := fun y ↦ by
    rw [← trace_labelProj_mul_tensorPow, eval_pTr, pTr_complex, ← ten_const_diagonal]
    congr 3
    funext c
    ext a b
    simp [diagonal_apply, apply_ite (eval y)]
  have h : schurPoly (part N l) = C (l.dim : ℂ)⁻¹ *
      pTr (labelProj (copyPerm (Fin N) k) l) (fun _ ↦ diagonal X) := by
    refine schurPoly_unique (MvPolynomial.funext fun y ↦ ?_)
    rw [map_mul, map_mul, eval_C, he, inv_mul_cancel_left₀ hd, eval_altPoly, eval_altPoly,
      alternant_mul_glChar hl]
  rw [h, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hd, map_one, one_mul]

theorem eval_one_schurPoly {l : IrrepLabel (Equiv.Perm (Fin k))} (hl : HasRows N l) :
    eval 1 (schurPoly (part N l)) = multiplicity (copyPerm (Fin N) k) l := by
  have hd : (l.dim : ℂ) ≠ 0 := by exact_mod_cast l.dim_pos.ne'
  have h := congrArg (eval 1) (pTr_labelProj hl)
  rw [map_mul, eval_C, eval_pTr, pTr_complex] at h
  have h1 : (fun _ : Fin k ↦ (diagonal (X : Fin N → MvPolynomial (Fin N) ℂ)).map (eval 1)) =
      fun _ ↦ diagonal (1 : Fin N → ℂ) := by
    funext c
    ext a b
    simp [diagonal_apply, apply_ite (eval (1 : Fin N → ℂ))]
  rw [h1, ten_const_diagonal, trace_labelProj_mul_tensorPow, glChar_one] at h
  exact (mul_left_cancel₀ hd h).symm

/-! ### The slot traces of a branch -/

/-- `e_λ e_n`, `e_n` acting on the first `m` factors. -/
noncomputable def branchElt (l : IrrepLabel (Equiv.Perm (Fin (m + 1))))
    (n : IrrepLabel (Equiv.Perm (Fin m))) : MonoidAlgebra ℂ (Equiv.Perm (Fin (m + 1))) :=
  IrrepLabel.centralIdem l * IrrepLabel.restrictHom (firstCopies m) (IrrepLabel.centralIdem n)

theorem slotPoly_smul (i : Fin N) (c : ℂ) (a : MonoidAlgebra ℂ (Equiv.Perm (Fin (m + 1)))) :
    slotPoly i (c • a) = c • slotPoly i a := by
  rw [slotPoly, slotPoly, map_smul, pTr_eq_sum, pTr_eq_sum, smul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [smul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Algebra.smul_def]

theorem slotPoly_sum {ι : Type*} (i : Fin N) (s : Finset ι)
    (a : ι → MonoidAlgebra ℂ (Equiv.Perm (Fin (m + 1)))) :
    slotPoly i (∑ j ∈ s, a j) = ∑ j ∈ s, slotPoly i (a j) := by
  simp only [slotPoly, map_sum, pTr]
  rw [← trace_sum, ← sum_mul]
  congr 2
  ext w v
  simp [Matrix.sum_apply, map_sum]

/-- The slot traces of a branch are eigenvectors of the Cherednik operator. -/
theorem cherednik_branch (i : Fin N) (l : IrrepLabel (Equiv.Perm (Fin (m + 1))))
    (n : IrrepLabel (Equiv.Perm (Fin m))) :
    cherednik i (slotPoly i (branchElt l n)) =
      ((IrrepLabel.casimir l - IrrepLabel.casimir n) / 2) • slotPoly i (branchElt l n) := by
  rw [← slotPoly_starElement, branchElt, IrrepLabel.starElement_mul_centralIdem_mul, slotPoly_smul]

theorem sum_branchElt (l : IrrepLabel (Equiv.Perm (Fin (m + 1)))) :
    ∑ n, branchElt l n = IrrepLabel.centralIdem l := by
  simp only [branchElt]
  rw [← mul_sum, ← map_sum, IrrepLabel.sum_centralIdem, map_one, mul_one]

theorem rep_branchElt (l : IrrepLabel (Equiv.Perm (Fin (m + 1))))
    (n : IrrepLabel (Equiv.Perm (Fin m))) :
    groupAlgebraRep (copyPerm (Fin N) (m + 1)) (branchElt l n) =
      groupAlgebraRep (copyPerm (Fin N) (m + 1))
        (IrrepLabel.restrictHom (firstCopies m) (IrrepLabel.centralIdem n)) *
          labelProj (copyPerm (Fin N) (m + 1)) l := by
  rw [branchElt, IrrepLabel.centralIdem_mul_comm, map_mul]; rfl

theorem rep_branchElt_eq_zero {l : IrrepLabel (Equiv.Perm (Fin (m + 1)))}
    {n : IrrepLabel (Equiv.Perm (Fin m))} (h : IrrepLabel.branchMult (firstCopies m) l n = 0) :
    groupAlgebraRep (copyPerm (Fin N) (m + 1)) (branchElt l n) = 0 := by
  rw [rep_branchElt, groupAlgebraRep_mul_labelProj_eq_zero_iff]
  right
  set E := IrrepLabel.block l
    (IrrepLabel.restrictHom (firstCopies m) (IrrepLabel.centralIdem n)) with hE
  have h1 : E * E = E := by
    rw [hE, ← IrrepLabel.block_mul, ← map_mul, IrrepLabel.centralIdem_mul_self]
  have h2 := trace_eq_finrank_range_of_mul_self h1
  rw [hE, IrrepLabel.trace_block_centralIdem, h, Nat.cast_zero, mul_zero] at h2
  have h3 : LinearMap.range (toLin' E) = ⊥ :=
    Submodule.finrank_eq_zero.1 (by exact_mod_cast h2.symm)
  exact toLin'.injective (by rw [LinearMap.range_eq_bot.1 h3, map_zero])

theorem slotPoly_branchElt_eq_zero (i : Fin N) {l : IrrepLabel (Equiv.Perm (Fin (m + 1)))}
    {n : IrrepLabel (Equiv.Perm (Fin m))} (h : IrrepLabel.branchMult (firstCopies m) l n = 0) :
    slotPoly i (branchElt l n) = 0 := by
  rw [slotPoly, rep_branchElt_eq_zero h, pTr_eq_sum]
  simp

/-- All slots of a central element are equivalent. -/
theorem pTr_labelProj_update (l : IrrepLabel (Equiv.Perm (Fin (m + 1)))) (j : Fin (m + 1))
    (L : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℂ)) :
    pTr (labelProj (copyPerm (Fin N) (m + 1)) l) (Function.update (fun _ ↦ diagonal X) j L) =
      pTr (labelProj (copyPerm (Fin N) (m + 1)) l) (slot X L) := by
  set σ := Equiv.swap j (Fin.last m) with hσ
  have hR : ∀ w v : Fin (m + 1) → Fin N, labelProj (copyPerm (Fin N) (m + 1)) l (w ∘ σ) (v ∘ σ) =
      labelProj (copyPerm (Fin N) (m + 1)) l w v := fun w v ↦ by
    have hc := (commute_labelProj_permOp (copyPerm (Fin N) (m + 1)) l σ).eq
    have hcp : ∀ z : Fin (m + 1) → Fin N, copyPerm (Fin N) (m + 1) σ z = z ∘ σ := fun z ↦ by
      funext c; rw [copyPerm_apply, hσ, Equiv.swap_inv]; rfl
    have h1 := congrFun (congrFun hc (w ∘ σ)) v
    have hσσ : ∀ z : Fin (m + 1) → Fin N, (z ∘ σ) ∘ σ = z := fun z ↦ by
      funext c; simp [hσ]
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single (v ∘ σ), sum_eq_single w] at h1
    · rw [permOp_apply_apply, permOp_apply_apply, ite_eq_left (hcp v), ite_eq_left (hcp w),
        mul_one, one_mul] at h1
      exact h1
    · intro z _ hz
      rw [permOp_apply_apply, ite_eq_right, zero_mul]
      rw [hcp]
      intro e
      apply hz
      rw [← hσσ z, e, hσσ]
    · simp
    · intro z _ hz
      rw [permOp_apply_apply, ite_eq_right, mul_zero]
      rw [hcp]
      exact fun e ↦ hz e.symm
    · simp
  rw [pTr_eq_sum, pTr_eq_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun w ↦ ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun v ↦ ?_
  have hz : ∀ z : Fin (m + 1) → Fin N, (Equiv.arrowCongr σ (Equiv.refl _)) z = z ∘ σ := fun z ↦ by
    funext c; simp [hσ, Equiv.arrowCongr]
  rw [hz, hz, hR]
  congr 1
  refine Fintype.prod_equiv σ _ _ fun c ↦ ?_
  have h1 : slot X L (σ c) = Function.update (fun _ ↦ diagonal X) j L c := by
    rw [slot]
    rcases eq_or_ne c j with rfl | hc
    · rw [hσ, Equiv.swap_apply_left, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hc, Function.update_of_ne]
      intro e
      apply hc
      have := congrArg σ e
      rwa [hσ, Equiv.swap_apply_self, Equiv.swap_apply_right] at this
  have h2 : σ (σ c) = c := by rw [hσ, Equiv.swap_apply_self]
  rw [h1, Function.comp_apply, Function.comp_apply, h2]

/-- `∑_n F_i(e_λ e_n) = (f^λ / (m + 1)) ∂_i s_λ`. -/
theorem sum_slotPoly_branch (i : Fin N) {l : IrrepLabel (Equiv.Perm (Fin (m + 1)))}
    (hl : HasRows N l) : ((m : ℂ) + 1) • ∑ n, slotPoly i (branchElt l n) =
      (l.dim : ℂ) • pderiv i (schurPoly (part N l)) := by
  have h1 := congrArg (pderiv i) (pTr_labelProj hl)
  rw [pderiv_pTr] at h1
  simp only [map_pderiv_diagonal, pTr_labelProj_update] at h1
  rw [sum_const, card_univ, Fintype.card_fin] at h1
  rw [← slotPoly_sum, sum_branchElt]
  have h2 : pderiv i (C (l.dim : ℂ) * schurPoly (part N l)) =
      (l.dim : ℂ) • pderiv i (schurPoly (part N l)) := by
    rw [← smul_eq_C_mul, Derivation.map_smul]
  rw [← h2, ← h1, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  rfl

/-! ### Labels and corners -/

theorem label_ext {l l' : IrrepLabel (Equiv.Perm (Fin k))} (hl : HasRows N l) (hl' : HasRows N l')
    (h : part N l = part N l') : l = l' := by
  refine labelPart_injective (funext fun a ↦ ?_)
  by_cases ha : a < N
  · exact congrFun h ⟨a, ha⟩
  · rw [hl a (not_lt.1 ha), hl' a (not_lt.1 ha)]

theorem content_lt {p : Fin N → ℕ} {r s : Fin N} (hr : r ∈ corners p) (h : r < s) :
    (content p s).re < (content p r).re := by
  have h1 : p s < p r := (mem_filter.1 hr).2.2 s h
  have h2 : ((p s : ℕ) : ℝ) < p r := by exact_mod_cast h1
  have h3 : ((r : ℕ) : ℝ) < (s : ℕ) := by exact_mod_cast h
  simp only [content, Complex.sub_re, Complex.natCast_re, Complex.one_re]
  linarith

theorem content_ne {p : Fin N → ℕ} {r s : Fin N} (hr : r ∈ corners p) (hs : s ∈ corners p)
    (h : r ≠ s) : content p r ≠ content p s := fun e ↦ by
  rcases lt_or_gt_of_ne h with h | h
  · exact (content_lt hr h).ne (by rw [e])
  · exact (content_lt hs h).ne (by rw [e])

/-- The labels of `S_m` in a label of `S_{m+1}` are the corners of its partition. -/
theorem exists_corner_label {l : IrrepLabel (Equiv.Perm (Fin (m + 1)))} (hl : HasRows N l) :
    ∃ ν : Fin N → IrrepLabel (Equiv.Perm (Fin m)),
      (∀ r ∈ corners (part N l), HasRows N (ν r) ∧ part N (ν r) = removeBox (part N l) r ∧
        IrrepLabel.branchMult (firstCopies m) l (ν r) = 1 ∧
          (IrrepLabel.casimir l - IrrepLabel.casimir (ν r)) / 2 = content (part N l) r) ∧
      Set.InjOn ν (corners (part N l)) ∧
      ∀ n, IrrepLabel.branchMult (firstCopies m) l n ≠ 0 →
        ∃ r ∈ corners (part N l), ν r = n := by
  classical
  set p := part N l with hp
  have hex : ∀ r, ∃ n : IrrepLabel (Equiv.Perm (Fin m)), r ∈ corners p →
      HasRows N n ∧ part N n = removeBox p r := fun r ↦ by
    by_cases hr : r ∈ corners p
    · obtain ⟨-, hr0, hr1⟩ := mem_filter.1 hr
      have hanti : Antitone (removeBox p r) := fun a b hab ↦ by
        have hpab := antitone_part (q := N) l hab
        rw [← hp] at hpab
        simp only [removeBox, Function.update_apply]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact (Nat.sub_le _ _).trans (h1 ▸ hpab)
        · have : r < b := lt_of_le_of_ne (h2 ▸ hab) (Ne.symm h1)
          have := hr1 b this
          omega
        · exact hpab
      have hsum : ∑ a, removeBox p r a = m := by
        have h1 := sum_part hl
        rw [← hp, ← add_sum_erase univ p (mem_univ r)] at h1
        rw [← add_sum_erase univ _ (mem_univ r)]
        have h2 : ∑ a ∈ univ.erase r, removeBox p r a = ∑ a ∈ univ.erase r, p a :=
          sum_congr rfl fun a ha ↦ Function.update_of_ne (ne_of_mem_erase ha) _ _
        rw [h2, removeBox, Function.update_self]
        omega
      obtain ⟨n, h1, h2⟩ := exists_part_eq hanti hsum
      exact ⟨n, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨Classical.choice ⟨(Classical.choice (Fintype.card_pos_iff.1 (by
        by_contra h0
        have h1 := IrrepLabel.sum_dim_sq (Equiv.Perm (Fin m))
        have : IsEmpty (IrrepLabel (Equiv.Perm (Fin m))) :=
          Fintype.card_eq_zero_iff.1 (by omega)
        rw [univ_eq_empty, sum_empty] at h1
        exact Fintype.card_ne_zero h1.symm)))⟩, fun h ↦ absurd h hr⟩
  choose ν hν using hex
  have hbr : ∀ r ∈ corners p, labelPart l =
      Function.update (labelPart (ν r)) r (labelPart (ν r) r + 1) := fun r hr ↦ by
    obtain ⟨-, hr0, -⟩ := mem_filter.1 hr
    obtain ⟨h1, h2⟩ := hν r hr
    have h3 : ∀ a : Fin N, labelPart (ν r) a = removeBox p r a := fun a ↦ congrFun h2 a
    funext a
    rw [Function.update_apply]
    split_ifs with ha
    · subst ha
      rw [h3, removeBox, Function.update_self]
      change p r = _
      omega
    · by_cases haN : a < N
      · have : labelPart (ν r) a = removeBox p r ⟨a, haN⟩ := h3 ⟨a, haN⟩
        rw [this, removeBox, Function.update_of_ne fun e ↦ ha (congrArg Fin.val e)]
      · rw [hl a (not_lt.1 haN), h1 a (not_lt.1 haN)]
  refine ⟨ν, fun r hr ↦ ⟨(hν r hr).1, (hν r hr).2, (branchMult_eq_one_iff _ _).2 ⟨r, hbr r hr⟩,
    casimir_sub_casimir (hbr r hr)⟩, fun r hr s hs hrs ↦ ?_, fun n hn ↦ ?_⟩
  · by_contra hne
    have h1 := (hν r hr).2.symm.trans ((congrArg (part N) hrs).trans (hν s hs).2)
    have h2 := congrFun h1 r
    rw [removeBox, removeBox, Function.update_self, Function.update_of_ne hne] at h2
    have := (mem_filter.1 hr).2.1
    omega
  · obtain ⟨i, hi⟩ := exists_branch l n hn
    have hli : labelPart l i = labelPart n i + 1 := by rw [hi, Function.update_self]
    have hiN : i < N := by
      by_contra h
      rw [hl i (not_lt.1 h)] at hli
      omega
    have hoff : ∀ a, a ≠ i → labelPart l a = labelPart n a := fun a ha ↦ by
      rw [hi, Function.update_of_ne ha]
    have hr : (⟨i, hiN⟩ : Fin N) ∈ corners p := by
      refine mem_filter.2 ⟨mem_univ _, ?_, fun b hb ↦ ?_⟩
      · change 0 < labelPart l i
        omega
      · change labelPart l b < labelPart l i
        have hb' : i < (b : ℕ) := hb
        rw [hoff b hb'.ne', hli]
        exact Nat.lt_succ_of_le (labelPart_antitone n hb'.le)
    refine ⟨_, hr, labelPart_injective (funext fun a ↦ ?_)⟩
    have h1 := congrFun (hbr _ hr) a
    rw [Function.update_apply] at h1
    rcases eq_or_ne a i with rfl | ha
    · rw [ite_eq_left rfl] at h1
      change _ = labelPart (ν _) a + 1 at h1
      omega
    · rw [ite_eq_right ha] at h1
      rw [← h1, hoff a ha]

theorem aeval_apply_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] (J : Module.End ℂ V) {v : V}
    {c : ℂ} (h : J v = c • v) (P : Polynomial ℂ) : Polynomial.aeval J P v = P.eval c • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    have hn : ∀ n : ℕ, (J ^ n) v = c ^ n • v := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, hn, Polynomial.eval_monomial,
      Module.algebraMap_end_apply, smul_smul]

/-- **The slot trace of a branch is the corner component**:
`(m + 1) F_i(e_λ e_n) = f^λ P^{(i)}_{λ,n}`. -/
theorem slotPoly_branchElt (i : Fin N) {l : IrrepLabel (Equiv.Perm (Fin (m + 1)))}
    (hl : HasRows N l) {ν : Fin N → IrrepLabel (Equiv.Perm (Fin m))}
    (h1 : ∀ r ∈ corners (part N l), (IrrepLabel.casimir l - IrrepLabel.casimir (ν r)) / 2 =
      content (part N l) r) (h2 : Set.InjOn ν (corners (part N l)))
    (h3 : ∀ n, IrrepLabel.branchMult (firstCopies m) l n ≠ 0 → ∃ r ∈ corners (part N l), ν r = n)
    {r : Fin N} (hr : r ∈ corners (part N l)) :
    ((m : ℂ) + 1) • slotPoly i (branchElt l (ν r)) =
      (l.dim : ℂ) • cornerComp i (part N l) r := by
  classical
  set p := part N l
  have hsum : ∑ n, slotPoly i (branchElt l n) =
      ∑ s ∈ corners p, slotPoly i (branchElt l (ν s)) := by
    rw [← sum_image (f := fun n ↦ slotPoly i (branchElt l n)) (g := ν) h2]
    refine (sum_subset (subset_univ _) fun n _ hn ↦ slotPoly_branchElt_eq_zero i ?_).symm
    by_contra hne
    obtain ⟨s, hs, hsn⟩ := h3 n hne
    exact hn (mem_image.2 ⟨s, hs, hsn⟩)
  have h := sum_slotPoly_branch i hl
  rw [hsum] at h
  rw [cornerComp, ← map_smul, ← h, map_smul, map_sum]
  congr 1
  rw [sum_eq_single r]
  · rw [aeval_apply_eigen _ ((cherednik_branch i l (ν r)).trans (by rw [h1 r hr])),
      Polynomial.eval_prod, prod_eq_one, one_smul]
    intro s hs
    have hne := content_ne hr (mem_of_mem_erase hs) (ne_of_mem_erase hs).symm
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact inv_mul_cancel₀ (sub_ne_zero.2 hne)
  · intro s hs hsr
    rw [aeval_apply_eigen _ ((cherednik_branch i l (ν s)).trans (by rw [h1 s hs])),
      Polynomial.eval_prod, prod_eq_zero (mem_erase.2 ⟨hsr, hs⟩), zero_smul]
    simp
  · exact fun h ↦ absurd hr h

end LGT.OneLink
