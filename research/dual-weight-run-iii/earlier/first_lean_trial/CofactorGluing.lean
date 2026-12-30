/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.ExteriorPair
import LGTLean.DualWeights.WilsonFields

/-!
# Gluing with reversed faces of multiplicity `N-1`

A gluing step has access to a link used once by the accumulated surface
and once by the next word. On that link a reversed word raised to
`N-1` has exactly the same first moment as the original word.
Consequently the ordinary `glues` certificate suffices, even for any
subset of the subsequent faces marked for this substitution.
-/

open MeasureTheory Matrix Finset

noncomputable section

namespace LGT.DualWeights

variable {N : ℕ} {α E : Type*}

/-- A marked face stands for `N-1` copies of its reverse. -/
def marked (N : ℕ) (b : Bool) (z : ℂ) : ℂ :=
  if b then (starRingEnd ℂ z) ^ (N - 1) else z

theorem continuous_marked (N : ℕ) (b : Bool) : Continuous (marked N b) := by
  cases b
  · exact continuous_id
  · exact Complex.continuous_conj.pow _

private theorem integral_marked_aux (hN : 2 ≤ N) (A B : SU N) :
    ∫ g, tr (g * A) * marked N true (tr (g⁻¹ * B)) ∂haar N =
      (N : ℂ)⁻¹ * tr (A * B) := by
  rw [← integral_mul_right_eq_self _ B, tr_mul_comm A B]
  refine Eq.trans ?_ (integral_cofactor hN (B * A))
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp only [marked, ite_true, ← tr_inv, _root_.mul_inv_rev, inv_inv, ← mul_assoc,
    mul_comm (tr _)]
  rw [tr_mul_comm _ B, ← mul_assoc, mul_inv_cancel, one_mul]

private theorem integral_marked_pair (hN : 2 ≤ N) (s : Bool) (A B : SU N) :
    ∫ g, tr (cond s g g⁻¹ * A) * marked N true (tr (cond (!s) g g⁻¹ * B)) ∂haar N =
      (N : ℂ)⁻¹ * tr (A * B) := by
  cases s
  · have h := congrArg (starRingEnd ℂ) (integral_marked_aux hN A⁻¹ B⁻¹)
    rw [← integral_conj, map_mul, map_inv₀, map_natCast, ← tr_inv, _root_.mul_inv_rev, inv_inv,
      inv_inv, tr_mul_comm B A] at h
    refine Eq.trans ?_ h
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    simp only [Bool.not_false, Bool.cond_false, Bool.cond_true, marked, ite_true, map_pow, map_mul,
      ← tr_inv, _root_.mul_inv_rev, inv_inv, tr_mul_comm A g⁻¹, tr_mul_comm B g]
  · exact integral_marked_aux hN A B

variable [Fintype E] [DecidableEq α] {φ : α → E}

private theorem merge_marked (hN : 2 ≤ N) (hφ : φ.Injective) (x : α × Bool) (b : Bool)
    {A B : List (α × Bool)} (hA : x.1 ∉ A.map Prod.fst) (hB : x.1 ∉ B.map Prod.fst)
    {G : (α → SU N) → ℂ} (hG : Continuous G)
    (hGe : ∀ V g, G (Function.update V x.1 g) = G V) :
    ∫ U, loop (U ∘ φ) (x :: A) * marked N b (loop (U ∘ φ) ((x.1, !x.2) :: B)) * G (U ∘ φ)
        ∂linkMeasure N E =
      (N : ℂ)⁻¹ * ∫ U, loop (U ∘ φ) (A ++ B) * G (U ∘ φ) ∂linkMeasure N E := by
  cases b
  · exact integral_merge hN hφ x hA hB hG hGe
  classical
  have hc : Continuous fun U : E → SU N ↦ U ∘ φ :=
    continuous_pi fun a ↦ continuous_apply (φ a)
  have hF : Continuous fun U : E → SU N ↦ loop (U ∘ φ) (x :: A) *
      marked N true (loop (U ∘ φ) ((x.1, !x.2) :: B)) * G (U ∘ φ) :=
    (((continuous_loop _).comp hc).mul
      ((continuous_marked _ _).comp ((continuous_loop _).comp hc))).mul (hG.comp hc)
  rw [integral_link hF (φ x.1), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  have he (g : SU N) (s : Bool) (C : List (α × Bool)) (hC : x.1 ∉ C.map Prod.fst) :
      loop (Function.update (U ∘ φ) x.1 g) ((x.1, s) :: C) =
        tr (cond s g g⁻¹ * value (U ∘ φ) C) := by
    rw [← value_update (U ∘ φ) g hC]
    simp [loop, value]
  simp only [Function.update_comp_eq_of_injective U hφ, hGe, integral_mul_const]
  have he' (g : SU N) : loop (Function.update (U ∘ φ) x.1 g) (x :: A) =
      tr (cond x.2 g g⁻¹ * value (U ∘ φ) A) := he g x.2 A hA
  simp only [he', he _ _ B hB]
  rw [integral_marked_pair hN, loop, value_append, mul_assoc]

/-- A gluing certificate also evaluates the surface with reversed marked faces
of multiplicity `N - 1`. The multiplicity of the initial word must be one. -/
theorem integral_glue_marked (hN : 2 ≤ N) (hφ : φ.Injective) (c : List (α × Bool)) (m : ℕ)
    (P : List ((List (α × Bool) × (α × Bool)) × Bool)) (w : List (α × Bool))
    (h : glues c w (P.map Prod.fst) = true) :
    ∫ U, loop (U ∘ φ) w *
        ((P.map fun p ↦ marked N p.2 (loop (U ∘ φ) p.1.1)).prod * loop (U ∘ φ) c ^ m)
        ∂linkMeasure N E =
      (N : ℂ)⁻¹ ^ P.length *
        ∫ U, loop (U ∘ φ) (c ++ c) * loop (U ∘ φ) c ^ m ∂linkMeasure N E := by
  induction P generalizing w with
  | nil =>
    have hw : w = c ++ c := by simpa [glues] using h
    simp [hw]
  | cons p P ih =>
    obtain ⟨⟨q, x⟩, b⟩ := p
    simp only [List.map_cons, glues, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.forall_mem_map] at h
    obtain ⟨⟨⟨⟨⟨⟨hw, hq⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hG : Continuous fun V : α → SU N ↦
        (P.map fun p ↦ marked N p.2 (loop V p.1.1)).prod * loop V c ^ m :=
      (continuous_list_prod _ fun p _ ↦
        (continuous_marked _ _).comp (continuous_loop p.1.1)).mul ((continuous_loop c).pow m)
    have hGe (V : α → SU N) (g : SU N) :
        (P.map fun p ↦ marked N p.2 (loop (Function.update V x.1 g) p.1.1)).prod *
          loop (Function.update V x.1 g) c ^ m =
        (P.map fun p ↦ marked N p.2 (loop V p.1.1)).prod * loop V c ^ m := by
      rw [loop_update V g h4,
        List.map_congr_left fun p hp ↦ congrArg (marked N p.2) (loop_update V g (h3 p hp))]
    have key := merge_marked (E := E) hN hφ x b h1 h2 hG hGe
    simp only [loop_cut _ hw, loop_cut _ hq] at key
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have ih' := ih _ h5
    simp only [loop, value_reduce] at ih'
    simp only [mul_assoc] at key ⊢
    rw [key]
    simp only [loop]
    rw [ih', pow_succ']
    ring

end LGT.DualWeights
