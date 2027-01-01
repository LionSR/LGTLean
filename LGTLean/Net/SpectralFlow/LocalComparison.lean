/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.CoherentFlow

/-!
# Local comparisons closed under cancellation

To split a region into two overlapping parts, run the regional operation on the first
and a correction on the second. In a ball contained in either part the two clipped
operations multiply to precisely the original one. The correction itself has the
same locality property, so this principle can be iterated in further directions.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

section Algebra

variable {A : Type*} [CStarAlgebra A] {U W : A}

/-- Action of a unitary on observables in the forward direction. -/
def act (U O : A) := U * O * star U

theorem act_mul (U W O : A) : act (U * W) O = act U (act W O) := by
  simp only [act, star_mul, mul_assoc]

theorem act_mul_star (hU : U ∈ unitary A) (O : A) : act U (act (star U) O) = O := by
  rw [← act_mul, Unitary.mul_star_self_of_mem hU]
  simp [act]

theorem norm_act_sub (hU : U ∈ unitary A) (O P : A) :
    ‖act U O - act U P‖ = ‖O - P‖ := by
  rw [act, act, ← sub_mul, ← mul_sub, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU),
    CStarRing.norm_mem_unitary_mul _ hU]

theorem norm_act_sub_self (hU : U ∈ unitary A) (O : A) :
    ‖act U O - O‖ = ‖⁅U, O⁆‖ := by
  rw [← CStarRing.norm_mul_mem_unitary (act U O - O) hU, sub_mul, act,
    mul_assoc _ (star U), Unitary.star_mul_self_of_mem hU, mul_one, Ring.lie_def]

theorem norm_act_star_sub (hU : U ∈ unitary A) (hW : W ∈ unitary A) (O : A) :
    ‖act (star U) O - act (star W) O‖ =
      ‖act U (act (star W) O) - act W (act (star W) O)‖ := by
  rw [← norm_act_sub hU, act_mul_star hU, act_mul_star hW, norm_sub_rev]

end Algebra

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {B : V → Finset V} {ω : V → V → ℝ} {E δ τ : ℝ}
  {W : Finset V → Matrix (Config X) (Config X) ℂ}

/-- A local family of unitaries, allowing every test with a commutator tail.
The cost per unit of input tail is at most `δ` for clipping to one ball. The
amplification in either direction is at most `E`. -/
structure IsLocalAction (B : V → Finset V) (ω : V → V → ℝ) (E δ : ℝ)
    (W : Finset V → Matrix (Config X) (Config X) ℂ) : Prop where
  amp_nonneg : 0 ≤ E
  error_nonneg : 0 ≤ δ
  mem : ∀ R, W R ∈ supportedOperators X R
  isUnitary : ∀ R, W R ∈ unitary (Matrix (Config X) (Config X) ℂ)
  test : ∀ (R : Finset V) (x : V) {C : ℝ} {O : Matrix (Config X) (Config X) ℂ},
    0 ≤ C → HasTail (matrixNet X) (ω x) C O →
    HasTail (matrixNet X) (ω x) (E * C) (act (W R) O) ∧
    HasTail (matrixNet X) (ω x) (E * C) (act (star (W R)) O) ∧
    ‖act (W R) O - act (W (R ∩ B x)) O‖ ≤ δ * C

/-- Correct for the part already run on `A` by undoing the overlap. -/
def correction {A : Type*} [Star A] [Mul A] (W : Finset V → A) (S R : Finset V) : A :=
  star (W (R ∩ S)) * W R

/-- **Correction preserves the comparison property.** This is the recursion step
that permits one binary split per additional spatial direction. -/
theorem IsLocalAction.correction (h : IsLocalAction B ω E δ W) (S : Finset V) :
    IsLocalAction B ω (E * E) (δ + δ * (E * E)) (Regional.correction W S) := by
  have hE := h.amp_nonneg
  have hδ := h.error_nonneg
  refine ⟨by positivity, by positivity, fun R ↦ ?_, fun R ↦
    mul_mem (Unitary.star_mem (h.isUnitary _)) (h.isUnitary R), ?_⟩
  · exact mul_mem (star_mem (supportedOperators_mono inter_subset_left (h.mem (R ∩ S)))) (h.mem R)
  intro R x C O hC hO
  obtain ⟨h1, -, h3⟩ := h.test R x hC hO
  have h2 := (h.test (R ∩ S) x hC hO).1
  simp only [Regional.correction, star_mul, star_star, act_mul, mul_assoc E E C]
  refine ⟨(h.test (R ∩ S) x (by positivity) h1).2.1,
    (h.test R x (by positivity) h2).2.1, ?_⟩
  let T := R ∩ B x
  have h4 := (h.test T x hC hO).1
  have h5 := (h.test (T ∩ S) x (by positivity) h4).2.1
  have h6 := (h.test (R ∩ S) x (by positivity) h5).2.2
  rw [show R ∩ S ∩ B x = T ∩ S by unfold T; rw [inter_right_comm]] at h6
  refine (norm_sub_le_norm_sub_add_norm_sub _ (act (star (W (R ∩ S))) (act (W T) O)) _).trans ?_
  rw [norm_act_sub (Unitary.star_mem (h.isUnitary _)),
    norm_act_star_sub (h.isUnitary _) (h.isUnitary _),
    add_mul, mul_assoc δ, mul_assoc E E C]
  exact add_le_add h3 h6

/-- **Local cancellation.** On any ball covered by either child, the clipped
operations multiply to the clipped operation of their parent. -/
theorem IsLocalAction.cancel (h : IsLocalAction B ω E δ W) {K S T : Finset V}
    (hS : S ⊆ K) (hT : T ⊆ K) (x : V) (hx : K ∩ B x ⊆ S ∨ K ∩ B x ⊆ T) :
    W (S ∩ B x) * Regional.correction W S (T ∩ B x) = W (K ∩ B x) := by
  unfold Regional.correction
  rcases hx with h1 | h2
  · have he : T ∩ B x ⊆ S := (inter_subset_inter hT Subset.rfl).trans h1
    have he' : S ∩ B x = K ∩ B x :=
      Subset.antisymm (inter_subset_inter hS Subset.rfl) (subset_inter h1 inter_subset_right)
    rw [inter_eq_left.2 he, Unitary.star_mul_self_of_mem (h.isUnitary _), mul_one, he']
  · have he : T ∩ B x = K ∩ B x :=
      Subset.antisymm (inter_subset_inter hT Subset.rfl) (subset_inter h2 inter_subset_right)
    have he' : K ∩ B x ∩ S = S ∩ B x := by
      rw [inter_right_comm, inter_eq_right.2 hS]
    rw [he, he', ← mul_assoc, Unitary.mul_star_self_of_mem (h.isUnitary _), one_mul]

theorem of_regionalFlow {p m : ℕ} {D s M J : ℝ} {g : Geometry V D m}
    (h : IsRegionalFlow g p s M W) (hτ : 0 ≤ τ)
    (hω : ∀ x, IsShellWeight (Matrix (Config X) (Config X) ℂ) g p s M (ω x) J)
    (hJ : 0 ≤ J) (ht : ∀ x, ∑ y ∈ (B x)ᶜ, ω x y ≤ τ) :
    IsLocalAction B ω (Real.exp (2 * J)) (Real.exp (2 * J) * J * τ) W := by
  refine ⟨by positivity, by positivity, h.mem, h.isUnitary, ?_⟩
  intro R x C O hC hO
  obtain ⟨h1, h2, h3⟩ := h.transfer (hω x) R (B x) hC hO
  rw [act, act, act, star_star]
  refine ⟨h1, h2, ?_⟩
  rw [norm_sub_rev]
  refine h3.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht x) hJ)
    (by positivity)).trans_eq ?_)
  ring

end ManyBody.SpectralFlow.Regional

end
