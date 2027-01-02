/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.CoherentFlow

/-!
# Families of local unitaries stable under restriction

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. Write `act U O = U O U*`. `HasTail 𝔄 ω C O`
means `‖[Q, O]‖ ≤ C ‖Q‖ ∑ x ∈ Z, ω x` for every finite region `Z` and every `Q` in the algebra of
`Z`; here `𝔄 = matrixNet X`.

Fix for every site `x` a set `B x` of sites, in the applications a ball about `x`, and a weight
`ω x`. We consider families of unitaries `W R` supported in the regions `R ⊆ V` such that, for every
`O` with the tail `C (ω x)` (`IsLocalAction B ω E δ W`),

* conjugation by `W R` or `(W R)*` gives an observable with the tail `E C (ω x)`;
* `‖act (W R) O - act (W (R ∩ B x)) O‖ ≤ δ C`.

An example is the spectral flow restricted to regions (`IsRegionalFlow`). To implement `W K` in two
steps, apply `W S` and then `W'_S T = (W (T ∩ S))* (W T)` for sets `S, T ⊆ K`. This second family
`W'_S`, called `correction W S`, has the same properties with the constants `E ^ 2` and
`δ (1 + E ^ 2)`. Seen from a site `x` such that `K ∩ B x` is contained in `S` or in `T`, the two
steps give exactly `W (S ∩ B x) · W'_S (T ∩ B x) = W (K ∩ B x)`.

## Main definitions

* `ManyBody.SpectralFlow.Regional.act`: conjugation by a unitary.
* `ManyBody.SpectralFlow.Regional.IsLocalAction`: the property above.
* `ManyBody.SpectralFlow.Regional.correction`: the family `W'_S`.

## Main results

* `ManyBody.SpectralFlow.Regional.IsLocalAction.correction`: `W'_S` has the same properties.
* `ManyBody.SpectralFlow.Regional.IsLocalAction.cancel`: the product formula.
* `ManyBody.SpectralFlow.Regional.of_regionalFlow`: the spectral flow is an example.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

section Algebra

variable {A : Type*} [CStarAlgebra A] {U W : A}

/-- Conjugation `O ↦ U O U*`. -/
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

/-- The unitaries `W R`, supported in the regions `R`, act locally: for every site `x` and every `O`
with the tail `C (ω x)`, `C ≥ 0`, conjugation by `W R` and by its adjoint gives the tail
`E C (ω x)`, and replacing `W R` by `W (R ∩ B x)` changes `W R O (W R)*` by at most `δ C`. -/
structure IsLocalAction (B : V → Finset V) (ω : V → V → ℝ) (E δ : ℝ)
    (W : Finset V → Matrix (Config X) (Config X) ℂ) : Prop where
  /-- The factor `E` is nonnegative. -/
  amp_nonneg : 0 ≤ E
  /-- The error `δ` is nonnegative. -/
  error_nonneg : 0 ≤ δ
  /-- The unitary `W R` is supported in `R`. -/
  mem : ∀ R, W R ∈ supportedOperators X R
  /-- Every `W R` is unitary. -/
  isUnitary : ∀ R, W R ∈ unitary (Matrix (Config X) (Config X) ℂ)
  /-- The bounds for an observable with a tail centred at `x`: propagation in both directions and
  restriction to `B x`. -/
  test : ∀ (R : Finset V) (x : V) {C : ℝ} {O : Matrix (Config X) (Config X) ℂ},
    0 ≤ C → HasTail (matrixNet X) (ω x) C O →
    HasTail (matrixNet X) (ω x) (E * C) (act (W R) O) ∧
    HasTail (matrixNet X) (ω x) (E * C) (act (star (W R)) O) ∧
    ‖act (W R) O - act (W (R ∩ B x)) O‖ ≤ δ * C

/-- The family `R ↦ (W (R ∩ S))* (W R)`, which completes `W S` to the larger region. -/
def correction {A : Type*} [Star A] [Mul A] (W : Finset V → A) (S R : Finset V) : A :=
  star (W (R ∩ S)) * W R

/-- If the family `W` acts locally with the constants `E` and `δ`, then the family
`R ↦ (W (R ∩ S))* (W R)` acts locally with the constants `E ^ 2` and `δ + δ E ^ 2`. -/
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

/-- Let `S, T ⊆ K`, and let `K ∩ B x` be contained in `S` or in `T`. Then the product of
`W (S ∩ B x)` and `correction W S (T ∩ B x)` is `W (K ∩ B x)`. -/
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

/-- Let `W` be the spectral flow restricted to regions (`IsRegionalFlow`), let every weight `ω x` be
admissible with the strength `J ≥ 0`, and let `∑ y ∉ B x, ω x y ≤ τ` for every `x`. Then `W` acts
locally with the constants `E = e^{2 J}` and `δ = e^{2 J} J τ`. -/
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
