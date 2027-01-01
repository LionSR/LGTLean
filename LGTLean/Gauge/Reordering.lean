/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.JordanWigner
import LGTLean.Net.PairSign
import Mathlib.Data.Fintype.Prod

/-!
# Changing the order of a Jordan–Wigner transformation

Let `r` and `r'` be two orders of the vertices, given by injective ranks. The fermion operators with
the strings of `r` and of `r'` are unitarily equivalent: let `R` be the product of the controlled
signs of the parities `τ_v` and `τ_w` over the pairs `{v, w}` that the two orders have in a
different order. Then `R ψ_v R` with the strings of `r` is `ψ_v` with the strings of `r'`
(`LGT.GaugeSystem.reorderSign_mul_string`), and the same for `ψ†_v` and for the hopping terms
(`LGT.GaugeSystem.reorderSign_mul_fermionHopping`). `R` is an involution, commutes with the
operators of the links, and is gauge invariant (`LGT.GaugeSystem.commute_reorderSign_gauge`).

In the occupation basis `R` multiplies a configuration by `-1` for every pair of odd vertices that
the two orders have in a different order. This is the sign of the permutation of the fermions.
-/

open ManyBody

namespace LGT

/-- The vertices that come before `v` in the order given by the rank `r`. -/
def rankBelow {V : Type*} [Fintype V] (r : V → ℕ) (v : V) : Finset V :=
  Finset.univ.filter fun w ↦ r w < r v

/-- **The pairs of vertices that two orders have in a different order.** -/
def invertedPairs {V : Type*} [Fintype V] [DecidableEq V] (r r' : V → ℕ) : Finset (Sym2 V) :=
  (Finset.univ.filter fun p : V × V ↦ r p.1 < r p.2 ∧ r' p.2 < r' p.1).image fun p ↦ s(p.1, p.2)

theorem mem_invertedPairs {V : Type*} [Fintype V] [DecidableEq V] {r r' : V → ℕ} {v w : V} :
    s(v, w) ∈ invertedPairs r r' ↔ r v < r w ∧ r' w < r' v ∨ r w < r v ∧ r' v < r' w := by
  simp only [invertedPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨a, b, h, h'⟩
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl h, .inr h]
  · rintro (h | h)
    exacts [⟨v, w, h, rfl⟩, ⟨w, v, h, Sym2.eq_swap⟩]

/-- The order of the vertices given by an injective rank. -/
@[reducible]
def rankOrder {V : Type*} [i : DecidableEq V] (r : V ↪ ℕ) : LinearOrder V :=
  { LinearOrder.lift' r r.injective with
    toDecidableEq := i
    compare_eq_compareOfLessAndEq := fun a b ↦
      (@LinearOrder.compare_eq_compareOfLessAndEq _ (LinearOrder.lift' r r.injective) a b).trans
        (by congr) }

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜]
  (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)

theorem commute_matterEmb_string (v w : V) :
    Commute (S.matterEmb v (τ v)) (S.matterEmb w (τ w)) := by
  by_cases h : v = w
  · subst h; exact Commute.refl _
  · exact S.matter_commute h _ _

variable [Fintype V] [DecidableEq V] [Invertible (2 : 𝕜)]

/-- **The sign of the change of the order** from `r` to `r'`. -/
def reorderSign (r r' : V → ℕ) : 𝒜 :=
  pairSign 𝕜 (S.commute_matterEmb_string τ) (invertedPairs r r')

theorem commute_reorderSign_linkEmb (r r' : V → ℕ) (e : E) (a : AL e) :
    Commute (S.reorderSign τ r r') (S.linkEmb e a) :=
  (commute_pairSign 𝕜 _ fun _ _ v _ ↦ S.link_matter_commute e v a _).symm

/-- The sign commutes with the matter operators that commute with the parity of their vertex. -/
theorem commute_reorderSign_matterEmb (r r' : V → ℕ) {v : V} {a : AM v} (h : Commute a (τ v)) :
    Commute (S.reorderSign τ r r') (S.matterEmb v a) :=
  (commute_pairSign 𝕜 _ fun _ _ w _ ↦ by
    by_cases hw : v = w
    · subst hw; exact h.map (S.matterEmb v)
    · exact S.matter_commute hw _ _).symm

variable {τ}

/-- The sign commutes with the Wilson lines. -/
theorem commute_reorderSign_wilsonLine (r r' : V → ℕ) {x y : V} (p : Λ.Path x y) :
    ∀ i j, Commute (S.reorderSign τ r r') (S.wilsonLine p i j) := by
  induction p with
  | nil v =>
    intro i j
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [Commute.one_right _, Commute.zero_right _]
  | forward e p ih =>
    intro i j
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact .sum_right _ _ _ fun k _ ↦ (S.commute_reorderSign_linkEmb τ r r' e _).mul_right (ih k j)
  | backward e p ih =>
    intro i j
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact .sum_right _ _ _ fun k _ ↦ (S.commute_reorderSign_linkEmb τ r r' e _).mul_right (ih k j)

/-- **The sign is gauge invariant.** -/
theorem commute_reorderSign_gauge [Fintype E] (hJ : ∀ v, (S.matter v).IsJWString (τ v))
    (r r' : V → ℕ) (g : V → G) : Commute (S.reorderSign τ r r') (S.gauge g).val := by
  rw [coe_gauge]
  refine Commute.mul_right ?_ ?_
  · exact MonoidHom.commute_noncommPiCoprod_apply S.linkUnitHom
      (hcomm := S.linkUnitHom_pairwise) _ _ fun e ↦ S.commute_reorderSign_linkEmb τ r r' e _
  · exact MonoidHom.commute_noncommPiCoprod_apply S.matterUnitHom
      (hcomm := S.matterUnitHom_pairwise) _ _ fun v ↦ S.commute_reorderSign_matterEmb τ r r'
        ((S.matter v).mem_invariants_iff.1 (hJ v).mem_invariants (g v))

variable (hτ : ∀ v, τ v * τ v = 1)

include hτ

theorem reorderSign_mul_self (r r' : V → ℕ) :
    S.reorderSign τ r r' * S.reorderSign τ r r' = 1 :=
  pairSign_mul_self 𝕜 _ (fun v ↦ by rw [← map_mul, hτ, map_one]) _

/-- **The change of the order of the fermions.** For an odd operator `a` of the vertex `v` and
injective ranks `r`, `r'`, `R (∏_{w <_r v} τ_w a) R = ∏_{w <_{r'} v} τ_w a`. -/
theorem reorderSign_mul_string {r r' : V → ℕ} (hr : Function.Injective r)
    (hr' : Function.Injective r') {v : V} {a : AM v} (ha : τ v * a = -(a * τ v)) :
    S.reorderSign τ r r' * (S.jwStringOn τ (rankBelow r v) * S.matterEmb v a) *
        S.reorderSign τ r r' =
      S.jwStringOn τ (rankBelow r' v) * S.matterEmb v a := by
  set R := S.reorderSign τ r r' with hR
  have h2 : ∀ w, S.matterEmb w (τ w) * S.matterEmb w (τ w) = 1 := fun w ↦ by
    rw [← map_mul, hτ, map_one]
  let t : Finset V := Finset.univ.filter fun w ↦ s(v, w) ∈ invertedPairs r r'
  have hvt : v ∉ t := by simp [t, mem_invertedPairs]
  have h3 : R * S.matterEmb v a = S.matterEmb v a * S.jwStringOn τ t * R :=
    pairSign_mul_of_anticommute 𝕜 (S.commute_matterEmb_string τ) h2
      (by rw [← map_mul, ha, map_neg, map_mul]) (fun w hw ↦ S.matter_commute (Ne.symm hw) _ _) _
      (by simp [mem_invertedPairs]) t fun w ↦ by simp [t]
  have h4 : Commute R (S.jwStringOn τ (rankBelow r v)) :=
    commute_pairSign_involutionProd 𝕜 (S.commute_matterEmb_string τ) _ _
  have h5 : S.jwStringOn τ (rankBelow r v) * S.jwStringOn τ t =
      S.jwStringOn τ (rankBelow r' v) := by
    refine (involutionProd_mul (S.commute_matterEmb_string τ) h2 _ _).trans ?_
    refine congrArg (S.jwStringOn τ) ?_
    ext w
    have h6 : r w = r v → w = v := fun h ↦ hr h
    have h7 : r' w = r' v → w = v := fun h ↦ hr' h
    simp only [Finset.mem_symmDiff, rankBelow, t, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_invertedPairs]
    by_cases hw : w = v
    · subst hw; simp
    · have h8 : r w ≠ r v := fun h ↦ hw (h6 h)
      have h9 : r' w ≠ r' v := fun h ↦ hw (h7 h)
      omega
  calc R * (S.jwStringOn τ (rankBelow r v) * S.matterEmb v a) * R
      = S.jwStringOn τ (rankBelow r v) * (R * S.matterEmb v a) * R := by
        rw [← mul_assoc, h4.eq]; simp only [mul_assoc]
    _ = S.jwStringOn τ (rankBelow r v) * (S.matterEmb v a * S.jwStringOn τ t) * (R * R) := by
        rw [h3]; simp only [mul_assoc]
    _ = S.jwStringOn τ (rankBelow r v) * S.jwStringOn τ t * S.matterEmb v a := by
        rw [S.reorderSign_mul_self hτ, mul_one, (S.commute_jwStringOn_matterEmb τ hvt a).eq.symm,
          mul_assoc]
    _ = _ := by rw [h5]

/-- **The hopping terms of fermions in two orders** of the vertices are conjugate by the sign of the
change of the order. -/
theorem reorderSign_mul_fermionHopping (r r' : V ↪ ℕ) (hJ : ∀ v, (S.matter v).IsJWString (τ v))
    {x y : V} (p : Λ.Path x y) :
    S.reorderSign τ r r' * (letI := rankOrder r; S.fermionHopping τ p) * S.reorderSign τ r r' =
      (letI := rankOrder r'; S.fermionHopping τ p) := by
  set R := S.reorderSign τ r r' with hR
  have h1 : ∀ v a, R * (letI := rankOrder r; S.jwAnnihilation τ v a) * R =
      (letI := rankOrder r'; S.jwAnnihilation τ v a) := fun v a ↦
    S.reorderSign_mul_string hτ r.injective r'.injective ((hJ v).anticomm_ψ a)
  have h2 : ∀ v a, R * (letI := rankOrder r; S.jwCreation τ v a) * R =
      (letI := rankOrder r'; S.jwCreation τ v a) := fun v a ↦
    S.reorderSign_mul_string hτ r.injective r'.injective ((hJ v).anticomm_ψdag a)
  have hR2 : R * R = 1 := S.reorderSign_mul_self hτ r r'
  simp only [fermionHopping, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h3 : ∀ Z, R * (S.wilsonLine p i j * (R * Z)) = S.wilsonLine p i j * Z := fun Z ↦ by
    rw [← mul_assoc, (S.commute_reorderSign_wilsonLine r r' p i j).eq, mul_assoc,
      ← mul_assoc R R, hR2, one_mul]
  rw [← h1 y j, ← h2 x i]
  simp only [mul_assoc]
  rw [h3]

end GaugeSystem

end LGT
