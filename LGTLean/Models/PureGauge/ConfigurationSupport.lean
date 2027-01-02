/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.ConfigurationMatrices

/-!
# A criterion for the support of a matrix on link configurations

Setting: a finite group `G`, a finite set `V` (the links of a lattice), and matrices `A` with rows
and columns indexed by the configurations `V → G`. For `S ⊆ V`, the algebra
`supportedOperators (fun _ ↦ G) S` consists of the matrices that act only on the coordinates in
`S`.

The file proves that `A` belongs to this algebra if, for every `v ∉ S`, it commutes with

* the multiplication by `f(g_v)`, for one fixed injective function `f : G → ℂ`, and
* the translations `g_v ↦ a g_v` of the coordinate `v`, for all `a ∈ G`.

*Idea of the proof.* The first condition makes `A(i, j)` vanish unless `i` and `j` agree outside
`S`; by the second, `A(i, j)` does not change under a common translation outside `S`.

## Main results

* `LGT.GroupElement.mem_supportedOperators_of_commuting`
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.GroupElement

variable {G V : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V]
  {A : Matrix (V → G) (V → G) ℂ} {S : Finset V}

private theorem commute_translation (u : V → G) (hu : ∀ v ∈ S, u v = 1)
    (h : ∀ v ∉ S, ∀ a : G, Commute A (regularRep ℂ (V → G) (Pi.mulSingle v a))) :
    Commute A (regularRep ℂ (V → G) u) := by
  suffices ∀ T : Finset V, ∀ w : V → G, (∀ v ∉ T, w v = 1) → (∀ v ∈ S, w v = 1) →
      Commute A (regularRep ℂ (V → G) w) from this univ u (by simp) hu
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro w hw _
    have : w = 1 := funext fun v ↦ hw v (notMem_empty _)
    rw [this, map_one]
    exact Commute.one_right _
  | @insert v T _ ih =>
    intro w hw hs
    let x : V → G := Pi.mulSingle v (w v)
    have hx (i : V) (hi : i ≠ v) : x i = 1 := Pi.mulSingle_eq_of_ne hi _
    have hx' (i : V) (hi : i ∈ S) : x i = 1 := by
      by_cases e : i = v
      · subst i
        simpa [x] using hs v hi
      exact hx i e
    have hc : Commute A (regularRep ℂ (V → G) x) := by
      by_cases hv : v ∈ S
      · have : x = 1 := by simp [x, hs v hv]
        rw [this, map_one]
        exact Commute.one_right _
      exact h v hv (w v)
    have hr : Commute A (regularRep ℂ (V → G) (x⁻¹ * w)) := by
      refine ih _ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · by_cases e : i = v
        · subst i
          simp [x]
        simp [hx i e, hw i (by simp [e, hi])]
      simp [hx' i hi, hs i hi]
    simpa only [← map_mul, mul_inv_cancel_left] using hc.mul_right hr

/-- If a matrix `B` commutes with the left translation by `u`, then `B(u i, u j) = B(i, j)`. -/
theorem apply_mul_of_commute_regularRep {n : Type*} [Group n] [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {u : n} (h : Commute B (regularRep ℂ n u)) (i j : n) :
    B (u * i) (u * j) = B i j := by
  have h1 := congrFun (congrFun h.eq (u * i)) j
  simpa [Matrix.mul_apply, regularRep, mul_ite, ite_mul] using h1

/-- **A criterion for the support with observables of single links.** Let `f : G → ℂ` be
injective. If `A` commutes, for every `v ∉ S`, with the multiplication by `f(g_v)` and with all
translations of the coordinate `v`, then `A` is supported in `S`. The group `G` need not be
commutative. -/
theorem mem_supportedOperators_of_commuting {f : G → ℂ} (hf : Function.Injective f)
    (hd : ∀ v ∉ S, Commute A (diagonal fun g ↦ f (g v)))
    (ht : ∀ v ∉ S, ∀ a : G, Commute A (regularRep ℂ (V → G) (Pi.mulSingle v a))) :
    A ∈ supportedOperators (fun _ : V ↦ G) S := by
  refine ⟨fun g k ⟨v, hv, hne⟩ ↦ ?_, fun g k g' k' hg _ ho ho' ↦ ?_⟩
  · have h := congrFun (congrFun (hd v hv).eq g) k
    rw [mul_diagonal, diagonal_mul, mul_comm (f (g v))] at h
    exact by_contra fun h0 ↦ hne (hf (mul_left_cancel₀ h0 h).symm)
  · rename_i hk
    let u := g' * g⁻¹
    have hu (v : V) (hv : v ∈ S) : u v = 1 := by simp [u, hg v hv]
    have h1 : u * k = k' := by
      ext v
      by_cases hv : v ∈ S
      · simp [hu v hv, hk v hv]
      simp [u, ho v hv, ho' v hv]
    have h2 := apply_mul_of_commute_regularRep (commute_translation u hu ht) g k
    rwa [h1, show u * g = g' from inv_mul_cancel_right g' g, eq_comm] at h2

end LGT.GroupElement

end
