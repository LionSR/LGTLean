/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkComparison
import LGTLean.Realization.GroupElementGauge

/-!
# An energy bound on the sum of the vertex defects

Consider a finite group on a finite lattice without loops. Let `K = a ∑ P_e + U`
have a positive gauge-invariant eigenfunction of eigenvalue `l`. If every vertex
touches at most `d` links and `U` has one-link oscillation at most `D`, the form
of `l - K` controls the sum of the squared changes under all vertex moves.

This is a comparison for the charge sectors in
`docs/conjectures/toric_code_critical_point.md`, Section 1. The proof uses
separate changes of the links at a vertex. Each link occurs at both ends.
-/

open Finset Function

noncomputable section

namespace LGT.GroupElement

open LinkPotential

variable {V E G : Type*} [DecidableEq V] [DecidableEq E] [Group G]
  (Λ : Lattice V E)

private def vertexLinkPerm (v : V) (g : G) (e : E) : Equiv.Perm G :=
  (Equiv.mulLeft ((Pi.mulSingle v g : V → G) (Λ.src e))).trans
    (Equiv.mulRight ((Pi.mulSingle v g : V → G) (Λ.dst e))⁻¹)

variable [Fintype E]

omit [DecidableEq E] in
private theorem vertexLinkPerm_of_notMem (v : V) (g : G) (e : E) (he : e ∉ Λ.linksAt v) (y : G) :
    vertexLinkPerm Λ v g e y = y := by
  simp only [Lattice.linksAt, mem_filter, mem_univ, true_and, not_or] at he
  simp [vertexLinkPerm, Pi.mulSingle_eq_of_ne he.1, Pi.mulSingle_eq_of_ne he.2]

omit [DecidableEq E] in
private theorem vertexLinkPerm_bijective (hn : ∀ e, Λ.src e ≠ Λ.dst e)
    (v : V) (e : E) (he : e ∈ Λ.linksAt v) (y : G) :
    Bijective fun g ↦ vertexLinkPerm Λ v g e y := by
  rcases (mem_filter.mp he).2 with rfl | rfl
  · simpa [vertexLinkPerm, Pi.mulSingle_eq_of_ne (hn e).symm] using
      (Equiv.mulRight y).bijective
  · simpa [vertexLinkPerm, Pi.mulSingle_eq_of_ne (hn e)] using
      (show Bijective fun x : G ↦ y * x⁻¹ from
        ((Equiv.inv G).trans (Equiv.mulLeft y)).bijective)

variable [Fintype V] [Fintype G]

omit [DecidableEq E] in
private theorem sum_linksAt_le {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    ∑ v, ∑ e ∈ Λ.linksAt v, w e ≤ 2 * ∑ e, w e := by
  simp only [Lattice.linksAt, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e _ ↦ ?_
  have h : ∑ v, (if Λ.src e = v ∨ Λ.dst e = v then w e else 0) ≤
      ∑ v, ((if Λ.src e = v then w e else 0) + (if Λ.dst e = v then w e else 0)) := by
    refine sum_le_sum fun v _ ↦ ?_
    split_ifs <;> first | linarith [hw e] | tauto
  simpa [sum_add_distrib, two_mul] using h

/-- **Comparison with the vertex moves.** Dividing the sum of squares by
`2 |G|` gives the sum of the forms of one minus the vertex averages.
The coefficient of that sum is `a t^(d-1)/(2d)` for `d > 0`, with
`t = linkRatio |G| a D`. The test function is arbitrary. -/
theorem vertex_change_le {a D l : ℝ} {U u : (E → G) → ℝ} {d : ℕ}
    (hn : ∀ e, Λ.src e ≠ Λ.dst e) (hd : ∀ v, #(Λ.linksAt v) ≤ d)
    (hu : IsTop a U l u) (ha : 0 < a) (hD : 0 ≤ D)
    (hU : ∀ x e y, U (update x e y) - U x ≤ D)
    (hfix : ∀ k x, u (gaugeAct (Λ := Λ) k x) = u x) (f : (E → G) → ℝ) :
    a / Fintype.card G * linkRatio (Fintype.card G) a D ^ (d - 1) *
        ∑ v, ∑ g : G, ∑ x, (f x - f (gaugeAct (Λ := Λ) (Pi.mulSingle v g) x)) ^ 2 ≤
      4 * d * ∑ x, f x * (l * f x - op a U f x) := by
  let F (x) := f x / u x
  have hF : F * u = f := funext fun x ↦ div_mul_cancel₀ _ (hu.pos x).ne'
  let t := linkRatio (Fintype.card G) a D
  have ht : 0 < t := linkRatio_pos Fintype.card_pos ha hD
  have ht1 : t ≤ 1 := linkRatio_le_one Fintype.card_pos ha hD
  have hw (v) : t ^ (d - 1) *
        ∑ g : G, ∑ x, (f x - f (gaugeAct (Λ := Λ) (Pi.mulSingle v g) x)) ^ 2 ≤
      d * ∑ e ∈ Λ.linksAt v, linkSquares u F e := by
    refine le_trans (le_of_eq ?_) (sum_weightedChange_le hu.pos F ht.le ht1
      (hu.linkRatio_mul_le ha hD hU) (vertexLinkPerm Λ v) (Λ.linksAt v) (hd v)
      (vertexLinkPerm_of_notMem Λ v) (vertexLinkPerm_bijective Λ hn v))
    refine congrArg (_ * ·) (sum_congr rfl fun g _ ↦ sum_congr rfl fun x _ ↦ ?_)
    let k : V → G := Pi.mulSingle v g
    change (f x - f (gaugeAct (Λ := Λ) k x)) ^ 2 =
      weightedChange u F x (gaugeAct (Λ := Λ) k x)
    unfold weightedChange F
    rw [hfix]
    have hx := (hu.pos x).ne'
    field_simp
  have hs := sum_le_sum (s := univ) (fun v _ ↦ hw v)
  rw [← mul_sum, ← mul_sum] at hs
  have he := hu.dirichlet_eq F
  rw [hF] at he
  rw [mul_assoc (a / _)]
  refine (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left
    (sum_linksAt_le Λ (linkSquares_nonneg hu.pos F)) (by positivity))) (by positivity)).trans ?_
  linear_combination 2 * (d : ℝ) * he

end LGT.GroupElement

end
