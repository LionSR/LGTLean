/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Reflection

/-!
# One reflection step for a spin system with shifted differences

Consider a finite graph with sites `V` and oriented links `e` from `src e` to `dst e`, spins in a
finite set `S` with a real function `s`, and a map `k` of `S`. For a real wave function `ψ` on the
configurations and a real field `f` on the links let

`score ψ f = b ∑_v ⟨ψ, k_v ψ⟩ - (a/2) ∑_e ⟨ψ, (s(x_{src e}) - s(x_{dst e}) - f_e)² ψ⟩`,

where `k_v` changes the spin at `v` by `k`. It is the expectation of minus the Hamiltonian with
transverse field `b` and coupling `a ≥ 0`, with the differences shifted by `f`.

Let `R` be a reflection of the graph, under which a link between the two halves connects a site
with its image (`LGT.IsLinkReflection`), and let `f` be nonzero on one of these links. Then there
are a wave function `φ` of the same norm and a field `g`, whose values are `0` or up to sign
values of `f`, such that either `score φ g > score ψ f`, or `score φ g ≥ score ψ f` and
`∑_e g_e² < ∑_e f_e²`.

The pair `(φ, g)` is one of the two reflections: `φ` is one of the reflected states of
`LGT.Winding.exists_reflectedStates`, and `g` copies `f` from one half to the other and vanishes
on the links between them.

## Main definitions

* `LGT.Winding.score`: the variational expression above.

## Main results

* `LGT.Winding.reflect_score`: the reflection step.
-/

open Finset

noncomputable section

namespace LGT.Winding

variable {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype S]
  {src dst : E → V} {H : V → Prop} {R : Equiv.Perm V} {ρ : Equiv.Perm E}

private theorem flip_reflect (hR : ∀ v, R (R v) = v)
    {ψ : (V → S) → ℝ} (h : ∀ x, ψ (x ∘ R) = ψ x) (k : S → S) (v : V) :
    flipScore k ψ (R v) = flipScore k ψ v := by
  let J : Equiv.Perm (V → S) := ⟨(· ∘ R), (· ∘ R),
    fun x ↦ funext fun v ↦ congrArg x (hR v), fun x ↦ funext fun v ↦ congrArg x (hR v)⟩
  refine Fintype.sum_equiv J _ _ fun x ↦ ?_
  have h₁ : Function.update (x ∘ R) v (k (x (R v))) =
      Function.update x (R v) (k (x (R v))) ∘ R := by
    funext w
    by_cases hw : w = v
    · simp [hw]
    simp [hw]
  change ψ x * _ = ψ (x ∘ R) * ψ (Function.update (x ∘ R) v (k (x (R v))))
  rw [h₁, h, h]

private theorem bond_reflect (hR : ∀ v, R (R v) = v)
    {ψ : (V → S) → ℝ} (h : ∀ x, ψ (x ∘ R) = ψ x) (s : S → ℝ) (v w : V) (t : ℝ) :
    bondCost s ψ (R v) (R w) t = bondCost s ψ v w t := by
  let J : Equiv.Perm (V → S) := ⟨(· ∘ R), (· ∘ R),
    fun x ↦ funext fun v ↦ congrArg x (hR v), fun x ↦ funext fun v ↦ congrArg x (hR v)⟩
  refine Fintype.sum_equiv J _ _ fun x ↦ ?_
  have h₁ : ψ (J x) = ψ x := h x
  rw [h₁]
  rfl

variable (hR : IsLinkReflection src dst R ρ H)

omit [Fintype E] in
include hR in
private theorem flips_reflect {ψ P Q : (V → S) → ℝ} (h : ReflectedStates R H ψ P Q)
    (k : S → S) :
    ∑ v, flipScore k P v + ∑ v, flipScore k Q v = 2 * ∑ v, flipScore k ψ v := by
  rw [two_mul, ← Equiv.sum_comp R (flipScore k ψ), ← sum_add_distrib]
  conv_rhs =>
    lhs
    rw [Equiv.sum_comp R]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases hv : H v
  · rw [h.left_flip k v hv, ← flip_reflect hR.involutive h.right_symm k v,
      h.right_flip k (R v) (fun h ↦ (hR.exchange _).mp h hv)]
  rw [h.right_flip k v hv, ← flip_reflect hR.involutive h.left_symm k v,
    h.left_flip k _ ((hR.exchange _).mpr hv), add_comm]

open Classical in
/-- Reflection of an oriented bond field, with a choice of the side to
copy. -/
private def mirror (src dst : E → V) (R : Equiv.Perm V) (ρ : Equiv.Perm E)
    (H : V → Prop) (f : E → ℝ) (e : E) : ℝ :=
  if H (src e) ↔ H (dst e) then
    if H (src e) then f e else
      if src (ρ e) = R (src e) ∧ dst (ρ e) = R (dst e) then f (ρ e) else -f (ρ e)
  else 0

open Classical in
omit [Fintype V] in
include hR in
private theorem sum_reflected_le (f : E → ℝ)
    (c p q : V → V → ℝ → ℝ) (z : E → ℝ)
    (hs : ∀ v w t, c w v (-t) = c v w t)
    (hp : ∀ v w t, p (R v) (R w) t = p v w t)
    (hq : ∀ v w t, q (R v) (R w) t = q v w t)
    (hl : ∀ v w t, H v → H w → p v w t = c v w t)
    (hr : ∀ v w t, ¬ H v → ¬ H w → q v w t = c v w t)
    (hx : ∀ e, ¬ (H (src e) ↔ H (dst e)) →
      p (src e) (dst e) 0 + q (src e) (dst e) 0 ≤ 2 * z e) :
    (∑ e, p (src e) (dst e) (mirror src dst R ρ H f e)) +
      (∑ e, q (src e) (dst e) (mirror src dst R ρ (fun v ↦ ¬ H v) f e)) ≤
    2 * ∑ e, if H (src e) ↔ H (dst e) then c (src e) (dst e) (f e) else z e := by
  let A (e) := if H (src e) ↔ H (dst e) then c (src e) (dst e) (f e) else 0
  let Z (e) := if H (src e) ↔ H (dst e) then 0 else z e
  have he (e) : (if H (src e) ↔ H (dst e) then c (src e) (dst e) (f e) else z e) =
      A e + Z e := by unfold A Z; split <;> simp
  have hj (e) : (H (src (ρ e)) ↔ H (dst (ρ e))) ↔ (H (src e) ↔ H (dst e)) := by
    rcases hR.link e with h | h <;> rw [h.1, h.2, hR.exchange, hR.exchange] <;> tauto
  have hu (e) : c (R (src e)) (R (dst e))
      (if src (ρ e) = R (src e) ∧ dst (ρ e) = R (dst e) then f (ρ e) else -f (ρ e)) =
      c (src (ρ e)) (dst (ρ e)) (f (ρ e)) := by
    split_ifs with h
    · rw [h.1, h.2]
    have h' := (hR.link e).resolve_left h
    rw [h'.1, h'.2, hs]
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ e, (A e + A (ρ e) + 2 * Z e) := by
      refine sum_le_sum fun e _ ↦ ?_
      unfold mirror A Z
      simp only [not_iff_not, hj]
      by_cases h : H (src e) ↔ H (dst e)
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h,
          ite_eq_left h, ite_eq_left h, mul_zero, add_zero]
        by_cases hv : H (src e)
        · rw [ite_eq_left hv, ite_eq_right (not_not.mpr hv), hl _ _ _ hv (h.mp hv),
            ← hq (src e) (dst e), hr _ _ _ (fun h ↦ (hR.exchange _).mp h hv)
              (fun h' ↦ (hR.exchange _).mp h' (h.mp hv)), hu]
        rw [ite_eq_right hv, ite_eq_left hv, hr _ _ _ hv (mt h.mpr hv), ← hp (src e) (dst e),
          hl _ _ _ ((hR.exchange _).mpr hv) ((hR.exchange _).mpr (mt h.mpr hv)),
          hu, add_comm]
      rw [ite_eq_right h, ite_eq_right h, ite_eq_right h,
        ite_eq_right h, ite_eq_right h, zero_add, zero_add]
      exact hx e h
    _ = _ := by
      simp_rw [he, sum_add_distrib, Equiv.sum_comp ρ, ← mul_sum]
      ring

/-- The expression `b ∑_v flipScore k ψ v - (a/2) ∑_e bondCost s ψ (src e) (dst e) (f e)`: the
expectation in `ψ` of minus the Hamiltonian with a transverse term of strength `b` and the squared
differences of the spins, shifted by the field `f`, with the coefficient `a/2`. For Ising spins
and `f = 0` the squares give the usual interaction up to a constant. -/
def score (src dst : E → V) (s : S → ℝ) (k : S → S) (a b : ℝ)
    (ψ : (V → S) → ℝ) (f : E → ℝ) : ℝ :=
  b * (∑ v, flipScore k ψ v) - a / 2 * ∑ e, bondCost s ψ (src e) (dst e) (f e)

omit [Fintype V] [Fintype E] in
private theorem mirror_values (R : Equiv.Perm V) (ρ : Equiv.Perm E) (H : V → Prop)
    (f : E → ℝ) (e : E) :
    mirror src dst R ρ H f e = 0 ∨
      ∃ i, mirror src dst R ρ H f e = f i ∨ mirror src dst R ρ H f e = -f i := by
  unfold mirror
  split_ifs
  · exact .inr ⟨e, .inl rfl⟩
  · exact .inr ⟨ρ e, .inl rfl⟩
  · exact .inr ⟨ρ e, .inr rfl⟩
  · exact .inl rfl

include hR in
/-- Let `R` be a reflection of the graph, `a ≥ 0`, and let `f` be nonzero on some link between the
two halves. There are a wave function `φ` with the norm of `ψ` and a field `g` with values in
`{0, ±f_i}` such that `score φ g > score ψ f`, or `score φ g ≥ score ψ f` and
`∑_e g_e² < ∑_e f_e²`. -/
theorem reflect_score (s : S → ℝ) (k : S → S) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (ψ : (V → S) → ℝ) (f : E → ℝ)
    (hc : ∃ e, ¬ (H (src e) ↔ H (dst e)) ∧ f e ≠ 0) :
    ∃ (φ : (V → S) → ℝ) (g : E → ℝ),
      (∑ x, φ x ^ 2 = ∑ x, ψ x ^ 2) ∧ (∀ e, g e = 0 ∨ ∃ i, g e = f i ∨ g e = -f i) ∧
      (score src dst s k a b ψ f < score src dst s k a b φ g ∨
       score src dst s k a b ψ f ≤ score src dst s k a b φ g ∧
        ∑ e, g e ^ 2 < ∑ e, f e ^ 2) := by
  classical
  obtain ⟨P, Q, h⟩ := exists_reflectedStates hR.involutive hR.exchange ψ
  let g := mirror src dst R ρ H f
  let j := mirror src dst R ρ (fun v ↦ ¬ H v) f
  have hs : score src dst s k a b ψ f * 2 ≤
      score src dst s k a b P g + score src dst s k a b Q j := by
    have hc := sum_reflected_le hR f (bondCost s ψ) (bondCost s P) (bondCost s Q)
      (fun e ↦ bondCost s ψ (src e) (dst e) (f e)) (bondCost_swap _ _)
      (bond_reflect hR.involutive h.left_symm s) (bond_reflect hR.involutive h.right_symm s)
      (h.left_bond s) (h.right_bond s) fun e he ↦ by
        rw [hR.cross e he]
        exact h.cross s _ _
    simp only [ite_self] at hc
    unfold score g j
    linarith only [mul_le_mul_of_nonneg_left hc ha,
      congrArg (b * ·) (flips_reflect hR h k)]
  have he : (∑ e, g e ^ 2) + (∑ e, j e ^ 2) < 2 * ∑ e, f e ^ 2 := by
    have h' := sum_reflected_le hR f (fun _ _ t ↦ t ^ 2) (fun _ _ t ↦ t ^ 2)
      (fun _ _ t ↦ t ^ 2) (fun _ ↦ 0) (fun _ _ _ ↦ neg_sq _)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
      (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ by norm_num)
    refine lt_of_le_of_lt h' (mul_lt_mul_of_pos_left ?_ two_pos)
    obtain ⟨e, he, hf⟩ := hc
    exact sum_lt_sum (fun i _ ↦ by split <;> simp [sq_nonneg]) ⟨e, mem_univ _, by
      rw [ite_eq_right he]; exact sq_pos_of_ne_zero hf⟩
  by_cases hp : score src dst s k a b ψ f < score src dst s k a b P g
  · exact ⟨P, g, h.left_norm, mirror_values _ _ _ _, .inl hp⟩
  by_cases hq : score src dst s k a b ψ f < score src dst s k a b Q j
  · exact ⟨Q, j, h.right_norm, mirror_values _ _ _ _, .inl hq⟩
  by_cases hg : ∑ e, g e ^ 2 < ∑ e, f e ^ 2
  · exact ⟨P, g, h.left_norm, mirror_values _ _ _ _, .inr ⟨by linarith, hg⟩⟩
  exact ⟨Q, j, h.right_norm, mirror_values _ _ _ _, .inr ⟨by linarith, by linarith⟩⟩

end LGT.Winding
