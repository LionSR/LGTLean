/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Trotter

/-!
# Trotter errors of a sum of local terms

Let `H = ∑_a f a` be a sum of elements of a complete normed algebra, grouped into parts
`H_k = ∑_{grp a = k} f a` whose exponentials `e^{-iuH_k}` are contractions (self-adjoint parts in a
C*-algebra, for instance), and let `f a` and `f b` commute unless `r a b`; for local terms, `r a b`
says that they share a vertex or a link. The commutators of the parts in the bounds `Firstorder` and
`Secondorder` of arXiv:1804.02082 then expand into the commutators of the related terms, and

* `‖𝒰(t) - 𝒰_N(t)‖ ≤ t²/(2N) ∑_{grp a < grp b, r a b} ν a b` if `‖[f a, f b]‖ ≤ ν a b`;
* `‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) nestedCommutatorSum` if `‖[[f a, f b], f c]‖ ≤ ν a b c`.

The bounds `ν` are free: `2 w_a w_b` and `4 w_a w_b w_c` with `w_a = ‖f a‖` give the counts of
overlapping terms, the constants of Appendix `App:error` of the source the sharp ones.

These statements mention no gauge theory and move to QICLean with
`LGTLean.Net.Trotter`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: `Firstorder` and
`Secondorder` (lines 531–555) and the counts of Appendix `App:error` (lines 1099–1182).

## Main definitions

* `ProductFormula.nestedCommutatorSum` — the weighted count of the triples of terms.

## Main results

* `ProductFormula.norm_exp_sub_trotter_le_of_local` — the first-order error.
* `ProductFormula.norm_exp_sub_symmetricTrotter_le_nestedCommutatorSum` — the second-order error.
* `ProductFormula.nestedCommutatorSum_le_of_degree` — a uniform bound and degree.
-/

open NormedSpace

namespace ProductFormula

/-! ### Ring commutators -/

section RingLie

variable {R : Type*} [Ring R]

/-- `[a, Σ_i f_i] = Σ_i [a, f_i]` in a ring. -/
theorem lie_finset_sum {ι : Type*} (a : R) (s : Finset ι) (f : ι → R) :
    ⁅a, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, f i⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

/-- `[Σ_i f_i, a] = Σ_i [f_i, a]` in a ring. -/
theorem finset_sum_lie {ι : Type*} (s : Finset ι) (f : ι → R) (a : R) :
    ⁅∑ i ∈ s, f i, a⁆ = ∑ i ∈ s, ⁅f i, a⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

/-- `[a, x + y] = [a, x] + [a, y]` in a ring. -/
theorem ring_lie_add (a x y : R) : ⁅a, x + y⁆ = ⁅a, x⁆ + ⁅a, y⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

/-- `[a, a] = 0` in a ring. -/
theorem ring_lie_self (a : R) : ⁅a, a⁆ = 0 := sub_self _

/-- `[b, a] = -[a, b]` in a ring. -/
theorem ring_lie_comm (a b : R) : ⁅b, a⁆ = -⁅a, b⁆ := (neg_sub _ _).symm

/-- `[-a, b] = -[a, b]` in a ring. -/
theorem ring_neg_lie (a b : R) : ⁅-a, b⁆ = -⁅a, b⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

/-- `[0, b] = 0` in a ring. -/
theorem ring_zero_lie (b : R) : ⁅(0 : R), b⁆ = 0 := by
  simp only [Ring.lie_def, zero_mul, mul_zero, sub_zero]

/-- The Jacobi identity `[[a, b], c] = [a, [b, c]]` when `a` and `c` commute. -/
theorem ring_lie_lie_of_commute {a b c : R} (h : Commute a c) : ⁅⁅a, b⁆, c⁆ = ⁅a, ⁅b, c⁆⁆ := by
  have e : ⁅⁅a, b⁆, c⁆ = ⁅a, ⁅b, c⁆⁆ + ⁅⁅a, c⁆, b⁆ := by simp only [Ring.lie_def]; noncomm_ring
  rw [e, h.lie_eq, ring_zero_lie, add_zero]

/-- `[[a, b], c] = 0` when `c` commutes with `a` and with `b`. -/
theorem ring_lie_lie_eq_zero_of_commute {a b c : R} (ha : Commute a c) (hb : Commute b c) :
    ⁅⁅a, b⁆, c⁆ = 0 := by
  rw [Ring.lie_def a b, ← commute_iff_lie_eq]
  exact (ha.mul_left hb).sub_left (hb.mul_left ha)

/-- `[k • a, b] = k • [a, b]` in an algebra. -/
theorem ring_smul_lie {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R] (k : 𝕜) (a b : R) :
    ⁅k • a, b⁆ = k • ⁅a, b⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

end RingLie

section NormedLie

variable {R : Type*} [NormedRing R]

/-- `‖[x, y]‖ ≤ 2 a b` for `‖x‖ ≤ a` and `‖y‖ ≤ b`. -/
theorem norm_lie_le_of_le {x y : R} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖⁅x, y⁆‖ ≤ 2 * a * b := by
  rw [Ring.lie_def]
  refine (norm_mul_sub_mul_le x y).trans ?_
  have := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg x).trans hx)
  linarith

/-- `‖[[x, y], z]‖ ≤ 4 a b c` for `‖x‖ ≤ a`, `‖y‖ ≤ b` and `‖z‖ ≤ c`. -/
theorem norm_lie_lie_le_of_le {x y z : R} {a b c : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b)
    (hz : ‖z‖ ≤ c) : ‖⁅⁅x, y⁆, z⁆‖ ≤ 4 * a * b * c := by
  refine (norm_lie_le_of_le (norm_lie_le_of_le hx hy) hz).trans_eq ?_
  ring

end NormedLie

/-! ### Commutators of sums of local terms -/

section Sums

variable {R : Type*} [NormedRing R] {T T' : Type*}

/-- **The commutator of two sums of local terms**: if `f a` and `g b`, `a ∈ A`, `b ∈ B`, commute
unless `r a b`, then `‖[∑_A f, ∑_B g]‖ ≤ ∑_{a ∈ A} ∑_{b ∈ B, r a b} ‖[f a, g b]‖`. -/
theorem norm_lie_sum_le (f : T → R) (g : T' → R) (r : T → T' → Prop)
    [∀ a b, Decidable (r a b)] (A : Finset T) (B : Finset T')
    (hc : ∀ a ∈ A, ∀ b ∈ B, ¬r a b → Commute (f a) (g b)) :
    ‖⁅∑ a ∈ A, f a, ∑ b ∈ B, g b⁆‖ ≤ ∑ a ∈ A, ∑ b ∈ B with r a b, ‖⁅f a, g b⁆‖ := by
  rw [finset_sum_lie]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  rw [lie_finset_sum, ← Finset.sum_filter_of_ne fun b hb' hb ↦
    not_not.mp fun h ↦ hb (hc a ha b hb' h).lie_eq]
  exact norm_sum_le _ _

variable (f : T → R) (r : T → T → Prop) [DecidableRel r]
  (hc : ∀ a b, ¬r a b → Commute (f a) (f b))
include hc

/-- **The nested commutator of three sums of local terms**: if `f a` and `f b` commute unless
`r a b`, then `[[f a, f b], f c]` vanishes unless `r a b` and one of `r a c`, `r b c`, and
`‖[[∑_A f, ∑_B f], ∑_C f]‖ ≤
∑_{a ∈ A} ∑_{b ∈ B, r a b} ∑_{c ∈ C, r a c ∨ r b c} ‖[[f a, f b], f c]‖`. The local nested
commutators enter exactly, so that the sharp bounds of arXiv:1804.02082, lines 1157–1171, can be
used. -/
theorem norm_lie_lie_sum_le (A B C : Finset T) :
    ‖⁅⁅∑ a ∈ A, f a, ∑ b ∈ B, f b⁆, ∑ c ∈ C, f c⁆‖ ≤
      ∑ a ∈ A, ∑ b ∈ B with r a b, ∑ c ∈ C with r a c ∨ r b c, ‖⁅⁅f a, f b⁆, f c⁆‖ := by
  rw [finset_sum_lie, finset_sum_lie]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [lie_finset_sum (f a), ← Finset.sum_filter_of_ne fun b _ hb ↦
    not_not.mp fun h ↦ hb (hc a b h).lie_eq, finset_sum_lie]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [lie_finset_sum, ← Finset.sum_filter_of_ne fun c _ h ↦ not_not.mp fun h' ↦ h <| by
    rw [not_or] at h'
    exact ring_lie_lie_eq_zero_of_commute (hc a c h'.1) (hc b c h'.2)]
  exact norm_sum_le _ _

end Sums

/-! ### The weighted count of the second-order formula -/

section Count

variable {T : Type*} [Fintype T] {p : ℕ} (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r]
  (ν : T → T → T → ℝ)

/-- **The contribution of the first term `a`** to `ProductFormula.nestedCommutatorSum`. -/
noncomputable def nestedCommutatorSumAt (a : T) : ℝ :=
  ∑ b with grp a < grp b ∧ r a b, (∑ c with grp a < grp c ∧ (r a c ∨ r b c), ν a b c +
    (∑ c with grp c = grp a ∧ (r a c ∨ r b c), ν a b c) / 2)

/-- **The weighted count of the nested commutators of the second-order formula.** For terms
grouped into the parts `k` by `grp`, a relation `r` (the pairs of terms that need not commute)
and weights `ν a b c` bounding `‖[[f a, f b], f c]‖`, the sum over the terms `a` of
`∑_{b > a, r a b} (∑_{c > a, r a c ∨ r b c} ν a b c + ½ ∑_{c ~ a, r a c ∨ r b c} ν a b c)`, where
`b > a` means that `b` lies in a later part and `c ~ a` that `c` lies in the same part. It bounds
the sum of arXiv:1804.02082, `Secondorder` (lines 549–555), as counted in lines 1157–1182. -/
noncomputable def nestedCommutatorSum : ℝ :=
  ∑ a, nestedCommutatorSumAt grp r ν a

variable {grp r ν}

/-- **The count with a uniform weight and degree**: if every weight is at most `κ` and every term
is related to at most `Δ` terms, the count is at most `2 κ Δ² #T`. On a lattice of bounded degree
this is the scaling with `𝒩_links` of `secondordertrott` (arXiv:1804.02082, lines 579–587). -/
theorem nestedCommutatorSum_le_of_degree {κ : ℝ} (hκ : 0 ≤ κ) {Δ : ℕ}
    (hν : ∀ a b c, ν a b c ≤ κ) (hΔ : ∀ a, (Finset.univ.filter (r a)).card ≤ Δ) :
    nestedCommutatorSum grp r ν ≤ 2 * κ * Δ ^ 2 * Fintype.card T := by
  classical
  have hC : ∀ (q : T → Prop) [DecidablePred q] (a b : T),
      ∑ c with q c ∧ (r a c ∨ r b c), ν a b c ≤
        ((Finset.univ.filter fun c ↦ q c ∧ (r a c ∨ r b c)).card : ℝ) * κ := fun q _ a b ↦ by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hν a b c
  have hB : ∀ a b, ∑ c with grp a < grp c ∧ (r a c ∨ r b c), ν a b c +
      (∑ c with grp c = grp a ∧ (r a c ∨ r b c), ν a b c) / 2 ≤ 2 * Δ * κ := by
    intro a b
    have hcard : (Finset.univ.filter fun c ↦ grp a < grp c ∧ (r a c ∨ r b c)).card +
        (Finset.univ.filter fun c ↦ grp c = grp a ∧ (r a c ∨ r b c)).card ≤ 2 * Δ := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun c _ h h' ↦
        (ne_of_gt h.1) h'.1)]
      refine (Finset.card_le_card (t := Finset.univ.filter (r a) ∪ Finset.univ.filter (r b))
        fun c hc ↦ ?_).trans ((Finset.card_union_le _ _).trans ?_)
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        tauto
      · have := hΔ a; have := hΔ b; omega
    have hcard' := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast at hcard'
    have h₁ := hC (grp a < grp ·) a b
    have h₂ := hC (grp · = grp a) a b
    have := mul_le_mul_of_nonneg_right hcard' hκ
    have h0 : 0 ≤ ((Finset.univ.filter fun c ↦ grp c = grp a ∧ (r a c ∨ r b c)).card : ℝ) * κ := by
      positivity
    linarith
  calc nestedCommutatorSum grp r ν ≤ ∑ _a : T, Δ * (2 * Δ * κ) :=
        Finset.sum_le_sum fun a _ ↦ (Finset.sum_le_card_nsmul _ _ _ fun b _ ↦ hB a b).trans <| by
          rw [nsmul_eq_mul]
          have hcard : (Finset.univ.filter fun b ↦ grp a < grp b ∧ r a b).card ≤ Δ :=
            (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h ↦ h.2)).trans (hΔ a)
          gcongr
    _ = 2 * κ * Δ ^ 2 * Fintype.card T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Count

/-! ### The Trotter errors -/

section Local

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {T : Type*} [Fintype T]
  {p : ℕ} (f : T → 𝔸) (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r]
  (hc : ∀ a b, ¬r a b → Commute (f a) (f b))
  (hH : ∀ (k : Fin p) (u : ℝ), ‖exp ((-Complex.I * u) • ∑ a with grp a = k, f a)‖ ≤ 1)
include hc hH

/-- **The first-order Trotter error of a sum of local terms.** Let the terms `f a` be grouped into
parts `H_k = ∑_{grp a = k} f a` with contractive exponentials `e^{-iuH_k}` and let `f a` and `f b`
commute unless `r a b`. If `‖[f a, f b]‖ ≤ ν a b` whenever `a` lies in an earlier part than `b`,
then `‖𝒰(t) - 𝒰_N(t)‖ ≤ t²/(2N) ∑_a ∑_{b > a, r a b} ν a b`, for the parts applied in any order
`σ`. This is `Firstorder` of arXiv:1804.02082 (lines 531–540), with every commutator replaced by
the sum of the local ones. -/
theorem norm_exp_sub_trotter_le_of_local {ν : T → T → ℝ}
    (hν : ∀ a b, grp a < grp b → r a b → ‖⁅f a, f b⁆‖ ≤ ν a b) (σ : Equiv.Perm (Fin p)) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • ∑ a, f a) - trotter ((fun k ↦ ∑ a with grp a = k, f a) ∘ σ) t N‖ ≤
      t ^ 2 / (2 * N) * ∑ a, ∑ b with grp a < grp b ∧ r a b, ν a b := by
  have h := norm_exp_sub_trotter_perm_le (fun k ↦ ∑ a with grp a = k, f a) hH σ t hN
  rw [Finset.sum_fiberwise] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Finset.sum_fiberwise Finset.univ grp]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc _ ≤ ∑ k with j < k, ∑ a with grp a = j, ∑ b with grp b = k ∧ r a b, ν a b := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [← Ring.lie_def]
        refine (norm_lie_sum_le f f r _ _ fun a _ b _ ↦ hc a b).trans
          (Finset.sum_le_sum fun a ha ↦ ?_)
        rw [Finset.filter_filter]
        refine Finset.sum_le_sum fun b hb ↦ hν a b ?_ (Finset.mem_filter.mp hb).2.2
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2.1]
        exact (Finset.mem_filter.mp hk).2
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [(Finset.mem_filter.mp ha).2]
        simp only [← Finset.filter_filter _ (r a), Finset.filter_comm _ (r a)]
        rw [Finset.sum_fiberwise_eq_sum_filter]
        simp only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The second-order Trotter error of a sum of local terms.** Let the terms `f a` be grouped
into parts `H_k = ∑_{grp a = k} f a` with contractive exponentials `e^{-iuH_k}` and let `f a` and
`f b` commute unless `r a b`. If
`‖[[f a, f b], f c]‖ ≤ ν a b c` whenever `a` lies in an earlier part than `b` and not in a later
part than `c`, then `‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) nestedCommutatorSum`. This is
`Secondorder` of arXiv:1804.02082 (lines 543–555), with every nested commutator replaced by the
sum of the local ones. -/
theorem norm_exp_sub_symmetricTrotter_le_nestedCommutatorSum {ν : T → T → T → ℝ}
    (hν : ∀ a b c, grp a < grp b → grp a ≤ grp c → r a b → r a c ∨ r b c →
      ‖⁅⁅f a, f b⁆, f c⁆‖ ≤ ν a b c) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • ∑ a, f a) -
        symmetricTrotter (fun k ↦ ∑ a with grp a = k, f a) t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * nestedCommutatorSum grp r ν := by
  have h := norm_exp_sub_symmetricTrotter_le (fun k ↦ ∑ a with grp a = k, f a) hH t hN
  have hR : ∀ k, ∑ j with k < j, ∑ a with grp a = j, f a = ∑ a with k < grp a, f a := by
    intro k
    rw [Finset.sum_fiberwise_eq_sum_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Finset.sum_fiberwise, hR, ← Ring.lie_def] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [nestedCommutatorSum, ← Finset.sum_fiberwise Finset.univ grp]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have key : ∀ (C : T → Prop) [DecidablePred C], (∀ c, C c → k ≤ grp c) →
      ‖⁅⁅∑ a with grp a = k, f a, ∑ a with k < grp a, f a⁆, ∑ a with C a, f a⁆‖ ≤
        ∑ a with grp a = k, ∑ b with k < grp b ∧ r a b, ∑ c with C c ∧ (r a c ∨ r b c),
          ν a b c := by
    intro C _ hC
    refine (norm_lie_lie_sum_le f r hc _ _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    rw [Finset.filter_filter]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    rw [Finset.filter_filter]
    refine Finset.sum_le_sum fun c hc' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
    exact hν a b c (ha ▸ hb.1) (ha ▸ hC c hc'.1) hb.2 hc'.2
  refine (add_le_add (key (k < grp ·) fun _ h ↦ h.le)
    (div_le_div_of_nonneg_right (key (grp · = k) fun _ h ↦ h.ge) zero_le_two)).trans_eq ?_
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [nestedCommutatorSumAt, (Finset.mem_filter.mp ha).2, Finset.sum_div,
    ← Finset.sum_add_distrib]

end Local

end ProductFormula
