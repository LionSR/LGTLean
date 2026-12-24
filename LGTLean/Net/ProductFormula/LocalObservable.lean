/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.OnSiteObservable

/-!
# Trotter error of a local observable

The error of a product formula in the operator norm is proportional to the number of terms of the
Hamiltonian. The error of the time evolution of one observable `O` in the Heisenberg picture is not:
only the terms near `O` matter. This file proves such a bound for any finite family of local terms
`h_a`, `a ∈ T`, that is `h_a` and `h_b` commute unless `r a b`, for a symmetric relation `r` with
`∑_{b : r a b} ‖h_b‖ ≤ g` for every `a`. For a product formula `𝒮` of order `p ≥ 1` for the parts
`A_k = ∑_{grp a = k} h_a`, with contractive exponentials, `∑_{j : k_j = k} |a_j| ≤ c`, and
`N ≥ 8 g c |t|`,

`‖𝒮(t/N)^N O 𝒮(t/N)^{-N} - e^{tH} O e^{-tH}‖ ≤
  c p! (2gc)^p |t|^{p+1}/N^p e^{8gc|t|} ∑_a ‖[h_a, O]‖`,

and `∑_a ‖[h_a, O]‖ ≤ 2 ‖O‖ ∑_{a ∈ s} ‖h_a‖` if `O` commutes with every `h_a`, `a ∉ s`. Neither the
number of terms nor the number of parts appears, and the index set and the relation are arbitrary.

This is the case without on-site terms of `LGTLean.Net.ProductFormula.OnSiteObservable`, where the
proof is explained.

**Comparison with the source.** The source treats interactions on `ℤ^d` that decay as a power
`1/x^α` of the distance, `α > 2d`, and compares `𝒮` with the evolution of the part `H_lc` of the
Hamiltonian in the light cone of the observable (`prop:pf-local-obs`), using a Lieb–Robinson bound
as an input. Its error does not depend on the volume and is polynomial in `t`, but the light cone
has radius proportional to the number `r` of steps, so that, with the best width of the shells, the
bound tends to zero as `r → ∞` only for `p > (α - d)(d - 1)/(α - 2d)`. The bound here has no light
cone: it tends to zero as `N^{-p}` in any dimension, holds for any terms of finite strength `g` (a
power law with `α > d`), and has explicit constants; its dependence on time is exponential,
`e^{8gc|t|}`. The two are not comparable, and the source's proposition is not formalized as stated
(`docs/paper-gaps/cstwz19_local_observables.tex`).

These statements mention no gauge theory and belong in QICLean.

Source: Childs, Su, Tran, Wiebe and Zhu, "A Theory of Trotter Error", arXiv:1912.08854,
`local-observable.tex`, and `app.tex`, lines 199–310.

## Main results

* `ProductFormula.norm_conj_productFormula_pow_sub_le` — the error of the conjugation by `N` steps.
* `ProductFormula.norm_heisenberg_productFormula_pow_sub_le` — the error of a local observable for
  self-adjoint terms in a C*-algebra.
* `ProductFormula.norm_heisenberg_suzuki_pow_sub_le` — the same for Suzuki's formulas.
-/

open NormedSpace Set Finset ManyBody
open scoped Nat

namespace ProductFormula

/-! ### The error of a local observable -/

section Observable

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {T κ : Type*}
  [Fintype T] [DecidableEq κ] {h : T → 𝔸} {grp : T → κ} {r : T → T → Prop} [DecidableRel r]
  (hc : ∀ a b, ¬r a b → Commute (h a) (h b)) (hA : ∀ k, ExpGrowth (∑ a with grp a = k, h a) 0)
  {g : ℝ} (hg : ∀ a, ∑ b with r a b, ‖h b‖ ≤ g) (hr : ∀ a b, r a b → r b a)
  {l : List (ℝ × κ)} {c : ℝ} (hc0 : 0 ≤ c) (hl : ∀ k, weight l k ≤ c)
include hc hA hg hr hc0 hl

/-- **The error of a product formula on one observable, for a sum of local terms.** Let `h_a`,
`a ∈ T`, be finitely many elements of a complete normed algebra such that `h_a` and `h_b` commute
unless `r a b`, for a symmetric relation `r` with `∑_{b : r a b} ‖h_b‖ ≤ g` for every `a`, and let
the terms be grouped into parts `A_k = ∑_{grp a = k} h_a` such that every `e^{uA_k}`, `u` real, is a
contraction. Let the product formula `𝒮` of the list `l` have order `p ≥ 1` for `H = ∑_a h_a`, with
`∑_{j : k_j = k} |a_j| ≤ c` for every `k`. Then `N ≥ 8 g c |t|` steps satisfy, for every element
`B`,

`‖𝒮(t/N)^N B 𝒮(t/N)^{-N} - e^{tH} B e^{-tH}‖ ≤
  c p! (2gc)^p |t|^{p+1}/N^p e^{8gc|t|} ∑_a ‖[h_a, B]‖`,

where the inverse of `𝒮(t/N)` is the formula of the reversed list at `-t/N`. The right side does not
involve the number of terms: only the terms that do not commute with `B` contribute. -/
theorem norm_conj_productFormula_pow_sub_le [Finite κ] {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ a with grp a = k, h a) l) (∑ a, h a) p) {t : ℝ}
    {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * c * |t| ≤ N) (B : 𝔸) :
    ‖productFormula (fun k ↦ ∑ a with grp a = k, h a) l (t / N) ^ N * B *
          productFormula (fun k ↦ ∑ a with grp a = k, h a) l.reverse (-(t / N)) ^ N -
        exp (t • ∑ a, h a) * B * exp ((-t) • ∑ a, h a)‖ ≤
      c * p ! * (2 * g * c) ^ p * (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * g * c * |t|) *
        ∑ a, ‖⁅h a, B⁆‖ := by
  have := Fintype.ofFinite κ
  have hsum : ∑ k, ∑ a with grp a = k, h a = ∑ a, h a := sum_fiberwise univ grp h
  have h1 := norm_conj_productFormula_pow_sub_le_of_testElements (I := PEmpty.{1})
    (D := PEmpty.elim)
    (grpD := PEmpty.elim) (P := fun a ↦ {h a}) (c := fun a ↦ ‖h a‖) (d := fun _ ↦ PEmpty.elim)
    (δ := 0) (h := h) (grp := grp) (r := r) (l := l) (N := N) (t := t) (p := p)
    (fun a B hB ↦ by rw [mem_singleton_iff.1 hB]) (fun a ↦ mem_singleton _)
    (fun a B hB k u ↦ by simpa using hB)
    (fun a B hB b hab ↦ by rw [mem_singleton_iff.1 hB]; exact hc a b hab)
    (fun k ↦ by simpa using hA k) (fun _ i ↦ i.elim) (fun _ ↦ by simp) (fun i ↦ i.elim)
    (fun a w ↦ ⟨h a, mem_singleton _, by
      rcases w with - | ⟨i, w⟩
      · simp
      · exact i.elim⟩) hg hr hc0 hl hp (by simpa [hsum] using hS) hN0 hN B
  have h2 : ∀ a, commutatorSup {h a} B = ‖⁅h a, B⁆‖ := fun a ↦ ciSup_unique
  simpa [hsum, h2] using h1

end Observable

/-! ### Self-adjoint terms in a C*-algebra -/

section SelfAdjoint

variable {𝔸 : Type*} [CStarAlgebra 𝔸]

variable {T κ : Type*} [Fintype T] [Finite κ] [DecidableEq κ] {h : T → 𝔸} {grp : T → κ}
  {r : T → T → Prop} [DecidableRel r]

/-- **The error of a product formula in the Heisenberg picture, independent of the volume.** Let
`h_a`, `a ∈ T`, be finitely many elements of a C*-algebra such that `h_a` and `h_b` commute unless
`r a b`, for a symmetric relation `r` with `∑_{b : r a b} ‖h_b‖ ≤ g` for every `a`, and let the
parts `∑_{grp a = k} h_a` be self-adjoint. Let `𝒮` be a product formula of order `p ≥ 1` for these
parts of `H = ∑_a h_a`, with `∑_{j : k_j = k} |a_j| ≤ c` for every `k`, and let the observable `O`
commute with every `h_a`, `a ∉ s`. Then `N ≥ 8 g c |t|` steps satisfy

`‖𝒮(t/N)^{N*} O 𝒮(t/N)^N - e^{itH} O e^{-itH}‖ ≤
  2 c p! (2gc)^p |t|^{p+1}/N^p e^{8gc|t|} ‖O‖ ∑_{a ∈ s} ‖h_a‖`.

The number of terms does not appear. -/
theorem norm_heisenberg_productFormula_pow_sub_le
    (hh : ∀ k, IsSelfAdjoint (∑ a with grp a = k, h a))
    (hc : ∀ a b, ¬r a b → Commute (h a) (h b)) {g : ℝ} (hg : ∀ a, ∑ b with r a b, ‖h b‖ ≤ g)
    (hr : ∀ a b, r a b → r b a) {l : List (ℝ × κ)} {c : ℝ} (hc0 : 0 ≤ c)
    (hl : ∀ k, weight l k ≤ c) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l)
      ((-Complex.I) • ∑ a, h a) p) {t : ℝ} {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * c * |t| ≤ N)
    {O : 𝔸} {s : Finset T} (hO : ∀ a ∉ s, Commute (h a) O) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l (t / N) ^ N) * O *
          productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ a, h a) * O * exp ((-Complex.I * t) • ∑ a, h a)‖ ≤
      2 * c * p ! * (2 * g * c) ^ p * (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * g * c * |t|) *
        (‖O‖ * ∑ a ∈ s, ‖h a‖) := by
  have h1 := norm_heisenberg_onSite_productFormula_pow_sub_le (I := PEmpty.{1}) (D := PEmpty.elim)
    (grpD := PEmpty.elim) (m := fun _ _ ↦ False) (c := fun a ↦ ‖h a‖) (d := fun _ ↦ PEmpty.elim)
    (δ := 0) (h := h) (grp := grp) (r := r) (l := l) (N := N) (t := t) (p := p) (O := O) (s := s)
    hh (fun k ↦ by simp) (fun i ↦ i.elim) hc hr (fun _ i ↦ i.elim) (fun _ _ _ i ↦ i.elim)
    (fun _ i ↦ i.elim) (fun a w ↦ by
      rcases w with - | ⟨i, w⟩
      · simp
      · exact i.elim) hg (fun _ ↦ by simp) hc0 hl hp (by simpa using hS) hN0 hN hO
    (fun _ _ i ↦ i.elim)
  simpa using h1

/-- **Suzuki's formulas in the Heisenberg picture.** For local terms with self-adjoint parts as in
`norm_heisenberg_productFormula_pow_sub_le`, any order `order` of the parts, and `c = (7/3)^k`,
`N ≥ 8 g c |t|` steps of `𝒮_{2k+2}` have error at most
`2 c (2k+2)! (2gc)^{2k+2} |t|^{2k+3}/N^{2k+2} e^{8gc|t|} ‖O‖ ∑_{a ∈ s} ‖h_a‖` on an observable `O`
that commutes with every `h_a`, `a ∉ s`. -/
theorem norm_heisenberg_suzuki_pow_sub_le [Fintype κ]
    (hh : ∀ k, IsSelfAdjoint (∑ a with grp a = k, h a))
    (hc : ∀ a b, ¬r a b → Commute (h a) (h b)) {g : ℝ} (hg : ∀ a, ∑ b with r a b, ‖h b‖ ≤ g)
    (hr : ∀ a b, r a b → r b a) {order : List κ} (horder : order.Perm univ.toList) (k : ℕ)
    {t : ℝ} {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * (7 / 3) ^ k * |t| ≤ N)
    {O : 𝔸} {s : Finset T} (hO : ∀ a ∉ s, Commute (h a) O) :
    ‖star (productFormula (fun j ↦ (-Complex.I) • ∑ a with grp a = j, h a) (suzukiList order k)
          (t / N) ^ N) * O *
          productFormula (fun j ↦ (-Complex.I) • ∑ a with grp a = j, h a) (suzukiList order k)
            (t / N) ^ N -
        exp ((Complex.I * t) • ∑ a, h a) * O * exp ((-Complex.I * t) • ∑ a, h a)‖ ≤
      2 * (7 / 3) ^ k * (2 * k + 2)! * (2 * g * (7 / 3) ^ k) ^ (2 * k + 2) *
        (|t| ^ (2 * k + 3) / N ^ (2 * k + 2)) * Real.exp (8 * g * (7 / 3) ^ k * |t|) *
          (‖O‖ * ∑ a ∈ s, ‖h a‖) := by
  have hcount : ∀ j, order.count j = 1 := fun j ↦ by
    rw [horder.count_eq, List.count_eq_one_of_mem (nodup_toList _) (mem_toList.mpr (mem_univ j))]
  have hS := isOrder_suzukiList (fun j ↦ (-Complex.I) • ∑ a with grp a = j, h a) order k
  rw [gen_smul, gen_eq_sum _ horder, sum_fiberwise univ grp h] at hS
  exact norm_heisenberg_productFormula_pow_sub_le hh hc hg hr (by positivity) (fun j ↦ by
    simpa [hcount j] using weight_suzukiList_le order k j) (by omega) hS hN0 hN hO

end SelfAdjoint

end ProductFormula
