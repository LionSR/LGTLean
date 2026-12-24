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

**Polynomial dependence on time.** The factor `e^{8gc|t|}` bounds the growth of the commutators of
the terms with the observable. It is replaced by the volume of the light cone of `O` if the error of
every step is computed on the exactly evolved observable:
`ProductFormula.norm_conj_productFormula_pow_sub_le_of_evolved`, and with a Lieb–Robinson bound
`ProductFormula.norm_heisenberg_onSite_productFormula_pow_sub_le_of_weight`. The versions for
potentials on a net of local algebras, which need no lower bound on `N`, and the bounds of the
volume are in `LGTLean.Net.ProductFormula.LightConeObservable`.

**Comparison with the source.** The source treats interactions on `ℤ^d` that decay as a power
`1/x^α` of the distance, `α > 2d`, and compares the exact evolution with that of the part `H_lc` of
the Hamiltonian in a light cone, which is defined by a product formula over shells
(`prop:pf-local-obs`). Its error does not depend on the volume and is polynomial in `t`, with
constants that are not computed, but the light cone has radius proportional to the number `r` of
steps, so that, with the best width of the shells, the bound tends to zero as `r → ∞` only for
`p > (α - d)(d - 1)/(α - 2d)`. Here the formula itself is compared with the exact evolution, on any
set of sites and for any parts; the error tends to zero as `N^{-p}` for every `p`, with explicit
constants. It is polynomial in `t` for finite range and exponential decay. For power laws it holds
for every `α > d`, but the bound is exponential in `t`; in this case the source's bound is better at
long times. The proposition itself is in `LGTLean.Net.ProductFormula.LightConeHamiltonian`
(`docs/paper-gaps/cstwz19_local_observables.tex`).

These statements mention no gauge theory and belong in QICLean.

Source: Childs, Su, Tran, Wiebe and Zhu, "A Theory of Trotter Error", arXiv:1912.08854,
`local-observable.tex`, and `app.tex`, lines 198–317.

## Main results

* `ProductFormula.norm_conj_productFormula_pow_sub_le` — the error of the conjugation by `N` steps.
* `ProductFormula.norm_heisenberg_productFormula_pow_sub_le` — the error of a local observable for
  self-adjoint terms in a C*-algebra.
* `ProductFormula.norm_heisenberg_suzuki_pow_sub_le` — the same for Suzuki's formulas.
* `ProductFormula.norm_conj_productFormula_pow_sub_le_of_step`,
  `ProductFormula.norm_conj_productFormula_pow_sub_le_of_evolved` — the error in terms of the
  exactly evolved observables.
* `ProductFormula.norm_heisenberg_onSite_productFormula_pow_sub_le_of_weight` — the error in terms
  of the light cone, with on-site terms of any size.
-/

open NormedSpace Set Finset ManyBody
open scoped Nat

namespace ProductFormula

/-! ### The error of several steps -/

section Steps

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {κ : Type*}

/-- **The error of `N` steps in terms of the exactly evolved observables.** Let the exponentials of
the real multiples of the `A_k` be contractions, let `𝒮` be the product formula of any list, and
let `B_m = e^{mτH} B e^{-mτH}`. If the error of one step on `B_m` is at most `ε`,
`‖𝒮(τ) B_m 𝒮(τ)^{-1} - e^{τH} B_m e^{-τH}‖ ≤ ε` for `m < N`, then the error of `N` steps on `B` is
at most `N ε`. The other order of the telescoping sum, with the observables evolved by the product
formula, would need the locality of these. -/
theorem norm_conj_productFormula_pow_sub_le_of_step {A : κ → 𝔸}
    (hA : ∀ k, ExpGrowth (A k) 0) {l : List (ℝ × κ)} (H B : 𝔸) {τ ε : ℝ} (N : ℕ)
    (hε : ∀ m < N, ‖productFormula A l τ * (exp ((m * τ) • H) * B * exp ((-(m * τ)) • H)) *
        productFormula A l.reverse (-τ) -
      exp (τ • H) * (exp ((m * τ) • H) * B * exp ((-(m * τ)) • H)) * exp ((-τ) • H)‖ ≤ ε) :
    ‖productFormula A l τ ^ N * B * productFormula A l.reverse (-τ) ^ N -
        exp ((N * τ) • H) * B * exp ((-(N * τ)) • H)‖ ≤ N * ε := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  -- the conjugation by one step does not increase the norm
  have hS : ∀ X, ‖productFormula A l τ * X * productFormula A l.reverse (-τ)‖ ≤ ‖X‖ := fun X ↦ by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
    · rw [show l = [] from List.eq_nil_iff_forall_not_mem.2 fun x _ ↦ hκ.elim x.2]
      simp [productFormula]
    · have h1 : ∀ (l : List (ℝ × κ)) (τ : ℝ), ‖productFormula A l τ‖ ≤ 1 := fun l τ ↦ by
        have h2 := norm_expProd_le (hA k₀).norm_one_le (expGrowth_exponents hA l) τ
        simp only [mul_zero, List.map_const', List.sum_replicate, smul_zero, Real.exp_zero] at h2
        exact h2
      calc _ ≤ 1 * ‖X‖ * 1 := norm_mul₃_le.trans (by
            have := h1 l τ
            have := h1 l.reverse (-τ)
            gcongr)
        _ = _ := by ring
  induction N with
  | zero => simp
  | succ N ih =>
    set S := productFormula A l τ with hSdef
    set S' := productFormula A l.reverse (-τ) with hS'def
    set E := exp ((N * τ) • H) * B * exp ((-(N * τ)) • H) with hE
    have h1 : exp (((N + 1 : ℕ) * τ) • H) * B * exp ((-((N + 1 : ℕ) * τ)) • H) =
        exp (τ • H) * E * exp ((-τ) • H) := by
      have h2 : ∀ u v : ℝ, exp ((u + v) • H) = exp (u • H) * exp (v • H) := fun u v ↦ by
        rw [add_smul, exp_add_of_commute (((Commute.refl H).smul_left u).smul_right v)]
      rw [show ((N + 1 : ℕ) * τ) = τ + N * τ by push_cast; ring, h2,
        show -(τ + N * τ) = -(N * τ) + -τ by ring, h2, hE]
      simp only [mul_assoc]
    have h3 : S ^ (N + 1) * B * S' ^ (N + 1) - exp (τ • H) * E * exp ((-τ) • H) =
        S * (S ^ N * B * S' ^ N - E) * S' + (S * E * S' - exp (τ • H) * E * exp ((-τ) • H)) := by
      rw [pow_succ', pow_succ]
      noncomm_ring
    rw [h1, h3]
    have h4 := ih fun m hm ↦ hε m (hm.trans (Nat.lt_succ_self N))
    have h5 := hε N (Nat.lt_succ_self N)
    refine (norm_add_le _ _).trans ((add_le_add ((hS _).trans h4) h5).trans_eq ?_)
    push_cast
    ring

/-- **The error of a product formula on one observable, by the commutators with the evolved
observables.** The hypotheses are those of
`ProductFormula.norm_conj_productFormula_pow_sub_le_of_testElements`: terms `h_a` and commuting
on-site terms `D_i` of any size, grouped into parts, with sets `P_a` of test elements. If
`∑_a sup_{C ∈ P_a} ‖[C, e^{sH} B e^{-sH}]‖ ≤ W` at the times `s = m t / N`, `m < N`, then
`N ≥ 8 g γ |t|` steps satisfy

`‖𝒮(t/N)^N B 𝒮(t/N)^{-N} - e^{tH} B e^{-tH}‖ ≤ e γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p W`.

The exponential of `|t|` in the bound with the commutators of `B` itself is replaced by `W`, which
is proportional to the volume of the light cone of `B`. -/
theorem norm_conj_productFormula_pow_sub_le_of_evolved {T I : Type*} [Fintype T] [Fintype I]
    [Finite κ] [DecidableEq κ] {h : T → 𝔸} {D : I → 𝔸} {grp : T → κ} {grpD : I → κ}
    {r : T → T → Prop} [DecidableRel r] {P : T → Set 𝔸} {c : T → ℝ}
    (hPc : ∀ a, ∀ C ∈ P a, ‖C‖ ≤ c a) (hP : ∀ a, h a ∈ P a)
    (hPD : ∀ a, ∀ C ∈ P a, ∀ (k : κ) (u : ℝ),
      exp (u • ∑ i with grpD i = k, D i) * C * exp ((-u) • ∑ i with grpD i = k, D i) ∈ P a)
    (hPh : ∀ a, ∀ C ∈ P a, ∀ b, ¬r a b → Commute C (h b))
    (hA : ∀ k, ExpGrowth (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) 0) {g δ : ℝ}
    {d : T → I → ℝ} (hd : ∀ a i, 0 ≤ d a i) (hδ : ∀ a, ∑ i, d a i ≤ δ)
    (hDD : ∀ i j, Commute (D i) (D j))
    (hPw : ∀ a w, ∃ C ∈ P a, adWord D w (h a) = (w.map (d a)).prod • C)
    (hg : ∀ a, ∑ b with r a b, c b ≤ g) (hr : ∀ a b, r a b → r b a) (hg0 : 0 ≤ g) (hδ0 : 0 ≤ δ)
    {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) l)
      (∑ i, D i + ∑ a, h a) p) {t : ℝ} {N : ℕ} (hN0 : 0 < N)
    (hN : 8 * g * γ * |t| ≤ N) {B : 𝔸} {W : ℝ}
    (hW : ∀ m < N, ∑ a, commutatorSup (P a) (exp ((m * (t / N)) • (∑ i, D i + ∑ a, h a)) * B *
      exp ((-(m * (t / N))) • (∑ i, D i + ∑ a, h a))) ≤ W) :
    ‖productFormula (fun k ↦ ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) l (t / N) ^ N *
          B * productFormula (fun k ↦ ∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) l.reverse
            (-(t / N)) ^ N -
        exp (t • (∑ i, D i + ∑ a, h a)) * B * exp ((-t) • (∑ i, D i + ∑ a, h a))‖ ≤
      Real.exp 1 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) * W := by
  have := Fintype.ofFinite κ
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have htot : ∑ k, (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) = ∑ i, D i + ∑ a, h a := by
    rw [sum_add_distrib, sum_fiberwise, sum_fiberwise]
  have hτ : 8 * g * γ * |t / N| ≤ 1 := by
    rw [abs_div, Nat.abs_cast, ← mul_div_assoc]
    exact (div_le_one hN').mpr hN
  have h1 := norm_conj_productFormula_pow_sub_le_of_step hA (l := l) (∑ i, D i + ∑ a, h a) B
    (τ := t / N) N fun m hm ↦ by
      have h2 := norm_conj_productFormula_pow_sub_le_of_testElements hPc hP hPD hPh hA hd hδ hDD hPw
        hg hr hγ hl hp (by rwa [htot]) (t := t / N) (N := 1) one_pos (by simpa using hτ)
        (exp ((m * (t / N)) • (∑ i, D i + ∑ a, h a)) * B *
          exp ((-(m * (t / N))) • (∑ i, D i + ∑ a, h a)))
      simp only [Nat.cast_one, div_one, pow_one, one_pow, htot] at h2
      exact h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hτ)
        (by positivity)) (hW m hm) (sum_nonneg fun a _ ↦ commutatorSup_nonneg _ _)
          (by positivity))
  rw [mul_div_cancel₀ t hN'.ne'] at h1
  refine h1.trans_eq ?_
  rw [abs_div, Nat.abs_cast, div_pow, pow_succ (N : ℝ)]
  field_simp

end Steps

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

/-- **The error of a product formula on a local observable is polynomial in the time, with on-site
terms of any size.** The hypotheses on the terms are those of
`ProductFormula.norm_heisenberg_onSite_productFormula_pow_sub_le`, for self-adjoint `h_a` and
`D_i`: `h_a` and `h_b` commute unless `r a b`, the `D_i` commute with each other, `D_i` commutes
with `h_a` unless `m a i`, and if `m a i` then with every `h_b` unrelated to `a`;
`‖[D_{i_1}, … [D_{i_n}, h_a]]‖ ≤ c_a ∏_j d_{a,i_j}`, `∑_i d_{a,i} ≤ δ`, `∑_{b : r a b} c_b ≤ g`; and
`O` commutes with `h_a` and the `D_i`, `m a i`, for `a ∉ s`. Let `ω_a ≥ 0` be weights with
`∑_{b : r a b} c_b ω_b ≤ J ω_a` and `ω_a ≥ 1` for `a ∈ s`. Then `N ≥ 8 g γ |t|` steps satisfy

`‖𝒮(t/N)^{N*} O 𝒮(t/N)^N - e^{itH} O e^{-itH}‖ ≤
  2 e γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p ‖O‖ ∑_a c_a min(1, e^{2J|t|} ω_a)`.

The last sum is the strength of the terms in the light cone of `O`. Neither the number of terms or
of parts nor the norms of the `D_i` enter, not even in the velocity. The propagation is
`ManyBody.commutatorSup_evolution_le_mul_exp`. -/
theorem norm_heisenberg_onSite_productFormula_pow_sub_le_of_weight {I : Type*} [Fintype I]
    {D : I → 𝔸} {grpD : I → κ} {m : T → I → Prop} (hh : ∀ a, IsSelfAdjoint (h a))
    (hDs : ∀ i, IsSelfAdjoint (D i)) (hDD : ∀ i j, Commute (D i) (D j))
    (hc : ∀ a b, ¬r a b → Commute (h a) (h b)) (hr : ∀ a b, r a b → r b a)
    (hm : ∀ a i, ¬m a i → Commute (h a) (D i))
    (hrm : ∀ a b, ¬r a b → ∀ i, m a i → Commute (D i) (h b)) {c : T → ℝ} {d : T → I → ℝ}
    (hd : ∀ a i, 0 ≤ d a i) (hb : ∀ a w, ‖adWord D w (h a)‖ ≤ c a * (w.map (d a)).prod)
    {g δ : ℝ} (hg : ∀ a, ∑ b with r a b, c b ≤ g) (hδ : ∀ a, ∑ i, d a i ≤ δ)
    {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) •
        (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l)
      ((-Complex.I) • (∑ i, D i + ∑ a, h a)) p) {t : ℝ} {N : ℕ} (hN0 : 0 < N)
    (hN : 8 * g * γ * |t| ≤ N) {O : 𝔸} {s : Set T} (hO : ∀ a ∉ s, Commute (h a) O)
    (hDO : ∀ a ∉ s, ∀ i, m a i → Commute (D i) O) {ω : T → ℝ} (hω : ∀ a, 0 ≤ ω a) {J : ℝ}
    (hJ : ∀ a, ∑ b with r a b, c b * ω b ≤ J * ω a) (hs : ∀ a ∈ s, 1 ≤ ω a) :
    ‖star (productFormula (fun k ↦ (-Complex.I) •
            (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l (t / N) ^ N) * O *
          productFormula (fun k ↦ (-Complex.I) •
            (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l (t / N) ^ N -
        exp ((Complex.I * t) • (∑ i, D i + ∑ a, h a)) * O *
          exp ((-Complex.I * t) • (∑ i, D i + ∑ a, h a))‖ ≤
      2 * Real.exp 1 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
        (‖O‖ * ∑ a, c a * min 1 (Real.exp (2 * J * |t|) * ω a)) := by
  classical
  have hhk : ∀ k, IsSelfAdjoint (∑ a with grp a = k, h a) := fun k ↦
    isSelfAdjoint_sum _ fun a _ ↦ hh a
  have hDk : ∀ k, IsSelfAdjoint (∑ i with grpD i = k, D i) := fun k ↦
    isSelfAdjoint_sum _ fun i _ ↦ hDs i
  have hnI : ‖-Complex.I‖ = 1 := by simp
  have hc0 : ∀ a, 0 ≤ c a := fun a ↦ by simpa using (norm_nonneg _).trans (hb a [])
  -- the test elements: what commutes with the term `a` and the on-site terms that it changes
  -- commutes with them
  set K : T → Set 𝔸 := fun a ↦ {C | Commute (h a) C ∧ ∀ i, m a i → Commute (D i) C} with hK
  set P : T → Set 𝔸 := fun a ↦ {B | ‖B‖ ≤ c a ∧ ∀ C ∈ K a, Commute B C} with hPdef
  have hKh : ∀ a b, ¬r a b → h b ∈ K a := fun a b hab ↦ ⟨hc a b hab, hrm a b hab⟩
  have hKD : ∀ a i, ¬m a i → D i ∈ K a := fun a i hi ↦ ⟨hm a i hi, fun j _ ↦ hDD j i⟩
  have hPh : ∀ a, h a ∈ P a := fun a ↦ ⟨by simpa using hb a [], fun C hC ↦ hC.1⟩
  have hPs : ∀ a (z : ℂ), ‖z‖ = 1 → ∀ B ∈ P a, z • B ∈ P a := fun a z hz B hB ↦
    ⟨by rw [norm_smul, hz, one_mul]; exact hB.1, fun C hC ↦ (hB.2 C hC).smul_left z⟩
  have hword : ∀ a (w : List I), 0 ≤ (w.map (d a)).prod := fun a w ↦
    List.prod_nonneg fun x hx ↦ by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hd a i
  have hPw : ∀ a (w : List I), ∃ B ∈ P a, adWord D w (h a) = (w.map (d a)).prod • B := by
    intro a w
    have h0 : (0 : 𝔸) ∈ P a := ⟨by simpa using hc0 a, fun C _ ↦ .zero_left C⟩
    by_cases hw : adWord D w (h a) = 0 ∨ (w.map (d a)).prod = 0
    · refine ⟨0, h0, ?_⟩
      rcases hw with hw | hw
      · rw [hw, smul_zero]
      · have h1 := hb a w
        rw [hw, mul_zero] at h1
        rw [smul_zero, norm_le_zero_iff.1 h1]
    push Not at hw
    have hpos := (hword a w).lt_of_ne (Ne.symm hw.2)
    -- every letter changes the term
    have hwm : ∀ i ∈ w, m a i := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi, hai⟩ := hcon
      refine hw.1 ?_
      clear hw hpos
      induction w with
      | nil => exact absurd hi List.not_mem_nil
      | cons j w ih =>
        rw [adWord_cons]
        rcases List.mem_cons.1 hi with rfl | hi
        · exact (commute_adWord (hm a i hai).symm fun j _ ↦ hDD i j).lie_eq
        · rw [ih hi, Ring.lie_def, mul_zero, zero_mul, sub_zero]
    refine ⟨(w.map (d a)).prod⁻¹ • adWord D w (h a), ⟨?_, fun C hC ↦
      ((commute_adWord hC.1.symm fun i hi ↦ (hC.2 i (hwm i hi)).symm).symm).smul_left _⟩, by
        rw [smul_smul, mul_inv_cancel₀ hw.2, one_smul]⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_comm]
    exact hb a w
  -- the parts with the factor `-i`
  have hpart : ∀ k, (-Complex.I) • (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a) =
      ∑ i with grpD i = k, (-Complex.I) • D i + ∑ a with grp a = k, (-Complex.I) • h a :=
    fun k ↦ by rw [smul_add, smul_sum, smul_sum]
  have htot : ∑ i, (-Complex.I) • D i + ∑ a, (-Complex.I) • h a =
      (-Complex.I) • (∑ i, D i + ∑ a, h a) := by rw [smul_add, smul_sum, smul_sum]
  have hrev := IsOrder.reverse hS
  rw [← exponents_reverse, ← htot] at hrev
  simp only [hpart] at hrev
  -- the constants are nonnegative, unless there are no terms
  wlog hgδ : 0 ≤ g ∧ 0 ≤ δ generalizing g δ
  · rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
    · refine (this (g := 0) (δ := 0) (fun a ↦ hT.elim a) (fun a ↦ hT.elim a) (by simp)
        ⟨le_rfl, le_rfl⟩).trans_eq ?_
      simp
    · exact absurd ⟨(sum_nonneg fun b _ ↦ hc0 b).trans (hg a₀),
        (sum_nonneg fun i _ ↦ hd a₀ i).trans (hδ a₀)⟩ hgδ
  obtain ⟨hg0, hδ0⟩ := hgδ
  have h1 := norm_conj_productFormula_pow_sub_le_of_evolved (h := fun a ↦ (-Complex.I) • h a)
    (D := fun i ↦ (-Complex.I) • D i) (grp := grp) (grpD := grpD) (r := r) (P := P) (c := c)
    (t := -t) (N := N) (l := l.reverse) (p := p) (g := g) (δ := δ) (γ := γ) (d := d) (B := O)
    (W := 2 * (‖O‖ * ∑ a, c a * min 1 (Real.exp (2 * J * |t|) * ω a)))
    (fun a B hB ↦ hB.1) (fun a ↦ hPs a _ hnI _ (hPh a)) (fun a B hB k u ↦ ?_)
    (fun a B hB b hab ↦ (hB.2 _ (hKh a b hab)).smul_right _)
    (fun k ↦ by rw [← hpart]; exact expGrowth_neg_I_smul ((hDk k).add (hhk k))) hd hδ
    (fun i j ↦ ((hDD i j).smul_left _).smul_right _) (fun a w ↦ ?_) hg hr hg0 hδ0 hγ
    (fun k ↦ by rw [weight_reverse]; exact hl k) hp hrev hN0 (by rwa [abs_neg]) fun n hn ↦ ?_
  · have h2 := star_productFormula_neg_I_smul (fun k ↦ (hDk k).add (hhk k)) l (t / N)
    simp only [← hpart] at h1
    rw [List.reverse_reverse, neg_div, neg_neg, ← h2, ← star_pow, abs_neg, neg_neg, htot] at h1
    have h3 : ∀ u : ℝ, u • (-Complex.I) • (∑ i, D i + ∑ a, h a) =
        (-Complex.I * u) • (∑ i, D i + ∑ a, h a) := fun u ↦ by
      rw [← Complex.coe_smul, smul_smul, mul_comm]
    rw [h3, h3] at h1
    refine le_trans (le_of_eq ?_) (h1.trans_eq (by ring))
    push_cast
    simp only [neg_mul, mul_neg, neg_neg]
  · -- the test elements are invariant under the on-site evolution
    set X := ∑ i with grpD i = k, (-Complex.I) • D i with hX
    set Z := ∑ i with grpD i = k ∧ m a i, (-Complex.I) • D i with hZ
    have hXZ : X - Z = ∑ i with grpD i = k ∧ ¬m a i, (-Complex.I) • D i := by
      rw [sub_eq_iff_eq_add', hX, hZ, ← filter_filter, ← filter_filter,
        sum_filter_add_sum_filter_not]
    have h2 := exp_conj_eq_of_commute (X := X) (Z := Z) (B := B)
      (Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
        ((hDD i j).smul_right _).smul_left _) (by
        rw [hXZ]
        exact Commute.sum_right _ _ _ fun i hi ↦
          (hB.2 _ (hKD a i (mem_filter.1 hi).2.2)).smul_right _) u
    have hXg : ExpGrowth X 0 := by
      rw [hX, ← smul_sum]; exact expGrowth_neg_I_smul (hDk k)
    refine ⟨(norm_exp_conj_le hXg B u).trans hB.1, fun C hC ↦ ?_⟩
    rw [h2]
    exact commute_exp_conj (Commute.sum_left _ _ _ fun i hi ↦
      (hC.2 i (mem_filter.1 hi).2.2).smul_left _) (hB.2 C hC) u
  · obtain ⟨B, hB, h2⟩ := hPw a w
    refine ⟨(-Complex.I) ^ (w.length + 1) • B, hPs a _ (by rw [norm_pow, hnI, one_pow]) B hB, ?_⟩
    rw [adWord_smul_smul, h2, smul_comm]
  · -- the light cone
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
    set X₀ := ∑ i, (-Complex.I) • D i with hX₀
    set Y : T → 𝔸 := fun a ↦ ∑ i with m a i, (-Complex.I) • D i with hY
    have hYC : ∀ a C, (∀ i, m a i → Commute (D i) C) → Commute (Y a) C := fun a C hC ↦
      Commute.sum_left _ _ _ fun i hi ↦ (hC i (mem_filter.1 hi).2).smul_left _
    have hsub : ∀ a, P a ⊆ localElements X₀ Y (fun b ↦ (-Complex.I) • h b) c r s O a := by
      intro a B hB
      refine ⟨hB.1, ?_, fun b hab ↦ (hB.2 _ (hKh a b hab)).smul_right _, fun ha ↦
        hB.2 O ⟨hO a ha, hDO a ha⟩⟩
      rw [hX₀, hY, ← sum_filter_add_sum_filter_not univ (m a), add_sub_cancel_left]
      exact Commute.sum_right _ _ _ fun i hi ↦
        (hB.2 _ (hKD a i (mem_filter.1 hi).2)).smul_right _
    have hLR := commutatorSup_evolution_le_mul_exp (X₀ := X₀) (Y := Y)
      (T := fun b ↦ (-Complex.I) • h b) (c := c) (rel := r) (s := s) (O := O)
      (by rw [hX₀, ← smul_sum]; exact expGrowth_neg_I_smul (isSelfAdjoint_sum _ fun i _ ↦ hDs i))
      (fun b ↦ expGrowth_neg_I_smul (hh b))
      (fun a ↦ hYC a _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ (hDD i j).smul_right _)
      (fun a b hab ↦ hYC a _ fun i hi ↦ (hrm a b hab i hi).smul_right _)
      (fun a ha ↦ hYC a _ (hDO a ha)) (fun a ↦ hsub a (hPs a _ hnI _ (hPh a))) hω hJ hs
      (n * (t / N))
    have h2 : (n : ℝ) * (-t / N) = -(n * (t / N)) := by ring
    have h3 : |(n : ℝ) * (t / N)| ≤ |t| := by
      rw [abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast, mul_div_assoc', div_le_iff₀ hN', mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.le) (abs_nonneg t)
    rw [h2, neg_neg, mul_sum, mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    set z := exp ((-(n * (t / N))) • (X₀ + ∑ b, (-Complex.I) • h b)) * O *
      exp ((n * (t / N)) • (X₀ + ∑ b, (-Complex.I) • h b)) with hz
    have hc' : ∀ B ∈ localElements X₀ Y (fun b ↦ (-Complex.I) • h b) c r s O a, ‖B‖ ≤ c a :=
      fun B hB ↦ hB.1
    have h4 : commutatorSup (P a) z ≤ commutatorSup
        (localElements X₀ Y (fun b ↦ (-Complex.I) • h b) c r s O a) z :=
      commutatorSup_le (commutatorSup_nonneg _ _) fun B hB ↦
        norm_lie_le_commutatorSup hc' (hsub a hB) z
    have hzn : ‖z‖ ≤ ‖O‖ := by
      have h5 := norm_exp_conj_le (X := X₀ + ∑ b, (-Complex.I) • h b) (by
        rw [hX₀, htot]
        exact expGrowth_neg_I_smul ((isSelfAdjoint_sum _ fun i _ ↦ hDs i).add
          (isSelfAdjoint_sum _ fun a _ ↦ hh a))) O (-(n * (t / N)))
      rwa [neg_neg] at h5
    have h6 : 2 * (‖O‖ * (c a * min 1 (Real.exp (2 * J * |t|) * ω a))) =
        min (2 * c a * ‖O‖) (Real.exp (2 * J * |t|) * (2 * c a * ‖O‖ * ω a)) := by
      have h7 : 0 ≤ 2 * c a * ‖O‖ := mul_nonneg (mul_nonneg zero_le_two (hc0 a)) (norm_nonneg O)
      rw [show 2 * (‖O‖ * (c a * min 1 (Real.exp (2 * J * |t|) * ω a))) =
        2 * c a * ‖O‖ * min 1 (Real.exp (2 * J * |t|) * ω a) by ring, mul_min_of_nonneg _ _ h7]
      ring_nf
    rw [h6]
    refine h4.trans (le_min ((commutatorSup_le_two_mul (hc0 a) hc' z).trans ?_)
      ((hLR a).trans ?_))
    · have := hc0 a
      gcongr
    · rcases (hω a).eq_or_lt with h8 | h8
      · simp [← h8]
      have h9 := hc0 a
      have hJ0 : 0 ≤ J := nonneg_of_mul_nonneg_left
        ((sum_nonneg fun b _ ↦ mul_nonneg (hc0 b) (hω b)).trans (hJ a)) h8
      gcongr

end SelfAdjoint

end ProductFormula
