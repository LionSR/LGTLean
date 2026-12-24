/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutantPropagation
import LGTLean.Net.LightCone
import LGTLean.Net.ProductFormula.LocalObservable
import LGTLean.Net.ProductFormula.SizedTerms

/-!
# Trotter errors of a local observable and the volume of its light cone

The error of a product formula on an observable `O` in the Heisenberg picture is bounded in
`LGTLean.Net.ProductFormula.LocalObservable` by a constant that grows exponentially in time. Here
the constant is proportional to the volume of the light cone of `O`, so that for interactions of
finite range or with exponential decay the error is polynomial in time:

`‖𝒮(t/N)^{N*} O 𝒮(t/N)^N - e^{itH} O e^{-itH}‖ ≤ K_p ‖O‖ vol(O, t) |t|^{p+1} / N^p`

for a product formula `𝒮` of order `p ≥ 1` over any parts of `H`, with explicit constants that do
not depend on the finite region on which `H` is defined.

**The setting.** The sites are any type `V`, and every part of `H` is the sum `∑_{Y ⊆ Λ} Φ_k(Y)` of
a potential on a net of local algebras, for a finite region `Λ`. The potentials satisfy
`∑_{Y ∋ x} e^{η|Y|} ∑_k ‖Φ_k(Y)‖ ≤ M`, so that the regions `Y` need not have a bounded number of
sites. The propagation is measured by weights `ω(x) ≥ 0`, at least `1` on the region of `O`, with
`∑_{Y ∋ x, |Y| > 1} ∑_k ‖Φ_k(Y)‖ ∑_{y ∈ Y} ω(y) ≤ J ω(x)`; the volume is
`∑_{x ∈ Λ} min(1, e^{2J|t|(1 + ‖a‖₁/N)} ω(x))`, with `‖a‖₁` the sum of the absolute values of the
coefficients of `𝒮`. The number `N` of steps is arbitrary.

* On a graph, for regions that are connected, `ω` is the sum of `e^{-μ d(x, y)}` over the sites `y`
  of `O`. If the balls of radius `r` have at most `C (1 + r)^d` sites, the volume is at most
  `|S₀| C d! (1 - e^{-μ})^{-(d+1)} (2 + v|t|(1 + ‖a‖₁/N))^d`: the error is polynomial in time.
* For a kernel `F` with `∑_y F(x, y) F(y, z) ≤ C F(x, z)`, such as `(1 + d(x, y))^{-α}` in any
  metric space in which `∑_y (1 + d(x, y))^{-α}` is bounded, `ω` is the sum of `F(x, y)` over the
  sites `y` of `O`. This covers power laws: on `ℤ^d` for every `α > d`. The error has the same power
  of `N` and does not depend on `Λ`, but here the bound of the volume grows exponentially in time.

**The proof.** The error of `N` steps is a telescoping sum over the steps, in which the later steps
of the exact evolution are applied to `O` first
(`ProductFormula.norm_conj_productFormula_pow_sub_le_of_step`); one step is compared with the exact
evolution on the observable `e^{isH} O e^{-isH}`, where the order condition gives the integral of
nested commutators of `p + 1` terms along the path of the exponentials of the formula. A nested
commutator is bounded by the norms of the terms and the commutator of the observable on this path
with one of its terms, and this commutator is at most the distance of the observable to the
commutant of the algebra of the region of the term (`ManyBody.commutantDist_flow_le`), which is
small outside the light cone. Only the full exponentials of the formula and the light cone of the
full `H` occur, and no term of the formula is dropped.

**On-site terms of any size**, which would enter `M` with their norm, are treated for terms `h_a` of
bounded strength as in `LGTLean.Net.ProductFormula.OnSiteObservable`; the condition `N ≥ 8gγ|t|`
is needed there. The distance is then that in a graph on the terms.

**Comparison with the source.** See `LGTLean.Net.ProductFormula.LocalObservable`.

These statements mention no gauge theory and belong in QICLean.

*Sources.* Childs, Su, Tran, Wiebe and Zhu, "A Theory of Trotter Error", arXiv:1912.08854,
`local-observable.tex` and `app.tex`, lines 199–310, for the question. The class of kernels `F` is
that of Nachtergaele, Ogata and Sims, arXiv:math-ph/0603064. The bounds are not in these sources.

## Main results

* `ProductFormula.norm_conj_productFormula_pow_sub_le_of_size` — any normed algebra and any bound of
  the propagation.
* `ProductFormula.norm_heisenberg_productFormula_pow_sub_le_of_size` — self-adjoint terms with
  weights, for any family of sets of operators in place of the algebras of regions.
* `ProductFormula.norm_heisenberg_productFormula_pow_sub_le_of_potential` — potentials on a net.
* `ProductFormula.norm_heisenberg_productFormula_pow_sub_le_of_graph`,
  `ProductFormula.norm_heisenberg_suzuki_pow_sub_le_of_graph` — the polynomial light cone.
* `ProductFormula.norm_heisenberg_productFormula_pow_sub_le_of_kernel`,
  `ProductFormula.norm_heisenberg_productFormula_pow_sub_le_of_powerLaw` — power laws.
* `ProductFormula.norm_heisenberg_onSite_productFormula_pow_sub_le_of_graph`,
  `ProductFormula.norm_heisenberg_productFormula_pow_sub_le_of_termGraph` — terms on a graph, with
  and without on-site terms of any size.
-/

open NormedSpace Set Finset ManyBody
open LGT.PeriodicAverage (flow)
open scoped Nat

namespace ProductFormula

section Observable

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsBoundedSMul (E →L[ℝ] E) E :=
  .of_norm_smul_le fun T y ↦ T.le_opNorm y

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsScalarTower ℝ (E →L[ℝ] E) E :=
  ⟨fun _ _ _ ↦ rfl⟩

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

omit [NormedAlgebra ℝ 𝔸] in
/-- `‖[[X, Y], B]‖ ≤ 2 (‖[X, B]‖ ‖Y‖ + ‖X‖ ‖[Y, B]‖)`. -/
private theorem norm_lie_lie_le (X Y B : 𝔸) :
    ‖⁅⁅X, Y⁆, B⁆‖ ≤ 2 * (‖⁅X, B⁆‖ * ‖Y‖ + ‖X‖ * ‖⁅Y, B⁆‖) := by
  have h1 : ⁅⁅X, Y⁆, B⁆ = ⁅X, ⁅Y, B⁆⁆ - ⁅Y, ⁅X, B⁆⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h1]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_lie_le_two_mul X ⁅Y, B⁆)
    (norm_lie_le_two_mul Y ⁅X, B⁆)).trans_eq (by ring))

private theorem nestedNorm_adLinear {κ : Type*} [Fintype κ] (ν : Seminorm ℝ (𝔸 →L[ℝ] 𝔸))
    (A : κ → 𝔸) (c : κ → ℝ) (n : ℕ) (X : 𝔸) :
    nestedNorm ν (fun k ↦ adLinear 𝔸 (A k)) c n (adLinear 𝔸 X) =
      nestedNorm (ν.comp (adLinear 𝔸)) A c n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp only [nestedNorm, ← adLinear_lie, ih]

variable [CompleteSpace 𝔸]

/-- The points of the path of `B` under the conjugations by the exponentials of a product
formula. -/
private theorem onPath_mem {κ : Type*} {A : κ → 𝔸} {P : ℝ → 𝔸 → Prop}
    (hP : ∀ s z k u, P s z → P (s + |u|) (exp (u • A k) * z * exp ((-u) • A k)))
    (hPm : ∀ s s' z, s ≤ s' → P s z → P s' z) (t : ℝ) (l : List (ℝ × κ)) :
    ∀ {s : ℝ} {B z : 𝔸}, P s B →
      OnPath t (exponents (fun k ↦ adLinear 𝔸 (A k)) l) B z →
      P (s + |t| * (l.map fun x ↦ |x.1|).sum) z := by
  have hstep : ∀ (x : ℝ × κ) (t s : ℝ) (B : 𝔸), P s B →
      P (s + |t| * |x.1|) (exp (t • x.1 • adLinear 𝔸 (A x.2)) • B) := fun x t s B hB ↦ by
    have h1 := hP s B x.2 (t * x.1) hB
    rw [abs_mul] at h1
    rw [smul_smul]
    change P _ (exp ((t * x.1) • adLinear 𝔸 (A x.2)) B)
    rwa [exp_smul_adLinear_apply]
  have hsum : ∀ l : List (ℝ × κ), 0 ≤ (l.map fun x ↦ |x.1|).sum := fun l ↦
    List.sum_nonneg fun y hy ↦ by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact abs_nonneg _
  induction l with
  | nil =>
    intro s B z hB hz
    cases hz
    simpa using hB
  | cons x l ih =>
    intro s B z hB hz
    rw [exponents_cons] at hz
    rw [List.map_cons, List.sum_cons]
    cases hz with
    | @here _ _ _ u hu =>
      refine hPm _ _ _ ?_ (hstep x (t * u) s B hB)
      have h1 := hsum l
      rw [abs_mul, abs_of_nonneg hu.1]
      have h2 : |t| * u * |x.1| ≤ |t| * |x.1| :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg t) hu.2) (abs_nonneg _)
      have h3 := mul_nonneg (abs_nonneg t) h1
      linarith
    | later hz =>
      refine hPm _ _ _ (le_of_eq ?_) (ih (hstep x t s B hB) hz)
      ring

variable {T κ : Type*} [Fintype T] [DecidableEq κ] {h : T → 𝔸} {grp : T → κ} {r : T → T → Prop}
  [DecidableRel r] {n : T → ℝ} {η M : ℝ}

/-- **The error of one step on one observable, for terms of any size.** -/
private theorem norm_conj_step_sub_le_of_size [Finite κ]
    (hcomm : ∀ a b, ¬r a b → Commute (h a) (h b)) (hr : ∀ a b, r a b → r b a)
    (hn : ∀ a, 0 ≤ n a) (hM0 : 0 ≤ M) (hη : 0 < η)
    (hM : ∀ a, ∑ b with r a b, Real.exp (η * n b) * ‖h b‖ ≤ n a * M)
    (hA : ∀ k, ExpGrowth (∑ a with grp a = k, h a) 0) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ a with grp a = k, h a) l) (∑ a, h a) p)
    {P : ℝ → 𝔸 → Prop}
    (hP : ∀ s z k u, P s z → P (s + |u|)
      (exp (u • ∑ a with grp a = k, h a) * z * exp ((-u) • ∑ a with grp a = k, h a)))
    (hPm : ∀ s s' z, s ≤ s' → P s z → P s' z) {τ s : ℝ} {q : T → ℝ}
    (hq : ∀ z, P (s + |τ| * (l.map fun x ↦ |x.1|).sum) z → ∀ a, ‖⁅h a, z⁆‖ ≤ q a) {B : 𝔸}
    (hB : P s B) :
    ‖productFormula (fun k ↦ ∑ a with grp a = k, h a) l τ * B *
          productFormula (fun k ↦ ∑ a with grp a = k, h a) l.reverse (-τ) -
        exp (τ • ∑ a, h a) * B * exp ((-τ) • ∑ a, h a)‖ ≤
      γ ^ (p + 1) / (p + 1) * |τ| ^ (p + 1) *
        (p ! * (4 * M / η) ^ p * ∑ a, Real.exp (η * n a) * q a) := by
  have := Fintype.ofFinite κ
  set A : κ → 𝔸 := fun k ↦ ∑ a with grp a = k, h a with hAdef
  have hA' : ∀ k, ExpGrowth (A k) 0 := hA
  set L := exponents (fun k ↦ adLinear 𝔸 (A k)) l with hL
  have hLg : ∀ X ∈ L, ExpGrowth X 0 := by
    intro X hX
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hX
    simpa using (hA' x.2).adLinear.smul x.1
  set Z : Set 𝔸 := {z | ∃ u ∈ Icc (0 : ℝ) 1, OnPath (τ * u) L B z} with hZdef
  have hZ : ∀ z ∈ Z, ‖z‖ ≤ ‖B‖ := fun z ⟨u, _, hz⟩ ↦ hz.norm_le hLg
  have hZne : Z.Nonempty :=
    ⟨productFormula (fun k ↦ adLinear 𝔸 (A k)) l τ • B, 1, right_mem_Icc.mpr zero_le_one, by
      rw [mul_one]; exact onPath_end τ L B⟩
  have hsum : 0 ≤ (l.map fun x ↦ |x.1|).sum := List.sum_nonneg fun y hy ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact abs_nonneg _
  have hqZ : ∀ z ∈ Z, ∀ a, ‖⁅h a, z⁆‖ ≤ q a := fun z ⟨u, hu, hz⟩ ↦
    hq z (hPm _ _ _ (by
      rw [abs_mul, abs_of_nonneg hu.1]
      have := mul_le_of_le_one_right (abs_nonneg τ) hu.2
      gcongr) (onPath_mem hP hPm (τ * u) l hB hz))
  set ν : Seminorm ℝ (𝔸 →L[ℝ] 𝔸) := supSeminorm (𝔸 →L[ℝ] 𝔸) Z with hν
  set ψ : Seminorm ℝ 𝔸 := ν.comp (adLinear 𝔸) with hψdef
  have hle : ∀ X, ∀ z ∈ Z, ‖⁅X, z⁆‖ ≤ ψ X := fun X z hz ↦
    norm_smul_le_supSeminorm hZ (adLinear 𝔸 X) hz
  have hψ : ∀ X Y, ψ ⁅X, Y⁆ ≤ 2 * (ψ X * ‖Y‖ + ‖X‖ * ψ Y) := fun X Y ↦
    supSeminorm_le hZne hZ fun z hz ↦ (norm_lie_lie_le X Y z).trans (by
      have h1 := hle X z hz
      have h2 := hle Y z hz
      gcongr)
  have hAsum : ∑ k, A k = ∑ a, h a := sum_fiberwise univ grp h
  have hS' : IsOrder (productFormula (fun k ↦ adLinear 𝔸 (A k)) l) (adLinear 𝔸 (∑ a, h a)) p := by
    have h1 := IsOrder.adLinear hS
    rwa [show (exponents A l).map (adLinear 𝔸) = L by simp [hL, exponents]] at h1
  have h1 := norm_productFormula_sub_exp_smul_le (E := 𝔸) (ω := fun _ ↦ 0) (ν := ν) (y := B)
    (M := 1) (t := τ) (fun k ↦ by simpa using (hA' k).adLinear) hl hp hS'
    ContinuousLinearMap.norm_id_le zero_le_one fun u hu ↦ by
      have h2 := pathBound_of_onPath (ν := ν) (t := τ * u) (r := L) (y := B)
        fun z hz T ↦ norm_smul_le_supSeminorm hZ T ⟨u, hu, hz⟩
      have h3 : (l.map fun x ↦ |x.1| * (0 : ℝ)) = L.map fun _ ↦ 0 := by
        rw [hL, exponents, List.map_map]
        exact List.map_congr_left fun x _ ↦ mul_zero _
      rwa [h3]
  have h4 : (productFormula (fun k ↦ adLinear 𝔸 (A k)) l τ - exp (τ • adLinear 𝔸 (∑ a, h a))) • B =
      productFormula A l τ * B * productFormula A l.reverse (-τ) -
        exp (τ • ∑ a, h a) * B * exp ((-τ) • ∑ a, h a) := by
    have h5 := expProd_adLinear_apply (exponents A l) τ B
    rw [← exponents_reverse,
      show (exponents A l).map (adLinear 𝔸) = L by simp [hL, exponents]] at h5
    rw [← exp_smul_adLinear_apply]
    exact congrArg (· - exp (τ • adLinear 𝔸 (∑ a, h a)) B) h5
  rw [h4] at h1
  refine h1.trans ?_
  simp only [mul_zero, sum_const_zero, Real.exp_zero, mul_one, nestedNorm_adLinear]
  refine mul_le_mul_of_nonneg_left ((sum_nestedNorm_parts_le ψ h grp p).trans ?_) (by positivity)
  exact sum_nestedNorm_le_of_size hψ (fun _ ↦ le_rfl)
    (fun a ↦ supSeminorm_le hZne hZ fun z hz ↦ hqZ z hz a) hn hcomm hr hM0 hM hη p

/-- **The error of a product formula on one observable, for terms of any size.** Let `h_a`,
`a ∈ T`, be finitely many elements of a complete normed algebra such that `h_a` and `h_b` commute
unless `r a b`, for a symmetric relation `r`, and let the terms have sizes `n_a ≥ 0` with
`∑_{b : r a b} e^{η n_b} ‖h_b‖ ≤ n_a M` for some `η > 0`. Let the exponentials of the real multiples
of the parts `A_k = ∑_{grp a = k} h_a` be contractions, and let the product formula `𝒮` of the list
`l` have order `p ≥ 1` for `H = ∑_a h_a`, with `∑_{j : k_j = k} |a_j| ≤ γ` for every `k`.

The locality enters through a property `P s` of elements that is monotone in `s ≥ 0` and that the
conjugation by `e^{uA_k}` changes into `P (s + |u|)`. If the evolved observables
`e^{sH} B e^{-sH}` at the times `s = m t / N`, `m < N`, satisfy `P 0`, and `‖[h_a, z]‖ ≤ q_a` for
all `z` with `P (|t/N| ∑_j |a_j|)`, then `N` steps have the error

`‖𝒮(t/N)^N B 𝒮(t/N)^{-N} - e^{tH} B e^{-tH}‖ ≤
  γ^{p+1}/(p+1) |t|^{p+1}/N^p p! (4M/η)^p ∑_a e^{η n_a} q_a`.

Any bound of the propagation can be used for `P` and `q`, and `N` is arbitrary. -/
theorem norm_conj_productFormula_pow_sub_le_of_size [Finite κ]
    (hcomm : ∀ a b, ¬r a b → Commute (h a) (h b)) (hr : ∀ a b, r a b → r b a)
    (hn : ∀ a, 0 ≤ n a) (hM0 : 0 ≤ M) (hη : 0 < η)
    (hM : ∀ a, ∑ b with r a b, Real.exp (η * n b) * ‖h b‖ ≤ n a * M)
    (hA : ∀ k, ExpGrowth (∑ a with grp a = k, h a) 0) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ ∑ a with grp a = k, h a) l) (∑ a, h a) p)
    {P : ℝ → 𝔸 → Prop}
    (hP : ∀ s z k u, P s z → P (s + |u|)
      (exp (u • ∑ a with grp a = k, h a) * z * exp ((-u) • ∑ a with grp a = k, h a)))
    (hPm : ∀ s s' z, s ≤ s' → P s z → P s' z) {t : ℝ} {N : ℕ} (hN : 0 < N) {q : T → ℝ}
    (hq : ∀ z, P (|t / N| * (l.map fun x ↦ |x.1|).sum) z → ∀ a, ‖⁅h a, z⁆‖ ≤ q a) {B : 𝔸}
    (hB : ∀ m < N, P 0
      (exp ((m * (t / N)) • ∑ a, h a) * B * exp ((-(m * (t / N))) • ∑ a, h a))) :
    ‖productFormula (fun k ↦ ∑ a with grp a = k, h a) l (t / N) ^ N * B *
          productFormula (fun k ↦ ∑ a with grp a = k, h a) l.reverse (-(t / N)) ^ N -
        exp (t • ∑ a, h a) * B * exp ((-t) • ∑ a, h a)‖ ≤
      γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (p ! * (4 * M / η) ^ p * ∑ a, Real.exp (η * n a) * q a) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 := norm_conj_productFormula_pow_sub_le_of_step hA (l := l) (∑ a, h a) B (τ := t / N) N
    fun m hm ↦ norm_conj_step_sub_le_of_size hcomm hr hn hM0 hη hM hA hγ hl hp hS hP hPm (s := 0)
      (by simpa only [zero_add] using hq) (hB m hm)
  rw [mul_div_cancel₀ t hN'] at h1
  refine h1.trans_eq ?_
  rw [abs_div, Nat.abs_cast, div_pow, pow_succ (N : ℝ)]
  field_simp

end Observable

/-! ### Self-adjoint terms in a C*-algebra -/

section SelfAdjoint

variable {𝔸 : Type*} [CStarAlgebra 𝔸] {T κ : Type*} [Fintype T] [Finite κ] [DecidableEq κ]
  {h : T → 𝔸} {grp : T → κ} {r : T → T → Prop} [DecidableRel r]

omit [Finite κ] in
/-- The influence of the terms on an observable after an evolution generated by one part. -/
private theorem commutantDist_part_le {S : T → Set 𝔸} {rel : T → Finset T}
    (hh : ∀ a, IsSelfAdjoint (h a))
    (hSh : ∀ a, ∀ C ∈ Subalgebra.centralizer ℂ (S a), Commute (h a) C)
    (hrel : ∀ a, ∀ b ∉ rel a, ∀ C ∈ Subalgebra.centralizer ℂ (S a),
      ⁅h b, C⁆ ∈ Subalgebra.centralizer ℂ (S a)) {ω : T → ℝ} (hω : ∀ a, 0 ≤ ω a) {J K : ℝ}
    (hK : 0 ≤ K) (hJ : ∀ a, ∑ b ∈ rel a, ‖h b‖ * ω b ≤ J * ω a) {z : 𝔸}
    (hz : ∀ a, commutantDist (S a) z ≤ K * ω a) (k : κ) (u : ℝ) (a : T) :
    commutantDist (S a) (flow (∑ b with grp b = k, h b) u z) ≤
      K * Real.exp (2 * J * |u|) * ω a := by
  rw [sum_filter]
  refine commutantDist_flow_le (T := fun b ↦ if grp b = k then h b else 0) (rel := rel)
    (fun b ↦ ?_) (fun b C hC ↦ ?_) (fun a b hb C hC ↦ ?_) hω hK (fun a ↦ ?_) hz a u
  · split_ifs
    exacts [hh b, .zero 𝔸]
  · split_ifs
    exacts [hSh b C hC, .zero_left C]
  · split_ifs
    · exact hrel a b hb C hC
    · rw [Ring.lie_def, zero_mul, mul_zero, sub_zero]
      exact zero_mem _
  · refine (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right ?_ (hω b)).trans (hJ a)
    split_ifs
    exacts [le_rfl, by simp]

/-- **The error of a product formula on one observable, by the volume of its light cone.** Let `h_a`
be self-adjoint terms of sizes `n_a ≥ 0` that commute unless `r a b`, with
`∑_{b : r a b} e^{η n_b} ‖h_b‖ ≤ n_a M`. Let `S_a` be sets such that `h_a` commutes with the
commutant of `S_a`, as for the algebra of the region of `h_a`, and let `[h_b, ·]` map the commutant
of `S_a` to itself for `b ∉ rel a`, as for a term that commutes with `S_a` or is contained in its
region. Let `ω_a ≥ 0` satisfy `∑_{b ∈ rel a} ‖h_b‖ ω_b ≤ J ω_a`, and let the distance of `O` to the
commutant of `S_a` be at most `‖O‖ ω_a`. For a formula of order `p ≥ 1` over the parts
`∑_{grp a = k} h_a`, with `∑_{j : k_j = k} |a_j| ≤ γ`, and any number `N` of steps,

`‖𝒮(t/N)^{N*} O 𝒮(t/N)^N - e^{itH} O e^{-itH}‖ ≤ 2 γ^{p+1}/(p+1) p! (4M/η)^p |t|^{p+1}/N^p
  ‖O‖ ∑_a e^{η n_a} ‖h_a‖ min(1, e^{2J(|t| + |t/N| ∑_j |a_j|)} ω_a)`. -/
theorem norm_heisenberg_productFormula_pow_sub_le_of_size
    (hh : ∀ a, IsSelfAdjoint (h a)) (hcomm : ∀ a b, ¬r a b → Commute (h a) (h b))
    (hr : ∀ a b, r a b → r b a) {n : T → ℝ} (hn : ∀ a, 0 ≤ n a) {η M : ℝ} (hM0 : 0 ≤ M)
    (hη : 0 < η) (hM : ∀ a, ∑ b with r a b, Real.exp (η * n b) * ‖h b‖ ≤ n a * M)
    {S : T → Set 𝔸} {rel : T → Finset T}
    (hSh : ∀ a, ∀ C ∈ Subalgebra.centralizer ℂ (S a), Commute (h a) C)
    (hrel : ∀ a, ∀ b ∉ rel a, ∀ C ∈ Subalgebra.centralizer ℂ (S a),
      ⁅h b, C⁆ ∈ Subalgebra.centralizer ℂ (S a)) {ω : T → ℝ} (hω : ∀ a, 0 ≤ ω a) {J : ℝ}
    (hJ0 : 0 ≤ J) (hJ : ∀ a, ∑ b ∈ rel a, ‖h b‖ * ω b ≤ J * ω a) {O : 𝔸}
    (hO : ∀ a, commutantDist (S a) O ≤ ‖O‖ * ω a) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l)
      ((-Complex.I) • ∑ a, h a) p) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l (t / N) ^ N) * O *
          productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ a, h a) * O * exp ((-Complex.I * t) • ∑ a, h a)‖ ≤
      2 * γ ^ (p + 1) / (p + 1) * p ! * (4 * M / η) ^ p * (|t| ^ (p + 1) / N ^ p) *
        (‖O‖ * ∑ a, Real.exp (η * n a) * ‖h a‖ *
          min 1 (Real.exp (2 * J * (|t| + |t / N| * (l.map fun x ↦ |x.1|).sum)) * ω a)) := by
  have hhk : ∀ k, IsSelfAdjoint (∑ a with grp a = k, h a) := fun k ↦
    isSelfAdjoint_sum _ fun a _ ↦ hh a
  have hH : IsSelfAdjoint (∑ a, h a) := isSelfAdjoint_sum _ fun a _ ↦ hh a
  have hnI : ‖-Complex.I‖ = 1 := by simp
  -- the parts with the factor `-i`, and the evolutions as `flow`
  have hpart : ∀ k, (-Complex.I) • ∑ a with grp a = k, h a =
      ∑ a with grp a = k, (-Complex.I) • h a := fun k ↦ smul_sum
  have hflow : ∀ (X z : 𝔸) (u : ℝ),
      exp (u • (-Complex.I) • X) * z * exp ((-u) • (-Complex.I) • X) = flow X (-u) z :=
    fun X z u ↦ by simp only [flow, neg_smul, smul_neg, neg_neg]
  have hrev := IsOrder.reverse hS
  rw [← exponents_reverse, smul_sum] at hrev
  simp only [hpart] at hrev
  set K : ℝ := ‖O‖ * Real.exp (2 * J * |t|) with hK
  -- the elements that the terms influence at most as the observable after the time `|t| + s`
  set P : ℝ → 𝔸 → Prop := fun s z ↦ ‖z‖ ≤ ‖O‖ ∧
    ∀ a, commutantDist (S a) z ≤ ‖O‖ * Real.exp (2 * J * (|t| + s)) * ω a with hPdef
  have hsum : 0 ≤ (l.map fun x ↦ |x.1|).sum := List.sum_nonneg fun y hy ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact abs_nonneg _
  have h1 := norm_conj_productFormula_pow_sub_le_of_size (h := fun a ↦ (-Complex.I) • h a)
    (grp := grp) (r := r) (n := n) (η := η) (M := M) (l := l.reverse) (γ := γ) (p := p) (t := -t)
    (N := N) (P := P) (B := O) (q := fun a ↦ 2 * ‖h a‖ * (‖O‖ *
      min 1 (Real.exp (2 * J * (|t| + |t / N| * (l.map fun x ↦ |x.1|).sum)) * ω a)))
    (fun a b hab ↦ ((hcomm a b hab).smul_left _).smul_right _) hr hn hM0 hη
    (fun a ↦ by simpa only [norm_smul, hnI, one_mul] using hM a)
    (fun k ↦ by rw [← hpart]; exact expGrowth_neg_I_smul (hhk k)) hγ
    (fun k ↦ by rw [weight_reverse]; exact hl k) hp hrev (fun s z k u hz ↦ ?_)
    (fun s s' z hs hz ↦ ⟨hz.1, fun a ↦ (hz.2 a).trans ?_⟩) hN (fun z hz a ↦ ?_) fun m hm ↦ ?_
  · have h2 := star_productFormula_neg_I_smul hhk l (t / N)
    simp only [← hpart] at h1
    rw [List.reverse_reverse, neg_div, neg_neg, ← h2, ← star_pow, abs_neg, neg_neg,
      ← smul_sum] at h1
    have h3 : ∀ u : ℝ, u • (-Complex.I) • ∑ a, h a = (-Complex.I * u) • ∑ a, h a := fun u ↦ by
      rw [← Complex.coe_smul, smul_smul, mul_comm]
    rw [h3, h3] at h1
    refine le_trans (le_of_eq ?_) (h1.trans_eq ?_)
    · push_cast
      simp only [neg_mul, mul_neg, neg_neg]
    · simp only [mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      ring
  · -- one exponential
    rw [← hpart, hflow]
    refine ⟨(norm_flow_eq (hhk k) _ _).trans_le hz.1, fun a ↦ ?_⟩
    refine (commutantDist_part_le hh hSh hrel hω (by positivity) hJ hz.2 k (-u) a).trans_eq ?_
    rw [abs_neg, ← add_assoc, mul_add _ (|t| + s), Real.exp_add]
    ring
  · have := hω a
    gcongr
  · -- the commutators
    have h2 : ‖⁅(-Complex.I) • h a, z⁆‖ = ‖⁅h a, z⁆‖ := by
      rw [LGT.PeriodicAverage.smul_lie', norm_smul, hnI, one_mul]
    rw [h2]
    refine (norm_lie_le_commutantDist (hSh a)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [mul_min_of_nonneg _ _ (norm_nonneg O), mul_one, ← mul_assoc]
    refine le_min ((commutantDist_le_norm _ _).trans hz.1) ((hz.2 a).trans_eq ?_)
    rw [List.map_reverse, List.sum_reverse, neg_div, abs_neg]
  · -- the exact evolution
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [← smul_sum, hflow]
    refine ⟨(norm_flow_eq hH _ _).le, fun a ↦
      (commutantDist_flow_le hh hSh hrel hω (norm_nonneg O) hJ hO a _).trans ?_⟩
    have h2 : |-(m * (-t / N))| ≤ |t| + 0 := by
      rw [abs_neg, abs_mul, abs_div, abs_neg, Nat.abs_cast, Nat.abs_cast, add_zero,
        mul_div_assoc', div_le_iff₀ hN', mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm.le) (abs_nonneg t)
    have := hω a
    gcongr

end SelfAdjoint

/-! ### Potentials on a net of local algebras -/

section Potential

open ManyBody.Potential

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}
  {κ : Type*} [Fintype κ] [DecidableEq κ] {Φ : κ → Finset V → A} {Λ : Finset V}

omit [DecidableEq V] [DecidableEq κ] in
private theorem sum_parts_eq {R : Type*} [AddCommMonoid R] (F : κ → Finset V → R) :
    ∑ a : κ × Λ.powerset, F a.1 a.2 = ∑ Y ∈ Λ.powerset, ∑ k, F k Y := by
  rw [Fintype.sum_prod_type_right]
  exact sum_coe_sort Λ.powerset fun Y ↦ ∑ k, F k Y

omit [DecidableEq V] in
private theorem sum_part_eq {R : Type*} [AddCommMonoid R] (F : κ → Finset V → R) (k : κ) :
    ∑ a : κ × Λ.powerset with a.1 = k, F a.1 a.2 = totalOn Λ (F k) := by
  rw [sum_filter, Fintype.sum_prod_type_right]
  simp only [sum_ite_eq', Finset.mem_univ, ite_true]
  exact sum_coe_sort Λ.powerset fun Y ↦ F k Y

/-- **The error of a product formula on a local observable, for potentials on a net of local
algebras.** Let the parts of `H` be the sums `∑_{Y ⊆ Λ} Φ_k(Y)` of self-adjoint local potentials
with `∑_{Y ∋ x} e^{η|Y|} ∑_k ‖Φ_k(Y)‖ ≤ M`, let `O` be localized in `S₀`, and let the weights
`ω(x) ≥ 0`, with `ω ≥ 1` on `S₀`, satisfy `∑_{Y ∋ x, |Y| > 1} ∑_k ‖Φ_k(Y)‖ ∑_{y ∈ Y} ω(y) ≤ J ω(x)`.
For a formula of order `p ≥ 1` with `∑_{j : k_j = k} |a_j| ≤ γ` and any number `N` of steps,

`‖𝒮(t/N)^{N*} O 𝒮(t/N)^N - e^{itH} O e^{-itH}‖ ≤ 2 γ^{p+1}/(p+1) p! (4M/η)^p M |t|^{p+1}/N^p
  ‖O‖ ∑_{x ∈ Λ} min(1, e^{2J(|t| + |t/N| ∑_j |a_j|)} ω(x))`.

The terms on one site do not enter the velocity `J`. -/
theorem norm_heisenberg_productFormula_pow_sub_le_of_potential
    (hΦ : ∀ k, IsLocal 𝔄 (Φ k)) (hΦs : ∀ k, star (Φ k) = Φ k) {η M : ℝ} (hη : 0 < η)
    (hM0 : 0 ≤ M) (hM : NormLE η (fun Z ↦ ∑ k, ‖Φ k Z‖) M) {ω : V → ℝ} (hω : ∀ x, 0 ≤ ω x)
    {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ Y ∈ Λ.powerset with x ∈ Y ∧ 1 < #Y, (∑ k, ‖Φ k Y‖) * ∑ y ∈ Y, ω y ≤ J * ω x)
    {S₀ : Finset V} (hS₀ : ∀ x ∈ S₀, 1 ≤ ω x) {B : A} (hB : B ∈ 𝔄.region S₀)
    {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l)
      ((-Complex.I) • ∑ k, totalOn Λ (Φ k)) p) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N) * B *
          productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ k, totalOn Λ (Φ k)) * B *
          exp ((-Complex.I * t) • ∑ k, totalOn Λ (Φ k))‖ ≤
      2 * γ ^ (p + 1) / (p + 1) * p ! * (4 * M / η) ^ p * M * (|t| ^ (p + 1) / N ^ p) *
        (‖B‖ * coneSum Λ ω (2 * J * (|t| + |t / N| * (l.map fun x ↦ |x.1|).sum))) := by
  set h : κ × Λ.powerset → A := fun a ↦ Φ a.1 a.2 with hh
  have hpart : ∀ k, ∑ a with a.1 = k, h a = totalOn Λ (Φ k) := fun k ↦ sum_part_eq Φ k
  have htot : ∑ a, h a = ∑ k, totalOn Λ (Φ k) := by
    rw [hh, sum_parts_eq Φ, sum_comm]
    rfl
  have hmem : ∀ a, h a ∈ 𝔄.region a.2 := fun a ↦ hΦ a.1 a.2
  set E := 2 * J * (|t| + |t / N| * (l.map fun x ↦ |x.1|).sum) with hE
  -- the terms that meet a region
  have hmeet : ∀ (f : Finset V → ℝ) (_ : ∀ Y, 0 ≤ f Y) (C : V → ℝ) (Z : Finset V),
      (∀ x, ∑ Y ∈ Λ.powerset with x ∈ Y, f Y ≤ C x) →
      ∑ Y ∈ Λ.powerset with ¬Disjoint Y Z, f Y ≤ ∑ x ∈ Z, C x := fun f hf C Z hC ↦
    (sum_not_disjoint_le_sum hf Z).trans (sum_le_sum fun x _ ↦ hC x)
  have key := norm_heisenberg_productFormula_pow_sub_le_of_size (h := h) (grp := Prod.fst)
    (r := fun a b ↦ ¬Disjoint b.2.val a.2.val) (n := fun a ↦ #a.2.val) (η := η) (M := M)
    (S := fun a ↦ (𝔄.region a.2 : Set A))
    (rel := fun a ↦ {b | ¬Disjoint b.2.val a.2.val ∧ ¬b.2.val ⊆ a.2.val})
    (ω := fun a ↦ ∑ x ∈ a.2.val, ω x) (J := J) (O := B) (l := l) (γ := γ) (p := p)
    (fun a ↦ congrFun (hΦs a.1) a.2)
    (fun a b hab ↦ (𝔄.commute_of_disjoint (not_not.mp hab) (hmem b) (hmem a)).symm)
    (fun a b hab h' ↦ hab h'.symm) (fun a ↦ Nat.cast_nonneg _) hM0 hη (fun a ↦ ?_)
    (fun a C hC ↦ (Subalgebra.mem_centralizer_iff ℂ).1 hC _ (hmem a)) (fun a b hb C hC ↦ ?_)
    (fun a ↦ sum_nonneg fun x _ ↦ hω x) hJ0 (fun a ↦ ?_) (fun a ↦ ?_) hγ hl hp
    (by simpa only [hpart, htot] using hS) t hN
  · simp only [hpart, htot] at key
    refine key.trans ?_
    have h1 : ∑ a, Real.exp (η * #a.2.val) * ‖h a‖ *
        min 1 (Real.exp E * ∑ x ∈ a.2.val, ω x) ≤ M * coneSum Λ ω E := by
      set m : V → ℝ := fun x ↦ min 1 (Real.exp E * ω x) with hm
      have hm0 : ∀ x, 0 ≤ m x := fun x ↦
        le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hω x))
      have h2 : ∀ Z : Finset V, min 1 (Real.exp E * ∑ x ∈ Z, ω x) ≤ ∑ x ∈ Z, m x := fun Z ↦ by
        by_cases hx : ∃ x ∈ Z, 1 ≤ Real.exp E * ω x
        · obtain ⟨x, hxZ, hx1⟩ := hx
          have h4 : m x = 1 := min_eq_left hx1
          exact (min_le_left _ _).trans
            (h4.symm.trans_le (single_le_sum (fun y _ ↦ hm0 y) hxZ))
        · push Not at hx
          rw [mul_sum, sum_congr rfl fun x hxZ ↦ min_eq_right (hx x hxZ).le]
          exact min_le_right _ _
      calc _ ≤ ∑ a : κ × Λ.powerset, Real.exp (η * #a.2.val) * ‖Φ a.1 a.2‖ *
              ∑ x ∈ a.2.val, m x := sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (h2 _) (by positivity)
        _ = ∑ Y ∈ Λ.powerset, ∑ x ∈ Y, m x * (Real.exp (η * #Y) * ∑ k, ‖Φ k Y‖) := by
            rw [sum_parts_eq fun k Y ↦ Real.exp (η * #Y) * ‖Φ k Y‖ * ∑ x ∈ Y, m x]
            refine sum_congr rfl fun Y _ ↦ ?_
            rw [← sum_mul, ← mul_sum, ← sum_mul, mul_comm]
        _ = ∑ x ∈ Λ, m x * ∑ Y ∈ Λ.powerset with x ∈ Y, Real.exp (η * #Y) * ∑ k, ‖Φ k Y‖ := by
            simp only [mul_sum _ _ (m _), sum_filter]
            rw [sum_comm]
            refine sum_congr rfl fun Z hZ ↦ ?_
            simp only [mul_ite, mul_zero]
            rw [← sum_filter, filter_mem_eq_inter, Finset.inter_eq_right.mpr (mem_powerset.mp hZ)]
        _ ≤ ∑ x ∈ Λ, m x * M := by
            refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hm0 x)
            simpa [Real.norm_of_nonneg (sum_nonneg fun k _ ↦ norm_nonneg _)] using hM x Λ
        _ = _ := by rw [← sum_mul, mul_comm]; rfl
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg B))
      (by positivity)).trans_eq (by ring)
  · -- the sizes
    have h1 := hmeet (fun Y ↦ Real.exp (η * #Y) * ∑ k, ‖Φ k Y‖) (fun Y ↦ by positivity)
      (fun _ ↦ M) a.2 fun x ↦ by
        simpa [Real.norm_of_nonneg (sum_nonneg fun k _ ↦ norm_nonneg _)] using hM x Λ
    rw [sum_const, nsmul_eq_mul] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [sum_filter, sum_parts_eq fun k Y ↦
      if ¬Disjoint Y a.2.val then Real.exp (η * #Y) * ‖Φ k Y‖ else 0, sum_filter]
    refine sum_congr rfl fun Y _ ↦ ?_
    split_ifs
    · simp
    · rw [mul_sum]
  · -- terms that do not meet the region, or are contained in it
    rcases not_and_or.mp fun h' ↦ hb (mem_filter.mpr ⟨Finset.mem_univ _, h'⟩) with h1 | h1
    · refine lie_mem_centralizer ((Subalgebra.mem_centralizer_iff ℂ).2 fun Y hY ↦ ?_) hC
      exact (𝔄.commute_of_disjoint (not_not.mp h1) (hmem b) hY).symm.eq
    · refine lie_mem_centralizer_of_lie_mem (fun Y hY ↦ ?_) hC
      have h2 := 𝔄.mono (not_not.mp h1) (hmem b)
      rw [Ring.lie_def]
      exact sub_mem (mul_mem h2 hY) (mul_mem hY h2)
  · -- the rate
    have h1 := hmeet (fun Y ↦ if 1 < #Y then (∑ k, ‖Φ k Y‖) * ∑ y ∈ Y, ω y else 0)
      (fun Y ↦ by
        split_ifs
        · exact mul_nonneg (sum_nonneg fun k _ ↦ norm_nonneg _) (sum_nonneg fun y _ ↦ hω y)
        · exact le_rfl) (fun x ↦ J * ω x) a.2 fun x ↦ by
        rw [← sum_filter, filter_filter]
        exact hJ x
    rw [← mul_sum] at h1
    refine le_trans ?_ h1
    rw [sum_filter, sum_parts_eq fun k Y ↦ if ¬Disjoint Y a.2.val ∧ ¬Y ⊆ a.2.val then
      ‖Φ k Y‖ * ∑ x ∈ Y, ω x else 0, sum_filter]
    refine sum_le_sum fun Y _ ↦ ?_
    by_cases h2 : Disjoint Y a.2.val
    · simp [h2]
    have h0 : 0 ≤ (∑ k, ‖Φ k Y‖) * ∑ y ∈ Y, ω y :=
      mul_nonneg (sum_nonneg fun k _ ↦ norm_nonneg _) (sum_nonneg fun y _ ↦ hω y)
    by_cases h3 : Y ⊆ a.2.val
    · simp only [h2, h3, not_true_eq_false, and_false, ite_false, sum_const_zero, not_false_eq_true,
        ite_true]
      split_ifs
      exacts [h0, le_rfl]
    · -- a region that meets another one and is not contained in it has two sites
      obtain ⟨x, hx, hxa⟩ := not_disjoint_iff.mp h2
      obtain ⟨y, hy, hya⟩ := Finset.not_subset.mp h3
      have h4 : 1 < #Y := one_lt_card.mpr ⟨x, hx, y, hy, fun h' ↦ hya (h' ▸ hxa)⟩
      simp only [h2, h3, not_false_eq_true, and_self, ite_true, h4, sum_mul, le_refl]
  · -- the observable
    by_cases h1 : Disjoint a.2.val S₀
    · rw [commutantDist_eq_zero ((Subalgebra.mem_centralizer_iff ℂ).2 fun Y hY ↦
        (𝔄.commute_of_disjoint h1 hY hB).eq)]
      exact mul_nonneg (norm_nonneg B) (sum_nonneg fun x _ ↦ hω x)
    · obtain ⟨x, hx, hx0⟩ := not_disjoint_iff.mp h1
      exact (commutantDist_le_norm _ B).trans (le_mul_of_one_le_right (norm_nonneg B)
        ((hS₀ x hx0).trans (single_le_sum (fun y _ ↦ hω y) hx)))

/-- **The error of a product formula on a local observable is polynomial in time** for potentials on
connected regions of a graph. Let `∑_{Y ∋ x} e^{η|Y|} ∑_k ‖Φ_k(Y)‖ ≤ M` and `0 < μ < η`, and let the
balls of radius `r` around the sites of `S₀` have at most `C (1 + r)^d` sites. For a formula of
order `p ≥ 1` over `m` parts with `∑_{j : k_j = k} |a_j| ≤ γ`, and `O ∈ 𝔄(S₀)`, the error of any
number `N` of steps is at most

`2 γ^{p+1}/(p+1) p! (4M/η)^p M |t|^{p+1}/N^p ‖O‖ |S₀| C d! (1 - e^{-μ})^{-(d+1)}
  (2 + v|t|(1 + mγ/N))^d`,

with the Lieb–Robinson velocity `v` of `H` (`ManyBody.lrVelocity`). The region `Λ` does not enter.
For `m γ ≤ N` this is a polynomial in `|t|` of degree `p + 1 + d`, times `N^{-p}`. -/
theorem norm_heisenberg_productFormula_pow_sub_le_of_graph {Γ : SimpleGraph V}
    (hΦ : ∀ k, IsLocal 𝔄 (Φ k)) (hΦs : ∀ k, star (Φ k) = Φ k)
    (hΦc : ∀ k, SupportedOn (IsConnectedIn Γ) (Φ k)) {η μ M : ℝ} (hμ : 0 < μ) (hμη : μ < η)
    (hM0 : 0 ≤ M) (hM : NormLE η (fun Z ↦ ∑ k, ‖Φ k Z‖) M) {S₀ : Finset V} {C : ℝ} {d : ℕ}
    (hball : HasBallGrowth Γ S₀ C d) {B : A} (hB : B ∈ 𝔄.region S₀)
    {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l)
      ((-Complex.I) • ∑ k, totalOn Λ (Φ k)) p) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N) * B *
          productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ k, totalOn Λ (Φ k)) * B *
          exp ((-Complex.I * t) • ∑ k, totalOn Λ (Φ k))‖ ≤
      2 * γ ^ (p + 1) / (p + 1) * p ! * (4 * M / η) ^ p * M * (|t| ^ (p + 1) / N ^ p) *
        (‖B‖ * (#S₀ * coneVolume C μ d
          (lrVelocity M η μ * (|t| + |t / N| * (Fintype.card κ * γ))))) := by
  have hω := isSlowWeight_distWeight (Γ := Γ) hμ.le S₀
  have hη : 0 < η := hμ.trans hμη
  have hJ0 : 0 ≤ Real.exp (-μ) * M / (Real.exp 1 * (η - μ)) := by
    have := sub_pos.mpr hμη
    positivity
  have h1 := norm_heisenberg_productFormula_pow_sub_le_of_potential (Λ := Λ) hΦ hΦs hη hM0 hM
    hω.nonneg hJ0 (fun x ↦ ?_) hω.one_le hB hγ hl hp hS t hN
  · refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg B))
      (by positivity))
    have h2 : (l.map fun x ↦ |x.1|).sum ≤ Fintype.card κ * γ := by
      have h3 := sum_map_abs_mul_eq l fun _ ↦ 1
      simp only [mul_one] at h3
      rw [h3, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun k _ ↦ hl k
    have h4 : 0 ≤ |t| + |t / N| * (Fintype.card κ * γ) := by positivity
    have h5 := coneSum_lrRate_le (Γ := Γ) hM0 hμ hμη hball Λ
      (|t| + |t / N| * (Fintype.card κ * γ))
    rw [abs_of_nonneg h4] at h5
    refine le_trans (coneSum_mono hω.nonneg ?_) h5
    rw [lrRate]
    gcongr
  · have h2 := hω.sum_mul_sum_le (Λ := Λ) hμη (fun Z hZ ↦ sum_eq_zero fun k _ ↦ by
      rw [hΦc k Z hZ, norm_zero]) hM x
    refine le_trans ?_ h2
    simp only [Real.norm_of_nonneg (sum_nonneg fun k _ ↦ norm_nonneg _)]
    exact sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ mem_filter.mpr
      ⟨(mem_filter.mp hY).1, (mem_filter.mp hY).2.1⟩) fun Y _ _ ↦
        mul_nonneg (sum_nonneg fun k _ ↦ norm_nonneg _) (sum_nonneg fun y _ ↦ hω.nonneg y)

omit [DecidableEq κ] in
/-- **Suzuki's formulas and local observables, polynomially in time.** The bound of
`ProductFormula.norm_heisenberg_productFormula_pow_sub_le_of_graph` for `𝒮_{2k+2}` with any order of
the parts, where `γ = (7/3)^k` and `p = 2k + 2`. -/
theorem norm_heisenberg_suzuki_pow_sub_le_of_graph {Γ : SimpleGraph V}
    (hΦ : ∀ k, IsLocal 𝔄 (Φ k)) (hΦs : ∀ k, star (Φ k) = Φ k)
    (hΦc : ∀ k, SupportedOn (IsConnectedIn Γ) (Φ k)) {η μ M : ℝ} (hμ : 0 < μ) (hμη : μ < η)
    (hM0 : 0 ≤ M) (hM : NormLE η (fun Z ↦ ∑ k, ‖Φ k Z‖) M) {S₀ : Finset V} {C : ℝ} {d : ℕ}
    (hball : HasBallGrowth Γ S₀ C d) {B : A} (hB : B ∈ 𝔄.region S₀) {order : List κ}
    (horder : order.Perm univ.toList) (k : ℕ) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) (suzukiList order k)
            (t / N) ^ N) * B *
          productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) (suzukiList order k)
            (t / N) ^ N -
        exp ((Complex.I * t) • ∑ k, totalOn Λ (Φ k)) * B *
          exp ((-Complex.I * t) • ∑ k, totalOn Λ (Φ k))‖ ≤
      2 * ((7 / 3) ^ k) ^ (2 * k + 3) / (2 * k + 3) * (2 * k + 2)! * (4 * M / η) ^ (2 * k + 2) *
        M * (|t| ^ (2 * k + 3) / N ^ (2 * k + 2)) *
          (‖B‖ * (#S₀ * coneVolume C μ d
            (lrVelocity M η μ * (|t| + |t / N| * (Fintype.card κ * (7 / 3) ^ k))))) := by
  classical
  have hcount : ∀ j, order.count j = 1 := fun j ↦ by
    rw [horder.count_eq, List.count_eq_one_of_mem (nodup_toList _) (mem_toList.mpr (mem_univ j))]
  have hS := isOrder_suzukiList (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) order k
  rw [gen_smul, gen_eq_sum _ horder] at hS
  refine (norm_heisenberg_productFormula_pow_sub_le_of_graph (γ := (7 / 3) ^ k) hΦ hΦs hΦc hμ hμη
    hM0 hM hball hB (by positivity) (fun j ↦ ?_) (by omega) hS t hN).trans_eq ?_
  · simpa [hcount j] using weight_suzukiList_le order k j
  · push_cast
    ring

/-- **The error of a product formula on a local observable, for interactions with the decay of a
kernel.** Let `F ≥ 0` with `F(x, x) ≥ 1`, `∑_{y ∈ Λ} F(x, y) F(y, z) ≤ C F(x, z)` and
`∑_{x ∈ Λ} F(x, z) ≤ F₀` (arXiv:math-ph/0603064, up to the normalization). If
`∑_{Y ∋ x, y} ∑_k ‖Φ_k(Y)‖ ≤ J F(x, y)` and `∑_{Y ∋ x} e^{η|Y|} ∑_k ‖Φ_k(Y)‖ ≤ M`, then for a
formula of order `p ≥ 1` and any number `N` of steps the error on `O ∈ 𝔄(S₀)` is at most `2
γ^{p+1}/(p+1) p! (4M/η)^p M |t|^{p+1}/N^p ‖O‖ |S₀| F₀ e^{2JC(|t| + |t/N| ∑_j |a_j|)}`. The region
`Λ` enters only through `C` and `F₀`. -/
theorem norm_heisenberg_productFormula_pow_sub_le_of_kernel {F : V → V → ℝ}
    (hF : ∀ x y, 0 ≤ F x y) (hF1 : ∀ x, 1 ≤ F x x) {C F₀ : ℝ} (hC : 0 ≤ C)
    (hFC : ∀ x z, ∑ y ∈ Λ, F x y * F y z ≤ C * F x z) (hF₀ : ∀ z, ∑ x ∈ Λ, F x z ≤ F₀)
    (hΦ : ∀ k, IsLocal 𝔄 (Φ k)) (hΦs : ∀ k, star (Φ k) = Φ k) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ x y, ∑ Y ∈ Λ.powerset with x ∈ Y ∧ y ∈ Y, ∑ k, ‖Φ k Y‖ ≤ J * F x y) {η M : ℝ}
    (hη : 0 < η) (hM0 : 0 ≤ M) (hM : NormLE η (fun Z ↦ ∑ k, ‖Φ k Z‖) M) {S₀ : Finset V} {B : A}
    (hB : B ∈ 𝔄.region S₀) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ)
    {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l)
      ((-Complex.I) • ∑ k, totalOn Λ (Φ k)) p) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N) * B *
          productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ k, totalOn Λ (Φ k)) * B *
          exp ((-Complex.I * t) • ∑ k, totalOn Λ (Φ k))‖ ≤
      2 * γ ^ (p + 1) / (p + 1) * p ! * (4 * M / η) ^ p * M * (|t| ^ (p + 1) / N ^ p) *
        (‖B‖ * (#S₀ * F₀ * Real.exp (2 * (J * C) * (|t| + |t / N| * (l.map fun x ↦ |x.1|).sum))))
      := by
  set ω : V → ℝ := fun x ↦ ∑ z ∈ S₀, F x z with hω
  have hω0 : ∀ x, 0 ≤ ω x := fun x ↦ sum_nonneg fun z _ ↦ hF x z
  have h1 := norm_heisenberg_productFormula_pow_sub_le_of_potential (Λ := Λ) (ω := ω) hΦ hΦs hη hM0
    hM hω0 (mul_nonneg hJ0 hC) (fun x ↦ ?_)
    (fun x hx ↦ (hF1 x).trans (single_le_sum (fun z _ ↦ hF x z) hx)) hB hγ hl hp hS t hN
  · refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg B))
      (by positivity))
    refine (sum_le_sum fun x _ ↦ min_le_right _ _).trans ?_
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [sum_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun z _ ↦ hF₀ z
  · -- the regions that contain `x` and `y`
    set f : Finset V → ℝ := fun Y ↦ ∑ k, ‖Φ k Y‖ with hf
    have hf0 : ∀ Y, 0 ≤ f Y := fun Y ↦ sum_nonneg fun k _ ↦ norm_nonneg _
    calc _ ≤ ∑ Y ∈ Λ.powerset with x ∈ Y, f Y * ∑ y ∈ Y, ω y :=
          sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ mem_filter.mpr
            ⟨(mem_filter.mp hY).1, (mem_filter.mp hY).2.1⟩) fun Y _ _ ↦
              mul_nonneg (hf0 Y) (sum_nonneg fun y _ ↦ hω0 y)
      _ = ∑ y ∈ Λ, (∑ Y ∈ Λ.powerset with x ∈ Y ∧ y ∈ Y, f Y) * ω y := by
          simp only [sum_mul, ← filter_filter]
          simp only [sum_filter (fun Y : Finset V ↦ _ ∈ Y) (fun Y ↦ f Y * ω _)]
          rw [sum_comm]
          refine sum_congr rfl fun Y hY ↦ ?_
          rw [← sum_filter, filter_mem_eq_inter, Finset.inter_eq_right.mpr
            (mem_powerset.mp (mem_filter.mp hY).1), mul_sum]
      _ ≤ ∑ y ∈ Λ, J * F x y * ω y :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hJ x y) (hω0 y)
      _ = J * ∑ z ∈ S₀, ∑ y ∈ Λ, F x y * F y z := by
          simp only [hω, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun z _ ↦ sum_congr rfl fun y _ ↦ mul_assoc _ _ _
      _ ≤ J * ∑ z ∈ S₀, C * F x z :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ hFC x z) hJ0
      _ = _ := by rw [← mul_sum, mul_assoc]

omit [DecidableEq V] in
/-- **The convolution of a power law with itself.** If `∑_{y ∈ Λ} (1 + d(x, y))^{-α} ≤ F₀` for every
`x`, then `∑_{y ∈ Λ} (1 + d(x, y))^{-α} (1 + d(y, z))^{-α} ≤ 2^{α + 1} F₀ (1 + d(x, z))^{-α}`: one
of `d(x, y)` and `d(y, z)` is at least `d(x, z) / 2`. -/
theorem sum_powerLaw_mul_le [PseudoMetricSpace V] {α F₀ : ℝ} (hα : 0 ≤ α)
    (hF₀ : ∀ x, ∑ y ∈ Λ, (1 + dist x y) ^ (-α) ≤ F₀) (x z : V) :
    ∑ y ∈ Λ, (1 + dist x y) ^ (-α) * (1 + dist y z) ^ (-α) ≤
      2 ^ (α + 1) * F₀ * (1 + dist x z) ^ (-α) := by
  have h0 : ∀ a b : V, 0 ≤ (1 + dist a b) ^ (-α) := fun a b ↦ by positivity
  have h1 : ∀ a b : V, dist x z ≤ 2 * dist a b →
      (1 + dist a b) ^ (-α) ≤ 2 ^ α * (1 + dist x z) ^ (-α) := fun a b hab ↦ by
    have h2 : (1 + dist x z) / 2 ≤ 1 + dist a b := by linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (neg_nonpos.mpr hα)).trans_eq ?_
    rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm]
  have h3 : ∀ y, (1 + dist x y) ^ (-α) * (1 + dist y z) ^ (-α) ≤
      2 ^ α * (1 + dist x z) ^ (-α) * ((1 + dist x y) ^ (-α) + (1 + dist z y) ^ (-α)) := fun y ↦ by
    have := h0 x y; have := h0 z y; have := h0 x z
    have h4 := dist_triangle x y z
    rw [dist_comm y z] at h4 ⊢
    rcases le_total (dist x y) (dist z y) with h5 | h5
    · have := h1 z y (by linarith)
      calc _ ≤ (1 + dist x y) ^ (-α) * (2 ^ α * (1 + dist x z) ^ (-α)) := by gcongr
        _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h0 z y)) (by positivity)
    · have := h1 x y (by linarith)
      calc _ ≤ 2 ^ α * (1 + dist x z) ^ (-α) * (1 + dist z y) ^ (-α) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h0 x y)) (by positivity)
  refine (sum_le_sum fun y _ ↦ h3 y).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have := h0 x z
  refine (mul_le_mul_of_nonneg_left (add_le_add (hF₀ x) (hF₀ z)) (by positivity)).trans_eq ?_
  rw [Real.rpow_add_one two_ne_zero]
  ring

/-- **The error of a product formula on a local observable, for power laws.** The sites are any
pseudometric space with `∑_{y ∈ Λ} (1 + d(x, y))^{-α} ≤ F₀`, such as `ℤ^d` with `α > d`, for which
`F₀` does not depend on `Λ`. Let the terms act on at most `n` sites each, with
`∑_{Y ∋ x, y} ∑_k ‖Φ_k(Y)‖ ≤ J (1 + d(x, y))^{-α}`. For a formula of order `p ≥ 1` and any number
`N` of steps the error on `O ∈ 𝔄(S₀)` is at most `2 γ^{p+1}/(p+1) p! (4neJ)^p eJ |t|^{p+1}/N^p ‖O‖
|S₀| F₀ e^{2^{α+2}F₀J(|t| + |t/N| ∑_j |a_j|)}`.

Compare arXiv:1912.08854, `prop:pf-local-obs`, for `α > 2d`: see
`docs/paper-gaps/cstwz19_local_observables.tex`. -/
theorem norm_heisenberg_productFormula_pow_sub_le_of_powerLaw [PseudoMetricSpace V] {α F₀ : ℝ}
    (hα : 0 ≤ α) (hF₀ : ∀ x, ∑ y ∈ Λ, (1 + dist x y) ^ (-α) ≤ F₀)
    (hΦ : ∀ k, IsLocal 𝔄 (Φ k)) (hΦs : ∀ k, star (Φ k) = Φ k) {n : ℕ} (hn : 1 ≤ n)
    (hΦn : ∀ k, SupportedOn (#· ≤ n) (Φ k)) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ (Λ : Finset V) (x y : V),
      ∑ Y ∈ Λ.powerset with x ∈ Y ∧ y ∈ Y, ∑ k, ‖Φ k Y‖ ≤ J * (1 + dist x y) ^ (-α))
    {S₀ : Finset V} {B : A} (hB : B ∈ 𝔄.region S₀) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l)
      ((-Complex.I) • ∑ k, totalOn Λ (Φ k)) p) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N) * B *
          productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ k, totalOn Λ (Φ k)) * B *
          exp ((-Complex.I * t) • ∑ k, totalOn Λ (Φ k))‖ ≤
      2 * γ ^ (p + 1) / (p + 1) * p ! * (4 * n * (Real.exp 1 * J)) ^ p * (Real.exp 1 * J) *
        (|t| ^ (p + 1) / N ^ p) * (‖B‖ * (#S₀ * F₀ * Real.exp (2 ^ (α + 2) * F₀ * J *
          (|t| + |t / N| * (l.map fun x ↦ |x.1|).sum)))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM : NormLE (n : ℝ)⁻¹ (fun Z ↦ ∑ k, ‖Φ k Z‖) (Real.exp 1 * J) := fun x Λ ↦ by
    have h1 := hJ Λ x x
    simp only [and_self, dist_self, add_zero, Real.one_rpow, mul_one] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le)
    rw [mul_sum]
    refine sum_le_sum fun Y _ ↦ ?_
    rw [Real.norm_of_nonneg (sum_nonneg fun k _ ↦ norm_nonneg _), Pi.one_apply, one_mul]
    have h2 : 0 ≤ ∑ k, ‖Φ k Y‖ := sum_nonneg fun k _ ↦ norm_nonneg _
    by_cases hY : #Y ≤ n
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) h2
      rw [inv_mul_le_iff₀ hn', mul_one]
      exact Nat.cast_le.mpr hY
    · have h3 : ∑ k, ‖Φ k Y‖ = 0 := sum_eq_zero fun k _ ↦ by rw [hΦn k Y hY, norm_zero]
      rw [h3, mul_zero, mul_zero]
  wlog hF0 : 0 ≤ F₀ generalizing F₀
  · rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
    · refine (this (F₀ := 0) (fun x ↦ hV.elim x) le_rfl).trans_eq ?_
      simp [Finset.eq_empty_of_isEmpty S₀]
    · exact absurd ((sum_nonneg fun y _ ↦ by positivity).trans (hF₀ x₀)) hF0
  refine (norm_heisenberg_productFormula_pow_sub_le_of_kernel
    (F := fun x y ↦ (1 + dist x y) ^ (-α)) (C := 2 ^ (α + 1) * F₀) (F₀ := F₀) (Λ := Λ)
    (fun x y ↦ by positivity) (fun x ↦ by simp) (by positivity) (sum_powerLaw_mul_le hα hF₀)
    (fun z ↦ by simpa only [dist_comm] using hF₀ z) hΦ hΦs hJ0 (hJ Λ) (inv_pos.mpr hn')
    (by positivity) hM hB hγ hl hp hS t hN).trans_eq ?_
  rw [show 2 * (J * (2 ^ (α + 1) * F₀)) = 2 ^ (α + 2) * F₀ * J by
    rw [show α + 2 = α + 1 + 1 by ring, Real.rpow_add_one two_ne_zero (α + 1)]
    ring, div_inv_eq_mul]
  ring

end Potential

/-! ### On-site terms of any size, and the graph of the terms -/

section Terms

variable {τ : Type*} {c : τ → ℝ} {Γ : SimpleGraph τ} {μ : ℝ} {S₀ : Finset τ}

/-- The weights `∑_{a₀ ∈ S₀} e^{-μ d(a, a₀)}` of the vertices of a graph vary by at most `e^μ`
between neighbours. -/
theorem sum_mul_distWeight_le (hμ : 0 ≤ μ) {rel : τ → Finset τ}
    (hrel : ∀ a, ∀ a' ∈ rel a, a' = a ∨ Γ.Adj a a') (hc : ∀ a, 0 ≤ c a) {g : ℝ}
    (hg : ∀ a, ∑ a' ∈ rel a, c a' ≤ g) (a : τ) :
    ∑ a' ∈ rel a, c a' * distWeight Γ μ S₀ a' ≤ Real.exp μ * g * distWeight Γ μ S₀ a := by
  classical
  have hs := isSlowWeight_distWeight (Γ := Γ) hμ S₀
  have h1 : ∀ a' ∈ rel a, distWeight Γ μ S₀ a' ≤ Real.exp μ * distWeight Γ μ S₀ a :=
    fun a' ha' ↦ by
      rcases hrel a a' ha' with rfl | h2
      · exact le_mul_of_one_le_left (hs.nonneg _) (Real.one_le_exp hμ)
      · have h3 := hs.le_mul {a, a'} (by
          rw [IsConnectedIn, coe_pair]
          exact (SimpleGraph.induce_pair_connected_of_adj h2).preconnected) a (by simp) a' (by simp)
        rwa [card_pair h2.ne, show μ * (((2 : ℕ) : ℝ) - 1) = μ by push_cast; ring] at h3
  have := hs.nonneg a
  calc _ ≤ ∑ a' ∈ rel a, c a' * (Real.exp μ * distWeight Γ μ S₀ a) :=
        sum_le_sum fun a' ha' ↦ mul_le_mul_of_nonneg_left (h1 a' ha') (hc a')
    _ = (∑ a' ∈ rel a, c a') * (Real.exp μ * distWeight Γ μ S₀ a) := by rw [sum_mul]
    _ ≤ g * (Real.exp μ * distWeight Γ μ S₀ a) := by gcongr; exact hg a
    _ = _ := by ring

variable {𝔸 : Type*} [CStarAlgebra 𝔸] {κ : Type*} [Fintype τ] [Finite κ] [DecidableEq κ]
  {h : τ → 𝔸} {grp : τ → κ} {r : τ → τ → Prop} [DecidableRel r]

/-- **The error of a product formula on a local observable is polynomial in time, with on-site terms
of any size.** The hypotheses on the terms `h_a` and the on-site terms `D_i` are those of
`ProductFormula.norm_heisenberg_onSite_productFormula_pow_sub_le_of_weight`. Let `Γ` be a graph on
the terms in which related terms are equal or neighbours, with at most `C (1 + r)^n` terms within
distance `r` of a term of `S₀`, let `c_a ≤ c₀`, and let `O` commute with the terms outside `S₀` and
the on-site terms that belong to them. Then `N ≥ 8gγ|t|` steps have error at most

`2 e γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p ‖O‖ c₀ |S₀| C n! (1 - e^{-μ})^{-(n+1)}
  (2 + 2e^μ g|t|/μ)^n`

for every `μ > 0`. No norm of an on-site term appears. -/
theorem norm_heisenberg_onSite_productFormula_pow_sub_le_of_graph {I : Type*} [Fintype I]
    {D : I → 𝔸} {grpD : I → κ} {m : τ → I → Prop} (hh : ∀ a, IsSelfAdjoint (h a))
    (hDs : ∀ i, IsSelfAdjoint (D i)) (hDD : ∀ i j, Commute (D i) (D j))
    (hcomm : ∀ a b, ¬r a b → Commute (h a) (h b)) (hr : ∀ a b, r a b → r b a)
    (hm : ∀ a i, ¬m a i → Commute (h a) (D i))
    (hrm : ∀ a b, ¬r a b → ∀ i, m a i → Commute (D i) (h b)) {d : τ → I → ℝ}
    (hd : ∀ a i, 0 ≤ d a i) (hb : ∀ a w, ‖adWord D w (h a)‖ ≤ c a * (w.map (d a)).prod)
    {g δ c₀ : ℝ} (hg : ∀ a, ∑ b with r a b, c b ≤ g) (hδ : ∀ a, ∑ i, d a i ≤ δ)
    (hc₀ : ∀ a, c a ≤ c₀) (hrΓ : ∀ a b, r a b → b = a ∨ Γ.Adj a b) (hμ : 0 < μ) {C : ℝ} {n : ℕ}
    (hball : HasBallGrowth Γ S₀ C n) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) •
        (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l)
      ((-Complex.I) • (∑ i, D i + ∑ a, h a)) p) {t : ℝ} {N : ℕ} (hN0 : 0 < N)
    (hN : 8 * g * γ * |t| ≤ N) {O : 𝔸} (hO : ∀ a ∉ S₀, Commute (h a) O)
    (hDO : ∀ a ∉ S₀, ∀ i, m a i → Commute (D i) O) :
    ‖star (productFormula (fun k ↦ (-Complex.I) •
            (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l (t / N) ^ N) * O *
          productFormula (fun k ↦ (-Complex.I) •
            (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l (t / N) ^ N -
        exp ((Complex.I * t) • (∑ i, D i + ∑ a, h a)) * O *
          exp ((-Complex.I * t) • (∑ i, D i + ∑ a, h a))‖ ≤
      2 * Real.exp 1 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
        (‖O‖ * (c₀ * (#S₀ * coneVolume C μ n (2 * (Real.exp μ * g) * |t| / μ)))) := by
  classical
  have hω := isSlowWeight_distWeight (Γ := Γ) hμ.le S₀
  have hc0 : ∀ a, 0 ≤ c a := fun a ↦ by simpa using (norm_nonneg _).trans (hb a [])
  have h1 := norm_heisenberg_onSite_productFormula_pow_sub_le_of_weight (s := (S₀ : Set τ)) hh hDs
    hDD hcomm hr hm hrm hd hb hg hδ hγ hl hp hS hN0 hN hO hDO hω.nonneg
    (sum_mul_distWeight_le (rel := fun a ↦ univ.filter (r a)) hμ.le
      (fun a b hab ↦ hrΓ a b (mem_filter.mp hab).2) hc0 hg) hω.one_le
  rcases isEmpty_or_nonempty τ with hτ | ⟨⟨a₀⟩⟩
  · refine h1.trans_eq ?_
    simp [Finset.eq_empty_of_isEmpty S₀]
  have hc₀0 : 0 ≤ c₀ := (hc0 a₀).trans (hc₀ a₀)
  have hg0 : 0 ≤ g := (sum_nonneg fun b _ ↦ hc0 b).trans (hg a₀)
  have hδ0 : 0 ≤ δ := (sum_nonneg fun i _ ↦ hd a₀ i).trans (hδ a₀)
  refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg O))
    (by positivity))
  have h2 := coneSum_distWeight_le hμ hball (ρ := 2 * (Real.exp μ * g) * |t| / μ) (by positivity)
    univ
  rw [mul_div_cancel₀ _ hμ.ne'] at h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hc₀0)
  rw [coneSum, mul_sum]
  exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hc₀ a)
    (le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hω.nonneg a)))

/-- **The error of a product formula on a local observable is polynomial in time, for terms on a
graph.** Let the parts `∑_{grp a = k} h_a` be self-adjoint; the terms need not be, as for the loops
of a lattice gauge theory that are listed with both orientations. Let `h_a` commute with `h_b` and
`h_b^*` unless `r a b`, let related terms be equal or neighbours in the graph `Γ`, with
`∑_{b : r a b} ‖h_b‖ ≤ g` and `‖h_a‖ ≤ c₀`, let at most `C (1 + R)^n` terms be within distance `R`
of each term of `S₀`, and let `O` commute with `h_a` and `h_a^*` for `a ∉ S₀`. Then `N ≥ 8gγ|t|`
steps have error at most `2 e γ p! (2gγ)^p |t|^{p+1}/N^p ‖O‖ c₀ |S₀| C n! (1 - e^{-μ})^{-(n+1)} (2 +
2e^μ g|t|/μ)^n` for every `μ > 0`. -/
theorem norm_heisenberg_productFormula_pow_sub_le_of_termGraph
    (hh : ∀ k, IsSelfAdjoint (∑ a with grp a = k, h a))
    (hcomm : ∀ a b, ¬r a b → Commute (h a) (h b) ∧ Commute (h a) (star (h b)))
    (hr : ∀ a b, r a b → r b a) {g c₀ : ℝ} (hg : ∀ a, ∑ b with r a b, ‖h b‖ ≤ g)
    (hc₀ : ∀ a, ‖h a‖ ≤ c₀) (hrΓ : ∀ a b, r a b → b = a ∨ Γ.Adj a b) (hμ : 0 < μ) {C : ℝ} {n : ℕ}
    (hball : HasBallGrowth Γ S₀ C n) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l)
      ((-Complex.I) • ∑ a, h a) p) {t : ℝ} {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * γ * |t| ≤ N) {O : 𝔸}
    (hO : ∀ a ∉ S₀, Commute (h a) O ∧ Commute (star (h a)) O) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l (t / N) ^ N) * O *
          productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ a, h a) * O * exp ((-Complex.I * t) • ∑ a, h a)‖ ≤
      2 * Real.exp 1 * γ * p ! * (2 * g * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
        (‖O‖ * (c₀ * (#S₀ * coneVolume C μ n (2 * (Real.exp μ * g) * |t| / μ)))) := by
  have := Fintype.ofFinite κ
  -- the terms are replaced by their real parts
  set h' : τ → 𝔸 := fun a ↦ (2⁻¹ : ℝ) • (h a + star (h a)) with hh'
  have hsa : ∀ a, IsSelfAdjoint (h' a) := fun a ↦
    (IsSelfAdjoint.all (2⁻¹ : ℝ)).smul (IsSelfAdjoint.add_star_self (h a))
  have hpart : ∀ k, ∑ a with grp a = k, h' a = ∑ a with grp a = k, h a := fun k ↦ by
    rw [hh', ← smul_sum, sum_add_distrib, ← star_sum, (hh k).star_eq, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have htot : ∑ a, h' a = ∑ a, h a := by
    rw [← sum_fiberwise univ grp h', ← sum_fiberwise univ grp h]
    exact sum_congr rfl fun k _ ↦ hpart k
  have hnorm : ∀ a, ‖h' a‖ ≤ ‖h a‖ := fun a ↦ by
    rw [hh', norm_smul, Real.norm_of_nonneg (by positivity)]
    have := (norm_add_le (h a) (star (h a))).trans_eq (by rw [norm_star])
    linarith
  have key := norm_heisenberg_onSite_productFormula_pow_sub_le_of_graph (I := Fin 0) (h := h')
    (D := fun i ↦ i.elim0) (grpD := fun i ↦ i.elim0) (m := fun _ _ ↦ False)
    (d := fun _ i ↦ i.elim0) (δ := 0) (grp := grp) (r := r) (c := fun a ↦ ‖h a‖) (l := l) (γ := γ)
    (p := p) (g := g) (t := t) (N := N) (O := O) (S₀ := S₀) (c₀ := c₀) hsa (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) (fun a b hab ↦ ?_) hr (fun _ i ↦ i.elim0) (fun _ _ _ i ↦ i.elim0)
    (fun _ i ↦ i.elim0) (fun a w ↦ by
      rcases w with - | ⟨i, w⟩
      · simpa using hnorm a
      · exact i.elim0) hg (fun _ ↦ by simp) hc₀ hrΓ hμ hball hγ hl hp
  · simp only [univ_eq_empty, filter_empty, sum_empty, zero_add, add_zero, hpart, htot] at key
    exact key hS hN0 hN (fun a ha ↦ ((hO a ha).1.add_left (hO a ha).2).smul_left _)
      fun _ _ i ↦ i.elim0
  · obtain ⟨h1, h2⟩ := hcomm a b hab
    have h3 : Commute (star (h a)) (star (h b)) := h1.star_star
    have h4 : Commute (star (h a)) (h b) := by simpa using h2.star_star
    exact (((h1.add_right h2).add_left (h4.add_right h3)).smul_left _).smul_right _

end Terms

end ProductFormula
