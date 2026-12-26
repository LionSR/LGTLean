/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Conj
import LGTLean.Net.ConfigurationSpace
import LGTLean.Reduction.FluxTailDynamics
import LGTLean.Reduction.ProductVacuum.LocalOperators

/-!
# The net of the even operators of fermions

Let the states of finitely many sites have parities `p`, and let the sites with odd states be
ordered by `r`. An operator of the fermions in a set `S` of sites carries Jordan–Wigner strings that
pass through the other sites, so it is not an operator on the tensor factors of `S`. **The even
operators of the fermions still form a net of local algebras** (`LGT.ProductVacuum.fermionNet`):
the even operators of disjoint sets commute.

*The definition.* Let `W_S` be the sign of the pairs of an odd state outside `S` and an odd state of
`S` before it (`LGT.ProductVacuum.cutExponent`): the sign of the exchange of `S` with the other
sites. A bounded operator `O` on `ℓ²(𝔼 → κ)` belongs to the region `S` if `W_S O W_S` is an operator
on the tensor factors of `S`, and `O` commutes with the total parity.

* `LGT.ProductVacuum.mem_fermionRegion_iff`: the condition in terms of matrix elements.
* `LGT.ProductVacuum.apply_eq_zero_of_mem_fermionRegion`: such an operator does not change the
  states of the sites outside `S`. So its matrix on a finite box is multiplicative, as for operators
  on tensor factors.
* `LGT.ProductVacuum.mulOp_mem_fermionRegion`: the functions of the state of a site are in the net.

*Odd operators* (`LGT.ProductVacuum.IsOddIn`), such as a single `ψ_x`, are not in the net. They
commute with the even operators of disjoint regions, and those of disjoint regions anticommute; so
`O` commutes with `O' Π`, `Π` the total parity (`LGT.ProductVacuum.IsOddIn.commute_mul_parity`).

The number of states of a site can be infinite. The file mentions no gauge theory and belongs in
QICLean.
-/

open ManyBody LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace ProductVacuum

/-! ### Multiplication by a sign -/

section Sign

variable {X : Type*}

theorem sign_ne_zero' (a : ZMod 2) : sign a ≠ 0 := fun h ↦ by
  have h1 := norm_sign a
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem abs_neg_one_pow_val (a : ZMod 2) : |(-1 : ℝ) ^ a.val| ≤ 1 := by simp

/-- The multiplication by the sign `(-1)^{a(x)}` on `ℓ²(X)`. -/
def signOp (a : X → ZMod 2) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp (fun x ↦ (-1 : ℝ) ^ (a x).val) 1 fun _ ↦ abs_neg_one_pow_val _

theorem signOp_apply (a : X → ZMod 2) (ψ : ℓ²(X, ℂ)) (x : X) :
    signOp a ψ x = sign (a x) * ψ x := by
  rw [signOp, mulOp_apply, sign]
  push_cast
  rfl

theorem signOp_mul (a a' : X → ZMod 2) : signOp a * signOp a' = signOp (a + a') := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change signOp a (signOp a' ψ) x = _
  rw [signOp_apply, signOp_apply, signOp_apply, Pi.add_apply, sign_add, mul_assoc]

theorem signOp_zero : signOp (0 : X → ZMod 2) = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  rw [signOp_apply, Pi.zero_apply, sign_zero, one_mul]
  rfl

theorem signOp_mul_self (a : X → ZMod 2) : signOp a * signOp a = 1 := by
  rw [signOp_mul, show a + a = 0 from funext fun x ↦ CharTwo.add_self_eq_zero (a x), signOp_zero]

/-- The sign as a unit. -/
def signUnit (a : X → ZMod 2) : (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))ˣ :=
  ⟨signOp a, signOp a, signOp_mul_self a, signOp_mul_self a⟩

theorem signOp_ketL2 (a : X → ZMod 2) (y : X) : signOp a (ketL2 y) = sign (a y) • ketL2 y := by
  classical
  refine lp.ext (funext fun x ↦ ?_)
  rw [signOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- The matrix elements between two signs. -/
theorem signOp_mul_mul_apply (a a' : X → ZMod 2) (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (x y : X) :
    (signOp a * O * signOp a') (ketL2 y) x = sign (a x + a' y) * O (ketL2 y) x := by
  change signOp a (O (signOp a' (ketL2 y))) x = _
  rw [signOp_apply, signOp_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sign_add,
    mul_assoc]

theorem ext_ketL2_apply {O O' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : ∀ x y, O (ketL2 y) x = O' (ketL2 y) x) : O = O' :=
  ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ h x y)

/-- An operator commutes with a sign if and only if it preserves the exponent. -/
theorem commute_signOp_iff {a : X → ZMod 2} {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} :
    Commute O (signOp a) ↔ ∀ x y, O (ketL2 y) x ≠ 0 → a x = a y := by
  have h1 (x y : X) : (O * signOp a) (ketL2 y) x = sign (a y) * O (ketL2 y) x := by
    change O (signOp a (ketL2 y)) x = _
    rw [signOp_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have h2 (x y : X) : (signOp a * O) (ketL2 y) x = sign (a x) * O (ketL2 y) x :=
    signOp_apply a _ x
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ ext_ketL2_apply fun x y ↦ ?_⟩
  · have h3 := h1 x y
    rw [h.eq, h2] at h3
    exact sign_injective (mul_right_cancel₀ hxy h3)
  · rw [h1, h2]
    by_cases hxy : O (ketL2 y) x = 0
    · rw [hxy, mul_zero, mul_zero]
    · rw [h x y hxy]

end Sign

/-! ### The net -/

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] (p : 𝔼 → κ → ZMod 2) (r : 𝔼 → 𝔼 → Prop)
  [DecidableRel r]

/-- The number modulo two of pairs of an odd state at a site of `T` and an odd state at a site of
`S` before it. -/
def pairExponent (T S : Finset 𝔼) (x : 𝔼 → κ) : ZMod 2 :=
  ∑ e ∈ T, ∑ e' ∈ S, if r e' e then p e (x e) * p e' (x e') else 0

/-- The exponent of the sign of the exchange of `S` with the other sites. -/
def cutExponent (S : Finset 𝔼) : (𝔼 → κ) → ZMod 2 :=
  pairExponent p r Sᶜ S

omit [Fintype 𝔼] [DecidableEq 𝔼] in
variable {p r} in
theorem pairExponent_congr {T S : Finset 𝔼} {x x' : 𝔼 → κ} (hT : ∀ e ∈ T, x e = x' e)
    (hS : ∀ e ∈ S, x e = x' e) : pairExponent p r T S x = pairExponent p r T S x' :=
  Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun e' he' ↦ by rw [hT e he, hS e' he']

omit [Fintype 𝔼] in
theorem pairExponent_union_left {T T' : Finset 𝔼} (h : Disjoint T T') (S : Finset 𝔼)
    (x : 𝔼 → κ) :
    pairExponent p r (T ∪ T') S x = pairExponent p r T S x + pairExponent p r T' S x :=
  Finset.sum_union h

omit [Fintype 𝔼] in
theorem pairExponent_union_right (T : Finset 𝔼) {S S' : Finset 𝔼} (h : Disjoint S S')
    (x : 𝔼 → κ) :
    pairExponent p r T (S ∪ S') x = pairExponent p r T S x + pairExponent p r T S' x := by
  simp only [pairExponent, Finset.sum_union h, Finset.sum_add_distrib]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
variable {p r} in
/-- The pairs between two disjoint sets in both orders give the product of the parities. -/
theorem pairExponent_add_pairExponent (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) {S T : Finset 𝔼}
    (h : Disjoint S T) (x : 𝔼 → κ) : pairExponent p r T S x + pairExponent p r S T x =
      (∑ e ∈ T, p e (x e)) * ∑ e ∈ S, p e (x e) := by
  have h1 : pairExponent p r S T x =
      ∑ e ∈ T, ∑ e' ∈ S, if r e e' then p e (x e) * p e' (x e') else 0 := by
    rw [pairExponent, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ by rw [mul_comm]
  rw [h1, pairExponent, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e' he' ↦
    hr.ite_add_ite (fun h' ↦ Finset.disjoint_left.1 h he' (by rwa [← h'])) _ _

/-- The algebra of a region of the net of the even operators of fermions. -/
def fermionRegion (S : Finset 𝔼) : Subalgebra ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  ((configNet 𝔼 κ).region S).comap (conjAlgEquiv ℂ (signUnit (cutExponent p r S))).toAlgHom ⊓
    Subalgebra.centralizer ℂ {signOp (parity (X := fun _ : 𝔼 ↦ κ) p)}

variable {p r}

theorem mem_fermionRegion {S : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} :
    O ∈ fermionRegion p r S ↔
      signOp (cutExponent p r S) * O * signOp (cutExponent p r S) ∈ (configNet 𝔼 κ).region S ∧
        Commute O (signOp (parity (X := fun _ : 𝔼 ↦ κ) p)) := by
  rw [fermionRegion, Algebra.mem_inf]
  refine and_congr Iff.rfl ?_
  rw [Subalgebra.mem_centralizer_iff]
  exact ⟨fun h ↦ (h _ rfl).symm, fun h ↦ by rintro _ rfl; exact h.eq.symm⟩

/-- **The regions in terms of matrix elements.** -/
theorem mem_fermionRegion_iff {S : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} :
    O ∈ fermionRegion p r S ↔
      ((∀ x y : 𝔼 → κ, (∃ e ∉ S, x e ≠ y e) → O (ketL2 y) x = 0) ∧
      ∀ x y x' y' : 𝔼 → κ, (∀ e ∈ S, x e = x' e) → (∀ e ∈ S, y e = y' e) →
        (∀ e ∉ S, x e = y e) → (∀ e ∉ S, x' e = y' e) →
        sign (cutExponent p r S x + cutExponent p r S y) * O (ketL2 y) x =
          sign (cutExponent p r S x' + cutExponent p r S y') * O (ketL2 y') x') ∧
      ∀ x y, O (ketL2 y) x ≠ 0 →
        parity (X := fun _ : 𝔼 ↦ κ) p x = parity (X := fun _ : 𝔼 ↦ κ) p y := by
  have h0 (a : ZMod 2) : sign a ≠ 0 := fun h ↦ by simpa [h] using norm_sign a
  rw [mem_fermionRegion, commute_signOp_iff, mem_configNet_region_iff]
  simp only [signOp_mul_mul_apply, mul_eq_zero, h0, false_or]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- Conjugation with a sign that does not depend on the sites of `S`, up to a function of the sites
of `S`. -/
private theorem sign_conj_mem {S : Finset 𝔼} {a : (𝔼 → κ) → ZMod 2}
    (ha : ∀ x x' : 𝔼 → κ, (∀ e ∈ S, x e = x' e) → a x = a x')
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ (configNet 𝔼 κ).region S) :
    signOp a * O * signOp a ∈ (configNet 𝔼 κ).region S := by
  rw [mem_configNet_region_iff] at hO ⊢
  refine ⟨fun x y h ↦ by rw [signOp_mul_mul_apply, hO.1 x y h, mul_zero],
    fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
  rw [signOp_mul_mul_apply, signOp_mul_mul_apply, hO.2 x y x' y' h1 h2 h3 h4, ha x x' h1,
    ha y y' h2]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- Conjugation with a sign that the operator preserves. -/
private theorem sign_conj_eq {a : (𝔼 → κ) → ZMod 2} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (h : ∀ x y, O (ketL2 y) x ≠ 0 → a x = a y) : signOp a * O * signOp a = O := by
  rw [← (commute_signOp_iff.2 h).eq, mul_assoc, signOp_mul_self, mul_one]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
private theorem sign_conj_add (a a' : (𝔼 → κ) → ZMod 2) (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    signOp (a + a') * O * signOp (a + a') = signOp a' * (signOp a * O * signOp a) * signOp a' := by
  rw [← signOp_mul a a']
  nth_rw 1 [signOp_mul a a', add_comm, ← signOp_mul]
  simp only [mul_assoc]

theorem fermionRegion_mono : Monotone (fermionRegion p r) := fun S S' h O hO ↦ by
  rw [mem_fermionRegion] at hO ⊢
  refine ⟨?_, hO.2⟩
  obtain ⟨T, hT⟩ : ∃ T, T = S' \ S := ⟨_, rfl⟩
  have hST : Disjoint S T := hT ▸ Finset.disjoint_sdiff
  have hS' : S' = S ∪ T := by rw [hT, Finset.union_sdiff_of_subset h]
  have hc : Sᶜ = S'ᶜ ∪ T := by
    ext e
    have := @h e
    rw [hT, Finset.mem_compl, Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
    tauto
  have hd : Disjoint S'ᶜ T := Finset.disjoint_left.2 fun e h1 h2 ↦
    Finset.mem_compl.1 h1 (hS' ▸ Finset.mem_union_right _ h2)
  have h1 : cutExponent p r S' =
      cutExponent p r S + pairExponent p r S'ᶜ T + pairExponent p r T S := by
    funext x
    rw [Pi.add_apply, Pi.add_apply, cutExponent, cutExponent, hc,
      pairExponent_union_left p r hd S x]
    nth_rw 2 [hS']
    rw [pairExponent_union_right p r _ hST x]
    linear_combination -(CharTwo.add_self_eq_zero (pairExponent p r T S x))
  rw [h1, sign_conj_add, sign_conj_add]
  refine sign_conj_mem (fun x x' hx ↦ pairExponent_congr
    (fun e he ↦ hx e (hS' ▸ Finset.mem_union_right _ he)) fun e he ↦ hx e (h he)) ?_
  rw [sign_conj_eq]
  · exact (configNet 𝔼 κ).mono h hO.1
  · intro x y hxy
    have h2 : ∀ e ∉ S, x e = y e := fun e he ↦ by_contra fun hne ↦
      hxy ((mem_configNet_region_iff.1 hO.1).1 x y ⟨e, he, hne⟩)
    exact pairExponent_congr
      (fun e he ↦ h2 e fun h3 ↦ Finset.mem_compl.1 he (h h3))
      fun e he ↦ h2 e (Finset.disjoint_right.1 hST he)

/-- One sign for two disjoint sets `S` and `S'`: up to the product of the parities of `S` and `S'`
it is the sign of the exchange of `S'`, up to signs that do not depend on the two sets. -/
private theorem exists_common_sign (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r)
    {S S' : Finset 𝔼} (h : Disjoint S S') : ∃ a : (𝔼 → κ) → ZMod 2,
      (∀ O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
        signOp (cutExponent p r S) * O * signOp (cutExponent p r S) ∈ (configNet 𝔼 κ).region S →
        signOp a * O * signOp a ∈ (configNet 𝔼 κ).region S) ∧
      ∀ O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
        signOp (cutExponent p r S') * O * signOp (cutExponent p r S') ∈
          (configNet 𝔼 κ).region S' →
        ∃ O₁ ∈ (configNet 𝔼 κ).region S',
          signOp a * O * signOp a =
            signOp (fun x ↦ (∑ e ∈ S', p e (x e)) * ∑ e ∈ S, p e (x e)) * O₁ *
              signOp fun x ↦ (∑ e ∈ S', p e (x e)) * ∑ e ∈ S, p e (x e) := by
  set R : Finset 𝔼 := (S ∪ S')ᶜ with hR
  have hRS : Disjoint R S := Finset.disjoint_left.2 fun e h1 h2 ↦
    Finset.mem_compl.1 h1 (Finset.mem_union_left _ h2)
  have hRS' : Disjoint R S' := Finset.disjoint_left.2 fun e h1 h2 ↦
    Finset.mem_compl.1 h1 (Finset.mem_union_right _ h2)
  have hc : Sᶜ = R ∪ S' := by
    ext e
    have : e ∈ S → e ∉ S' := fun h' ↦ Finset.disjoint_left.1 h h'
    rw [hR, Finset.mem_compl, Finset.mem_union, Finset.mem_compl, Finset.mem_union]
    tauto
  have hc' : S'ᶜ = R ∪ S := by
    ext e
    have : e ∈ S → e ∉ S' := fun h' ↦ Finset.disjoint_left.1 h h'
    rw [hR, Finset.mem_compl, Finset.mem_union, Finset.mem_compl, Finset.mem_union]
    tauto
  -- a sign that does not depend on the sites of the region drops out
  have key {A T T' : Finset 𝔼} (hT : Disjoint T A) (hT' : Disjoint T' A)
      {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ (configNet 𝔼 κ).region A) :
      signOp (pairExponent p r T T') * O * signOp (pairExponent p r T T') = O :=
    sign_conj_eq fun x y hxy ↦ by
      have h2 : ∀ e ∉ A, x e = y e := fun e he ↦ by_contra fun hne ↦
        hxy ((mem_configNet_region_iff.1 hO).1 x y ⟨e, he, hne⟩)
      exact pairExponent_congr (fun e he ↦ h2 e (Finset.disjoint_left.1 hT he))
        fun e he ↦ h2 e (Finset.disjoint_left.1 hT' he)
  refine ⟨cutExponent p r S + pairExponent p r R S', fun O hO ↦ ?_, fun O hO ↦ ⟨_, hO, ?_⟩⟩
  · rw [sign_conj_add, key hRS h.symm hO]
    exact hO
  · have h3 : cutExponent p r S + pairExponent p r R S' =
        cutExponent p r S' + pairExponent p r R S +
          fun x ↦ (∑ e ∈ S', p e (x e)) * ∑ e ∈ S, p e (x e) := by
      funext x
      rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, cutExponent, cutExponent, hc, hc',
        pairExponent_union_left p r hRS' S x, pairExponent_union_left p r hRS S' x,
        ← pairExponent_add_pairExponent hr h x]
      linear_combination -(CharTwo.add_self_eq_zero (pairExponent p r S S' x))
    rw [h3, sign_conj_add, sign_conj_add, key hRS' h hO]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
private theorem conj_signOp_mul (a : (𝔼 → κ) → ZMod 2)
    (O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    signOp a * (O * O') * signOp a = (signOp a * O * signOp a) * (signOp a * O' * signOp a) := by
  have h1 := signOp_mul_self a
  calc _ = signOp a * O * 1 * O' * signOp a := by rw [mul_one]; simp only [mul_assoc]
    _ = _ := by rw [← h1]; simp only [mul_assoc]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
private theorem conj_signOp_injective (a : (𝔼 → κ) → ZMod 2)
    {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (h : signOp a * O * signOp a = signOp a * O' * signOp a) : O = O' :=
  (conjAlgEquiv ℂ (signUnit a)).injective h

/-- The sum of the parities outside `S` does not change under an operator on the sites of `S`. -/
private theorem sum_eq_of_apply_ne_zero {S : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ (configNet 𝔼 κ).region S) {x y : 𝔼 → κ} (hxy : O (ketL2 y) x ≠ 0)
    {T : Finset 𝔼} (hT : Disjoint T S) : ∑ e ∈ T, p e (x e) = ∑ e ∈ T, p e (y e) :=
  Finset.sum_congr rfl fun e he ↦ by
    rw [by_contra fun hne ↦ hxy ((mem_configNet_region_iff.1 hO).1 x y
      ⟨e, Finset.disjoint_left.1 hT he, fun h ↦ hne h⟩)]

/-- **An even operator of `S'` commutes with every operator on `S` up to the sign of the exchange**,
even or odd. -/
theorem commute_of_sign_conj_mem (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r)
    {S S' : Finset 𝔼} (h : Disjoint S S') {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : signOp (cutExponent p r S) * O * signOp (cutExponent p r S) ∈ (configNet 𝔼 κ).region S)
    (hO' : O' ∈ fermionRegion p r S') : Commute O O' := by
  obtain ⟨a, ha, ha'⟩ := exists_common_sign hr h
  have hpar := (mem_fermionRegion_iff.1 hO').2
  obtain ⟨O₁, h1, h2⟩ := ha' O' (mem_fermionRegion.1 hO').1
  have h3 : signOp (fun x ↦ (∑ e ∈ S', p e (x e)) * ∑ e ∈ S, p e (x e)) * O₁ *
      signOp (fun x ↦ (∑ e ∈ S', p e (x e)) * ∑ e ∈ S, p e (x e)) = O₁ :=
    sign_conj_eq fun x y hxy ↦ by
      have h4 : O' (ketL2 y) x ≠ 0 := fun h0 ↦ hxy (by
        have h5 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x) h2
        simp only [signOp_mul_mul_apply, h0, mul_zero] at h5
        exact (mul_eq_zero.1 h5.symm).resolve_left (sign_ne_zero' _))
      have h5 := hpar x y h4
      rw [parity, parity, ← Finset.sum_add_sum_compl S', ← Finset.sum_add_sum_compl S',
        sum_eq_of_apply_ne_zero h1 hxy disjoint_compl_left] at h5
      simp only [sum_eq_of_apply_ne_zero h1 hxy h, add_right_cancel h5]
  rw [h3] at h2
  have h4 := (configNet 𝔼 κ).commute_of_disjoint h (ha O hO) (h2 ▸ h1)
  refine conj_signOp_injective a ?_
  rw [conj_signOp_mul, conj_signOp_mul, h4.eq]

theorem commute_of_mem_fermionRegion (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r)
    {S S' : Finset 𝔼} (h : Disjoint S S') {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ fermionRegion p r S) (hO' : O' ∈ fermionRegion p r S') : Commute O O' :=
  commute_of_sign_conj_mem hr h (mem_fermionRegion.1 hO).1 hO'

/-- **The net of the even operators of fermions** for the parities `p` of the states of the sites
and an order `r` of the sites with odd states. -/
def fermionNet (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) :
    LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) where
  region := fermionRegion p r
  mono := fermionRegion_mono
  commute_of_disjoint _ _ h _ hO _ hO' := commute_of_mem_fermionRegion hr h hO hO'

/-- An operator of the region `S` does not change the states of the sites outside `S`. -/
theorem apply_eq_zero_of_mem_fermionRegion {S : Finset 𝔼}
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ fermionRegion p r S) {x y : 𝔼 → κ}
    (h : ∃ e ∉ S, x e ≠ y e) : O (ketL2 y) x = 0 :=
  (mem_fermionRegion_iff.1 hO).1.1 x y h

/-- The matrix elements of the adjoint. -/
theorem star_ketL2_apply {X : Type*} (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (x y : X) :
    star O (ketL2 y) x = star (O (ketL2 x) y) := by
  rw [← inner_ketL2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_ketL2]
  rfl

/-- **The regions are closed under the adjoint.** -/
theorem star_mem_fermionRegion {S : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ fermionRegion p r S) : star O ∈ fermionRegion p r S := by
  have hs (a : ZMod 2) : star (sign a) = sign a := by simp [sign]
  rw [mem_fermionRegion_iff] at hO ⊢
  simp only [star_ketL2_apply]
  refine ⟨⟨fun x y ⟨e, he, hne⟩ ↦ ?_, fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩, fun x y h ↦ ?_⟩
  · rw [hO.1.1 y x ⟨e, he, hne.symm⟩, star_zero]
  · have h5 := congrArg star (hO.1.2 y x y' x' h2 h1 (fun e he ↦ (h3 e he).symm)
      fun e he ↦ (h4 e he).symm)
    rwa [star_mul', star_mul', hs, hs, add_comm, add_comm (cutExponent p r S y')] at h5
  · exact (hO.2 y x fun h0 ↦ h (by rw [h0, star_zero])).symm

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- The functions of the state of a site are operators of the site. -/
theorem mulOp_mem_configNet {S : Finset 𝔼} {g : (𝔼 → κ) → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C)
    (h : ∀ x x' : 𝔼 → κ, (∀ e ∈ S, x e = x' e) → g x = g x') :
    mulOp g C hg ∈ (configNet 𝔼 κ).region S := by
  classical
  rw [mem_configNet_region_iff]
  refine ⟨fun x y ⟨e, _, he⟩ ↦ ?_, fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
  · rw [mulOp_apply, ketL2_apply, ite_eq_right fun h' ↦ he (by rw [h']), mul_zero]
  · rw [mulOp_apply, mulOp_apply, h x x' h1, ketL2_apply, ketL2_apply]
    congr 1
    refine if_congr ⟨fun h5 ↦ funext fun e ↦ ?_, fun h5 ↦ funext fun e ↦ ?_⟩ rfl rfl
    · by_cases he : e ∈ S
      · rw [← h1 e he, ← h2 e he, h5]
      · exact h4 e he
    · by_cases he : e ∈ S
      · rw [h1 e he, h2 e he, h5]
      · exact h3 e he

theorem mulOp_mem_fermionRegion {S : Finset 𝔼} {g : (𝔼 → κ) → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C)
    (h : ∀ x x' : 𝔼 → κ, (∀ e ∈ S, x e = x' e) → g x = g x') :
    mulOp g C hg ∈ fermionRegion p r S := by
  have h1 (x y : 𝔼 → κ) (hxy : mulOp g C hg (ketL2 y) x ≠ 0) : x = y := by
    rw [mulOp_apply, ketL2_apply] at hxy
    exact by_contra fun hne ↦ hxy (by rw [ite_eq_right hne, mul_zero])
  rw [mem_fermionRegion]
  refine ⟨?_, commute_signOp_iff.2 fun x y hxy ↦ by rw [h1 x y hxy]⟩
  rw [sign_conj_eq fun x y hxy ↦ by rw [h1 x y hxy]]
  exact mulOp_mem_configNet hg h

/-! ### Odd operators -/

variable (p r) in
/-- **An odd operator of the fermions in `S`**, strings included, such as `ψ_x` for `x` in `S` or
the product of an odd number of such operators: it anticommutes with the total parity `Π`, and `O Π`
is an operator on the sites of `S` up to the sign of the exchange of `S` with the other sites. -/
structure IsOddIn (S : Finset 𝔼) (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop where
  /-- `O Π` is an operator on `S`, up to the sign of the exchange. -/
  sign_conj_mem : signOp (cutExponent p r S) * (O * signOp (parity (X := fun _ : 𝔼 ↦ κ) p)) *
    signOp (cutExponent p r S) ∈ (configNet 𝔼 κ).region S
  /-- The operator changes the parity. -/
  parity_mul : signOp (parity (X := fun _ : 𝔼 ↦ κ) p) * O =
    -(O * signOp (parity (X := fun _ : 𝔼 ↦ κ) p))

namespace IsOddIn

local notation "𝐏" => signOp (parity (X := fun _ : 𝔼 ↦ κ) p)

variable {S S' : Finset 𝔼} {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

theorem apply_eq (h : IsOddIn p r S O) {x y : 𝔼 → κ} (hxy : (O * 𝐏) (ketL2 y) x ≠ 0) :
    parity (X := fun _ : 𝔼 ↦ κ) p x = parity (X := fun _ : 𝔼 ↦ κ) p y + 1 := by
  have h1 : 𝐏 * (O * 𝐏) * 𝐏 = -(O * 𝐏) := by
    rw [← mul_assoc, h.parity_mul, neg_mul, neg_mul, mul_assoc O, signOp_mul_self, mul_one]
  have h2 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x) h1
  simp only [signOp_mul_mul_apply] at h2
  have h3 : (-(O * 𝐏)) (ketL2 y) x = -((O * 𝐏) (ketL2 y) x) := rfl
  rw [h3, ← neg_one_mul] at h2
  have h4 := mul_right_cancel₀ hxy h2
  rw [← sign_one] at h4
  have h5 := sign_injective h4
  linear_combination h5 - CharTwo.add_self_eq_zero (parity (X := fun _ : 𝔼 ↦ κ) p y)

/-- `O Π` does not change the states of the sites outside `S`. -/
theorem mul_apply_eq_zero (h : IsOddIn p r S O) {x y : 𝔼 → κ} (hxy : ∃ e ∉ S, x e ≠ y e) :
    (O * 𝐏) (ketL2 y) x = 0 := by
  have h1 := (mem_configNet_region_iff.1 h.sign_conj_mem).1 x y hxy
  rw [signOp_mul_mul_apply] at h1
  exact (mul_eq_zero.1 h1).resolve_left (sign_ne_zero' _)

/-- An odd operator does not change the states of the sites outside `S`. -/
theorem apply_eq_zero (h : IsOddIn p r S O) {x y : 𝔼 → κ} (hxy : ∃ e ∉ S, x e ≠ y e) :
    O (ketL2 y) x = 0 := by
  have h1 := h.mul_apply_eq_zero hxy
  change O (𝐏 (ketL2 y)) x = 0 at h1
  rw [signOp_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (sign_ne_zero' _)

/-- **An odd operator commutes with the even operators of disjoint regions.** -/
theorem commute_even (h : IsOddIn p r S O) (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r)
    (hS : Disjoint S S') (hO' : O' ∈ fermionRegion p r S') :
    Commute O O' ∧ Commute (O * 𝐏) O' := by
  have h1 := commute_of_sign_conj_mem hr hS h.sign_conj_mem hO'
  refine ⟨?_, h1⟩
  have h2 := h1.mul_left (mem_fermionRegion.1 hO').2.symm
  rwa [mul_assoc, signOp_mul_self, mul_one] at h2

/-- **Odd operators of disjoint regions anticommute**, so `O` commutes with `O' Π`. -/
theorem commute_mul_parity (h : IsOddIn p r S O) (h' : IsOddIn p r S' O')
    (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) (hS : Disjoint S S') : Commute O (O' * 𝐏) := by
  obtain ⟨a, ha, ha'⟩ := exists_common_sign hr hS
  have h1 := ha _ h.sign_conj_mem
  obtain ⟨X₁, h2, h3⟩ := ha' _ h'.sign_conj_mem
  set B₁ := signOp a * (O * 𝐏) * signOp a with hB₁
  set c : (𝔼 → κ) → ZMod 2 := fun x ↦ ∑ e ∈ S, p e (x e) with hc
  -- the sign of the product of the parities gives the parity of `S`
  have h4 : signOp a * (O' * 𝐏) * signOp a = X₁ * signOp c := by
    rw [h3]
    refine ext_ketL2_apply fun x y ↦ ?_
    have h5 : (X₁ * signOp c) (ketL2 y) x = sign (c y) * X₁ (ketL2 y) x := by
      change X₁ (signOp c (ketL2 y)) x = _
      rw [signOp_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [signOp_mul_mul_apply, h5]
    by_cases hxy : X₁ (ketL2 y) x = 0
    · rw [hxy, mul_zero, mul_zero]
    have h6 : (O' * 𝐏) (ketL2 y) x ≠ 0 := fun h0 ↦ hxy (by
      have h7 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x) h3
      simp only [signOp_mul_mul_apply, h0, mul_zero] at h7
      exact (mul_eq_zero.1 h7.symm).resolve_left (sign_ne_zero' _))
    have h7 := h'.apply_eq h6
    rw [parity, parity, ← Finset.sum_add_sum_compl S', ← Finset.sum_add_sum_compl S',
      sum_eq_of_apply_ne_zero h2 hxy disjoint_compl_left] at h7
    have h8 : ∑ e ∈ S', p e (x e) = ∑ e ∈ S', p e (y e) + 1 := by linear_combination h7
    congr 2
    simp only [h8, sum_eq_of_apply_ne_zero h2 hxy hS, hc]
    linear_combination CharTwo.add_self_eq_zero
      ((∑ e ∈ S', p e (y e)) * ∑ e ∈ S, p e (y e))
  have h5 : B₁ * signOp c = -(signOp c * B₁) := by
    refine ext_ketL2_apply fun x y ↦ ?_
    have h5 : (B₁ * signOp c) (ketL2 y) x = sign (c y) * B₁ (ketL2 y) x := by
      change B₁ (signOp c (ketL2 y)) x = _
      rw [signOp_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have h6 : (-(signOp c * B₁)) (ketL2 y) x = -(sign (c x) * B₁ (ketL2 y) x) :=
      congrArg Neg.neg (signOp_apply c _ x)
    rw [h5, h6]
    by_cases hxy : B₁ (ketL2 y) x = 0
    · rw [hxy, mul_zero, mul_zero, neg_zero]
    have h7 : (O * 𝐏) (ketL2 y) x ≠ 0 := fun h0 ↦ hxy (by
      rw [hB₁, signOp_mul_mul_apply, h0, mul_zero])
    have h8 := h.apply_eq h7
    rw [parity, parity, ← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S,
      sum_eq_of_apply_ne_zero h1 hxy disjoint_compl_left] at h8
    have h9 : c x = c y + 1 := by simp only [hc]; linear_combination h8
    rw [h9, sign_add, sign_one]
    ring
  have h6 := (configNet 𝔼 κ).commute_of_disjoint hS h1 h2
  have h7 : (O * 𝐏) * (O' * 𝐏) = -((O' * 𝐏) * (O * 𝐏)) := by
    refine conj_signOp_injective a ?_
    rw [mul_neg, neg_mul, conj_signOp_mul a (O * 𝐏), conj_signOp_mul a (O' * 𝐏), h4,
      ← hB₁, ← mul_assoc, h6.eq, mul_assoc, h5, mul_neg, mul_assoc]
  -- cancel the parity
  have h8 : (O * 𝐏) * (O' * 𝐏) = -(O * O') := by
    rw [mul_assoc, ← mul_assoc (𝐏) O', h'.parity_mul, neg_mul, mul_assoc O', signOp_mul_self,
      mul_one, mul_neg]
  have h9 : (O' * 𝐏) * (O * 𝐏) = -(O' * O) := by
    rw [mul_assoc, ← mul_assoc (𝐏) O, h.parity_mul, neg_mul, mul_assoc O, signOp_mul_self,
      mul_one, mul_neg]
  rw [h8, h9, neg_neg] at h7
  change O * (O' * 𝐏) = O' * 𝐏 * O
  rw [← mul_assoc, mul_assoc O', h.parity_mul, mul_neg, ← mul_assoc, ← neg_mul, ← h7, neg_neg]

end IsOddIn

end ProductVacuum

end LGT

end
