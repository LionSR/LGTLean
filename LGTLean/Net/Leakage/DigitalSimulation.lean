/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Adjoint
import LGTLean.Net.Leakage.StrongLimit
import LGTLean.Net.ProductFormula.DiagonalCommutator

/-!
# The total error of a digital simulation of an unbounded Hamiltonian

Let `H = ∑_i D_i + ∑_a T_a` on the square-summable functions of a set of configurations, where the
`D_i` are real functions of the configuration, in general unbounded, and the `T_a` are bounded
symmetric operators. A digital simulation makes two errors.

* *Truncation.* Finitely many heights `f_j` of the configurations, such as the electric fluxes of
  the links, are cut off at `Λ = k + m`: every `T_a` is replaced by `P_a T_a P_a`, with `P_a` the
  projection onto heights at most `Λ` for the heights that `T_a` changes.
* *Product formula.* The terms are grouped into parts `H_κ`, and the evolution of the truncated
  Hamiltonian is replaced by `N` steps of a product formula
  `𝒮(t) = ∏_j e^{-it a_j H_{κ_j}}` of order `p`.

For a state `x` of heights at most `k`,

`‖e^{-itH} x - 𝒮(t/N)^N x‖ ≤ (B + C |t|^{p+1} / N^p) ‖x‖`

(`ManyBody.IsGeneratedBy.norm_sub_formula_pow_le`), where `B` is the truncation error
`√n (χ|t|)^{m+1}/(m+1)! + n (χ|t|)^{m+2}/(m+2)!` for `n` heights and

`C = c^{p+1}/(p+1) p! (2(g + δ))^p ∑_a c_a`.

Here `c` bounds the sums of `|a_j|` over each part, `c_a` is the norm of `T_a`, `g` bounds the total
norm of the terms that do not commute with a given one and `δ` the commutators of the `D_i` with it:
`d_i` is the largest change of `D_i` under one term within the cutoff, and `δ` bounds the sum of
`d_i` over the `D_i` that a given term changes. The norms of the `D_i` within the cutoff do not
enter. For `D = l²`, `|l| ≤ Λ`, with a charge `l ∈ ℤ` changed by at most one, one has `d = 2Λ - 1`,
while the norm is `Λ²`.

*Choice of the parameters* (`ManyBody.IsGeneratedBy.norm_sub_formula_pow_le_of_le`): the error is at
most `ε ‖x‖` if
`m + 1 ≥ e² χ |t|`, `m + 1 ≥ log(4 n / ε)` and `N ≥ (2 C |t|^{p+1} / ε)^{1/p}`.

*Structure.* The two contributions are the separate theorems
`ManyBody.IsGeneratedBy.truncation_terms` and
`ManyBody.ChargeTerms.norm_sub_formula_pow_le`, the second for the unitary group of the truncated
Hamiltonian; the total error is their sum by the triangle inequality, and further errors, such as
the violation of a conservation law, are added in the same way.

These statements mention no gauge theory and belong in QICLean.

*Unbounded diagonal terms.* No boundedness of the `D_i` is assumed, not even within the cutoff. The
estimate is first proved for bounded ones
(`ManyBody.ChargeTerms.norm_sub_formula_pow_le_of_bounded`), then for the `D_i` clipped to
`[-R, R]`, whose changes `d_i` are not larger; as `R → ∞` the unitary groups converge strongly
(`LGTLean.Net.Leakage.StrongLimit`).

*Sources.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`,
section `sec:boson_fermion_trotter`, lines 1187–1380, combine truncation and product formulas for
bosons coupled to fermions, with asymptotic bounds; for lattice gauge theories they use another
algorithm (section `sec:sim_LGT`, lines 1095–1150). Childs, Su, Tran, Wiebe and Zhu,
arXiv:1912.08854, `theory.tex`, lines 268–291, for the product formula. The explicit total bound,
for any order and without the norms of the `D_i`, is in neither.
-/

open LGT ProductFormula
open scoped lp Nat

noncomputable section

namespace ManyBody

variable {κ M τ I ι K : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- **Diagonal terms, and local terms that change few of them.** The operators `D i` multiply by
real functions `ω i` of the configuration; the symmetric operators `T a`, of norm at most `c a`,
change `ω i` only if `a ∈ r i`; two terms commute and change no `ω i` and no height `f j` in common,
unless they are related by `rel`. The heights `f j` are raised by at most one, only by the terms in
`s j`. -/
structure ChargeTerms (b : Module.Basis κ ℂ M) (D : I → Module.End ℂ M) (T : τ → Module.End ℂ M)
    (c : τ → ℝ) (ω : I → κ → ℝ) (r : I → Finset τ) (f : ι → κ → ℕ) (s : ι → Finset τ)
    (rel : τ → τ → Prop) : Prop where
  /-- The diagonal terms. -/
  diag : ∀ i k, D i (b k) = (ω i k : ℂ) • b k
  /-- The bounds are nonnegative. -/
  nonneg : ∀ a, 0 ≤ c a
  /-- The terms are bounded. -/
  bounded : ∀ a, IsL2Bounded b (T a) (c a)
  /-- The terms are symmetric. -/
  symm : ∀ a x y, basisInner b (T a x) y = basisInner b x (T a y)
  /-- A term changes only the energies to which it belongs. -/
  energy_eq : ∀ i a, a ∉ r i → ∀ k j, b.repr (T a (b k)) j ≠ 0 → ω i j = ω i k
  /-- The heights. -/
  height : ∀ i, IsHeight b T (f i) (s i)
  /-- Unrelated terms commute. -/
  commute : ∀ a a', ¬rel a a' → Commute (T a) (T a')
  /-- Unrelated terms change no energy in common. -/
  notMem_energy : ∀ a a', ¬rel a a' → ∀ i, a ∈ r i → a' ∉ r i
  /-- Unrelated terms change no height in common. -/
  notMem_height : ∀ a a', ¬rel a a' → ∀ i, a ∈ s i → a' ∉ s i

/-- **Energies that depend on integer charges**: `ω_i = F_i(q_i)` for charges `q_i ∈ ℤ` of the
configuration, which the term `T a` changes by at most one, and only if `a ∈ r i`. -/
structure IntegerCharges (b : Module.Basis κ ℂ M) (T : τ → Module.End ℂ M) (ω : I → κ → ℝ)
    (q : I → κ → ℤ) (F : I → ℤ → ℝ) (r : I → Finset τ) : Prop where
  /-- The energies are functions of the charges. -/
  eq_charge : ∀ i k, ω i k = F i (q i k)
  /-- Charges change by at most one. -/
  charge_le : ∀ i a k j, b.repr (T a (b k)) j ≠ 0 → |q i j - q i k| ≤ 1
  /-- A term changes only the charges to which it belongs. -/
  charge_eq : ∀ i a, a ∉ r i → ∀ k j, b.repr (T a (b k)) j ≠ 0 → q i j = q i k

/-- A term changes the energy `F_i(q_i)` by at most as much as a step of `q_i` by one does, here
within a set `p` of configurations. -/
theorem IntegerCharges.abs_sub_le {T : τ → Module.End ℂ M} {ω : I → κ → ℝ} {q : I → κ → ℤ}
    {F : I → ℤ → ℝ} {r : I → Finset τ} (h : IntegerCharges b T ω q F r) {p : κ → Prop} {d : I → ℝ}
    (hd0 : ∀ i, 0 ≤ d i)
    (hd : ∀ i j k, p j → p k → q i j = q i k + 1 → |ω i j - ω i k| ≤ d i) (i : I) (a : τ) {j k : κ}
    (hj : p j) (hk : p k) (hjk : b.repr (T a (b k)) j ≠ 0) : |ω i j - ω i k| ≤ d i := by
  have h1 := abs_le.1 (h.charge_le i a k j hjk)
  rcases (by omega : q i j = q i k ∨ q i j = q i k + 1 ∨ q i k = q i j + 1) with h2 | h2 | h2
  · rw [h.eq_charge, h.eq_charge, h2, sub_self, abs_zero]; exact hd0 i
  · exact hd i j k hj hk h2
  · rw [abs_sub_comm]; exact hd i k j hk hj h2

namespace ChargeTerms

variable {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω : I → κ → ℝ}
  {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ}
  {rel : τ → τ → Prop}

/-- The sum of all terms is a diagonal operator plus bounded terms. -/
theorem isDiagonalAddTerms [Fintype τ] (h : ChargeTerms b D T c ω r f s rel) [Fintype I] :
    IsDiagonalAddTerms b (∑ i, D i + ∑ a, T a) (fun k ↦ ∑ i, ω i k) T c where
  apply_basis k := by
    simp only [LinearMap.add_apply, LinearMap.sum_apply, h.diag, Finset.sum_smul,
      Complex.ofReal_sum]
  nonneg := h.nonneg
  bounded := h.bounded
  symm := h.symm

/-- The matrix elements of a symmetric term. -/
theorem repr_ne_zero_symm (h : ChargeTerms b D T c ω r f s rel) {a : τ} {k j : κ}
    (hj : b.repr (T a (b k)) j ≠ 0) : b.repr (T a (b j)) k ≠ 0 := by
  have h1 := h.symm a (b j) (b k)
  rw [basisInner_basis_left, ← star_basisInner, basisInner_basis_left] at h1
  rw [← h1, star_ne_zero] at hj
  exact hj

/-- A term preserves the heights to which it does not belong. -/
theorem height_eq (h : ChargeTerms b D T c ω r f s rel) {i : ι} {a : τ} (ha : a ∉ s i)
    {k j : κ} (hj : b.repr (T a (b k)) j ≠ 0) : f i j = f i k :=
  le_antisymm ((h.height i).le_of_notMem a ha k j hj)
    ((h.height i).le_of_notMem a ha j k (h.repr_ne_zero_symm hj))

/-- The terms are truncated where they change a height, and preserve the window. -/
theorem repr_truncated_ne_zero (h : ChargeTerms b D T c ω r f s rel)
    {L : ℕ} [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] (t : Finset τ) {k j : κ}
    (hk : ∀ i, f i k ≤ L)
    (hj : b.repr ((∑ a ∈ t, cutoffEnd b (fun j ↦ ∀ i, a ∈ s i → f i j ≤ L) * T a *
      cutoffEnd b fun j ↦ ∀ i, a ∈ s i → f i j ≤ L) (b k)) j ≠ 0) : ∀ i, f i j ≤ L := fun i ↦ by
  obtain ⟨a, -, ha⟩ := IsDiagonalAddTerms.repr_sum_ne_zero hj
  rw [repr_cutoffEnd_mul_mul] at ha
  split_ifs at ha with hj' hk'
  · by_cases hi : a ∈ s i
    · exact hj' i hi
    · exact ((h.height i).le_of_notMem a hi k j ha).trans (hk i)
  · exact absurd rfl ha
  · exact absurd rfl ha

variable (L : ℕ) [DecidablePred fun j ↦ ∀ i, f i j ≤ L]

/-- **Truncated terms**: for unrelated terms, the truncation of the product is the product of the
truncations. -/
theorem cutoff_mul_cutoff (h : ChargeTerms b D T c ω r f s rel) {a a' : τ}
    (haa : ∀ i, a ∈ s i → a' ∉ s i) :
    (cutoffEnd b (fun j ↦ ∀ i, f i j ≤ L) * T a * cutoffEnd b fun j ↦ ∀ i, f i j ≤ L) *
      (cutoffEnd b (fun j ↦ ∀ i, f i j ≤ L) * T a' * cutoffEnd b fun j ↦ ∀ i, f i j ≤ L) =
      cutoffEnd b (fun j ↦ ∀ i, f i j ≤ L) * (T a * T a') *
        cutoffEnd b fun j ↦ ∀ i, f i j ≤ L := by
  classical
  let p : κ → Prop := fun j ↦ ∀ i, f i j ≤ L
  let : DecidablePred p := ‹DecidablePred fun j ↦ ∀ i, f i j ≤ L›
  change (cutoffEnd b p * T a * cutoffEnd b p) * (cutoffEnd b p * T a' * cutoffEnd b p) =
    cutoffEnd b p * (T a * T a') * cutoffEnd b p
  refine b.ext fun k ↦ ?_
  simp only [mul_apply_eq_comp, cutoffEnd_basis]
  by_cases hk : p k
  swap
  · simp [hk]
  rw [ite_eq_left hk]
  set y := T a' (b k) with hy
  have hidem : ∀ z, cutoffEnd b p (cutoffEnd b p z) = cutoffEnd b p z := fun z ↦ by
    rw [← mul_apply_eq_comp, cutoffEnd_mul_cutoffEnd]
    simp only [and_self]
  rw [hidem, ← sub_eq_zero, ← map_sub, ← map_sub]
  -- a configuration outside the window reached from inside does not come back
  have h1 : ∀ m, b.repr y m ≠ 0 → ¬p m → cutoffEnd b p (T a (b m)) = 0 := fun m hm hpm ↦ by
    refine b.ext_elem fun j ↦ ?_
    rw [repr_map_apply_of_basis b (cutoffEnd_basis p), map_zero, Finsupp.zero_apply]
    split_ifs with hj
    · by_contra hne
      refine hpm fun i ↦ ?_
      by_cases hi : a ∈ s i
      · rw [h.height_eq (haa i hi) hm]; exact hk i
      · rw [← h.height_eq hi hne]; exact hj i
    · rfl
  have h2 : cutoffEnd b p y - y = ∑ m ∈ (b.repr y).support,
      if p m then 0 else -(b.repr y m • b m) := by
    conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, cutoffEnd_basis]
    split_ifs <;> simp
  rw [h2, map_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  split_ifs with hpm
  · simp
  · rw [map_neg, map_smul, map_neg, map_smul, h1 m (Finsupp.mem_support_iff.1 hm) hpm, smul_zero,
      neg_zero]

/-! ### Nested commutators within the cutoff -/

variable (b D T f) in
/-- The terms of the Hamiltonian between configurations of heights at most `L`, as bounded operators
on `ℓ²(κ, ℂ)`. -/
def windowTerm : τ ⊕ I → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) :=
  Sum.elim
    (fun a ↦ extendL2 b (cutoffEnd b (fun j ↦ ∀ i, f i j ≤ L) * T a *
      cutoffEnd b fun j ↦ ∀ i, f i j ≤ L))
    fun i ↦ extendL2 b (cutoffEnd b (fun j ↦ ∀ i, f i j ≤ L) * D i *
      cutoffEnd b fun j ↦ ∀ i, f i j ≤ L)

variable (h : ChargeTerms b D T c ω r f s rel)
include h

/-- The diagonal terms within the cutoff multiply by the truncated functions. -/
theorem isMultiplication_windowTerm (i : I) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k, (∀ i, f i k ≤ L) → |ω i k| ≤ B) :
    IsMultiplication (windowTerm b D T f L (.inr i)) fun k ↦
      if ∀ i, f i k ≤ L then ω i k else 0 := by
  classical
  have hE : ∀ k, (cutoffEnd b (fun j ↦ ∀ i, f i j ≤ L) * D i *
      cutoffEnd b fun j ↦ ∀ i, f i j ≤ L) (b k) =
        ((if ∀ i, f i k ≤ L then ω i k else 0 : ℝ) : ℂ) • b k := fun k ↦ by
    simp only [mul_apply_eq_comp, cutoffEnd_basis]
    split_ifs with hk
    · rw [h.diag, map_smul, cutoffEnd_basis, ite_eq_left hk]
    · simp
  have hbd := isL2Bounded_of_diagonal hE hB0 fun k ↦ by
    split_ifs with hk
    · exact hB k hk
    · simpa using hB0
  exact isMultiplication_extendL2 hE hbd

theorem windowTerm_inl_apply (a : τ) (j k : κ) :
    windowTerm b D T f L (.inl a) (toL2 b (b k)) j =
      if ∀ i, f i j ≤ L then (if ∀ i, f i k ≤ L then b.repr (T a (b k)) j else 0) else 0 := by
  change extendL2 b _ (toL2 b (b k)) j = _
  rw [extendL2_toL2 ((h.bounded a).cutoff _ (h.nonneg a)), toL2_apply, repr_cutoffEnd_mul_mul]

theorem norm_windowTerm_inl_le (a : τ) : ‖windowTerm b D T f L (.inl a)‖ ≤ c a :=
  norm_extendL2_le (h.nonneg a) ((h.bounded a).cutoff _ (h.nonneg a))

/-- Unrelated terms commute within the cutoff. -/
theorem commute_windowTerm {a a' : τ} (haa : ¬rel a a') :
    Commute (windowTerm b D T f L (.inl a)) (windowTerm b D T f L (.inl a')) := by
  have hbd := fun a ↦ (h.bounded a).cutoff (fun j ↦ ∀ i, f i j ≤ L) (h.nonneg a)
  change extendL2 b _ * extendL2 b _ = extendL2 b _ * extendL2 b _
  rw [← extendL2_mul (h.nonneg _) (hbd a) (hbd a'), ← extendL2_mul (h.nonneg _) (hbd a') (hbd a),
    h.cutoff_mul_cutoff L (h.notMem_height a a' haa),
    h.cutoff_mul_cutoff L fun i hi hi' ↦ h.notMem_height a a' haa i hi' hi,
    (h.commute a a' haa).eq]

variable {L} {d : I → ℝ} (hd0 : ∀ i, 0 ≤ d i)
  (hd : ∀ i, ∀ a ∈ r i, ∀ j k, (∀ l, f l j ≤ L) → (∀ l, f l k ≤ L) → b.repr (T a (b k)) j ≠ 0 →
    |ω i j - ω i k| ≤ d i)
  (hB : ∀ i, ∃ B, ∀ k, (∀ l, f l k ≤ L) → |ω i k| ≤ B)
include hd0 hd hB

/-- Commutators of the diagonal terms with a term, within the cutoff. -/
theorem norm_adWord_windowTerm_le [DecidableEq τ] (a : τ) (w : List I) :
    ‖adWord (fun i ↦ windowTerm b D T f L (.inr i)) w (windowTerm b D T f L (.inl a))‖ ≤
      ‖windowTerm b D T f L (.inl a)‖ * (w.map fun i ↦ if a ∈ r i then d i else 0).prod := by
  have hD : ∀ i, IsMultiplication (windowTerm b D T f L (.inr i)) fun k ↦
      if ∀ i, f i k ≤ L then ω i k else 0 := fun i ↦ by
    obtain ⟨B, hB⟩ := hB i
    exact h.isMultiplication_windowTerm L i (abs_nonneg B) fun k hk ↦
      (hB k hk).trans (le_abs_self B)
  refine norm_adWord_diagonal_le (b := b) hD (fun i ↦ ?_) (fun i j k hjk ↦ ?_) w
  · split_ifs
    exacts [hd0 i, le_rfl]
  · rw [h.windowTerm_inl_apply L] at hjk
    split_ifs at hjk with hj hk
    · rw [ite_eq_left hj, ite_eq_left hk]
      split_ifs with hi
      · exact hd i a hi j k hj hk hjk
      · rw [h.energy_eq i a hi k j hjk, sub_self, abs_zero]
    · exact absurd rfl hjk
    · exact absurd rfl hjk

variable [Fintype τ] [Fintype I] [DecidableEq τ] [DecidableRel rel] {g δ : ℝ}
  (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hδ : ∀ a, ∑ i with a ∈ r i, d i ≤ δ)
include hg hδ

/-- **The nested commutators of the terms within the cutoff**, of length `p + 1 ≥ 2`, have norms
adding up to at most `p! (2(g + δ))^p ∑_a c_a`. The norms of the diagonal terms do not enter. -/
theorem commutatorSum_windowTerm_le {p : ℕ} (hp : 1 ≤ p) :
    commutatorSum (windowTerm b D T f L) p ≤ p ! * (2 * (g + δ)) ^ p * ∑ a, c a := by
  classical
  have hD : ∀ i, IsMultiplication (windowTerm b D T f L (.inr i)) fun k ↦
      if ∀ i, f i k ≤ L then ω i k else 0 := fun i ↦ by
    obtain ⟨B, hB⟩ := hB i
    exact h.isMultiplication_windowTerm L i (abs_nonneg B) fun k hk ↦
      (hB k hk).trans (le_abs_self B)
  have hdn : ∀ (a : τ) (i : I), 0 ≤ if a ∈ r i then d i else 0 := fun a i ↦ by
    split_ifs
    · exact hd0 i
    · exact le_rfl
  have hzero : ∀ (a : τ) (w : List I), (∃ i ∈ w, a ∉ r i) →
      adWord (fun i ↦ windowTerm b D T f L (.inr i)) w (windowTerm b D T f L (.inl a)) = 0 :=
    fun a w ⟨i, hi, hai⟩ ↦ by
      have h1 := h.norm_adWord_windowTerm_le hd0 hd hB a w
      rw [List.prod_eq_zero (List.mem_map.2 ⟨i, hi, ite_eq_right hai⟩), mul_zero] at h1
      exact norm_le_zero_iff.1 h1
  have key := commutatorSum_le_of_diagonal (h := fun a ↦ windowTerm b D T f L (.inl a))
    (D := fun i ↦ windowTerm b D T f L (.inr i)) (c := c)
    (d := fun a i ↦ if a ∈ r i then d i else 0) (r := rel) (δ := δ) (g := g) h.nonneg hdn
    (fun a w ↦ (h.norm_adWord_windowTerm_le hd0 hd hB a w).trans
      (mul_le_mul_of_nonneg_right (h.norm_windowTerm_inl_le L a) (List.prod_nonneg fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hdn a i)))
    (fun a ↦ by rw [← Finset.sum_filter]; exact hδ a) (fun a a' haa w ↦ ?_) hg
    (fun i j ↦ (hD i).commute (hD j)) hp
  · exact key
  · by_cases hw : ∃ i ∈ w, a ∉ r i
    · rw [hzero a w hw]; exact Commute.zero_right _
    · push Not at hw
      refine commute_adWord (h.commute_windowTerm L haa).symm fun i hi ↦ ?_
      have h1 := hzero a' [i] ⟨i, List.mem_singleton_self i,
        h.notMem_energy a a' haa i (hw i hi)⟩
      rw [adWord_cons, adWord_nil, Ring.lie_def, sub_eq_zero] at h1
      exact h1.symm

/-! ### Evolutions within the cutoff -/

omit [DecidablePred fun j ↦ ∀ i, f i j ≤ L] [Fintype τ] [Fintype I] [DecidableEq τ]
  [DecidableRel rel] hd0 hd hg hδ in
/-- **Sums of terms within the cutoff.** On states of heights at most `L`, the unitary group of a
sum of terms with truncated `T_a` is the exponential of the sum of the terms within the cutoff,
which is self-adjoint, and it preserves these states. -/
theorem apply_eq_exp_windowTerm [DecidablePred fun j ↦ ∀ i, f i j ≤ L]
    [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] (sD : Finset I) (sT : Finset τ) :
    IsSelfAdjoint (∑ i ∈ sD, windowTerm b D T f L (.inr i) +
      ∑ a ∈ sT, windowTerm b D T f L (.inl a)) ∧
    ∀ {V : UnitaryFlow ℓ²(κ, ℂ)}, IsGeneratedBy b V (∑ i ∈ sD, D i +
      ∑ a ∈ sT, cutoffEnd b (fun j ↦ ∀ i, a ∈ s i → f i j ≤ L) * T a *
        cutoffEnd b fun j ↦ ∀ i, a ∈ s i → f i j ≤ L) →
      ∀ (t : ℝ), ∀ y ∈ cutoffSpace (fun j ↦ ∀ i, f i j ≤ L),
        V t y = NormedSpace.exp ((-Complex.I * t) • (∑ i ∈ sD, windowTerm b D T f L (.inr i) +
          ∑ a ∈ sT, windowTerm b D T f L (.inl a))) y ∧
        V t y ∈ cutoffSpace (fun j ↦ ∀ i, f i j ≤ L) := by
  classical
  let w : κ → Prop := fun j ↦ ∀ i, f i j ≤ L
  let : DecidablePred w := ‹DecidablePred fun j ↦ ∀ i, f i j ≤ L›
  let T' : τ → Module.End ℂ M := fun a ↦ cutoffEnd b (fun j ↦ ∀ i, a ∈ s i → f i j ≤ L) * T a *
      cutoffEnd b fun j ↦ ∀ i, a ∈ s i → f i j ≤ L
  have hT'b : ∀ a, IsL2Bounded b (T' a) (c a) := fun a ↦ (h.bounded a).cutoff _ (h.nonneg a)
  have hT's : ∀ a x y, basisInner b (T' a x) y = basisInner b x (T' a y) := fun a ↦
    basisInner_cutoff _ (h.symm a)
  choose B hB' using hB
  have hBn : ∀ i k, w k → |ω i k| ≤ |B i| := fun i k hk ↦ (hB' i k hk).trans (le_abs_self _)
  -- the sums of terms are sums of the terms within the cutoff
  have hsum : extendL2 b (cutoffEnd b w * (∑ i ∈ sD, D i + ∑ a ∈ sT, T' a) * cutoffEnd b w) =
      ∑ i ∈ sD, windowTerm b D T f L (.inr i) + ∑ a ∈ sT, windowTerm b D T f L (.inl a) := by
    have hDb : ∀ i, IsL2Bounded b (cutoffEnd b w * D i * cutoffEnd b w) |B i| := fun i ↦ by
      have := isL2Bounded_cutoff_add (A := 0) (p := w) (h.diag i) isL2Bounded_zero le_rfl
        (abs_nonneg (B i)) (hBn i)
      rwa [add_zero, add_zero] at this
    have hTb : ∀ a, IsL2Bounded b (cutoffEnd b w * T a * cutoffEnd b w) (c a) := fun a ↦
      (h.bounded a).cutoff w (h.nonneg a)
    have hTT : ∀ a, cutoffEnd b w * T' a * cutoffEnd b w =
        cutoffEnd b w * T a * cutoffEnd b w := fun a ↦ by
      refine b.ext fun k ↦ b.ext_elem fun j ↦ ?_
      rw [repr_cutoffEnd_mul_mul w (T' a), repr_cutoffEnd_mul_mul w (T a)]
      split_ifs with hj hk
      · rw [repr_cutoffEnd_mul_mul, ite_eq_left (show ∀ i, a ∈ s i → f i j ≤ L from fun i _ ↦ hj i),
          ite_eq_left (show ∀ i, a ∈ s i → f i k ≤ L from fun i _ ↦ hk i)]
      · rfl
      · rfl
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    simp only [hTT]
    have e1 := extendL2_sum sD fun i _ ↦ hDb i
    have e2 := extendL2_sum sT fun a _ ↦ hTb a
    refine Eq.trans ?_ (congr_arg₂ (· + ·) e1 e2)
    refine extendL2_eq_of_toL2 ((IsL2Bounded.sum sD fun i _ ↦ hDb i).add
      (IsL2Bounded.sum sT fun a _ ↦ hTb a)) fun y ↦ ?_
    rw [add_apply, extendL2_toL2 (IsL2Bounded.sum sD fun i _ ↦ hDb i),
      extendL2_toL2 (IsL2Bounded.sum sT fun a _ ↦ hTb a), LinearMap.add_apply, map_add]
  rw [← hsum]
  have hd1 : ∀ k, (∑ i ∈ sD, D i) (b k) = ((∑ i ∈ sD, ω i k : ℝ) : ℂ) • b k := fun k ↦ by
    simp only [LinearMap.sum_apply, h.diag, Finset.sum_smul, Complex.ofReal_sum]
  have hTs' : ∀ x y, basisInner b ((∑ a ∈ sT, T' a) x) y = basisInner b x ((∑ a ∈ sT, T' a) y) :=
    fun x y ↦ by simp only [LinearMap.sum_apply, map_sum, hT's]
  have hB0 : 0 ≤ ∑ i ∈ sD, |B i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hBs : ∀ k, w k → |∑ i ∈ sD, ω i k| ≤ ∑ i ∈ sD, |B i| := fun k hk ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hBn i k hk)
  have hC := Finset.sum_nonneg fun a (_ : a ∈ sT) ↦ h.nonneg a
  have hbd := IsL2Bounded.sum sT fun a _ ↦ hT'b a
  exact ⟨isSelfAdjoint_extendL2_cutoff_add hd1 hbd hC hTs' hB0 hBs, fun hV t y hy ↦
    hV.apply_eq_exp hd1 hbd hC hTs' (fun k hk j hj ↦ h.repr_truncated_ne_zero sT hk hj) hB0 hBs t
      hy⟩

/-! ### The error of a product formula -/

variable [Fintype K] [DecidableEq K] (grpD : I → K) (grp : τ → K)
  [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L]
  {W : K → UnitaryFlow ℓ²(κ, ℂ)} {U' : UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ k, IsGeneratedBy b (W k) (∑ i with grpD i = k, D i +
    ∑ a with grp a = k, cutoffEnd b (fun j ↦ ∀ i, a ∈ s i → f i j ≤ L) * T a *
      cutoffEnd b fun j ↦ ∀ i, a ∈ s i → f i j ≤ L))
  (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, cutoffEnd b (fun j ↦ ∀ i, a ∈ s i → f i j ≤ L) *
    T a * cutoffEnd b fun j ↦ ∀ i, a ∈ s i → f i j ≤ L))
include hW hU'

omit [DecidablePred fun j ↦ ∀ i, f i j ≤ L] in
/-- The bound of `ManyBody.ChargeTerms.norm_sub_formula_pow_le` for diagonal terms that are bounded
within the cutoff; the bounds do not enter. -/
theorem norm_sub_formula_pow_le_of_bounded {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p) (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ),
      IsOrder (productFormula A l) (∑ k, A k) p) (t : ℝ) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ L) :
    ‖U' t x - (UnitaryFlow.formula W l (t / N) ^ N) x‖ ≤
      γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (p ! * (2 * (g + δ)) ^ p * ∑ a, c a) * ‖x‖ := by
  classical
  let i₀ : DecidablePred fun j ↦ ∀ i, f i j ≤ L := fun _ ↦ Classical.propDecidable _
  have hxw : x ∈ cutoffSpace fun j ↦ ∀ i, f i j ≤ L := by
    rw [← iInf_cutoffSpace fun i j ↦ f i j ≤ L]
    exact (Submodule.mem_iInf _).2 hx
  have key := h.apply_eq_exp_windowTerm hB
  -- the parts, as bounded operators
  set A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun k ↦
    ∑ i with grpD i = k, windowTerm b D T f L (.inr i) +
      ∑ a with grp a = k, windowTerm b D T f L (.inl a) with hA
  have hAsum : ∑ k, A k = ∑ i, windowTerm b D T f L (.inr i) +
      ∑ a, windowTerm b D T f L (.inl a) := by
    simp only [hA, Finset.sum_add_distrib]
    rw [Finset.sum_fiberwise, Finset.sum_fiberwise]
  have hAparts : A = fun k ↦ ∑ y with Sum.elim grp grpD y = k, windowTerm b D T f L y := by
    funext k
    rw [Finset.sum_filter _ (windowTerm b D T f L), Fintype.sum_sum_type]
    simp only [hA, Sum.elim_inl, Sum.elim_inr, Finset.sum_filter]
    rw [add_comm]
    rfl
  have hcomm : commutatorSum A p ≤ p ! * (2 * (g + δ)) ^ p * ∑ a, c a := by
    rw [hAparts]
    exact (commutatorSum_parts_le _ _ p).trans
      (h.commutatorSum_windowTerm_le hd0 hd hB hg hδ hp)
  have hS' : IsOrder (productFormula (fun k ↦ (-Complex.I) • A k) l)
      ((-Complex.I) • ∑ k, A k) p := by
    rw [Finset.smul_sum]; exact hS _
  have hmain := norm_productFormula_pow_sub_exp_le_of_isSelfAdjoint (H := A)
    (fun k ↦ (key _ _).1) hl hp hS' t hN
  obtain ⟨h1, -⟩ := UnitaryFlow.formula_pow_apply_eq (W := W)
    (S := cutoffSpace fun j ↦ ∀ i, f i j ≤ L) (A := A)
    (fun k t y hy ↦ ((key _ _).2 (hW k) t y hy).2)
    (fun k t y hy ↦ ((key _ _).2 (hW k) t y hy).1) l (t / N) N hxw
  have h2 := ((key Finset.univ Finset.univ).2 hU' t x hxw).1
  rw [h1, h2, ← hAsum, norm_sub_rev, ← sub_apply]
  refine (ContinuousLinearMap.le_of_opNorm_le _ hmain x).trans ?_
  gcongr

omit hB hW hU' [DecidablePred fun j ↦ ∀ i, f i j ≤ L]
  [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] hd0 hd hg hδ
  [Fintype K] [DecidableEq K] [Fintype τ] [Fintype I] [DecidableEq τ] [DecidableRel rel] in
/-- **Clipping the diagonal terms** to `[-R, R]` preserves the hypotheses. -/
theorem clip (R : ℕ) : ChargeTerms b
    (fun i ↦ b.constr ℂ fun k ↦ (ManyBody.clip R (ω i k) : ℂ) • b k) T c
    (fun i k ↦ ManyBody.clip R (ω i k)) r f s rel where
  diag i k := b.constr_basis ℂ _ k
  nonneg := h.nonneg
  bounded := h.bounded
  symm := h.symm
  energy_eq i a ha k j hj := by rw [h.energy_eq i a ha k j hj]
  height := h.height
  commute := h.commute
  notMem_energy := h.notMem_energy
  notMem_height := h.notMem_height

omit [DecidablePred fun j ↦ ∀ i, f i j ≤ L] hB in
/-- **The error of a product formula within the cutoff.** Let `H̃` be the Hamiltonian with truncated
terms `P_a T_a P_a`, grouped into parts `H̃_κ`, and let `𝒮` be a product formula of order `p ≥ 1`
over the unitary groups of the parts, with `∑_{j : κ_j = κ} |a_j| ≤ γ` for every part. On states
`x` of heights at most `L`,
`‖e^{-itH̃} x - 𝒮(t/N)^N x‖ ≤ γ^{p+1}/(p+1) |t|^{p+1}/N^p p! (2(g + δ))^p ∑_a c_a ‖x‖`.
The diagonal terms may be unbounded within the cutoff. -/
theorem norm_sub_formula_pow_le {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p) (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ),
      IsOrder (productFormula A l) (∑ k, A k) p) (t : ℝ) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ L) :
    ‖U' t x - (UnitaryFlow.formula W l (t / N) ^ N) x‖ ≤
      γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (p ! * (2 * (g + δ)) ^ p * ∑ a, c a) * ‖x‖ := by
  let T' : τ → Module.End ℂ M := fun a ↦ cutoffEnd b (fun j ↦ ∀ i, a ∈ s i → f i j ≤ L) * T a *
      cutoffEnd b fun j ↦ ∀ i, a ∈ s i → f i j ≤ L
  let DR : ℕ → I → Module.End ℂ M := fun R i ↦
    b.constr ℂ fun k ↦ (ManyBody.clip R (ω i k) : ℂ) • b k
  have hDR : ∀ R i k, DR R i (b k) = (ManyBody.clip R (ω i k) : ℂ) • b k := fun R i k ↦
    b.constr_basis ℂ _ k
  have hT'b : ∀ sT : Finset τ, IsL2Bounded b (∑ a ∈ sT, T' a) (∑ a ∈ sT, c a) := fun sT ↦
    IsL2Bounded.sum sT fun a _ ↦ (h.bounded a).cutoff _ (h.nonneg a)
  have hT's : ∀ (sT : Finset τ) x y,
      basisInner b ((∑ a ∈ sT, T' a) x) y = basisInner b x ((∑ a ∈ sT, T' a) y) := fun sT x y ↦ by
    simp only [LinearMap.sum_apply, map_sum, T', basisInner_cutoff _ (h.symm _)]
  have hex : ∀ (R : ℕ) (sD : Finset I) (sT : Finset τ), ∃ V : UnitaryFlow ℓ²(κ, ℂ),
      IsGeneratedBy b V (∑ i ∈ sD, DR R i + ∑ a ∈ sT, T' a) := fun R sD sT ↦
    (ManyBody.existsUnique_isGeneratedBy (ω := fun k ↦ ∑ i ∈ sD, ManyBody.clip R (ω i k))
      (fun k ↦ by simp only [LinearMap.add_apply, LinearMap.sum_apply, hDR, Finset.sum_smul,
        Complex.ofReal_sum]) (hT'b sT) (hT's sT)).exists
  choose V hV using hex
  have hlimU := IsGeneratedBy.tendsto_clip Finset.univ h.diag hDR (hT'b _) (hT's _) hU'
    (fun R ↦ hV R Finset.univ Finset.univ)
  have hlimW : ∀ k t x, Filter.Tendsto (fun R ↦ V R {i | grpD i = k} {a | grp a = k} t x)
      Filter.atTop (nhds (W k t x)) := fun k ↦
    IsGeneratedBy.tendsto_clip _ h.diag hDR (hT'b _) (hT's _) (hW k) fun R ↦ hV R _ _
  refine le_of_tendsto ((hlimU t x).sub
    (UnitaryFlow.tendsto_formula_pow hlimW l (t / N) N x)).norm
    (Filter.Eventually.of_forall fun R ↦ ?_)
  exact (h.clip R).norm_sub_formula_pow_le_of_bounded hd0
    (fun i a ha j k hj hk hjk ↦ (abs_clip_sub_le R _ _).trans (hd i a ha j k hj hk hjk))
    (fun i ↦ ⟨R, fun k _ ↦ abs_clip_le R _⟩) hg hδ grpD grp (fun k ↦ hV R _ _) (hV R _ _) hγ hl hp
    hS t hN hx

end ChargeTerms

/-! ### The choice of the cutoff and of the number of steps -/

/-- **The size of the cutoff**: for `M ≥ e² y` one has `y^M / M! ≤ e^{-M}`. -/
theorem pow_div_factorial_le_exp_neg {y : ℝ} (hy : 0 ≤ y) {M : ℕ} (hM : Real.exp 2 * y ≤ M) :
    y ^ M / M ! ≤ Real.exp (-M) := by
  have h1 : y ≤ Real.exp (-2) * M := by
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 2), mul_comm]; exact hM
  calc y ^ M / M ! ≤ (Real.exp (-2) * M) ^ M / M ! := by gcongr
    _ = Real.exp (-2) ^ M * ((M : ℝ) ^ M / M !) := by rw [mul_pow, mul_div_assoc]
    _ ≤ Real.exp (-2) ^ M * Real.exp M := by
        gcongr; exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg M) M
    _ = Real.exp (-M) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

/-- **The cutoff for a given precision**: the truncation error of `n` heights is at most `ε / 2` if
`m + 1 ≥ e² y` and `m + 1 ≥ log(4 n / ε)`, with `y = χ|t|`. -/
theorem truncation_bound_le {y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) (n : ℕ) {m : ℕ}
    (h1 : Real.exp 2 * y ≤ m + 1) (h2 : Real.log (4 * n / ε) ≤ m + 1) :
    √n * (y ^ (m + 1) / (m + 1)!) + n * (y ^ (m + 2) / (m + 2)!) ≤ ε / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (half_pos hε).le
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h3 := pow_div_factorial_le_exp_neg hy (M := m + 1) (by push_cast; exact h1)
  have h4 := pow_div_factorial_le_exp_neg hy (M := m + 2) (by push_cast; linarith)
  have h5 : Real.exp (-((m + 2 : ℕ) : ℝ)) ≤ Real.exp (-((m + 1 : ℕ) : ℝ)) :=
    Real.exp_le_exp.2 (by push_cast; linarith)
  have h6 : √(n : ℝ) ≤ n := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h7 : Real.exp (-((m + 1 : ℕ) : ℝ)) ≤ ε / (4 * n) := by
    rw [Real.exp_neg, ← inv_div]
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.log_le_iff_le_exp (by positivity)]
    push_cast; exact h2
  calc _ ≤ n * Real.exp (-((m + 1 : ℕ) : ℝ)) + n * Real.exp (-((m + 1 : ℕ) : ℝ)) := by
        gcongr; exact h4.trans h5
    _ ≤ n * (ε / (4 * n)) + n * (ε / (4 * n)) := by gcongr
    _ = ε / 2 := by field_simp; ring

/-- **The number of steps for a given precision**: `C s / N^p ≤ ε / 2` if
`N ≥ (2 C s / ε)^{1/p}`. -/
theorem steps_bound_le {p : ℕ} (hp : 1 ≤ p) {C s ε : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hε : 0 < ε)
    {N : ℕ} (hN : 0 < N) (h : (2 * C * s / ε) ^ (1 / (p : ℝ)) ≤ N) : C * (s / N ^ p) ≤ ε / 2 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have h1 : 2 * C * s / ε ≤ (N : ℝ) ^ p := by
    have h2 := Real.rpow_le_rpow (by positivity) h (Nat.cast_nonneg p)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp', Real.rpow_one,
      Real.rpow_natCast] at h2
  rw [div_le_iff₀ hε] at h1
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-! ### The total error -/

section Total

variable {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω : I → κ → ℝ}
  {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ}
  {rel : τ → τ → Prop} [Fintype τ] [Fintype I] [Fintype ι] [DecidableEq τ] [DecidableRel rel]
  [Fintype K] [DecidableEq K] {U : UnitaryFlow ℓ²(κ, ℂ)}
  (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
  {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ) {k m : ℕ} {d : I → ℝ}
  (hd0 : ∀ i, 0 ≤ d i)
  (hd : ∀ i, ∀ a ∈ r i, ∀ j j', (∀ l, f l j ≤ k + m) → (∀ l, f l j' ≤ k + m) →
    b.repr (T a (b j')) j ≠ 0 → |ω i j - ω i j'| ≤ d i)
  {g δ : ℝ}
  (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hδ : ∀ a, ∑ i with a ∈ r i, d i ≤ δ)
  (grpD : I → K) (grp : τ → K)
  [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m] {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ i with grpD i = κ, D i +
    ∑ a with grp a = κ, cutoffEnd b (fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m) * T a *
      cutoffEnd b fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
include hU h hχ0 hχ hd0 hd hg hδ hW hγ hl hp hS

/-- **The total error of a digital simulation.** Let `U` be the unitary group of
`H = ∑_i D_i + ∑_a T_a`, with real functions `D_i` of the configuration and bounded `T_a`
(`ManyBody.ChargeTerms`), and `n` heights each changed by terms of total norm at most `χ`. Cut the
heights off at `k + m` in every `T_a`, group the terms of the resulting Hamiltonian into parts and
let `𝒮` be a product formula of order `p ≥ 1` over the unitary groups of the parts, with
`∑_{j : κ_j = κ} |a_j| ≤ γ`. For a state `x` of heights at most `k`
`‖e^{-itH} x - 𝒮(t/N)^N x‖ ≤ (√n (χ|t|)^{m+1}/(m+1)! + n (χ|t|)^{m+2}/(m+2)! +
  γ^{p+1}/(p+1) |t|^{p+1}/N^p p! (2(g + δ))^p ∑_a c_a) ‖x‖`,
where `g` bounds the total norm of the terms related to a given one and `δ` the sum, over the `D_i`
changed by a given term, of the largest change `d_i` of `D_i` under one term within the cutoff. -/
theorem IsGeneratedBy.norm_sub_formula_pow_le (t : ℝ) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) :
    ‖U t x - (UnitaryFlow.formula W l (t / N) ^ N) x‖ ≤
      (√(Fintype.card ι) * ((χ * |t|) ^ (m + 1) / (m + 1)!) +
          Fintype.card ι * ((χ * |t|) ^ (m + 2) / (m + 2)!) +
        γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
          (p ! * (2 * (g + δ)) ^ p * ∑ a, c a)) * ‖x‖ := by
  have hdiag : ∀ k, (∑ i, D i) (b k) = ((∑ i, ω i k : ℝ) : ℂ) • b k := fun k ↦ by
    simp only [LinearMap.sum_apply, h.diag, Finset.sum_smul, Complex.ofReal_sum]
  have hform := h.isDiagonalAddTerms
  obtain ⟨U', hU', -⟩ := (hform.cutoffTerms hdiag
    fun a j ↦ ∀ i, a ∈ s i → f i j ≤ k + m).existsUnique_isGeneratedBy
  have h1 := hU.truncation_terms hdiag hform h.height hχ0 hχ hU' hx t
  have h2 := h.norm_sub_formula_pow_le hd0 hd hg hδ grpD grp hW hU' hγ hl hp hS t hN
    fun i ↦ monotone_cutoffSpace (f i) (Nat.le_add_right k m) (hx i)
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

/-- **The cost of a digital simulation with error `ε`.** In the situation of
`ManyBody.IsGeneratedBy.norm_sub_formula_pow_le`, let
`C = γ^{p+1}/(p+1) p! (2(g + δ))^p ∑_a c_a`. The error is at most `ε ‖x‖` if the cutoff `k + m`
satisfies `m + 1 ≥ e² χ |t|` and `m + 1 ≥ log(4 n / ε)`, and the number of steps satisfies
`N ≥ (2 C |t|^{p+1} / ε)^{1/p}`. The constant `C` depends on the cutoff only through `δ`. -/
theorem IsGeneratedBy.norm_sub_formula_pow_le_of_le {t ε : ℝ} (hε : 0 < ε)
    (hm : Real.exp 2 * (χ * |t|) ≤ m + 1) (hm' : Real.log (4 * Fintype.card ι / ε) ≤ m + 1)
    {N : ℕ} (hN : 0 < N)
    (hN' : (2 * (γ ^ (p + 1) / (p + 1) * (p ! * (2 * (g + δ)) ^ p * ∑ a, c a)) *
      |t| ^ (p + 1) / ε) ^ (1 / (p : ℝ)) ≤ N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) :
    ‖U t x - (UnitaryFlow.formula W l (t / N) ^ N) x‖ ≤ ε * ‖x‖ := by
  refine (hU.norm_sub_formula_pow_le h hχ0 hχ hd0 hd hg hδ grpD grp hW hγ hl hp hS t hN
    hx).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  have h1 := truncation_bound_le (mul_nonneg hχ0 (abs_nonneg t)) hε (Fintype.card ι) hm hm'
  have hC : 0 ≤ γ ^ (p + 1) / (p + 1) * (p ! * (2 * (g + δ)) ^ p * ∑ a, c a) := by
    rcases isEmpty_or_nonempty τ with hτ | ⟨⟨a⟩⟩
    · simp
    · have hg0 : 0 ≤ g := (Finset.sum_nonneg fun a _ ↦ h.nonneg a).trans (hg a)
      have hδ0 : 0 ≤ δ := (Finset.sum_nonneg fun i _ ↦ hd0 i).trans (hδ a)
      have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ h.nonneg a
      positivity
  have h2 := steps_bound_le hp hC (by positivity) hε hN hN'
  calc _ = √(Fintype.card ι) * ((χ * |t|) ^ (m + 1) / (m + 1)!) +
          Fintype.card ι * ((χ * |t|) ^ (m + 2) / (m + 2)!) +
        γ ^ (p + 1) / (p + 1) * (p ! * (2 * (g + δ)) ^ p * ∑ a, c a) *
          (|t| ^ (p + 1) / N ^ p) := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

end Total

end ManyBody

end
