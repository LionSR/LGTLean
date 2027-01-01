/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterAlgebra
import LGTLean.Reduction.GroundStateBox

/-!
# The energy of a cluster of excitations: removing it from a state

Let `H` act on the functions of `l ∈ G^I`, `G` a commutative group and `I` finite, by

`(H f)(l) = (c₀ + Σ_i φ_i(l_i)) f(l) + Σ_k (a_k(l) f(l + w_k) + a_k(l - w_k)^* f(l - w_k))`,

where `φ_i(0) = 0` and the shift `w_k` and the coefficient `a_k` involve the variables of a set
`p_k` only (`LGT.FluxTail.shiftData`). For every configuration `l` let a set `A(l) ⊆ I` be given, a
cluster of variables at a set `F`, for instance the variables that are connected with `F` by
excited variables; it is determined by the variables in a set `M(l) ⊇ A(l)`
(`LGT.FluxTail.IsClusterChoice`). In this file the cluster is removed from the state `f`: for every
value `c` of the variables in the cluster let `f_c(r) = f(c + r)` if `c` is the cluster of `c + r`,
and `f_c(r) = 0` otherwise. The energies of the `f_c` add up to that of `f`, except for

* the energy `Σ_{i ∈ A(l)} φ_i(l_i)` of the cluster, which is gained;
* the terms `k` with a variable in `M(l)`, at most `n z |A(l)|` if every variable lies in at most
  `n` of the `p_k` and `|M(l)| ≤ z |A(l)|`;
* the terms that create the cluster or annihilate it, at most `n |F|`.

Hence, if `E₀` is a lower bound of the energy of the states without the cluster, and if
`|a_k(l - w_k)| + |a_k(l)| ≤ v`,

`⟨f, H f⟩ ≥ Σ_l (E₀ + e(l)) |f(l)|²`, with
`e(l) = Σ_{i ∈ A(l)} φ_i(l_i) - 2 n z v |A(l)| - n |F| v / t` if `A(l) ≠ ∅` and
`e(l) = - n |F| v t` if `A(l) = ∅`,

for all `t > 0` (`LGT.FluxTail.sum_weight_le_form_shiftData`). This is the analogue for quantum
ground states of the argument of Peierls. It is used in `LGTLean/Reduction/LocalExcitation.lean` to
bound the probability of a local excitation in the ground state, and the energy of sectors in which
every configuration has a cluster.

The statements are the library's own and mention no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.FluxTail.shiftData` — the Hamiltonian above.
* `LGT.FluxTail.IsClusterChoice` — a cluster of variables for every configuration.

## Main results

* `LGT.FluxTail.sum_weight_le_form_shiftData` — **the energy of a cluster of excitations**.
-/

open scoped ComplexConjugate

noncomputable section

namespace LGT

namespace FluxTail

open Finset ClusterAlgebra

/-! ### The form of a function of finite support -/

section Form

variable {X K : Type*} [Fintype K]

/-- The form of a function of finite support as one sum over the configurations. -/
theorem HopData.form_eq_tsum (𝓗 : HopData X K) {f : X → ℂ} (hf : (Function.support f).Finite) :
    𝓗.form f = ∑' x, (𝓗.diag x * ‖f x‖ ^ 2 +
      ∑ k, 2 * (conj (f x) * (𝓗.coeff k x * f (𝓗.perm k x))).re) := by
  have h1 : ∀ k, Summable fun x ↦ conj (f x) * (𝓗.coeff k x * f (𝓗.perm k x)) := fun k ↦
    summable_of_hasFiniteSupport (hf.subset fun x hx h ↦ hx (by simp [h]))
  have h2 : Summable fun x ↦ 𝓗.diag x * ‖f x‖ ^ 2 :=
    summable_of_hasFiniteSupport (hf.subset fun x hx h ↦ hx (by simp [h]))
  have h3 : ∀ k, Summable fun x ↦ 2 * (conj (f x) * (𝓗.coeff k x * f (𝓗.perm k x))).re := fun k ↦
    summable_of_hasFiniteSupport (hf.subset fun x hx h ↦ hx (by simp [h]))
  rw [HopData.form, h2.tsum_add (summable_sum fun k _ ↦ h3 k),
    Summable.tsum_finsetSum fun k _ ↦ h3 k, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ ↦ by rw [tsum_mul_left, Complex.re_tsum (h1 k)]

end Form

/-! ### Hamiltonians of shifts, and clusters -/

variable {K I G : Type*} [Fintype I] [AddCommGroup G]

/-- **The Hamiltonian of shifts** of variables with values in a commutative group:
`(H f)(l) = (c₀ + Σ_i φ_i(l_i)) f(l) + Σ_k (a_k(l) f(l + w_k) + a_k(l - w_k)^* f(l - w_k))`. -/
def shiftData (φ : I → G → ℝ) (c₀ : ℝ) (a : K → (I → G) → ℂ) (w : K → I → G) (v : ℝ)
    (hv : ∀ k x, ‖a k (x - w k)‖ + ‖a k x‖ ≤ v) : HopData (I → G) K where
  diag l := c₀ + ∑ i, φ i (l i)
  perm k := Equiv.addRight (w k)
  coeff := a
  bound _ := v
  norm_coeff_le k x := (le_add_of_nonneg_left (norm_nonneg _)).trans (hv k x)

variable [DecidableEq I] [DecidableEq G]

/-- **A cluster of variables at `F`** for every configuration `l`: a set `A l` that is determined by
the variables in a set `M l ⊇ A l`, with `M l ⊆ F` if it is empty. -/
structure IsClusterChoice (A M : (I → G) → Finset I) (F : Finset I) : Prop where
  subset : ∀ l, A l ⊆ M l
  congr : ∀ l l', (∀ i ∈ M l, l' i = l i) → A l' = A l
  subset_seed : ∀ l, A l = ∅ → M l ⊆ F

namespace IsClusterChoice

variable {A M : (I → G) → Finset I} {F : Finset I} {l l' : I → G}

omit [Fintype I] [DecidableEq G] in
/-- The value of the cluster is determined by the variables in `M l`. -/
theorem restrict_congr (h : IsClusterChoice A M F) (hl : ∀ i ∈ M l, l' i = l i) :
    restrict (A l') l' = restrict (A l) l := by
  rw [h.congr l l' hl]
  funext i
  rw [restrict_apply, restrict_apply]
  by_cases hi : i ∈ A l
  · rw [ite_eq_left hi, ite_eq_left hi, hl i (h.subset l hi)]
  · rw [ite_eq_right hi, ite_eq_right hi]

end IsClusterChoice

variable [Fintype K] {φ : I → G → ℝ} {c₀ : ℝ} {a : K → (I → G) → ℂ} {w : K → I → G}
  {p : K → Finset I} {v : ℝ} {n z : ℕ} {A M : (I → G) → Finset I} {F : Finset I}

/-- What remains of the coefficient `a_k(l)` when the cluster is removed. -/
private def rest (A : (I → G) → Finset I) (a : K → (I → G) → ℂ) (w : K → I → G) (k : K)
    (l : I → G) : ℂ :=
  a k l - if restrict (A (l + w k)) (l + w k) = restrict (A l) l then
    a k (l - restrict (A l) l) else 0

omit [Fintype K] in
/-- The sums over the terms that lose energy. -/
private theorem rest_bound (h : IsClusterChoice A M F)
    (ha : ∀ k x y, (∀ i ∈ p k, x i = y i) → a k x = a k y) (hw : ∀ k i, w k i ≠ 0 → i ∈ p k)
    (hv : ∀ k x, ‖a k (x - w k)‖ + ‖a k x‖ ≤ v) {t : ℝ} (ht : 0 < t) (k : K) (l : I → G) :
    ‖rest A a w k l‖ * ((if A l = ∅ then t else 1) / if A (l + w k) = ∅ then t else 1) +
        ‖rest A a w k (l - w k)‖ *
          ((if A l = ∅ then t else 1) / if A (l - w k) = ∅ then t else 1) ≤
      if A l = ∅ then (if Disjoint (p k) F then 0 else v * t) else
        (if Disjoint (p k) (M l) then 0 else 2 * v) +
          if Disjoint (p k) F then 0 else v / t := by
  have hv0 : 0 ≤ v := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hv k l)
  -- a term away from `M l'` does not change the cluster
  have hplus : ∀ l', Disjoint (p k) (M l') → ∀ i ∈ M l', (l' + w k) i = l' i := fun l' hd i hi ↦ by
    have h1 : w k i = 0 := by_contra fun h2 ↦ disjoint_left.1 hd (hw k i h2) hi
    rw [Pi.add_apply, h1, add_zero]
  have hminus : ∀ l', Disjoint (p k) (M l') → ∀ i ∈ M l', (l' - w k) i = l' i := fun l' hd i hi ↦ by
    have h1 : w k i = 0 := by_contra fun h2 ↦ disjoint_left.1 hd (hw k i h2) hi
    rw [Pi.sub_apply, h1, sub_zero]
  have haway : ∀ l' l'', Disjoint (p k) (M l') → a k l'' = a k (l'' - restrict (A l') l') :=
    fun l' l'' hd ↦ ha k _ _ fun i hi ↦ by
      rw [Pi.sub_apply, restrict_apply,
        ite_eq_right fun h1 ↦ disjoint_left.1 hd hi (h.subset l' h1), sub_zero]
  have hzero : Disjoint (p k) (M l) → rest A a w k l = 0 ∧ rest A a w k (l - w k) = 0 := fun hd ↦ by
    have h1 := h.restrict_congr (hplus l hd)
    have h2 := h.restrict_congr (hminus l hd)
    constructor
    · rw [rest, ite_eq_left h1, ← haway l l hd, sub_self]
    · rw [rest, sub_add_cancel, ite_eq_left h2.symm, h2, ← haway l _ hd, sub_self]
  -- without a cluster on both sides nothing is lost
  have hempty : ∀ l' : I → G, A l' = ∅ → restrict (A l') l' = 0 := fun l' h1 ↦ by
    funext i
    rw [restrict_apply, h1, ite_eq_right (notMem_empty i), Pi.zero_apply]
  have hrest0 : ∀ l', restrict (A l') l' = 0 → restrict (A (l' + w k)) (l' + w k) = 0 →
      rest A a w k l' = 0 := fun l' h1 h2 ↦ by
    rw [rest, h1, h2, ite_eq_left rfl, sub_zero, sub_self]
  have hrest1 : ∀ l', restrict (A (l' + w k)) (l' + w k) ≠ restrict (A l') l' →
      rest A a w k l' = a k l' := fun l' h1 ↦ by
    rw [rest, ite_eq_right h1, sub_zero]
  have hva : ∀ l', ‖a k l'‖ ≤ v := fun l' ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hv k l')
  by_cases hl : A l = ∅
  · -- no cluster
    rw [ite_eq_left hl, ite_eq_left hl]
    by_cases hd : Disjoint (p k) F
    · obtain ⟨h1, h2⟩ := hzero (hd.mono_right (h.subset_seed l hl))
      rw [h1, h2, ite_eq_left hd, norm_zero, zero_mul, zero_mul, add_zero]
    rw [ite_eq_right hd]
    have h1 : ‖rest A a w k l‖ * (t / if A (l + w k) = ∅ then t else 1) ≤ ‖a k l‖ * t := by
      by_cases h2 : restrict (A (l + w k)) (l + w k) = 0
      · rw [hrest0 l (hempty l hl) h2, norm_zero, zero_mul]
        positivity
      · rw [hrest1 l (by rwa [hempty l hl]), ite_eq_right fun h3 ↦ h2 (hempty _ h3), div_one]
    have h2 : ‖rest A a w k (l - w k)‖ * (t / if A (l - w k) = ∅ then t else 1) ≤
        ‖a k (l - w k)‖ * t := by
      by_cases h2 : restrict (A (l - w k)) (l - w k) = 0
      · rw [hrest0 (l - w k) h2 (by rw [sub_add_cancel, hempty l hl]), norm_zero, zero_mul]
        positivity
      · rw [hrest1 (l - w k) (by rw [sub_add_cancel, hempty l hl]; exact Ne.symm h2),
          ite_eq_right fun h3 ↦ h2 (hempty _ h3), div_one]
    calc _ ≤ ‖a k l‖ * t + ‖a k (l - w k)‖ * t := add_le_add h1 h2
      _ = (‖a k (l - w k)‖ + ‖a k l‖) * t := by ring
      _ ≤ v * t := mul_le_mul_of_nonneg_right (hv k l) ht.le
  · -- a cluster
    rw [ite_eq_right hl, ite_eq_right hl]
    by_cases hd : Disjoint (p k) (M l)
    · obtain ⟨h1, h2⟩ := hzero hd
      rw [h1, h2, ite_eq_left hd, norm_zero, zero_mul, zero_mul, add_zero, zero_add]
      split_ifs
      · exact le_rfl
      · positivity
    rw [ite_eq_right hd]
    -- a term that annihilates the cluster meets `F`
    have hF : ∀ l', A l' = ∅ → (∀ i ∈ M l', Disjoint (p k) (M l') → l i = l' i) →
        ¬Disjoint (p k) F := fun l' h1 h2 h3 ↦ by
      have h4 := h3.mono_right (h.subset_seed l' h1)
      exact hl ((h.congr l' l fun i hi ↦ h2 i hi h4).trans h1)
    set P := restrict (A l) l with hP
    set u : ℝ := if Disjoint (p k) F then 0 else 1 / t with hu
    have hu0 : 0 ≤ u := by
      rw [hu]
      split_ifs
      · exact le_rfl
      · positivity
    have h1 : ‖rest A a w k l‖ * (1 / if A (l + w k) = ∅ then t else 1) ≤
        ‖a k l‖ + ‖a k (l - P)‖ + ‖a k l‖ * u := by
      by_cases h2 : A (l + w k) = ∅
      · have h3 : u = 1 / t := ite_eq_right (hF _ h2 fun i hi h4 ↦ by
          have h5 := hminus _ h4 i hi
          rwa [add_sub_cancel_right] at h5)
        rw [ite_eq_left h2, h3]
        by_cases h4 : P = 0
        · rw [hrest0 l h4 (hempty _ h2), norm_zero, zero_mul]
          positivity
        · rw [hrest1 l (by rw [hempty _ h2]; exact Ne.symm h4)]
          exact le_add_of_nonneg_left (by positivity)
      · rw [ite_eq_right h2, div_one, mul_one]
        refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        rw [rest]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        split_ifs
        · exact le_rfl
        · rw [norm_zero]
          exact norm_nonneg _
    have h2 : ‖rest A a w k (l - w k)‖ * (1 / if A (l - w k) = ∅ then t else 1) ≤
        ‖a k (l - w k)‖ + ‖a k (l - P - w k)‖ + ‖a k (l - w k)‖ * u := by
      by_cases h2 : A (l - w k) = ∅
      · have h3 : u = 1 / t := ite_eq_right (hF _ h2 fun i hi h4 ↦ by
          have h5 := hplus _ h4 i hi
          rwa [sub_add_cancel] at h5)
        rw [ite_eq_left h2, h3]
        by_cases h4 : P = 0
        · rw [hrest0 (l - w k) (hempty _ h2) (by rw [sub_add_cancel]; exact h4), norm_zero,
            zero_mul]
          positivity
        · rw [hrest1 (l - w k) (by rw [sub_add_cancel, hempty _ h2]; exact h4)]
          exact le_add_of_nonneg_left (by positivity)
      · rw [ite_eq_right h2, div_one, mul_one]
        refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        rw [rest, sub_add_cancel]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        split_ifs with h3
        · rw [← h3, ← hP, sub_right_comm]
        · rw [norm_zero]
          exact norm_nonneg _
    have h3 := hv k l
    have h4 := hv k (l - P)
    have h5 : (if Disjoint (p k) F then 0 else v / t) = v * u := by
      rw [hu]
      split_ifs
      · rw [mul_zero]
      · rw [mul_one_div]
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_right h3 hu0
    linarith

omit [Fintype I] [DecidableEq G] [AddCommGroup G] in
/-- At most `n |M|` terms have a variable in `M`. -/
private theorem sum_ite_disjoint_le (hn : ∀ i, (univ.filter fun k ↦ i ∈ p k).card ≤ n)
    (M : Finset I) {c : ℝ} (hc : 0 ≤ c) :
    ∑ k, (if Disjoint (p k) M then 0 else c) ≤ n * M.card * c := by
  classical
  have h1 : (univ.filter fun k ↦ ¬Disjoint (p k) M).card ≤ M.card * n := by
    refine (card_le_card (t := M.biUnion fun i ↦ univ.filter fun k ↦ i ∈ p k) fun k hk ↦ ?_).trans
      (card_biUnion_le_card_mul _ _ _ fun i _ ↦ hn i)
    obtain ⟨i, hi, hiM⟩ := not_disjoint_iff.1 (mem_filter.1 hk).2
    exact mem_biUnion.2 ⟨i, hiM, mem_filter.2 ⟨mem_univ k, hi⟩⟩
  have h2 : ∑ k, (if Disjoint (p k) M then 0 else c) =
      (univ.filter fun k ↦ ¬Disjoint (p k) M).card * c := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    exact sum_congr rfl fun k _ ↦ by split_ifs <;> simp_all
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ hc
  rw [mul_comm (n : ℝ)]
  exact_mod_cast h1

omit [DecidableEq G] in
/-- **The energy of a cluster of excitations.** Let `E₀` be a lower bound of the energy of the
functions on `Q₀`, and let the configurations in `Q₁` belong to `Q₀` after their cluster `A(l)` at
`F` is removed, with `|M(l)| ≤ z |A(l)|` if it is not empty. Let every variable lie in at most `n`
of the sets `p_k`, and let the columns of the terms be bounded by `v`. Then for all `t > 0` and all
`f` of finite support in `Q₁`

`⟨f, H f⟩ ≥ Σ_l (E₀ + e(l)) |f(l)|²`, with
`e(l) = Σ_{i ∈ A(l)} φ_i(l_i) - 2 n z v |A(l)| - n |F| v / t` if `A(l) ≠ ∅` and
`e(l) = - n |F| v t` if `A(l) = ∅`. -/
theorem sum_weight_le_form_shiftData (h : IsClusterChoice A M F)
    (ha : ∀ k x y, (∀ i ∈ p k, x i = y i) → a k x = a k y) (hw : ∀ k i, w k i ≠ 0 → i ∈ p k)
    (hv : ∀ k x, ‖a k (x - w k)‖ + ‖a k x‖ ≤ v) (hv0 : 0 ≤ v) (hφ : ∀ i, φ i 0 = 0)
    (hn : ∀ i, (univ.filter fun k ↦ i ∈ p k).card ≤ n) {Q₀ Q₁ : (I → G) → Prop} {E₀ t : ℝ}
    (hQ : ∀ l, Q₁ l → Q₀ (l - restrict (A l) l))
    (hE : ∀ g : (I → G) → ℂ, (Function.support g).Finite → (∀ l, g l ≠ 0 → Q₀ l) →
      E₀ * ∑' l, ‖g l‖ ^ 2 ≤ (shiftData φ c₀ a w v hv).form g)
    (hM : ∀ l, Q₁ l → A l ≠ ∅ → (M l).card ≤ z * (A l).card) (ht : 0 < t) {f : (I → G) → ℂ}
    (hf : (Function.support f).Finite) (hfQ : ∀ l, f l ≠ 0 → Q₁ l) :
    ∑' l, (E₀ + if A l = ∅ then -(n * F.card * v * t) else
      ∑ i ∈ A l, φ i (l i) - 2 * n * z * v * (A l).card - n * F.card * v / t) * ‖f l‖ ^ 2 ≤
        (shiftData φ c₀ a w v hv).form f := by
  classical
  set P : (I → G) → I → G := fun l ↦ restrict (A l) l with hP
  set d : (I → G) → ℝ := fun l ↦ c₀ + ∑ i, φ i (l i) with hd
  have hsumm : ∀ {g : (I → G) → ℝ}, (∀ l, f l = 0 → g l = 0) → Summable g := fun hg ↦
    summable_of_hasFiniteSupport (hf.subset fun x hx h ↦ hx (hg x h))
  -- the states without the cluster
  set F' : (I → G) → (I → G) → ℂ := fun c r ↦ if P (c + r) = c then f (c + r) else 0 with hF'
  have hF1 : ∀ c l, F' c (l - c) = if P l = c then f l else 0 := fun c l ↦ by
    simp only [hF', add_sub_cancel]
  have hFfin : ∀ c, (Function.support (F' c)).Finite := fun c ↦ by
    refine (hf.preimage (f := fun r ↦ c + r) (add_right_injective c).injOn).subset
      fun r hr h1 ↦ hr ?_
    simp only [hF', h1, ite_self]
  have hFQ : ∀ c r, F' c r ≠ 0 → Q₀ r := fun c r hr ↦ by
    simp only [hF'] at hr
    split_ifs at hr with h1
    · have h2 := hQ _ (hfQ _ hr)
      have h3 : c + r - restrict (A (c + r)) (c + r) = r := by
        change c + r - P (c + r) = r
        rw [h1, add_sub_cancel_left]
      rwa [h3] at h2
    · exact absurd rfl hr
  -- the sum of their energies
  set 𝒞 := hf.toFinset.image P with h𝒞
  have hsum : ∀ (l : I → G) (q : (I → G) → ℝ), (∀ c, P l ≠ c → q c = 0) → (f l = 0 → q (P l) = 0) →
      ∑ c ∈ 𝒞, q c = q (P l) := fun l q h1 h2 ↦
    sum_eq_single (P l) (fun c _ hc ↦ h1 c (Ne.symm hc)) fun h3 ↦ h2 (by
      by_contra h4
      exact h3 (mem_image_of_mem P (hf.mem_toFinset.2 h4)))
  set q : (I → G) → (I → G) → ℝ := fun c l ↦ d (l - c) * ‖F' c (l - c)‖ ^ 2 +
    ∑ k, 2 * (conj (F' c (l - c)) * (a k (l - c) * F' c (l - c + w k))).re with hq
  have hF2 : ∀ c l k, F' c (l - c + w k) = if P (l + w k) = c then f (l + w k) else 0 :=
    fun c l k ↦ by
      have h1 : c + (l - c + w k) = l + w k := by abel
      simp only [hF', h1]
  have hF0 : ∀ c l, f l = 0 → F' c (l - c) = 0 := fun c l h1 ↦ by rw [hF1, h1, ite_self]
  have hq0 : ∀ c l, F' c (l - c) = 0 → q c l = 0 := fun c l h1 ↦ by simp [hq, h1]
  have h1 : ∀ c, E₀ * ∑' l, ‖F' c (l - c)‖ ^ 2 ≤ ∑' l, q c l := fun c ↦ by
    have h2 : E₀ * ∑' l, ‖F' c l‖ ^ 2 ≤ ∑' l, (d l * ‖F' c l‖ ^ 2 +
        ∑ k, 2 * (conj (F' c l) * (a k l * F' c (l + w k))).re) :=
      (hE (F' c) (hFfin c) (hFQ c)).trans_eq (HopData.form_eq_tsum _ (hFfin c))
    have h3 := (Equiv.subRight c).tsum_eq fun l ↦ ‖F' c l‖ ^ 2
    have h4 := (Equiv.subRight c).tsum_eq fun l ↦ d l * ‖F' c l‖ ^ 2 +
      ∑ k, 2 * (conj (F' c l) * (a k l * F' c (l + w k))).re
    rw [← h3, ← h4] at h2
    exact h2
  set R : (I → G) → ℝ := fun l ↦ d (l - P l) * ‖f l‖ ^ 2 +
    ∑ k, 2 * (conj (f l) * (a k (l - P l) *
      if P (l + w k) = P l then f (l + w k) else 0)).re with hR
  have h2 : E₀ * ∑' l, ‖f l‖ ^ 2 ≤ ∑' l, R l := by
    have h3 := sum_le_sum fun c (_ : c ∈ 𝒞) ↦ h1 c
    rw [← mul_sum, ← Summable.tsum_finsetSum fun c _ ↦ hsumm fun l h4 ↦ by simp [hF0 c l h4],
      ← Summable.tsum_finsetSum fun c _ ↦ hsumm fun l h4 ↦ hq0 c l (hF0 c l h4)] at h3
    refine le_of_eq_of_le ?_ (h3.trans_eq ?_)
    · congr 1
      refine tsum_congr fun l ↦ ?_
      rw [hsum l _ (fun c h4 ↦ by rw [hF1, ite_eq_right h4]; simp) fun h4 ↦ by simp [hF0 _ l h4],
        hF1, ite_eq_left rfl]
    · refine tsum_congr fun l ↦ ?_
      rw [hsum l _ (fun c h4 ↦ hq0 c l (by rw [hF1, ite_eq_right h4]))
        fun h4 ↦ hq0 _ l (hF0 _ l h4)]
      simp only [hq, hR, hF1, hF2, ite_true]
  -- the difference of the energies
  set e : (I → G) → ℝ := fun l ↦ d l * ‖f l‖ ^ 2 +
    ∑ k, 2 * (conj (f l) * (a k l * f (l + w k))).re with he
  have h3 : (shiftData φ c₀ a w v hv).form f = ∑' l, e l := HopData.form_eq_tsum _ hf
  set ω : (I → G) → ℝ := fun l ↦ if A l = ∅ then t else 1 with hω
  have hω0 : ∀ l, 0 < ω l := fun l ↦ by
    simp only [hω]
    split_ifs
    · exact ht
    · exact one_pos
  set b := rest A a w with hb
  set S₁ : K → (I → G) → ℝ := fun k l ↦ ‖b k l‖ * (ω l / ω (l + w k)) * ‖f l‖ ^ 2 with hS₁
  set S₂ : K → (I → G) → ℝ := fun k l ↦ ‖b k l‖ * (ω (l + w k) / ω l) * ‖f (l + w k)‖ ^ 2 with hS₂
  set S₃ : K → (I → G) → ℝ := fun k l ↦ ‖b k (l - w k)‖ * (ω l / ω (l - w k)) * ‖f l‖ ^ 2 with hS₃
  have hS : ∀ k, ∑' l, S₂ k l = ∑' l, S₃ k l := fun k ↦ by
    rw [← (Equiv.addRight (w k)).tsum_eq (S₃ k)]
    refine tsum_congr fun l ↦ ?_
    simp only [hS₂, hS₃, Equiv.coe_addRight, add_sub_cancel_right]
  have hS₂s : ∀ k, Summable (S₂ k) := fun k ↦ by
    refine summable_of_hasFiniteSupport ((hf.preimage (f := fun l ↦ l + w k)
      (add_left_injective (w k)).injOn).subset fun l hl h4 ↦ hl ?_)
    simp only [hS₂]
    rw [show f (l + w k) = 0 from h4]
    simp
  have h4 : ∀ l, R l + (∑ i ∈ A l, φ i (l i)) * ‖f l‖ ^ 2 -
      ∑ k, (S₁ k l + S₂ k l) ≤ e l := fun l ↦ by
    have h5 : d l = d (l - P l) + ∑ i ∈ A l, φ i (l i) := by
      simp only [hd]
      rw [add_assoc, ← univ_inter (A l), ← sum_ite_mem, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Pi.sub_apply, show P l i = if i ∈ A l then l i else 0 from restrict_apply _ _ _]
      by_cases hi : i ∈ A l
      · rw [ite_eq_left hi, ite_eq_left hi, sub_self, hφ, zero_add]
      · rw [ite_eq_right hi, ite_eq_right hi, sub_zero, add_zero]
    have h6 : ∀ k, 2 * (conj (f l) * (a k (l - P l) *
        if P (l + w k) = P l then f (l + w k) else 0)).re - (S₁ k l + S₂ k l) ≤
          2 * (conj (f l) * (a k l * f (l + w k))).re := fun k ↦ by
      have h7 : conj (f l) * (a k l * f (l + w k)) = conj (f l) * (a k (l - P l) *
          if P (l + w k) = P l then f (l + w k) else 0) + conj (f l) * (b k l * f (l + w k)) := by
        simp only [hb, rest, hP]
        split_ifs <;> ring
      have h8 : -(‖f l‖ * (‖b k l‖ * ‖f (l + w k)‖)) ≤
          (conj (f l) * (b k l * f (l + w k))).re := by
        refine (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq ?_)).1
        rw [norm_mul, norm_mul, RCLike.norm_conj]
      set r := ω l / ω (l + w k) with hr
      have hr0 : 0 < r := div_pos (hω0 _) (hω0 _)
      have h9 : ω (l + w k) / ω l = r⁻¹ := (inv_div _ _).symm
      have h10 : 2 * ‖f l‖ * ‖f (l + w k)‖ ≤ r * ‖f l‖ ^ 2 + r⁻¹ * ‖f (l + w k)‖ ^ 2 := by
        have h11 : r * ‖f l‖ ^ 2 + r⁻¹ * ‖f (l + w k)‖ ^ 2 - 2 * ‖f l‖ * ‖f (l + w k)‖ =
            r⁻¹ * (r * ‖f l‖ - ‖f (l + w k)‖) ^ 2 := by
          field_simp
          ring
        have h12 : 0 ≤ r⁻¹ * (r * ‖f l‖ - ‖f (l + w k)‖) ^ 2 := by positivity
        linarith
      have h11 := mul_le_mul_of_nonneg_left h10 (norm_nonneg (b k l))
      rw [h7, Complex.add_re]
      simp only [hS₁, hS₂]
      rw [← hr, h9]
      linarith
    have h7 := sum_le_sum fun k (_ : k ∈ univ) ↦ h6 k
    rw [sum_sub_distrib] at h7
    simp only [hR, he]
    rw [h5, add_mul]
    linarith
  have h5 : ∀ l, Q₁ l → ∑ k, (‖b k l‖ * (ω l / ω (l + w k)) +
      ‖b k (l - w k)‖ * (ω l / ω (l - w k))) + (if A l = ∅ then -(n * F.card * v * t) else
        ∑ i ∈ A l, φ i (l i) - 2 * n * z * v * (A l).card - n * F.card * v / t) ≤
          ∑ i ∈ A l, φ i (l i) :=
    fun l hl ↦ by
      have h6 := sum_le_sum fun k (_ : k ∈ univ) ↦ rest_bound h ha hw hv ht k l
      by_cases hA : A l = ∅
      · simp only [ite_eq_left hA] at h6
        have h8 := h6.trans (sum_ite_disjoint_le hn F (mul_nonneg hv0 ht.le))
        simp only [hω, hb, ite_eq_left hA]
        rw [hA, sum_empty]
        linarith
      · simp only [ite_eq_right hA] at h6
        rw [sum_add_distrib (f := fun k ↦ if Disjoint (p k) (M l) then (0 : ℝ) else 2 * v)] at h6
        have h8 := h6.trans (add_le_add (sum_ite_disjoint_le hn (M l) (by positivity))
          (sum_ite_disjoint_le hn F (div_nonneg hv0 ht.le)))
        have h9 : (n : ℝ) * (M l).card * (2 * v) ≤ n * (z * (A l).card) * (2 * v) := by
          have h10 : ((M l).card : ℝ) ≤ z * (A l).card := by exact_mod_cast hM l hl hA
          gcongr
        simp only [hω, hb, ite_eq_right hA]
        have h10 : n * F.card * (v / t) = n * F.card * v / t := by ring
        rw [h10] at h8
        linarith
  have h6 : ∀ l, R l + (E₀ + if A l = ∅ then -(n * F.card * v * t) else
      ∑ i ∈ A l, φ i (l i) - 2 * n * z * v * (A l).card - n * F.card * v / t) * ‖f l‖ ^ 2 -
        E₀ * ‖f l‖ ^ 2 ≤
        e l + ∑ k, (S₂ k l - S₃ k l) := fun l ↦ by
    have h7 := h4 l
    rw [sum_add_distrib] at h7
    rw [sum_sub_distrib]
    by_cases hl : f l = 0
    · have h8 : ∀ k, S₁ k l = 0 ∧ S₃ k l = 0 := fun k ↦ by simp [hS₁, hS₃, hl]
      rw [hl, norm_zero] at h7 ⊢
      rw [sum_eq_zero fun k _ ↦ (h8 k).2]
      rw [sum_eq_zero fun k _ ↦ (h8 k).1] at h7
      linarith
    · have h8 := mul_le_mul_of_nonneg_right (h5 l (hfQ l hl)) (sq_nonneg ‖f l‖)
      have h9 : (∑ k, (‖b k l‖ * (ω l / ω (l + w k)) +
          ‖b k (l - w k)‖ * (ω l / ω (l - w k)))) * ‖f l‖ ^ 2 = ∑ k, S₁ k l + ∑ k, S₃ k l := by
        rw [sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun k _ ↦ by simp only [hS₁, hS₃]; ring
      rw [add_mul, h9] at h8
      linarith
  have hRs : Summable R := hsumm fun l hl ↦ by simp [hR, hl]
  have hes : Summable e := hsumm fun l hl ↦ by simp [he, hl]
  have hWs := hsumm (g := fun l ↦ (E₀ + if A l = ∅ then -(n * F.card * v * t) else
      ∑ i ∈ A l, φ i (l i) - 2 * n * z * v * (A l).card - n * F.card * v / t) * ‖f l‖ ^ 2)
        fun l hl ↦ by simp [hl]
  have hS₃s : ∀ k, Summable (S₃ k) := fun k ↦ hsumm fun l hl ↦ by simp [hS₃, hl]
  have hNs := hsumm (g := fun l ↦ E₀ * ‖f l‖ ^ 2) fun l hl ↦ by simp [hl]
  have hSs : Summable fun l ↦ ∑ k, (S₂ k l - S₃ k l) :=
    summable_sum fun k _ ↦ (hS₂s k).sub (hS₃s k)
  have h7 := Summable.tsum_le_tsum h6 ((hRs.add hWs).sub hNs) (hes.add hSs)
  rw [(hRs.add hWs).tsum_sub hNs, hRs.tsum_add hWs, hes.tsum_add hSs, tsum_mul_left,
    Summable.tsum_finsetSum fun k _ ↦ (hS₂s k).sub (hS₃s k),
    sum_eq_zero fun k _ ↦ by rw [(hS₂s k).tsum_sub (hS₃s k), hS, sub_self], add_zero, ← h3] at h7
  linarith

end FluxTail

end LGT
