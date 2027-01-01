/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ClusterEquation

/-!
# The conjugation of a term that changes all its sites

Let `A` be a matrix on the configurations of finitely many sites that is supported on a set `s` of
sites and **changes the state of every site of `s`**, with column sums at most `c`. The example is a
plaquette operator, which shifts the flux of all links of the plaquette. Let `T` be a function of
the configuration with `Σ_{y excited at e} |T(y)| ≤ τ` at every site `e`, and

`u = 1 + τ`, `q = 1 + τ u = 1 + τ + τ²`.

This file bounds `F = e^{-a†(T)} A e^{a†(T)}` in the `ℓ¹` norm:

* `‖F |o⟩‖ ≤ c q^{|s|}` (`LGT.ProductVacuum.IsShift.sum_norm_conjExp_vacuum_le`);
* `‖[F, a†(f)] |o⟩‖ ≤ c (1 + 2 τ) q^{k - 1} ‖f‖`, for `|s| ≤ k` and `f` supported on configurations
  excited in `s` (`LGT.ProductVacuum.IsShift.sum_norm_commutator_le`).

The bounds by norms of exponentials are `c e^{2 |s| τ}` and `2 c e^{2 |s| τ} ‖f‖`. The gain comes
from the left factor `e^{-a†(T)}`: it creates excitations at sites of `s` that are in the vacuum
after `A` has acted, and these were excited before, since `A` changes every site of `s`.

*Proof.* The excitations of `e^{a†(T)}` near `s` are created site after site. The part `a` of `T`
that is excited at a fixed site has `a†(a)² = 0`, so `e^{a†(a)} = 1 + a†(a)`. A weight that is a
product over the sites of `s`, one number at the vacuum sites and `u` at the excited ones, is then
followed through the exponential (`LGT.ProductVacuum.sum_exp_creation_le`).

This file mentions no gauge theory; it belongs in QICLean, with the files on product vacua.
-/

open ManyBody

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X}

/-! ### Weighted sums and creation operators -/

/-- The sum of `|g|` with a weight. -/
def wsum (W : Config X → ℝ) (g : Config X → ℂ) : ℝ :=
  ∑ x, W x * ‖g x‖

omit [∀ e, DecidableEq (X e)] in
theorem wsum_add_le {W : Config X → ℝ} (hW : ∀ x, 0 ≤ W x) (f g : Config X → ℂ) :
    wsum W (f + g) ≤ wsum W f + wsum W g := by
  rw [wsum, wsum, wsum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hW x)

theorem wsum_ket (W : Config X → ℝ) (x : Config X) : wsum W (WithLp.ofLp (ket x)) = W x := by
  rw [wsum, Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro y _ hy
    simp [ket_apply, hy]
  · simp

/-- A bound for the columns of an operator bounds it on every function. -/
theorem wsum_apply_le {W W' : Config X → ℝ} (hW : ∀ x, 0 ≤ W x)
    {B : L1 (Config X) →L[ℂ] L1 (Config X)}
    (h : ∀ x, wsum W (WithLp.ofLp (B (ket x))) ≤ W' x) (g : L1 (Config X)) :
    wsum W (WithLp.ofLp (B g)) ≤ wsum W' (WithLp.ofLp g) := by
  rw [apply_eq_sum B g]
  calc wsum W (WithLp.ofLp (∑ x, g x • B (ket x)))
      ≤ ∑ y, W y * ∑ x, ‖g x‖ * ‖B (ket x) y‖ := by
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hW y)
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine norm_sum_le_of_le _ fun x _ ↦ ?_
        rw [WithLp.ofLp_smul, Pi.smul_apply, norm_smul]
    _ = ∑ x, ‖g x‖ * wsum W (WithLp.ofLp (B (ket x))) := by
        simp only [wsum, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    _ ≤ ∑ x, ‖g x‖ * W' x := by gcongr with x; exact h x
    _ = _ := Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- The creation operator of `T` on a configuration: every created configuration has the weight of
the union. -/
theorem wsum_creation_ket_le {W : Config X → ℝ} (hW : ∀ x, 0 ≤ W x) (T : Config X → ℂ)
    (x : Config X) {C : ℝ}
    (h : ∀ y, T y ≠ 0 → Apart o y x → W (join o y x) ≤ C) :
    wsum W (WithLp.ofLp (creation (.trivial o) T (ket x))) ≤
      C * ∑ y, if Apart o y x then ‖T y‖ else 0 := by
  rw [creation_ket]
  calc wsum W (WithLp.ofLp (∑ y, T y • create (.trivial o) y (ket x)))
      ≤ ∑ z, W z * ∑ y, ‖T y‖ * ‖create (.trivial o) y (ket x) z‖ := by
        refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hW z)
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine norm_sum_le_of_le _ fun y _ ↦ ?_
        rw [WithLp.ofLp_smul, Pi.smul_apply, norm_smul]
    _ = ∑ y, ‖T y‖ * wsum W (WithLp.ofLp (create (.trivial o) y (ket x))) := by
        simp only [wsum, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    _ ≤ ∑ y, C * (if Apart o y x then ‖T y‖ else 0) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [create_trivial_ket]
        split_ifs with hyx
        · rw [wsum_ket, mul_comm]
          by_cases hy : T y = 0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_right (h y hy hyx) (norm_nonneg _)
        · simp [wsum]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-! ### The exponential of excitations that share a site -/

/-- The two sums of creation operators annihilate one another if each pair of
excitations, one from each sum, has a common site. -/
theorem creation_mul_creation_eq_zero_of_overlap {a b : Config X → ℂ}
    (hshare : ∀ z, a z ≠ 0 → ∀ y, b y ≠ 0 → ∃ e, z e ≠ o e ∧ y e ≠ o e) :
    creation (.trivial o) a * creation (.trivial o) b = 0 := by
  refine ext_ket fun x ↦ ?_
  rw [mul_apply_eq_comp, creation_ket, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : b y = 0
  · rw [hy, zero_smul, map_zero]
  rw [map_smul, create_trivial_ket]
  split_ifs with hyx
  · rw [creation_ket, Finset.sum_eq_zero, smul_zero]
    intro z _
    by_cases hz : a z = 0
    · rw [hz, zero_smul]
    · rw [create_trivial_ket, ite_eq_right, smul_zero]
      intro h
      obtain ⟨e, h3, h2⟩ := hshare z hz y hy
      have h1 := h e
      simp only [join, ite_eq_right h2] at h1
      exact h1.elim h3 h2
  · rw [map_zero, smul_zero]

/-- Creation operators of excitations that share the site `e` have product zero. -/
theorem creation_mul_creation_eq_zero {a b : Config X → ℂ} {e : E} (ha : ∀ x, a x ≠ 0 → x e ≠ o e)
    (hb : ∀ x, b x ≠ 0 → x e ≠ o e) :
    creation (.trivial o) a * creation (.trivial o) b = 0 :=
  creation_mul_creation_eq_zero_of_overlap fun z hz y hy ↦ ⟨e, ha z hz, hb y hy⟩

/-- The exponential of an element with square zero. -/
theorem exp_eq_one_add_of_mul_self {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {a : A} (h : a * a = 0) : NormedSpace.exp a = 1 + a := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a
  refine h1.unique ?_
  have h2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • a ^ n))
      (∑ n ∈ Finset.range 2, ((n.factorial : ℂ)⁻¹ • a ^ n)) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (Finset.mem_range.not.1 hn))
      rw [pow_add, pow_two, h, zero_mul, smul_zero]
  simpa [Finset.sum_range_succ] using h2

theorem exp_creation_eq {a : Config X → ℂ} {e : E} (ha : ∀ x, a x ≠ 0 → x e ≠ o e) :
    NormedSpace.exp (creation (.trivial o) a) = 1 + creation (.trivial o) a :=
  exp_eq_one_add_of_mul_self (creation_mul_creation_eq_zero ha ha)

/-! ### Product weights -/

variable (o) in
/-- The weight that is `v` at the vacuum sites in `K` and `u` at the excited sites in `K`. -/
def siteWeight (u v : ℝ) (K : Finset E) (x : Config X) : ℝ :=
  ∏ e ∈ K, if x e = o e then v else u

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem siteWeight_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (K : Finset E) (x : Config X) :
    0 ≤ siteWeight o u v K x :=
  Finset.prod_nonneg fun e _ ↦ by split_ifs <;> assumption

omit [Fintype E] [∀ e, Fintype (X e)] in
theorem siteWeight_insert {u v : ℝ} {K : Finset E} {e : E} (he : e ∉ K) (x : Config X) :
    siteWeight o u v (insert e K) x = (if x e = o e then v else u) * siteWeight o u v K x :=
  Finset.prod_insert he

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
/-- More excitations have a smaller weight, if `u ≤ v`. -/
theorem siteWeight_join_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (K : Finset E) (y x : Config X) :
    siteWeight o u v K (join o y x) ≤ siteWeight o u v K x := by
  refine Finset.prod_le_prod₀ (fun e _ ↦ by split_ifs <;> linarith) fun e _ ↦ ?_
  by_cases hy : y e = o e
  · simp [join, hy]
  · rw [ite_eq_right (by simp [join, hy])]
    split_ifs <;> linarith

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem siteWeight_vacuum (u v : ℝ) (K : Finset E) : siteWeight o u v K o = v ^ K.card := by
  simp [siteWeight]

/-- **A product weight through the exponential.** Let `Σ_{y excited at e} |T(y)| ≤ τ` for the sites
`e` of `K`, and `0 ≤ u ≤ 1 + τ u`. The weight `u` for every excited site of `K` after the
exponential of the part of `T` near `K` is at most the weight before, with `1 + τ u` for every
vacuum site of `K`. A further weight `W` is allowed that does not increase when `T` acts. -/
theorem sum_exp_creation_le {τ u : ℝ} (hτ : 0 ≤ τ) (hu : 0 ≤ u) (huv : u ≤ 1 + τ * u)
    (K : Finset E) : ∀ {T : Config X → ℂ} {W : Config X → ℝ}, (∀ x, 0 ≤ W x) →
    (∀ e ∈ K, ∑ y, (if y e = o e then 0 else ‖T y‖) ≤ τ) →
    (∀ y, T y ≠ 0 → ∀ x, W (join o y x) ≤ W x) → ∀ g : L1 (Config X),
    wsum (fun x ↦ W x * siteWeight o u 1 K x)
        (WithLp.ofLp (NormedSpace.exp (creation (.trivial o) (near o K T)) g)) ≤
      wsum (fun x ↦ W x * siteWeight o u (1 + τ * u) K x) (WithLp.ofLp g) := by
  have hv : (0 : ℝ) ≤ 1 + τ * u := by positivity
  induction K using Finset.induction_on with
  | empty =>
    intro T W _ _ _ g
    have h0 : near o ∅ T = 0 := by
      funext x
      simp [near_apply]
    have h1 : creation (.trivial o) (0 : Config X → ℂ) = 0 := by simp [creation]
    rw [h0, h1, NormedSpace.exp_zero, one_apply_eq_self]
    simp [siteWeight]
  | insert e K he ih =>
    intro T W hW hT hWT g
    -- the part excited at `e`, and the rest
    set a : Config X → ℂ := fun x ↦ if x e = o e then 0 else T x with ha
    set T' : Config X → ℂ := fun x ↦ if x e = o e then T x else 0 with hT'
    have hsplit : near o (insert e K) T = near o K T' + a := by
      funext x
      simp only [near_apply, Pi.add_apply, ha, hT', Finset.exists_mem_insert]
      by_cases hx : x e = o e <;> simp [hx]
    have hae : ∀ x, a x ≠ 0 → x e ≠ o e := fun x hx h ↦ hx (ite_eq_left h)
    have hcomm : Commute (creation (.trivial o) (near o K T')) (creation (.trivial o) a) :=
      commute_creation (ExchangeFactor.isCentralFun_trivial _) _
    rw [hsplit, creation_add, exp_add_of_commute hcomm, mul_apply_eq_comp, exp_creation_eq hae]
    set W' : Config X → ℝ := fun x ↦ W x * if x e = o e then 1 else u with hW'
    have hW'0 : ∀ x, 0 ≤ W' x := fun x ↦ mul_nonneg (hW x) (by split_ifs <;> linarith)
    have h1 := ih (T := T') (W := W') hW'0 (fun e' he' ↦ by
        refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_) (hT e' (Finset.mem_insert_of_mem he'))
        simp only [hT']
        split_ifs <;> simp) (fun y hy x ↦ by
        have hye : y e = o e := by
          by_contra h
          exact hy (ite_eq_right h)
        have hTy : T y ≠ 0 := by simpa [hT', hye] using hy
        have h2 : join o y x e = x e := by simp [join, hye]
        simp only [hW', h2]
        exact mul_le_mul_of_nonneg_right (hWT y hTy x) (by split_ifs <;> linarith))
      ((1 + creation (.trivial o) a) g)
    have h2 : (fun x ↦ W x * siteWeight o u 1 (insert e K) x) =
        fun x ↦ W' x * siteWeight o u 1 K x := by
      funext x
      rw [siteWeight_insert he, hW', mul_assoc]
    rw [h2]
    refine h1.trans ?_
    have hP : ∀ x, 0 ≤ W' x * siteWeight o u (1 + τ * u) K x :=
      fun x ↦ mul_nonneg (hW'0 x) (siteWeight_nonneg hu hv K x)
    refine wsum_apply_le hP (fun x ↦ ?_) g
    rw [add_apply, one_apply_eq_self, WithLp.ofLp_add]
    refine (wsum_add_le hP _ _).trans ?_
    rw [wsum_ket, siteWeight_insert he]
    have hS := siteWeight_nonneg (o := o) hu hv K x
    have hbound := wsum_creation_ket_le (o := o) hP a x
      (C := W x * u * siteWeight o u (1 + τ * u) K x) (fun y hy _ ↦ by
        have hye := hae y hy
        have hTy : T y ≠ 0 := by simpa [ha, hye] using hy
        have h3 : join o y x e ≠ o e := by simp [join, hye]
        simp only [hW', ite_eq_right h3]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hWT y hTy x) hu)
          (siteWeight_join_le hu huv K y x) (siteWeight_nonneg hu hv K _)
          (mul_nonneg (hW x) hu))
    refine (add_le_add le_rfl hbound).trans ?_
    by_cases hx : x e = o e
    · have h4 : ∑ y, (if Apart o y x then ‖a y‖ else 0) ≤ τ := by
        refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_) (hT e (Finset.mem_insert_self e K))
        simp only [ha]
        split_ifs <;> simp
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg (hW x) hu) hS)
      simp only [hW', ite_eq_left hx]
      linarith
    · have h4 : ∑ y, (if Apart o y x then ‖a y‖ else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        split_ifs with hyx
        · simp [ha, (hyx e).resolve_right hx]
        · rfl
      simp only [hW', ite_eq_right hx, h4]
      exact le_of_eq (by ring)

/-! ### Terms that change all their sites -/

/-- **A matrix that changes the state of every site of `s`** and of no other site, with column sums
at most `c`. -/
structure IsShift (s : Finset E) (A : Matrix (Config X) (Config X) ℂ) (c : ℝ) : Prop where
  /-- The matrix acts on `s`. -/
  mem : A ∈ supportedOperators X s
  /-- The state of every site of `s` changes. -/
  ne : ∀ x y, A x y ≠ 0 → ∀ e ∈ s, x e ≠ y e
  /-- The column sums are at most `c`. -/
  column_sum_le : ∀ y, ∑ x, ‖A x y‖ ≤ c

/-- The sum of the absolute values of `T` at the configurations excited at `e`. -/
def excitedSum (o : Config X) (T : Config X → ℂ) (e : E) : ℝ :=
  ∑ y, if y e = o e then 0 else ‖T y‖

theorem excitedSum_neg (T : Config X → ℂ) (e : E) : excitedSum o (-T) e = excitedSum o T e := by
  simp [excitedSum]

omit [∀ e, Fintype (X e)] in
theorem near_neg (s : Finset E) (T : Config X → ℂ) : near o s (-T) = -near o s T := by
  funext x
  simp only [near_apply, Pi.neg_apply]
  split_ifs <;> simp

variable {s : Finset E} {A : Matrix (Config X) (Config X) ℂ} {c τ : ℝ} {T : Config X → ℂ}

/-- A nonzero entry in the vacuum column excites precisely the sites of the shift. -/
theorem IsShift.excited_eq_of_vacuum (hA : IsShift s A c) {x : Config X} (hx : A x o ≠ 0) :
    excited o x = s := by
  ext e
  rw [mem_excited]
  refine ⟨fun he ↦ by_contra fun h ↦ ?_, hA.ne x o hx e⟩
  exact he (((isLocal_of_mem_supportedOperators (o := o) hA.mem).excited_iff x o hx e h).mpr rfl)

/-- On the bare shift of the vacuum, every creator meeting `s` is blocked. -/
theorem IsShift.exp_neg_near_vacuum (hA : IsShift s A c) (T : Config X → ℂ) :
    NormedSpace.exp (-creation (.trivial o) (near o s T)) (ofMatrix A (ket o)) =
      ofMatrix A (ket o) := by
  let B := creation (.trivial o) (fun x ↦ A x o)
  have hB : B (ket o) = ofMatrix A (ket o) := by
    ext x
    rw [ofMatrix_ket_apply]
    exact creation_vacuum_apply _ _ _
  have hzero : B * -creation (.trivial o) (near o s T) = 0 := by
    rw [mul_neg, neg_eq_zero]
    refine creation_mul_creation_eq_zero_of_overlap fun x hx y hy ↦ ?_
    rw [near_apply] at hy
    obtain ⟨e, he, hye⟩ := (ite_ne_right_iff.mp hy).1
    exact ⟨e, hA.ne x o hx e he, hye⟩
  have hc : Commute B (NormedSpace.exp (-creation (.trivial o) (near o s T))) :=
    (commute_creation (ExchangeFactor.isCentralFun_trivial (fun x ↦ A x o))
      (near o s T)).neg_right.exp_right
  rw [← hB, ← mul_apply_eq_comp, ← hc.eq, mul_exp_of_mul_eq_zero hzero]

/-- **The left factor is paid for by the sites that `A` leaves in the vacuum**: these were excited
before `A` acted, and have there the weight `1 + τ`. -/
theorem IsShift.wsum_left_le (hA : IsShift s A c) (hτ : 0 ≤ τ)
    (hT : ∀ e ∈ s, excitedSum o T e ≤ τ) (g : L1 (Config X)) :
    wsum (fun _ ↦ 1) (WithLp.ofLp (NormedSpace.exp (-creation (.trivial o) (near o s T))
        (ofMatrix A g))) ≤
      c * wsum (siteWeight o (1 + τ) 1 s) (WithLp.ofLp g) := by
  have h1 := sum_exp_creation_le (o := o) (u := 1) hτ zero_le_one (by linarith) s (T := -T)
    (W := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun e he ↦ (excitedSum_neg (o := o) T e).trans_le (hT e he)) (fun _ _ _ ↦ le_rfl)
    (ofMatrix A g)
  rw [near_neg, creation_neg] at h1
  simp only [one_mul, mul_one] at h1
  have h0 : siteWeight o (1 : ℝ) 1 s = fun _ : Config X ↦ (1 : ℝ) := by
    funext x
    simp [siteWeight]
  rw [h0] at h1
  refine h1.trans ?_
  have hW : ∀ x : Config X, 0 ≤ siteWeight o (1 : ℝ) (1 + τ) s x :=
    fun x ↦ siteWeight_nonneg zero_le_one (by linarith) s x
  have h2 : ∀ x : Config X, wsum (siteWeight o (1 : ℝ) (1 + τ) s) (WithLp.ofLp (ofMatrix A (ket x)))
      ≤ c * siteWeight o (1 + τ) 1 s x := by
    intro x
    calc _ ≤ ∑ y, siteWeight o (1 + τ) 1 s x * ‖A y x‖ := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [ofMatrix_ket_apply]
          by_cases hyx : A y x = 0
          · simp [hyx]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine Finset.prod_le_prod₀ (fun e _ ↦ by split_ifs <;> linarith) fun e he ↦ ?_
          have h3 := hA.ne y x hyx e he
          by_cases hy : y e = o e
          · rw [ite_eq_left hy, ite_eq_right fun h ↦ h3 (hy.trans h.symm)]
          · rw [ite_eq_right hy]
            split_ifs <;> linarith
      _ = siteWeight o (1 + τ) 1 s x * ∑ y, ‖A y x‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ siteWeight o (1 + τ) 1 s x * c :=
          mul_le_mul_of_nonneg_left (hA.column_sum_le x)
            (siteWeight_nonneg (by linarith) zero_le_one s x)
      _ = _ := mul_comm _ _
  refine (wsum_apply_le hW h2 g).trans (le_of_eq ?_)
  simp only [wsum, Finset.mul_sum, mul_assoc]

/-- **The conjugated term before the vacuum**: `‖e^{-a†(T)} A e^{a†(T)} g‖₁` is at most `c` times
the sum of `|g|` with the weight `1 + τ` at every excited site of `s` and `1 + τ + τ²` at every
other site of `s`. -/
theorem IsShift.wsum_conjExp_le (hA : IsShift s A c) (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (hT : ∀ e ∈ s, excitedSum o T e ≤ τ) (g : L1 (Config X)) :
    wsum (fun _ ↦ 1) (WithLp.ofLp (conjExp (creation (.trivial o) T) (ofMatrix A) g)) ≤
      c * wsum (siteWeight o (1 + τ) (1 + τ * (1 + τ)) s) (WithLp.ofLp g) := by
  rw [conjExp_creation_trivial_eq hA.mem, conjExp, mul_apply_eq_comp, mul_apply_eq_comp]
  refine (hA.wsum_left_le hτ hT _).trans (mul_le_mul_of_nonneg_left ?_ hc)
  have h1 := sum_exp_creation_le (o := o) (u := 1 + τ) hτ (by linarith) (by nlinarith) s (T := T)
    (W := fun _ ↦ 1) (fun _ ↦ zero_le_one) hT (fun _ _ _ ↦ le_rfl) g
  simpa only [one_mul] using h1

/-- **The term on the vacuum**: `‖e^{-a†(T)} A e^{a†(T)} |o⟩‖₁ ≤ c (1 + τ + τ²)^{|s|}`. -/
theorem IsShift.sum_norm_conjExp_vacuum_le (hA : IsShift s A c) (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (hT : ∀ e ∈ s, excitedSum o T e ≤ τ) :
    ∑ x, ‖conjExp (creation (.trivial o) T) (ofMatrix A) (ket o) x‖ ≤
      c * (1 + τ * (1 + τ)) ^ s.card := by
  have h1 := hA.wsum_conjExp_le hc hτ hT (ket o)
  rw [wsum_ket, siteWeight_vacuum] at h1
  simpa only [wsum, one_mul] using h1

/-- **The part beyond the bare shift.** Removing the vacuum term on the right
of `A` subtracts exactly one from the majorant. This gives the first term in
`docs/conjectures/compact_qed_gap.md`, §1, equation (2). -/
theorem IsShift.sum_norm_conjExp_sub_vacuum_le (hA : IsShift s A c) (hc : 0 ≤ c)
    (hτ : 0 ≤ τ) (hT : ∀ e ∈ s, excitedSum o T e ≤ τ) :
    ∑ x, ‖conjExp (creation (.trivial o) T) (ofMatrix A) (ket o) x - A x o‖ ≤
      c * ((1 + τ * (1 + τ)) ^ s.card - 1) := by
  let C := creation (.trivial o) (near o s T)
  let W := siteWeight o (1 + τ) 1 s
  have h0 : NormedSpace.exp C (ket o) o = 1 := by
    rw [exp_creation_apply_vacuum (by simp [near_apply]), ket_apply, ite_eq_left rfl]
  have h1 : wsum W (WithLp.ofLp (NormedSpace.exp C (ket o) - ket o)) + 1 =
      wsum W (WithLp.ofLp (NormedSpace.exp C (ket o))) := by
    have hket : wsum W (WithLp.ofLp (ket o)) = 1 := by
      simp only [wsum_ket, W, siteWeight_vacuum, one_pow]
    rw [← hket, wsum, wsum, wsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = o
    · simp [hx, h0, ket_apply]
    · simp [ket_apply, hx]
  have h2 : wsum W (WithLp.ofLp (NormedSpace.exp C (ket o) - ket o)) ≤
      (1 + τ * (1 + τ)) ^ s.card - 1 := by
    rw [le_sub_iff_add_le, h1]
    have h3 := sum_exp_creation_le (o := o) (u := 1 + τ) hτ (by linarith) (by nlinarith)
      s (T := T) (W := fun _ ↦ 1) (fun _ ↦ zero_le_one) hT (fun _ _ _ ↦ le_rfl) (ket o)
    rw [wsum_ket] at h3
    simpa only [one_mul, siteWeight_vacuum] using h3
  have h4 := (hA.wsum_left_le hτ hT (NormedSpace.exp C (ket o) - ket o)).trans
    (mul_le_mul_of_nonneg_left h2 hc)
  rw [map_sub, map_sub, hA.exp_neg_near_vacuum] at h4
  rw [conjExp_creation_trivial_eq hA.mem, conjExp, mul_apply_eq_comp, mul_apply_eq_comp]
  simpa only [wsum, one_mul, PiLp.sub_apply, ofMatrix_ket_apply] using h4

/-- The excitations at a fixed site `e` of `s` after the exponential: only the part of `T` excited
at `e` creates them. -/
theorem wsum_exp_vacuum_excited_le (hτ : 0 ≤ τ) (hT : ∀ e ∈ s, excitedSum o T e ≤ τ) {e : E}
    (he : e ∈ s) :
    wsum (fun x ↦ (if x e = o e then 0 else 1) * siteWeight o (1 + τ) 1 (s.erase e) x)
        (WithLp.ofLp (NormedSpace.exp (creation (.trivial o) (near o s T)) (ket o))) ≤
      τ * (1 + τ * (1 + τ)) ^ (s.card - 1) := by
  set a : Config X → ℂ := fun x ↦ if x e = o e then 0 else T x with ha
  set T' : Config X → ℂ := fun x ↦ if x e = o e then T x else 0 with hT'
  set W : Config X → ℝ := fun x ↦ if x e = o e then 0 else 1 with hW
  have hW0 : ∀ x, 0 ≤ W x := fun x ↦ by simp only [hW]; split_ifs <;> norm_num
  have hsplit : near o s T = near o (s.erase e) T' + a := by
    funext x
    conv_lhs => rw [← Finset.insert_erase he]
    simp only [near_apply, Pi.add_apply, ha, hT', Finset.exists_mem_insert]
    by_cases hx : x e = o e <;> simp [hx]
  have hae : ∀ x, a x ≠ 0 → x e ≠ o e := fun x hx h ↦ hx (ite_eq_left h)
  have hcomm : Commute (creation (.trivial o) (near o (s.erase e) T')) (creation (.trivial o) a) :=
    commute_creation (ExchangeFactor.isCentralFun_trivial _) _
  rw [hsplit, creation_add, exp_add_of_commute hcomm, mul_apply_eq_comp, exp_creation_eq hae]
  have hq : (0 : ℝ) ≤ 1 + τ * (1 + τ) := by positivity
  refine (sum_exp_creation_le (o := o) (u := 1 + τ) hτ (by linarith) (by nlinarith) (s.erase e)
    (T := T') (W := W) hW0 (fun e' he' ↦ ?_) (fun y hy x ↦ ?_) _).trans ?_
  · refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_) (hT e' (Finset.mem_of_mem_erase he'))
    simp only [hT']
    split_ifs <;> simp
  · have hye : y e = o e := by
      by_contra h
      exact hy (ite_eq_right h)
    have h2 : join o y x e = x e := by simp [join, hye]
    simp only [hW, h2, le_refl]
  have hP : ∀ x, 0 ≤ W x * siteWeight o (1 + τ) (1 + τ * (1 + τ)) (s.erase e) x :=
    fun x ↦ mul_nonneg (hW0 x) (siteWeight_nonneg (by linarith) hq _ x)
  rw [add_apply, one_apply_eq_self, WithLp.ofLp_add]
  refine (wsum_add_le hP _ _).trans ?_
  have h3 : W o = 0 := ite_eq_left rfl
  rw [wsum_ket, h3, zero_mul, zero_add, ← Finset.card_erase_of_mem he]
  refine (wsum_creation_ket_le (o := o) hP a o
    (C := (1 + τ * (1 + τ)) ^ (s.erase e).card) (fun y _ _ ↦ ?_)).trans ?_
  · have h4 := siteWeight_join_le (o := o) (u := 1 + τ) (v := 1 + τ * (1 + τ)) (by linarith)
      (by nlinarith) (s.erase e) y o
    rw [siteWeight_vacuum] at h4
    have h5 : W (join o y o) ≤ 1 := by simp only [hW]; split_ifs <;> norm_num
    exact (mul_le_of_le_one_left (siteWeight_nonneg (by linarith) hq _ _) h5).trans h4
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq _)
    refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_) (hT e he)
    simp only [ha]
    split_ifs <;> simp

/-- **The commutator with a created configuration**: for `z` excited at a site of `s`,
`‖[e^{-a†(T)} A e^{a†(T)}, a†_z] |o⟩‖₁ ≤ c (1 + 2 τ) (1 + τ + τ²)^{|s| - 1}`. -/
theorem IsShift.sum_norm_commutator_create_le (hA : IsShift s A c) (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (hT : ∀ e ∈ s, excitedSum o T e ≤ τ) {z : Config X} {e : E} (he : e ∈ s) (hz : z e ≠ o e) :
    ∑ x, ‖(conjExp (creation (.trivial o) T) (ofMatrix A) * create (.trivial o) z -
        create (.trivial o) z * conjExp (creation (.trivial o) T) (ofMatrix A)) (ket o) x‖ ≤
      c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (s.card - 1)) := by
  set F := conjExp (creation (.trivial o) T) (ofMatrix A) with hF
  set q := 1 + τ * (1 + τ) with hqdef
  have hq : 0 ≤ q := by positivity
  have huq : 1 + τ ≤ q := by nlinarith
  -- `z` is created before the term
  have h1 : wsum (fun _ ↦ 1) (WithLp.ofLp (F (ket z))) ≤ c * ((1 + τ) * q ^ (s.card - 1)) := by
    refine (hA.wsum_conjExp_le hc hτ hT (ket z)).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [wsum_ket]
    conv_lhs => rw [← Finset.insert_erase he]
    rw [siteWeight_insert (Finset.notMem_erase e s), ite_eq_right hz,
      ← Finset.card_erase_of_mem he, ← siteWeight_vacuum (o := o) (1 + τ) q]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine Finset.prod_le_prod₀ (fun e _ ↦ by split_ifs <;> linarith) fun e _ ↦ ?_
    simp only [ite_true]
    split_ifs <;> linarith
  -- `z` is created after the term
  have h2 : wsum (fun _ ↦ 1) (WithLp.ofLp (create (.trivial o) z (F (ket o)))) ≤
      c * (τ * q ^ (s.card - 1)) := by
    set S := creation (.trivial o) (near o s T) with hS
    set g : L1 (Config X) := NormedSpace.exp S (ket o) with hg
    have hcz : Commute (create (.trivial o) z) (NormedSpace.exp (-S)) := by
      refine (Commute.neg_right ?_).exp_right
      exact (commute_creation_of_forall _ fun x _ ↦
        commute_create (ExchangeFactor.isCentral_trivial x) z).symm
    have h3 : create (.trivial o) z (F (ket o)) =
        NormedSpace.exp (-S) (create (.trivial o) z (ofMatrix A g)) := by
      rw [hF, conjExp_creation_trivial_eq hA.mem, conjExp, mul_apply_eq_comp, mul_apply_eq_comp,
        ← mul_apply_eq_comp, hcz.eq, mul_apply_eq_comp]
    rw [h3]
    have h4 := sum_exp_creation_le (o := o) (u := 1) hτ zero_le_one (by linarith) s (T := -T)
      (W := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun e he ↦ (excitedSum_neg (o := o) T e).trans_le (hT e he)) (fun _ _ _ ↦ le_rfl)
      (create (.trivial o) z (ofMatrix A g))
    rw [near_neg, creation_neg] at h4
    simp only [one_mul, mul_one] at h4
    have h0 : siteWeight o (1 : ℝ) 1 s = fun _ : Config X ↦ (1 : ℝ) := by
      funext x
      simp [siteWeight]
    rw [h0] at h4
    refine h4.trans ?_
    have hW : ∀ x : Config X, 0 ≤ siteWeight o (1 : ℝ) (1 + τ) s x :=
      fun x ↦ siteWeight_nonneg zero_le_one (by linarith) s x
    set P : Config X → ℝ :=
      fun x ↦ (if x e = o e then 0 else 1) * siteWeight o (1 + τ) 1 (s.erase e) x with hP
    have hP0 : ∀ x, 0 ≤ P x := fun x ↦
      mul_nonneg (by split_ifs <;> norm_num) (siteWeight_nonneg (by linarith) zero_le_one _ x)
    have h5 : ∀ x : Config X, wsum (siteWeight o (1 : ℝ) (1 + τ) s)
        (WithLp.ofLp ((create (.trivial o) z * ofMatrix A) (ket x))) ≤ c * P x := by
      intro x
      -- the weight after `z` and the matrix, by the state after the matrix
      have h6 : ∀ y : Config X, wsum (siteWeight o (1 : ℝ) (1 + τ) s)
          (WithLp.ofLp (create (.trivial o) z (ket y))) ≤
          (if y e = o e then 1 else 0) * siteWeight o (1 : ℝ) (1 + τ) (s.erase e) y := by
        intro y
        rw [create_trivial_ket]
        split_ifs with hzy hye hye
        · rw [wsum_ket, one_mul]
          conv_lhs => rw [← Finset.insert_erase he]
          rw [siteWeight_insert (Finset.notMem_erase e s),
            ite_eq_right (by simp [join, hz]), one_mul]
          exact siteWeight_join_le zero_le_one (by linarith) _ z y
        · exact absurd (hzy e) (by simp [hz, hye])
        · rw [one_mul]
          simpa [wsum] using
            siteWeight_nonneg (o := o) zero_le_one (by linarith : 0 ≤ 1 + τ) (s.erase e) y
        · simp [wsum]
      rw [mul_apply_eq_comp]
      refine (wsum_apply_le hW h6 _).trans ?_
      calc _ ≤ ∑ y, P x * ‖A y x‖ := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            rw [ofMatrix_ket_apply]
            by_cases hyx : A y x = 0
            · simp [hyx]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            beta_reduce
            by_cases hye : y e = o e
            · have h7 : x e ≠ o e := fun h ↦ hA.ne y x hyx e he (hye.trans h.symm)
              simp only [hP, ite_eq_left hye, ite_eq_right h7, one_mul]
              refine Finset.prod_le_prod₀ (fun e _ ↦ by split_ifs <;> linarith) fun e' he' ↦ ?_
              have h3 := hA.ne y x hyx e' (Finset.mem_of_mem_erase he')
              by_cases hy : y e' = o e'
              · rw [ite_eq_left hy, ite_eq_right fun h ↦ h3 (hy.trans h.symm)]
              · rw [ite_eq_right hy]
                split_ifs <;> linarith
            · rw [ite_eq_right hye, zero_mul]
              exact hP0 x
        _ = P x * ∑ y, ‖A y x‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ P x * c := mul_le_mul_of_nonneg_left (hA.column_sum_le x) (hP0 x)
        _ = _ := mul_comm _ _
    rw [← mul_apply_eq_comp]
    refine (wsum_apply_le hW h5 g).trans ?_
    have h8 : wsum (fun x ↦ c * P x) (WithLp.ofLp g) = c * wsum P (WithLp.ofLp g) := by
      simp only [wsum, Finset.mul_sum, mul_assoc]
    rw [h8]
    exact mul_le_mul_of_nonneg_left (wsum_exp_vacuum_excited_le hτ hT he) hc
  have h9 : ∀ x, ‖(F * create (.trivial o) z - create (.trivial o) z * F) (ket o) x‖ ≤
      ‖F (ket z) x‖ + ‖create (.trivial o) z (F (ket o)) x‖ := fun x ↦ by
    rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, create_vacuum, PiLp.sub_apply]
    exact norm_sub_le _ _
  refine (Finset.sum_le_sum fun x _ ↦ h9 x).trans ?_
  rw [Finset.sum_add_distrib]
  simp only [wsum, one_mul] at h1 h2
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-- **The commutator with a creation operator**: for `|s| ≤ k`, `k ≥ 1`, and every function `f`,
`‖[e^{-a†(T)} A e^{a†(T)}, a†(f)] |o⟩‖₁ ≤ c (1 + 2 τ) (1 + τ + τ²)^{k - 1} ‖f‖₁`, with `f`
restricted to the configurations excited in `s`. -/
theorem IsShift.sum_norm_commutator_le (hA : IsShift s A c) (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (hT : ∀ e ∈ s, excitedSum o T e ≤ τ) {k : ℕ} (hs : s.card ≤ k) (f : Config X → ℂ) :
    ∑ x, ‖(conjExp (creation (.trivial o) T) (ofMatrix A) * creation (.trivial o) f -
        creation (.trivial o) f * conjExp (creation (.trivial o) T) (ofMatrix A)) (ket o) x‖ ≤
      c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) * ∑ x, ‖near o s f x‖ := by
  set F := conjExp (creation (.trivial o) T) (ofMatrix A) with hF
  have hq : 1 ≤ 1 + τ * (1 + τ) := by nlinarith
  have h1 : F * creation (.trivial o) f - creation (.trivial o) f * F =
      ∑ z, f z • (F * create (.trivial o) z - create (.trivial o) z * F) := by
    simp only [creation, Finset.mul_sum, Finset.sum_mul, smul_sub, Finset.sum_sub_distrib,
      mul_smul_comm, smul_mul_assoc]
  rw [h1]
  calc _ ≤ ∑ x, ∑ z, ‖f z‖ *
        ‖(F * create (.trivial o) z - create (.trivial o) z * F) (ket o) x‖ := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
        refine norm_sum_le_of_le _ fun z _ ↦ ?_
        rw [smul_apply, WithLp.ofLp_smul, Pi.smul_apply, norm_smul]
    _ = ∑ z, ‖f z‖ *
        ∑ x, ‖(F * create (.trivial o) z - create (.trivial o) z * F) (ket o) x‖ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ z, c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) * ‖near o s f z‖ := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [near_apply]
        split_ifs with hz
        · obtain ⟨e, he, hze⟩ := hz
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine (hA.sum_norm_commutator_create_le hc hτ hT he hze).trans ?_
          gcongr
        · push Not at hz
          have h2 : Commute (create (.trivial o) z) F := by
            refine (commute_conjExp ?_ ?_).symm
            · exact commute_creation_of_forall _ fun x _ ↦
                commute_create (ExchangeFactor.isCentral_trivial x) z
            · exact ((isLocal_of_mem_supportedOperators hA.mem).commute z hz).symm
          simp [h2.eq]
    _ = _ := (Finset.mul_sum _ _ _).symm

end ProductVacuum

end LGT

end
