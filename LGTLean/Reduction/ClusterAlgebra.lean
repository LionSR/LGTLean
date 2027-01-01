/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module

/-!
# The algebra of excitations above a product state

Let `E` be a finite set of sites, `B` a finite set of basis states of a site and `0 ∈ B` the vacuum.
A configuration `l ∈ B^E` is excited at the sites with `l_e ≠ 0`. On the functions of the
configurations consider the product

`(f ⋆ h)(l) = Σ_A f(l_A) h(l_{A^c})`,

the sum over the sets `A` of excited sites of `l`, where `l_A` is `l` on `A` and the vacuum
elsewhere. It is commutative and associative, the vacuum is its unit, and the product of two
functions with excitations at the same site drops the terms with a double excitation. With the norm
`Σ_l |f(l)|` it is a commutative Banach algebra (`LGT.ClusterAlgebra`).

Every state with a nonzero vacuum component is a multiple of an exponential `exp s` in this algebra
with `s(0) = 0`; `s(l)` is the connected part of the amplitude of `l`. A function `w` of the
configurations that is additive over the excitations acts on the algebra by a derivation
(`LGT.ClusterAlgebra.weight`), so that `w exp s = (w s) ⋆ exp s`.

The statements mention no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.excited`, `LGT.restrict` — the excited sites and the restriction of a configuration.
* `LGT.ClusterAlgebra` — the algebra; `LGT.ClusterAlgebra.weight` — multiplication by a function of
  the configurations.

## Main results

* `LGT.ClusterAlgebra.norm_def` — the norm.
* `LGT.ClusterAlgebra.weight_mul`, `LGT.ClusterAlgebra.weight_exp` — additive functions act by
  derivations.
* `LGT.norm_exp_sub_exp_le` — the exponential is Lipschitz on balls.
-/

noncomputable section

namespace LGT

open Finset

section Config

variable {E B : Type*} [Fintype E] [DecidableEq E] [DecidableEq B] [Zero B]

/-- **The excited sites** of a configuration. -/
def excited (l : E → B) : Finset E := univ.filter fun e ↦ l e ≠ 0

omit [DecidableEq E] in
@[simp]
theorem mem_excited {l : E → B} {e : E} : e ∈ excited l ↔ l e ≠ 0 := by simp [excited]

omit [Fintype E] [DecidableEq B] in
/-- **The restriction of a configuration** to a set of sites, the vacuum elsewhere. -/
def restrict (A : Finset E) (l : E → B) : E → B := fun e ↦ if e ∈ A then l e else 0

omit [Fintype E] [DecidableEq B] in
theorem restrict_apply (A : Finset E) (l : E → B) (e : E) :
    restrict A l e = if e ∈ A then l e else 0 := rfl

theorem excited_restrict (A : Finset E) (l : E → B) : excited (restrict A l) = A ∩ excited l := by
  ext e
  simp [restrict_apply]

omit [Fintype E] [DecidableEq B] in
theorem restrict_restrict (A C : Finset E) (l : E → B) :
    restrict A (restrict C l) = restrict (A ∩ C) l := by
  funext e
  by_cases h1 : e ∈ A <;> by_cases h2 : e ∈ C <;> simp [restrict_apply, h1, h2]

omit [Fintype E] [DecidableEq B] in
theorem restrict_congr {A C : Finset E} {l : E → B} (h : ∀ e, l e ≠ 0 → (e ∈ A ↔ e ∈ C)) :
    restrict A l = restrict C l := by
  funext e
  by_cases h1 : l e = 0
  · simp [restrict_apply, h1]
  · simp only [restrict_apply, h e h1]

omit [DecidableEq B] [Fintype E] in
@[simp]
theorem restrict_empty (l : E → B) : restrict ∅ l = 0 := by
  funext e
  simp [restrict_apply]

omit [DecidableEq E] in
theorem excited_eq_empty {l : E → B} : excited l = ∅ ↔ l = 0 := by
  constructor
  · intro h
    funext e
    by_contra h1
    exact absurd (mem_excited.2 h1) (h ▸ notMem_empty e)
  · rintro rfl
    ext e
    simp

theorem restrict_eq_zero {A : Finset E} {l : E → B} (hA : A ⊆ excited l) :
    restrict A l = 0 ↔ A = ∅ := by
  rw [← excited_eq_empty, excited_restrict, inter_eq_left.2 hA]

end Config

/-- **The algebra of excitations**: the functions of the configurations with the product that adds
excitations at different sites. -/
def ClusterAlgebra (E B : Type*) : Type _ := (E → B) → ℂ

namespace ClusterAlgebra

variable {E B : Type*}

instance : AddCommGroup (ClusterAlgebra E B) :=
  inferInstanceAs (AddCommGroup ((E → B) → ℂ))

instance : Module ℂ (ClusterAlgebra E B) :=
  inferInstanceAs (Module ℂ ((E → B) → ℂ))

@[ext]
theorem ext {f h : ClusterAlgebra E B} (H : ∀ l, f l = h l) : f = h := funext H

@[simp]
theorem add_apply (f h : ClusterAlgebra E B) (l : E → B) : (f + h) l = f l + h l := rfl

@[simp]
theorem sub_apply (f h : ClusterAlgebra E B) (l : E → B) : (f - h) l = f l - h l := rfl

@[simp]
theorem neg_apply (f : ClusterAlgebra E B) (l : E → B) : (-f) l = -f l := rfl

@[simp]
theorem zero_apply (l : E → B) : (0 : ClusterAlgebra E B) l = 0 := rfl

@[simp]
theorem smul_apply (c : ℂ) (f : ClusterAlgebra E B) (l : E → B) : (c • f) l = c * f l := rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → ClusterAlgebra E B) (l : E → B) :
    (∑ i ∈ s, f i) l = ∑ i ∈ s, f i l := Finset.sum_apply l s f

/-! ### Functions of the configurations -/

/-- **Multiplication by a function of the configurations.** -/
def weight (w : (E → B) → ℝ) : ClusterAlgebra E B →ₗ[ℂ] ClusterAlgebra E B where
  toFun f := fun l ↦ (w l : ℂ) * f l
  map_add' f h := by
    ext l
    exact mul_add _ _ _
  map_smul' c f := by
    ext l
    exact mul_left_comm _ _ _

@[simp]
theorem weight_apply (w : (E → B) → ℝ) (f : ClusterAlgebra E B) (l : E → B) :
    weight w f l = w l * f l := rfl

/-! ### The norm -/

section Norm

variable [Fintype E] [DecidableEq E] [Fintype B]

instance : Norm (ClusterAlgebra E B) := ⟨fun f ↦ ∑ l, ‖f l‖⟩

/-- **The norm** is the sum of the absolute values. -/
theorem norm_def (f : ClusterAlgebra E B) : ‖f‖ = ∑ l, ‖f l‖ := rfl

instance : NormedAddCommGroup (ClusterAlgebra E B) :=
  { instAddCommGroup, instNorm with
    dist := fun f h ↦ ‖-f + h‖
    dist_eq := fun _ _ ↦ rfl
    dist_self := fun f ↦ by simp [norm_def]
    dist_comm := fun f h ↦ by
      rw [norm_def, norm_def]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [add_apply, add_apply, neg_apply, neg_apply, ← norm_neg]
      congr 1
      ring
    dist_triangle := fun f h k ↦ by
      rw [norm_def, norm_def, norm_def, ← sum_add_distrib]
      refine sum_le_sum fun l _ ↦ ?_
      simp only [add_apply, neg_apply]
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1
      ring
    eq_of_dist_eq_zero := fun {f h} hfh ↦ by
      ext l
      have h1 := norm_eq_zero.1
        ((sum_eq_zero_iff_of_nonneg fun l _ ↦ norm_nonneg _).1 hfh l (mem_univ l))
      rw [add_apply, neg_apply] at h1
      linear_combination -h1 }

theorem norm_apply_le (f : ClusterAlgebra E B) (l : E → B) : ‖f l‖ ≤ ‖f‖ :=
  single_le_sum (f := fun l ↦ ‖f l‖) (fun _ _ ↦ norm_nonneg _) (mem_univ l)

instance : FiniteDimensional ℂ (ClusterAlgebra E B) :=
  inferInstanceAs (FiniteDimensional ℂ ((E → B) → ℂ))

end Norm

/-! ### The product -/

variable [Fintype E] [DecidableEq E] [DecidableEq B] [Zero B]

instance : Mul (ClusterAlgebra E B) :=
  ⟨fun f h l ↦ ∑ A ∈ (excited l).powerset, f (restrict A l) * h (restrict Aᶜ l)⟩

instance : One (ClusterAlgebra E B) := ⟨fun l ↦ if l = 0 then 1 else 0⟩

theorem mul_apply (f h : ClusterAlgebra E B) (l : E → B) :
    (f * h) l = ∑ A ∈ (excited l).powerset, f (restrict A l) * h (restrict Aᶜ l) := rfl

omit [DecidableEq E] in
theorem one_apply (l : E → B) : (1 : ClusterAlgebra E B) l = if l = 0 then 1 else 0 := rfl

theorem mul_apply_zero (f h : ClusterAlgebra E B) : (f * h) 0 = f 0 * h 0 := by
  have h1 : restrict (∅ᶜ : Finset E) (0 : E → B) = 0 := by
    funext e
    simp [restrict_apply]
  rw [mul_apply, excited_eq_empty.2 rfl, powerset_empty, sum_singleton, restrict_empty, h1]

protected theorem mul_comm' (f h : ClusterAlgebra E B) : f * h = h * f := by
  ext l
  rw [mul_apply, mul_apply]
  refine sum_nbij' (fun A ↦ excited l \ A) (fun A ↦ excited l \ A) ?_ ?_ ?_ ?_ ?_
  · exact fun A _ ↦ mem_powerset.2 sdiff_subset
  · exact fun A _ ↦ mem_powerset.2 sdiff_subset
  · exact fun A hA ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hA)
  · exact fun A hA ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hA)
  · intro A hA
    rw [mul_comm]
    congr 2
    · exact restrict_congr fun e he ↦ by simp [he]
    · exact restrict_congr fun e he ↦ by simp [he]

protected theorem one_mul' (f : ClusterAlgebra E B) : 1 * f = f := by
  ext l
  rw [mul_apply, sum_eq_single ∅]
  · rw [restrict_empty, one_apply, ite_eq_left rfl, one_mul]
    congr 1
    funext e
    simp [restrict_apply]
  · intro A hA h
    rw [one_apply, ite_eq_right (mt (restrict_eq_zero (mem_powerset.1 hA)).1 h), zero_mul]
  · exact fun h ↦ absurd (empty_mem_powerset _) h

protected theorem mul_assoc' (f h k : ClusterAlgebra E B) : f * h * k = f * (h * k) := by
  ext l
  simp only [mul_apply, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p ↦ ⟨p.2, p.1 \ p.2⟩) (fun p ↦ ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, C⟩ h
    simp only [mem_sigma, mem_powerset, excited_restrict] at h ⊢
    refine ⟨h.2.trans inter_subset_right, fun e he ↦ ?_⟩
    rw [mem_sdiff] at he
    exact mem_inter.2 ⟨mem_compl.2 he.2, h.1 he.1⟩
  · rintro ⟨A, C⟩ h
    simp only [mem_sigma, mem_powerset, excited_restrict] at h ⊢
    have h1 := h.2.trans inter_subset_right
    exact ⟨union_subset h.1 h1, subset_inter subset_union_left h.1⟩
  · rintro ⟨A, C⟩ h
    simp only [mem_sigma, mem_powerset, excited_restrict] at h
    have h1 : C ⊆ A := h.2.trans inter_subset_left
    simp [union_sdiff_of_subset h1]
  · rintro ⟨A, C⟩ h
    simp only [mem_sigma, mem_powerset, excited_restrict] at h
    have h1 : Disjoint C A := disjoint_left.2 fun e he ↦
      mem_compl.1 (mem_inter.1 (h.2 he)).1
    simp [union_sdiff_cancel_left h1.symm]
  · rintro ⟨A, C⟩ h
    simp only [mem_sigma, mem_powerset, excited_restrict] at h
    have h1 : C ⊆ A := h.2.trans inter_subset_left
    simp only [restrict_restrict]
    rw [mul_assoc]
    congr 2
    · rw [inter_eq_left.2 h1]
    · congr 1
      refine restrict_congr fun e _ ↦ ?_
      simp only [mem_inter, mem_compl, mem_sdiff]
      tauto
    · congr 1
      refine restrict_congr fun e _ ↦ ?_
      simp only [mem_inter, mem_compl, mem_sdiff]
      have := @h1 e
      tauto

instance : CommRing (ClusterAlgebra E B) :=
  { instAddCommGroup with
    mul := (· * ·)
    one := 1
    mul_assoc := ClusterAlgebra.mul_assoc'
    mul_comm := ClusterAlgebra.mul_comm'
    one_mul := ClusterAlgebra.one_mul'
    mul_one := fun f ↦ (ClusterAlgebra.mul_comm' f 1).trans (ClusterAlgebra.one_mul' f)
    left_distrib := fun f h k ↦ by
      ext l
      simp only [mul_apply, add_apply, mul_add, sum_add_distrib]
    right_distrib := fun f h k ↦ by
      ext l
      simp only [mul_apply, add_apply, add_mul, sum_add_distrib]
    zero_mul := fun f ↦ by
      ext l
      simp [mul_apply]
    mul_zero := fun f ↦ by
      ext l
      simp [mul_apply] }

instance : Algebra ℂ (ClusterAlgebra E B) :=
  Algebra.ofModule
    (fun c f h ↦ by
      ext l
      simp only [mul_apply, smul_apply, mul_sum, mul_assoc])
    fun c f h ↦ by
      ext l
      simp only [mul_apply, smul_apply, mul_sum, mul_left_comm]

/-! ### The Banach algebra -/

variable [Fintype B]

theorem sum_norm_mul_le (f h : ClusterAlgebra E B) : ‖f * h‖ ≤ ‖f‖ * ‖h‖ := by
  rw [norm_def, norm_def, norm_def, sum_mul_sum, ← sum_product']
  calc ∑ l, ‖(f * h) l‖
      ≤ ∑ l, ∑ A ∈ (excited l).powerset, ‖f (restrict A l)‖ * ‖h (restrict Aᶜ l)‖ := by
        refine sum_le_sum fun l _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun A _ ↦ ?_)
        rw [norm_mul]
    _ = ∑ p ∈ univ.sigma fun l : E → B ↦ (excited l).powerset,
          ‖f (restrict p.2 p.1)‖ * ‖h (restrict p.2ᶜ p.1)‖ := by rw [sum_sigma']
    _ = ∑ q ∈ (univ.sigma fun l : E → B ↦ (excited l).powerset).image
          fun p ↦ (restrict p.2 p.1, restrict p.2ᶜ p.1), ‖f q.1‖ * ‖h q.2‖ := by
        symm
        apply sum_image
        intro p hp q hq hpq
        obtain ⟨l, A⟩ := p
        obtain ⟨l', A'⟩ := q
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powerset] at hp hq
        simp only [Prod.mk.injEq] at hpq
        have h1 : l = l' := by
          funext e
          have h2 := congrFun hpq.1 e
          have h3 := congrFun hpq.2 e
          simp only [restrict_apply, mem_compl] at h2 h3
          by_cases h4 : e ∈ A <;> by_cases h5 : e ∈ A' <;> simp_all
        subst h1
        have h2 := congrArg excited hpq.1
        rw [excited_restrict, excited_restrict, inter_eq_left.2 hp.2, inter_eq_left.2 hq.2] at h2
        rw [h2]
    _ ≤ ∑ q ∈ univ ×ˢ univ, ‖f q.1‖ * ‖h q.2‖ :=
        sum_le_sum_of_subset_of_nonneg (fun q _ ↦ by simp) fun q _ _ ↦ by positivity

instance : NormedCommRing (ClusterAlgebra E B) :=
  { instNormedAddCommGroup, instCommRing with
    norm_mul_le := sum_norm_mul_le }

instance : NormedAlgebra ℂ (ClusterAlgebra E B) :=
  { instAlgebraComplex with
    norm_smul_le := fun c f ↦ by
      rw [norm_def, norm_def, mul_sum]
      exact (sum_congr rfl fun l _ ↦ norm_mul _ _).le }

instance : CompleteSpace (ClusterAlgebra E B) := FiniteDimensional.completeSpace ℂ _

theorem continuous_apply' (l : E → B) : Continuous fun f : ClusterAlgebra E B ↦ f l :=
  LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ) (F' := ℂ) (E := ClusterAlgebra E B)
    ⟨⟨fun f ↦ f l, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

theorem norm_one' : ‖(1 : ClusterAlgebra E B)‖ = 1 := by
  rw [norm_def, sum_eq_single 0]
  · rw [one_apply, ite_eq_left rfl, norm_one]
  · intro l _ hl
    rw [one_apply, ite_eq_right hl, norm_zero]
  · exact fun h ↦ absurd (mem_univ _) h

instance : NormOneClass (ClusterAlgebra E B) := ⟨norm_one'⟩

/-! ### Additive functions of the configurations -/

omit [Fintype B] in
/-- **A function that is additive over the excitations** acts by a derivation. -/
theorem weight_mul {w : (E → B) → ℝ}
    (hw : ∀ l, ∀ A ⊆ excited l, w l = w (restrict A l) + w (restrict Aᶜ l))
    (f h : ClusterAlgebra E B) : weight w (f * h) = weight w f * h + f * weight w h := by
  ext l
  rw [weight_apply, add_apply, mul_apply, mul_apply, mul_apply, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [weight_apply, weight_apply, hw l A (mem_powerset.1 hA), Complex.ofReal_add]
  ring

omit [Fintype B] in
theorem weight_pow {w : (E → B) → ℝ}
    (hw : ∀ l, ∀ A ⊆ excited l, w l = w (restrict A l) + w (restrict Aᶜ l))
    (f : ClusterAlgebra E B) (n : ℕ) :
    weight w (f ^ (n + 1)) = ((n + 1 : ℕ) : ℂ) • (weight w f * f ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, weight_mul hw, ih, smul_mul_assoc, mul_assoc, ← pow_succ,
      mul_comm (f ^ (n + 1))]
    push_cast
    module

/-- **An additive function acts on an exponential**: `w exp s = (w s) ⋆ exp s`. -/
theorem weight_exp {w : (E → B) → ℝ}
    (hw : ∀ l, ∀ A ⊆ excited l, w l = w (restrict A l) + w (restrict Aᶜ l))
    (s : ClusterAlgebra E B) :
    weight w (NormedSpace.exp s) = weight w s * NormedSpace.exp s := by
  have h0 : w 0 = 0 := by
    have h1 := hw 0 ∅ (empty_subset _)
    have h2 : restrict (∅ᶜ : Finset E) (0 : E → B) = 0 := by
      funext e
      simp [restrict_apply]
    rw [restrict_empty, h2] at h1
    linarith
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) s).mapL
    (LinearMap.toContinuousLinearMap (weight w))
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) s).mul_left (weight w s)
  have h3 := (hasSum_nat_add_iff' 1).2 h1
  have h4 : weight w (1 : ClusterAlgebra E B) = 0 := by
    ext l
    rw [weight_apply, one_apply, zero_apply]
    split_ifs with h
    · rw [h, h0, Complex.ofReal_zero, zero_mul]
    · exact mul_zero _
  simp only [range_one, sum_singleton, pow_zero, map_smul, LinearMap.coe_toContinuousLinearMap',
    h4, smul_zero, sub_zero, weight_pow hw] at h3
  refine h3.unique (h2.congr_fun fun n ↦ ?_)
  rw [mul_smul_comm, smul_smul, Nat.factorial_succ]
  congr 1
  push_cast
  have h5 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  field_simp

end ClusterAlgebra

section Exp

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
theorem norm_pow_sub_pow_le {x y : 𝔸} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ (n + 1) * r ^ n * ‖x - y‖ := by
  have hr : 0 ≤ r := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) =
        x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1) := by ring
    rw [h1]
    calc _ ≤ ‖x‖ * ‖x ^ (n + 1) - y ^ (n + 1)‖ + ‖x - y‖ * ‖y ^ (n + 1)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ r * ((n + 1) * r ^ n * ‖x - y‖) + ‖x - y‖ * r ^ (n + 1) := by
          gcongr
          exact (norm_pow_le y _).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)
      _ = _ := by
          push_cast
          ring

/-- **The exponential is Lipschitz on balls.** -/
theorem norm_exp_sub_exp_le {x y : 𝔸} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖NormedSpace.exp x - NormedSpace.exp y‖ ≤ Real.exp r * ‖x - y‖ := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r)
  rw [← Real.exp_eq_exp_ℝ] at h1
  have h2 := (hasSum_nat_add_iff' 1).2 ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).sub
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) y))
  simp only [range_one, sum_singleton, pow_zero, sub_self, sub_zero] at h2
  refine h2.norm_le_of_bounded (h1.mul_right ‖x - y‖) fun n ↦ ?_
  rw [← smul_sub, norm_smul, smul_eq_mul, norm_inv, Complex.norm_natCast, Nat.factorial_succ]
  refine (mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hx hy n) (by positivity)).trans
    (le_of_eq ?_)
  have h5 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

end Exp

end LGT
