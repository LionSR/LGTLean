/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterSystemGap
import LGTLean.Reduction.StrongCoupling

/-!
# The gap of systems of local shifts at weak coupling

Let a Hamiltonian be a diagonal operator plus weighted permutations of a set of configurations
(`LGT.FluxTail.HopData`). Suppose that on a set `S` of configurations it can be written, after
multiplication of the basis states with phases, in variables `l_i`, `i ∈ I`, with values in a
commutative group `G`:

`(H f)(l) = (c₀ + Σ_i φ_i(l_i)) f(l) + Σ_k (a_k(l) f(l + w_k) + a_k(l - w_k)^* f(l - w_k))`,

where `φ_i(0) = 0`, the shift `w_k` and the coefficient `a_k` involve the variables of a set `p_k`
only, and the configurations `Q` that occur are closed under the shifts and under sums with disjoint
supports (`LGT.FluxTail.IsLocalShiftSystem`). Gauge fields with static charges are of this form,
with `Q` given by Gauss' law; so are gauge fields with matter, where some of the variables are the
occupations and the coefficients vanish if a particle cannot hop.

If `|p_k| ≤ k₀`, every variable lies in at most `n` of the `p_k`, the coefficients are at most `v`
(in the form `|a_k(l - w_k)| + |a_k(l)| ≤ v`), `Σ_i φ_i(l_i) ≥ Δ |{i | l_i ≠ 0}|` on `Q` and
`2 (k₀ + 2) e n v < Δ`, then the ground state on `S` is unique, and the gap above it is at least the
least value of `Σ_i φ_i(l_i) - 2 e n v |{i | l_i ≠ 0}|` over the `l ≠ 0` in `Q`
(`LGT.FluxTail.IsLocalShiftSystem.exists_isGappedGroundStateOn`). The bound depends neither on the
number of variables nor on a truncation of `G`, and only the energy of the configurations in `Q`
enters: some of the `φ_i` may vanish.

*The argument.* On the configurations with variables in a finite set the Hamiltonian is a weakly
coupled system of finitely many sites with finitely many states
(`LGT.FluxTail.IsLocalShiftSystem.isClusterSystem`), whose gap is that of
`LGTLean/Reduction/ClusterSystemGap.lean`. These gaps are uniform in the finite set.

The statements are the library's own and mention no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.mulFun`, `LGT.hopTerm` — multiplications and shifts with coefficients on a finite register.
* `LGT.FluxTail.IsShiftChart` — a Hamiltonian in variables with values in a commutative group.
* `LGT.FluxTail.IsLocalShiftSystem` — the Hamiltonians described above.

## Main results

* `LGT.isLocalTerm_mulFun`, `LGT.isLocalTerm_hopTerm` — they are local terms.
* `LGT.FluxTail.IsLocalShiftSystem.exists_isGappedGroundStateOn` — **the gap of a system of local
  shifts at weak coupling**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

open Finset Filter ClusterAlgebra

/-! ### Products of local terms -/

namespace ClusterAlgebra.IsLocalTerm

variable {E B : Type*} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B] [Zero B]
  {V V' : ClusterAlgebra E B →ₗ[ℂ] ClusterAlgebra E B} {p p' : Finset E} {v v' : ℝ}

/-- A local term on a set of sites is one on every larger set. -/
theorem mono (h : IsLocalTerm V p v) (hp : p ⊆ p') : IsLocalTerm V p' v where
  norm_le := h.norm_le
  mul a φ ha := h.mul a φ fun l hl e he ↦ ha l hl e (hp he)
  atSite e he := h.atSite e fun h1 ↦ he (hp h1)

/-- The product of two local terms on the same sites is one. -/
theorem comp (h : IsLocalTerm V p v) (h' : IsLocalTerm V' p v') :
    IsLocalTerm (V ∘ₗ V') p (v * v') where
  norm_le φ := by
    rw [LinearMap.comp_apply, mul_assoc]
    exact (h.norm_le _).trans (mul_le_mul_of_nonneg_left (h'.norm_le φ) h.zero_le)
  mul a φ ha := by
    rw [LinearMap.comp_apply, h'.mul a φ ha, h.mul a _ ha, LinearMap.comp_apply]
  atSite e he φ := by
    rw [LinearMap.comp_apply, h.atSite e he, h'.atSite e he, LinearMap.comp_apply]

/-- The sum of two local terms on the same sites is one, with any bound of its norm. -/
theorem add (h : IsLocalTerm V p v) (h' : IsLocalTerm V' p v') {v'' : ℝ}
    (hv : ∀ φ, ‖(V + V') φ‖ ≤ v'' * ‖φ‖) : IsLocalTerm (V + V') p v'' where
  norm_le := hv
  mul a φ ha := by
    rw [LinearMap.add_apply, h.mul a φ ha, h'.mul a φ ha, ← mul_add, LinearMap.add_apply]
  atSite e he φ := by
    rw [LinearMap.add_apply, map_add, h.atSite e he, h'.atSite e he, LinearMap.add_apply]

end ClusterAlgebra.IsLocalTerm

/-! ### Shifts with coefficients on a finite register -/

section Register

variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [DecidableEq G] {R : Finset G}

/-- The multiplication by a function of the configurations. -/
def mulFun (a : (I → G) → ℂ) : ClusterAlgebra I R →ₗ[ℂ] ClusterAlgebra I R where
  toFun f := fun l ↦ a (lift l) * f l
  map_add' _ _ := ClusterAlgebra.ext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := ClusterAlgebra.ext fun _ ↦ mul_left_comm _ _ _

omit [Fintype I] [DecidableEq I] [AddCommGroup G] [DecidableEq G] in
theorem mulFun_apply (a : (I → G) → ℂ) (f : ClusterAlgebra I R) (l : I → R) :
    mulFun a f l = a (lift l) * f l := rfl

/-- **The multiplication by a function of the variables at the sites of `p`** is a local term. -/
theorem isLocalTerm_mulFun [Fact ((0 : G) ∈ R)] {a : (I → G) → ℂ} {p : Finset I}
    (ha : ∀ x y, (∀ i ∈ p, x i = y i) → a x = a y) {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C) :
    IsLocalTerm (mulFun (R := R) a) p C where
  norm_le f := by
    rw [norm_def, norm_def, mul_sum]
    refine sum_le_sum fun l _ ↦ ?_
    rw [mulFun_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  mul b f hb := by
    ext l
    rw [mulFun_apply, ClusterAlgebra.mul_apply, ClusterAlgebra.mul_apply, mul_sum]
    refine sum_congr rfl fun A hA ↦ ?_
    by_cases h : b (restrict A l) = 0
    · rw [h, zero_mul, zero_mul, mul_zero]
    rw [mulFun_apply, mul_left_comm]
    congr 2
    refine ha _ _ fun i hi ↦ ?_
    rw [lift_restrict]
    by_cases h1 : i ∈ A
    · have h2 := hb _ h i hi
      rw [restrict_apply, ite_eq_left h1] at h2
      rw [ite_eq_right (by simpa using h1), lift_apply, h2, coe_zero_register]
    · rw [ite_eq_left (by simpa using h1)]
  atSite e _ f := by
    ext l
    rw [weight_apply, mulFun_apply, mulFun_apply, weight_apply, mul_left_comm]

/-- **The shift with a coefficient, and its adjoint**:
`(V f)(l) = a(l) f(l + w) + a(l - w)^* f(l - w)`, zero for the values off the register. -/
def hopTerm (a : (I → G) → ℂ) (w : I → G) : ClusterAlgebra I R →ₗ[ℂ] ClusterAlgebra I R :=
  mulFun a ∘ₗ shiftOp w + shiftOp (-w) ∘ₗ mulFun fun x ↦ conj (a x)

theorem hopTerm_apply (a : (I → G) → ℂ) (w : I → G) (f : ClusterAlgebra I R) (l : I → R) :
    hopTerm a w f l = a (lift l) * shiftOp w f l +
      shiftOp (-w) (mulFun (fun x ↦ conj (a x)) f) l := rfl

/-- The norm of a shift with coefficients. -/
theorem norm_hopTerm_le {a : (I → G) → ℂ} {w : I → G} {v : ℝ}
    (hv : ∀ x, ‖a (x - w)‖ + ‖a x‖ ≤ v) (f : ClusterAlgebra I R) :
    ‖hopTerm a w f‖ ≤ v * ‖f‖ := by
  have h1 : mulFun a (shiftOp w f) = shiftOp w (mulFun (fun x ↦ a (x - w)) f) := by
    ext l
    rw [mulFun_apply, shiftOp_apply, shiftOp_apply, mul_sum]
    refine sum_congr rfl fun l' _ ↦ ?_
    split_ifs with h
    · rw [mulFun_apply, h, add_sub_cancel_right]
    · exact mul_zero _
  calc _ ≤ ‖mulFun a (shiftOp w f)‖ + ‖shiftOp (-w) (mulFun (fun x ↦ conj (a x)) f)‖ :=
        norm_add_le _ _
    _ ≤ ‖mulFun (fun x ↦ a (x - w)) f‖ + ‖mulFun (fun x ↦ conj (a x)) f‖ := by
        rw [h1]
        exact add_le_add (norm_shiftOp_le _ _) (norm_shiftOp_le _ _)
    _ = ∑ l, (‖a (lift l - w)‖ + ‖a (lift l)‖) * ‖f l‖ := by
        rw [norm_def, norm_def, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [mulFun_apply, mulFun_apply, norm_mul, norm_mul, RCLike.norm_conj, add_mul]
    _ ≤ ∑ l, v * ‖f l‖ :=
        sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hv _) (norm_nonneg _)
    _ = _ := by rw [norm_def, mul_sum]

/-- **A shift with a coefficient is a local term** on the sites that it changes and those on which
the coefficient depends. -/
theorem isLocalTerm_hopTerm [Fact ((0 : G) ∈ R)] {a : (I → G) → ℂ} {w : I → G} {p : Finset I}
    (ha : ∀ x y, (∀ i ∈ p, x i = y i) → a x = a y) (hw : ∀ i, w i ≠ 0 → i ∈ p) {v : ℝ}
    (hv : ∀ x, ‖a (x - w)‖ + ‖a x‖ ≤ v) : IsLocalTerm (hopTerm (R := R) a w) p v := by
  have hC : ∀ x, ‖a x‖ ≤ v := fun x ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hv x)
  have h1 := (isLocalTerm_mulFun (R := R) ha hC).comp
    ((isLocalTerm_shiftOp (R := R) w).mono (p' := p) fun i hi ↦ hw i (by simpa using hi))
  have h2 := ((isLocalTerm_shiftOp (R := R) (-w)).mono (p' := p)
    fun i hi ↦ hw i (by simpa using hi)).comp
      (isLocalTerm_mulFun (R := R) (a := fun x ↦ conj (a x)) (fun x y h ↦ by rw [ha x y h])
        (C := v) fun x ↦ by rw [RCLike.norm_conj]; exact hC x)
  exact h1.add h2 (norm_hopTerm_le hv)

end Register

namespace FluxTail

/-! ### Hamiltonians that shift variables in a commutative group -/

variable {X K I G : Type*} [Fintype I] [AddCommGroup G]

/-- **A Hamiltonian in variables with values in a commutative group**, on a set `S` of
configurations: `j x` are the variables of the configuration `x`, `θ x` is the phase of its basis
state, `φ i` is the energy of the variable `i`, and `Q` are the values of the variables that occur.
The term `k` shifts the variables by `w k`, with the coefficient `a k`; `v` bounds the sum of the
absolute values of a column of the term and its adjoint. -/
structure IsShiftChart (𝓗 : HopData X K) (S : Set X) (j : X → I → G) (θ : X → ℂ)
    (φ : I → G → ℝ) (c₀ : ℝ) (Q : (I → G) → Prop) (a : K → (I → G) → ℂ) (w : K → I → G)
    (v : ℝ) : Prop where
  perm_mem : ∀ k x, 𝓗.perm k x ∈ S ↔ x ∈ S
  injOn : Set.InjOn j S
  mem_iff : ∀ l, Q l ↔ ∃ x ∈ S, j x = l
  norm_phase : ∀ x, ‖θ x‖ = 1
  diag : ∀ x ∈ S, 𝓗.diag x = c₀ + ∑ i, φ i (j x i)
  coeff : ∀ k, ∀ x ∈ S, θ x * 𝓗.coeff k x = a k (j x) * θ (𝓗.perm k x)
  perm : ∀ k, ∀ x ∈ S, 𝓗.coeff k x ≠ 0 → j (𝓗.perm k x) = j x + w k
  norm_le : ∀ k x, ‖a k (x - w k)‖ + ‖a k x‖ ≤ v

/-- **A Hamiltonian that shifts variables with values in a commutative group** locally
(`LGT.FluxTail.IsShiftChart`): the energies of the variables vanish at zero, the configurations that
occur contain zero and the sums with disjoint supports and are closed under the shifts, and the
shift `w k` and the coefficient `a k` depend on the variables in `p k` only. -/
structure IsLocalShiftSystem (𝓗 : HopData X K) (S : Set X) (j : X → I → G) (θ : X → ℂ)
    (φ : I → G → ℝ) (c₀ : ℝ) (Q : (I → G) → Prop) (a : K → (I → G) → ℂ) (w : K → I → G)
    (p : K → Finset I) (v : ℝ) : Prop extends IsShiftChart 𝓗 S j θ φ c₀ Q a w v where
  zero_mem : Q 0
  add_mem : ∀ x y, (∀ i, x i = 0 ∨ y i = 0) → Q x → Q y → Q (x + y)
  map_zero : ∀ i, φ i 0 = 0
  shift_mem : ∀ k x, a k x ≠ 0 → (Q (x + w k) ↔ Q x)
  isLocal : ∀ k x y, (∀ i ∈ p k, x i = y i) → a k x = a k y
  support : ∀ k i, w k i ≠ 0 → i ∈ p k

namespace IsLocalShiftSystem

variable [DecidableEq I] [DecidableEq G] [Fintype K] {𝓗 : HopData X K} {S : Set X} {j : X → I → G}
  {θ : X → ℂ} {φ : I → G → ℝ} {c₀ : ℝ} {Q : (I → G) → Prop} {a : K → (I → G) → ℂ} {w : K → I → G}
  {p : K → Finset I} {v Δ m : ℝ} {n k₀ : ℕ} {R : Finset G}

/-- **The system on a finite register** is weakly coupled above the vacuum if the coefficients are
small. -/
theorem isClusterSystem [Fact ((0 : G) ∈ R)] (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (hv : 0 ≤ v) (hΔ : 0 < Δ)
    (hsize : ∀ x, Q x → Δ * (univ.filter fun i ↦ x i ≠ 0).card ≤ ∑ i, φ i (x i)) (hk₀ : 0 < k₀)
    (hk : ∀ k, (p k).card ≤ k₀) (hn : ∀ i, (univ.filter fun k ↦ i ∈ p k).card ≤ n)
    (hsmall : 2 * (k₀ + 2) * Real.exp 1 * n * v < Δ) :
    IsClusterSystem (fun l : I → R ↦ ∑ i, φ i (l i)) (fun k ↦ hopTerm (R := R) (a k) (w k)) p
      (fun l ↦ Q (lift l)) v Δ n k₀ where
  add l A _ := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : i ∈ A <;> simp [restrict_apply, h1, coe_zero_register, h.map_zero]
  isLocalTerm k := isLocalTerm_hopTerm (h.isLocal k) (h.support k) (h.norm_le k)
  card_le := hk
  card_filter_le := hn
  neutral_zero := by
    rw [lift_zero]
    exact h.zero_mem
  neutral_add l A _ h1 h2 := by
    rw [lift_eq_add A l]
    refine h.add_mem _ _ (fun i ↦ ?_) h1 h2
    rw [lift_restrict, lift_restrict]
    by_cases h3 : i ∈ A <;> simp [h3]
  neutral_map k f hf l hl := by
    rw [hopTerm_apply] at hl
    have h1 : a k (lift l) * shiftOp (w k) f l ≠ 0 ∨
        shiftOp (-w k) (mulFun (fun x ↦ conj (a k x)) f) l ≠ 0 := by
      by_contra h2
      push Not at h2
      exact hl (by rw [h2.1, h2.2, add_zero])
    rcases h1 with h1 | h1
    · have h2 := right_ne_zero_of_mul h1
      rw [shiftOp_apply] at h2
      obtain ⟨l', _, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
      split_ifs at h3 with h4
      · exact (h.shift_mem k _ (left_ne_zero_of_mul h1)).1 (h4 ▸ hf l' h3)
      · exact absurd rfl h3
    · rw [shiftOp_apply] at h1
      obtain ⟨l', _, h3⟩ := exists_ne_zero_of_sum_ne_zero h1
      split_ifs at h3 with h4
      · rw [mulFun_apply] at h3
        have h5 : a k (lift l') ≠ 0 := fun h6 ↦ left_ne_zero_of_mul h3 (by rw [h6, _root_.map_zero])
        have h6 := (h.shift_mem k _ h5).2 (hf l' (right_ne_zero_of_mul h3))
        rwa [h4, neg_add_cancel_right] at h6
      · exact absurd rfl h3
  mul_size_le l hl := by
    refine le_of_eq_of_le ?_ (hsize (lift l) hl)
    rw [size, excited]
    congr 3
    ext i
    simp [lift_eq_zero_iff]
  gap_pos := hΔ
  card_pos := hk₀
  zero_le := hv
  small := hsmall

/-- The configurations of `S` with variables in `R`. -/
def sectorIn (S : Set X) (j : X → I → G) (R : Finset G) : Set X := {x | x ∈ S ∧ ∀ i, j x i ∈ R}

/-- The variables of a configuration as elements of the register, zero off the register. -/
def toRegister [Fact ((0 : G) ∈ R)] (j : X → I → G) (x : X) : I → R := fun i ↦
  if h : j x i ∈ R then ⟨j x i, h⟩ else 0

omit [Fintype I] [DecidableEq I] in
theorem lift_toRegister [Fact ((0 : G) ∈ R)] {x : X} (hx : x ∈ sectorIn S j R) :
    lift (toRegister (R := R) j x) = j x := funext fun i ↦ by
  rw [lift_apply, toRegister, dite_eq_left (hx.2 i)]

/-- **The hopping terms in the variables of the register.** -/
theorem sum_hopTerm_apply [Fact ((0 : G) ∈ R)] (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    {y : ℓ²(X, ℂ)} {f : ClusterAlgebra I R} (hy : ∀ x ∉ sectorIn S j R, y x = 0)
    (hf1 : ∀ x ∈ sectorIn S j R, f (toRegister j x) = θ x * y x)
    (hf2 : ∀ l, ¬Q (lift l) → f l = 0) {x : X} (hx : x ∈ sectorIn S j R) :
    (∑ k, hopTerm (R := R) (a k) (w k) f) (toRegister j x) = θ x * hoppingPart 𝓗 y x := by
  have hθ0 : ∀ x, θ x ≠ 0 := fun x ↦ norm_ne_zero_iff.1 (by rw [h.norm_phase]; exact one_ne_zero)
  have hθc : ∀ x, θ x * conj (θ x) = 1 := fun x ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_phase, one_pow, Complex.ofReal_one]
  have ha0 : ∀ k, ∀ x ∈ S, a k (j x) ≠ 0 → 𝓗.coeff k x ≠ 0 := fun k x hx h1 h2 ↦ h1 (by
    have h3 := h.coeff k x hx
    rw [h2, mul_zero] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_right (hθ0 _))
  rw [ClusterAlgebra.sum_apply, hoppingPart_apply, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hopTerm_apply, mul_add, lift_toRegister hx]
  congr 1
  · -- the shift
    rw [← mul_assoc, h.coeff k x hx.1, mul_assoc]
    by_cases h1 : a k (j x) = 0
    · rw [h1, zero_mul, zero_mul]
    congr 1
    have h2 := h.perm k x hx.1 (ha0 k x hx.1 h1)
    by_cases h3 : 𝓗.perm k x ∈ sectorIn S j R
    · rw [← hf1 _ h3]
      exact shiftOp_apply_of_eq (by rw [lift_toRegister h3, lift_toRegister hx, h2]) f
    · rw [hy _ h3, mul_zero]
      refine shiftOp_apply_of_ne (fun l' hl' ↦ h3 ⟨(h.perm_mem k x).2 hx.1, fun i ↦ ?_⟩) f
      rw [h2, ← lift_toRegister hx, ← hl']
      exact (l' i).2
  · -- the adjoint
    set x' := (𝓗.perm k).symm x with hx'
    have hxx : 𝓗.perm k x' = x := Equiv.apply_symm_apply _ _
    have hxS : x' ∈ S := (h.perm_mem k x').1 (hxx ▸ hx.1)
    have h1 := h.coeff k x' hxS
    rw [hxx] at h1
    have h2 : θ x * conj (𝓗.coeff k x') = conj (a k (j x')) * θ x' := by
      have h3 := congrArg conj h1
      rw [map_mul, map_mul] at h3
      linear_combination (θ x * θ x') * h3 - θ x * conj (𝓗.coeff k x') * hθc x' +
        conj (a k (j x')) * θ x' * hθc x
    rw [← mul_assoc, h2, mul_assoc]
    by_cases h3 : 𝓗.coeff k x' = 0
    · -- no hop leads to `x`
      have h4 : conj (a k (j x')) = 0 := by
        rw [h3, _root_.map_zero, mul_zero] at h2
        exact (mul_eq_zero.1 h2.symm).resolve_right (hθ0 _)
      rw [h4, zero_mul, shiftOp_apply]
      refine sum_eq_zero fun l' _ ↦ ?_
      split_ifs with h5
      · by_contra h6
        rw [mulFun_apply] at h6
        have h7 : a k (lift l') ≠ 0 := fun h8 ↦ left_ne_zero_of_mul h6 (by rw [h8, _root_.map_zero])
        have h8 : Q (lift l') := by_contra fun h9 ↦ right_ne_zero_of_mul h6 (hf2 l' h9)
        obtain ⟨x'', hx'', h9⟩ := (h.mem_iff _).1 h8
        rw [← h9] at h7
        have h10 := h.perm k x'' hx'' (ha0 k x'' hx'' h7)
        rw [h9, h5, neg_add_cancel_right, lift_toRegister hx] at h10
        have h11 := h.injOn ((h.perm_mem k x'').2 hx'') hx.1 h10
        exact ha0 k x'' hx'' h7 (by rw [← h3, hx', ← h11, Equiv.symm_apply_apply])
      · rfl
    · have h4 := h.perm k x' hxS h3
      rw [hxx] at h4
      have h5 : j x' = j x + -w k := by rw [h4, add_neg_cancel_right]
      by_cases h6 : x' ∈ sectorIn S j R
      · rw [← hf1 _ h6, shiftOp_apply_of_eq (l' := toRegister j x')
          (by rw [lift_toRegister h6, lift_toRegister hx, h5]), mulFun_apply, lift_toRegister h6]
      · rw [hy _ h6, mul_zero, mul_zero]
        refine shiftOp_apply_of_ne (fun l' hl' ↦ h6 ⟨hxS, fun i ↦ ?_⟩) _
        rw [h5, ← lift_toRegister hx, ← hl']
        exact (l' i).2

/-- **The gap of a system of shifts at weak coupling**, uniform in the number of variables and
without truncation. -/
theorem exists_isGappedGroundStateOn (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (hd : Tendsto 𝓗.diag cofinite atTop) (hv : 0 ≤ v) (hΔ : 0 < Δ)
    (hsize : ∀ x, Q x → Δ * (univ.filter fun i ↦ x i ≠ 0).card ≤ ∑ i, φ i (x i)) (hk₀ : 0 < k₀)
    (hk : ∀ k, (p k).card ≤ k₀) (hn : ∀ i, (univ.filter fun k ↦ i ∈ p k).card ≤ n)
    (hsmall : 2 * (k₀ + 2) * Real.exp 1 * n * v < Δ) (hm0 : 0 < m)
    (hm : ∀ x, x ≠ 0 → Q x → m ≤ ∑ i, φ i (x i) -
      2 * Real.exp 1 * n * v * (univ.filter fun i ↦ x i ≠ 0).card) :
    ∃ Ω, 𝓗.IsGappedGroundStateOn S Ω (𝓗.groundEnergy S) m := by
  classical
  obtain ⟨x₀, hx₀, hjx₀⟩ := (h.mem_iff 0).1 h.zero_mem
  obtain ⟨ψ₀, h1, h2, h3⟩ := exists_apply_eq_groundEnergy hd (isSelfAdjoint_hoppingPart 𝓗)
    (S := S) ⟨x₀, hx₀⟩ fun y hy x hx ↦ by
      rw [hoppingPart_apply]
      refine sum_eq_zero fun k _ ↦ ?_
      rw [hy _ (fun h4 ↦ hx ((h.perm_mem k x).1 h4)), hy _ (fun h4 ↦ hx ?_), mul_zero, mul_zero,
        add_zero]
      rw [← h.perm_mem k, Equiv.apply_symm_apply] at h4
      exact h4
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨x₁, hx₁⟩ := hd.exists_forall_le
  -- the gap on the registers
  have key : ∀ R : Finset G, ∃ χ : ℓ²(X, ℂ), ‖χ‖ = 1 ∧
      ∀ y ∈ trialStates (sectorIn S j (insert 0 R)), (𝓗.groundEnergy S + m) * ‖y‖ ^ 2 ≤
        energy 𝓗.diag (hoppingPart 𝓗) y + m * ‖inner ℂ χ y‖ ^ 2 := fun R ↦ by
    have : Fact ((0 : G) ∈ insert 0 R) := ⟨mem_insert_self 0 R⟩
    set S' := sectorIn S j (insert 0 R) with hS'
    have hx₀' : x₀ ∈ S' := ⟨hx₀, fun i ↦ by rw [hjx₀]; exact mem_insert_self 0 R⟩
    obtain ⟨χ, h4, h5⟩ := (h.isClusterSystem (R := insert 0 R) hv hΔ hsize hk₀ hk hn
      hsmall).exists_gap (T := cutHopping 𝓗 S') hd (isSelfAdjoint_cutHopping 𝓗 S') (S := S')
      (fun y _ x hx ↦ cutHopping_apply_of_notMem y hx) (j := toRegister j)
      (fun x hx x' hx' hxx ↦ h.injOn hx.1 hx'.1 (by
        rw [← lift_toRegister hx, ← lift_toRegister hx', hxx]))
      (fun l ↦ ⟨fun hl ↦ by
        obtain ⟨x, hx, h6⟩ := (h.mem_iff _).1 hl
        have hx' : x ∈ S' := ⟨hx, fun i ↦ by rw [h6]; exact (l i).2⟩
        exact ⟨x, hx', lift_injective (by rw [lift_toRegister hx', h6])⟩, fun ⟨x, hx, h6⟩ ↦ by
          rw [← h6, lift_toRegister hx]
          exact (h.mem_iff _).2 ⟨x, hx.1, rfl⟩⟩)
      (c₀ := c₀) (fun x hx ↦ by
        rw [h.diag x hx.1]
        congr 1
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← lift_apply, lift_toRegister hx]) h.norm_phase
      (fun y f hy hf1 hf2 x hx ↦ by
        rw [h.sum_hopTerm_apply hy hf1 hf2 hx, cutHopping_apply_of_mem hy hx]) hm0
      (fun l hl0 hl ↦ by
        refine (hm (lift l) (fun h6 ↦ hl0 (lift_injective (h6.trans lift_zero.symm)))
          hl).trans_eq ?_
        rw [size, excited]
        congr 4
        ext i
        simp [lift_eq_zero_iff])
    refine ⟨χ, h4, fun y hy ↦ ?_⟩
    have h6 := h5 y hy
    rw [groundEnergy_cutHopping, energy_cutHopping _ fun _ ↦ apply_eq_zero_of_mem_trialStates hy]
      at h6
    refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans h6
    exact add_le_add_left (groundEnergy_anti hx₁ _ ⟨x₀, hx₀'⟩ fun x hx ↦ hx.1) m
  choose χ hχ1 hχ using key
  refine ⟨ψ₀, HopData.isGappedGroundStateOn_of_le h1 h2 h3 fun y hyS ↦ ?_⟩
  refine add_mul_norm_sq_le_energy_of_eventually (U := atTop) (χ := χ) (fun R ↦ (hχ1 R).le) hm0
    (fun y hy ↦ ?_) h1 h2 (summable_diag_of_apply_eq h3)
    (by rw [energy_eq_of_apply_eq h3, h1, one_pow, mul_one, Complex.ofReal_re]; exact le_rfl)
    (fun x ↦ apply_eq_zero_of_mem_trialStates hyS)
    (summable_of_mem_trialStates hyS fun x hx ↦ by rw [hx]; simp)
  refine eventually_atTop.2 ⟨hy.1.toFinset.biUnion fun x ↦ univ.image (j x), fun R hR ↦ hχ R y
    ⟨hy.1, fun x hx ↦ ⟨hy.2 hx, fun i ↦ mem_insert_of_mem (hR (mem_biUnion.2
      ⟨x, hy.1.mem_toFinset.2 hx, mem_image_of_mem (j x) (mem_univ i)⟩))⟩⟩⟩

end IsLocalShiftSystem

end FluxTail

end LGT
