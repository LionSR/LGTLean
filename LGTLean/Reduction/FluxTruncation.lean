/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateLinkTail
import LGTLean.Reduction.LocalShiftSystem
import LGTLean.Reduction.PenalizedGap
import LGTLean.Reduction.WeakPerturbation

/-!
# Truncating the flux changes local mean values by an amount independent of the volume

Let `E` be a finite set of links, `G` a countable commutative group, and

`H = Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{w_k}†)`,  `(T_w ψ)(l) = ψ(l + w)`

on `ℓ²(E → G)` (`LGT.FluxTail.IsFluxSystem`), as for a lattice gauge theory with an abelian group in
the flux basis: `φ` is the electric energy, unbounded in general, and `w_k` the flux of a plaquette.
Every `w_k` changes at most `k₀` links and every link is changed by at most `n` of the `w_k`.
Assume strong coupling, `4 (k₀ + 2) e n c < Δ`, where `φ(0) = 0` and `φ(b) ≥ Δ` for `b ≠ 0`.

For a finite register `R ⊆ G`, `0 ∈ R`, let `H_R` be the matrix of `H` between the configurations
with values in `R`. It has a unique ground state `Φ`, with a gap of at least `m = Δ - 4 e n c`
(`LGT.FluxTail.IsFluxSystem.exists_isGapped_boxMatrix`). Let `Ω` be the ground state of `H`, let the
size `|·|` of the fluxes change by at most one on every link under `w_k`, let `φ(b) ≥ f(j) > 0` for
`|b| ≥ j ≥ 1`, and let `R` contain all `b` with `|b| ≤ M`. For every bounded operator `A` localized
on a set `Y` of links

`|⟨Φ, A Φ⟩ - ⟨Ω, A Ω⟩| ≤ 2 ‖A‖ (Π_{j=1}^M 2 n c / f(j))^{1/2} Σ_k e^{-μ r(k)/2}`,

where `r(k)` is a number of steps through overlapping supports in which `w_k` is not reached from
`Y`, and `μ > 0` depends on `m`, `c`, `n` and `k₀` only
(`LGT.FluxTail.IsFluxSystem.norm_vectorFunctional_boxIncl_sub_le`). In a lattice of finite dimension
the sum over `k` is bounded by a multiple of `|Y|`, independent of the volume. No such bound is
claimed, or to be expected, for the distance of the two states themselves.

*Proof.* `H_R` is the restriction to its box of the Hamiltonian `H'` on `ℓ²(E → G)` in which every
shift is cut off at the boundary of the register, that is, connects `l` with `l + w_k` only if both
have values in `R` on the links that `w_k` changes (`LGT.FluxTail.registerBox`). This is a local
condition, so that `H = H' + Σ_k D_k` with local terms `D_k`, bounded by `2c`. Restore the `D_k` one
by one. All the intermediate Hamiltonians have the gap `m`
(`LGT.FluxTail.exists_isGappedGroundState_cutShiftTerm`), as the expansion of
`LGTLean/Reduction/LocalShiftSystem.lean` allows coefficients that depend on the variables. By
`LGT.norm_vectorFunctional_sub_le_sqrt` the change of the mean value of `A` due to `D_k` is at most
a multiple of the square root of `‖D_k ψ‖` times the exponential of the distance, where `ψ` is the
ground state of the intermediate Hamiltonian; and `‖D_k ψ‖` is small by the tail of the flux of one
link, `LGT.FluxTail.norm_cut_size_le_prod`, uniformly in the volume and in the terms restored.

The statements and the constants are the library's own, and the constants are not optimal. Strong
coupling is used only for the gap of the intermediate Hamiltonians, but it is a restriction of the
theorem. The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.registerBox` — the configurations that a shift does not lead out of the register.
* `LGT.FluxTail.cutInteraction` — the truncated shifts and the remainders as an interaction.
* `LGT.FluxTail.truncationRate` — the rate `μ`.

## Main results

* `LGT.FluxTail.IsGappedGroundState.vectorFunctional_eq` — the mean values in a gapped ground state
  are determined by the Hamiltonian.
* `LGT.FluxTail.exists_isGappedGroundState_cutShiftTerm` — the gap does not depend on where the
  shifts are cut off.
* `LGT.FluxTail.IsFluxSystem.exists_isGapped_boxMatrix` — the truncated Hamiltonian has a gapped
  ground state.
* `LGT.FluxTail.IsFluxSystem.norm_vectorFunctional_boxIncl_sub_le` — **truncating the flux changes
  local mean values by an amount independent of the volume**.
-/

open Finset Filter Matrix ManyBody
open scoped ComplexConjugate lp InnerProductSpace

noncomputable section

namespace ManyBody

/-- The terms reached through overlapping supports, for an interaction in which a support may occur
several times. -/
theorem mem_ball_of_comp {V K K' : Type*} [DecidableEq K] [DecidableEq K'] {S : K → Finset V}
    {Y : Finset V} (f : K' → K) [IsLocallyFinite S] [IsLocallyFinite fun j ↦ S (f j)] {r : ℕ}
    {j : K'} (hj : j ∈ ball (fun j ↦ S (f j)) Y r) : f j ∈ ball S Y r := by
  have h : ∀ r, ∀ j ∈ reach (fun j ↦ S (f j)) Y r, f j ∈ reach S Y r := fun r ↦ by
    induction r with
    | zero =>
      intro j hj
      exact (mem_reach_zero (S := S)).2 ((mem_reach_zero (S := fun j ↦ S (f j))).1 hj)
    | succ r ih =>
      intro j hj
      obtain ⟨i, hi, hij⟩ := mem_reach_succ.1 hj
      exact mem_reach_succ.2 ⟨f i, ih i hi, (mem_near (S := S)).2
        ((mem_near (S := fun j ↦ S (f j))).1 hij)⟩
  obtain ⟨r', hr', h1⟩ := mem_ball.1 hj
  exact mem_ball.2 ⟨r', hr', h r' j h1⟩

end ManyBody

namespace LGT

open LocalNet ClusterAlgebra

namespace FluxTail

open UniformTrotter

/-! ### Uniqueness of the mean values -/

section Unique

variable {X : Type*} {d : X → ℝ} {V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {ψ ψ' : ℓ²(X, ℂ)} {E E' m m' : ℝ}

/-- **The mean values in a gapped ground state are determined by the Hamiltonian.** Let `ψ` be a
ground state of `d + V` with a gap, and `ψ'` a normalized eigenvector with an eigenvalue `E'` that
is at most the energy `E` of `ψ`. Then all mean values in `ψ'` and `ψ` agree. -/
theorem IsGappedGroundState.vectorFunctional_eq (h : IsGappedGroundState d V ψ E m) (hm : 0 < m)
    (hψ' : ‖ψ'‖ = 1) (h' : ∀ x, d x * ψ' x + V ψ' x = E' * ψ' x) (hE : E' ≤ E) :
    vectorFunctional ψ' = vectorFunctional ψ := by
  have h1 := h.mul_norm_sq_le (u := ψ') (r := ((E' - E : ℝ) : ℂ) • ψ') fun x ↦ by
    change d x * ψ' x + V ψ' x = E * ψ' x + ((E' - E : ℝ) : ℂ) * ψ' x
    push_cast
    linear_combination h' x
  have hψ : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  set α := inner ℂ ψ ψ' with hα
  set v := ψ' - α • ψ with hv
  have h2 : inner ℂ v ψ = (0 : ℂ) := by
    rw [hv, inner_sub_left, inner_smul_left, hψ, hα, inner_conj_symm, mul_one, sub_self]
  have h3 : inner ℂ v ψ' = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ψ' = α • ψ + v from (add_sub_cancel _ _).symm, inner_add_right, inner_smul_right, h2,
      mul_zero, zero_add, inner_self_eq_norm_sq_to_K]
    simp
  rw [inner_smul_right, h3, ← Complex.ofReal_mul, Complex.ofReal_re] at h1
  have h4 : v = 0 := by
    refine norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
    nlinarith [sq_nonneg ‖v‖]
  have h5 : ψ' = α • ψ := sub_eq_zero.1 h4
  have h6 : conj α * α = 1 := by
    have h7 := congrArg norm h5
    rw [hψ', norm_smul, h.norm_eq_one, mul_one] at h7
    rw [Complex.conj_mul', ← h7]
    simp
  refine ContinuousLinearMap.ext fun A ↦ ?_
  rw [vectorFunctional_apply, vectorFunctional_apply, h5, map_smul, inner_smul_left,
    inner_smul_right, ← mul_assoc, h6, one_mul]

end Unique

/-! ### The terms cut off at the boundary of the register -/

variable {E G K : Type*} [AddCommGroup G]

variable (E) in
/-- The configurations with values in the register among all configurations. -/
abbrev registerEmb (R : Finset G) : (E → R) ↪ (E → G) := ⟨lift, lift_injective⟩

/-- **The configurations that a shift does not lead out of the register**: `l_e ∈ R` and
`l_e + w_e ∈ R` for all the links `e` that the shift changes. -/
def registerBox (R : Finset G) (w : E → G) : Set (E → G) :=
  {l | ∀ e, w e ≠ 0 → l e ∈ R ∧ l e + w e ∈ R}

variable {R : Finset G} {c : ℝ} {w : E → G}

/-- On the states with values in the register, the shift cut off at its boundary is the matrix of
the shift between the configurations with values in the register. -/
theorem cutShiftTerm_registerBox_apply {y : ℓ²(E → G, ℂ)} (hy : ∀ l, (∃ e, l e ∉ R) → y l = 0)
    (l : E → G) : cutShiftTerm c w (registerBox R w) y l =
      cut {l : E → G | ∀ e, l e ∈ R} (cutShiftTerm c w Set.univ y) l := by
  classical
  by_cases hl : l ∈ {l : E → G | ∀ e, l e ∈ R}
  · rw [cut_apply_of_mem hl, cutShiftTerm_apply, cutShiftTerm_apply]
    simp only [Set.mem_univ, ite_true]
    congr 1
    · by_cases h1 : l ∈ registerBox R w
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1, zero_mul, hy (l + w), mul_zero]
        simp only [registerBox, Set.mem_ofPred_eq, not_forall, not_and_or] at h1
        obtain ⟨e, -, h2 | h2⟩ := h1
        exacts [absurd (hl e) h2, ⟨e, h2⟩]
    · by_cases h1 : l - w ∈ registerBox R w
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1, zero_mul, hy (l - w), mul_zero]
        simp only [registerBox, Set.mem_ofPred_eq, not_forall, not_and_or] at h1
        obtain ⟨e, -, h2 | h2⟩ := h1
        exacts [⟨e, h2⟩, absurd (hl e) (by simpa using h2)]
  · rw [cut_apply_of_notMem hl, cutShiftTerm_apply]
    simp only [Set.mem_ofPred_eq, not_forall] at hl
    obtain ⟨e, he⟩ := hl
    have h1 : ∀ l' : E → G, l' e = l e → y l' = 0 := fun l' h ↦ hy l' ⟨e, by rwa [h]⟩
    by_cases hw : w e = 0
    · rw [h1 (l + w) (by simp [hw]), h1 (l - w) (by simp [hw]), mul_zero, mul_zero, add_zero]
    · rw [ite_eq_right fun h ↦ he (h e hw).1, ite_eq_right fun h ↦ he ?_, zero_mul, zero_mul,
        add_zero]
      simpa using (h e hw).2

/-- Whether a shift is cut off depends only on the links that it changes. -/
theorem mem_registerBox_iff {x y : E → G} (h : ∀ e, w e ≠ 0 → x e = y e) :
    x ∈ registerBox R w ↔ y ∈ registerBox R w :=
  forall_congr' fun e ↦ forall_congr' fun he ↦ by rw [h e he]

/-- **The part of a shift that leaves the register** is small in a state with small tails. -/
theorem norm_cutShiftTerm_compl_registerBox_le [Fintype E] [DecidableEq G] (hc : 0 ≤ c) {k₀ : ℕ}
    (hk : (univ.filter fun e ↦ w e ≠ 0).card ≤ k₀) {N : G → ℕ}
    (hN : ∀ e b, N b ≤ N (b + w e) + 1 ∧ N (b + w e) ≤ N b + 1) {M : ℕ}
    (hR : ∀ b, N b ≤ M → b ∈ R) {ψ : ℓ²(E → G, ℂ)} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ e, ‖cut {l : E → G | M ≤ N (l e)} ψ‖ ≤ t) :
    ‖cutShiftTerm c w (registerBox R w)ᶜ ψ‖ ≤ 2 * c * (√k₀ * t) := by
  classical
  set P : Set (E → G) := {l | ∃ e, w e ≠ 0 ∧ M ≤ N (l e)} with hP
  have h1 : ∀ l ∈ (registerBox R w)ᶜ, l ∈ P ∧ l + w ∈ P := fun l hl ↦ by
    simp only [registerBox, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or] at hl
    obtain ⟨e, he, h2⟩ := hl
    have h3 := hN e (l e)
    have h4 : M ≤ N (l e) ∧ M ≤ N (l e + w e) := by
      rcases h2 with h2 | h2
      · have := not_le.1 fun h ↦ h2 (hR _ h)
        omega
      · have := not_le.1 fun h ↦ h2 (hR _ h)
        omega
    exact ⟨⟨e, he, h4.1⟩, ⟨e, he, h4.2⟩⟩
  have h2 := norm_cut_shiftTerm_le hc (w := w) (B := (registerBox R w)ᶜ) (P := Set.univ) (P' := P)
    (fun l hl ↦ ⟨fun _ ↦ (h1 l hl).2, fun _ ↦ (h1 l hl).1⟩) ψ
  have h3 : ∀ y : ℓ²(E → G, ℂ), cut Set.univ y = y := fun y ↦
    lp.ext <| funext fun l ↦ cut_apply_of_mem (Set.mem_univ l) y
  rw [h3] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h4 := norm_sq_cut_le_sum (L := univ.filter fun e ↦ w e ≠ 0) (B := P)
    (S := fun e ↦ {l | M ≤ N (l e)}) (fun l ⟨e, he, hl⟩ ↦ ⟨⟨e, by simpa using he⟩, hl⟩) ψ
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k₀)]
  refine h4.trans ((sum_le_sum (g := fun _ ↦ t ^ 2) fun e _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (ht e.1) 2).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)

/-! ### The gap of the Hamiltonians with shifts that are cut off -/

section Gap

variable {w : K → E → G} {φ : G → ℝ} {Δ : ℝ} {n k₀ : ℕ} [Fintype E]

open Classical in
/-- The Hamiltonian `Σ_e φ(l_e) + Σ_k A_k` with the shifts `A_k` by `w_k` on the sets `B_k`, as a
diagonal term with weighted permutations. -/
def cutShiftData (φ : G → ℝ) (c : ℝ) (w : K → E → G) (B : K → Set (E → G)) : HopData (E → G) K where
  diag l := ∑ e, φ (l e)
  perm k := Equiv.addRight (w k)
  coeff k l := if l ∈ B k then ((-c : ℝ) : ℂ) else 0
  bound _ := |c|
  norm_coeff_le k l := by split_ifs <;> simp

variable [Fintype K]

/-- The shifts of `LGT.FluxTail.cutShiftData`. -/
theorem hoppingPart_cutShiftData (B : K → Set (E → G)) :
    hoppingPart (cutShiftData φ c w B) = ∑ k, cutShiftTerm c (w k) (B k) := rfl

/-- The gap at strong coupling, compared with the coefficient of the shifts. -/
theorem four_mul_exp_mul_lt (hc : 0 ≤ c) (hn0 : 0 < n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) :
    4 * (k₀ + 1) * Real.exp 1 * n * c ≤ Δ - 4 * Real.exp 1 * n * c ∧
      0 < Δ - 4 * Real.exp 1 * n * c := by
  have h1 : 0 ≤ Real.exp 1 * n * c := by positivity
  have h2 : (0 : ℝ) ≤ k₀ * (Real.exp 1 * n * c) := by positivity
  constructor <;> nlinarith

/-- **The gap does not depend on where the shifts are cut off.** Let `φ(0) = 0` and `φ ≥ Δ > 0` off
zero, let every shift change at most `k₀` of the variables and every variable be changed by at most
`n` of the shifts, and `4 (k₀ + 2) e n c < Δ`. For all sets `B_k` that depend only on the variables
that `w_k` changes, the Hamiltonian with the shifts on the sets `B_k` has a unique ground state,
with a gap of at least `Δ - 4 e n c`. -/
theorem exists_isGappedGroundState_cutShiftTerm
    (hd : Tendsto (fun l : E → G ↦ ∑ e, φ (l e)) cofinite atTop) (hc : 0 ≤ c) (hφ0 : φ 0 = 0)
    (hφ : ∀ b ≠ 0, Δ ≤ φ b) (hΔ : 0 < Δ) (hk₀ : 0 < k₀) [DecidableEq G]
    (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn0 : 0 < n) (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) (B : K → Set (E → G))
    (hB : ∀ k x y, (∀ e, w k e ≠ 0 → x e = y e) → (x ∈ B k ↔ y ∈ B k)) :
    ∃ ψ E₀, IsGappedGroundState (fun l : E → G ↦ ∑ e, φ (l e)) (∑ k, cutShiftTerm c (w k) (B k))
      ψ E₀ (Δ - 4 * Real.exp 1 * n * c) := by
  classical
  have hm := (four_mul_exp_mul_lt hc hn0 hsmall).2
  have hv0 : ∀ k x, ‖(if x ∈ B k then ((-c : ℝ) : ℂ) else 0)‖ ≤ c := fun k x ↦ by
    split_ifs
    · rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hc]
    · rwa [norm_zero]
  have h0 : IsLocalShiftSystem (cutShiftData φ c w B) Set.univ id (fun _ ↦ 1) (fun _ ↦ φ) 0
      (fun _ ↦ True) (fun k l ↦ if l ∈ B k then ((-c : ℝ) : ℂ) else 0) w
      (fun k ↦ univ.filter fun e ↦ w k e ≠ 0) (2 * c) :=
    { perm_mem := fun _ _ ↦ by simp
      injOn := Function.injective_id.injOn
      mem_iff := fun l ↦ ⟨fun _ ↦ ⟨l, Set.mem_univ _, rfl⟩, fun _ ↦ trivial⟩
      zero_mem := trivial
      add_mem := fun _ _ _ _ _ ↦ trivial
      norm_phase := fun _ ↦ norm_one
      diag := fun x _ ↦ by rw [zero_add]; rfl
      map_zero := fun _ ↦ hφ0
      coeff := fun k x _ ↦ by rw [one_mul, mul_one]; rfl
      perm := fun k x _ _ ↦ rfl
      shift_mem := fun k x _ ↦ Iff.rfl
      isLocal := fun k x y h ↦ if_congr (hB k x y fun e he ↦
        h e (mem_filter.2 ⟨mem_univ _, he⟩)) rfl rfl
      support := fun k i hi ↦ mem_filter.2 ⟨mem_univ _, hi⟩
      norm_le := fun k x ↦ (add_le_add (hv0 k _) (hv0 k _)).trans_eq (two_mul c).symm }
  have h1 : ∀ x : E → G, ∀ e, Δ * ((if x e ≠ 0 then 1 else 0 : ℕ) : ℝ) ≤ φ (x e) := fun x e ↦ by
    by_cases he : x e = 0
    · simp [he, hφ0]
    · simpa [he] using hφ _ he
  have h2 : ∀ x : E → G, x ≠ 0 → Δ - 4 * Real.exp 1 * n * c ≤ ∑ e, φ (x e) -
      2 * Real.exp 1 * n * (2 * c) * (univ.filter fun e ↦ x e ≠ 0).card := fun x hx ↦ by
    rw [card_filter, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
    have h3 : ∀ e, (Δ - 4 * Real.exp 1 * n * c) * ((if x e ≠ 0 then 1 else 0 : ℕ) : ℝ) ≤
        φ (x e) - 2 * Real.exp 1 * n * (2 * c) * ((if x e ≠ 0 then 1 else 0 : ℕ) : ℝ) := fun e ↦ by
      have := h1 x e
      linarith
    obtain ⟨e, he⟩ := Function.ne_iff.1 hx
    refine le_trans ?_ ((h3 e).trans (single_le_sum (f := fun e ↦ φ (x e) - 2 * Real.exp 1 * n *
      (2 * c) * ((if x e ≠ 0 then 1 else 0 : ℕ) : ℝ)) (fun e _ ↦ ?_) (mem_univ e)))
    · simp [show x e ≠ 0 from he]
    · exact (mul_nonneg hm.le (Nat.cast_nonneg _)).trans (h3 e)
  obtain ⟨Ω, hΩ⟩ := h0.exists_isGappedGroundStateOn (n := n) (k₀ := k₀) hd (by positivity) hΔ
    (fun x _ ↦ by
      rw [card_filter, Nat.cast_sum, mul_sum]
      exact sum_le_sum fun e _ ↦ h1 x e) hk₀ hk
    (fun i ↦ by simpa using hn i) (lt_of_eq_of_lt (by ring) hsmall) hm fun x hx _ ↦ h2 x hx
  exact ⟨Ω, _, HopData.IsGappedGroundState.isGappedGroundState
    ⟨hΩ.norm_eq_one, hΩ.eigen, fun y ↦ hΩ.gap y fun x hx ↦ absurd (Set.mem_univ x) hx⟩⟩

/-! ### The interaction that restores the shifts one by one -/

variable [DecidableEq G]

/-- **The shifts cut off at the boundary of the register, and the parts that are cut off**, as an
interaction on the links with two terms for every shift. The first terms alone give the truncated
Hamiltonian, all terms the untruncated one. -/
def cutInteraction (R : Finset G) (c : ℝ) (w : K → E → G) :
    (linkNet E G).Interaction fun j : K ⊕ K ↦ univ.filter fun e ↦ w (Sum.elim id id j) e ≠ 0 where
  term := Sum.elim (fun k ↦ cutShiftTerm c (w k) (registerBox R (w k)))
    fun k ↦ cutShiftTerm c (w k) (registerBox R (w k))ᶜ
  mem := by
    rintro (k | k)
    · exact cutShiftTerm_mem_linkRegion c
        (fun e he ↦ by_contra fun h ↦ he (mem_filter.2 ⟨mem_univ _, h⟩)) fun x y h ↦
          mem_registerBox_iff fun e he ↦ h e (mem_filter.2 ⟨mem_univ _, he⟩)
    · exact cutShiftTerm_mem_linkRegion c
        (fun e he ↦ by_contra fun h ↦ he (mem_filter.2 ⟨mem_univ _, h⟩)) fun x y h ↦
          not_congr (mem_registerBox_iff fun e he ↦ h e (mem_filter.2 ⟨mem_univ _, he⟩))

/-- The interaction is uniformly bounded, with finite range. -/
theorem isUniform_cutInteraction (hc : 0 ≤ c)
    (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n) :
    (cutInteraction R c w).IsUniform (2 * n) k₀ (2 * c) where
  isSelfAdjoint_term := by
    rintro (k | k) <;> exact isSelfAdjoint_cutShiftTerm _ _ _
  bound_nonneg := by positivity
  norm_term_le := by
    rintro (k | k) <;> exact norm_cutShiftTerm_le hc _ _
  finite_setOf_mem _ := Set.toFinite _
  ncard_le e := by
    classical
    rw [Set.ncard_eq_toFinset_card']
    have h1 : {j : K ⊕ K | e ∈ univ.filter fun e ↦ w (Sum.elim id id j) e ≠ 0}.toFinset =
        (univ.filter fun k ↦ w k e ≠ 0).disjSum (univ.filter fun k ↦ w k e ≠ 0) := by
      ext (k | k) <;> simp
    rw [h1, card_disjSum, two_mul]
    exact add_le_add (hn e) (hn e)
  card_le j := hk _

variable [DecidableEq K]

open Classical in
/-- The sets on which the shifts are not cut off, if the parts with index in `F` are restored. -/
def restoredBox (R : Finset G) (w : K → E → G) (F : Finset (K ⊕ K)) (k : K) : Set (E → G) :=
  if Sum.inr k ∈ F then Set.univ else registerBox R (w k)

omit [Fintype E] [Fintype K] [DecidableEq G] in
/-- Whether a shift is cut off depends only on the links that it changes. -/
theorem mem_restoredBox_iff (F : Finset (K ⊕ K)) (k : K) {x y : E → G}
    (h : ∀ e, w k e ≠ 0 → x e = y e) : x ∈ restoredBox R w F k ↔ y ∈ restoredBox R w F k := by
  rw [restoredBox]
  split_ifs
  exacts [Iff.rfl, mem_registerBox_iff h]

/-- The truncated Hamiltonian with the parts with index in `F` restored. -/
theorem hamiltonianOn_cutInteraction {F : Finset (K ⊕ K)} (hF : univ.map .inl ⊆ F) :
    (cutInteraction R c w).hamiltonianOn F = ∑ k, cutShiftTerm c (w k) (restoredBox R w F k) := by
  classical
  have h1 : ∀ k : K, Sum.inl k ∈ F := fun k ↦ hF (by simp)
  have h2 : (cutInteraction R c w).hamiltonianOn F =
      ∑ j, if j ∈ F then (cutInteraction R c w).term j else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rfl
  rw [h2, Fintype.sum_sum_type, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [ite_eq_left (h1 k), restoredBox]
  split_ifs
  · exact cutShiftTerm_add_compl c (w k) _
  · exact add_zero _

/-! ### The truncated Hamiltonian -/

omit [Fintype E] [DecidableEq G] [DecidableEq K] in
/-- On the states with values in the register, the shifts cut off at its boundary are the matrix of
the shifts between the configurations with values in the register. -/
theorem sum_cutShiftTerm_registerBox_apply {y : ℓ²(E → G, ℂ)} (hy : ∀ l, (∃ e, l e ∉ R) → y l = 0) :
    (∑ k, cutShiftTerm c (w k) (registerBox R (w k))) y =
      cut {l : E → G | ∀ e, l e ∈ R} ((∑ k, cutShiftTerm c (w k) Set.univ) y) := by
  rw [_root_.sum_apply, _root_.sum_apply, map_sum]
  exact sum_congr rfl fun k _ ↦ lp.ext <| funext fun l ↦ cutShiftTerm_registerBox_apply hy l

omit [DecidableEq G] [DecidableEq K] in
/-- The shifts of the untruncated Hamiltonian. -/
theorem IsFluxSystem.hoppingPart_eq {𝓗 : HopData (E → G) K} (h : IsFluxSystem 𝓗 φ c w) :
    hoppingPart 𝓗 = ∑ k, cutShiftTerm c (w k) Set.univ := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
  rw [hoppingPart_apply, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  have h1 : (𝓗.perm k).symm l = l - w k := by
    rw [Equiv.symm_apply_eq, h.perm, sub_add_cancel]
  rw [cutShiftTerm_apply, h.coeff, h.coeff, h.perm, h1, Complex.conj_ofReal]
  simp only [Set.mem_univ, ite_true]

omit [DecidableEq K] in
/-- **The truncated Hamiltonian has a gapped ground state.** The matrix of the Hamiltonian between
the configurations with values in the register `R ∋ 0` has a unique ground state `Φ`, with a gap of
at least `Δ - 4 e n c`. Extended by zero, `Φ` is the ground state, with the same gap, of the
Hamiltonian on all configurations in which every shift is cut off at the boundary of the
register. -/
theorem IsFluxSystem.exists_isGapped_boxMatrix {𝓗 : HopData (E → G) K} (h : IsFluxSystem 𝓗 φ c w)
    (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hφ0 : φ 0 = 0)
    (hφ : ∀ b ≠ 0, Δ ≤ φ b) (hΔ : 0 < Δ) (hk₀ : 0 < k₀)
    (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn0 : 0 < n) (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) (hR0 : (0 : G) ∈ R) [DecidableEq E] :
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ (E → R)), ‖Φ‖ = 1 ∧
      IsGapped (boxMatrix (registerEmb E R) 𝓗.diag (hoppingPart 𝓗)) E₁
        (Δ - 4 * Real.exp 1 * n * c) ∧
      groundSpace (boxMatrix (registerEmb E R) 𝓗.diag (hoppingPart 𝓗)) E₁ =
        Submodule.span ℂ {Φ} ∧
      IsGappedGroundState 𝓗.diag (∑ k, cutShiftTerm c (w k) (registerBox R (w k)))
        (boxIncl (registerEmb E R) Φ) E₁ (Δ - 4 * Real.exp 1 * n * c) := by
  classical
  have hm := (four_mul_exp_mul_lt hc hn0 hsmall).2
  have hdiag : 𝓗.diag = fun l ↦ ∑ e, φ (l e) := funext h.diag
  rw [hdiag] at hd ⊢
  obtain ⟨ψ, E₁, hψ⟩ := exists_isGappedGroundState_cutShiftTerm hd hc hφ0 hφ hΔ hk₀ hk hn0 hn hsmall
    (fun k ↦ registerBox R (w k)) fun k x y ↦ mem_registerBox_iff
  set T := ∑ k, cutShiftTerm c (w k) (registerBox R (w k)) with hT
  have hTs : IsSelfAdjoint T := isSelfAdjoint_sum _ fun k _ ↦ isSelfAdjoint_cutShiftTerm _ _ _
  set ι := registerEmb E R with hι
  have hrange : Set.range ι = {l : E → G | ∀ e, l e ∈ R} := Set.ext fun l ↦
    ⟨fun ⟨x, hx⟩ e ↦ hx ▸ (x e).2, fun hl ↦ exists_lift_eq hl⟩
  -- the ground state vanishes outside the register
  have h1 : ∀ l, (∃ e, l e ∉ R) → ψ l = 0 := fun l ⟨e, he⟩ ↦ by
    have h2 := mul_norm_cut_flux_le (d := fun l ↦ ∑ e, φ (l e)) (fun _ ↦ rfl) hφ0 hc
      (fun y hy ↦ hψ.mul_norm_sq_le_energy hTs hm.le hy.1) hψ.eigen e
      (fun k hk x y hxy ↦ mem_registerBox_iff fun e' he' ↦ hxy e' fun h ↦ he' (h ▸ hk)) (hn e)
      (Z := {b | b ∉ R}) (Z' := ∅) hΔ.le (fun b hb ↦ hφ b fun h ↦ hb (h ▸ hR0))
      fun k hk l hl ↦ ⟨fun h ↦ h (hl e hk).1, fun h ↦ h (hl e hk).2⟩
    have h3 : cut {l : E → G | l e ∈ (∅ : Set G)} ψ = 0 := lp.ext <| funext fun l ↦
      cut_apply_of_notMem (by simp) ψ
    rw [h3, norm_zero, mul_zero] at h2
    have h4 : cut {l : E → G | l e ∈ {b | b ∉ R}} ψ = 0 :=
      norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h2 hΔ)
    rw [← cut_apply_of_mem (B := {l : E → G | l e ∈ {b | b ∉ R}}) he ψ, h4]
    rfl
  have hψι : boxIncl ι (boxRestr ι ψ) = ψ := by
    rw [boxIncl_boxRestr, hrange]
    refine lp.ext <| funext fun l ↦ ?_
    by_cases hl : l ∈ {l : E → G | ∀ e, l e ∈ R}
    · exact cut_apply_of_mem hl ψ
    · rw [cut_apply_of_notMem hl, h1 l (by simpa using hl)]
  have hnorm : ‖boxRestr ι ψ‖ = 1 := by
    rw [← (boxIncl ι).norm_map, hψι, hψ.norm_eq_one]
  -- the two Hamiltonians agree on the register
  have hbox : ∀ v : EuclideanSpace ℂ (E → R), ∀ l, (∃ e, l e ∉ R) → boxIncl ι v l = 0 :=
    fun v l ⟨e, he⟩ ↦ boxIncl_apply_of_notMem ι v (by rw [hrange]; exact fun h ↦ he (h e))
  have hTι : ∀ (v : EuclideanSpace ℂ (E → R)) (i : E → R),
      T (boxIncl ι v) (ι i) = hoppingPart 𝓗 (boxIncl ι v) (ι i) := fun v i ↦ by
    rw [hT, sum_cutShiftTerm_registerBox_apply (hbox v), h.hoppingPart_eq,
      cut_apply_of_mem (hrange ▸ Set.mem_range_self i)]
  have hmat : boxMatrix ι (fun l ↦ ∑ e, φ (l e)) (hoppingPart 𝓗) =
      boxMatrix ι (fun l ↦ ∑ e, φ (l e)) T := by
    rw [boxMatrix, boxMatrix]
    exact congrArg _ (Matrix.ext fun i j ↦ (hTι _ i).symm)
  rw [hmat]
  obtain ⟨h2, h3⟩ := isGapped_of_eigenvector (isHermitian_boxMatrix hTs) hm hnorm
    (H := boxMatrix ι (fun l ↦ ∑ e, φ (l e)) T) (E₀ := E₁) (by
      ext i
      rw [toEuclideanLin_boxMatrix, hψι]
      exact hψ.eigen (ι i)) fun v hv ↦ by
        rw [re_inner_boxMatrix, ← (boxIncl ι).norm_map v]
        refine hψ.gap _ (finite_support_boxIncl ι v) ?_
        rw [← hψι, inner_boxIncl]
        convert hv
        ext i
        rw [boxRestr_apply, boxIncl_apply_self]
  exact ⟨E₁, boxRestr ι ψ, hnorm, h2, h3, hψι.symm ▸ hψ⟩

omit [DecidableEq K] in
/-- An eigenvector of the truncated Hamiltonian, extended by zero, is an eigenvector of the
Hamiltonian in which every shift is cut off at the boundary of the register. -/
theorem IsFluxSystem.eigen_boxIncl {𝓗 : HopData (E → G) K} (h : IsFluxSystem 𝓗 φ c w)
    [DecidableEq E] {Φ : EuclideanSpace ℂ (E → R)} {E₁ : ℝ}
    (hΦ : toEuclideanLin (boxMatrix (registerEmb E R) 𝓗.diag (hoppingPart 𝓗)) Φ = (E₁ : ℂ) • Φ)
    (l : E → G) : 𝓗.diag l * boxIncl (registerEmb E R) Φ l +
      (∑ k, cutShiftTerm c (w k) (registerBox R (w k))) (boxIncl (registerEmb E R) Φ) l =
        E₁ * boxIncl (registerEmb E R) Φ l := by
  have h1 : ∀ l : E → G, (∃ e, l e ∉ R) → boxIncl (registerEmb E R) Φ l = 0 := fun l ⟨e, he⟩ ↦
    boxIncl_apply_of_notMem _ Φ fun ⟨x, hx⟩ ↦ he (hx ▸ (x e).2)
  rw [sum_cutShiftTerm_registerBox_apply h1, ← h.hoppingPart_eq]
  by_cases hl : l ∈ {l : E → G | ∀ e, l e ∈ R}
  · obtain ⟨x, rfl⟩ : ∃ x, registerEmb E R x = l := exists_lift_eq hl
    have h2 := congrArg (fun v : EuclideanSpace ℂ (E → R) ↦ v x) hΦ
    rw [cut_apply_of_mem hl, boxIncl_apply_self, ← toEuclideanLin_boxMatrix]
    exact h2
  · rw [cut_apply_of_notMem hl, h1 l (by simpa using hl), mul_zero, mul_zero, add_zero]

/-! ### The mean values of local operators -/

omit [Fintype K] [DecidableEq G] in
/-- A sum over the links of functions of the flux of one link is on-site. -/
theorem isOnSite_sum (φ : G → ℝ) : IsOnSite (linkNet E G) fun l : E → G ↦ ∑ e, φ (l e) :=
  isOnSite_of_add fun Y ↦ by
    classical
    refine ⟨fun l ↦ ∑ e ∈ Y, φ (l e), fun l ↦ ∑ e ∈ Yᶜ, φ (l e),
      fun l ↦ (sum_add_sum_compl _ _).symm, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · exact sum_congr rfl fun e he ↦ congrArg φ (hxy e he)
    · exact sum_congr rfl fun e he ↦ congrArg φ (hxy e (mem_compl.1 he))

/-- The rate at which the influence of a shift decays with its distance, for the gap `m`. -/
def truncationRate (m c : ℝ) (n k₀ : ℕ) : ℝ :=
  m ^ 2 / (m ^ 2 + 2 * (8 * Real.exp 1 * k₀ * n * c) ^ 2)

theorem truncationRate_pos {m : ℝ} (hm : 0 < m) (c : ℝ) (n k₀ : ℕ) :
    0 < truncationRate m c n k₀ := by
  rw [truncationRate]
  positivity

/-- **Truncating the flux changes the mean values of local operators by an amount independent of
the volume.** Let `H = Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{w_k}†)` with `φ(0) = 0`, `φ ≥ Δ > 0` off
zero and `4 (k₀ + 2) e n c < Δ`, where every `w_k` changes at most `k₀` links and every link is
changed by at most `n` of the `w_k`. Let the size `|·|` change by at most one on every link under
the `w_k`, let `φ(b) ≥ f(j) > 0` for `|b| ≥ j ≥ 1`, and let the finite set `R ∋ 0` contain all `b`
with `|b| ≤ M`. Let `Ω` be the ground state of `H`, and let `Φ` be a normalized eigenvector, with
the least eigenvalue, of the matrix of `H` between the configurations with values in `R`. For every
bounded operator `A` localized on a set `Y` of links

`|⟨Φ, A Φ⟩ - ⟨Ω, A Ω⟩| ≤ 2 ‖A‖ (Π_{j=1}^M 2 n c / f(j))^{1/2} Σ_k e^{-μ r(k)/2}`,

if `w_k` is not reached from `Y` in fewer than `r(k)` steps through overlapping supports, with
`μ = m²/(m² + 2 (8 e k₀ n c)²)` and `m = Δ - 4 e n c`. -/
theorem IsFluxSystem.norm_vectorFunctional_boxIncl_sub_le [Countable G]
    {𝓗 : HopData (E → G) K} (h : IsFluxSystem 𝓗 φ c w)
    (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hφ0 : φ 0 = 0)
    (hφ : ∀ b ≠ 0, Δ ≤ φ b) (hΔ : 0 < Δ) (hk₀ : 0 < k₀)
    (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn0 : 0 < n) (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) {N : G → ℕ}
    (hN : ∀ k e b, N b ≤ N (b + w k e) + 1 ∧ N (b + w k e) ≤ N b + 1) {f : ℕ → ℝ}
    (hf0 : ∀ j, 0 < f (j + 1)) (hf : ∀ j b, j + 1 ≤ N b → f (j + 1) ≤ φ b) {M : ℕ}
    (hR0 : (0 : G) ∈ R) (hR : ∀ b, N b ≤ M → b ∈ R) [DecidableEq E]
    {Ω : ℓ²(E → G, ℂ)} {E₀ Δ' : ℝ} (hΩ : IsGappedGroundState 𝓗.diag (hoppingPart 𝓗) Ω E₀ Δ')
    (hΔ' : 0 < Δ') {Φ : EuclideanSpace ℂ (E → R)} {E₁ : ℝ} (hΦ1 : ‖Φ‖ = 1)
    (hΦ : toEuclideanLin (boxMatrix (registerEmb E R) 𝓗.diag (hoppingPart 𝓗)) Φ = (E₁ : ℂ) • Φ)
    (hE₁ : ∀ v : EuclideanSpace ℂ (E → R), E₁ * ‖v‖ ^ 2 ≤
      (⟪v, toEuclideanLin (boxMatrix (registerEmb E R) 𝓗.diag (hoppingPart 𝓗)) v⟫_ℂ).re)
    {Y : Finset E} {A : ℓ²(E → G, ℂ) →L[ℂ] ℓ²(E → G, ℂ)} (hA : A ∈ (linkNet E G).region Y)
    {r : K → ℕ} (hr : ∀ k, k ∉ ball (fun k ↦ univ.filter fun e ↦ w k e ≠ 0) Y (r k)) :
    ‖vectorFunctional (boxIncl (registerEmb E R) Φ) A - vectorFunctional Ω A‖ ≤
      2 * ‖A‖ * √(∏ j ∈ range M, 2 * n * c / f (j + 1)) *
        ∑ k, Real.exp (-(r k * truncationRate (Δ - 4 * Real.exp 1 * n * c) c n k₀ / 2)) := by
  classical
  set m := Δ - 4 * Real.exp 1 * n * c with hmdef
  obtain ⟨hm1, hm⟩ := four_mul_exp_mul_lt hc hn0 hsmall
  rw [← hmdef] at hm1 hm
  set P := ∏ j ∈ range M, 2 * n * c / f (j + 1) with hP
  have hP0 : 0 ≤ P := prod_nonneg fun j _ ↦ div_nonneg (by positivity) (hf0 j).le
  have hdiag : 𝓗.diag = fun l ↦ ∑ e, φ (l e) := funext h.diag
  -- the Hamiltonians in which some of the shifts are cut off
  have hgap : ∀ F : Finset (K ⊕ K), ∃ ψ E', IsGappedGroundState (fun l : E → G ↦ ∑ e, φ (l e))
      (∑ k, cutShiftTerm c (w k) (restoredBox R w F k)) ψ E' m := fun F ↦
    exists_isGappedGroundState_cutShiftTerm (hdiag ▸ hd) hc hφ0 hφ hΔ hk₀ hk hn0 hn hsmall _
      fun k x y ↦ mem_restoredBox_iff F k
  choose ψ En hψ using hgap
  set F₀ : Finset (K ⊕ K) := univ.map .inl with hF₀
  -- the parts that are cut off are small in all the ground states
  have htail : ∀ F e, ‖cut {l : E → G | M ≤ N (l e)} (ψ F)‖ ≤ P := fun F e ↦
    norm_cut_size_le_prod (fun _ ↦ rfl) hφ0 hc (fun y hy ↦ (hψ F).mul_norm_sq_le_energy
      (isSelfAdjoint_sum _ fun k _ ↦ isSelfAdjoint_cutShiftTerm _ _ _) hm.le hy.1) (hψ F).eigen
      (hψ F).norm_eq_one e (fun k hk x y hxy ↦ mem_restoredBox_iff F k fun e' he' ↦
        hxy e' fun h ↦ he' (h ▸ hk)) (hn e) (fun k ↦ hN k e) hf0 hf M
  have hη : ∀ F, F₀ ⊆ F → ∀ j ∉ F, ‖(cutInteraction R c w).term j (ψ F)‖ ≤ 2 * c * (√k₀ * P) := by
    rintro F hF (k | k) hj
    · exact absurd (hF (by simp [hF₀])) hj
    · exact norm_cutShiftTerm_compl_registerBox_le hc (hk k) (hN k) hR hP0 (htail F)
  have hk₀1 : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hexp : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hJ : 16 * √k₀ * c ≤ m := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hc) hm1
    have h2 : 2 * (1 : ℝ) ≤ Real.exp 1 * n := mul_le_mul hexp hn1 zero_le_one (by positivity)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k₀), sq_nonneg (√(k₀ : ℝ) - 1),
      mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 * (k₀ + 1) by positivity)]
  have h1 := norm_vectorFunctional_sub_le_sqrt (subset_univ F₀) (ψ := ψ) (fun F hF ↦
    ⟨En F, by rw [hamiltonianOn_cutInteraction hF]; exact hψ F⟩) hm
    (isUniform_cutInteraction (R := R) hc hk hn) ?_ (by positivity) hk₀ (isOnSite_sum φ)
    (by positivity) hη hA (r := fun j ↦ r (Sum.elim id id j))
    fun j hj ↦ hr _ (mem_ball_of_comp (S := fun k ↦ univ.filter fun e ↦ w k e ≠ 0) _ hj)
  · -- the untruncated ground state
    have hu : ∑ k, cutShiftTerm c (w k) (restoredBox R w univ k) = hoppingPart 𝓗 := by
      rw [h.hoppingPart_eq]
      exact sum_congr rfl fun k _ ↦ by rw [restoredBox, ite_eq_left (mem_univ _)]
    have h2 := hψ univ
    rw [hu, ← hdiag] at h2
    have h3 : vectorFunctional Ω = vectorFunctional (ψ univ) :=
      h2.vectorFunctional_eq hm hΩ.norm_eq_one hΩ.eigen (by
        have h4 := h2.sub_le_norm_sub hΩ (isSelfAdjoint_hoppingPart 𝓗) hΔ'.le
        rw [sub_self, norm_zero] at h4
        linarith)
    -- the truncated ground state
    have h0 : ∑ k, cutShiftTerm c (w k) (restoredBox R w F₀ k) =
        ∑ k, cutShiftTerm c (w k) (registerBox R (w k)) :=
      sum_congr rfl fun k _ ↦ by rw [restoredBox, ite_eq_right (by simp [hF₀])]
    have h4 := hψ F₀
    rw [h0, ← hdiag] at h4
    obtain ⟨E₂, Φ₂, hΦ₂, -, h5, h6⟩ := h.exists_isGapped_boxMatrix hd hc hφ0 hφ hΔ hk₀ hk hn0 hn
      hsmall hR0
    have h7 : E₁ ≤ E₂ := by
      have h8 := hE₁ Φ₂
      rw [mem_groundSpace_iff.1 (h5 ▸ Submodule.mem_span_singleton_self Φ₂), inner_smul_right,
        inner_self_eq_norm_sq_to_K, hΦ₂] at h8
      simpa using h8
    have h8 : vectorFunctional (boxIncl (registerEmb E R) Φ) = vectorFunctional (ψ F₀) :=
      h4.vectorFunctional_eq hm (((boxIncl _).norm_map _).trans hΦ1) (h.eigen_boxIncl hΦ) (by
        have h9 := h4.sub_le_norm_sub h6
          (isSelfAdjoint_sum _ fun k _ ↦ isSelfAdjoint_cutShiftTerm _ _ _) hm.le
        rw [sub_self, norm_zero] at h9
        linarith)
    -- the constants
    have h9 : univ \ F₀ = univ.map .inr := by
      ext (k | k) <;> simp [hF₀]
    rw [h9, sum_map] at h1
    have h10 : √(32 * (2 * c * (√k₀ * P)) / m) ≤ 2 * √P := by
      rw [show 2 * √P = √(4 * P) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two]]
      refine Real.sqrt_le_sqrt ((div_le_iff₀ hm).2 ?_)
      linarith [mul_le_mul_of_nonneg_right hJ hP0]
    have h11 : m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * k₀ * ((2 * n : ℕ) * (2 * c))) ^ 2) =
        truncationRate m c n k₀ := by
      rw [truncationRate]
      push_cast
      ring_nf
    rw [h11] at h1
    rw [h3, h8, norm_sub_rev]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    linarith [mul_le_mul_of_nonneg_left h10 (norm_nonneg A)]
  · have h2 : (1 : ℝ) ≤ √k₀ := Real.one_le_sqrt.2 hk₀1
    nlinarith

end Gap

end FluxTail

end LGT
