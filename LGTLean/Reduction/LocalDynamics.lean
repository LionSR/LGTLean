/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNetPropagation
import LGTLean.Net.LocalProductFormula
import LGTLean.Net.CommutantNet
import LGTLean.Reduction.HeisenbergPicture
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Propagation with unbounded on-site terms

Let `H_F = d + Σ_{k ∈ F} h_k` on `ℓ²(X)`, with a diagonal term `d`, unbounded in general, and
finitely many bounded self-adjoint terms `h_k` localized in finite regions `S(k)` of a net of local
algebras of bounded operators. The set of sites and the family of all terms may be infinite. The
diagonal term is *on-site* if its evolution `A ↦ e^{i t d} A e^{-i t d}` maps the operators of every
region into themselves (`LGT.IsOnSite`); this holds if `d` is a sum of functions of single sites.
Let `τ^F_t(A) = e^{i t H_F} A e^{-i t H_F}` (`LGT.localDynamics`) and let `v` be at least the sum of
the `‖h_k‖` over the terms that meet a given one.

* For `A` localized in `S(j)` and `B` in `Y`, `r` steps through overlapping supports away,
  `‖[A, τ^F_t(B)]‖ ≤ 2 ‖A‖ ‖B‖ (2 v |t|)^r / r!` (`LGT.norm_lie_localDynamics_term_le`), and a
  similar bound for `A` localized in any region (`LGT.norm_lie_localDynamics_le`).
* Let `F` contain the terms that are reached from `Y` in fewer than `R` steps. Then `τ^F_t(B)`
  differs from the evolution with these terms alone by at most
  `2 ‖B‖ N (2 v)^R |t|^(R+1) / (R+1)!`, `N` the sum of the norms of the terms at the distance `R`
  (`LGT.norm_localDynamics_sub_ball_le`): without the terms at the distance `R`, the terms further
  away do not act on `B`.

Neither bound contains `d` or the set `F`. For bounded on-site terms the first one is
`ManyBody.LocalNet.Interaction.norm_lie_flow_le`, with the same constants. A
Lieb–Robinson bound for arbitrary self-adjoint on-site terms and bounded interactions is Theorem 2.1
of Nachtergaele, Raz, Schlein and Sims, arXiv:0712.3820. The form of the bounds here, for a net of
local algebras on `ℓ²(X)`, and the proofs are the library's own.

If the region algebras are commutants, `τ^F_t(B)` is localized in every region that contains `Y` and
the supports of the terms of `F` (`LGT.localDynamics_mem_region`).

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main definitions

* `LGT.IsOnSite` — a diagonal term whose evolution preserves every region.
* `LGT.localDynamics` — the evolution `τ^F_t`.

## Main results

* `LGT.IsOnSite.of_add` — a criterion for on-site terms.
* `LGT.norm_lie_localDynamics_le` — **the Lieb–Robinson bound with unbounded on-site terms**.
* `LGT.norm_localDynamics_sub_ball_le` — **the terms far away do not matter**.
* `LGT.localDynamics_mem_region` — the evolved operator is local.
-/

open Finset ManyBody
open scoped lp

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

open FluxTail UniformTrotter

variable {X V K : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {d : X → ℝ} {A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Y Z : Finset V}

/-! ### The dynamics of finitely many terms -/

variable (𝔄 d) in
/-- **An on-site diagonal term**: the evolution `e^{i t d} A e^{-i t d}` maps the operators
localized in a region into themselves. The function `d` may be unbounded. -/
def IsOnSite : Prop :=
  ∀ ⦃Y : Finset V⦄ ⦃A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)⦄, A ∈ 𝔄.region Y →
    ∀ t, phaseConj d t A ∈ 𝔄.region Y

/-- An algebra that contains the bounded functions of `f` contains the phases `e^{-i t f}`. -/
theorem phase_mem {f : X → ℝ} {M : Subalgebra ℂ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))}
    (h : ∀ (θ : ℝ → ℝ) (hθ : ∀ a, |θ a| ≤ 1), mulOp (fun x ↦ θ (f x)) 1 (fun _ ↦ hθ _) ∈ M)
    (t : ℝ) : phase f t ∈ M := by
  have h1 : phase f t = mulOp (fun x ↦ Real.cos (t * f x)) 1 (fun _ ↦ Real.abs_cos_le_one _) -
      Complex.I • mulOp (fun x ↦ Real.sin (t * f x)) 1 (fun _ ↦ Real.abs_sin_le_one _) := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
    change _ = (Real.cos (t * f x) : ℂ) * ψ x - Complex.I * ((Real.sin (t * f x) : ℂ) * ψ x)
    rw [phase_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  rw [h1]
  exact sub_mem (h (fun a ↦ Real.cos (t * a)) fun _ ↦ Real.abs_cos_le_one _)
    (Subalgebra.smul_mem _ (h (fun a ↦ Real.sin (t * a)) fun _ ↦ Real.abs_sin_le_one _) _)

/-- **A criterion for on-site terms**: `d` is on-site if for every region `Y` it is a sum
`d = d₁ + d₂` of two functions such that the bounded functions of `d₁` are localized in `Y` and
those of `d₂` commute with the operators localized in `Y`. -/
theorem IsOnSite.of_add (h : ∀ Y, ∃ d₁ d₂ : X → ℝ, (∀ x, d x = d₁ x + d₂ x) ∧
    (∀ (θ : ℝ → ℝ) (hθ : ∀ a, |θ a| ≤ 1),
      mulOp (fun x ↦ θ (d₁ x)) 1 (fun _ ↦ hθ _) ∈ 𝔄.region Y) ∧
    ∀ (θ : ℝ → ℝ) (hθ : ∀ a, |θ a| ≤ 1), ∀ A ∈ 𝔄.region Y,
      Commute (mulOp (fun x ↦ θ (d₂ x)) 1 (fun _ ↦ hθ _)) A) : IsOnSite 𝔄 d := by
  intro Y A hA t
  obtain ⟨d₁, d₂, hd, h1, h2⟩ := h Y
  have h3 : ∀ t, Commute (phase d₂ t) A := fun t ↦ by
    have h4 : phase d₂ t ∈ Subalgebra.centralizer ℂ (𝔄.region Y : Set _) :=
      phase_mem (fun θ hθ ↦ (Subalgebra.mem_centralizer_iff ℂ).2 fun B hB ↦
        (h2 θ hθ B hB).eq.symm) t
    exact ((Subalgebra.mem_centralizer_iff ℂ).1 h4 A hA).symm
  have h5 : phaseConj d t A = phase d₁ (-t) * A * phase d₁ t := by
    obtain rfl : d = fun x ↦ d₁ x + d₂ x := funext hd
    have h6 : ∀ s, phase d₁ s * phase d₂ s = phase d₂ s * phase d₁ s := fun s ↦ by
      rw [← phase_add, ← phase_add]
      simp only [add_comm]
    have h7 : phase d₂ (-t) * phase d₂ t = 1 := ContinuousLinearMap.ext fun ψ ↦ by
      change phase d₂ (-t) (phase d₂ t ψ) = ψ
      rw [phase_phase, neg_add_cancel, phase_zero]
    calc phase (fun x ↦ d₁ x + d₂ x) (-t) * A * phase (fun x ↦ d₁ x + d₂ x) t
        = phase d₁ (-t) * (phase d₂ (-t) * A) * (phase d₁ t * phase d₂ t) := by
          rw [phase_add, phase_add]
          simp only [mul_assoc]
      _ = phase d₁ (-t) * A * (phase d₂ (-t) * phase d₂ t) * phase d₁ t := by
          rw [(h3 _).eq, h6]
          simp only [mul_assoc]
      _ = _ := by rw [h7, mul_one]
  rw [h5]
  exact mul_mem (mul_mem (phase_mem h1 _) hA) (phase_mem h1 _)

variable (d) in
/-- **The dynamics of the terms in a finite set `F`**, `τ^F_t(A) = e^{i t H_F} A e^{-i t H_F}` with
`H_F = d + Σ_{k ∈ F} h_k`. -/
def localDynamics (hΦ : ∀ k, IsSelfAdjoint (Φ.term k)) (F : Finset K) (t : ℝ) :
    (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ≃⋆ₐ[ℂ] (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :=
  heisenberg d (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F) t

variable (hΦ : ∀ k, IsSelfAdjoint (Φ.term k))

theorem norm_localDynamics (F : Finset K) (t : ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖localDynamics d hΦ F t A‖ = ‖A‖ :=
  norm_heisenberg _ _ _ _

/-- An operator that commutes with all operators localized in the support of a term of `F` or in
`Y` commutes with the evolution of an operator localized in `Y`. -/
theorem commute_localDynamics (hd : IsOnSite 𝔄 d) {F : Finset K}
    {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hC : ∀ k ∈ F, ∀ A ∈ 𝔄.region (S k), Commute C A)
    (hCY : ∀ A ∈ 𝔄.region Y, Commute C A) (hB : B ∈ 𝔄.region Y) (t : ℝ) :
    Commute C (localDynamics d hΦ F t B) :=
  commute_heisenberg _ (fun s ↦ by
    rw [LocalNet.Interaction.hamiltonianOn, phaseConj_sum]
    exact Commute.sum_right _ _ _ fun k hk ↦ hC k hk _ (hd (Φ.mem k) s)) (hCY _ (hd hB t))

/-- **The evolved operator is local**, if the region algebras are commutants: `τ^F_t(B)` is
localized in every region that contains `Y` and the supports of the terms of `F`. -/
theorem localDynamics_mem_region (h𝔄 : 𝔄.IsCommutantNet) (hd : IsOnSite 𝔄 d) {F : Finset K}
    (hF : ∀ k ∈ F, S k ⊆ Z) (hYZ : Y ⊆ Z) (hB : B ∈ 𝔄.region Y) (t : ℝ) :
    localDynamics d hΦ F t B ∈ 𝔄.region Z :=
  h𝔄.mem_of_commute fun _ hC ↦ commute_localDynamics hΦ hd
    (fun k hk A hA ↦ hC A (𝔄.mem_region_of_subset (hF k hk) hA))
    (fun A hA ↦ hC A (𝔄.mem_region_of_subset hYZ hA)) hB t

/-! ### The Lieb–Robinson bound -/

variable [DecidableEq V]

/-- One step of the recursion: the terms that do not meet `Z` do not act on `A`. -/
private theorem step (hd : IsOnSite 𝔄 d) (hA : A ∈ 𝔄.region Z) (hB : B ∈ 𝔄.region Y)
    (hZY : Disjoint Z Y) (F : Finset K) {c : ℝ} {n : ℕ}
    (h : ∀ s, ∑ k ∈ F with ¬Disjoint (S k) Z, ‖⁅Φ.term k, localDynamics d hΦ F s B⁆‖ ≤ c * |s| ^ n)
    (t : ℝ) :
    ‖⁅A, localDynamics d hΦ F t B⁆‖ ≤ 2 * ‖A‖ * (c * (|t| ^ (n + 1) / (n + 1))) := by
  classical
  set F' := F.filter fun k ↦ Disjoint (S k) Z with hF'
  have h1 := norm_heisenberg_sub_le (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F)
    (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F') (d := d) B (c := c) (n := n)
    (fun s ↦ by
      have h2 : Φ.hamiltonianOn F - Φ.hamiltonianOn F' =
          ∑ k ∈ F with ¬Disjoint (S k) Z, Φ.term k := by
        rw [sub_eq_iff_eq_add, add_comm]
        exact (sum_filter_add_sum_filter_not F _ _).symm
      rw [h2, sum_lie]
      exact (norm_sum_le _ _).trans (h s)) t
  have h2 : Commute A (localDynamics d hΦ F' t B) := commute_localDynamics hΦ hd
    (fun k hk C hC ↦ 𝔄.commute_of_disjoint (mem_filter.1 hk).2.symm hA hC)
    (fun C hC ↦ 𝔄.commute_of_disjoint hZY hA hC) hB t
  have h3 : ⁅A, localDynamics d hΦ F t B⁆ =
      ⁅A, localDynamics d hΦ F t B - localDynamics d hΦ F' t B⁆ := by
    simp only [Ring.lie_def, mul_sub, sub_mul, h2.eq]
    abel
  rw [h3]
  exact (norm_lie_le _ _).trans (mul_le_mul_of_nonneg_left h1 (by positivity))

variable [DecidableEq K] [IsLocallyFinite S]

omit [DecidableEq V] in
/-- **The Lieb–Robinson bound with unbounded on-site terms**, for an operator `A` localized in the
support of a term. Let `v` be at least the sum of `‖h_k‖` over the terms `k` that meet the support
`S(j)`, for every `j`, let `A` be localized in `S(j)`, `B` in `Y`, and let `r` be the number of
steps from `Y` to `S(j)` through overlapping supports, cut off at `R`. Then for every finite set `F`
of terms `‖[A, τ^F_t(B)]‖ ≤ 2 ‖A‖ ‖B‖ (2 v |t|)^n / n!`, `n ≤ r`. -/
theorem norm_lie_localDynamics_term_le (hd : IsOnSite 𝔄 d) {v : ℝ}
    (hv : ∀ j, ∑ k ∈ near S j, ‖Φ.term k‖ ≤ v) (hB : B ∈ 𝔄.region Y) (F : Finset K) {R : ℕ}
    (n : ℕ) : ∀ j, n ≤ depth S Y R j → ∀ A ∈ 𝔄.region (S j), ∀ t,
      ‖⁅A, localDynamics d hΦ F t B⁆‖ ≤
        2 * ‖A‖ * ‖B‖ * ((2 * v * |t|) ^ n / n.factorial) := by
  classical
  induction n with
  | zero =>
    intro j _ A _ t
    simpa [norm_localDynamics] using norm_lie_le A (localDynamics d hΦ F t B)
  | succ n ih =>
    intro j hj A hA t
    have h1 := step hΦ hd hA hB (disjoint_of_one_le_depth (by omega : 1 ≤ depth S Y R j)) F
      (c := 2 * v * ‖B‖ * ((2 * v) ^ n / n.factorial)) (n := n) (fun s ↦ ?_) t
    · refine h1.trans (le_of_eq ?_)
      rw [Nat.factorial_succ, mul_pow (2 * v) |t|, pow_succ (2 * v)]
      have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    · have hv0 : 0 ≤ v := (sum_nonneg fun k _ ↦ norm_nonneg _).trans (hv j)
      have h2 : ∑ k ∈ F with ¬Disjoint (S k) (S j), ‖Φ.term k‖ ≤ v :=
        (sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ mem_near_comm.1 (mem_near.2 (mem_filter.1 hk).2))
          fun _ _ _ ↦ norm_nonneg _).trans (hv j)
      calc _ ≤ ∑ k ∈ F with ¬Disjoint (S k) (S j),
            2 * ‖Φ.term k‖ * ‖B‖ * ((2 * v * |s|) ^ n / n.factorial) := by
            refine sum_le_sum fun k hk ↦ ih k ?_ _ (Φ.mem k) s
            have := depth_le_succ (S := S) (Y := Y) (R := R)
              (mem_near_comm.1 (mem_near.2 (mem_filter.1 hk).2))
            omega
        _ = (∑ k ∈ F with ¬Disjoint (S k) (S j), ‖Φ.term k‖) *
              (2 * ‖B‖ * ((2 * v * |s|) ^ n / n.factorial)) := by
            rw [sum_mul]
            exact sum_congr rfl fun k _ ↦ by ring
        _ ≤ v * (2 * ‖B‖ * ((2 * v * |s|) ^ n / n.factorial)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by
            rw [mul_pow]
            ring

/-- **The Lieb–Robinson bound with unbounded on-site terms**, for operators localized in any two
disjoint regions. Let `v` be at least the sum of `‖h_k‖` over the terms `k` that meet a given one,
let
`u` be at least the sum over the terms of `F` that meet `Z`, and let no term reached from `Y` in
fewer than `r` steps meet `Z`. For `A` localized in `Z` and `B` in `Y`,
`‖[A, τ^F_t(B)]‖ ≤ 4 ‖A‖ ‖B‖ u (2 v)^r |t|^(r+1) / (r+1)!`. Neither the diagonal term nor the number
of terms in `F` enters. -/
theorem norm_lie_localDynamics_le (hd : IsOnSite 𝔄 d) {v : ℝ}
    (hv : ∀ j, ∑ k ∈ near S j, ‖Φ.term k‖ ≤ v) (hv0 : 0 ≤ v) (hA : A ∈ 𝔄.region Z)
    (hB : B ∈ 𝔄.region Y) (hZY : Disjoint Z Y) (F : Finset K) {u : ℝ}
    (hu : ∑ k ∈ F with ¬Disjoint (S k) Z, ‖Φ.term k‖ ≤ u) {r : ℕ}
    (hr : ∀ k ∈ ball S Y r, Disjoint (S k) Z) (t : ℝ) :
    ‖⁅A, localDynamics d hΦ F t B⁆‖ ≤
      4 * ‖A‖ * ‖B‖ * u * ((2 * v) ^ r * |t| ^ (r + 1) / (r + 1).factorial) := by
  have h1 := step hΦ hd hA hB hZY F (c := u * (2 * ‖B‖ * ((2 * v) ^ r / r.factorial))) (n := r)
    (fun s ↦ ?_) t
  · refine h1.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]
    have h2 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (r.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · calc _ ≤ ∑ k ∈ F with ¬Disjoint (S k) Z,
          ‖Φ.term k‖ * (2 * ‖B‖ * ((2 * v * |s|) ^ r / r.factorial)) := by
          refine sum_le_sum fun k hk ↦ (norm_lie_localDynamics_term_le hΦ hd hv hB F r k
            (not_lt.1 fun h ↦ (mem_filter.1 hk).2 (hr k (depth_lt_iff.1 h))) _ (Φ.mem k) s).trans
              (le_of_eq (by ring))
      _ = (∑ k ∈ F with ¬Disjoint (S k) Z, ‖Φ.term k‖) *
            (2 * ‖B‖ * ((2 * v * |s|) ^ r / r.factorial)) := (sum_mul _ _ _).symm
      _ ≤ u * (2 * ‖B‖ * ((2 * v * |s|) ^ r / r.factorial)) :=
          mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by
          rw [mul_pow]
          ring

/-! ### Terms far away -/

omit [DecidableEq V] in
/-- **The terms far away do not matter.** Let `F` contain the terms that are reached from `Y` in
fewer than `R` steps through overlapping supports, and let `v` be at least the sum of `‖h_k‖` over
the terms `k` that meet a given one. Then for `B` localized in `Y` the evolution `τ^F_t(B)` differs
from the evolution with the terms reached in fewer than `R` steps alone by at most
`2 ‖B‖ N (2 v)^R |t|^(R+1) / (R+1)!`, `N` the sum of the norms of the terms reached in `R` steps. -/
theorem norm_localDynamics_sub_ball_le (hd : IsOnSite 𝔄 d) {v : ℝ}
    (hv : ∀ j, ∑ k ∈ near S j, ‖Φ.term k‖ ≤ v) (hv0 : 0 ≤ v) (hB : B ∈ 𝔄.region Y) {R : ℕ}
    {F : Finset K} (hF : ball S Y R ⊆ F) (t : ℝ) :
    ‖localDynamics d hΦ F t B - localDynamics d hΦ (ball S Y R) t B‖ ≤
      2 * ‖B‖ * (∑ k ∈ reach S Y R, ‖Φ.term k‖) *
        ((2 * v) ^ R * |t| ^ (R + 1) / (R + 1).factorial) := by
  classical
  -- the terms at the distance `R` are removed first
  set F' := F.filter fun k ↦ depth S Y (R + 1) k ≠ R with hF'
  have hball : ∀ {k}, k ∈ ball S Y R → depth S Y (R + 1) k < R := fun hk ↦
    (mem_ball.1 hk).elim fun r h ↦ (depth_le_of_mem h.2).trans_lt h.1
  have h1 := norm_heisenberg_sub_le (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F)
    (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F') (d := d) B
    (c := (∑ k ∈ reach S Y R, ‖Φ.term k‖) * (2 * ‖B‖ * ((2 * v) ^ R / R.factorial))) (n := R)
    (fun s ↦ by
      have h2 : Φ.hamiltonianOn F - Φ.hamiltonianOn F' =
          ∑ k ∈ F with depth S Y (R + 1) k = R, Φ.term k := by
        rw [sub_eq_iff_eq_add]
        exact (sum_filter_add_sum_filter_not F _ _).symm
      rw [h2, sum_lie]
      calc _ ≤ ∑ k ∈ F with depth S Y (R + 1) k = R,
            ‖Φ.term k‖ * (2 * ‖B‖ * ((2 * v * |s|) ^ R / R.factorial)) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦
              (norm_lie_localDynamics_term_le hΦ hd hv hB F R k (mem_filter.1 hk).2.ge _ (Φ.mem k)
                s).trans (le_of_eq (by ring)))
        _ ≤ ∑ k ∈ reach S Y R, ‖Φ.term k‖ * (2 * ‖B‖ * ((2 * v * |s|) ^ R / R.factorial)) := by
            refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ by positivity
            have h3 := (mem_filter.1 hk).2
            have h4 := mem_reach_depth (S := S) (Y := Y) (R := R + 1) (k := k) (by omega)
            rwa [h3] at h4
        _ = _ := by
            rw [← sum_mul, mul_pow]
            ring) t
  -- the terms further away do not act
  have h2 : localDynamics d hΦ F' t B = localDynamics d hΦ (ball S Y R) t B := by
    refine heisenberg_eq_of_commute _ _ (fun s ↦ ?_) t
    have hsub : ball S Y R ⊆ F' := fun k hk ↦ mem_filter.2 ⟨hF hk, (hball hk).ne⟩
    have h3 : Φ.hamiltonianOn (ball S Y R) - Φ.hamiltonianOn F' =
        -∑ k ∈ F' \ ball S Y R, Φ.term k := by
      rw [LocalNet.Interaction.hamiltonianOn, LocalNet.Interaction.hamiltonianOn,
        ← sum_sdiff hsub]
      abel
    rw [h3]
    refine (Commute.sum_left _ _ _ fun k hk ↦ ?_).neg_left
    obtain ⟨hk1, hk2⟩ := mem_sdiff.1 hk
    have h4 : R + 1 ≤ depth S Y (R + 1) k := by
      have h5 := (mem_filter.1 hk1).2
      by_contra h6
      have h7 := mem_reach_depth (S := S) (Y := Y) (R := R + 1) (k := k) (by omega)
      exact hk2 (mem_ball.2 ⟨_, by omega, h7⟩)
    refine commute_localDynamics hΦ hd (fun j hj C hC ↦ 𝔄.commute_of_disjoint ?_ (Φ.mem k) hC)
      (fun C hC ↦ 𝔄.commute_of_disjoint (disjoint_of_one_le_depth (le_add_self.trans h4))
        (Φ.mem k) hC) hB s
    by_contra h5
    have h6 := depth_le_succ (S := S) (Y := Y) (R := R + 1) (mem_near.2 h5)
    have h7 := hball hj
    omega
  change ‖heisenberg _ _ _ _ - _‖ ≤ _
  rw [← h2]
  refine h1.trans (le_of_eq ?_)
  rw [Nat.factorial_succ]
  have h3 : ((R : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (R.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end LGT
