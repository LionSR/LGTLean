/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LinkNet
import LGTLean.Reduction.LocalTruncation

/-!
# Local observables of two theories that agree at low levels

Let `H = Σ_e φ_e(m_e) + Σ_k h_k` and `H' = Σ_e φ'_e(m'_e) + Σ_k h'_k` be two local Hamiltonians as
in `LGTLean/Reduction/LocalTruncation.lean`, on `ℓ²(X)` and on `ℓ²(X')`, with the same index sets
and the same supports. Let a map `r : X → X'` be injective on the configurations with `|m_e| < M`
for all `e`, with image the configurations with `|m'_e| < M`, and let the hopping terms have the
same matrix elements between these configurations. The on-site energies may differ there by at most
`δ` for each `e`. An example is the gauge group `ℤ_N` in place of `U(1)`, `r` the reduction of the
fluxes modulo `N`: the electric energies differ by `O(N⁻²)`, and the fluxes of the `ℤ_N` theory wrap
around only at the level `N / 2`.

For initial states in the levels `|m_e| < a` that correspond to each other, `M = a + D + 1`, and
observables `O`, `O'` localized in `Y` with the same matrix elements between the configurations of
the register, the expectation values in the two theories differ at the time `t` by at most

`(‖O‖ + ‖O'‖) ‖u(0)‖² (2 √(2|Y|) e^{w - D} + 8 |Y| n √q J₁ |t| e^{2 (qn)³ J₁ |t| + (w - D)/2})
  + 2 δ |t| |Y| n ‖O‖ ‖u(0)‖² e^{2 (qn)² J₁ |t|}`, `w = sinh(1) q n J₁ |t|`, `J₁ ≥ J + δ`,

where `‖h_k‖, ‖h'_k‖ ≤ J`, every support has at most `q` elements and every `e` belongs to at most
`n - 1` supports (`LGT.FluxTail.norm_local_observable_sub_local_observable_le`). **The number of
sites, links and terms does not enter.** Both theories are compared with the same truncated
Hamiltonian; the difference of the on-site energies is an error of its terms.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.padded` — a Hamiltonian with a zero term added for every `e`.
* `LGT.FluxTail.pull` — the functions on `X'` as functions on the register of `X`.

## Main results

* `LGT.FluxTail.norm_local_observable_sub_le_of_siteEnergy` — the error of a local observable if the
  simulator has other on-site energies.
* `LGT.FluxTail.pull_comp_conjEvolution` — the evolution in two theories that agree on a register.
* `LGT.FluxTail.norm_local_observable_sub_local_observable_le` — **the difference of two theories
  that agree at low levels does not depend on the volume**.
* `LGT.FluxTail.norm_local_observable_sub_local_observable_le_of_register` — the number of levels on
  which the theories have to agree for a given accuracy.
-/

open Finset ManyBody
open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

variable {X X' E K : Type*}

/-! ### Errors of the on-site energies -/

section SiteEnergy

/-- The Hamiltonian with a zero term added for every `e`, whose error can be an error of the on-site
energy. -/
def padded (E : Type*) (𝓗 : HopData X K) : HopData X (K ⊕ E) where
  diag := 𝓗.diag
  perm := Sum.elim 𝓗.perm fun _ ↦ 1
  coeff := Sum.elim 𝓗.coeff fun _ _ ↦ 0
  bound := Sum.elim 𝓗.bound fun _ ↦ 0
  norm_coeff_le := by
    rintro (k | e) x
    · exact 𝓗.norm_coeff_le k x
    · simp

theorem hop_padded_inl (𝓗 : HopData X K) (k : K) : hop (padded E 𝓗) (Sum.inl k) = hop 𝓗 k :=
  rfl

theorem hop_padded_inr (𝓗 : HopData X K) (e : E) : hop (padded E 𝓗) (Sum.inr e) = 0 := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  rw [hop_apply]
  change (0 : ℂ) * _ + conj (0 : ℂ) * _ = 0
  simp

theorem act_padded [Fintype E] [Fintype K] (𝓗 : HopData X K) (ψ : X → ℂ) (x : X) :
    (padded E 𝓗).act ψ x = 𝓗.act ψ x := by
  rw [HopData.act, HopData.act, Fintype.sum_sum_type]
  have h1 : ∑ e : E, ((padded E 𝓗).coeff (Sum.inr e) x * ψ ((padded E 𝓗).perm (Sum.inr e) x) +
      conj ((padded E 𝓗).coeff (Sum.inr e) (((padded E 𝓗).perm (Sum.inr e)).symm x)) *
        ψ (((padded E 𝓗).perm (Sum.inr e)).symm x)) = 0 := by
    refine sum_eq_zero fun e _ ↦ ?_
    change (0 : ℂ) * _ + conj (0 : ℂ) * _ = 0
    simp
  rw [h1, add_zero]
  rfl

variable [Fintype E] [DecidableEq E] {𝔄 : LocalNet ℂ E (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))}
  {𝓗 : HopData X K} {m : E → X → ℤ} {φ ψ : E → ℤ → ℝ} {S : K → Finset E} {M : ℕ}

/-- The supports of the terms with one support `{e}` added for every `e`. -/
def paddedSupport (S : K → Finset E) : K ⊕ E → Finset E :=
  Sum.elim S fun e ↦ {e}

omit [DecidableEq E] in
theorem IsLocalHop.padded (h : IsLocalHop 𝔄 𝓗 m φ S) :
    IsLocalHop 𝔄 (padded E 𝓗) m φ (paddedSupport S) where
  diag_eq := h.diag_eq
  abs_sub_le := by
    rintro (k | e') e x
    · exact h.abs_sub_le k e x
    · change |m e x - m e x| ≤ 1
      simp
  eq_of_notMem := by
    rintro (k | e') e he x
    · exact h.eq_of_notMem k e he x
    · rfl
  mulOp_mem := h.mulOp_mem
  hop_mem := by
    rintro (k | e)
    · exact h.hop_mem k
    · rw [hop_padded_inr]
      exact zero_mem _

/-- The error of the on-site energy as an error of the added terms. -/
def siteError (m : E → X → ℤ) (φ ψ : E → ℤ → ℝ) (M : ℕ) :
    K ⊕ E → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  Sum.elim (fun _ ↦ 0) fun e ↦ siteOp m ψ M e - siteOp m φ M e

omit [DecidableEq E] in
theorem IsLocalHop.siteError_mem (h : IsLocalHop 𝔄 𝓗 m φ S) (ψ : E → ℤ → ℝ) (M : ℕ) (k : K ⊕ E) :
    siteError m φ ψ M k ∈ 𝔄.region (paddedSupport S k) := by
  rcases k with k | e
  · exact zero_mem _
  · exact sub_mem (h.siteOp_mem M e) (h.siteOp_mem M e)

omit [Fintype E] [DecidableEq E] in
theorem isSelfAdjoint_siteError (m : E → X → ℤ) (φ ψ : E → ℤ → ℝ) (M : ℕ) (k : K ⊕ E) :
    IsSelfAdjoint (siteError m φ ψ M k) := by
  rcases k with k | e
  · exact IsSelfAdjoint.zero _
  · exact (isSelfAdjoint_mulOp _ _ _).sub (isSelfAdjoint_mulOp _ _ _)

omit [Fintype E] [DecidableEq E] in
theorem norm_siteError_le {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hψ : ∀ e z, |z| < (M : ℤ) → |ψ e z - φ e z| ≤ δ) (k : K ⊕ E) :
    ‖siteError m φ ψ M k‖ ≤ δ := by
  rcases k with k | e
  · exact norm_zero.trans_le hδ0
  · have hc : ∀ x, ‖((siteEnergy m ψ M e x - siteEnergy m φ M e x : ℝ) : ℂ)‖ ≤ δ := fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, siteEnergy, siteEnergy]
      split_ifs with hx
      · exact hψ e _ hx
      · simpa using hδ0
    have h1 : siteOp m ψ M e - siteOp m φ M e = hopOp _ hc 1 := by
      refine ContinuousLinearMap.ext fun χ ↦ lp.ext <| funext fun x ↦ ?_
      rw [hopOp_apply, Complex.ofReal_sub, sub_mul]
      rfl
    change ‖siteOp m ψ M e - siteOp m φ M e‖ ≤ δ
    rw [h1]
    exact (norm_hopOp_le _ _ _).trans_eq (abs_of_nonneg hδ0)

omit [Fintype E] [DecidableEq E] in
theorem cut_mul_siteOp_mul_cut (m : E → X → ℤ) (ψ : E → ℤ → ℝ) (M : ℕ) (e : E) :
    cut (localBox m {e} M) * siteOp m ψ M e * cut (localBox m {e} M) = siteOp m ψ M e := by
  refine ContinuousLinearMap.ext fun χ ↦ lp.ext <| funext fun x ↦ ?_
  change cut _ (siteOp m ψ M e (cut _ χ)) x = (siteEnergy m ψ M e x : ℂ) * χ x
  by_cases hx : x ∈ localBox m {e} M
  · rw [cut_apply_of_mem hx]
    change (siteEnergy m ψ M e x : ℂ) * cut _ χ x = _
    rw [cut_apply_of_mem hx]
  · have h1 : ¬|m e x| < M := fun h ↦ hx fun e' he' ↦ by rwa [mem_singleton.1 he']
    rw [cut_apply_of_notMem hx, siteEnergy, ite_eq_right h1, Complex.ofReal_zero, zero_mul]

variable [Fintype K]

omit [DecidableEq E] in
/-- The simulator with other on-site energies. -/
theorem simulator_siteError_eq (h : IsLocalHop 𝔄 𝓗 m φ S) (ψ : E → ℤ → ℝ) (M : ℕ) :
    simulator h.padded (h.siteError_mem ψ M) M = registerHamiltonian 𝓗 m ψ S M := by
  rw [simulator, LocalNet.Interaction.hamiltonian, registerHamiltonian, Fintype.sum_sum_type]
  have h1 : ∀ k, (simTerms h.padded (h.siteError_mem ψ M) M).term (Sum.inl k) =
      cut (localBox m (S k) M) * hop 𝓗 k * cut (localBox m (S k) M) := fun k ↦ by
    change cut (localBox m (S k) M) * (hop 𝓗 k + 0) * cut (localBox m (S k) M) = _
    rw [add_zero]
  have h2 : ∀ e, (simTerms h.padded (h.siteError_mem ψ M) M).term (Sum.inr e) =
      siteOp m ψ M e - siteOp m φ M e := fun e ↦ by
    change cut (localBox m {e} M) * (hop (FluxTail.padded E 𝓗) (Sum.inr e) +
      (siteOp m ψ M e - siteOp m φ M e)) * cut (localBox m {e} M) = _
    rw [hop_padded_inr, zero_add, mul_sub, sub_mul, cut_mul_siteOp_mul_cut, cut_mul_siteOp_mul_cut]
  simp only [h1, h2, sum_sub_distrib]
  abel

/-- **The error of a local observable if the simulator has other on-site energies**: the bound of
`LGT.FluxTail.norm_local_observable_sub_le_of_sparse` for the simulator with the on-site energies
`ψ_e`, `|ψ_e(z) - φ_e(z)| ≤ δ` for the levels `|z| < M`, where every `e` belongs to at most `n`
supports. -/
theorem norm_local_observable_sub_le_of_siteEnergy (h : IsLocalHop 𝔄 𝓗 m φ S) {J δ : ℝ}
    (hJ : ∀ k, 2 * |𝓗.bound k| ≤ J) (hδ0 : 0 ≤ δ) (hJ0 : 0 ≤ J) {n q : ℕ}
    (hn : ∀ e, (univ.filter fun k ↦ e ∈ S k).card ≤ n) (hq1 : 1 ≤ q) (hq : ∀ k, (S k).card ≤ q)
    {u g : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • g t) t) (hg : ∀ t x, g t x = 𝓗.act (u t) x) {a : ℕ}
    (h0 : ∀ e x, (a : ℤ) ≤ |m e x| → u 0 x = 0) (D : ℕ)
    (hψ : ∀ e z, |z| < ((a + D + 1 : ℕ) : ℤ) → |ψ e z - φ e z| ≤ δ)
    {Y : Finset E} {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hO : O ∈ 𝔄.region Y) (t : ℝ) :
    ‖inner ℂ (u t) (O (u t)) -
        inner ℂ (u 0) (conjEvolution (registerHamiltonian 𝓗 m ψ S (a + D + 1)) t
          (cut (localBox m Y (a + D + 1)) * O * cut (localBox m Y (a + D + 1))) (u 0))‖ ≤
      ‖O‖ * ‖u 0‖ ^ 2 *
        (2 * √(2 * Y.card) * Real.exp (Real.sinh 1 * (q * (n + 1 : ℕ)) * J * |t| - D) +
          |t| * (Y.card * (n + 1 : ℕ)) * (8 * J * √q * Real.exp (2 * (q * (n + 1 : ℕ)) ^ 3 *
              (J + δ) * |t| + (Real.sinh 1 * (q * (n + 1 : ℕ)) * J * |t| - D) / 2) +
            2 * δ * Real.exp (2 * (q * (n + 1 : ℕ)) ^ 2 * (J + δ) * |t|))) := by
  have h1 := norm_local_observable_sub_le_of_sparse h.padded (h.siteError_mem ψ (a + D + 1))
    (isSelfAdjoint_siteError m φ ψ _) (J := J) (δ := δ) (n := n + 1) (q := q) ?_ hδ0 hJ0
    (norm_siteError_le hδ0 hψ) ?_ ?_ hu (fun t x ↦ (hg t x).trans (act_padded 𝓗 _ x).symm) h0 D hO t
  · rwa [simulator_siteError_eq] at h1
  · rintro (k | e)
    · exact hJ k
    · change 2 * |(0 : ℝ)| ≤ J
      simpa using hJ0
  · intro e
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeSum), Fintype.card_sum,
      Fintype.card_subtype, Fintype.card_subtype]
    refine add_le_add (hn e) (card_le_one.2 fun a ha b hb ↦ ?_)
    have ha' : e ∈ ({a} : Finset E) := (mem_filter.1 ha).2
    have hb' : e ∈ ({b} : Finset E) := (mem_filter.1 hb).2
    rw [← mem_singleton.1 ha', mem_singleton.1 hb']
  · rintro (k | e)
    · exact hq k
    · change ({e} : Finset E).card ≤ q
      simpa using hq1

end SiteEnergy

/-! ### Two theories that agree on a register -/

section Pull

variable {r : X → X'} {B : Set X}

theorem sum_norm_sq_pull (hr : Set.InjOn r B) (ψ : ℓ²(X', ℂ)) :
    Summable (fun x ↦ ‖B.indicator (fun x ↦ ψ (r x)) x‖ ^ 2) ∧
      ∑' x, ‖B.indicator (fun x ↦ ψ (r x)) x‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have h1 : (fun x ↦ ‖B.indicator (fun x ↦ ψ (r x)) x‖ ^ 2) =
      B.indicator fun x ↦ ‖ψ (r x)‖ ^ 2 := by
    funext x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
  have h2 : Function.Injective fun x : B ↦ r x := Set.injOn_iff_injective.1 hr
  have h3 := (summable_norm_sq ψ).comp_injective h2
  rw [h1]
  refine ⟨summable_subtype_iff_indicator.1 h3, ?_⟩
  rw [← tsum_subtype B fun x ↦ ‖ψ (r x)‖ ^ 2, ← tsum_norm_sq ψ]
  exact Summable.tsum_le_tsum_of_inj (fun x : B ↦ r x) h2 (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl)
    h3 (summable_norm_sq ψ)

/-- **The functions on `X'` as functions on `B ⊆ X`**: `(W ψ)(x) = ψ(r x)` for `x ∈ B`, and zero
otherwise. -/
def pull (hr : Set.InjOn r B) : ℓ²(X', ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨B.indicator fun x ↦ ψ (r x), memℓp_two_iff.2 (sum_norm_sq_pull hr ψ).1⟩
      map_add' := fun ψ χ ↦ lp.ext <| Set.indicator_add B (fun x ↦ ψ (r x)) fun x ↦ χ (r x)
      map_smul' := fun a ψ ↦ lp.ext <| Set.indicator_const_smul B a fun x ↦ ψ (r x) }
    1 fun ψ ↦ by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [← tsum_norm_sq, one_mul]
      exact (sum_norm_sq_pull hr ψ).2

theorem pull_apply_of_mem (hr : Set.InjOn r B) (ψ : ℓ²(X', ℂ)) {x : X} (hx : x ∈ B) :
    pull hr ψ x = ψ (r x) :=
  Set.indicator_of_mem hx fun x ↦ ψ (r x)

theorem pull_apply_of_notMem (hr : Set.InjOn r B) (ψ : ℓ²(X', ℂ)) {x : X} (hx : x ∉ B) :
    pull hr ψ x = 0 :=
  Set.indicator_of_notMem hx fun x ↦ ψ (r x)

theorem inner_pull (hr : Set.InjOn r B) (ψ χ : ℓ²(X', ℂ)) :
    inner ℂ (pull hr ψ) (pull hr χ) = inner ℂ (cut (r '' B) ψ) χ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have h1 : (fun x ↦ inner ℂ (pull hr ψ x) (pull hr χ x)) =
      B.indicator fun x ↦ inner ℂ (ψ (r x)) (χ (r x)) := by
    funext x
    by_cases hx : x ∈ B
    · rw [pull_apply_of_mem hr ψ hx, pull_apply_of_mem hr χ hx, Set.indicator_of_mem hx]
    · rw [pull_apply_of_notMem hr ψ hx, Set.indicator_of_notMem hx, inner_zero_left]
  have h2 : (fun y ↦ inner ℂ (cut (r '' B) ψ y) (χ y)) =
      (r '' B).indicator fun y ↦ inner ℂ (ψ y) (χ y) := by
    funext y
    by_cases hy : y ∈ r '' B
    · rw [cut_apply_of_mem hy, Set.indicator_of_mem hy]
    · rw [cut_apply_of_notMem hy, Set.indicator_of_notMem hy, inner_zero_left]
  rw [h1, h2, ← _root_.tsum_subtype B fun x ↦ inner ℂ (ψ (r x)) (χ (r x)),
    ← _root_.tsum_subtype (r '' B) fun y ↦ inner ℂ (ψ y) (χ y),
    tsum_image (fun y ↦ inner ℂ (ψ y) (χ y)) hr]

variable [DecidableEq X] [DecidableEq X']

/-- Two operators that preserve the register and have the same matrix elements on it act on the
register in the same way. -/
theorem pull_comp_of_kernel (hr : Set.InjOn r B) {A' : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ)}
    {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA' : Commute (cut (r '' B)) A') (hA : Commute (cut B) A)
    (h : ∀ x ∈ B, ∀ z ∈ B, kernel A' (r x) (r z) = kernel A x z) :
    pull hr ∘L A' = A ∘L pull hr := by
  refine lp.ext_continuousLinearMap (by norm_num) fun y ↦ ContinuousLinearMap.ext_ring ?_
  change pull hr (A' (lp.single 2 y 1)) = A (pull hr (lp.single 2 y 1))
  refine lp.ext <| funext fun x ↦ ?_
  by_cases hy : y ∈ r '' B
  · obtain ⟨z, hz, rfl⟩ := hy
    have h1 : pull hr (lp.single 2 (r z) 1) = lp.single 2 z (1 : ℂ) := by
      refine lp.ext <| funext fun x ↦ ?_
      by_cases hx : x ∈ B
      · rw [pull_apply_of_mem hr _ hx]
        by_cases hxz : x = z
        · rw [hxz, lp.single_apply_self, lp.single_apply_self]
        · rw [lp.single_apply_ne _ _ _ hxz, lp.single_apply_ne _ _ _ fun h ↦ hxz (hr hx hz h)]
      · rw [pull_apply_of_notMem hr _ hx, lp.single_apply_ne _ _ _ fun h ↦ hx (by rwa [h])]
    rw [h1]
    by_cases hx : x ∈ B
    · rw [pull_apply_of_mem hr _ hx]
      exact h x hx z hz
    · rw [pull_apply_of_notMem hr _ hx]
      by_contra h2
      have h3 := eq_of_kernel_ne_zero hA (x := x) (z := z) (Ne.symm h2)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hz] at h3
      simp at h3
  · have h1 : pull hr (lp.single 2 y 1) = 0 := by
      refine lp.ext <| funext fun x ↦ ?_
      by_cases hx : x ∈ B
      · rw [pull_apply_of_mem hr _ hx, lp.single_apply_ne _ _ _ fun h ↦ hy ⟨x, hx, h⟩]
        rfl
      · rw [pull_apply_of_notMem hr _ hx]
        rfl
    rw [h1, map_zero]
    by_cases hx : x ∈ B
    · rw [pull_apply_of_mem hr _ hx]
      by_contra h2
      have h3 := eq_of_kernel_ne_zero hA' (x := r x) (z := y) h2
      rw [Set.indicator_of_mem (Set.mem_image_of_mem r hx), Set.indicator_of_notMem hy] at h3
      simp at h3
    · rw [pull_apply_of_notMem hr _ hx]
      rfl

omit [DecidableEq X] [DecidableEq X'] in
theorem comp_exp_of_comp {W : ℓ²(X', ℂ) →L[ℂ] ℓ²(X, ℂ)} {A' : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ)}
    {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : W ∘L A' = A ∘L W) :
    W ∘L NormedSpace.exp A' = NormedSpace.exp A ∘L W := by
  have h1 : ∀ n : ℕ, W ∘L (A' ^ n) = (A ^ n) ∘L W := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change (W ∘L (A' ^ n)) ∘L A' = (A ^ n) ∘L (A ∘L W)
      rw [ih, ContinuousLinearMap.comp_assoc, h]
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A').mapL
    (ContinuousLinearMap.compL ℂ ℓ²(X', ℂ) ℓ²(X', ℂ) ℓ²(X, ℂ) W)
  have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL
    ((ContinuousLinearMap.compL ℂ ℓ²(X', ℂ) ℓ²(X, ℂ) ℓ²(X, ℂ)).flip W)
  refine h2.unique (h3.congr_fun fun n ↦ ?_)
  rw [map_smul, map_smul]
  exact congrArg _ (h1 n)

omit [DecidableEq X] [DecidableEq X'] in
/-- **The evolution in two theories that agree on a register.** -/
theorem pull_comp_conjEvolution {W : ℓ²(X', ℂ) →L[ℂ] ℓ²(X, ℂ)} {T' Z' : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ)}
    {T Z : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hT : W ∘L T' = T ∘L W) (hZ : W ∘L Z' = Z ∘L W) (t : ℝ) :
    W ∘L conjEvolution T' t Z' = conjEvolution T t Z ∘L W := by
  have h1 : ∀ z : ℂ, W ∘L NormedSpace.exp (z • (Complex.I • T')) =
      NormedSpace.exp (z • (Complex.I • T)) ∘L W := fun z ↦ comp_exp_of_comp (by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, hT,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp])
  rw [conjEvolution, conjEvolution]
  change W ∘L ((NormedSpace.exp ((t : ℂ) • (Complex.I • T')) ∘L Z') ∘L
    NormedSpace.exp ((-t : ℂ) • (Complex.I • T'))) = _
  rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, h1,
    ContinuousLinearMap.comp_assoc (NormedSpace.exp _), hZ, ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc _ W, h1, ← ContinuousLinearMap.comp_assoc]
  rfl

omit [DecidableEq X'] in
theorem cut_single_of_mem {C : Set X} {z : X} (hz : z ∈ C) :
    cut C (lp.single 2 z (1 : ℂ)) = lp.single 2 z 1 := by
  refine lp.ext <| funext fun x ↦ ?_
  by_cases hx : x ∈ C
  · rw [cut_apply_of_mem hx]
  · rw [cut_apply_of_notMem hx, lp.single_apply_ne _ _ _ fun h ↦ hx (by rwa [h])]

omit [DecidableEq X'] in
theorem kernel_conj_cut {C : Set X} (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {x z : X} (hx : x ∈ C)
    (hz : z ∈ C) : kernel (cut C * A * cut C) x z = kernel A x z := by
  change cut C (A (cut C (lp.single 2 z 1))) x = _
  rw [cut_apply_of_mem hx, cut_single_of_mem hz]
  rfl

end Pull

/-! ### The difference of two theories -/

section Comparison

variable [Fintype E] [DecidableEq E]
  {𝔄 : LocalNet ℂ E (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {𝔄' : LocalNet ℂ E (ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ))}
  {𝓗 : HopData X K} {𝓗' : HopData X' K} {m : E → X → ℤ} {m' : E → X' → ℤ} {φ ψ φ' : E → ℤ → ℝ}
  {S : K → Finset E} {M : ℕ} {r : X → X'} [DecidableEq X] [DecidableEq X']

omit [DecidableEq E] in
/-- Truncated local operators with the same matrix elements on the register. -/
theorem pull_comp_conj_cut (h : IsLocalHop 𝔄 𝓗 m φ S) (h' : IsLocalHop 𝔄' 𝓗' m' φ' S)
    (hr : Set.InjOn r (localBox m univ M)) (hB : r '' localBox m univ M = localBox m' univ M)
    {Y : Finset E} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {A' : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ)}
    (hA : A ∈ 𝔄.region Y) (hA' : A' ∈ 𝔄'.region Y)
    (hAA' : ∀ x ∈ localBox m univ M, ∀ z ∈ localBox m univ M,
      kernel A' (r x) (r z) = kernel A x z) :
    pull hr ∘L (cut (localBox m' Y M) * A' * cut (localBox m' Y M)) =
      (cut (localBox m Y M) * A * cut (localBox m Y M)) ∘L pull hr := by
  have h1 : ∀ x ∈ localBox m univ M, x ∈ localBox m Y M := fun x hx e _ ↦ hx e (mem_univ e)
  have h2 : ∀ x ∈ localBox m univ M, r x ∈ localBox m' Y M := fun x hx e _ ↦
    (hB.subset (Set.mem_image_of_mem r hx) : r x ∈ localBox m' univ M) e (mem_univ e)
  refine pull_comp_of_kernel hr ?_ (h.commute_cut_conj M hA) fun x hx z hz ↦ ?_
  · rw [hB]
    exact h'.commute_cut_conj M hA'
  · rw [kernel_conj_cut _ (h2 x hx) (h2 z hz), kernel_conj_cut _ (h1 x hx) (h1 z hz),
      hAA' x hx z hz]

omit [DecidableEq E] [DecidableEq X] [DecidableEq X'] in
/-- The on-site energies on the register. -/
theorem pull_comp_siteOp (hr : Set.InjOn r (localBox m univ M))
    (hB : r '' localBox m univ M = localBox m' univ M)
    (hψ : ∀ e, ∀ x ∈ localBox m univ M, φ' e (m' e (r x)) = ψ e (m e x)) (e : E) :
    pull hr ∘L siteOp m' φ' M e = siteOp m ψ M e ∘L pull hr := by
  refine ContinuousLinearMap.ext fun χ ↦ lp.ext <| funext fun x ↦ ?_
  change pull hr (siteOp m' φ' M e χ) x = (siteEnergy m ψ M e x : ℂ) * pull hr χ x
  by_cases hx : x ∈ localBox m univ M
  · have h1 : r x ∈ localBox m' univ M := hB.subset (Set.mem_image_of_mem r hx)
    rw [pull_apply_of_mem hr _ hx, pull_apply_of_mem hr _ hx]
    change (siteEnergy m' φ' M e (r x) : ℂ) * χ (r x) = _
    rw [siteEnergy, siteEnergy, ite_eq_left (h1 e (mem_univ e)), ite_eq_left (hx e (mem_univ e)),
      hψ e x hx]
  · rw [pull_apply_of_notMem hr _ hx, pull_apply_of_notMem hr _ hx, mul_zero]

variable [Fintype K]

omit [DecidableEq E] in
/-- **The truncated Hamiltonians agree** on the register. -/
theorem pull_comp_registerHamiltonian (h : IsLocalHop 𝔄 𝓗 m φ S) (h' : IsLocalHop 𝔄' 𝓗' m' φ' S)
    (hr : Set.InjOn r (localBox m univ M)) (hB : r '' localBox m univ M = localBox m' univ M)
    (hψ : ∀ e, ∀ x ∈ localBox m univ M, φ' e (m' e (r x)) = ψ e (m e x))
    (hh : ∀ k, ∀ x ∈ localBox m univ M, ∀ z ∈ localBox m univ M,
      kernel (hop 𝓗' k) (r x) (r z) = kernel (hop 𝓗 k) x z) :
    pull hr ∘L registerHamiltonian 𝓗' m' φ' S M = registerHamiltonian 𝓗 m ψ S M ∘L pull hr := by
  rw [registerHamiltonian, registerHamiltonian, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.finsetSum_comp]
  exact congrArg₂ _ (sum_congr rfl fun e _ ↦ pull_comp_siteOp hr hB hψ e)
    (sum_congr rfl fun k _ ↦ pull_comp_conj_cut h h' hr hB (h.hop_mem k) (h'.hop_mem k) (hh k))

omit [Fintype K] [DecidableEq E] [DecidableEq X] [DecidableEq X'] in
/-- The expectation values of operators that act in the same way on the register. -/
theorem inner_eq_of_pull_comp {B : Set X} (hr : Set.InjOn r B) {Z' : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ)}
    {Z : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hZ : pull hr ∘L Z' = Z ∘L pull hr) {χ' : ℓ²(X', ℂ)}
    {χ : ℓ²(X, ℂ)} (h1 : ∀ y ∉ r '' B, χ' y = 0) (h2 : ∀ x ∈ B, χ x = χ' (r x))
    (h3 : ∀ x ∉ B, χ x = 0) : inner ℂ χ (Z χ) = inner ℂ χ' (Z' χ') := by
  have h4 : pull hr χ' = χ := lp.ext <| funext fun x ↦ by
    by_cases hx : x ∈ B
    · rw [pull_apply_of_mem hr _ hx, h2 x hx]
    · rw [pull_apply_of_notMem hr _ hx, h3 x hx]
  have h5 : cut (r '' B) χ' = χ' := lp.ext <| funext fun y ↦ by
    by_cases hy : y ∈ r '' B
    · rw [cut_apply_of_mem hy]
    · rw [cut_apply_of_notMem hy, h1 y hy]
  have h6 : Z χ = pull hr (Z' χ') := by
    rw [← h4]
    exact (congrArg (fun A : ℓ²(X', ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A χ') hZ).symm
  rw [h6]
  nth_rewrite 1 [← h4]
  rw [inner_pull, h5]

/-- **The difference of two theories that agree at low levels does not depend on the volume.** Let
`H` and `H'` be local Hamiltonians with the same index sets and supports, `‖h_k‖, ‖h'_k‖ ≤ J`, every
`e` in at most `n` supports, every support with at most `q ≥ 1` elements. Let `M = a + D + 1`, let
`r` map the configurations with all `|m_e| < M` bijectively to the configurations with all
`|m'_e| < M`, let the hopping terms and the observables `O`, `O'`, localized in `Y`, have the same
matrix elements between these configurations, and let the on-site energies differ there by at most
`δ` for each `e`. Let `u' = -i H u`, `v' = -i H' v`, let `u(0)` be supported on `|m_e| < a`, `v(0)`
on `|m'_e| < a`, and `u(0)(x) = v(0)(r x)`. Then, with `J₁ = J + δ`, `b = q (n + 1)` and
`w = sinh(1) b J₁ |t|`,

`|⟨u(t), O u(t)⟩ - ⟨v(t), O' v(t)⟩| ≤ ‖u(0)‖² ((‖O‖ + ‖O'‖) (2 √(2|Y|) e^{w - D}
  + 8 |t| |Y| (n + 1) J₁ √q e^{2 b³ J₁ |t| + (w - D)/2})
  + 2 δ ‖O‖ |t| |Y| (n + 1) e^{2 b² J₁ |t|})`.
-/
theorem norm_local_observable_sub_local_observable_le (h : IsLocalHop 𝔄 𝓗 m φ S)
    (h' : IsLocalHop 𝔄' 𝓗' m' φ' S) {J δ : ℝ} (hJ : ∀ k, 2 * |𝓗.bound k| ≤ J)
    (hJ' : ∀ k, 2 * |𝓗'.bound k| ≤ J) (hδ0 : 0 ≤ δ) (hJ0 : 0 ≤ J) {n q : ℕ}
    (hn : ∀ e, (univ.filter fun k ↦ e ∈ S k).card ≤ n) (hq1 : 1 ≤ q) (hq : ∀ k, (S k).card ≤ q)
    {u g : ℝ → ℓ²(X, ℂ)} (hu : ∀ t, HasDerivAt u (-Complex.I • g t) t)
    (hg : ∀ t x, g t x = 𝓗.act (u t) x) {v g' : ℝ → ℓ²(X', ℂ)}
    (hv : ∀ t, HasDerivAt v (-Complex.I • g' t) t) (hg' : ∀ t x, g' t x = 𝓗'.act (v t) x) {a : ℕ}
    (h0 : ∀ e x, (a : ℤ) ≤ |m e x| → u 0 x = 0) (h0' : ∀ e x, (a : ℤ) ≤ |m' e x| → v 0 x = 0)
    (D : ℕ) (hr : Set.InjOn r (localBox m univ (a + D + 1)))
    (hB : r '' localBox m univ (a + D + 1) = localBox m' univ (a + D + 1))
    (huv : ∀ x ∈ localBox m univ (a + D + 1), u 0 x = v 0 (r x))
    (hδ : ∀ e z, |z| < ((a + D + 1 : ℕ) : ℤ) → |ψ e z - φ e z| ≤ δ)
    (hψ : ∀ e, ∀ x ∈ localBox m univ (a + D + 1), φ' e (m' e (r x)) = ψ e (m e x))
    (hh : ∀ k, ∀ x ∈ localBox m univ (a + D + 1), ∀ z ∈ localBox m univ (a + D + 1),
      kernel (hop 𝓗' k) (r x) (r z) = kernel (hop 𝓗 k) x z)
    {Y : Finset E} {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hO : O ∈ 𝔄.region Y)
    {O' : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ)} (hO' : O' ∈ 𝔄'.region Y)
    (hOO' : ∀ x ∈ localBox m univ (a + D + 1), ∀ z ∈ localBox m univ (a + D + 1),
      kernel O' (r x) (r z) = kernel O x z) (t : ℝ) :
    ‖inner ℂ (u t) (O (u t)) - inner ℂ (v t) (O' (v t))‖ ≤ ‖u 0‖ ^ 2 *
      ((‖O‖ + ‖O'‖) * (2 * √(2 * Y.card) *
          Real.exp (Real.sinh 1 * (q * (n + 1 : ℕ)) * (J + δ) * |t| - D) +
        |t| * (Y.card * (n + 1 : ℕ)) * (8 * (J + δ) * √q *
          Real.exp (2 * (q * (n + 1 : ℕ)) ^ 3 * (J + δ) * |t| +
            (Real.sinh 1 * (q * (n + 1 : ℕ)) * (J + δ) * |t| - D) / 2))) +
      ‖O‖ * (|t| * (Y.card * (n + 1 : ℕ)) *
        (2 * δ * Real.exp (2 * (q * (n + 1 : ℕ)) ^ 2 * (J + δ) * |t|)))) := by
  classical
  set M := a + D + 1 with hM
  have haM : (a : ℤ) ≤ M := by push_cast [hM]; omega
  have hu0 : ∀ x ∉ localBox m univ M, u 0 x = 0 := fun x hx ↦ by
    simp only [localBox, Set.mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨e, _, he⟩ := hx
    exact h0 e x (haM.trans he)
  have hv0 : ∀ y ∉ r '' localBox m univ M, v 0 y = 0 := fun y hy ↦ by
    rw [hB] at hy
    simp only [localBox, Set.mem_ofPred_eq, not_forall, not_lt] at hy
    obtain ⟨e, _, he⟩ := hy
    exact h0' e y (haM.trans he)
  -- both theories are compared with the same truncated Hamiltonian
  have h1 := norm_local_observable_sub_le_of_siteEnergy h hJ hδ0 hJ0 hn hq1 hq hu hg h0 D hδ hO t
  have h2 := norm_local_observable_sub_le_of_sparse h' (N := fun _ ↦ 0) (fun _ ↦ zero_mem _)
    (fun _ ↦ IsSelfAdjoint.zero _) hJ' le_rfl hJ0 (fun _ ↦ norm_zero.le)
    (fun e ↦ (hn e).trans n.le_succ) hq hv hg' h0' D hO' t
  rw [simulator_zero_eq] at h2
  have h3 := inner_eq_of_pull_comp hr (pull_comp_conjEvolution
    (pull_comp_registerHamiltonian h h' hr hB hψ hh) (pull_comp_conj_cut h h' hr hB hO hO' hOO') t)
    hv0 huv hu0
  have h4 : ‖u 0‖ = ‖v 0‖ := by
    have h5 := inner_eq_of_pull_comp hr (Z' := 1) (Z := 1) rfl hv0 huv hu0
    change inner ℂ (u 0) (u 0) = inner ℂ (v 0) (v 0) at h5
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h5
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h5)
  rw [h3] at h1
  rw [← h4] at h2
  have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have hJδ : J ≤ J + δ := le_add_of_nonneg_right hδ0
  set F := 2 * √(2 * Y.card) *
      Real.exp (Real.sinh 1 * (q * (n + 1 : ℕ)) * (J + δ) * |t| - D) +
    |t| * (Y.card * (n + 1 : ℕ)) * (8 * (J + δ) * √q *
      Real.exp (2 * (q * (n + 1 : ℕ)) ^ 3 * (J + δ) * |t| +
        (Real.sinh 1 * (q * (n + 1 : ℕ)) * (J + δ) * |t| - D) / 2)) with hF
  have h6 : 2 * √(2 * Y.card) * Real.exp (Real.sinh 1 * (q * (n + 1 : ℕ)) * J * |t| - D) +
      |t| * (Y.card * (n + 1 : ℕ)) * (8 * J * √q * Real.exp (2 * (q * (n + 1 : ℕ)) ^ 3 * (J + δ) *
        |t| + (Real.sinh 1 * (q * (n + 1 : ℕ)) * J * |t| - D) / 2)) ≤ F := by
    rw [hF]
    gcongr
  have h7 : 2 * √(2 * Y.card) * Real.exp (Real.sinh 1 * (q * (n + 1 : ℕ)) * J * |t| - D) +
      |t| * (Y.card * (n + 1 : ℕ)) * (8 * J * √q * Real.exp (2 * (q * (n + 1 : ℕ)) ^ 3 * (J + 0) *
        |t| + (Real.sinh 1 * (q * (n + 1 : ℕ)) * J * |t| - D) / 2) +
          2 * 0 * Real.exp (2 * (q * (n + 1 : ℕ)) ^ 2 * (J + 0) * |t|)) ≤ F := by
    rw [mul_zero, zero_mul, add_zero (8 * J * √q * _)]
    refine le_trans ?_ h6
    gcongr
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h1 ((norm_sub_rev _ _).trans_le h2)).trans ?_)
  have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ ‖O‖ * ‖u 0‖ ^ 2)
  have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ ‖O'‖ * ‖u 0‖ ^ 2)
  refine (add_le_add_right h9 _).trans ?_
  rw [mul_add (|t| * _), ← add_assoc, mul_add (‖O‖ * ‖u 0‖ ^ 2)]
  refine (add_le_add_left (add_le_add_left h8 _) _).trans (le_of_eq ?_)
  ring

/-- **The number of levels and the accuracy of the on-site energies for a given accuracy do not
depend on the volume.** In the situation of
`LGT.FluxTail.norm_local_observable_sub_local_observable_le`, let `J₁ ≥ J + δ`, `b = q (n + 1)`,

`D ≥ (4 b³ + 2 b) J₁ |t| + 2 log(1 + κ/ε)`, `κ = 2 √(2|Y|) + 8 |Y| (n + 1) √q J₁ |t|`, and
`2 δ |t| |Y| (n + 1) e^{2 b² J₁ |t|} ≤ ε`.

Then the expectation values differ by at most `ε (2 ‖O‖ + ‖O'‖) ‖u(0)‖²`. -/
theorem norm_local_observable_sub_local_observable_le_of_register (h : IsLocalHop 𝔄 𝓗 m φ S)
    (h' : IsLocalHop 𝔄' 𝓗' m' φ' S) {J δ J₁ ε : ℝ} (hJ : ∀ k, 2 * |𝓗.bound k| ≤ J)
    (hJ' : ∀ k, 2 * |𝓗'.bound k| ≤ J) (hδ0 : 0 ≤ δ) (hJ0 : 0 ≤ J) (hJ₁ : J + δ ≤ J₁)
    (hε : 0 < ε) {n q : ℕ} (hn : ∀ e, (univ.filter fun k ↦ e ∈ S k).card ≤ n) (hq1 : 1 ≤ q)
    (hq : ∀ k, (S k).card ≤ q)
    {u g : ℝ → ℓ²(X, ℂ)} (hu : ∀ t, HasDerivAt u (-Complex.I • g t) t)
    (hg : ∀ t x, g t x = 𝓗.act (u t) x) {v g' : ℝ → ℓ²(X', ℂ)}
    (hv : ∀ t, HasDerivAt v (-Complex.I • g' t) t) (hg' : ∀ t x, g' t x = 𝓗'.act (v t) x) {a : ℕ}
    (h0 : ∀ e x, (a : ℤ) ≤ |m e x| → u 0 x = 0) (h0' : ∀ e x, (a : ℤ) ≤ |m' e x| → v 0 x = 0)
    {D : ℕ} (hr : Set.InjOn r (localBox m univ (a + D + 1)))
    (hB : r '' localBox m univ (a + D + 1) = localBox m' univ (a + D + 1))
    (huv : ∀ x ∈ localBox m univ (a + D + 1), u 0 x = v 0 (r x))
    (hδ : ∀ e z, |z| < ((a + D + 1 : ℕ) : ℤ) → |ψ e z - φ e z| ≤ δ)
    (hψ : ∀ e, ∀ x ∈ localBox m univ (a + D + 1), φ' e (m' e (r x)) = ψ e (m e x))
    (hh : ∀ k, ∀ x ∈ localBox m univ (a + D + 1), ∀ z ∈ localBox m univ (a + D + 1),
      kernel (hop 𝓗' k) (r x) (r z) = kernel (hop 𝓗 k) x z)
    {Y : Finset E} {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hO : O ∈ 𝔄.region Y)
    {O' : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ)} (hO' : O' ∈ 𝔄'.region Y)
    (hOO' : ∀ x ∈ localBox m univ (a + D + 1), ∀ z ∈ localBox m univ (a + D + 1),
      kernel O' (r x) (r z) = kernel O x z) (t : ℝ)
    (hD : (4 * (q * (n + 1 : ℕ)) ^ 3 + 2 * (q * (n + 1 : ℕ))) * (J₁ * |t|) + 2 * Real.log
      (1 + (2 * √(2 * Y.card) + 8 * (Y.card * (n + 1 : ℕ)) * √q * (J₁ * |t|)) / ε) ≤ D)
    (hδε : 2 * δ * (|t| * (Y.card * (n + 1 : ℕ)) *
      Real.exp (2 * (q * (n + 1 : ℕ)) ^ 2 * J₁ * |t|)) ≤ ε) :
    ‖inner ℂ (u t) (O (u t)) - inner ℂ (v t) (O' (v t))‖ ≤
      ε * ((2 * ‖O‖ + ‖O'‖) * ‖u 0‖ ^ 2) := by
  have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have hJ₁0 : 0 ≤ J₁ := (add_nonneg hJ0 hδ0).trans hJ₁
  refine (norm_local_observable_sub_local_observable_le h h' hJ hJ' hδ0 hJ0 hn hq1 hq hu hg hv hg'
    h0 h0' D hr hB huv hδ hψ hh hO hO' hOO' t).trans ?_
  have h1 := register_bound (b := q * (n + 1 : ℕ)) (N := Y.card * (n + 1 : ℕ)) (by positivity)
    (by positivity) (Real.sqrt_nonneg q) (by positivity : 0 ≤ J₁ * |t|) hε hD
  have h2 : 2 * √(2 * Y.card) *
      Real.exp (Real.sinh 1 * (q * (n + 1 : ℕ)) * (J + δ) * |t| - D) +
    |t| * (Y.card * (n + 1 : ℕ)) * (8 * (J + δ) * √q *
      Real.exp (2 * (q * (n + 1 : ℕ)) ^ 3 * (J + δ) * |t| +
        (Real.sinh 1 * (q * (n + 1 : ℕ)) * (J + δ) * |t| - D) / 2)) ≤ ε := by
    calc _ ≤ 2 * √(2 * Y.card) * Real.exp (Real.sinh 1 * (q * (n + 1 : ℕ)) * J₁ * |t| - D) +
        |t| * (Y.card * (n + 1 : ℕ)) * (8 * J₁ * √q *
          Real.exp (2 * (q * (n + 1 : ℕ)) ^ 3 * J₁ * |t| +
            (Real.sinh 1 * (q * (n + 1 : ℕ)) * J₁ * |t| - D) / 2)) := by gcongr
      _ = _ := by
          simp only [← mul_assoc]
          ring
      _ ≤ ε := h1
  have h3 : |t| * (Y.card * (n + 1 : ℕ)) *
      (2 * δ * Real.exp (2 * (q * (n + 1 : ℕ)) ^ 2 * (J + δ) * |t|)) ≤ ε :=
    calc _ ≤ |t| * (Y.card * (n + 1 : ℕ)) *
          (2 * δ * Real.exp (2 * (q * (n + 1 : ℕ)) ^ 2 * J₁ * |t|)) := by gcongr
      _ = _ := by ring
      _ ≤ ε := hδε
  calc _ ≤ ‖u 0‖ ^ 2 * ((‖O‖ + ‖O'‖) * ε + ‖O‖ * ε) := by gcongr
    _ = _ := by ring

end Comparison

end FluxTail

end LGT
