/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LinkNetDynamics
import LGTLean.Reduction.LocalStability
import LGTLean.Reduction.LocalTruncation

/-!
# The flux of one link in a ground state, for shifts with local coefficients

Let `E` be a finite set of links, `G` a commutative group, and

`H = Σ_e φ(l_e) + Σ_k A_k`,  `(A_k ψ)(l) = -c (1_{B_k}(l) ψ(l + w_k) + 1_{B_k}(l - w_k) ψ(l - w_k))`

on `ℓ²(E → G)`: a term of the Hamiltonian connects `l` with `l + w_k` if `l` lies in a set `B_k` of
configurations. For the electric energy `φ` of a lattice gauge theory and the plaquettes `w_k` this
is the Hamiltonian in the flux basis, with every plaquette operator cut off outside `B_k`; for `B_k`
all configurations it is not cut off. The file bounds the probability of a large flux on one link
in the ground state, whatever the number of links and the sets `B_k`, if membership in `B_k` depends
only on the fluxes that `w_k` changes.

*The energy of a flux.* Let `ψ` be a ground state and `e` a link. Split `H - Σ φ = T₀ + T₁`, where
the terms in `T₁` change the flux of `e` and those in `T₀` do not involve it. Let `χ` be the part
`1_{l_e = z} ψ` with the flux of `e` changed from `z` to `0`. Since `T₀` does not involve `e`, the
energy of `χ` without `T₁` is that of `1_{l_e = z} ψ` minus `φ(z) ‖χ‖²`, and `⟨χ, T₁ χ⟩ = 0` since
`T₁` changes the flux of `e`. It is at least the ground state energy, and therefore

`φ(z) ‖1_{l_e = z} ψ‖ ≤ ‖1_{l_e = z} T₁ ψ‖`

(`LGT.FluxTail.mul_norm_cut_eq_le`). No translation invariance of the coefficients in the flux of
`e` is used, in contrast with a comparison with the translated Hamiltonian.

*The tail.* If at most `n` terms change the flux of `e`, each by at most one in the size `|·|`, and
`φ(b) ≥ f(j) > 0` for `|b| ≥ j ≥ 1`, then summing over `z` and iterating gives

`‖1_{|l_e| ≥ M} ψ‖ ≤ Π_{j=1}^M 2 n c / f(j)`

(`LGT.FluxTail.norm_cut_size_le_prod`), at every coupling. For the electric energy `f(j) = a j²` the
right side is `(2 n c / a)^M / (M!)²`.

The statements and the constants are the library's own. The bounds of `LGT.FluxTail.HopData` in
`LGTLean/Reduction/FluxTail.lean` treat low-energy states of other Hamiltonians; here the state is
the ground state and the coefficients may be cut off. The file mentions no gauge theory and moves to
QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.cutShiftTerm` — the shift by a configuration on a set of configurations, plus its
  adjoint.

## Main results

* `LGT.FluxTail.cutShiftTerm_mem_linkRegion` — it is localized on the links that it changes.
* `LGT.FluxTail.mul_norm_cut_eq_le` — the energy of the flux of a link in a ground state.
* `LGT.FluxTail.norm_cut_size_le_prod` — **the tail of the flux of a link in a ground state**.
-/

open Finset
open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open UniformTrotter

variable {E G K : Type*} [AddCommGroup G]

/-! ### Fibres -/

/-- **A bound for every value of a function gives one for a set of values.** -/
theorem mul_norm_cut_preimage_le {X Z : Type*} (m : X → Z) {S : Set Z} {δ : ℝ} (hδ : 0 ≤ δ)
    {ψ χ : ℓ²(X, ℂ)}
    (h : ∀ z ∈ S, δ * ‖cut {x | m x = z} ψ‖ ≤ ‖cut {x | m x = z} χ‖) :
    δ * ‖cut {x | m x ∈ S} ψ‖ ≤ ‖cut {x | m x ∈ S} χ‖ := by
  classical
  -- the weight as a sum over the values
  have key : ∀ φ : ℓ²(X, ℂ), HasSum (fun z ↦ S.indicator (fun z ↦ ‖cut {x | m x = z} φ‖ ^ 2) z)
      (‖cut {x | m x ∈ S} φ‖ ^ 2) := fun φ ↦ by
    have h1 := (hasSum_norm_sq (cut {x | m x ∈ S} φ)).tsum_fiberwise m
    refine h1.congr_fun fun z ↦ ?_
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, norm_cut_sq,
        ← tsum_subtype {x | m x = z} fun x ↦ ‖φ x‖ ^ 2]
      refine tsum_congr fun x ↦ ?_
      have hx : m x = z := x.2
      rw [cut_apply_of_mem (by simpa [hx] using hz)]
    · rw [Set.indicator_of_notMem hz]
      refine ((tsum_congr fun x ↦ ?_).trans tsum_zero).symm
      have hx : m x = z := x.2
      rw [cut_apply_of_notMem (by simpa [hx] using hz), norm_zero, zero_pow two_ne_zero]
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [mul_pow]
  refine hasSum_le (fun z ↦ ?_) ((key ψ).mul_left (δ ^ 2)) (key χ)
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (h z hz) 2
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]

/-! ### The energy of a flux -/

/-- The translations of the configurations preserve the inner product. -/
theorem inner_linkShift_linkShift {X : Type*} [AddCommGroup X] (v : X) (y y' : ℓ²(X, ℂ)) :
    inner ℂ (linkShift v y) (linkShift v y') = inner ℂ y y' := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [linkShift_apply]
  exact (Equiv.addRight v).tsum_eq fun x ↦ inner ℂ (y x) (y' x)

/-! ### Shifts with local coefficients -/

open Classical in
/-- **The shift by `w` on a set of configurations, and its adjoint**, with the coefficient `-c`:
`(A ψ)(l) = -c (1_B(l) ψ(l + w) + 1_B(l - w) ψ(l - w))`. It connects `l` and `l + w` for `l ∈ B`. -/
def cutShiftTerm (c : ℝ) (w : E → G) (B : Set (E → G)) : ℓ²(E → G, ℂ) →L[ℂ] ℓ²(E → G, ℂ) :=
  hopOp (fun l ↦ if l ∈ B then ((-c : ℝ) : ℂ) else 0) (C := |c|)
      (fun l ↦ by split_ifs <;> simp) (Equiv.addRight w) +
    ContinuousLinearMap.adjoint (hopOp (fun l ↦ if l ∈ B then ((-c : ℝ) : ℂ) else 0) (C := |c|)
      (fun l ↦ by split_ifs <;> simp) (Equiv.addRight w))

open Classical in
theorem cutShiftTerm_apply (c : ℝ) (w : E → G) (B : Set (E → G)) (ψ : ℓ²(E → G, ℂ)) (l : E → G) :
    cutShiftTerm c w B ψ l = (if l ∈ B then ((-c : ℝ) : ℂ) else 0) * ψ (l + w) +
      (if l - w ∈ B then ((-c : ℝ) : ℂ) else 0) * ψ (l - w) := by
  have h1 : (Equiv.addRight w).symm l = l - w := by simp [sub_eq_add_neg]
  rw [cutShiftTerm, adjoint_hopOp]
  change (if l ∈ B then ((-c : ℝ) : ℂ) else 0) * ψ (l + w) +
    conj (if (Equiv.addRight w).symm l ∈ B then ((-c : ℝ) : ℂ) else 0) *
      ψ ((Equiv.addRight w).symm l) = _
  rw [h1]
  congr 2
  split_ifs
  exacts [Complex.conj_ofReal _, map_zero _]

theorem isSelfAdjoint_cutShiftTerm (c : ℝ) (w : E → G) (B : Set (E → G)) :
    IsSelfAdjoint (cutShiftTerm c w B) :=
  IsSelfAdjoint.add_star_self _

theorem norm_cutShiftTerm_le {c : ℝ} (hc : 0 ≤ c) (w : E → G) (B : Set (E → G)) :
    ‖cutShiftTerm c w B‖ ≤ 2 * c := by
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, ← two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_hopOp_le _ _ _).trans_eq (by
    rw [abs_abs, abs_of_nonneg hc])) zero_le_two

/-- The shift on a set and the shift on its complement. -/
theorem cutShiftTerm_add_compl (c : ℝ) (w : E → G) (B : Set (E → G)) :
    cutShiftTerm c w B + cutShiftTerm c w Bᶜ = cutShiftTerm c w Set.univ :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ by
    change cutShiftTerm c w B ψ l + cutShiftTerm c w Bᶜ ψ l = _
    simp only [cutShiftTerm_apply, Set.mem_compl_iff, Set.mem_univ, ite_true]
    by_cases h1 : l ∈ B <;> by_cases h2 : l - w ∈ B <;> simp [h1, h2, add_comm]

/-- **The shift is localized** in a set of links that contains those that it changes and those on
which the set `B` depends. -/
theorem cutShiftTerm_mem_linkRegion (c : ℝ) {w : E → G} {B : Set (E → G)} {Y : Finset E}
    (hw : ∀ e ∉ Y, w e = 0) (hB : ∀ x y : E → G, (∀ e ∈ Y, x e = y e) → (x ∈ B ↔ y ∈ B)) :
    cutShiftTerm c w B ∈ linkRegion (FluxConfig.pi E G) Y := by
  classical
  refine mem_linkRegion.2 ⟨fun F C hF h ↦ ?_, fun v hv ↦ ?_⟩
  · have h1 : ∀ l, F (l + w) = F l := fun l ↦ h _ _ fun e he ↦ by
      change l e + w e = l e
      rw [hw e he, add_zero]
    have h2 : ∀ l, F (l - w) = F l := fun l ↦ by rw [← h1 (l - w), sub_add_cancel]
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
    change (F l : ℂ) * cutShiftTerm c w B ψ l = cutShiftTerm c w B (mulOp F C hF ψ) l
    rw [cutShiftTerm_apply, cutShiftTerm_apply, mulOp_apply, mulOp_apply, h1, h2]
    ring
  · have h1 : ∀ l, (l + v ∈ B ↔ l ∈ B) := fun l ↦ hB _ _ fun e he ↦ by
      change l e + v e = l e
      rw [show v e = 0 from hv e he, add_zero]
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
    change linkShift v (cutShiftTerm c w B ψ) l = cutShiftTerm c w B (linkShift v ψ) l
    rw [linkShift_apply, cutShiftTerm_apply, cutShiftTerm_apply, linkShift_apply, linkShift_apply,
      add_right_comm, ← sub_add_eq_add_sub, if_congr (h1 l) rfl rfl, if_congr (h1 (l - w)) rfl rfl]

/-- The part of `A ψ` in a set `P` of configurations is determined by the part of `ψ` in a set `P'`
that contains the configurations connected with `P`. -/
theorem norm_cut_shiftTerm_le {c : ℝ} (hc : 0 ≤ c) {w : E → G} {B P P' : Set (E → G)}
    (h : ∀ l ∈ B, (l ∈ P → l + w ∈ P') ∧ (l + w ∈ P → l ∈ P')) (ψ : ℓ²(E → G, ℂ)) :
    ‖cut P (cutShiftTerm c w B ψ)‖ ≤ 2 * c * ‖cut P' ψ‖ := by
  classical
  have h1 : cut P (cutShiftTerm c w B ψ) = cut P (cutShiftTerm c w B (cut P' ψ)) := by
    refine lp.ext <| funext fun l ↦ ?_
    by_cases hl : l ∈ P
    · rw [cut_apply_of_mem hl, cut_apply_of_mem hl, cutShiftTerm_apply, cutShiftTerm_apply]
      congr 1
      · by_cases h2 : l ∈ B
        · rw [cut_apply_of_mem ((h l h2).1 hl)]
        · rw [ite_eq_right h2, zero_mul, zero_mul]
      · by_cases h2 : l - w ∈ B
        · rw [cut_apply_of_mem ((h _ h2).2 (by rwa [sub_add_cancel]))]
        · rw [ite_eq_right h2, zero_mul, zero_mul]
    · rw [cut_apply_of_notMem hl, cut_apply_of_notMem hl]
  rw [h1]
  exact (norm_cut_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_cutShiftTerm_le hc w B) (norm_nonneg _)))

/-- A shift that changes the flux of a link has the mean value zero in the states where this flux is
zero. -/
theorem inner_cutShiftTerm_eq_zero (c : ℝ) {w : E → G} (B : Set (E → G)) {e : E} (hw : w e ≠ 0)
    {y : ℓ²(E → G, ℂ)} (hy : ∀ l, l e ≠ 0 → y l = 0) : inner ℂ y (cutShiftTerm c w B y) = 0 := by
  classical
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun l ↦ ?_).trans tsum_zero
  by_cases hl : l e = 0
  · rw [cutShiftTerm_apply, hy (l + w) (by simpa [hl] using hw),
      hy (l - w) (by simpa [hl] using hw),
      mul_zero, mul_zero, add_zero, inner_zero_right]
  · rw [hy l hl, inner_zero_left]

/-! ### The flux of a link -/

variable [Fintype E] {d : (E → G) → ℝ} {φ : G → ℝ} {ψ : ℓ²(E → G, ℂ)} {E₀ : ℝ}

/-- **The energy of the flux of a link in a ground state.** Let `H = Σ_e φ(l_e) + T₀ + T₁` with
`φ(0) = 0`, where `T₀` is localized on a set of links that does not contain `e`, and `T₁` has the
mean value zero in all states with `l_e = 0`. Then `φ(z) ‖1_{l_e = z} ψ‖ ≤ ‖1_{l_e = z} T₁ ψ‖` for
every ground state `ψ` of `H` and every `z`. -/
theorem mul_norm_cut_eq_le (hd : ∀ l, d l = ∑ e, φ (l e)) (hφ0 : φ 0 = 0)
    {T₀ T₁ : ℓ²(E → G, ℂ) →L[ℂ] ℓ²(E → G, ℂ)}
    (hE : ∀ y ∈ trialStates (Set.univ : Set (E → G)), E₀ * ‖y‖ ^ 2 ≤ energy d (T₀ + T₁) y)
    (hψ : ∀ l, d l * ψ l + (T₀ + T₁) ψ l = E₀ * ψ l) {e : E} {Y : Finset E} (he : e ∉ Y)
    (hT₀ : T₀ ∈ linkRegion (FluxConfig.pi E G) Y)
    (hT₁ : ∀ y : ℓ²(E → G, ℂ), (∀ l, l e ≠ 0 → y l = 0) → inner ℂ y (T₁ y) = 0) (z : G) :
    φ z * ‖cut {l : E → G | l e = z} ψ‖ ≤ ‖cut {l : E → G | l e = z} (T₁ ψ)‖ := by
  classical
  set S : Set (E → G) := {l | l e = z} with hS
  set v : E → G := Pi.single e z with hv
  -- the part of the state with the flux `z`, moved to the flux zero
  have h1 : Commute (cut S) T₀ := (mem_linkRegion.1 hT₀).1 _ _ _ fun x y hxy ↦ by
    have h2 : x ∈ S ↔ y ∈ S := by
      rw [hS, Set.mem_ofPred_eq, Set.mem_ofPred_eq, show x e = y e from hxy e he]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h2.1 hx)]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h ↦ hx (h2.2 h)]
  have h2 : Commute (linkShift v) T₀ := (mem_linkRegion.1 hT₀).2 v fun e' he' ↦
    Pi.single_eq_of_ne (ne_of_mem_of_not_mem he' he) _
  have h1' : ∀ y, cut S (T₀ y) = T₀ (cut S y) := fun y ↦ congrArg (fun A ↦ A y) h1.eq
  have h2' : ∀ y, linkShift v (T₀ y) = T₀ (linkShift v y) := fun y ↦ congrArg (fun A ↦ A y) h2.eq
  set y := cut S ψ with hy
  set χ := linkShift v y with hχ
  have h3 : ∀ l, l e ≠ 0 → χ l = 0 := fun l hl ↦ by
    rw [hχ, linkShift_apply, hy, cut_apply_of_notMem]
    simpa [hS, hv] using hl
  have h4 : ∀ l, l e = 0 → d (l + v) = d l + φ z := fun l hl ↦ by
    rw [hd, hd, ← add_sum_erase _ _ (mem_univ e), ← add_sum_erase (a := e) _ _ (mem_univ e), hl,
      hφ0, zero_add, Pi.add_apply, hl, zero_add, hv, Pi.single_eq_same, add_comm]
    refine congrArg (· + _) (sum_congr rfl fun e' he' ↦ ?_)
    rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase he'), add_zero]
  -- the energy of the moved state
  set u : ℓ²(E → G, ℂ) :=
    linkShift v (cut S ((E₀ : ℂ) • ψ - T₀ ψ - T₁ ψ)) - (φ z : ℂ) • χ with hu
  have h5 : IsMul d χ u := fun l ↦ by
    change linkShift v (cut S ((E₀ : ℂ) • ψ - T₀ ψ - T₁ ψ)) l - (φ z : ℂ) * χ l = d l * χ l
    by_cases hl : l e = 0
    · have h6 : l + v ∈ S := by simp [hS, hv, hl]
      have h7 := hψ (l + v)
      rw [hχ, linkShift_apply, linkShift_apply, cut_apply_of_mem h6, hy, cut_apply_of_mem h6]
      rw [h4 l hl, add_apply, lp.coeFn_add, Pi.add_apply] at h7
      change (E₀ : ℂ) * ψ (l + v) - T₀ ψ (l + v) - T₁ ψ (l + v) - _ = _
      push_cast at h7
      linear_combination -h7
    · have h6 : l + v ∉ S := by simpa [hS, hv] using hl
      rw [h3 l hl, linkShift_apply, cut_apply_of_notMem h6, mul_zero, mul_zero, sub_zero]
  have h6 := mul_norm_sq_le_of_isMul hE h5
  have h7 : u + (T₀ + T₁) χ = linkShift v ((E₀ : ℂ) • y - cut S (T₁ ψ) - (φ z : ℂ) • y) +
      T₁ χ := by
    rw [hu, add_apply, hχ, ← h2', hy, ← h1']
    simp only [map_sub, map_smul]
    abel
  have h8 : ‖χ‖ = ‖y‖ := by
    have h9 := inner_linkShift_linkShift v y y
    rw [← hχ, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h9
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h9)
  rw [h7, inner_add_right, hT₁ χ h3, add_zero, hχ, inner_linkShift_linkShift, ← hχ, h8,
    inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, Complex.sub_re, Complex.sub_re] at h6
  have h9 : -(inner ℂ y (cut S (T₁ ψ))).re ≤ ‖y‖ * ‖cut S (T₁ ψ)‖ :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have h10 : ∀ a : ℝ, ((a : ℂ) * ((‖y‖ : ℂ)) ^ 2).re = a * ‖y‖ ^ 2 := fun a ↦ by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h11 : φ z * ‖y‖ ^ 2 ≤ ‖y‖ * ‖cut S (T₁ ψ)‖ := by
    simp only [Complex.coe_algebraMap, h10] at h6
    linarith
  rcases (norm_nonneg y).eq_or_lt with h12 | h12
  · rw [← h12, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h12
    linarith [show ‖y‖ * (φ z * ‖y‖) = φ z * ‖y‖ ^ 2 by ring]

variable [Fintype K] {c : ℝ} {w : K → E → G} {B : K → Set (E → G)} {n : ℕ}

/-- **The flux of a link in a ground state.** Let `H = Σ_e φ(l_e) + Σ_k A_k`, where `A_k` is the
shift by `w_k` on the set `B_k`, with the coefficient `-c`, and let at most `n` of the shifts
change the flux of the link `e`. Let `Z'` contain all values of this flux that the `A_k` connect
with the values in `Z`. If `φ ≥ δ` on `Z`, then `δ ‖1_{l_e ∈ Z} ψ‖ ≤ 2 n c ‖1_{l_e ∈ Z'} ψ‖` for
every ground state `ψ`. -/
theorem mul_norm_cut_flux_le [DecidableEq G] (hd : ∀ l, d l = ∑ e, φ (l e)) (hφ0 : φ 0 = 0)
    (hc : 0 ≤ c)
    (hE : ∀ y ∈ trialStates (Set.univ : Set (E → G)),
      E₀ * ‖y‖ ^ 2 ≤ energy d (∑ k, cutShiftTerm c (w k) (B k)) y)
    (hψ : ∀ l, d l * ψ l + (∑ k, cutShiftTerm c (w k) (B k)) ψ l = E₀ * ψ l) (e : E)
    (hB : ∀ k, w k e = 0 → ∀ x y : E → G, (∀ e' ≠ e, x e' = y e') → (x ∈ B k ↔ y ∈ B k))
    (hn : (univ.filter fun k ↦ w k e ≠ 0).card ≤ n) {Z Z' : Set G} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ z ∈ Z, δ ≤ φ z)
    (hZ : ∀ k, w k e ≠ 0 → ∀ l ∈ B k,
      (l e ∈ Z → l e + w k e ∈ Z') ∧ (l e + w k e ∈ Z → l e ∈ Z')) :
    δ * ‖cut {l : E → G | l e ∈ Z} ψ‖ ≤ 2 * n * c * ‖cut {l : E → G | l e ∈ Z'} ψ‖ := by
  classical
  set T₀ := ∑ k with ¬w k e ≠ 0, cutShiftTerm c (w k) (B k) with hT₀
  set T₁ := ∑ k with w k e ≠ 0, cutShiftTerm c (w k) (B k) with hT₁
  have h1 : ∑ k, cutShiftTerm c (w k) (B k) = T₀ + T₁ := by
    rw [hT₀, hT₁, add_comm, sum_filter_add_sum_filter_not]
  rw [h1] at hE hψ
  have h2 := mul_norm_cut_preimage_le (fun l : E → G ↦ l e) (S := Z) hδ0 (ψ := ψ) (χ := T₁ ψ)
    fun z hz ↦ (mul_le_mul_of_nonneg_right (hδ z hz) (norm_nonneg _)).trans
      (mul_norm_cut_eq_le hd hφ0 hE hψ (e := e) (Y := univ.erase e) (notMem_erase _ _)
        (Subalgebra.sum_mem _ fun k hk ↦ ?_) (fun y hy ↦ ?_) z)
  · refine h2.trans ?_
    rw [hT₁, _root_.sum_apply, map_sum]
    refine (norm_sum_le_of_le _ fun k hk ↦ norm_cut_shiftTerm_le hc
      (P' := {l : E → G | l e ∈ Z'}) (fun l hl ↦ hZ k (mem_filter.1 hk).2 l hl) ψ).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) (by positivity)).trans_eq ?_
    ring
  · have h3 : w k e = 0 := not_not.1 (mem_filter.1 hk).2
    refine cutShiftTerm_mem_linkRegion c (fun e' he' ↦ ?_) fun x y hxy ↦
      hB k h3 x y fun e' he' ↦ hxy e' (mem_erase.2 ⟨he', mem_univ _⟩)
    rw [show e' = e by simpa using he', h3]
  · rw [hT₁, _root_.sum_apply, inner_sum]
    exact sum_eq_zero fun k hk ↦ inner_cutShiftTerm_eq_zero c (B k) (mem_filter.1 hk).2 hy

/-- **The tail of the flux of a link in a ground state.** Let the size `|b|` of the fluxes change by
at most one under the shifts, and `φ(b) ≥ f(j) > 0` for `|b| ≥ j ≥ 1`. Then the weight of the fluxes
`|l_e| ≥ M` in every normalized ground state satisfies `‖1_{|l_e| ≥ M} ψ‖ ≤ Π_{j=1}^M 2 n c/f(j)`,
whatever the number of links and the sets `B_k`. -/
theorem norm_cut_size_le_prod [DecidableEq G] (hd : ∀ l, d l = ∑ e, φ (l e)) (hφ0 : φ 0 = 0)
    (hc : 0 ≤ c)
    (hE : ∀ y ∈ trialStates (Set.univ : Set (E → G)),
      E₀ * ‖y‖ ^ 2 ≤ energy d (∑ k, cutShiftTerm c (w k) (B k)) y)
    (hψ : ∀ l, d l * ψ l + (∑ k, cutShiftTerm c (w k) (B k)) ψ l = E₀ * ψ l) (hψ1 : ‖ψ‖ = 1) (e : E)
    (hB : ∀ k, w k e = 0 → ∀ x y : E → G, (∀ e' ≠ e, x e' = y e') → (x ∈ B k ↔ y ∈ B k))
    (hn : (univ.filter fun k ↦ w k e ≠ 0).card ≤ n) {N : G → ℕ}
    (hN : ∀ k, ∀ b, N b ≤ N (b + w k e) + 1 ∧ N (b + w k e) ≤ N b + 1) {f : ℕ → ℝ}
    (hf0 : ∀ j, 0 < f (j + 1)) (hf : ∀ j b, j + 1 ≤ N b → f (j + 1) ≤ φ b) (M : ℕ) :
    ‖cut {l : E → G | M ≤ N (l e)} ψ‖ ≤ ∏ j ∈ range M, 2 * n * c / f (j + 1) := by
  induction M with
  | zero => exact (norm_cut_apply_le _ _).trans_eq hψ1
  | succ M ih =>
    have h1 := mul_norm_cut_flux_le hd hφ0 hc hE hψ e hB hn (Z := {b | M + 1 ≤ N b})
      (Z' := {b | M ≤ N b}) (hf0 M).le (fun b hb ↦ hf M b hb) fun k _ l _ ↦ by
        have h2 := hN k (l e)
        simp only [Set.mem_ofPred_eq]
        omega
    rw [prod_range_succ, mul_div_assoc', le_div_iff₀ (hf0 M), mul_comm]
    exact h1.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (mul_comm _ _))

end FluxTail

end LGT
