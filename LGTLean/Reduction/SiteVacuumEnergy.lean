/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteGeneration
import LGTLean.Reduction.LocalTail

/-!
# A lower bound of the energy of a state by its energy on some sites

Let `H = d + ∑_{e ∈ S} u_e + A + B` on `ℓ²(𝔼 → κ)`, where `u_e` is a function of the site `e` that
vanishes at the state `o`, `d` does not depend on the sites in `S`, the bounded operator `A` acts
trivially on the sites in `S`, and `B` is bounded. Let `K` be a set of states that is preserved when
a site of `S` is moved to `o`. If `E₀` is a lower bound of `H` on `K`, then
(`LGT.SiteVacuum.le_energyForm`)

`E₀ + ∑_{e ∈ S} ⟨Φ, u_e Φ⟩ - 2 ‖B‖ ≤ ⟨Φ, H Φ⟩`

for every unit vector `Φ` of `K` for which the energies are finite. For a lattice gauge theory `S`
is the set of the links of a string, `u_e` is the electric energy, and `B` is the sum of the terms
that act on these links: a string raises the energy above that of the vacuum by at least its
electric energy up to the norms of these terms.

The proof moves the sites in `S` to the state `o`, one after the other. The operator `A` does not
change. The statements mention no gauge theory; the file moves to QICLean with
`LGTLean/Net/SiteGeneration.lean`.
-/

open ManyBody Finset
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace SiteVacuum

open FluxTail LocalCutoff

variable {𝔼 κ : Type*} [DecidableEq 𝔼] [DecidableEq κ]

/-- The basis of the states of one site. -/
local notation "𝐛" => (Finsupp.basisSingleOne : Module.Basis κ ℂ (κ →₀ ℂ))

/-- **The sum over the states of one site.** -/
theorem hasSum_update {W : Type*} [NormedAddCommGroup W] [CompleteSpace W] (e : 𝔼) (o : κ)
    {F : (𝔼 → κ) → W} (hF : Summable F) :
    (∀ a, Summable fun k : 𝔼 → κ ↦ if k e = o then F (Function.update k e a) else 0) ∧
      HasSum (fun a ↦ ∑' k : 𝔼 → κ, if k e = o then F (Function.update k e a) else 0)
        (∑' k, F k) := by
  let φ := Equiv.funSplitAt e κ
  have hφ : ∀ a b r, Function.update (φ.symm (b, r)) e a = φ.symm (a, r) := fun a b r ↦ by
    funext j
    by_cases hj : j = e
    · subst hj; simp [φ, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [φ, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have he : ∀ b r, φ.symm (b, r) e = b := fun b r ↦ by
    simp [φ, Equiv.funSplitAt, Equiv.piSplitAt]
  have hF' : Summable fun p : κ × ({j // j ≠ e} → κ) ↦ F (φ.symm p) := φ.symm.summable_iff.2 hF
  have h1 : ∀ a, HasSum (fun k : 𝔼 → κ ↦ if k e = o then F (Function.update k e a) else 0)
      (∑' r, F (φ.symm (a, r))) := fun a ↦ by
    rw [← φ.symm.hasSum_iff]
    have h2 : Function.Injective fun r : {j // j ≠ e} → κ ↦ (o, r) := Prod.mk_right_injective o
    refine (h2.hasSum_iff fun p hp ↦ ?_).1 ?_
    · obtain ⟨b, r⟩ := p
      have hb : b ≠ o := fun h ↦ hp ⟨r, by rw [h]⟩
      change (if φ.symm (b, r) e = o then _ else _) = _
      rw [he, ite_eq_right hb]
    · refine (hF'.prod_factor a).hasSum.congr_fun fun r ↦ ?_
      change (if φ.symm (o, r) e = o then _ else _) = _
      rw [he, ite_eq_left rfl, hφ]
  refine ⟨fun a ↦ (h1 a).summable, ?_⟩
  simp only [fun a ↦ (h1 a).tsum_eq]
  rw [← φ.symm.tsum_eq]
  exact hF'.hasSum.prod_fiberwise fun a ↦ (hF'.prod_factor a).hasSum

/-- `E` is a lower bound of the energies of the states in `K` for which the energy is finite. -/
def IsFormBound (K : Set (ConfigL2 𝔼 κ)) (d : (𝔼 → κ) → ℝ)
    (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ) : Prop :=
  ∀ y ∈ K, Summable (fun k ↦ d k * ‖y k‖ ^ 2) → E * ‖y‖ ^ 2 ≤ energyForm d A y

variable {K : Set (ConfigL2 𝔼 κ)} {d : (𝔼 → κ) → ℝ} {A B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {E : ℝ} {o : κ}

omit [DecidableEq 𝔼] [DecidableEq κ] in
/-- A bounded change of the operator. -/
theorem IsFormBound.sub (h : IsFormBound K d (A + B) E) :
    IsFormBound K d A (E - ‖B‖) := fun y hyK hy ↦ by
  have h1 := h y hyK hy
  have h2 : (⟪y, B y⟫_ℂ).re ≤ ‖B‖ * ‖y‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖y‖ * ‖B y‖ ≤ ‖y‖ * (‖B‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm y) (norm_nonneg _)
      _ = _ := by ring
  rw [energyForm, add_apply, inner_add_right, Complex.add_re] at h1
  rw [energyForm]
  linarith

/-- **One site in its lowest state**: if the energy without the site is a lower bound for the states
in which the site is in the state `o`, it is one for all states. -/
theorem IsFormBound.site {e : 𝔼} {u : κ → ℝ} (hu : u o = 0)
    (hd : ∀ k a, d (Function.update k e a) = d k)
    (hA : ∀ a a', Commute (siteUnit 𝐛 e a a') A)
    (hK : ∀ y ∈ K, ∀ a, siteUnit 𝐛 e o a y ∈ K)
    (h : IsFormBound K (fun k ↦ d k + u (k e)) A E) : IsFormBound K d A E := fun y hyK hy ↦ by
  let Y : κ → ConfigL2 𝔼 κ := fun a ↦ siteUnit 𝐛 e o a y
  have hY : ∀ a k, Y a k = if k e = o then y (Function.update k e a) else 0 := fun a k ↦ by
    rw [siteUnit_apply]
    split_ifs <;> rfl
  have hAY : ∀ a k, A (Y a) k = if k e = o then A y (Function.update k e a) else 0 := fun a k ↦ by
    have h1 := DFunLike.congr_fun (hA o a).eq y
    change siteUnit 𝐛 e o a (A y) = A (Y a) at h1
    rw [← h1, siteUnit_apply]
    split_ifs <;> rfl
  -- the energies
  obtain ⟨h1s, h1⟩ := hasSum_update e o hy
  have h1e : ∀ a, (fun k ↦ (d k + u (k e)) * ‖Y a k‖ ^ 2) = fun k ↦ if k e = o then
      d (Function.update k e a) * ‖y (Function.update k e a)‖ ^ 2 else 0 := fun a ↦ by
    funext k
    rw [hY]
    split_ifs with hk
    · rw [hk, hu, add_zero, hd]
    · simp
  obtain ⟨-, h2⟩ := hasSum_update e o (FluxTail.hasSum_norm_sq y).summable
  have h2e : ∀ a, ∑' k : 𝔼 → κ, (if k e = o then ‖y (Function.update k e a)‖ ^ 2 else 0) =
      ‖Y a‖ ^ 2 := fun a ↦ by
    rw [← (FluxTail.hasSum_norm_sq (Y a)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [hY]
    split_ifs <;> simp
  obtain ⟨-, h3⟩ := hasSum_update e o (lp.hasSum_inner (𝕜 := ℂ) y (A y)).summable
  have h3e : ∀ a, ∑' k : 𝔼 → κ, (if k e = o then
      ⟪y (Function.update k e a), A y (Function.update k e a)⟫_ℂ else 0) = ⟪Y a, A (Y a)⟫_ℂ :=
    fun a ↦ by
      rw [← (lp.hasSum_inner (𝕜 := ℂ) (Y a) (A (Y a))).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      rw [hY, hAY]
      split_ifs <;> simp
  simp only [h2e, (FluxTail.hasSum_norm_sq y).tsum_eq] at h2
  simp only [h3e, (lp.hasSum_inner (𝕜 := ℂ) y (A y)).tsum_eq] at h3
  have h4 := h1.add (Complex.hasSum_re h3)
  refine hasSum_le (fun a ↦ ?_) (h2.mul_left E) h4
  have h5 := h (Y a) (hK y hyK a) (by rw [h1e]; exact h1s a)
  rwa [energyForm, h1e] at h5

/-- **Several sites in their lowest states.** -/
theorem IsFormBound.sites {S : Finset 𝔼} {u : 𝔼 → κ → ℝ} (hu : ∀ e ∈ S, u e o = 0)
    (hd : ∀ e ∈ S, ∀ k a, d (Function.update k e a) = d k)
    (hA : ∀ e ∈ S, ∀ a a', Commute (siteUnit 𝐛 e a a') A)
    (hK : ∀ e ∈ S, ∀ y ∈ K, ∀ a, siteUnit 𝐛 e o a y ∈ K)
    (h : IsFormBound K (fun k ↦ d k + ∑ e ∈ S, u e (k e)) A E) : IsFormBound K d A E := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert e S he ih =>
    refine ih (fun e' h' ↦ hu e' (mem_insert_of_mem h')) (fun e' h' ↦ hd e' (mem_insert_of_mem h'))
      (fun e' h' ↦ hA e' (mem_insert_of_mem h')) (fun e' h' ↦ hK e' (mem_insert_of_mem h')) ?_
    refine IsFormBound.site (o := o) (e := e) (u := u e) (hu e (mem_insert_self _ _)) (fun k a ↦ ?_)
      (hA e (mem_insert_self _ _)) (hK e (mem_insert_self _ _)) ?_
    · rw [hd e (mem_insert_self _ _)]
      congr 1
      exact sum_congr rfl fun e' h' ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem h' he)]
    · refine cast (congrArg (IsFormBound K · A E) (funext fun k ↦ ?_)) h
      rw [sum_insert he]
      ring

/-- **The energy of a state with excited sites.** Let `E₀` be a lower bound on `K` of
`H = d + ∑_{e ∈ S} u_e + A + B`, where `d` does not depend on the sites in `S` and `A` commutes with
the operators on them. Then
`E₀ + ∑_{e ∈ S} ⟨Φ, u_e Φ⟩ - 2 ‖B‖ ≤ ⟨Φ, H Φ⟩` for every unit vector `Φ` of `K` with finite
energies. -/
theorem le_energyForm {S : Finset 𝔼} {u : 𝔼 → κ → ℝ} (hu : ∀ e ∈ S, u e o = 0)
    (hd : ∀ e ∈ S, ∀ k a, d (Function.update k e a) = d k)
    (hA : ∀ e ∈ S, ∀ a a', Commute (siteUnit 𝐛 e a a') A)
    (hK : ∀ e ∈ S, ∀ y ∈ K, ∀ a, siteUnit 𝐛 e o a y ∈ K)
    (h : IsFormBound K (fun k ↦ d k + ∑ e ∈ S, u e (k e)) (A + B) E) {Φ : ConfigL2 𝔼 κ}
    (hΦK : Φ ∈ K) (hΦ : ‖Φ‖ = 1) (hdΦ : Summable fun k ↦ d k * ‖Φ k‖ ^ 2)
    (huΦ : ∀ e ∈ S, Summable fun k ↦ u e (k e) * ‖Φ k‖ ^ 2) :
    E + ∑ e ∈ S, ∑' k, u e (k e) * ‖Φ k‖ ^ 2 - 2 * ‖B‖ ≤
      energyForm (fun k ↦ d k + ∑ e ∈ S, u e (k e)) (A + B) Φ := by
  have h1 := h.sub.sites hu hd hA hK Φ hΦK hdΦ
  have h2 : (⟪Φ, B Φ⟫_ℂ).re ≥ -‖B‖ := by
    have h3 := (abs_le.1 (Complex.abs_re_le_norm ⟪Φ, B Φ⟫_ℂ)).1
    have h4 := (norm_inner_le_norm (𝕜 := ℂ) Φ (B Φ)).trans
      (mul_le_mul_of_nonneg_left (B.le_opNorm Φ) (norm_nonneg _))
    rw [hΦ, one_mul, mul_one] at h4
    linarith
  have h3 : ∑' k, (d k + ∑ e ∈ S, u e (k e)) * ‖Φ k‖ ^ 2 =
      ∑' k, d k * ‖Φ k‖ ^ 2 + ∑ e ∈ S, ∑' k, u e (k e) * ‖Φ k‖ ^ 2 := by
    rw [← Summable.tsum_finsetSum huΦ, ← hdΦ.tsum_add (summable_sum huΦ)]
    exact tsum_congr fun k ↦ by rw [add_mul, sum_mul]
  rw [hΦ, one_pow, mul_one, energyForm] at h1
  rw [energyForm, h3, add_apply, inner_add_right, Complex.add_re]
  linarith

end SiteVacuum

end LGT

end
