/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FiniteVolume
import LGTLean.Reduction.GroundStateGap

/-!
# The energy of a part of an infinite lattice

Let `Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})` be the Hamiltonian of
`LGT.FluxTail.IsFinsuppFluxSystem` on an infinite set of links, with `c ≥ 0`, `φ(0) = 0` and
`φ(b) > 0` for `b ≠ 0`. For a finite set `Y` of links and a finite set `F` of terms on these links
let `E(F)` be the least energy of the finite system on `Y` with the terms in `F`
(`LGT.FluxTail.volumeSystem`), and let `ψ` be a normalized ground state of `H_F` on the infinite
set of links.

* The energy of `ψ` is `E(F)` (`LGT.FluxTail.IsFinsuppFluxSystem.energy_eq_groundEnergy`).
* **The energies are subadditive up to the terms between the parts**: if `F₁` and `F₂` are disjoint
  subsets of `F` on disjoint sets of links, then `E(F) ≤ E(F₁) + E(F₂) + 2c |F \ (F₁ ∪ F₂)|`
  (`LGT.FluxTail.IsFinsuppFluxSystem.groundEnergy_le_add`).
* **The energy of a part**: let `F₁ ⊆ F` be a set of terms on the links `Y₁`, and let `D` contain
  the other terms of `F` that act on links in `Y₁`. In the ground state `ψ` of `H_F` the energy of
  the part `Σ_{e ∈ Y₁} φ(l_e) + Σ_{k ∈ F₁} h_k` lies between `E(F₁)` and `E(F₁) + 4c |D|`
  (`LGT.FluxTail.IsFinsuppFluxSystem.groundEnergy_le_sum_part`,
  `LGT.FluxTail.IsFinsuppFluxSystem.sum_part_le`). The bound does not depend on `F`, and no gap is
  assumed.

*The argument for the energy of a part.* The product of a trial state of the part and one of the
terms that do not act on `Y₁` has the sum of their energies, up to `2c` for every term in `D`. In
`ψ` the terms that do not act on `Y₁` have at least their least energy, and the terms in `D` have
mean values of at least `-2c`. The difference is the second bound; the first is the variational
principle. This is the usual proof that the energy density of the ground state is that of the
thermodynamic limit. The statements mention no gauge theory; the file moves to QICLean with
`LGT.FluxTail`. The formulation and the constants are the library's own.

## Main definitions

* `LGT.FluxTail.volumeSystem` — the finite system of finitely many links and terms.

## Main results

* `LGT.FluxTail.IsFinsuppFluxSystem.energy_eq_groundEnergy` — the energy of a finite volume.
* `LGT.FluxTail.IsFinsuppFluxSystem.groundEnergy_le_add` — **subadditivity**.
* `LGT.FluxTail.IsFinsuppFluxSystem.sum_part_le` — **the energy of a part**.
-/

open Finset
open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

/-! ### The finite system of finitely many links and terms -/

section VolumeSystem

variable {B E K : Type*} [AddCommGroup B]

/-- **The finite system** `Σ_{e ∈ Y} φ(l_e) - c Σ_{k ∈ F} (T_{w_k} + T_{-w_k})` on the links in `Y`
with the terms in `F`. -/
def volumeSystem (φ : B → ℝ) (c : ℝ) (w : K → E →₀ B) (F : Finset K) (Y : Finset E) :
    HopData (Y → B) F where
  diag l := ∑ e, φ (l e)
  perm k := Equiv.addRight fun e : Y ↦ w k e
  coeff _ _ := ((-c : ℝ) : ℂ)
  bound _ := |c|
  norm_coeff_le _ _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]

theorem isFluxSystem_volumeSystem (φ : B → ℝ) (c : ℝ) (w : K → E →₀ B) (F : Finset K)
    (Y : Finset E) :
    IsFluxSystem (volumeSystem φ c w F Y) φ c fun (k : F) (e : Y) ↦ w k e where
  diag _ := rfl
  perm _ _ := rfl
  coeff _ _ := rfl

/-- **The names of the links and terms do not matter**: if a finite system with the links `E₁`, the
terms `K₁` and the shifts `w¹` is embedded in the infinite one by `f : E₁ → E` and `κ : K₁ → K`,
its least energy is that of the finite system on the images. -/
theorem groundEnergy_volumeSystem_map {φ : B → ℝ} {c : ℝ} {w : K → E →₀ B} {E₁ K₁ : Type*}
    [Fintype E₁] [Fintype K₁] {𝓗₁ : HopData (E₁ → B) K₁} {w₁ : K₁ → E₁ → B}
    (h₁ : IsFluxSystem 𝓗₁ φ c w₁) (hc : 0 ≤ c) (hφ : ∀ b, 0 ≤ φ b) (hφ0 : φ 0 = 0) (f : E₁ ↪ E)
    (κ : K₁ ↪ K) (hw : ∀ k e, w (κ k) (f e) = w₁ k e)
    (hw0 : ∀ k e, e ∉ Set.range f → w (κ k) e = 0) :
    (volumeSystem φ c w (univ.map κ) (univ.map f)).groundEnergy Set.univ =
      𝓗₁.groundEnergy Set.univ := by
  classical
  have hr := isFluxSystem_volumeSystem φ c w (univ.map κ) (univ.map f)
  have hb : IsBlockSystem (fun (k : univ.map κ) (e : univ.map f) ↦ w k e) w₁
      (fun p : Unit × E₁ ↦ (⟨f p.2, mem_map_of_mem f (mem_univ _)⟩ : univ.map f))
        fun p : Unit × K₁ ↦ (⟨κ p.2, mem_map_of_mem κ (mem_univ _)⟩ : univ.map κ) := by
    refine ⟨fun p p' hp ↦ Prod.ext rfl (f.injective (congrArg Subtype.val hp)),
      fun p p' hp ↦ Prod.ext rfl (κ.injective (congrArg Subtype.val hp)),
      fun _ k _ e ↦ ?_, fun _ k e he ↦ hw0 k e ?_⟩
    · simp only [ite_true]
      exact hw k e
    · rintro ⟨e', he'⟩
      exact he ⟨((), e'), Subtype.ext he'⟩
  have h5 := hr.groundEnergy_le_card_mul h₁ hb hc hφ hφ0
  have h6 := hr.le_groundEnergy_of_blocks h₁ hb hc hφ
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h5 h6
  rw [one_mul, Fintype.card_coe, card_map, card_univ, sub_self, mul_zero, sub_zero] at h6
  exact le_antisymm h5 h6

end VolumeSystem

namespace IsFinsuppFluxSystem

variable {B E K : Type*} [AddCommGroup B] {𝓗 : HopData (E →₀ B) K} {φ : B → ℝ} {c : ℝ}
  {w : K → E →₀ B} (h : IsFinsuppFluxSystem 𝓗 φ c w)

include h

/-- The norm of a term is at most `2 |c|`. -/
theorem norm_hop_le (k : K) : ‖hop 𝓗 k‖ ≤ 2 * |c| := by
  set 𝓗' : HopData (E →₀ B) K := { 𝓗 with
    bound := fun _ ↦ |c|
    norm_coeff_le := fun k x ↦ by
      rw [h.coeff, Complex.norm_real, Real.norm_eq_abs, abs_neg] } with h𝓗'
  have h1 : hop 𝓗 k = hop 𝓗' k := ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ by
    rw [FluxTail.hop_apply, FluxTail.hop_apply]
  rw [h1]
  exact (FluxTail.norm_hop_le 𝓗' k).trans (le_of_eq (congrArg _ (abs_abs c)))

theorem abs_re_inner_hop_le (hc : 0 ≤ c) (k : K) (ψ : ℓ²(E →₀ B, ℂ)) :
    |(inner ℂ ψ (hop 𝓗 k ψ)).re| ≤ 2 * c * ‖ψ‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have h1 := (hop 𝓗 k).le_of_opNorm_le (h.norm_hop_le k) ψ
  rw [abs_of_nonneg hc] at h1
  nlinarith [norm_nonneg ψ, mul_le_mul_of_nonneg_left h1 (norm_nonneg ψ)]

/-! ### Subadditivity -/

/-- **The energies are subadditive up to the terms between the parts.** Let the terms in the
disjoint subsets `F₁` and `F₂` of `F` act on the links of the disjoint sets `Y₁` and `Y₂`. Then
`E(F) ≤ E(F₁) + E(F₂) + 2c |F \ (F₁ ∪ F₂)|`: the product of two trial states is a trial state. -/
theorem groundEnergy_le_add [DecidableEq E] [DecidableEq K] (hc : 0 ≤ c) (hφ : ∀ b, 0 ≤ φ b)
    (hφ0 : φ 0 = 0) {F F₁ F₂ : Finset K} {Y Y₁ Y₂ : Finset E} (hY : ∀ k ∈ F, (w k).support ⊆ Y)
    (hY₁ : ∀ k ∈ F₁, (w k).support ⊆ Y₁) (hY₂ : ∀ k ∈ F₂, (w k).support ⊆ Y₂)
    (hF₁ : F₁ ⊆ F) (hF₂ : F₂ ⊆ F) (hF : Disjoint F₁ F₂) (hd : Disjoint Y₁ Y₂) :
    (volumeSystem φ c w F Y).groundEnergy Set.univ ≤
      (volumeSystem φ c w F₁ Y₁).groundEnergy Set.univ +
        (volumeSystem φ c w F₂ Y₂).groundEnergy Set.univ + 2 * c * (F \ (F₁ ∪ F₂)).card := by
  set ε := (volumeSystem φ c w F Y).groundEnergy Set.univ with hε
  set r : ℝ := 2 * c * (F \ (F₁ ∪ F₂)).card with hr
  have hs := isFluxSystem_volumeSystem φ c w F Y
  have hs₁ := isFluxSystem_volumeSystem φ c w F₁ Y₁
  have hs₂ := isFluxSystem_volumeSystem φ c w F₂ Y₂
  -- pairs of configurations on the two sets of links
  set J : (Y₁ → B) × (Y₂ → B) → E →₀ B := fun p ↦ extendLinks Y₁ p.1 + extendLinks Y₂ p.2 with hJd
  have hJ₁ : ∀ p (e : Y₁), J p e = p.1 e := fun p e ↦ by
    rw [hJd, Finsupp.add_apply, extendLinks_coe,
      extendLinks_of_notMem _ (disjoint_left.1 hd e.2), add_zero]
  have hJ₂ : ∀ p (e : Y₂), J p e = p.2 e := fun p e ↦ by
    rw [hJd, Finsupp.add_apply, extendLinks_coe,
      extendLinks_of_notMem _ (disjoint_right.1 hd e.2), zero_add]
  have hJ : Function.Injective J := fun p p' hp ↦ Prod.ext
    (funext fun e ↦ by rw [← hJ₁, hp, hJ₁]) (funext fun e ↦ by rw [← hJ₂, hp, hJ₂])
  have hdiag : ∀ p, 𝓗.diag (J p) = ∑ e, φ (p.1 e) + ∑ e, φ (p.2 e) := fun p ↦ by
    rw [h.diag, hJd, Finsupp.sum_add_index_of_disjoint, sum_extendLinks _ fun _ ↦ hφ0,
      sum_extendLinks _ fun _ ↦ hφ0]
    exact hd.mono (mem_range_extendLinks.1 ⟨_, rfl⟩) (mem_range_extendLinks.1 ⟨_, rfl⟩)
  have hw₁ : ∀ k ∈ F₁, ∀ p, J p + w k = J (p.1 + fun e : Y₁ ↦ w k e, p.2) := fun k hk p ↦ by
    simp only [hJd]
    rw [map_add, extendLinks_restrict (hY₁ k hk), add_right_comm]
  have hw₂ : ∀ k ∈ F₂, ∀ p, J p + w k = J (p.1, p.2 + fun e : Y₂ ↦ w k e) := fun k hk p ↦ by
    simp only [hJd]
    rw [map_add, extendLinks_restrict (hY₂ k hk), add_assoc]
  -- the energy of a product
  have key : ∀ y₁ ∈ trialStates (Set.univ : Set (Y₁ → B)),
      ∀ y₂ ∈ trialStates (Set.univ : Set (Y₂ → B)), ε * (‖y₁‖ ^ 2 * ‖y₂‖ ^ 2) ≤
        energy (volumeSystem φ c w F₁ Y₁).diag (hoppingPart (volumeSystem φ c w F₁ Y₁)) y₁ *
            ‖y₂‖ ^ 2 +
          ‖y₁‖ ^ 2 * energy (volumeSystem φ c w F₂ Y₂).diag
            (hoppingPart (volumeSystem φ c w F₂ Y₂)) y₂ + r * (‖y₁‖ ^ 2 * ‖y₂‖ ^ 2) := by
    intro y₁ hy₁ y₂ hy₂
    have hfin : (Function.support fun p : (Y₁ → B) × (Y₂ → B) ↦ y₁ p.1 * y₂ p.2).Finite :=
      (hy₁.1.prod hy₂.1).subset fun p hp ↦
        ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩
    set y : ℓ²((Y₁ → B) × (Y₂ → B), ℂ) := ⟨fun p ↦ y₁ p.1 * y₂ p.2, memℓp_two_iff.2
      (summable_of_hasFiniteSupport (hfin.subset fun p hp h0 ↦ hp (by simp [h0])))⟩ with hyd
    have hya : ∀ p, y p = y₁ p.1 * y₂ p.2 := fun _ ↦ rfl
    set Ψ := extendZero hJ y with hΨ
    have hΨa : ∀ p, Ψ (J p) = y₁ p.1 * y₂ p.2 := extendZero_apply hJ y
    have hΨt : Ψ ∈ trialStates (Set.univ : Set (E →₀ B)) := by
      refine ⟨(hfin.image J).subset fun x hx ↦ ?_, Set.subset_univ _⟩
      by_cases hx' : x ∈ Set.range J
      · obtain ⟨p, rfl⟩ := hx'
        exact ⟨p, by rwa [Function.mem_support, hΨa] at hx, rfl⟩
      · exact absurd (extendZero_of_notMem hJ y hx') hx
    -- sums of products
    have hprod : ∀ {M : Type} [NormedCommRing M] [CompleteSpace M] (a : (Y₁ → B) → M)
        (b : (Y₂ → B) → M), (∀ l, y₁ l = 0 → a l = 0) → (∀ l, y₂ l = 0 → b l = 0) →
          ∑' p : (Y₁ → B) × (Y₂ → B), a p.1 * b p.2 = (∑' l, a l) * ∑' l, b l := by
      intro M _ _ a b ha hb
      have ha' : (Function.support a).Finite := hy₁.1.subset fun l hl h0 ↦ hl (ha l h0)
      have hb' : (Function.support b).Finite := hy₂.1.subset fun l hl h0 ↦ hl (hb l h0)
      exact ((summable_of_hasFiniteSupport ha').tsum_mul_tsum (summable_of_hasFiniteSupport hb')
        (summable_of_hasFiniteSupport ((ha'.prod hb').subset fun p hp ↦
          ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩))).symm
    have hN : ‖Ψ‖ ^ 2 = ‖y₁‖ ^ 2 * ‖y₂‖ ^ 2 := by
      rw [hΨ, norm_extendZero, ← tsum_norm_sq, ← tsum_norm_sq y₁, ← tsum_norm_sq y₂,
        ← hprod _ _ (fun l hl ↦ by simp [hl]) fun l hl ↦ by simp [hl]]
      exact tsum_congr fun p ↦ by rw [hya, norm_mul, mul_pow]
    have hD : ∑' x, 𝓗.diag x * ‖Ψ x‖ ^ 2 =
        (∑' l, (∑ e, φ (l e)) * ‖y₁ l‖ ^ 2) * ‖y₂‖ ^ 2 +
          ‖y₁‖ ^ 2 * ∑' l, (∑ e, φ (l e)) * ‖y₂ l‖ ^ 2 := by
      rw [hΨ, tsum_mul_norm_extendZero_sq, ← tsum_norm_sq y₁, ← tsum_norm_sq y₂,
        ← hprod _ _ (fun l hl ↦ by simp [hl]) fun l hl ↦ by simp [hl],
        ← hprod _ _ (fun l hl ↦ by simp [hl]) fun l hl ↦ by simp [hl], ← Summable.tsum_add]
      · refine tsum_congr fun p ↦ ?_
        rw [hdiag, hya, norm_mul, mul_pow]
        ring
      all_goals exact summable_of_hasFiniteSupport ((hy₁.1.prod hy₂.1).subset fun p hp ↦
        ⟨fun h0 ↦ hp (by simp [h0]), fun h0 ↦ hp (by simp [h0])⟩)
    have hT : ∀ v : E →₀ B, ∑' x, conj (Ψ x) * Ψ (x + v) = ∑' p, conj (Ψ (J p)) * Ψ (J p + v) := by
      intro v
      refine (hJ.tsum_eq (f := fun x ↦ conj (Ψ x) * Ψ (x + v)) fun x hx ↦ ?_).symm
      by_contra h0
      exact hx (by simp [hΨ, extendZero_of_notMem hJ y h0])
    have hT₁ : ∀ k ∈ F₁, ∑' x, conj (Ψ x) * Ψ (x + w k) =
        (∑' l, conj (y₁ l) * y₁ (l + fun e : Y₁ ↦ w k e)) * (‖y₂‖ ^ 2 : ℝ) := by
      intro k hk
      rw [hT, ← tsum_norm_sq y₂, Complex.ofReal_tsum,
        ← hprod _ _ (fun l hl ↦ by simp [hl]) fun l hl ↦ by simp [hl]]
      refine tsum_congr fun p ↦ ?_
      rw [hw₁ k hk, hΨa, hΨa, Complex.ofReal_pow, ← Complex.conj_mul', map_mul]
      ring
    have hT₂ : ∀ k ∈ F₂, ∑' x, conj (Ψ x) * Ψ (x + w k) =
        (‖y₁‖ ^ 2 : ℝ) * ∑' l, conj (y₂ l) * y₂ (l + fun e : Y₂ ↦ w k e) := by
      intro k hk
      rw [hT, ← tsum_norm_sq y₁, Complex.ofReal_tsum,
        ← hprod _ _ (fun l hl ↦ by simp [hl]) fun l hl ↦ by simp [hl]]
      refine tsum_congr fun p ↦ ?_
      rw [hw₂ k hk, hΨa, hΨa, Complex.ofReal_pow, ← Complex.conj_mul', map_mul]
      ring
    -- the terms of the three parts
    have h1 := h.groundEnergy_mul_norm_sq_le hs hY hφ hφ0 hΨt
    have h2 : (inner ℂ Ψ ((∑ k ∈ F, hop 𝓗 k) Ψ)).re =
        ∑ k ∈ F₁, (inner ℂ Ψ (hop 𝓗 k Ψ)).re + ∑ k ∈ F₂, (inner ℂ Ψ (hop 𝓗 k Ψ)).re +
          ∑ k ∈ F \ (F₁ ∪ F₂), (inner ℂ Ψ (hop 𝓗 k Ψ)).re := by
      rw [_root_.sum_apply, inner_sum, Complex.re_sum, ← sum_union hF, add_comm,
        sum_sdiff (union_subset hF₁ hF₂)]
    have h3 : ∑ k ∈ F \ (F₁ ∪ F₂), (inner ℂ Ψ (hop 𝓗 k Ψ)).re ≤ r * ‖Ψ‖ ^ 2 := by
      refine (sum_le_card_nsmul _ _ (2 * c * ‖Ψ‖ ^ 2) fun k _ ↦
        (le_abs_self _).trans (h.abs_re_inner_hop_le hc k Ψ)).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, hr]
      ring
    have h4 : ∑ k ∈ F₁, (inner ℂ Ψ (hop 𝓗 k Ψ)).re = -(2 * c * ∑ k : F₁,
        (∑' l, conj (y₁ l) * y₁ (l + fun e : Y₁ ↦ w k e)).re) * ‖y₂‖ ^ 2 := by
      rw [← Finset.sum_coe_sort F₁, mul_sum, ← sum_neg_distrib, sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [h.re_inner_hop, hT₁ k k.2, Complex.re_mul_ofReal]
      ring
    have h5 : ∑ k ∈ F₂, (inner ℂ Ψ (hop 𝓗 k Ψ)).re = -(2 * c * ∑ k : F₂,
        (∑' l, conj (y₂ l) * y₂ (l + fun e : Y₂ ↦ w k e)).re) * ‖y₁‖ ^ 2 := by
      rw [← Finset.sum_coe_sort F₂, mul_sum, ← sum_neg_distrib, sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [h.re_inner_hop, hT₂ k k.2, Complex.re_ofReal_mul]
      ring
    rw [energy, hD, h2, h4, h5, hN] at h1
    rw [hN] at h3
    rw [hs₁.energy_eq, hs₂.energy_eq]
    linarith
  -- the infimum over the two factors
  suffices h1 : ε - (volumeSystem φ c w F₂ Y₂).groundEnergy Set.univ - r ≤
      (volumeSystem φ c w F₁ Y₁).groundEnergy Set.univ by linarith
  refine le_groundEnergy Set.univ_nonempty fun y₁ hy₁ ↦ ?_
  rcases eq_or_ne y₁ 0 with rfl | h0
  · simp [energy]
  have hn : 0 < ‖y₁‖ ^ 2 := by positivity
  set a := energy (volumeSystem φ c w F₁ Y₁).diag (hoppingPart (volumeSystem φ c w F₁ Y₁)) y₁
  have h2 : ε - a / ‖y₁‖ ^ 2 - r ≤ (volumeSystem φ c w F₂ Y₂).groundEnergy Set.univ := by
    refine le_groundEnergy Set.univ_nonempty fun y₂ hy₂ ↦ ?_
    refine le_of_mul_le_mul_left ?_ hn
    have h3 := key y₁ hy₁ y₂ hy₂
    have h4 : a / ‖y₁‖ ^ 2 * ‖y₁‖ ^ 2 = a := div_mul_cancel₀ _ hn.ne'
    calc ‖y₁‖ ^ 2 * ((ε - a / ‖y₁‖ ^ 2 - r) * ‖y₂‖ ^ 2) =
          ε * (‖y₁‖ ^ 2 * ‖y₂‖ ^ 2) - a / ‖y₁‖ ^ 2 * ‖y₁‖ ^ 2 * ‖y₂‖ ^ 2 -
            r * (‖y₁‖ ^ 2 * ‖y₂‖ ^ 2) := by ring
      _ ≤ _ := by
          rw [h4]
          linarith
  have h3 : (ε - (volumeSystem φ c w F₂ Y₂).groundEnergy Set.univ - r) ≤ a / ‖y₁‖ ^ 2 := by
    linarith
  exact (le_div_iff₀ hn).1 h3

/-! ### The energy of a part -/

omit h in
private theorem summable_link {ψ : ℓ²(E →₀ B, ℂ)} (hφ : ∀ b, 0 ≤ φ b) {Y : Finset E}
    (hs : Summable fun x : E →₀ B ↦ (∑ e ∈ Y, φ (x e)) * ‖ψ x‖ ^ 2) {e : E} (he : e ∈ Y) :
    Summable fun x : E →₀ B ↦ φ (x e) * ‖ψ x‖ ^ 2 :=
  hs.of_nonneg_of_le (fun _ ↦ mul_nonneg (hφ _) (sq_nonneg _)) fun x ↦
    mul_le_mul_of_nonneg_right (single_le_sum (f := fun e ↦ φ (x e)) (fun _ _ ↦ hφ _) he)
      (sq_nonneg _)

/-- **The least energy of a part is a lower bound of its energy** in every vector for which the
electric energy of the part is in `ℓ²`: with the terms `F₁` on the links in `Y₁`,
`E(F₁) ‖ψ‖² ≤ Σ_{e ∈ Y₁} ⟨φ(l_e)⟩ + Σ_{k ∈ F₁} ⟨ψ, h_k ψ⟩`. -/
theorem groundEnergy_le_sum_part (hφ : ∀ b, 0 ≤ φ b) {F₁ : Finset K} {Y₁ : Finset E}
    (hY₁ : ∀ k ∈ F₁, (w k).support ⊆ Y₁) {ψ : ℓ²(E →₀ B, ℂ)}
    (hψ : Memℓp (fun x : E →₀ B ↦ ((∑ e ∈ Y₁, φ (x e) : ℝ) : ℂ) * ψ x) 2) :
    (volumeSystem φ c w F₁ Y₁).groundEnergy Set.univ * ‖ψ‖ ^ 2 ≤
      ∑ e ∈ Y₁, ∑' x : E →₀ B, φ (x e) * ‖ψ x‖ ^ 2 +
        ∑ k ∈ F₁, (inner ℂ ψ (hop 𝓗 k ψ)).re := by
  -- the part of the Hamiltonian, on the infinite set of links
  set 𝓗' : HopData (E →₀ B) F₁ :=
    { diag := fun x ↦ ∑ e ∈ Y₁, φ (x e)
      perm := fun k ↦ 𝓗.perm k
      coeff := fun k ↦ 𝓗.coeff k
      bound := fun k ↦ 𝓗.bound k
      norm_coeff_le := fun k ↦ 𝓗.norm_coeff_le k } with h𝓗'
  have hd : ∀ x, 0 ≤ 𝓗'.diag x := fun x ↦ sum_nonneg fun _ _ ↦ hφ _
  have hT : hoppingPart 𝓗' = ∑ k ∈ F₁, hop 𝓗 k := Finset.sum_coe_sort F₁ fun k ↦ hop 𝓗 k
  have h1 : (volumeSystem φ c w F₁ Y₁).groundEnergy Set.univ ≤ 𝓗'.groundEnergy Set.univ := by
    refine le_groundEnergy Set.univ_nonempty fun y hy ↦ ?_
    have h2 := h.groundEnergy_mul_norm_sq_add_le (isFluxSystem_volumeSystem φ c w F₁ Y₁) hY₁ hφ hy
    have hs : ∀ G : (E →₀ B) → ℝ, Summable fun x ↦ G x * ‖y x‖ ^ 2 := fun G ↦
      summable_of_hasFiniteSupport (hy.1.subset fun x hx h ↦ hx (by simp [h]))
    simp only [sub_mul] at h2
    rw [(hs _).tsum_sub (hs _), energy] at h2
    rw [hT, energy]
    change _ ≤ ∑' x, (∑ e ∈ Y₁, φ (x e)) * ‖y x‖ ^ 2 + _
    linarith
  have h2 := 𝓗'.groundEnergy_mul_norm_sq_le hd hψ
  refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (h2.trans (le_of_eq ?_))
  have h3 : Summable fun x : E →₀ B ↦ (∑ e ∈ Y₁, φ (x e)) * ‖ψ x‖ ^ 2 :=
    (summable_diag_mul_norm_sq 𝓗' (lp.memℓp ψ) hψ (G := fun _ ↦ 1) (C := 1) (by simp)).congr
      fun x ↦ by rw [Complex.ofReal_one, one_mul]
  rw [energy, hT, _root_.sum_apply, inner_sum, Complex.re_sum,
    ← Summable.tsum_finsetSum fun e he ↦ summable_link hφ h3 he]
  exact congrArg (· + _) (tsum_congr fun x ↦ sum_mul _ _ _)

variable {𝔄 : ManyBody.LocalNet ℂ E (ℓ²(E →₀ B, ℂ) →L[ℂ] ℓ²(E →₀ B, ℂ))} {S : K → Finset E}
  {Φ : 𝔄.Interaction S} (hΦ : ∀ k, Φ.term k = hop 𝓗 k) (hφ : ∀ b, b ≠ 0 → 0 < φ b)
  (hφ0 : φ 0 = 0) {F : Finset K} {ψ : ℓ²(E →₀ B, ℂ)} (hψ : IsVolumeGroundState Φ 𝓗.diag F ψ)

omit h in
private theorem nonneg_of_pos (hφ : ∀ b, b ≠ 0 → 0 < φ b) (hφ0 : φ 0 = 0) (b : B) : 0 ≤ φ b := by
  by_cases hb : b = 0
  · rw [hb, hφ0]
  · exact (hφ b hb).le

include hΦ hφ hφ0 hψ

omit hΦ in
/-- The electric energy of a part is in `ℓ²` in a ground state of a finite volume. -/
theorem memℓp_sum_mul (Y₁ : Finset E) :
    Memℓp (fun x : E →₀ B ↦ ((∑ e ∈ Y₁, φ (x e) : ℝ) : ℂ) * ψ x) 2 := by
  obtain ⟨ε, hε, -⟩ := hψ.exists_energy
  have h1 : Memℓp (fun x ↦ (𝓗.diag x : ℂ) * ψ x) 2 := by
    have h2 := lp.memℓp ((ε : ℂ) • ψ - Φ.hamiltonianOn F ψ)
    rwa [show ⇑((ε : ℂ) • ψ - Φ.hamiltonianOn F ψ) = fun x ↦ (𝓗.diag x : ℂ) * ψ x from
      funext fun x ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← hε x,
          add_sub_cancel_right]] at h2
  refine memℓp_two_iff.2 ((memℓp_two_iff.1 h1).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun x ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h2 := nonneg_of_pos hφ hφ0
  have h3 : 0 ≤ ∑ e ∈ Y₁, φ (x e) := sum_nonneg fun _ _ ↦ h2 _
  have h4 := h.sum_le_diag (Y := Y₁) h2 hφ0 x
  gcongr

/-- A ground state of a finite volume vanishes on the configurations with a flux outside the links
of the volume. -/
theorem support_subset_of_ne_zero {Y : Finset E} (hY : ∀ k ∈ F, (w k).support ⊆ Y) {x : E →₀ B}
    (hx : ψ x ≠ 0) : x.support ⊆ Y := by
  classical
  obtain ⟨ψ₀, rfl, -, -⟩ :=
    h.exists_eq_extendZero (isFluxSystem_volumeSystem φ c w F Y) hY hΦ hφ hφ0 hψ
  by_contra h1
  exact hx (extendZero_of_notMem _ _ fun h2 ↦ h1 (mem_range_extendLinks.1 h2))

/-- **The energy of a finite volume** is the least energy of the finite system. -/
theorem energy_eq_groundEnergy {Y : Finset E} (hY : ∀ k ∈ F, (w k).support ⊆ Y) :
    energy 𝓗.diag (Φ.hamiltonianOn F) ψ = (volumeSystem φ c w F Y).groundEnergy Set.univ := by
  classical
  have hr := isFluxSystem_volumeSystem φ c w F Y
  obtain ⟨ψ₀, rfl, h2, h3⟩ := h.exists_eq_extendZero hr hY hΦ hφ hφ0 hψ
  have h4 : Φ.hamiltonianOn F = ∑ k ∈ F, hop 𝓗 k := Finset.sum_congr rfl fun k _ ↦ hΦ k
  rw [h4, h.energy_extendZero hr hY hφ0, energy_of_act_eq _ h3, h2, one_pow, mul_one]

/-- **The energy of a finite volume** is the sum of the mean values of the electric energies of its
links and of its terms. -/
theorem energy_eq_sum {Y : Finset E} (hY : ∀ k ∈ F, (w k).support ⊆ Y) :
    energy 𝓗.diag (Φ.hamiltonianOn F) ψ =
      ∑ e ∈ Y, ∑' x : E →₀ B, φ (x e) * ‖ψ x‖ ^ 2 +
        ∑ k ∈ F, (inner ℂ ψ (Φ.term k ψ)).re := by
  have h2 := nonneg_of_pos hφ hφ0
  have h1 : ∀ x : E →₀ B, 𝓗.diag x * ‖ψ x‖ ^ 2 = (∑ e ∈ Y, φ (x e)) * ‖ψ x‖ ^ 2 := fun x ↦ by
    by_cases hx : ψ x = 0
    · simp [hx]
    · rw [h.diag, Finsupp.sum_of_support_subset _
        (h.support_subset_of_ne_zero hΦ hφ hφ0 hψ hY hx) _ fun _ _ ↦ hφ0]
  obtain ⟨ε, hε, -⟩ := hψ.exists_energy
  have h3 := (summable_diag_of_apply_eq hε).congr h1
  rw [energy, ManyBody.LocalNet.Interaction.hamiltonianOn, _root_.sum_apply, inner_sum,
    Complex.re_sum, tsum_congr h1, ← Summable.tsum_finsetSum fun e he ↦ summable_link h2 h3 he]
  exact congrArg (· + _) (tsum_congr fun x ↦ sum_mul _ _ _)

/-- **The energy of a part of the ground state of a large volume.** Let `F₁ ⊆ F` be a set of terms
on the links in `Y₁`, and let `D` contain the other terms of `F` that act on a link in `Y₁`. In a
normalized ground state `ψ` of `H_F`
`Σ_{e ∈ Y₁} ⟨φ(l_e)⟩ + Σ_{k ∈ F₁} ⟨ψ, h_k ψ⟩ ≤ E(F₁) + 4c |D|`: the part has the least energy that
it can have, up to a term for its boundary. The bound does not depend on `F`, and there is no
hypothesis on a gap. -/
theorem sum_part_le (hc : 0 ≤ c) {F₁ D : Finset K} {Y₁ : Finset E} (hF₁ : F₁ ⊆ F)
    (hY₁ : ∀ k ∈ F₁, (w k).support ⊆ Y₁)
    (hD : ∀ k ∈ F, k ∉ F₁ → ¬Disjoint (w k).support Y₁ → k ∈ D) :
    ∑ e ∈ Y₁, ∑' x : E →₀ B, φ (x e) * ‖ψ x‖ ^ 2 + ∑ k ∈ F₁, (inner ℂ ψ (Φ.term k ψ)).re ≤
      (volumeSystem φ c w F₁ Y₁).groundEnergy Set.univ + 4 * c * D.card := by
  classical
  have h2 := nonneg_of_pos hφ hφ0
  set Y : Finset E := Y₁ ∪ F.biUnion fun k ↦ (w k).support with hYd
  have hY : ∀ k ∈ F, (w k).support ⊆ Y := fun k hk ↦
    (subset_biUnion_of_mem (fun k ↦ (w k).support) hk).trans subset_union_right
  set F₂ := F.filter fun k ↦ k ∉ F₁ ∧ Disjoint (w k).support Y₁ with hF₂
  have hY₂ : ∀ k ∈ F₂, (w k).support ⊆ Y \ Y₁ := fun k hk ↦ by
    obtain ⟨h3, -, h4⟩ := mem_filter.1 hk
    exact subset_sdiff.2 ⟨hY k h3, h4⟩
  have hF₂F : F₂ ⊆ F := filter_subset _ _
  have hdis : Disjoint F₁ F₂ := disjoint_left.2 fun k h3 h4 ↦ (mem_filter.1 h4).2.1 h3
  have hD' : F \ (F₁ ∪ F₂) ⊆ D := fun k hk ↦ by
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hk
    refine hD k h3 (fun h5 ↦ h4 (mem_union_left _ h5)) fun h5 ↦ h4 (mem_union_right _ ?_)
    exact mem_filter.2 ⟨h3, fun h6 ↦ h4 (mem_union_left _ h6), h5⟩
  have hDc : ((F \ (F₁ ∪ F₂)).card : ℝ) ≤ D.card := by exact_mod_cast card_le_card hD'
  -- the energies of the whole and of the part outside
  have h3 := h.groundEnergy_le_add hc h2 hφ0 hY hY₁ hY₂ hF₁ hF₂F hdis disjoint_sdiff
  rw [← h.energy_eq_groundEnergy hΦ hφ hφ0 hψ hY, h.energy_eq_sum hΦ hφ hφ0 hψ hY] at h3
  have h4 := h.groundEnergy_le_sum_part h2 hY₂ (h.memℓp_sum_mul hφ hφ0 hψ (Y \ Y₁))
  rw [hψ.norm_eq_one, one_pow, mul_one] at h4
  have h5 : ∑ k ∈ F, (inner ℂ ψ (Φ.term k ψ)).re = ∑ k ∈ F₁, (inner ℂ ψ (Φ.term k ψ)).re +
      ∑ k ∈ F₂, (inner ℂ ψ (Φ.term k ψ)).re +
        ∑ k ∈ F \ (F₁ ∪ F₂), (inner ℂ ψ (Φ.term k ψ)).re := by
    rw [← sum_union hdis, add_comm, sum_sdiff (union_subset hF₁ hF₂F)]
  have h6 : -(2 * c * (F \ (F₁ ∪ F₂)).card) ≤
      ∑ k ∈ F \ (F₁ ∪ F₂), (inner ℂ ψ (Φ.term k ψ)).re := by
    refine le_trans (le_of_eq ?_) (card_nsmul_le_sum _ _ (-(2 * c)) fun k _ ↦ ?_)
    · rw [nsmul_eq_mul]
      ring
    · have h7 := h.abs_re_inner_hop_le hc k ψ
      rw [hψ.norm_eq_one, one_pow, mul_one] at h7
      rw [hΦ]
      exact (abs_le.1 h7).1
  have h7 : ∑ e ∈ Y, ∑' x : E →₀ B, φ (x e) * ‖ψ x‖ ^ 2 =
      ∑ e ∈ Y₁, ∑' x : E →₀ B, φ (x e) * ‖ψ x‖ ^ 2 +
        ∑ e ∈ Y \ Y₁, ∑' x : E →₀ B, φ (x e) * ‖ψ x‖ ^ 2 := by
    rw [add_comm, sum_sdiff subset_union_left]
  have h8 : ∑ k ∈ F₂, (inner ℂ ψ (hop 𝓗 k ψ)).re = ∑ k ∈ F₂, (inner ℂ ψ (Φ.term k ψ)).re :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hΦ]
  rw [h5, h7] at h3
  rw [h8] at h4
  nlinarith

end IsFinsuppFluxSystem

end FluxTail

end LGT
