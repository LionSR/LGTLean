/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianOrderEnds
import LGTLean.Examples.AbelianPlane.CharacterShifts
import LGTLean.Examples.AbelianPlane.Gap
import LGTLean.Examples.AbelianPlane.PlaneSpins
import LGTLean.Net.GappedLimitState

/-!
# The infinite plane, for every finite abelian gauge group: one gapped state

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v)`, `a, b, J > 0`, for a finite abelian group
`G` with `q` elements, on all states of the links; the last term gives an energy to the charges. Let
`a_c` be the critical coupling of `LGTLean/Examples/AbelianTopologicalOrder.lean`, up to which the
random clusters of the dual Potts model decay exponentially.

For `0 < a < a_c` the `L × L` torus has `q²` lowest levels, one in each sector of the electric flux,
with exponentially close energies and a gap. We prove (`LGT.AbelianPotts.exists_planeState`) that

* the expectations of every quasi-local operator in all `q²` levels converge, as `L → ∞`, to those
  of **one state `ω`** of the C*-algebra of the quasi-local operators on the links of the infinite
  plane, and the matrix elements between different levels converge to zero;
* `ω` is a ground state of the dynamics of the infinite plane, and in its Hilbert space **the
  Hamiltonian has `0` as a simple eigenvalue and no spectrum in `(0, Δ)`**, `Δ > 0`.

The proof gives for `Δ` the smaller of `J` and a number `Δ₀ > 0` that depends on `a`, `b` and `G`
only. The operators need not be gauge invariant.

*Proof.* The gap on all states of the torus is `LGT.AbelianPotts.gap_chargedHamiltonian`. The local
operators are combinations of products of characters and translations
(`LGT.AbelianPotts.region_le_span_characterShift`). In the dual Potts model their means are zero, or
means of local operators (`LGT.AbelianPotts.dot_linkShift_self`), which converge
(`LGT.AbelianPotts.exists_tendsto_mean`). The general theorem is
`ManyBody.ConvergesLocally.exists_gapped_limitState`.

**Limits.** The tori are those with a side `L > L₀`. The convergence has no rate here, although the
proof gives exponential bounds for each operator. The theorem does not say that `ω` is the only
ground state of the dynamics of the plane; others are expected, with a single charge or a single
flux that no local operator creates. That `ω` is pure is not proved here. Nothing is said
here for `a ≥ a_c`, see `LGTLean/Examples/AbelianPlane/ConfinedState.lean` for groups of large
order, and `a_c` is defined by the decay of the clusters.
-/

open Finset Filter ManyBody
open scoped ComplexOrder InnerProductSpace Topology lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement GroupPlane TwistedPotts

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### Local operators on the states of the torus -/

/-- The operators act on the states of the torus as those of the torus. -/
theorem characterShift_onPlane {S : Finset 𝔼} (hS : S ⊆ Z2.torusWindow L) {χ : 𝔼 → Dual G}
    {u : 𝔼 → G} (hχ : ∀ e ∉ S, χ e = 1) (hu : ∀ e ∉ S, u e = 1) (f : (TorusLink L L → G) → ℂ) :
    characterShift S χ u (onPlane f) =
      onPlane (linkShift (fun e ↦ χ (planeLink L e)) (fun e ↦ u (planeLink L e)) f) := by
  rw [← univ_map_planeLink] at hS
  obtain ⟨R, -, rfl⟩ := subset_map_iff.1 hS
  have h1 : u = placeValues (planeLink L) fun e ↦ u (planeLink L e) := by
    funext x
    by_cases hx : ∃ e, planeLink L e = x
    · obtain ⟨e, rfl⟩ := hx
      rw [placeValues_apply]
    · push Not at hx
      rw [placeValues_of_notMem _ _ hx, hu]
      intro h
      obtain ⟨e, -, he⟩ := mem_map.1 h
      exact hx e he
  conv_lhs => rw [h1]
  rw [characterShift, onPlane, diagShift_finiteL2 _ (norm_prod_chr_le _ χ), onPlane]
  congr 1
  funext g
  rw [linkShift, prod_map]
  congr 1
  simp only [placeValues_apply]
  refine prod_subset (subset_univ R) fun e _ he ↦ ?_
  rw [hχ _ (by rwa [Finset.mem_map']), one_chr]

/-- The function of the spins that belongs to a translation of the links. -/
def spinPhase (S : Finset 𝔼) (u : 𝔼 → G) (σ : (Fin 2 → ℤ) → Dual G) : ℂ :=
  ∏ e ∈ S, chr (planeRatio σ e) (u e)

theorem phase_eq_spinPhase {S : Finset 𝔼} (hS : S ⊆ Z2.torusWindow L)
    (hbulk : ∀ e : TorusLink L L, planeLink L e ∈ S → IsBulkLink e) {u : 𝔼 → G}
    (hu : ∀ e ∉ S, u e = 1) (γ : Dual G × Dual G) (s : ZMod L × ZMod L → Dual G) :
    phase γ s (fun e ↦ u (planeLink L e)) = spinPhase S u (planeSpins s) := by
  rw [← univ_map_planeLink] at hS
  obtain ⟨R, -, rfl⟩ := subset_map_iff.1 hS
  rw [phase_eq, spinPhase, prod_map]
  symm
  refine (prod_congr rfl fun e he ↦ ?_).trans (prod_subset (subset_univ R) fun e _ he ↦ ?_)
  · rw [planeRatio_planeSpins]
    exact congrArg (fun k ↦ chr k _)
      (linkChar_of_isBulkLink (hbulk e (mem_map_of_mem _ he)) γ s).symm
  · rw [hu _ (by rwa [Finset.mem_map']), chr_one]

/-! ### The normalized levels -/

/-- **The level of the gauge theory** in the flux sector `γ`, normalized. -/
def level (γ : Dual G × Dual G) (φ : (ZMod L × ZMod L → Dual G) → ℝ) :
    (TorusLink L L → G) → ℂ :=
  (((√((Fintype.card G : ℝ) ^ (Fintype.card (TorusLink L L) + 1)))⁻¹ : ℝ) : ℂ) •
    dualMap γ fun s ↦ (φ s : ℂ)

theorem linkShift_smul (χ : TorusLink L L → Dual G) (u : TorusLink L L → G) (z : ℂ)
    (f : (TorusLink L L → G) → ℂ) : linkShift χ u (z • f) = z • linkShift χ u f := by
  funext g
  simp only [linkShift, Pi.smul_apply, smul_eq_mul]
  ring

theorem dot_smul_smul (r : ℝ) (f f' : (TorusLink L L → G) → ℂ) :
    dot ((r : ℂ) • f) ((r : ℂ) • f') = ((r ^ 2 : ℝ) : ℂ) * dot f f' := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_sum]
  refine sum_congr rfl fun g _ ↦ ?_
  push_cast
  ring

theorem level_factor : (((√((Fintype.card G : ℝ) ^ (Fintype.card (TorusLink L L) + 1)))⁻¹ ^ 2 : ℝ) :
    ℂ) * (Fintype.card G : ℂ) ^ (Fintype.card (TorusLink L L) + 1) = 1 := by
  have h1 : (0 : ℝ) < (Fintype.card G : ℝ) ^ (Fintype.card (TorusLink L L) + 1) :=
    pow_pos (Nat.cast_pos.2 Fintype.card_pos) _
  rw [inv_pow, Real.sq_sqrt h1.le]
  push_cast
  exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero))

/-- **The levels of the dual models**, one for each twist: `φ_γ` is a normalized invariant
eigenvector with an energy within `ε` of `E`, and no other eigenvector has an energy below
`E + Δ`. -/
structure IsLevels (a b E Δ ε : ℝ) (e : Dual G × Dual G → ℝ)
    (φ : Dual G × Dual G → (ZMod L × ZMod L → Dual G) → ℝ) : Prop where
  /-- The functions are invariant under the global group. -/
  invariant γ : (fun s ↦ (φ γ s : ℂ)) ∈ invariant (Dual G) L L
  /-- The functions are normalized. -/
  norm γ : ∑ s, φ γ s ^ 2 = 1
  /-- The energies are close. -/
  energy γ : |e γ - E| ≤ ε
  /-- The functions are eigenvectors. -/
  eigen γ : hamiltonian γ a b (fun s ↦ (φ γ s : ℂ)) = (e γ : ℂ) • fun s ↦ (φ γ s : ℂ)
  /-- The other energies. -/
  gap γ : ∀ (φ' : (ZMod L × ZMod L → Dual G) → ℂ) (z : ℂ), φ' ≠ 0 →
    hamiltonian γ a b φ' = z • φ' → z.re < E + Δ → ∃ k : ℂ, φ' = k • fun s ↦ (φ γ s : ℂ)

/-- Levels for a multiple of the Hamiltonian. -/
theorem IsLevels.of_mul {a b E Δ ε r : ℝ} (hr : 0 < r) {e : Dual G × Dual G → ℝ}
    {φ : Dual G × Dual G → (ZMod L × ZMod L → Dual G) → ℝ}
    (h : IsLevels (r * a) (r * b) E Δ ε e φ) :
    IsLevels a b (E / r) (Δ / r) (ε / r) (fun γ ↦ e γ / r) φ := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hH : ∀ (γ : Dual G × Dual G) (f : (ZMod L × ZMod L → Dual G) → ℂ),
      hamiltonian γ ((r * a : ℝ) : ℂ) ((r * b : ℝ) : ℂ) f = (r : ℂ) • hamiltonian γ a b f :=
    fun γ f ↦ by
      simp only [hamiltonian, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
        Complex.ofReal_mul]
  refine ⟨h.invariant, h.norm, fun γ ↦ ?_, fun γ ↦ ?_, fun γ φ' z h0 hz hlt ↦ ?_⟩
  · rw [← sub_div, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (h.energy γ) hr.le
  · have h1 := h.eigen γ
    rw [hH] at h1
    have h2 := congrArg ((r : ℂ)⁻¹ • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ hr', one_smul] at h2
    rw [h2]
    congr 1
    push_cast
    field_simp
  · refine h.gap γ φ' (r * z) h0 (by rw [hH, hz, smul_smul]) ?_
    rw [Complex.re_ofReal_mul]
    rw [← add_div, lt_div_iff₀ hr] at hlt
    linarith

namespace IsLevels

variable {a b E Δ ε : ℝ} {e : Dual G × Dual G → ℝ}
  {φ : Dual G × Dual G → (ZMod L × ZMod L → Dual G) → ℝ} (h : IsLevels a b E Δ ε e φ)

include h

theorem level_mem (γ : Dual G × Dual G) : level γ (φ γ) ∈ fluxSector L L γ :=
  Submodule.smul_mem _ _ (dualMap_mem_fluxSector γ _)

theorem gaugeHamiltonian_level (γ : Dual G × Dual G) :
    gaugeHamiltonian a b (level γ (φ γ)) = (e γ : ℂ) • level γ (φ γ) := by
  rw [← gaugeHamiltonianLinear_apply, level, map_smul, gaugeHamiltonianLinear_apply,
    gaugeHamiltonian_dualMap, h.eigen γ, map_smul, smul_comm]

theorem dot_level (γ γ' : Dual G × Dual G) :
    dot (level γ (φ γ)) (level γ' (φ γ')) = open Classical in if γ = γ' then 1 else 0 := by
  classical
  by_cases hγ : γ = γ'
  · subst hγ
    have h1 : dot (fun s ↦ (φ γ s : ℂ)) (fun s ↦ (φ γ s : ℂ)) = 1 := by
      have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) (h.norm γ)
      push_cast at h2
      rw [← h2]
      exact sum_congr rfl fun s _ ↦ by simp only [Complex.conj_ofReal, sq]
    rw [ite_eq_left rfl, level, dot_smul_smul, dot_dualMap γ _ (h.invariant γ), h1, mul_one,
      level_factor]
  · rw [ite_eq_right hγ]
    exact dot_eq_zero_of_ne hγ (h.level_mem γ) (h.level_mem γ')

/-- The gauge-invariant eigenvectors below `E + Δ`. -/
theorem mem_span_level {f : (TorusLink L L → G) → ℂ} (hf : f ∈ gaugeInvariant G L L) {x : ℝ}
    (hx : gaugeHamiltonian a b f = (x : ℂ) • f) (hlt : x < E + Δ) :
    f ∈ Submodule.span ℂ (Set.range fun γ ↦ level γ (φ γ)) := by
  refine Submodule.span_le.2 ?_ (mem_span_dualMap h.gap hf hx (by rwa [Complex.ofReal_re]))
  rintro _ ⟨γ, rfl⟩
  have h1 : (√((Fintype.card G : ℝ) ^ (Fintype.card (TorusLink L L) + 1)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.2 (pow_pos (Nat.cast_pos.2 Fintype.card_pos) _))
  have h2 : dualMap γ (fun s ↦ (φ γ s : ℂ)) =
      (((√((Fintype.card G : ℝ) ^ (Fintype.card (TorusLink L L) + 1)))⁻¹ : ℝ) : ℂ)⁻¹ •
        level γ (φ γ) := by
    rw [level, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 h1), one_smul]
  change dualMap γ (fun s ↦ (φ γ s : ℂ)) ∈ _
  rw [h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)

/-- **The gap above the levels on all wave functions**, with an energy `J` of the charges. -/
theorem gap_level (ha : 0 ≤ a) (hb : 0 ≤ b) {J : ℝ} (hJ : 0 ≤ J) (hε : ε ≤ Δ)
    {f : (TorusLink L L → G) → ℂ} (hf : ∀ γ, dot (level γ (φ γ)) f = 0) (γ : Dual G × Dual G) :
    (e γ + (min Δ J - 2 * ε)) * ∑ g, ‖f g‖ ^ 2 ≤ (dot f (chargedHamiltonian a b J f)).re := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _))
    (gap_chargedHamiltonian (E := E - ε) (B := E + Δ) ha hb hJ (fun f hf hf0 x hx ↦ ?_)
      (fun γ ↦ ⟨(h.level_mem γ).1, h.gaugeHamiltonian_level γ⟩)
      (fun f hf x hx hlt ↦ h.mem_span_level hf hx hlt) hf)
  · have h1 := (abs_le.1 (h.energy γ)).2
    have h2 := (abs_nonneg _).trans (h.energy γ)
    refine le_min ?_ ?_
    · linarith [min_le_left Δ J]
    · linarith [min_le_right Δ J]
  · -- an energy of a gauge-invariant state is one of the levels, or above the gap
    by_contra hcon
    have h0 := (abs_nonneg _).trans (h.energy γ)
    have h1 := h.mem_span_level hf hx (by linarith [not_le.1 hcon])
    have h2 : ∀ γ, dot (level γ (φ γ)) f = 0 := fun γ ↦ by
      have h3 := dot_chargedHamiltonian a b 0 (level γ (φ γ)) f
      rw [chargedHamiltonian_of_mem_gaugeInvariant _ _ _ (h.level_mem γ).1,
        chargedHamiltonian_of_mem_gaugeInvariant _ _ _ hf, hx, h.gaugeHamiltonian_level γ,
        dot_smul_right] at h3
      have h4 : dot ((e γ : ℂ) • level γ (φ γ)) f = e γ * dot (level γ (φ γ)) f := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_sum,
          mul_assoc]
      rw [h4] at h3
      by_contra h5
      have h6 : e γ = x := Complex.ofReal_injective (mul_right_cancel₀ h5 h3)
      have h7 := (abs_le.1 (h.energy γ)).1
      exact hcon (by linarith)
    exact hf0 (dot_self_eq_zero (dot_eq_zero_of_mem_span h2 h1))

end IsLevels

/-! ### The matrix elements of the local operators -/

/-- **The matrix elements of the local operators between the levels converge**, to a multiple of
the identity. -/
theorem exists_tendsto_inner {a b : ℝ} (H : SpaceTime.HasLocalLimits 2 (Dual G) a b)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    {φ : ∀ n, Dual G × Dual G → (ZMod (L n) × ZMod (L n) → Dual G) → ℝ}
    (hinv : ∀ n γ, (fun s ↦ (φ n γ s : ℂ)) ∈ invariant (Dual G) (L n) (L n))
    (hφ : ∀ γ, TendsToGibbs a b fun n ↦ φ n γ) (S₀ : Finset 𝔼)
    {X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G} (hX : X ∈ (configNet 𝔼 G).region S₀) :
    ∃ z : ℂ, ∀ γ γ', Tendsto (fun n ↦ ⟪onPlane (level γ (φ n γ)),
      X (onPlane (level γ' (φ n γ')))⟫_ℂ) atTop
        (𝓝 (open Classical in if γ = γ' then z else 0)) := by
  classical
  have h1 := region_le_span_characterShift S₀ hX
  clear hX
  induction h1 using Submodule.span_induction with
  | zero => exact ⟨0, fun γ γ' ↦ by simp⟩
  | add T T' _ _ h h' =>
    obtain ⟨z, hz⟩ := h
    obtain ⟨z', hz'⟩ := h'
    refine ⟨z + z', fun k k' ↦ ?_⟩
    have h2 := (hz k k').add (hz' k k')
    simp only [← inner_add_right] at h2
    convert h2 using 2
    split_ifs <;> simp
  | smul r T _ h =>
    obtain ⟨z, hz⟩ := h
    refine ⟨r * z, fun k k' ↦ ?_⟩
    have h2 := (hz k k').const_mul r
    simp only [← inner_smul_right] at h2
    convert h2 using 2
    split_ifs <;> simp
  | mem T hT =>
    obtain ⟨χ, u, hχ, hu, rfl⟩ := hT
    set r := S₀.sup Z2.linkDistance with hr
    have hSr : ∀ e ∈ S₀, e.1.1.natAbs ≤ r ∧ e.1.2.natAbs ≤ r := fun e he ↦ by
      have h1 := Finset.le_sup (f := Z2.linkDistance) he
      rw [← hr, Z2.linkDistance] at h1
      omega
    have hχr : ∀ e : 𝔼, r < e.1.1.natAbs ∨ r < e.1.2.natAbs → χ e = 1 := fun e he ↦
      hχ e fun h ↦ by have := hSr e h; omega
    -- the matrix elements on a large torus
    have hlarge : ∀ᶠ n in atTop, 8 * r + 40 < L n := hL.eventually_gt_atTop _
    have hwin : ∀ n, 8 * r + 40 < L n → S₀ ⊆ Z2.torusWindow (L n) := fun n hn e he ↦ by
      obtain ⟨h1, h2⟩ := hSr e he
      exact Z2.mem_torusWindow (L n) (by omega) (by omega)
    have hbulk : ∀ n, 8 * r + 40 < L n → ∀ e : TorusLink (L n) (L n),
        planeLink (L n) e ∈ S₀ → IsBulkLink e := fun n hn e he ↦
      isBulkLink_of_near hn (hSr _ he).1 (hSr _ he).2
    have helem : ∀ n, 8 * r + 40 < L n → ∀ γ γ', ⟪onPlane (level γ (φ n γ)),
        characterShift S₀ χ u (onPlane (level γ' (φ n γ')))⟫_ℂ =
          (((√((Fintype.card G : ℝ) ^ (Fintype.card (TorusLink (L n) (L n)) + 1)))⁻¹ ^ 2 : ℝ) :
            ℂ) * dot (dualMap γ fun s ↦ (φ n γ s : ℂ))
              (linkShift (fun e ↦ χ (planeLink (L n) e)) (fun e ↦ u (planeLink (L n) e))
                (dualMap γ' fun s ↦ (φ n γ' s : ℂ))) := fun n hn γ γ' ↦ by
      rw [characterShift_onPlane (hwin n hn) hχ hu, inner_onPlane, level, level, linkShift_smul,
        dot_smul_smul]
    have hzero : ∀ n, 8 * r + 40 < L n → ∀ γ γ', (γ ≠ γ' ∨
        ¬∃ t : ZMod (L n) × ZMod (L n) → Dual G, ∀ e, ratio t e = χ (planeLink (L n) e)) →
          ⟪onPlane (level γ (φ n γ)),
            characterShift S₀ χ u (onPlane (level γ' (φ n γ')))⟫_ℂ = 0 := fun n hn γ γ' h ↦ by
      rw [helem n hn, dot_linkShift_eq_zero (R := univ.filter fun e ↦ planeLink (L n) e ∈ S₀)
        (fun e he ↦ hbulk n hn e (mem_filter.1 he).2)
        (fun e he ↦ hχ _ fun h ↦ he (mem_filter.2 ⟨mem_univ e, h⟩)) _ h, mul_zero]
    by_cases hσ : ∃ σ : (Fin 2 → ℤ) → Dual G, (∀ y : Fin 2 → ℤ,
        r < (y 0).natAbs ∨ r < (y 1).natAbs → σ y = 1) ∧ ∀ e, planeRatio σ e = χ e
    · obtain ⟨σ, hσ1, hσ2⟩ := hσ
      obtain ⟨z, hz⟩ := exists_tendsto_mean H (r := r + 1) (F₀ := spinPhase S₀ u)
        (t₀ := σ) (fun s ↦ by
          rw [spinPhase, norm_prod]
          exact (prod_eq_one fun e _ ↦ norm_chr _ _).le)
        (fun s s' h ↦ prod_congr rfl fun e he ↦ by
          obtain ⟨h1, h2⟩ := hSr e he
          have h3 : ∀ x y : ℤ, x.natAbs ≤ r + 1 → y.natAbs ≤ r + 1 → s ![x, y] = s' ![x, y] :=
            fun x y hx hy ↦ h _ (mem_square.2 ⟨hx, hy⟩)
          rw [planeRatio, planeRatio, h3 _ _ (by omega) (by omega), h3 _ _ (by omega) (by omega),
            h3 _ _ (by omega) (by omega)])
        (fun y hy ↦ hσ1 y (by rw [mem_square] at hy; omega))
      refine ⟨z, fun γ γ' ↦ ?_⟩
      by_cases hγ : γ = γ'
      · subst hγ
        rw [ite_eq_left rfl]
        refine (hz L hL (fun n ↦ φ n γ) (hφ γ)).congr' ?_
        filter_upwards [hlarge] with n hn
        rw [helem n hn, dot_linkShift_self (t := torusSpins (L n) σ) (fun e ↦ by
          rw [ratio_torusSpins hσ1 (by omega), hσ2]) _ γ (hinv n γ), ← mul_assoc, level_factor,
          one_mul]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [phase_eq_spinPhase (hwin n hn) (hbulk n hn) hu]
      · rw [ite_eq_right hγ]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlarge] with n hn
        exact (hzero n hn γ γ' (.inl hγ)).symm
    · refine ⟨0, fun γ γ' ↦ ?_⟩
      rw [ite_self]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlarge] with n hn
      exact (hzero n hn γ γ' (.inr fun ⟨t, ht⟩ ↦
        hσ (exists_planeRatio_eq hχr (by omega) ht))).symm

/-! ### The state of the plane -/

/-- The dynamics of the plane is that of a decaying potential. -/
theorem isDecayingPotential_plane (a b J : ℝ) : IsDecayingPotential (planePotential G a b J) :=
  (isFiniteRange_shiftPotential Z2.isNearShift_addRight a b J).isDecayingPotential

variable (G) in
/-- **The infinite plane**: one state with a gap to which the `|G|²` levels of the tori converge.
See the module docstring. -/
def HasPlaneState (a b J : ℝ) : Prop :=
  ∃ (Δ : ℝ) (L₀ : ℕ) (ψ : ∀ n : ℕ, Dual G × Dual G →
      (TorusLink (L₀ + n + 1) (L₀ + n + 1) → G) → ℂ)
    (e : ℕ → Dual G × Dual G → ℝ) (ω : quasiLocalStarAlgebra 𝔼 G →ₚ[ℂ] ℂ), 0 < Δ ∧
    (∀ n γ, ψ n γ ∈ fluxSector (L₀ + n + 1) (L₀ + n + 1) γ ∧ dot (ψ n γ) (ψ n γ) = 1 ∧
      gaugeHamiltonian a b (ψ n γ) = (e n γ : ℂ) • ψ n γ) ∧
    (∀ n, ∀ f ∈ gaugeInvariant G (L₀ + n + 1) (L₀ + n + 1), ∀ x : ℝ,
      gaugeHamiltonian a b f = (x : ℂ) • f → x < e n 1 + Δ →
        f ∈ Submodule.span ℂ (Set.range (ψ n))) ∧
    (∀ γ, Tendsto (fun n ↦ e n γ - e n 1) atTop (𝓝 0)) ∧
    (∀ (X : quasiLocalStarAlgebra 𝔼 G) (γ γ' : Dual G × Dual G),
      Tendsto (fun n ↦ ⟪onPlane (ψ n γ), X.val (onPlane (ψ n γ'))⟫_ℂ) atTop
        (𝓝 (open Classical in if γ = γ' then ω X else 0))) ∧
    IsGappedState (isDecayingPotential_plane a b J) ω Δ

/-- **The gapped state from a sequence of low levels.** The levels `ψ n k`, `k ∈ ν`, on the torus
with the side `L n` are orthonormal and gauge invariant, all states orthogonal to them have a mean
energy that is higher by at least `D' < D` for large `n`, and no local operator can tell them
apart. -/
theorem exists_isGappedState_of_gap {ν : Type*} [Fintype ν] [Nonempty ν]
    [DecidableEq ν] {a b J D : ℝ} (hD : 0 < D) {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop)
    {ψ : ∀ n, ν → (TorusLink (L n) (L n) → G) → ℂ} {e : ℕ → ν → ℝ}
    (hψ : ∀ n k, ψ n k ∈ gaugeInvariant G (L n) (L n))
    (hdot : ∀ n k k', dot (ψ n k) (ψ n k') = if k = k' then 1 else 0)
    (hψe : ∀ n k, gaugeHamiltonian a b (ψ n k) = (e n k : ℂ) • ψ n k)
    (hgap : ∀ D' < D, ∀ᶠ n in atTop, ∀ f : (TorusLink (L n) (L n) → G) → ℂ,
      (∀ k, dot (ψ n k) f = 0) → ∀ k,
        (e n k + D') * ∑ g, ‖f g‖ ^ 2 ≤ (dot f (chargedHamiltonian a b J f)).re)
    (hind : ∀ S₀, ∀ X ∈ (configNet 𝔼 G).region S₀, ∃ z : ℂ, ∀ k k',
      Tendsto (fun n ↦ ⟪onPlane (ψ n k), X (onPlane (ψ n k'))⟫_ℂ) atTop
        (𝓝 (if k = k' then z else 0))) :
    ∃ ω : quasiLocalStarAlgebra 𝔼 G →ₚ[ℂ] ℂ,
      (∀ (X : quasiLocalStarAlgebra 𝔼 G) (k k' : ν),
        Tendsto (fun n ↦ ⟪onPlane (ψ n k), X.val (onPlane (ψ n k'))⟫_ℂ) atTop
          (𝓝 (if k = k' then ω X else 0))) ∧
      IsGappedState (isDecayingPotential_plane a b J) ω D := by
  have hconv := convergesLocally_torusPotential (G := G) a b J hL
  refine Exists.imp (fun ω h ↦ ⟨fun X k k' ↦ by convert h.1 X k k', h.2⟩) <|
    hconv.exists_gapped_limitState hD (F := fun n ↦ planeSpace G (L n))
    (ψ := fun n k ↦ onPlane (ψ n k)) (e := e) (fun n x hx ↦ ?_)
    (fun n k ↦ onPlane_mem _) (fun n ↦ ?_) (fun n k ↦ ?_) (fun D' hD' ↦ ?_) (fun S₀ ↦ ?_)
      (fun S₀ X hX ↦ ?_)
  · obtain ⟨f, rfl⟩ := hx
    exact (totalOn_torusPotential a b J f).symm ▸ onPlane_mem _
  · rw [orthonormal_iff_ite]
    intro k k'
    rw [inner_onPlane, hdot]
  · rw [totalOn_torusPotential, chargedHamiltonian_of_mem_gaugeInvariant _ _ _ (hψ n k), hψe,
      onPlane_smul]
  · filter_upwards [hgap D' hD'] with n hn x hx hx0 k
    obtain ⟨f, rfl⟩ := hx
    change (e n k + D') * ‖onPlane f‖ ^ 2 ≤ (⟪onPlane f, Potential.totalOn
      (Z2.torusWindow (L n)) (torusPotential G (L n) a b J) (onPlane f)⟫_ℂ).re
    have h2 : ‖onPlane f‖ ^ 2 = ∑ g, ‖f g‖ ^ 2 := by
      have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (onPlane f)
      rw [inner_onPlane, dot_self_eq] at h3
      refine Complex.ofReal_injective (Eq.trans ?_ h3.symm)
      push_cast
      rfl
    rw [totalOn_torusPotential, inner_onPlane, h2]
    exact hn f (fun k ↦ (inner_onPlane _ _).symm.trans (hx0 k)) k
  · filter_upwards [hconv.ball_subset (S₀.sup Z2.linkDistance)] with n hn X hX k
    exact apply_onPlane_mem (fun e he ↦ hn e (Finset.le_sup he)) hX _
  · obtain ⟨z, hz⟩ := hind S₀ X hX
    exact ⟨z, fun k k' ↦ by convert hz k k'⟩

/-- **The gapped state from a sequence of levels of the dual models.** The energies are those of the
Hamiltonian with the couplings `a`, `b`; the means are those of a state `e^{-L H'}` where `H'` has
the couplings `a'`, `b'`, for example a multiple. -/
theorem exists_isGappedState {a b a' b' Δ J D : ℝ}
    (H : SpaceTime.HasLocalLimits 2 (Dual G) a' b') (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hD : 0 < D) (hDΔ : D ≤ min Δ J) {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    {E ε : ℕ → ℝ} {e : ℕ → Dual G × Dual G → ℝ}
    {φ : ∀ n, Dual G × Dual G → (ZMod (L n) × ZMod (L n) → Dual G) → ℝ}
    (hlev : ∀ n, IsLevels a b (E n) Δ (ε n) (e n) (φ n)) (hε : Tendsto ε atTop (𝓝 0))
    (hεΔ : ∀ n, ε n ≤ Δ) (hφ : ∀ γ, TendsToGibbs a' b' fun n ↦ φ n γ) :
    ∃ ω : quasiLocalStarAlgebra 𝔼 G →ₚ[ℂ] ℂ,
      (∀ (X : quasiLocalStarAlgebra 𝔼 G) (γ γ' : Dual G × Dual G),
        Tendsto (fun n ↦ ⟪onPlane (level γ (φ n γ)), X.val (onPlane (level γ' (φ n γ')))⟫_ℂ) atTop
          (𝓝 (open Classical in if γ = γ' then ω X else 0))) ∧
      IsGappedState (isDecayingPotential_plane a b J) ω D := by
  have hε2 : Tendsto (fun n ↦ 2 * ε n) atTop (𝓝 0) := by simpa using hε.const_mul 2
  refine exists_isGappedState_of_gap hD hL (fun n γ ↦ ((hlev n).level_mem γ).1)
    (fun n ↦ (hlev n).dot_level) (fun n ↦ (hlev n).gaugeHamiltonian_level) (fun D' hD' ↦ ?_)
      fun S₀ X hX ↦ exists_tendsto_inner H hL (fun n γ ↦ (hlev n).invariant γ) hφ S₀ hX
  filter_upwards [hε2.eventually (gt_mem_nhds (sub_pos.2 hD'))] with n hn f hf γ
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _))
    ((hlev n).gap_level ha hb hJ (hεΔ n) hf γ)
  linarith

/-- **The infinite plane where the clusters of the dual model decay.** The decay may be that for a
multiple of the Hamiltonian. -/
theorem hasPlaneState_of_hasDecay {a b c r J : ℝ} (hr : 0 < r)
    (H : SpaceTime.HasDecay (Dual G) 2 (r * a) (r * b) c) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hJ : 0 < J) : HasPlaneState G a b J := by
  obtain ⟨Δ, c', hΔ, hc', L₀, h⟩ := TwistedPotts.exists_lowest H (mul_pos hr ha) (mul_pos hr hb) hc
  -- the error
  have herr : Tendsto (fun M : ℕ ↦ Real.exp (-(c' * M))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc')
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (herr.eventually (ge_mem_nhds (half_pos hΔ)))
  set L₂ := max L₀ L₁ with hL₂
  have hL : Tendsto (fun n ↦ L₂ + n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ L₂ + n + 1) tendsto_id
  have hdata : ∀ n : ℕ, ∃ (E : ℝ) (e : Dual G × Dual G → ℝ)
      (φ : Dual G × Dual G → (ZMod (L₂ + n + 1) × ZMod (L₂ + n + 1) → Dual G) → ℝ),
      IsLevels (r * a) (r * b) E Δ (Real.exp (-(c' * (L₂ + n + 1 : ℕ)))) e φ ∧
        ∀ γ, IsNearGibbs (r * a) (r * b) (φ γ) (2 * Real.exp (-(c' * (L₂ + n + 1 : ℕ)))) :=
    fun n ↦ by
      obtain ⟨E, φ, hgibbs, hφ⟩ := h (L₂ + n + 1) (by omega)
      choose h1 h2 h3 h4 h5 using hφ
      choose e h6 h7 using h3
      refine ⟨E, e, φ, ⟨h1, h2, h6, h7, h4⟩, fun γ F t hF0 hF1 hF ↦ ?_⟩
      have h8 := abs_le.1 (hgibbs F t hF0 hF1)
      have h9 := abs_le.1 (h5 γ F t hF0 hF1 hF)
      rw [abs_le]
      constructor <;> linarith
  choose E e φ hlev hgibbs using hdata
  have hlev' := fun n ↦ (hlev n).of_mul hr
  have hδ : Tendsto (fun n ↦ Real.exp (-(c' * (L₂ + n + 1 : ℕ)))) atTop (𝓝 0) := herr.comp hL
  have hδ2 : Tendsto (fun n ↦ 2 * Real.exp (-(c' * (L₂ + n + 1 : ℕ)))) atTop (𝓝 0) := by
    simpa using hδ.const_mul 2
  have hδr : Tendsto (fun n ↦ Real.exp (-(c' * (L₂ + n + 1 : ℕ))) / r) atTop (𝓝 0) := by
    simpa using hδ.div_const r
  have hδr2 : Tendsto (fun n ↦ 2 * (Real.exp (-(c' * (L₂ + n + 1 : ℕ))) / r)) atTop (𝓝 0) := by
    simpa using hδr.const_mul 2
  have hsmall : ∀ n : ℕ, Real.exp (-(c' * (L₂ + n + 1 : ℕ))) / r ≤ Δ / r / 2 := fun n ↦ by
    have h1 := hL₁ (L₂ + n + 1) (by omega)
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right h1 hr.le
  have hΔr : 0 < Δ / r := div_pos hΔ hr
  have hD0 : 0 < min (Δ / r / 2) J := lt_min (half_pos hΔr) hJ
  obtain ⟨ω, hω, hgapω⟩ := exists_isGappedState
    (H.hasLocalLimits hc (mul_pos hr ha) (mul_pos hr hb)) ha.le hb.le hJ.le hD0
    (min_le_min_right J (half_le_self hΔr.le)) hL hlev' hδr
    (fun n ↦ (hsmall n).trans (half_le_self hΔr.le))
    fun γ ↦ tendsToGibbs_of_isNearGibbs hL hδ2 fun n ↦ hgibbs n γ
  refine ⟨min (Δ / r / 2) J, L₂, fun n γ ↦ level γ (φ n γ), fun n γ ↦ e n γ / r, ω, hD0,
    fun n γ ↦ ⟨(hlev' n).level_mem γ, ?_, (hlev' n).gaugeHamiltonian_level γ⟩,
    fun n f hf x hx hlt ↦ (hlev' n).mem_span_level hf hx ?_, fun γ ↦ ?_, hω, hgapω⟩
  · rw [(hlev' n).dot_level, ite_eq_left rfl]
  · have h1 := (abs_le.1 ((hlev' n).energy 1)).2
    have h2 := hsmall n
    have h3 := min_le_left (Δ / r / 2) J
    linarith
  · refine squeeze_zero_norm (fun n ↦ ?_) hδr2
    have h1 := abs_le.1 ((hlev' n).energy γ)
    have h2 := abs_le.1 ((hlev' n).energy 1)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-- The same with the couplings as in `LGT.SpaceTime.Decays`. -/
theorem hasPlaneState_of_decays {a b J : ℝ} (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J)
    (H : SpaceTime.Decays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2)) :
    HasPlaneState G a b J := by
  obtain ⟨c, hc, h5⟩ := SpaceTime.Decays.exists_hasDecay hb hb H
  set t := Real.log (a / b) / 2 with ht
  have ht2 : Real.exp t * Real.exp t = a / b := by
    rw [← Real.exp_add, ht, add_halves, Real.exp_log (div_pos ha hb)]
  refine hasPlaneState_of_hasDecay (r := Real.exp (-t)) (Real.exp_pos _) ?_ ha hb hc hJ
  have h6 : Real.exp (-t) * a = b * Real.exp t := by
    have h7 : a = b * (Real.exp t * Real.exp t) := by rw [ht2]; field_simp
    rw [h7, Real.exp_neg]
    field_simp
  rw [h6, mul_comm _ b]
  exact h5

/-- Topological order at `a'` gives the state of the plane at every `a < a'`. -/
theorem HasTopologicalOrder.hasPlaneState [Nontrivial G] {a a' b J : ℝ}
    (H : HasTopologicalOrder G a' b) (ha : 0 < a) (haa' : a < a') (hb : 0 < b) (hJ : 0 < J) :
    HasPlaneState G a b J :=
  hasPlaneState_of_decays ha hb hJ <| decays_of_hasTopologicalOrder (ha.trans haa') hb H <| by
    have := Real.log_lt_log (div_pos ha hb) (div_lt_div_of_pos_right haa' hb)
    linarith

/-- **The infinite plane up to the critical coupling, for every finite abelian group.** For every
`b > 0` there is `a_c > 0` such that for all `0 < a < a_c` and `J > 0` the gauge theory
`a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v)` has topological order on the torus and one
gapped state on the plane, the limit of all `|G|²` levels; and for `a > a_c` the random clusters of
the dual Potts model do not decay. The last condition determines `a_c`: it is that of
`LGT.AbelianPotts.exists_criticalCoupling`. -/
theorem exists_planeState {b : ℝ} (hb : 0 < b) : ∃ ac : ℝ, 0 < ac ∧
    (∀ a, 0 < a → a < ac → HasTopologicalOrder G a b ∧ (∀ J, 0 < J → HasPlaneState G a b J) ∧
      SpaceTime.Decays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2)) ∧
    ∀ a, ac < a →
      ¬SpaceTime.Decays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2) := by
  obtain ⟨ac, hac, h1, h2⟩ := exists_criticalCoupling (G := G) hb
  refine ⟨ac, hac, fun a ha hlt ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨h3, h4⟩ := h1 a ha hlt
    exact ⟨h3, fun J hJ ↦ hasPlaneState_of_decays ha hb hJ h4, h4⟩
  · obtain ⟨κ, -, h3⟩ := h2 a ha
    exact (h3 a ha le_rfl).1

end LGT.AbelianPotts

end
