/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianTopologicalOrder
import LGTLean.Net.TwistTension

/-!
# A string tension from the decay of bad chains

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b > 0`, on the gauge-invariant states of the `L × L`
torus, for a finite abelian group `G`, as in `LGTLean/Examples/AbelianTopologicalOrder.lean`. The
gauge-invariant states are the sum of the sectors `γ` of the electric flux through the two cycles.

**String tension** (`LGT.AbelianPotts.HasStringTension`): there is `σ > 0` such that for all large
`L` the lowest energy `E₀` of the gauge-invariant states belongs to an eigenvector without flux,
every energy in a sector `γ ≠ 1` is at least `E₀ + σ L`, and every gauge-invariant eigenvector with
an energy below `E₀ + σ L` has no flux.

* `LGT.AbelianPotts.hasStringTension_of_badDecays`: **this holds if in the dual Potts model bad
  chains of cells decay with a free boundary** (`LGT.SpaceTime.BadDecays`), with the couplings
  `s b e^t` in space and `s b e^{-t}` in time, `t = log(a/b)/2`, which are `s √(b/a)` times `a` and
  `b`, for some `s > 0`.
* `LGT.AbelianPotts.HasTopologicalOrder.not_hasStringTension`: with topological order there is no
  string tension.

**What is assumed.** The decay of the bad chains is a hypothesis in this file. For groups of large
order it is known, see `LGTLean/Examples/LargeAbelianConfinement.lean`. Nothing is said on the
number of the levels without flux near `E₀`, or on a gap there.

*Proof.* The duality `LGT.AbelianPotts.duality` maps the sector `γ` to the Potts model with a twist,
and the cost of a twist is `LGT.SpaceTime.BadDecays.exists_tension`.
-/

open Finset Matrix

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TwistedPotts SpaceTime

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

variable (G) in
/-- **String tension**: electric flux around the torus costs at least `σ L`. See the module
docstring. -/
def HasStringTension (a b : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∃ E₀ : ℝ,
    (∃ ψ : TorusState G L L, ψ ≠ 0 ∧ groupFun G _ _ ψ ∈ fluxSector L L 1 ∧
      projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b ψ =
        (E₀ : ℂ) • ψ) ∧
    (∀ (γ : Dual G × Dual G) (φ : TorusState G L L) (z : ℂ), φ ≠ 0 →
      groupFun G _ _ φ ∈ fluxSector L L γ →
      projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ = z • φ →
        ∃ x : ℝ, z = x ∧ E₀ ≤ x ∧ (γ ≠ 1 → E₀ + σ * L ≤ x)) ∧
    ∀ φ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical, ∀ z : ℂ,
      φ ≠ 0 → projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ = z • φ →
        E₀ ≤ z.re ∧ (z.re < E₀ + σ * L → groupFun G _ _ φ ∈ fluxSector L L 1)

/-- An eigenvector in a flux sector gives an eigenvalue of the Potts matrix. -/
theorem exists_eigenvalue_of_fluxSector {L : ℕ} [NeZero L] {a b : ℝ} {γ : Dual G × Dual G}
    {f : (TorusLink L L → G) → ℂ} (hf : f ∈ fluxSector L L γ) (hf0 : f ≠ 0) {z : ℂ}
    (hz : gaugeHamiltonian (a : ℂ) (b : ℂ) f = z • f) :
    ∃ i, z = (((2 * a + b) * L ^ 2 -
      (isHermitian_pottsMatrix (M := L) (spaceTwists γ) a b).eigenvalues i : ℝ) : ℂ) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_dualMap_eq hf
  have h1 : hamiltonian γ (a : ℂ) (b : ℂ) φ = z • φ :=
    dualMap_injOn γ (hamiltonian_mem_invariant γ _ _ hφ) (Submodule.smul_mem _ z hφ)
      (by rw [← gaugeHamiltonian_dualMap, hz, map_smul])
  have h2 : (fun s ↦ φ (configEquiv (Dual G) L s)) ≠ 0 := fun h ↦ hf0 (by
    have : φ = 0 := funext fun t ↦ by
      obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective t
      exact congrFun h s
    rw [this, map_zero])
  have h3 : (pottsMatrix (spaceTwists γ) a b).map ((↑) : ℝ → ℂ) *ᵥ
      (fun s ↦ φ (configEquiv (Dual G) L s)) =
        ((((2 * a + b) * L ^ 2 : ℝ) : ℂ) - z) • fun s ↦ φ (configEquiv (Dual G) L s) := by
    funext s
    rw [pottsMatrix_mulVec, h1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, sub_mul]
  obtain ⟨i, h4, -⟩ :=
    (isHermitian_pottsMatrix (M := L) (spaceTwists γ) a b).eq_eigenvalue_of_complex h2 h3
  refine ⟨i, ?_⟩
  rw [Complex.ofReal_sub, ← h4, sub_sub_cancel]

theorem spaceTwists_eq_one {K : Type*} [CommGroup K] {γ : K × K} : spaceTwists γ = 1 ↔ γ = 1 := by
  refine ⟨fun h ↦ Prod.ext (inv_eq_one.1 (congrFun h 1)) (congrFun h 0), fun h ↦ ?_⟩
  subst h
  funext i
  fin_cases i <;> simp [spaceTwists]

/-- The lowest energy without flux. -/
theorem exists_lowest_without_flux (L : ℕ) [NeZero L] (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ i₁, (∀ i, (isHermitian_pottsMatrix (M := L) (1 : Fin 2 → Dual G) a b).eigenvalues i ≤
        (isHermitian_pottsMatrix (M := L) (1 : Fin 2 → Dual G) a b).eigenvalues i₁) ∧
      ∃ ψ : TorusState G L L, ψ ≠ 0 ∧ groupFun G _ _ ψ ∈ fluxSector L L 1 ∧
        projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b ψ =
          (((2 * a + b) * L ^ 2 -
            (isHermitian_pottsMatrix (M := L) (1 : Fin 2 → Dual G) a b).eigenvalues i₁ : ℝ) : ℂ) •
              ψ := by
  set hM := isHermitian_pottsMatrix (M := L) (1 : Fin 2 → Dual G) a b
  let π : Dual G →* Equiv.Perm ((Fin 2 → ZMod L) → Dual G) :=
    { toFun := fun k ↦ Equiv.piCongrRight fun _ ↦ Equiv.mulLeft k
      map_one' := by ext s v; simp
      map_mul' := fun k k' ↦ by ext s v; simp [mul_assoc] }
  obtain ⟨w, i₁, hw0, hw, hi₁, hw1⟩ := hM.exists_invariant_top
    (fun U U' h ↦ pottsMatrix_nonneg _ hb h) π fun k U U' ↦ pottsMatrix_mul _ a b k U U'
  refine ⟨i₁, hi₁, ?_⟩
  set φ : (ZMod L × ZMod L → Dual G) → ℂ := fun t ↦ (w ((configEquiv (Dual G) L).symm t) : ℂ)
    with hφ
  have hφJ : ∀ s, φ (configEquiv (Dual G) L s) = (w s : ℂ) := fun s ↦ by
    simp only [hφ, Equiv.symm_apply_apply]
  have hinv : φ ∈ invariant (Dual G) L L := fun k t ↦ by
    obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective t
    have h3 : (fun v ↦ k * configEquiv (Dual G) L s v) =
        configEquiv (Dual G) L fun v ↦ k * s v := rfl
    rw [h3, hφJ, hφJ]
    exact congrArg _ (hw k s)
  have hone : spaceTwists (1 : Dual G × Dual G) = 1 := spaceTwists_eq_one.2 rfl
  have hH : hamiltonian 1 (a : ℂ) (b : ℂ) φ =
      (((2 * a + b) * L ^ 2 - hM.eigenvalues i₁ : ℝ) : ℂ) • φ := by
    funext t
    obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective t
    have h1 := pottsMatrix_mulVec (1 : Dual G × Dual G) a b φ s
    have h2 : ((pottsMatrix (spaceTwists (1 : Dual G × Dual G)) a b).map ((↑) : ℝ → ℂ) *ᵥ
        fun s ↦ φ (configEquiv (Dual G) L s)) s = (hM.eigenvalues i₁ : ℂ) * w s := by
      rw [hone]
      simp only [hφJ]
      have h4 := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun hw1 s)
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at h4 ⊢
      push_cast at h4
      exact h4
    rw [h2] at h1
    rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, sub_mul, hφJ]
    rw [hφJ] at h1
    linear_combination h1
  refine ⟨stateMap 1 φ, fun h ↦ hw0 ?_, ?_, ?_⟩
  · have h1 : φ = 0 := dualMap_injOn 1 hinv (Submodule.zero_mem _) (by
      rw [← groupFun_stateMap, h, map_zero, map_zero])
    funext s
    have h2 := congrFun h1 (configEquiv (Dual G) L s)
    rw [hφJ] at h2
    exact Complex.ofReal_eq_zero.1 h2
  · rw [groupFun_stateMap]
    exact dualMap_mem_fluxSector 1 φ
  · rw [(duality 1 (a : ℂ) (b : ℂ)).1, hH, map_smul]

/-- A string tension for a multiple of the Hamiltonian. -/
theorem HasStringTension.of_mul {a b r : ℝ} (hr : 0 < r)
    (H : HasStringTension G (r * a) (r * b)) : HasStringTension G a b := by
  obtain ⟨σ, hσ, L₀, h⟩ := H
  refine ⟨σ / r, by positivity, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E, ⟨ψ, h1, h2, h3⟩, h4, h5⟩ := h L hL
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hH : ∀ φ : TorusState G L L, projectionHamiltonian G (rectangularTorus L L)
      (torusPlaquettes L L) ((r * a : ℝ) : ℂ) ((r * b : ℝ) : ℂ) φ =
        (r : ℂ) • projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ :=
    fun φ ↦ by
      rw [projectionHamiltonian_eq, projectionHamiltonian_eq]
      push_cast
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
  have hE : E / r + σ / r * L = (E + σ * L) / r := by ring
  refine ⟨E / r, ⟨ψ, h1, h2, ?_⟩, fun γ φ z hφ0 hφ hz ↦ ?_, fun φ hφ z hφ0 hz ↦ ?_⟩
  · rw [hH] at h3
    have h8 := congrArg ((r : ℂ)⁻¹ • ·) h3
    simp only [smul_smul, inv_mul_cancel₀ hr', one_smul] at h8
    rw [h8]
    congr 1
    push_cast
    field_simp
  · obtain ⟨x, h6, h7, h8⟩ := h4 γ φ (r * z) hφ0 hφ (by rw [hH, hz, smul_smul])
    refine ⟨x / r, ?_, div_le_div_of_nonneg_right h7 hr.le, fun hγ ↦ ?_⟩
    · push_cast
      rw [← h6]
      field_simp
    · rw [hE]
      exact div_le_div_of_nonneg_right (h8 hγ) hr.le
  · obtain ⟨h6, h7⟩ := h5 φ hφ (r * z) hφ0 (by rw [hH, hz, smul_smul])
    rw [Complex.re_ofReal_mul] at h6 h7
    rw [hE, div_le_iff₀ hr, lt_div_iff₀ hr, mul_comm z.re]
    exact ⟨h6, h7⟩

/-- A string tension where the bad chains decay, in the unit of time `s = 1`. -/
theorem hasStringTension_of_badDecays_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (H : BadDecays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2)) :
    HasStringTension G a b := by
  set t := Real.log (a / b) / 2 with ht
  have ht2 : Real.exp t * Real.exp t = a / b := by
    rw [← Real.exp_add, ht, add_halves, Real.exp_log (div_pos ha hb)]
  refine HasStringTension.of_mul (r := Real.exp (-t)) (Real.exp_pos _) ?_
  have h4 : Real.exp (-t) * a = b * Real.exp t := by
    have h5 : a = b * (Real.exp t * Real.exp t) := by rw [ht2]; field_simp
    rw [h5, Real.exp_neg]
    field_simp
  rw [h4, mul_comm _ b]
  obtain ⟨σ, hσ, L₀, h⟩ := H.exists_tension le_rfl hb hb
  refine ⟨σ, hσ, L₀, fun L _ hL ↦ ?_⟩
  set u := b * Real.exp t
  set w := b * Real.exp (-t) with hw
  have hw0 : 0 < w := mul_pos hb (Real.exp_pos _)
  obtain ⟨i₁, hi₁, hψ⟩ := exists_lowest_without_flux (G := G) L u hw0.le
  set lam := (isHermitian_pottsMatrix (M := L) (1 : Fin 2 → Dual G) u w).eigenvalues i₁ with hlam
  set E₀ : ℝ := (2 * u + w) * L ^ 2 - lam with hE₀
  have key : ∀ (γ : Dual G × Dual G) (f : (TorusLink L L → G) → ℂ) (z : ℂ), f ≠ 0 →
      f ∈ fluxSector L L γ → gaugeHamiltonian (u : ℂ) (w : ℂ) f = z • f →
        ∃ x : ℝ, z = x ∧ E₀ ≤ x ∧ (γ ≠ 1 → E₀ + σ * L ≤ x) := fun γ f z hf0 hf hz ↦ by
    obtain ⟨i, hi⟩ := exists_eigenvalue_of_fluxSector hf hf0 hz
    have h2 : γ ≠ 1 → (isHermitian_pottsMatrix (M := L) (spaceTwists γ) u w).eigenvalues i ≤
        lam - σ * L := fun hγ ↦ h L hL _ (fun h ↦ hγ (spaceTwists_eq_one.1 h)) lam hi₁ i
    refine ⟨_, hi, ?_, fun hγ ↦ by linarith [h2 hγ]⟩
    by_cases hγ : γ = 1
    · subst hγ
      have h3 : ∀ γ' : Fin 2 → Dual G, γ' = 1 →
          (isHermitian_pottsMatrix (M := L) γ' u w).eigenvalues i ≤ lam := by
        rintro _ rfl
        exact hi₁ i
      linarith [h3 _ (spaceTwists_eq_one.2 rfl)]
    · have h3 : 0 ≤ σ * L := by positivity
      linarith [h2 hγ]
  refine ⟨E₀, hψ, fun γ φ z hφ0 hφ hz ↦ key γ _ z
    (fun h ↦ hφ0 ((LinearEquiv.map_eq_zero_iff _).1 h)) hφ ?_, fun φ hφ z hφ0 hz ↦ ?_⟩
  · rw [← groupFun_projectionHamiltonian, hz, map_smul]
  · -- the parts of a gauge-invariant eigenvector
    set f := groupFun G (ZMod L × ZMod L) (TorusLink L L) φ with hf
    have hf0 : f ≠ 0 := fun h ↦ hφ0 ((LinearEquiv.map_eq_zero_iff _).1 h)
    have hfg : f ∈ gaugeInvariant G L L := mem_physical_iff.1 hφ
    have hfz : gaugeHamiltonian (u : ℂ) (w : ℂ) f = z • f := by
      rw [hf, ← groupFun_projectionHamiltonian, hz, map_smul]
    have hpart : ∀ γ, sectorPart γ f ≠ 0 →
        ∃ x : ℝ, z = x ∧ E₀ ≤ x ∧ (γ ≠ 1 → E₀ + σ * L ≤ x) := fun γ h0 ↦
      key γ _ z h0 (sectorPart_mem γ hfg) (by
        rw [gaugeHamiltonian_sectorPart, hfz, sectorPart_smul])
    constructor
    · obtain ⟨γ, hγ⟩ : ∃ γ, sectorPart γ f ≠ 0 := by
        by_contra! h0
        exact hf0 (by rw [← sum_sectorPart f, sum_eq_zero fun γ _ ↦ h0 γ])
      obtain ⟨x, hx, h2, -⟩ := hpart γ hγ
      rwa [hx, Complex.ofReal_re]
    · intro hlt
      have h0 : ∀ γ, γ ≠ 1 → sectorPart γ f = 0 := fun γ hγ ↦ by
        by_contra h0
        obtain ⟨x, hx, -, h2⟩ := hpart γ h0
        rw [hx, Complex.ofReal_re] at hlt
        exact absurd (h2 hγ) (not_le.2 hlt)
      rw [← sum_sectorPart f, sum_eq_single 1 (fun γ _ hγ ↦ h0 γ hγ) fun h ↦
        (h (mem_univ _)).elim]
      exact sectorPart_mem 1 hfg

/-- **A string tension where the bad chains of the dual model decay.** See the module docstring. -/
theorem hasStringTension_of_badDecays {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (H : BadDecays (Dual G) 2 (Fintype.card (Dual G)) (s * b) (s * b) (Real.log (a / b) / 2)) :
    HasStringTension G a b := by
  refine HasStringTension.of_mul hs (hasStringTension_of_badDecays_one (mul_pos hs ha)
    (mul_pos hs hb) ?_)
  rwa [mul_div_mul_left _ _ hs.ne']

/-- **Topological order excludes a string tension**: there the energies in all flux sectors are
nearly the same. -/
theorem HasTopologicalOrder.not_hasStringTension {a b : ℝ} [Nontrivial G]
    (H : HasTopologicalOrder G a b) : ¬HasStringTension G a b := by
  rintro ⟨σ, hσ, L₁, h'⟩
  obtain ⟨C, c, g, hc, hg, L₀, h⟩ := H
  obtain ⟨L₂, hL₂⟩ := exists_nat_gt (2 * |C| / σ)
  set L := max (max L₀ L₁) (max L₂ 1) with hL
  have hL1 : 1 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have : NeZero L := ⟨by omega⟩
  obtain ⟨E, ψ, hind, hψ, hlow, -⟩ := h L ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨E₀, ⟨ψ₀, h1, h2, h3⟩, h4, -⟩ := h' L ((le_max_right _ _).trans (le_max_left _ _))
  have hσL : 2 * |C| < σ * L := by
    rw [div_lt_iff₀ hσ, mul_comm (L₂ : ℝ)] at hL₂
    refine hL₂.trans_le (mul_le_mul_of_nonneg_left ?_ hσ.le)
    exact_mod_cast (le_max_left L₂ 1).trans (le_max_right _ _)
  have hE : ∀ γ, |E γ - E 1| ≤ |C| := fun γ ↦ (hψ γ).2.2.2.trans
    ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg C)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))))
  -- a sector with flux
  obtain ⟨χ, hχ⟩ : ∃ χ : Dual G, χ ≠ 1 := by
    have h5 : 1 < Fintype.card (Dual G) := by
      rw [card_dual]
      exact Fintype.one_lt_card
    have := Fintype.one_lt_card_iff_nontrivial.1 h5
    exact exists_ne 1
  obtain ⟨x, h6, -, h7⟩ := h4 (χ, 1) (ψ (χ, 1)) (E (χ, 1)) (hind.ne_zero _) (hψ _).2.1
    (hψ _).2.2.1
  have h8 := h7 fun h ↦ hχ (congrArg Prod.fst h)
  rw [← Complex.ofReal_injective h6] at h8
  have h9 := abs_le.1 (hE (χ, 1))
  -- the lowest state is one of the low states
  have h10 := hlow ψ₀ (mem_physical_iff.2 h2.1) E₀ h1 h3 (by rw [Complex.ofReal_re]; linarith)
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h10
  have h11 : ∑ γ, (k γ * ((E γ : ℂ) - E₀)) • ψ γ = 0 := by
    have h12 := h3
    rw [← hk, map_sum, smul_sum] at h12
    simp only [map_smul, (hψ _).2.2.1] at h12
    rw [← sub_eq_zero, ← sum_sub_distrib] at h12
    rw [← h12]
    refine sum_congr rfl fun γ _ ↦ ?_
    rw [smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  have h12 := Fintype.linearIndependent_iff.1 hind _ h11
  refine h1 ?_
  rw [← hk]
  refine sum_eq_zero fun γ _ ↦ ?_
  rcases mul_eq_zero.1 (h12 γ) with h13 | h13
  · rw [h13, zero_smul]
  · have h14 : E γ = E₀ := Complex.ofReal_injective (sub_eq_zero.1 h13)
    have h15 := abs_le.1 (hE γ)
    linarith

end LGT.AbelianPotts

end
