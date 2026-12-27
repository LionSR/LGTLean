/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianStringTension
import LGTLean.Net.OrderedInvariantLevel
import LGTLean.Net.RejoinedDecay

/-!
# One ground state and a gap on the confining side

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b > 0`, on the gauge-invariant states of the `L × L`
torus, for a finite abelian group `G`, as in `LGTLean/Examples/AbelianTopologicalOrder.lean`.

**One ground state and a gap** (`LGT.AbelianPotts.HasUniqueGroundState`): there is `g > 0` such that
for all large `L` there is a gauge-invariant eigenvector `ψ` with an energy `E₀`, no gauge-invariant
eigenvector has a smaller energy, and all with an energy below `E₀ + g` are multiples of `ψ`.

* `LGT.AbelianPotts.hasUniqueGroundState_of_badDecays`: **this holds if in the dual Potts model bad
  chains of cells decay with a free boundary (`LGT.SpaceTime.BadDecays`) and the ends of a bond in
  time are joined by the other bonds with nearly the same probability for `L` and for `k L` units of
  time, `k ≤ 3` (`LGT.SpaceTime.RejoinedAgree`).**
* `LGT.AbelianPotts.HasTopologicalOrder.not_hasUniqueGroundState`: with topological order there are
  several levels.
* `LGT.AbelianPotts.hasUniqueGroundState_of_badDecays'`: the same without the second condition,
  which follows from the first (`LGT.SpaceTime.BadDecays.rejoinedAgree`).

**What is assumed.** The decay of the bad chains is a hypothesis in this file. It is known for
groups of large order, `LGT.AbelianPotts.exists_badDecays`.

*Proof.* The states with flux have energies of at least `E₀ + σ L`
(`LGT.SpaceTime.BadDecays.exists_tension`). Those without flux are the invariant functions in the
dual Potts model without a twist (`LGT.AbelianPotts.duality`), and of its `|G|` largest eigenvalues
only one belongs to an invariant function (`LGT.SpaceTime.exists_invariant_level`).
-/

open Finset Matrix

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

/-- Two complex eigenvectors of a real matrix are proportional, if this holds for the real ones. -/
theorem Matrix.exists_smul_of_complex {Y : Type*} [Fintype Y] {M : Matrix Y Y ℝ} {x x' : ℝ}
    {p : (Y → ℝ) → Prop} {I : Set ℝ} (hx : x ∈ I) (hx' : x' ∈ I) (h : ∀ (u u' : Y → ℝ) (y y' : ℝ),
      p u → p u' → M *ᵥ u = y • u → M *ᵥ u' = y' • u' → u ≠ 0 → y ∈ I → y' ∈ I →
        ∃ c : ℝ, u' = c • u) {f f' : Y → ℂ} (hpr : p fun s ↦ (f s).re)
    (hpi : p fun s ↦ (f s).im) (hpr' : p fun s ↦ (f' s).re) (hpi' : p fun s ↦ (f' s).im)
    (hf : M.map ((↑) : ℝ → ℂ) *ᵥ f = (x : ℂ) • f) (hf' : M.map ((↑) : ℝ → ℂ) *ᵥ f' = (x' : ℂ) • f')
    (hf0 : f ≠ 0) : ∃ c : ℂ, f' = c • f := by
  have hre : ∀ (f : Y → ℂ) (x : ℝ), M.map ((↑) : ℝ → ℂ) *ᵥ f = (x : ℂ) • f →
      M *ᵥ (fun s ↦ (f s).re) = x • (fun s ↦ (f s).re) ∧
        M *ᵥ (fun s ↦ (f s).im) = x • fun s ↦ (f s).im := fun f x hf ↦ by
    constructor
    · funext s
      have h1 := congrArg Complex.re (congrFun hf s)
      simpa [mulVec, dotProduct, Complex.re_sum] using h1
    · funext s
      have h1 := congrArg Complex.im (congrFun hf s)
      simpa [mulVec, dotProduct, Complex.im_sum] using h1
  -- a real eigenvector
  obtain ⟨r, hr, hrx, hr0⟩ : ∃ r : Y → ℝ, p r ∧ M *ᵥ r = x • r ∧ r ≠ 0 := by
    by_cases h1 : (fun s ↦ (f s).re) = 0
    · refine ⟨_, hpi, (hre f x hf).2, fun h2 ↦ hf0 (funext fun s ↦ Complex.ext ?_ ?_)⟩
      · exact congrFun h1 s
      · exact congrFun h2 s
    · exact ⟨_, hpr, (hre f x hf).1, h1⟩
  have key : ∀ (f : Y → ℂ) (y : ℝ), y ∈ I → p (fun s ↦ (f s).re) → p (fun s ↦ (f s).im) →
      M.map ((↑) : ℝ → ℂ) *ᵥ f = (y : ℂ) • f → ∃ c : ℂ, f = fun s ↦ c * r s :=
    fun f y hy h1 h2 hf ↦ by
      obtain ⟨c₁, hc₁⟩ := h r _ x y hr h1 hrx (hre f y hf).1 hr0 hx hy
      obtain ⟨c₂, hc₂⟩ := h r _ x y hr h2 hrx (hre f y hf).2 hr0 hx hy
      refine ⟨⟨c₁, c₂⟩, funext fun s ↦ Complex.ext ?_ ?_⟩
      · have := congrFun hc₁ s
        simpa using this
      · have := congrFun hc₂ s
        simpa using this
  obtain ⟨c, hc⟩ := key f x hx hpr hpi hf
  obtain ⟨c', hc'⟩ := key f' x' hx' hpr' hpi' hf'
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hf0 (by rw [hc]; funext s; simp)
  refine ⟨c' / c, ?_⟩
  rw [hc', hc]
  funext s
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hc0]

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TwistedPotts SpaceTime

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

variable (G) in
/-- **One ground state and a gap** on the gauge-invariant states. See the module docstring. -/
def HasUniqueGroundState (a b : ℝ) : Prop :=
  ∃ g : ℝ, 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∃ (E₀ : ℝ) (ψ : TorusState G L L), ψ ≠ 0 ∧
      ψ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical ∧
      projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b ψ = (E₀ : ℂ) • ψ ∧
      ∀ φ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical, ∀ z : ℂ,
        φ ≠ 0 → projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ =
          z • φ → E₀ ≤ z.re ∧ (z.re < E₀ + g → ∃ c : ℂ, φ = c • ψ)

/-- One ground state for a multiple of the Hamiltonian. -/
theorem HasUniqueGroundState.of_mul {a b r : ℝ} (hr : 0 < r)
    (H : HasUniqueGroundState G (r * a) (r * b)) : HasUniqueGroundState G a b := by
  obtain ⟨g, hg, L₀, h⟩ := H
  refine ⟨g / r, by positivity, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E, ψ, h1, h2, h3, h4⟩ := h L hL
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hH : ∀ φ : TorusState G L L, projectionHamiltonian G (rectangularTorus L L)
      (torusPlaquettes L L) ((r * a : ℝ) : ℂ) ((r * b : ℝ) : ℂ) φ =
        (r : ℂ) • projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ :=
    fun φ ↦ by
      rw [projectionHamiltonian_eq, projectionHamiltonian_eq]
      push_cast
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
  refine ⟨E / r, ψ, h1, h2, ?_, fun φ hφ z hφ0 hz ↦ ?_⟩
  · rw [hH] at h3
    have h8 := congrArg ((r : ℂ)⁻¹ • ·) h3
    simp only [smul_smul, inv_mul_cancel₀ hr', one_smul] at h8
    rw [h8]
    congr 1
    push_cast
    field_simp
  · obtain ⟨h6, h7⟩ := h4 φ hφ (r * z) hφ0 (by rw [hH, hz, smul_smul])
    rw [Complex.re_ofReal_mul] at h6 h7
    rw [← add_div, div_le_iff₀ hr, lt_div_iff₀ hr, mul_comm z.re]
    exact ⟨h6, h7⟩

/-- An eigenvector in a flux sector as an invariant eigenvector of the Potts matrix. -/
theorem exists_invariant_of_fluxSector {L : ℕ} [NeZero L] {a b : ℝ} {γ : Dual G × Dual G}
    {f : (TorusLink L L → G) → ℂ} (hf : f ∈ fluxSector L L γ) (hf0 : f ≠ 0) {z : ℂ}
    (hz : gaugeHamiltonian (a : ℂ) (b : ℂ) f = z • f) :
    ∃ φ ∈ invariant (Dual G) L L, dualMap γ φ = f ∧
      (fun s ↦ φ (configEquiv (Dual G) L s)) ≠ 0 ∧
      (pottsMatrix (spaceTwists γ) a b).map ((↑) : ℝ → ℂ) *ᵥ
        (fun s ↦ φ (configEquiv (Dual G) L s)) =
          ((((2 * a + b) * L ^ 2 : ℝ) : ℂ) - z) • fun s ↦ φ (configEquiv (Dual G) L s) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_dualMap_eq hf
  have h1 : hamiltonian γ (a : ℂ) (b : ℂ) φ = z • φ :=
    dualMap_injOn γ (hamiltonian_mem_invariant γ _ _ hφ) (Submodule.smul_mem _ z hφ)
      (by rw [← gaugeHamiltonian_dualMap, hz, map_smul])
  refine ⟨φ, hφ, rfl, fun h ↦ hf0 ?_, ?_⟩
  · have : φ = 0 := funext fun t ↦ by
      obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective t
      exact congrFun h s
    rw [this, map_zero]
  · funext s
    rw [pottsMatrix_mulVec, h1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, sub_mul]

/-- One ground state, in the unit of time `s = 1`. -/
theorem hasUniqueGroundState_of_badDecays_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (H : BadDecays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2))
    (HR : RejoinedAgree (Dual G) 2 (b * Real.exp (Real.log (a / b) / 2))
      (b * Real.exp (-(Real.log (a / b) / 2)))) : HasUniqueGroundState G a b := by
  have HT := hasStringTension_of_badDecays_one ha hb H
  set t := Real.log (a / b) / 2 with ht
  have ht2 : Real.exp t * Real.exp t = a / b := by
    rw [← Real.exp_add, ht, add_halves, Real.exp_log (div_pos ha hb)]
  have hu : a = Real.exp t * (b * Real.exp t) := by
    rw [mul_left_comm, ht2]
    field_simp
  have hw : b = Real.exp t * (b * Real.exp (-t)) := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have HT' : HasStringTension G (b * Real.exp t) (b * Real.exp (-t)) :=
    HasStringTension.of_mul (Real.exp_pos t) (by rwa [← hu, ← hw])
  refine HasUniqueGroundState.of_mul (r := Real.exp (-t)) (Real.exp_pos _) ?_
  have h4 : Real.exp (-t) * a = b * Real.exp t := by
    conv_lhs => rw [hu]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [h4, mul_comm _ b]
  obtain ⟨Δ, hΔ, L₁, h1⟩ := exists_invariant_level (by norm_num) hb hb HR H
  obtain ⟨σ, hσ, L₂, h2⟩ := HT'
  have hw0 : 0 < b * Real.exp (-t) := mul_pos hb (Real.exp_pos _)
  set u := b * Real.exp t
  set w := b * Real.exp (-t)
  refine ⟨min Δ σ, lt_min hΔ hσ, max (max L₁ L₂) 1, fun L _ hL ↦ ?_⟩
  have h1 := h1 L ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  obtain ⟨E, ⟨ψ', hψ'0, hψ's, hψ'H⟩, -, h2⟩ :=
    h2 L ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
  obtain ⟨i₁, hi₁, ψ, hψ0, hψs, hψH⟩ := exists_lowest_without_flux (G := G) L u hw0.le
  set hX := isHermitian_pottsMatrix (M := L) (1 : Fin 2 → Dual G) u w
  set lam := hX.eigenvalues i₁ with hlam
  have hone : spaceTwists (1 : Dual G × Dual G) = 1 := spaceTwists_eq_one.2 rfl
  have hfun0 : ∀ φ : TorusState G L L, φ ≠ 0 →
      groupFun G (ZMod L × ZMod L) (TorusLink L L) φ ≠ 0 :=
    fun φ hφ h ↦ hφ ((LinearEquiv.map_eq_zero_iff _).1 h)
  have hfunH : ∀ (φ : TorusState G L L) (z : ℂ), projectionHamiltonian G (rectangularTorus L L)
      (torusPlaquettes L L) u w φ = z • φ → gaugeHamiltonian (u : ℂ) (w : ℂ)
        (groupFun G (ZMod L × ZMod L) (TorusLink L L) φ) =
          z • groupFun G (ZMod L × ZMod L) (TorusLink L L) φ := fun φ z h ↦ by
    rw [← groupFun_projectionHamiltonian, h, map_smul]
  -- the lowest energy
  have hE : E = (2 * u + w) * L ^ 2 - lam := by
    refine le_antisymm ?_ ?_
    · have h3 := (h2 ψ (mem_physical_iff.2 hψs.1) _ hψ0 hψH).1
      rwa [Complex.ofReal_re] at h3
    · obtain ⟨i, hi⟩ := exists_eigenvalue_of_fluxSector hψ's (hfun0 ψ' hψ'0) (hfunH ψ' _ hψ'H)
      have h3 : ∀ γ : Fin 2 → Dual G, γ = 1 →
          (isHermitian_pottsMatrix (M := L) γ u w).eigenvalues i ≤ lam := by
        rintro _ rfl
        exact hi₁ i
      rw [Complex.ofReal_injective hi]
      linarith [h3 _ hone]
  refine ⟨E, ψ, hψ0, mem_physical_iff.2 hψs.1, by rw [hE]; exact hψH, fun φ hφ z hφ0 hz ↦
    ⟨(h2 φ hφ z hφ0 hz).1, fun hlt ↦ ?_⟩⟩
  have hφs := (h2 φ hφ z hφ0 hz).2 (hlt.trans_le (add_le_add_right ((min_le_right _ _).trans
    (le_mul_of_one_le_right hσ.le hL1)) E))
  -- the two states in the dual model
  obtain ⟨i, hi⟩ := exists_eigenvalue_of_fluxSector hφs (hfun0 φ hφ0) (hfunH φ z hz)
  obtain ⟨f, hf, hfφ, hf0, hfX⟩ := exists_invariant_of_fluxSector hφs (hfun0 φ hφ0) (hfunH φ z hz)
  obtain ⟨f₀, hf₀, hfψ, hf₀0, hf₀X⟩ := exists_invariant_of_fluxSector hψs (hfun0 ψ hψ0)
    (hfunH ψ _ hψH)
  rw [hone] at hfX hf₀X
  set x := (isHermitian_pottsMatrix (M := L) (spaceTwists (1 : Dual G × Dual G)) u w).eigenvalues i
  have hxz : z.re = (2 * u + w) * L ^ 2 - x := by rw [hi, Complex.ofReal_re]
  rw [hi, ← Complex.ofReal_sub, sub_sub_cancel] at hfX
  rw [← Complex.ofReal_sub, sub_sub_cancel] at hf₀X
  have hinv : ∀ f ∈ invariant (Dual G) L L, ∀ (k : Dual G) (s : (Fin 2 → ZMod L) → Dual G),
      f (configEquiv (Dual G) L fun v ↦ k * s v) = f (configEquiv (Dual G) L s) := fun f hf k s ↦
    hf k (configEquiv (Dual G) L s)
  obtain ⟨c, hc⟩ := Matrix.exists_smul_of_complex
    (p := fun g : ((Fin 2 → ZMod L) → Dual G) → ℝ ↦ ∀ (k : Dual G) s, g (fun v ↦ k * s v) = g s)
    (I := Set.Ioi (lam - Δ)) (x := lam) (x' := x) (by simp [hΔ])
    (Set.mem_Ioi.2 (by linarith [min_le_left Δ σ])) (fun g g' y y' hg hg' hy hy' hg0 hyI hyI' ↦
      h1 lam hi₁ g g' y y' hg hg' hy hy' hg0 hyI hyI')
    (fun k s ↦ congrArg Complex.re (hinv f₀ hf₀ k s))
    (fun k s ↦ congrArg Complex.im (hinv f₀ hf₀ k s))
    (fun k s ↦ congrArg Complex.re (hinv f hf k s))
    (fun k s ↦ congrArg Complex.im (hinv f hf k s)) hf₀X hfX hf₀0
  have hc' : f = c • f₀ := funext fun t ↦ by
    obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective t
    exact congrFun hc s
  refine ⟨c, (groupFun G (ZMod L × ZMod L) (TorusLink L L)).injective ?_⟩
  rw [map_smul, ← hfφ, ← hfψ, hc', map_smul]

/-- **One ground state and a gap on the confining side.** See the module docstring. -/
theorem hasUniqueGroundState_of_badDecays {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (H : BadDecays (Dual G) 2 (Fintype.card (Dual G)) (s * b) (s * b) (Real.log (a / b) / 2))
    (HR : RejoinedAgree (Dual G) 2 (s * b * Real.exp (Real.log (a / b) / 2))
      (s * b * Real.exp (-(Real.log (a / b) / 2)))) : HasUniqueGroundState G a b := by
  have h1 : s * a / (s * b) = a / b := mul_div_mul_left _ _ hs.ne'
  exact HasUniqueGroundState.of_mul hs (hasUniqueGroundState_of_badDecays_one (mul_pos hs ha)
    (mul_pos hs hb) (by rwa [h1]) (by rwa [h1]))

/-- **One ground state where the bad chains of the dual model decay.** -/
theorem hasUniqueGroundState_of_badDecays' {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (H : SpaceTime.BadDecays (Dual G) 2 (Fintype.card (Dual G)) (s * b) (s * b)
      (Real.log (a / b) / 2)) : HasUniqueGroundState G a b := by
  have : Nontrivial (Dual G) := Fintype.one_lt_card_iff_nontrivial.1 (by
    rw [card_dual]
    exact Fintype.one_lt_card)
  exact hasUniqueGroundState_of_badDecays ha hb hs H
    (H.rejoinedAgree (by norm_num) (mul_pos hs hb) (mul_pos hs hb))

/-- **Topological order excludes a unique ground state with a gap.** -/
theorem HasTopologicalOrder.not_hasUniqueGroundState {a b : ℝ} [Nontrivial G]
    (H : HasTopologicalOrder G a b) : ¬HasUniqueGroundState G a b := by
  rintro ⟨g', hg', L₁, h'⟩
  obtain ⟨C, c, g, hc, hg, L₀, h⟩ := H
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.1
    (eventually_mul_pow_le (half_lt_self hc) (4 * |C| / g') 0)
  set L := max (max L₀ L₁) (max L₂ 1) with hL
  have : NeZero L := ⟨by have : 1 ≤ L := (le_max_right _ _).trans (le_max_right _ _); omega⟩
  obtain ⟨E, ψ, hind, hψ, hlow, -⟩ := h L ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨E₀, ψ₀, h1, h2, h3, h4⟩ := h' L ((le_max_right _ _).trans (le_max_left _ _))
  have hsmall := (hL₂ L ((le_max_left _ _).trans (le_max_right _ _))).trans
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  rw [pow_zero, mul_one, div_mul_eq_mul_div, div_le_one hg'] at hsmall
  set κ := |C| * Real.exp (-(c * L)) with hκ
  have hE : ∀ γ, |E γ - E 1| ≤ κ := fun γ ↦ (hψ γ).2.2.2.trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have hE₀ : ∀ γ, E₀ ≤ E γ := fun γ ↦ by
    have h5 := (h4 (ψ γ) (hψ γ).1 (E γ) (hind.ne_zero γ) (hψ γ).2.2.1).1
    rwa [Complex.ofReal_re] at h5
  -- the lowest energy is one of the levels
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ, E γ = E₀ := by
    have h10 := hlow ψ₀ h2 E₀ h1 h3 (by rw [Complex.ofReal_re]; linarith [hE₀ 1])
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
    by_contra! hne
    refine h1 ?_
    rw [← hk]
    refine sum_eq_zero fun γ _ ↦ ?_
    rcases mul_eq_zero.1 (h12 γ) with h13 | h13
    · rw [h13, zero_smul]
    · exact absurd (Complex.ofReal_injective (sub_eq_zero.1 h13)) (hne γ)
  have hall : ∀ γ, ∃ k : ℂ, ψ γ = k • ψ₀ := fun γ ↦ by
    refine (h4 (ψ γ) (hψ γ).1 (E γ) (hind.ne_zero γ) (hψ γ).2.2.1).2 ?_
    rw [Complex.ofReal_re]
    have h5 := abs_le.1 (hE γ)
    have h6 := abs_le.1 (hE γ₀)
    linarith
  -- two sectors
  obtain ⟨χ, hχ⟩ : ∃ χ : Dual G, χ ≠ 1 := by
    have h5 : 1 < Fintype.card (Dual G) := by
      rw [card_dual]
      exact Fintype.one_lt_card
    have := Fintype.one_lt_card_iff_nontrivial.1 h5
    exact exists_ne 1
  obtain ⟨k, hk⟩ := hall 1
  obtain ⟨k', hk'⟩ := hall (χ, 1)
  have hne : (1 : Dual G × Dual G) ≠ (χ, 1) := fun h ↦ hχ (congrArg Prod.fst h).symm
  have h5 : LinearIndependent ℂ ![ψ 1, ψ (χ, 1)] := by
    have h6 := hind.comp ![1, (χ, 1)] (by
      intro i j hij
      fin_cases i <;> fin_cases j
      exacts [rfl, (hne hij).elim, (hne hij.symm).elim, rfl])
    convert h6 using 1
    funext i
    fin_cases i <;> rfl
  have h6 := LinearIndependent.pair_iff.1 h5 k' (-k) (by
    rw [hk, hk', smul_smul, smul_smul, ← add_smul]
    rw [neg_mul, mul_comm k', add_neg_cancel, zero_smul])
  exact hind.ne_zero (χ, 1) (by rw [hk', h6.1, zero_smul])

end LGT.AbelianPotts

end
