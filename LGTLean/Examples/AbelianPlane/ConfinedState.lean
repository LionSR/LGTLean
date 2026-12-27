/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianGroundState
import LGTLean.Examples.AbelianPlane.PlaneState
import LGTLean.Examples.AbelianStringTension
import LGTLean.Net.OrderedGibbs

/-!
# The infinite plane on the confining side: one gapped state

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v)`, `a, b, J > 0`, for a finite abelian group
`G`, on all states of the links; the last term gives an energy to the charges.

On the confining side the `L × L` torus has one gauge-invariant state of lowest energy, and a gap
(`LGT.AbelianPotts.HasUniqueGroundState`). The property `LGT.AbelianPotts.HasConfinedPlaneState`:

* the expectations of every quasi-local operator in the ground states of the tori converge, as
  `L → ∞`, to those of **one state `ω`** of the C*-algebra of the quasi-local operators on the links
  of the infinite plane;
* `ω` is a ground state of the dynamics of the infinite plane, and in its Hilbert space **the
  Hamiltonian has `0` as a simple eigenvalue and no spectrum in `(0, Δ)`**, `Δ > 0`.

* `LGT.AbelianPotts.hasConfinedPlaneState_of_badDecays`: this holds if chains of bad cells decay in
  the dual random clusters, as they do for every finite abelian group of large enough order and
  `a > λ b` (`LGT.AbelianPotts.exists_badDecays`). The result is a part of
  `LGT.AbelianPotts.exists_phase_diagram`.

*Proof.* In the dual Potts model the ground state is the invariant one of the `|G|` lowest states
of the ordered side. Its means of local operators are those of the state `e^{-L H}`, up to an error
that tends to zero (`LGT.SpaceTime.BadDecays.exists_abs_gibbsMean_sub_le`), and these converge
(`LGT.SpaceTime.BadDecays.hasLocalLimits`). The gap on all states of the torus is
`LGT.AbelianPotts.gap_chargedHamiltonian`, and the general theorem
`ManyBody.ConvergesLocally.exists_gapped_limitState`.

**Not covered.** A rate of the convergence. The theorem does not say that `ω` is the only ground
state of the dynamics of the plane. It does not distinguish the two phases either, since on the
other side there is one gapped state as well (`LGT.AbelianPotts.HasPlaneState`): what distinguishes
them are the energies on the torus and those of static charges.
-/

open Finset Filter ManyBody
open scoped ComplexOrder InnerProductSpace Topology lp Matrix

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement GroupPlane TwistedPotts
open SpaceTime (BadDecays pottsMatrix isHermitian_pottsMatrix gibbsMean)

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### The ground state of the dual model -/

/-- **A real normalized invariant function of the largest eigenvalue.** -/
theorem exists_groundFunction (L : ℕ) [NeZero L] (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ (φ : (ZMod L × ZMod L → Dual G) → ℝ) (x : ℝ), (∀ (k : Dual G) s, φ (fun v ↦ k * s v) = φ s) ∧
      ∑ s, φ s ^ 2 = 1 ∧ pottsMatrix 1 a b *ᵥ (fun s ↦ φ (configEquiv (Dual G) L s)) =
        x • (fun s ↦ φ (configEquiv (Dual G) L s)) ∧
      ∀ i, (isHermitian_pottsMatrix (M := L) (1 : Fin 2 → Dual G) a b).eigenvalues i ≤ x := by
  obtain ⟨i₁, hi₁, ψ, hψ0, hψs, hψH⟩ := exists_lowest_without_flux (G := G) L a hb
  set x := (isHermitian_pottsMatrix (M := L) (1 : Fin 2 → Dual G) a b).eigenvalues i₁
  obtain ⟨f, hf, -, hf0, hfX⟩ := exists_invariant_of_fluxSector (a := a) (b := b) hψs
    (fun h ↦ hψ0 ((LinearEquiv.map_eq_zero_iff _).1 h))
    (by rw [← groupFun_projectionHamiltonian, hψH, map_smul])
  rw [show spaceTwists (1 : Dual G × Dual G) = 1 from spaceTwists_eq_one.2 rfl,
    ← Complex.ofReal_sub, sub_sub_cancel] at hfX
  -- the real or the imaginary part
  obtain ⟨u, hu, hu0, hux⟩ : ∃ u : (ZMod L × ZMod L → Dual G) → ℝ,
      (∀ (k : Dual G) s, u (fun v ↦ k * s v) = u s) ∧ u ≠ 0 ∧
        pottsMatrix 1 a b *ᵥ (fun s ↦ u (configEquiv (Dual G) L s)) =
          x • (fun s ↦ u (configEquiv (Dual G) L s)) := by
    have hre : pottsMatrix 1 a b *ᵥ (fun s ↦ (f (configEquiv (Dual G) L s)).re) =
        x • fun s ↦ (f (configEquiv (Dual G) L s)).re := by
      funext s
      have h1 := congrArg Complex.re (congrFun hfX s)
      simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using h1
    have him : pottsMatrix 1 a b *ᵥ (fun s ↦ (f (configEquiv (Dual G) L s)).im) =
        x • fun s ↦ (f (configEquiv (Dual G) L s)).im := by
      funext s
      have h1 := congrArg Complex.im (congrFun hfX s)
      simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using h1
    by_cases h : (fun s ↦ (f s).re) = 0
    · refine ⟨fun s ↦ (f s).im, fun k s ↦ congrArg Complex.im (hf k s), fun h2 ↦ hf0 ?_, him⟩
      funext s
      exact Complex.ext (congrFun h _) (congrFun h2 _)
    · exact ⟨fun s ↦ (f s).re, fun k s ↦ congrArg Complex.re (hf k s), h, hre⟩
  obtain ⟨c, -, hc⟩ := SpaceTime.exists_normalized hu0
  refine ⟨c • u, x, fun k s ↦ by rw [Pi.smul_apply, Pi.smul_apply, hu], ?_, ?_, hi₁⟩
  · rw [← hc]
    exact sum_congr rfl fun s _ ↦ sq _
  · change pottsMatrix 1 a b *ᵥ (c • fun s ↦ u (configEquiv (Dual G) L s)) =
      x • (c • fun s ↦ u (configEquiv (Dual G) L s))
    rw [Matrix.mulVec_smul, hux, smul_comm]

/-- The energy of the level of the gauge theory that belongs to such a function. -/
theorem gaugeHamiltonian_level_of_mulVec {a b x : ℝ} {φ : (ZMod L × ZMod L → Dual G) → ℝ}
    (hx : pottsMatrix 1 a b *ᵥ (fun s ↦ φ (configEquiv (Dual G) L s)) =
      x • (fun s ↦ φ (configEquiv (Dual G) L s))) :
    gaugeHamiltonian a b (level (1 : Dual G × Dual G) φ) =
      (((2 * a + b) * L ^ 2 - x : ℝ) : ℂ) • level (1 : Dual G × Dual G) φ := by
  have h1 : hamiltonian (1 : Dual G × Dual G) (a : ℂ) (b : ℂ) (fun s ↦ (φ s : ℂ)) =
      (((2 * a + b) * L ^ 2 - x : ℝ) : ℂ) • fun s ↦ (φ s : ℂ) := by
    funext t
    obtain ⟨s, rfl⟩ := (configEquiv (Dual G) L).surjective t
    have h2 := pottsMatrix_mulVec (1 : Dual G × Dual G) a b (fun s ↦ (φ s : ℂ)) s
    rw [show spaceTwists (1 : Dual G × Dual G) = 1 from spaceTwists_eq_one.2 rfl] at h2
    have h3 : ((pottsMatrix (1 : Fin 2 → Dual G) a b).map ((↑) : ℝ → ℂ) *ᵥ
        fun s ↦ (φ (configEquiv (Dual G) L s) : ℂ)) s =
          ((x * φ (configEquiv (Dual G) L s) : ℝ) : ℂ) := by
      have h4 := congrArg (fun y : ℝ ↦ (y : ℂ)) (congrFun hx s)
      simpa [Matrix.mulVec, dotProduct] using h4
    rw [h3] at h2
    rw [Pi.smul_apply, smul_eq_mul]
    push_cast at h2 ⊢
    linear_combination h2
  rw [← gaugeHamiltonianLinear_apply, level, map_smul, gaugeHamiltonianLinear_apply,
    gaugeHamiltonian_dualMap, h1, map_smul, smul_comm]

theorem dot_level_self {φ : (ZMod L × ZMod L → Dual G) → ℝ}
    (hφ : ∀ (k : Dual G) s, φ (fun v ↦ k * s v) = φ s) (h : ∑ s, φ s ^ 2 = 1) :
    dot (level (1 : Dual G × Dual G) φ) (level 1 φ) = 1 := by
  have h1 : dot (fun s ↦ (φ s : ℂ)) (fun s ↦ (φ s : ℂ)) = 1 := by
    have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) h
    push_cast at h2
    rw [← h2]
    exact sum_congr rfl fun s _ ↦ by simp only [Complex.conj_ofReal, sq]
  have h2 : (fun s ↦ (φ s : ℂ)) ∈ invariant (Dual G) L L := fun k s ↦
    congrArg ((↑) : ℝ → ℂ) (hφ k s)
  rw [level, dot_smul_smul, dot_dualMap 1 _ h2, h1, mul_one, level_factor]

omit [NeZero L] in
/-- **The ground states look like the states `e^{-L H}` locally.** -/
theorem tendsToGibbs_of_badDecays [Nontrivial (Dual G)] {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (H : BadDecays (Dual G) 2 (Fintype.card (Dual G)) α β t) {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop) {φ : ∀ n, (ZMod (L n) × ZMod (L n) → Dual G) → ℝ} {x : ℕ → ℝ}
    (hφ : ∀ n (k : Dual G) s, φ n (fun v ↦ k * s v) = φ n s) (hφ1 : ∀ n, ∑ s, φ n s ^ 2 = 1)
    (hx : ∀ n, pottsMatrix 1 (α * Real.exp t) (β * Real.exp (-t)) *ᵥ
      (fun s ↦ φ n (configEquiv (Dual G) (L n) s)) =
        x n • (fun s ↦ φ n (configEquiv (Dual G) (L n) s)))
    (htop : ∀ n i, (isHermitian_pottsMatrix (M := L n) (1 : Fin 2 → Dual G) (α * Real.exp t)
      (β * Real.exp (-t))).eigenvalues i ≤ x n) :
    TendsToGibbs (α * Real.exp t) (β * Real.exp (-t)) φ := fun r ε hε ↦ by
  obtain ⟨M₀, h⟩ := H.exists_abs_gibbsMean_sub_le (by norm_num) hα hβ r hε
  filter_upwards [hL.eventually_ge_atTop M₀] with n hn F u h0 h1 _ hu
  refine le_trans (le_of_eq ?_) (h (L n) hn (fun s ↦ F (configEquiv (Dual G) (L n) s))
    ((configEquiv (Dual G) (L n)).symm u) ![(middle (L n)).1, (middle (L n)).2]
      (fun s ↦ φ n (configEquiv (Dual G) (L n) s)) (x n) (fun s ↦ h0 _) (fun s ↦ h1 _)
        (fun v hv ↦ ?_) (fun k s ↦ hφ n k (configEquiv (Dual G) (L n) s)) ?_ (hx n) (htop n))
  · congr 2
    symm
    refine Fintype.sum_equiv (configEquiv (Dual G) (L n)) _ _ fun s ↦ ?_
    have h2 : configEquiv (Dual G) (L n) (s * (configEquiv (Dual G) (L n)).symm u) =
        configEquiv (Dual G) (L n) s * u := by
      funext p
      rw [Pi.mul_apply, configEquiv_apply, Pi.mul_apply, configEquiv_apply]
      exact congrArg _ (congrFun ((configEquiv (Dual G) (L n)).apply_symm_apply u) p)
    rw [h2]
  · -- near the middle
    by_contra! hcon
    refine hv (hu (v 0, v 1) ?_)
    obtain ⟨i, hi⟩ := hcon
    rw [planeVertex_eq]
    fin_cases i
    · exact .inl hi
    · exact .inr hi
  · rw [← hφ1 n]
    exact Fintype.sum_equiv (configEquiv (Dual G) (L n)) _ _ fun s ↦ (sq _).symm

/-! ### The state of the plane -/

variable (G) in
/-- **The infinite plane with one ground state on each torus**: the ground states of the tori
converge to one state with a gap. See the module docstring. -/
def HasConfinedPlaneState (a b J : ℝ) : Prop :=
  ∃ (Δ : ℝ) (L₀ : ℕ) (ψ : ∀ n : ℕ, (TorusLink (L₀ + n + 1) (L₀ + n + 1) → G) → ℂ)
    (e : ℕ → ℝ) (ω : quasiLocalStarAlgebra 𝔼 G →ₚ[ℂ] ℂ), 0 < Δ ∧
    (∀ n, ψ n ∈ gaugeInvariant G (L₀ + n + 1) (L₀ + n + 1) ∧ dot (ψ n) (ψ n) = 1 ∧
      gaugeHamiltonian a b (ψ n) = (e n : ℂ) • ψ n) ∧
    (∀ n, ∀ f ∈ gaugeInvariant G (L₀ + n + 1) (L₀ + n + 1), f ≠ 0 → ∀ x : ℝ,
      gaugeHamiltonian a b f = (x : ℂ) • f → e n ≤ x ∧ (x < e n + Δ → ∃ c : ℂ, f = c • ψ n)) ∧
    (∀ X : quasiLocalStarAlgebra 𝔼 G,
      Tendsto (fun n ↦ ⟪onPlane (ψ n), X.val (onPlane (ψ n))⟫_ℂ) atTop (𝓝 (ω X))) ∧
    IsGappedState (isDecayingPotential_plane a b J) ω Δ

/-- The lowest gauge-invariant states, as functions of the links. -/
theorem HasUniqueGroundState.exists_function {a b : ℝ} (H : HasUniqueGroundState G a b) :
    ∃ g : ℝ, 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ (E₀ : ℝ) (ψ : (TorusLink L L → G) → ℂ), ψ ≠ 0 ∧ ψ ∈ gaugeInvariant G L L ∧
        gaugeHamiltonian a b ψ = (E₀ : ℂ) • ψ ∧ ∀ f ∈ gaugeInvariant G L L, f ≠ 0 → ∀ x : ℝ,
          gaugeHamiltonian a b f = (x : ℂ) • f → E₀ ≤ x ∧ (x < E₀ + g → ∃ c : ℂ, f = c • ψ) := by
  obtain ⟨g, hg, L₀, h⟩ := H
  refine ⟨g, hg, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E₀, ψ, h1, h2, h3, h4⟩ := h L hL
  refine ⟨E₀, groupFun G _ _ ψ, fun h ↦ h1 ((LinearEquiv.map_eq_zero_iff _).1 h),
    mem_physical_iff.1 h2, ?_, fun f hf hf0 x hx ↦ ?_⟩
  · rw [← groupFun_projectionHamiltonian, h3, map_smul]
  · obtain ⟨φ, rfl⟩ := (groupFun G (ZMod L × ZMod L) (TorusLink L L)).surjective f
    have h5 := h4 φ (mem_physical_iff.2 hf) x (fun h ↦ hf0 (by rw [h, map_zero]))
      ((groupFun G (ZMod L × ZMod L) (TorusLink L L)).injective (by
        rw [groupFun_projectionHamiltonian, hx, map_smul]))
    rw [Complex.ofReal_re] at h5
    exact ⟨h5.1, fun h ↦ (h5.2 h).imp fun c hc ↦ by rw [hc, map_smul]⟩

/-- **The infinite plane on the confining side.** See the module docstring. -/
theorem hasConfinedPlaneState_of_badDecays [Nontrivial G] {a b s J : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) (H : BadDecays (Dual G) 2 (Fintype.card (Dual G)) (s * b) (s * b)
      (Real.log (a / b) / 2)) (hJ : 0 < J) : HasConfinedPlaneState G a b J := by
  have : Nontrivial (Dual G) := Fintype.one_lt_card_iff_nontrivial.1 (by
    rw [card_dual]
    exact Fintype.one_lt_card)
  obtain ⟨g, hg, L₂, hU⟩ := (hasUniqueGroundState_of_badDecays' ha hb hs H).exists_function
  obtain ⟨σ, -, L₁, hT⟩ := hasStringTension_of_badDecays ha hb hs H
  set L₀ := max L₂ L₁ with hL₀
  have hsb : 0 < s * b := mul_pos hs hb
  set t := Real.log (a / b) / 2 with ht
  have ht2 : Real.exp t * Real.exp t = a / b := by
    rw [← Real.exp_add, ht, add_halves, Real.exp_log (div_pos ha hb)]
  set r := s * Real.exp (-t) with hr
  have hr0 : 0 < r := mul_pos hs (Real.exp_pos _)
  have hu : s * b * Real.exp t = r * a := by
    have h7 : a = b * (Real.exp t * Real.exp t) := by rw [ht2]; field_simp
    rw [hr, h7, Real.exp_neg]
    field_simp
  have hw : s * b * Real.exp (-t) = r * b := by rw [hr]; ring
  -- the functions of the dual model
  choose φ x hφ hφ1 hφx htop using fun n : ℕ ↦
    exists_groundFunction (G := G) (L₀ + n + 1) (r * a) (mul_pos hr0 hb).le
  have hL : Tendsto (fun n ↦ L₀ + n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ L₀ + n + 1) tendsto_id
  have hgibbs : TendsToGibbs (r * a) (r * b) φ := by
    have h1 := tendsToGibbs_of_badDecays hsb hsb H hL hφ hφ1 (x := x)
    rw [hu, hw] at h1
    exact h1 hφx htop
  have hlim := H.hasLocalLimits (by norm_num) hsb hsb
  rw [hu, hw] at hlim
  -- the levels
  set ψ : ∀ n : ℕ, (TorusLink (L₀ + n + 1) (L₀ + n + 1) → G) → ℂ :=
    fun n ↦ level (1 : Dual G × Dual G) (φ n) with hψ
  have hmul : ∀ {L : ℕ} [NeZero L] (f : (TorusLink L L → G) → ℂ),
      gaugeHamiltonian ((r * a : ℝ) : ℂ) ((r * b : ℝ) : ℂ) f = (r : ℂ) • gaugeHamiltonian a b f :=
    fun f ↦ by
      funext g
      simp only [gaugeHamiltonian, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  set e : ℕ → ℝ := fun n ↦ ((2 * (r * a) + r * b) * ((L₀ + n + 1 : ℕ) : ℝ) ^ 2 - x n) / r with he
  have hψi : ∀ n, ψ n ∈ gaugeInvariant G (L₀ + n + 1) (L₀ + n + 1) := fun n ↦
    (Submodule.smul_mem _ _ (dualMap_mem_fluxSector 1 _) :
      ψ n ∈ fluxSector (L₀ + n + 1) (L₀ + n + 1) (1 : Dual G × Dual G)).1
  have hψ1 : ∀ n, dot (ψ n) (ψ n) = 1 := fun n ↦ dot_level_self (hφ n) (hφ1 n)
  have hψ0 : ∀ n, ψ n ≠ 0 := fun n h ↦ by
    have h1 := hψ1 n
    rw [h] at h1
    simp [dot] at h1
  have hψe : ∀ n, gaugeHamiltonian a b (ψ n) = (e n : ℂ) • ψ n := fun n ↦ by
    have h1 := gaugeHamiltonian_level_of_mulVec (hφx n)
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    have h3 := congrArg ((r : ℂ)⁻¹ • ·) ((hmul _).symm.trans h1)
    simp only [smul_smul, inv_mul_cancel₀ hr', one_smul] at h3
    rw [h3, he]
    congr 1
    push_cast
    field_simp
  -- they are the ground states
  have hlow : ∀ n, ∀ f ∈ gaugeInvariant G (L₀ + n + 1) (L₀ + n + 1), f ≠ 0 → ∀ y : ℝ,
      gaugeHamiltonian a b f = (y : ℂ) • f → e n ≤ y ∧ (y < e n + g → ∃ c : ℂ, f = c • ψ n) :=
    fun n f hf hf0 y hy ↦ by
      obtain ⟨E₀, ψ₀, h1, h2, h3, h4⟩ := hU (L₀ + n + 1) (by omega)
      -- the lowest energy is one of the dual model without a twist
      have h5 : e n ≤ E₀ := by
        obtain ⟨E, ⟨ψ', hψ'0, hψ's, hψ'H⟩, -, h6⟩ := hT (L₀ + n + 1) (by omega)
        obtain ⟨φ', hφ'⟩ := (groupFun G (ZMod (L₀ + n + 1) × ZMod (L₀ + n + 1))
          (TorusLink (L₀ + n + 1) (L₀ + n + 1))).surjective ψ₀
        have h7 := (h6 φ' (mem_physical_iff.2 (by rw [hφ']; exact h2)) E₀
          (fun h ↦ h1 (by rw [← hφ', h, map_zero]))
          ((groupFun G (ZMod (L₀ + n + 1) × ZMod (L₀ + n + 1))
          (TorusLink (L₀ + n + 1) (L₀ + n + 1))).injective (by
            rw [groupFun_projectionHamiltonian, hφ', h3, map_smul, hφ']))).1
        rw [Complex.ofReal_re] at h7
        refine le_trans ?_ h7
        obtain ⟨i, hi⟩ := exists_eigenvalue_of_fluxSector (a := r * a) (b := r * b) hψ's
          (fun h ↦ hψ'0 ((LinearEquiv.map_eq_zero_iff _).1 h)) (z := r * E) (by
            rw [hmul, ← groupFun_projectionHamiltonian, hψ'H, map_smul, smul_smul])
        rw [show spaceTwists (1 : Dual G × Dual G) = 1 from spaceTwists_eq_one.2 rfl,
          ← Complex.ofReal_mul] at hi
        rw [he]
        beta_reduce
        rw [div_le_iff₀ hr0, mul_comm E, Complex.ofReal_injective hi]
        exact sub_le_sub_left (htop n i) _
      obtain ⟨h6, h7⟩ := h4 (ψ n) (hψi n) (hψ0 n) (e n) (hψe n)
      have h8 : e n = E₀ := le_antisymm h5 h6
      obtain ⟨c, hc⟩ := h7 (by linarith)
      have hc0 : c ≠ 0 := fun h ↦ hψ0 n (by rw [hc, h, zero_smul])
      obtain ⟨h9, h10⟩ := h4 f hf hf0 y hy
      rw [h8]
      refine ⟨h9, fun h ↦ ?_⟩
      obtain ⟨c', hc'⟩ := h10 h
      exact ⟨c' * c⁻¹, by rw [hc, smul_smul, inv_mul_cancel_right₀ hc0, hc']⟩
  have hD : 0 < min g J := lt_min hg hJ
  have hgap : ∀ n, ∀ f : (TorusLink (L₀ + n + 1) (L₀ + n + 1) → G) → ℂ, dot (ψ n) f = 0 →
      (e n + min g J) * ∑ g, ‖f g‖ ^ 2 ≤ (dot f (chargedHamiltonian a b J f)).re := fun n f hf ↦ by
    have h1 := gap_chargedHamiltonian (E := e n) (B := e n + g) ha.le hb.le hJ.le
      (fun f hf hf0 y hy ↦ (hlow n f hf hf0 y hy).1) (ψ := fun _ : Unit ↦ ψ n) (ε := fun _ ↦ e n)
      (fun _ ↦ ⟨hψi n, hψe n⟩) (fun f hf y hy hlt ↦ by
        by_cases hf0 : f = 0
        · rw [hf0]
          exact Submodule.zero_mem _
        · obtain ⟨c, hc⟩ := (hlow n f hf hf0 y hy).2 hlt
          rw [hc]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)) (f := f) fun _ ↦ hf
    rwa [min_add_add_left] at h1
  have hind : ∀ S₀, ∀ X ∈ (configNet 𝔼 G).region S₀, ∃ z : ℂ,
      Tendsto (fun n ↦ ⟪onPlane (ψ n), X (onPlane (ψ n))⟫_ℂ) atTop (𝓝 z) := fun S₀ X hX ↦ by
    obtain ⟨z, hz⟩ := exists_tendsto_inner hlim hL (φ := fun n _ ↦ φ n)
      (fun n _ k s ↦ congrArg ((↑) : ℝ → ℂ) (hφ n k s)) (fun _ ↦ hgibbs) S₀ hX
    exact ⟨z, by simpa using hz 1 1⟩
  have hmain := exists_isGappedState_of_gap (G := G) (ν := Unit) (J := J) hD hL
    (ψ := fun n _ ↦ ψ n) (e := fun n _ ↦ e n) (fun n _ ↦ hψi n)
    (fun n _ _ ↦ by rw [hψ1, ite_eq_left (Subsingleton.elim _ _)]) (fun n _ ↦ hψe n)
    (fun D' hD' ↦ .of_forall fun n f hf _ ↦ (mul_le_mul_of_nonneg_right (by linarith)
      (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hgap n f (hf ())))
    fun S₀ X hX ↦ (hind S₀ X hX).imp fun z hz _ _ ↦ by simpa using hz
  obtain ⟨ω, hω, hgapω⟩ := hmain
  refine ⟨min g J, L₀, ψ, e, ω, hD, fun n ↦ ⟨hψi n, hψ1 n, hψe n⟩, fun n f hf hf0 y hy ↦
    ⟨(hlow n f hf hf0 y hy).1, fun h ↦ (hlow n f hf hf0 y hy).2 (h.trans_le
      (add_le_add_right (min_le_left _ _) _))⟩, fun X ↦ ?_, hgapω⟩
  simpa using hω X () ()

end LGT.AbelianPotts

end
