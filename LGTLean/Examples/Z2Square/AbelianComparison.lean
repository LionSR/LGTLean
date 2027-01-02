/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianOrderEnds
import LGTLean.Examples.AbelianPlane.Gap
import LGTLean.Examples.Z2Square.CriticalPoint
import LGTLean.Examples.Z2Square.HiggsPhases

/-!
# The critical coupling of the general theorem for the group `ℤ₂`

In `LGTLean/Examples/AbelianTopologicalOrder.lean` the gauge theory of a finite abelian group is
considered with the Hamiltonian `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, where `P_e` projects onto the
states without electric flux on the link `e` and `Q_p` onto those without magnetic flux through
the plaquette `p`. For `ℤ₂` one has `1 - X_e = 2 (1 - P_e)` and `1 - W_p = 2 (1 - Q_p)`. For this
group topological order in the sense of `LGTLean/Examples/AbelianTopologicalOrder.lean` at the
couplings `2κ` and `2b` of the projections is equivalent to that of
`LGTLean/Examples/Z2Square/TopologicalOrder.lean` for `κ Σ_e (1 - X_e) - b Σ_p W_p`.
Both definitions ask for constants `c, g > 0` and `C` such that on all large `L × L` tori there are
four independent eigenvectors, one in each sector of the electric flux, with energies that differ
by at most `C e^{-c L}`, respectively `C L e^{-c L}`, and all gauge-invariant eigenvectors with an
energy below the lowest one plus `g` are combinations of them. The general definition asks in
addition that local operators do not distinguish these states.

* `LGT.Z2.exists_abelian_topologicalOrder_iff`: with one number `l`, topological order in either
  sense is equivalent to `κ < l b/2`. So **for `ℤ₂` the critical couplings of
  `LGT.AbelianPotts.exists_criticalCoupling_iff` and of `LGT.Z2.exists_topologicalOrder_iff` are
  the same point**, `a_c = (l/2) b'` for the couplings `a = 2κ` and `b' = 2b` of the projections,
  and there is no topological order at this point.

The two critical points are found by different methods, that of `LGT.AbelianPotts` from the
exploration of random clusters and that of `LGT.Z2` from the inequalities for Ising spins.
-/

open Matrix (signOn)
open Finset Filter
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

/-! ### The trivial flux sector has the lowest energy -/

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TwistedPotts ManyBody

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- **The sector without electric flux has the lowest energy**: if the states `ψ_γ` are eigenvectors
in the sectors `γ` with the energies `E_γ`, and every gauge-invariant eigenvector with an energy
below `E_1` is a combination of them, then `⟨f, H f⟩ ≥ E_1 ⟨f, f⟩` for all gauge-invariant `f`. -/
theorem lowest_trivial_sector {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ψ : Dual G × Dual G → (TorusLink L L → G) → ℂ} {E : Dual G × Dual G → ℝ}
    (hψ : ∀ γ, ψ γ ∈ fluxSector L L γ ∧ gaugeHamiltonian a b (ψ γ) = (E γ : ℂ) • ψ γ)
    (hgap : ∀ f ∈ gaugeInvariant G L L, ∀ x : ℝ, f ≠ 0 → gaugeHamiltonian a b f = (x : ℂ) • f →
      x < E 1 → f ∈ Submodule.span ℂ (Set.range ψ)) {f : (TorusLink L L → G) → ℂ}
    (hf : f ∈ gaugeInvariant G L L) :
    E 1 * ∑ g, ‖f g‖ ^ 2 ≤ (dot f (gaugeHamiltonian a b f)).re := by
  set act : G × G → (TorusLink L L → G) → TorusLink L L → G :=
    fun w g ↦ windingLoop 0 0 w.1 w.2 * g with hact
  obtain ⟨h1, h2⟩ := dot_orbitMean_le ha hb
    (fun w : G × G ↦ (windingLoop 0 0 w.1 w.2 : TorusLink L L → G))
    (fun w ↦ flux_windingLoop 0 0 w.1 w.2) f
  set F : (TorusLink L L → G) → ℂ := fun g ↦ (orbitMean act f g : ℂ) with hF
  -- the mean is in the trivial sector
  have hFsec : F ∈ fluxSector L L 1 := by
    refine ⟨fun k g ↦ ?_, fun x y g ↦ ?_⟩
    · have h3 : orbitMean act f (gaugeAct (Λ := rectangularTorus L L) k g) =
          orbitMean act f g := by
        unfold orbitMean
        congr 2
        refine sum_congr rfl fun w _ ↦ ?_
        have h4 : act w (gaugeAct (Λ := rectangularTorus L L) k g) =
            gaugeAct (Λ := rectangularTorus L L) k (act w g) := by
          simp only [hact]
          rw [gaugeAct_eq_mul, gaugeAct_eq_mul k (_ * g), mul_left_comm]
        rw [h4, hf]
      exact congrArg (fun x : ℝ ↦ (x : ℂ)) h3
    · have h3 : orbitMean act f (windingLoop 0 0 x y * g) = orbitMean act f g := by
        refine orbitMean_act (act := act) f (k := (x, y)) (m := Equiv.mulRight (x, y))
          (fun w z ↦ ?_) g
        change windingLoop 0 0 w.1 w.2 * (windingLoop 0 0 x y * z) =
          windingLoop 0 0 (w.1 * x) (w.2 * y) * z
        rw [← mul_assoc, windingLoop_mul]
      rw [Prod.fst_one, Prod.snd_one, one_chr, one_chr, one_mul, one_mul]
      exact congrArg (fun x : ℝ ↦ (x : ℂ)) h3
  rw [← h2]
  refine le_trans ?_ h1
  -- the lowest state of the trivial sector
  have hcharged : ∀ f ∈ fluxSector L L (1 : Dual G × Dual G),
      chargedHamiltonian a b ((0 : ℝ) : ℂ) f = gaugeHamiltonian a b f := fun f hf ↦
    chargedHamiltonian_of_mem_gaugeInvariant _ _ _ hf.1
  by_cases hF0 : F = 0
  · change E 1 * ∑ g, ‖F g‖ ^ 2 ≤ (dot F (gaugeHamiltonian a b F)).re
    rw [hF0]
    simp [dot]
  obtain ⟨E₀, f₀, h3, h4, h5, h6⟩ := exists_lowest_chargedHamiltonian a b 0
    (fluxSector L L (1 : Dual G × Dual G)) (fun f hf ↦ by
      rw [hcharged f hf]
      obtain ⟨φ, -, rfl⟩ := exists_dualMap_eq hf
      rw [gaugeHamiltonian_dualMap]
      exact dualMap_mem_fluxSector _ _) (fun h ↦ hF0 ((Submodule.eq_bot_iff _).1 h F hFsec))
  rw [hcharged f₀ h3] at h5
  have h7 := h6 F hFsec
  rw [hcharged F hFsec] at h7
  refine (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans h7
  by_contra h8
  obtain ⟨c, hc⟩ := eq_smul_of_mem_span (fun γ ↦ (hψ γ).1) h3
    (hgap f₀ h3.1 E₀ h4 h5 (not_le.1 h8))
  have h9 : (E₀ : ℂ) • f₀ = (E 1 : ℂ) • f₀ := by
    rw [← h5]
    conv_lhs => rw [hc]
    rw [← gaugeHamiltonianLinear_apply, map_smul, gaugeHamiltonianLinear_apply, (hψ 1).2,
      smul_comm, ← hc]
  have h10 := smul_left_injective ℂ h4 h9
  exact h8 (Complex.ofReal_injective h10).ge

/-- The eigenvalues of nonzero gauge-invariant eigenvectors are real. -/
theorem im_eq_zero_of_eigenvector {a b : ℝ} {f : (TorusLink L L → G) → ℂ}
    (hf : f ∈ gaugeInvariant G L L) (hf0 : f ≠ 0) {z : ℂ}
    (hz : gaugeHamiltonian a b f = z • f) : z = (z.re : ℂ) := by
  have h1 := dot_chargedHamiltonian a b 0 f f
  rw [chargedHamiltonian_of_mem_gaugeInvariant _ _ _ hf, hz, dot_smul_right] at h1
  have h2 : dot (z • f) f = (starRingEnd ℂ) z * dot f f := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]
  rw [h2] at h1
  exact (Complex.conj_eq_iff_re.1 (mul_right_cancel₀ (fun h ↦ hf0 (dot_self_eq_zero h)) h1)).symm

/-- **The energies of the gauge-invariant states** are real and at least the energy `E_1` without
electric flux, if the `ψ_γ` are eigenvectors in the sectors `γ` and every gauge-invariant
eigenvector with an energy below `E_1` is a combination of them. -/
theorem energy_ge_of_levels {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ψ : Dual G × Dual G → TorusState G L L} {E : Dual G × Dual G → ℝ}
    (hψ : ∀ γ, groupFun G _ _ (ψ γ) ∈ fluxSector L L γ ∧
      projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b (ψ γ) =
        (E γ : ℂ) • ψ γ)
    (hgap : ∀ φ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical,
      ∀ z : ℂ, φ ≠ 0 → projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ =
        z • φ → z.re < E 1 → φ ∈ Submodule.span ℂ (Set.range ψ)) {φ : TorusState G L L}
    (hφ : φ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical)
    (hφ0 : φ ≠ 0) {z : ℂ}
    (hz : projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ = z • φ) :
    z = (z.re : ℂ) ∧ E 1 ≤ z.re := by
  set F := groupFun G (ZMod L × ZMod L) (TorusLink L L) with hF
  have hH : ∀ φ, F (projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ) =
      gaugeHamiltonian a b (F φ) := groupFun_projectionHamiltonian _ _
  have h4 : F φ ∈ gaugeInvariant G L L := mem_physical_iff.1 hφ
  have h5 : F φ ≠ 0 := fun h ↦ hφ0 (F.map_eq_zero_iff.1 h)
  have h6 : gaugeHamiltonian a b (F φ) = z • F φ := by rw [← hH, hz, map_smul]
  have h7 := im_eq_zero_of_eigenvector h4 h5 h6
  refine ⟨h7, ?_⟩
  have h8 := lowest_trivial_sector (ψ := fun γ ↦ F (ψ γ)) (E := E) ha hb
    (fun γ ↦ ⟨(hψ γ).1, by rw [← hH, (hψ γ).2, map_smul]⟩) (fun f hf x hf0 hx hlt ↦ by
      have h9 := hgap (F.symm f) (mem_physical_iff.2 (by
        rw [← hF, LinearEquiv.apply_symm_apply]
        exact hf)) x (fun h ↦ hf0 (F.symm.map_eq_zero_iff.1 h)) (F.injective (by
          rw [hH, map_smul, LinearEquiv.apply_symm_apply, hx])) (by rwa [Complex.ofReal_re])
      have h10 := Submodule.mem_map_of_mem (f := F.toLinearMap) h9
      rw [Submodule.map_span, ← Set.range_comp] at h10
      have h11 : F.toLinearMap (F.symm f) = f := F.apply_symm_apply f
      rw [h11] at h10
      exact h10) h4
  rw [h6, dot_smul_right, dot_self_eq, h7, ← Complex.ofReal_mul, Complex.ofReal_re] at h8
  exact le_of_mul_le_mul_right h8 (sum_sq_pos h5)

end LGT.AbelianPotts

namespace LGT.Z2

open GroupElement AbelianDuality AbelianPotts ProductVacuum

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

/-- The two notations for the wave function of a state agree for the group `ℤ₂`. -/
theorem groupFun_eq_linkFun (φ : 𝓗) :
    groupFun ℤˣ (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) φ = linkFun φ := rfl

/-- Two expressions for the Hamiltonian `κ Σ_e (1 - X_e) - b Σ_p W_p` of the gauge theory on the
torus. -/
theorem couplings_eq_gaugeHam (κ b : ℝ) : (couplings (L := L) κ b).interaction.hamiltonian =
    gaugeHam (squareTorus L) (fun v ↦ ⟨v, squarePlaquette v⟩) κ b := by
  rw [hamiltonian_eq]

/-- `κ Σ_e (1 - X_e) - b Σ_p W_p` is the Hamiltonian of the projections with the couplings `2κ` and
`2b`, minus the constant `b L²`. -/
theorem linkFun_couplings (κ b : ℝ) (φ : 𝓗) :
    linkFun ((couplings (L := L) κ b).interaction.hamiltonian φ) =
      gaugeHamiltonian ((2 * κ : ℝ) : ℂ) ((2 * b : ℝ) : ℂ) (linkFun φ) -
        ((b * L ^ 2 : ℝ) : ℂ) • linkFun φ := by
  have h2 : (Fintype.card ℤˣ : ℂ) = 2 := by norm_num [show Fintype.card ℤˣ = 2 from rfl]
  funext g
  rw [couplings_eq_gaugeHam, linkFun_gaugeHam, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    gaugeHamiltonian, h2]
  have h3 : ∀ e : (ZMod L × ZMod L) × Bool, linkFun φ g - (2 : ℂ)⁻¹ *
      ∑ h, linkFun φ (Function.update g e h) =
        2⁻¹ * (linkFun φ g - linkFun φ (g * signOn {e})) := fun e ↦ by
    have h4 : ∑ h, linkFun φ (Function.update g e h) =
        linkFun φ (Function.update g e (g e)) + linkFun φ (Function.update g e (-g e)) := by
      rw [show (univ : Finset ℤˣ) = {g e, -g e} by
        rcases Int.units_eq_one_or (g e) with h | h <;> rw [h] <;> decide,
        sum_pair (by rcases Int.units_eq_one_or (g e) with h | h <;> rw [h] <;> decide)]
    have h5 : g * signOn {e} = Function.update g e (-g e) := funext fun e' ↦ by
      by_cases he : e' = e
      · subst he
        simp [signOn]
      · simp [signOn, he]
    rw [h4, Function.update_eq_self, h5]
    ring
  have h6 : ∀ p : ZMod L × ZMod L, (linkFun φ g -
      if flux (torusPlaquettes L L) g p = 1 then linkFun φ g else 0) =
        2⁻¹ * (linkFun φ g - (((signs (plaqLinks (squareTorus L)
          (fun v ↦ ⟨v, squarePlaquette v⟩) p) g : ℤˣ) : ℤ) : ℂ) * linkFun φ g) := fun p ↦ by
    have h7 : signs (plaqLinks (squareTorus L) (fun v ↦ ⟨v, squarePlaquette v⟩) p) g =
        flux (torusPlaquettes L L) g p := by
      rw [flux_torus, ← holonomy_squarePlaquette]
      exact (holonomy_eq_signs (squareTorus L) (squarePlaquette p) g).symm
    rw [h7]
    rcases Int.units_eq_one_or (flux (torusPlaquettes L L) g p) with h | h
    · rw [h]
      simp
    · rw [h, ite_eq_right (by decide)]
      push_cast
      ring
  simp only [h3, h6, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- The gauge-invariant states are the same for the sign representation and the regular
representation. -/
theorem physical_iff (φ : 𝓗) : φ ∈ (system (L := L)).physical ↔
    φ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ ℤˣ) (rectangularTorus L L)).physical := by
  rw [AbelianPotts.mem_physical_iff, groupFun_eq_linkFun]
  exact mem_physical_iff_linkFun (squareTorus L)

/-- The character of `ℤˣ` with the label `s`. -/
def dualSign (s : ℤˣ) : Dual ℤˣ where
  toFun a := ((signPairing s a.toMul : ℤ) : ℂ)
  map_zero_eq_one' := by simp [signPairing]
  map_add_eq_mul' a b := by
    rw [toMul_add, signPairing_mul_right]
    push_cast
    rfl

/-- The value of the character with the label `s` at `a`. -/
theorem chr_dualSign (s a : ℤˣ) : chr (dualSign s) a = ((signPairing s a : ℤ) : ℂ) := rfl

/-- Every character of `ℤ₂` has exactly one label `s = ±1`. -/
theorem dualSign_bijective : Function.Bijective dualSign := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun s s' h ↦ ?_, card_dual.symm⟩
  have h1 := congrArg (fun χ ↦ chr χ (-1)) h
  simp only [chr_dualSign, Int.cast_inj, Units.val_inj] at h1
  clear h
  revert s s'
  unfold signPairing
  decide

/-- The labels of the sectors. -/
def sectorEquiv : ℤˣ × ℤˣ ≃ Dual ℤˣ × Dual ℤˣ :=
  (Equiv.ofBijective _ dualSign_bijective).prodCongr (Equiv.ofBijective _ dualSign_bijective)

theorem sectorEquiv_one : sectorEquiv 1 = 1 := by
  have h1 : dualSign 1 = 1 := DFunLike.ext _ _ fun a ↦ by
    change ((signPairing 1 a.toMul : ℤ) : ℂ) = 1
    simp [signPairing]
  exact Prod.ext h1 h1

/-- The sectors of the 't Hooft loops are the sectors of the electric flux. -/
theorem mem_fluxSector_iff {φ : 𝓗} (hφ : φ ∈ (system (L := L)).physical) (s : ℤˣ × ℤˣ) :
    linkFun φ ∈ fluxSector L L (sectorEquiv s) ↔
      ∀ w, tHooftLoop L w φ = ((sectorSign s w : ℤ) : ℂ) • φ := by
  have h0 : linkFun φ ∈ gaugeInvariant ℤˣ L L :=
    AbelianPotts.mem_physical_iff.1 ((physical_iff φ).1 hφ)
  have h1 : ∀ (w : ℤˣ × ℤˣ) (g : (ZMod L × ZMod L) × Bool → ℤˣ),
      linkFun (tHooftLoop L w φ) g = linkFun φ (AbelianDuality.windingLoop 0 0 w.1 w.2 * g) :=
    fun w g ↦ by
      have h2 : (AbelianDuality.windingLoop 0 0 w.1 w.2 : (ZMod L × ZMod L) × Bool → ℤˣ) =
          windingConfig w := by
        funext ⟨⟨x, y⟩, i⟩
        cases i <;> rfl
      rw [h2, mul_comm]
      exact configBasis_repr_flipOp _ _ _
  have h2 : ∀ w : ℤˣ × ℤˣ, chr (sectorEquiv s).1 w.1 * chr (sectorEquiv s).2 w.2 =
      ((sectorSign s w : ℤ) : ℂ) := fun w ↦ by
    change ((signPairing s.1 w.1 : ℤ) : ℂ) * ((signPairing s.2 w.2 : ℤ) : ℂ) = _
    rw [sectorSign]
    push_cast
    rfl
  constructor
  · intro h w
    refine linkFun_injective (funext fun g ↦ ?_)
    rw [h1, h.2 w.1 w.2 g, h2 w]
    simp [linkFun]
  · intro h
    refine ⟨h0, fun a b g ↦ ?_⟩
    have h3 := congrFun (congrArg linkFun (h (a, b))) g
    rw [h1] at h3
    rw [h3, h2 (a, b)]
    simp [linkFun]

/-- A state is an eigenvector of `κ Σ_e (1 - X_e) - b Σ_p W_p` with the eigenvalue `z` if and only
if it is one of the Hamiltonian of the projections, with the couplings `2κ` and `2b`, with the
eigenvalue `z + b L²`. -/
theorem couplings_eq_smul_iff (κ b : ℝ) (φ : 𝓗) (z : ℂ) :
    (couplings (L := L) κ b).interaction.hamiltonian φ = z • φ ↔
      projectionHamiltonian ℤˣ (rectangularTorus L L) (torusPlaquettes L L) ((2 * κ : ℝ) : ℂ)
        ((2 * b : ℝ) : ℂ) φ = (z + ((b * L ^ 2 : ℝ) : ℂ)) • φ := by
  have h1 : ∀ c : ℂ, linkFun (c • φ) = c • linkFun φ := fun c ↦ by
    funext g
    simp [linkFun]
  have h2 : linkFun (projectionHamiltonian ℤˣ (rectangularTorus L L) (torusPlaquettes L L)
      ((2 * κ : ℝ) : ℂ) ((2 * b : ℝ) : ℂ) φ) =
        gaugeHamiltonian ((2 * κ : ℝ) : ℂ) ((2 * b : ℝ) : ℂ) (linkFun φ) :=
    groupFun_projectionHamiltonian _ _ _
  rw [← linkFun_injective.eq_iff,
    ← linkFun_injective.eq_iff (a := projectionHamiltonian _ _ _ _ _ φ),
    linkFun_couplings, h1, h1, h2, sub_eq_iff_eq_add, add_smul]

/-- **From `ℤ₂` to the general form**: topological order at `(κ, b)` implies the statement on the
four levels for the Hamiltonian of the projections at `(2κ, 2b)`. -/
theorem HasTopologicalOrder.hasLevels {κ b : ℝ} (H : HasTopologicalOrder κ b) :
    HasLevels ℤˣ (2 * κ) (2 * b) := by
  obtain ⟨C, c, g, hc, hg, L₀, h⟩ := H
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1
    (SpaceTime.eventually_mul_pow_le (show c / 2 < c by linarith) |C| 1)
  refine ⟨1, c / 2, g, by positivity, hg, max L₀ L₁, fun L _ hL ↦ ?_⟩
  obtain ⟨E₀, E, ψ, h1, h2, h3, h4⟩ := h L ((le_max_left _ _).trans hL)
  have hsmall := hL₁ L ((le_max_right _ _).trans hL)
  have hone : sectorEquiv.symm 1 = 1 := by rw [Equiv.symm_apply_eq, sectorEquiv_one]
  refine ⟨fun γ ↦ E (sectorEquiv.symm γ) + b * L ^ 2, fun γ ↦ ψ (sectorEquiv.symm γ),
    h1.comp _ sectorEquiv.symm.injective, fun γ ↦ ?_, fun φ hφ z hφ0 hz hlt ↦ ?_⟩
  · obtain ⟨h5, h6, h7, h8, h9⟩ := h3 (sectorEquiv.symm γ)
    refine ⟨(physical_iff _).1 h5, ?_, ?_, ?_⟩
    · have h10 := (mem_fluxSector_iff h5 (sectorEquiv.symm γ)).2 h7
      rwa [Equiv.apply_symm_apply] at h10
    · rw [(couplings_eq_smul_iff κ b _ _).1 h6]
      push_cast
      rfl
    · dsimp only
      rw [hone, h2, add_sub_add_right_eq_sub, abs_of_nonneg (sub_nonneg.2 h8), one_mul]
      refine le_trans ?_ hsmall
      rw [pow_one]
      have h10 : C * L * Real.exp (-(c * L)) ≤ |C| * L * Real.exp (-(c * L)) := by
        gcongr
        exact le_abs_self C
      linarith
  · have h5 := (couplings_eq_smul_iff κ b φ (z - ((b * L ^ 2 : ℝ) : ℂ))).2 (by
      rw [sub_add_cancel]
      exact hz)
    obtain ⟨x, h6, -, h7⟩ := h4 φ ((physical_iff φ).2 hφ) hφ0 _ h5
    have h8 : z.re - b * L ^ 2 = x := by
      have h9 := congrArg Complex.re h6
      rwa [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h9
    dsimp only at hlt
    rw [hone, h2] at hlt
    have h9 := h7 (by linarith)
    have h10 : Set.range (fun γ ↦ ψ (sectorEquiv.symm γ)) = Set.range ψ :=
      sectorEquiv.symm.surjective.range_comp ψ
    rwa [h10]

/-- **From the general form to `ℤ₂`**: for `κ, b ≥ 0` the statement on the four levels for the
Hamiltonian of the projections at `(2κ, 2b)` implies topological order at `(κ, b)`. -/
theorem hasTopologicalOrder_of_hasLevels {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (H : HasLevels ℤˣ (2 * κ) (2 * b)) : HasTopologicalOrder κ b := by
  obtain ⟨C, c, g, hc, hg, L₀, h⟩ := H
  refine ⟨|C|, c, g, hc, hg, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E, ψ, h1, h2, h3⟩ := h L hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hall : ∀ φ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
      φ ∈ (system (L := L)).physical → φ ≠ 0 → ∀ z : ℂ,
      projectionHamiltonian ℤˣ (rectangularTorus L L) (torusPlaquettes L L) ((2 * κ : ℝ) : ℂ)
        ((2 * b : ℝ) : ℂ) φ = z • φ → z = (z.re : ℂ) ∧ E 1 ≤ z.re := by
    intro φ hφ hφ0 z hz
    have hκ2 : 0 ≤ 2 * κ := by positivity
    have hb2 : 0 ≤ 2 * b := by positivity
    refine energy_ge_of_levels (a := 2 * κ) (b := 2 * b) (ψ := ψ) (E := E) hκ2 hb2
      (fun γ ↦ ⟨(h2 γ).2.1, (h2 γ).2.2.1⟩) ?_ ((physical_iff φ).1 hφ) hφ0 hz
    intro φ' hφ' z' hφ0' hz' hlt
    exact h3 φ' hφ' z' hφ0' hz' (by linarith)
  refine ⟨E 1 - b * L ^ 2, fun s ↦ E (sectorEquiv s) - b * L ^ 2, fun s ↦ ψ (sectorEquiv s),
    h1.comp _ sectorEquiv.injective, by simp only [sectorEquiv_one], fun s ↦ ?_,
    fun φ hφ hφ0 μ hμ ↦ ?_⟩
  · obtain ⟨h4, h5, h6, h7⟩ := h2 (sectorEquiv s)
    have hphys := (physical_iff (ψ (sectorEquiv s))).2 h4
    have h8 := hall _ hphys (h1.ne_zero _) _ h6
    rw [Complex.ofReal_re] at h8
    refine ⟨hphys, (couplings_eq_smul_iff κ b _ _).2 ?_, (mem_fluxSector_iff hphys s).1 h5,
      by linarith [h8.2], ?_⟩
    · rw [h6]
      congr 1
      push_cast
      ring
    · have h9 := (abs_le.1 h7).2
      have h10 : C * Real.exp (-(c * L)) ≤ |C| * L * Real.exp (-(c * L)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) hL1)
      linarith
  · have h4 := (couplings_eq_smul_iff κ b φ μ).1 hμ
    obtain ⟨h5, h6⟩ := hall φ hφ hφ0 _ h4
    have hre : (μ + ((b * L ^ 2 : ℝ) : ℂ)).re = μ.re + b * L ^ 2 := by
      rw [Complex.add_re, Complex.ofReal_re]
    rw [hre] at h5 h6
    refine ⟨μ.re, ?_, by linarith, fun hlt ↦ ?_⟩
    · rw [Complex.ofReal_add] at h5
      exact add_right_cancel h5
    · have h7 := h3 φ ((physical_iff φ).1 hφ) _ hφ0 h4 (by
        rw [hre]
        linarith)
      have h8 : Set.range (fun s ↦ ψ (sectorEquiv s)) = Set.range ψ :=
        sectorEquiv.surjective.range_comp ψ
      rwa [h8]

/-- **For `ℤ₂` the two forms of topological order have the same critical point.** With the critical
value `l` of `LGT.Z2.exists_topologicalOrder_iff`, for `a > 0`, `β < 0` the gauge theory
`2a Σ_e (1 - P_e) + 4 |β| Σ_p (1 - Q_p)` of the group `ℤ₂`, which is
`a Σ_e (1 - X_e) - 2 |β| Σ_p W_p` up to a constant, has topological order in the sense of
`LGT.AbelianPotts.HasTopologicalOrder` if and only if `a < l |β|`. In particular it has none at the
critical point. -/
theorem exists_abelian_topologicalOrder_iff : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (AbelianPotts.HasTopologicalOrder ℤˣ (2 * a) (2 * (2 * |β|)) ↔ a < l * |β|) ∧
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) := by
  obtain ⟨l, hl, h⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨⟨fun H ↦ ?_, fun hlt ↦ ?_⟩, (h ha hβ).1⟩⟩
  · exact (h ha hβ).1.1 (hasTopologicalOrder_of_hasLevels ha.le (by positivity) H.hasLevels)
  · -- a larger coupling with topological order
    have hβ' : 0 < |β| := abs_pos.2 hβ.ne
    obtain ⟨a', h1, h2⟩ := exists_between hlt
    obtain ⟨a'', h1', h1''⟩ := exists_between h1
    have ha'' := ha.trans h1'
    have hlev := ((h (ha.trans h1) hβ).1.2 h2).hasLevels
    have hb : (0 : ℝ) < 2 * (2 * |β|) := by positivity
    have : Nontrivial ℤˣ := ⟨1, -1, by decide⟩
    obtain ⟨ac, hac, h3, h4⟩ := exists_criticalCoupling_iff (G := ℤˣ) hb
    have hdec : SpaceTime.Decays (Dual ℤˣ) 2 (Fintype.card (Dual ℤˣ)) (2 * (2 * |β|))
        (2 * (2 * |β|)) (Real.log (2 * a'' / (2 * (2 * |β|))) / 2) := by
      refine decays_of_hasLevels (mul_pos two_pos (ha.trans h1)) hb hlev ?_
      have h5 := Real.log_lt_log (div_pos (mul_pos two_pos ha'') hb)
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1'' two_pos) hb)
      linarith
    refine (h3 _ (by positivity) (lt_of_lt_of_le (mul_lt_mul_of_pos_left h1' two_pos) ?_)).1
    exact not_lt.1 fun h5 ↦ (h4 _ h5).2.2 hdec

end LGT.Z2

end
