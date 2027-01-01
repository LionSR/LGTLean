/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.BoxDecay

/-!
# The toric code in two fields: an interval of the second field

The Hamiltonian `H_h = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` of
`LGTLean/Examples/Z2Square/SecondField.lean`.

* `LGT.Z2.hasFourLevels_neg`: `H_h` and `H_{-h}` have the same levels. The product of all `X_e`
  changes the sign of every `Z_e` and commutes with the other terms.
* `LGT.Z2.HasUniformTwoFieldOrder`: four levels within `C e^{-c L}` and a gap `g`, with **the same
  constants for all `|h| ≤ h₀`**.
* `LGT.Z2.exists_uniformTwoFieldOrder_of_shells`: **for `a < l |β|` and every `J > 0` this holds for
  some `h₀ > 0`, if the hypotheses `LGT.Z2.HasRareBadShells` and `LGT.Z2.HasSmallOscillation`
  hold.** They are proved in `LGTLean/Examples/Z2Square/{RareShells,ShellInputs}.lean`; the theorem
  without them is `LGT.Z2.exists_uniformTwoFieldOrder` (`TwoFieldOrder.lean`).
-/

open Finset Matrix Filter

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-! ### The flip of all links -/

/-- The product of all operators `X_e`: the configuration `g` goes to `-g`. -/
def flipLinks : 𝓗 ≃ₗ[ℂ] 𝓗 :=
  (configBasis (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)).repr ≪≫ₗ
    Finsupp.domLCongr ((Equiv.refl _).prodCongr (Equiv.neg 𝒞)) ≪≫ₗ (configBasis _ _).repr.symm

theorem linkFun_flipLinks (φ : 𝓗) (g : 𝒞) : linkFun (flipLinks φ) g = linkFun φ (-g) := by
  rw [linkFun, flipLinks, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  rfl

theorem flipLinks_flipLinks (φ : 𝓗) : flipLinks (flipLinks φ) = φ :=
  linkFun_injective (funext fun g ↦ by rw [linkFun_flipLinks, linkFun_flipLinks, neg_neg])

theorem configMatrix_neg (κ b : ℝ) (g g' : 𝒞) :
    configMatrix (L := L) κ b (-g) (-g') = configMatrix κ b g g' := by
  have h1 : ∀ v, plaquetteSign (-g) v = plaquetteSign g v := fun v ↦ by
    simp [plaquetteSign]
  simp only [configMatrix, of_apply, neg_mul, neg_inj, h1]

theorem gaugeMatrix_neg (k : ZMod L × ZMod L → ℤˣ) (g g' : 𝒞) :
    gaugeMatrix (L := L) k (-g) (-g') = gaugeMatrix k g g' := by
  have h1 : gaugeAct (Λ := squareTorus L) k (-g) = -gaugeAct (Λ := squareTorus L) k g := by
    funext e
    simp [gaugeAct]
  rw [gaugeMatrix_apply, gaugeMatrix_apply, h1]
  simp only [neg_inj]

theorem linkZMatrix_neg (e : (ZMod L × ZMod L) × Bool) (g g' : 𝒞) :
    linkZMatrix (L := L) e (-g) (-g') = -linkZMatrix e g g' := by
  simp only [linkZMatrix, diagonal_apply, neg_inj, Pi.neg_apply]
  split_ifs
  · simp [sgnR]
  · rw [neg_zero]

/-- The matrix of the Hamiltonian under the flip of all links. -/
theorem twoFieldMatrix_neg (κ b J h : ℝ) (g g' : 𝒞) :
    (chargedMatrix (L := L) κ b J + (-h) • ∑ e, linkZMatrix e : Matrix 𝒞 𝒞 ℝ) (-g) (-g') =
      (chargedMatrix (L := L) κ b J + h • ∑ e, linkZMatrix e : Matrix 𝒞 𝒞 ℝ) g g' := by
  simp only [chargedMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    configMatrix_neg, gaugeMatrix_neg, linkZMatrix_neg, sum_neg_distrib]
  ring

/-- **The flip of all links changes the sign of the second field.** -/
theorem twoFieldHamiltonian_flipLinks (κ b J h : ℝ) (φ : 𝓗) :
    twoFieldHamiltonian L κ b J ((-h : ℝ) : ℂ) (flipLinks φ) =
      flipLinks (twoFieldHamiltonian L κ b J h φ) := by
  refine linkFun_injective (funext fun g ↦ ?_)
  rw [linkFun_flipLinks, linkFun_twoFieldHamiltonian, linkFun_twoFieldHamiltonian, Pi.neg_apply,
    Pi.neg_apply]
  apply congrArg (fun z : ℂ ↦ -z)
  simp only [mulVec, dotProduct, Matrix.map_apply]
  rw [← Equiv.sum_comp (Equiv.neg 𝒞)]
  refine sum_congr rfl fun g' _ ↦ ?_
  rw [Equiv.neg_apply, linkFun_flipLinks, neg_neg, ← twoFieldMatrix_neg κ b J h (-g) g', neg_neg]

/-- Eigenvectors below a gap are carried over by an equivalence that intertwines two operators. -/
theorem levels_of_equiv {ι E : Type*} [AddCommMonoid E] [Module ℂ E] {T T' : E → E}
    (F : E ≃ₗ[ℂ] E) (hF : ∀ φ, T' (F φ) = F (T φ)) {ψ : ι → E} {e : ι → ℝ} {x₀ : ℝ}
    (h1 : LinearIndependent ℂ ψ) (h2 : ∀ i, T (ψ i) = (e i : ℂ) • ψ i)
    (h3 : ∀ φ, φ ≠ 0 → ∀ μ : ℂ, T φ = μ • φ →
      ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ (Set.range ψ) ∨ x₀ ≤ x)) :
    LinearIndependent ℂ (fun i ↦ F (ψ i)) ∧ (∀ i, T' (F (ψ i)) = (e i : ℂ) • F (ψ i)) ∧
      ∀ φ, φ ≠ 0 → ∀ μ : ℂ, T' φ = μ • φ →
        ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ (Set.range fun i ↦ F (ψ i)) ∨ x₀ ≤ x) := by
  refine ⟨h1.map_injOn F.toLinearMap F.injective.injOn, fun i ↦ ?_,
    fun φ hφ μ hμ ↦ ?_⟩
  · rw [hF, h2, map_smul]
  · obtain ⟨φ', rfl⟩ := F.surjective φ
    have h4 : T φ' = μ • φ' := F.injective (by rw [← hF, hμ, map_smul])
    obtain ⟨x, hx, h5⟩ := h3 φ' (fun h0 ↦ hφ (by rw [h0, map_zero])) μ h4
    refine ⟨x, hx, h5.imp_left fun h6 ↦ ?_⟩
    have h7 := Submodule.mem_map_of_mem (f := F.toLinearMap) h6
    rw [Submodule.map_span, ← Set.range_comp] at h7
    exact h7

/-- **The levels do not depend on the sign of the second field.** -/
theorem hasFourLevels_neg {κ b J h C c g : ℝ} (H : HasFourLevels L κ b J h C c g) :
    HasFourLevels L κ b J (-h) C c g := by
  obtain ⟨E₀, E, ψ, h1, h2, h3⟩ := H
  obtain ⟨h4, h5, h6⟩ := levels_of_equiv flipLinks
    (twoFieldHamiltonian_flipLinks κ b J h) h1 (fun i ↦ (h2 i).1) h3
  exact ⟨E₀, E, _, h4, fun i ↦ ⟨h5 i, (h2 i).2⟩, h6⟩

/-! ### An interval of the second field -/

/-- **Topological order on an interval of the second field, with the same constants**: for all
`|h| ≤ h₀` and all `L ≥ L₀` four levels within `C e^{-c L}` and a gap `g`. -/
def HasUniformTwoFieldOrder (κ b J h₀ : ℝ) : Prop :=
  ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ h : ℝ, |h| ≤ h₀ →
    HasFourLevels L κ b J h C c g

theorem HasUniformTwoFieldOrder.hasTwoFieldOrder {κ b J h₀ h : ℝ}
    (H : HasUniformTwoFieldOrder κ b J h₀) (hh : |h| ≤ h₀) : HasTwoFieldOrder κ b J h := by
  obtain ⟨C, c, g, hc, hg, L₀, H⟩ := H
  exact ⟨C, c, g, hc, hg, L₀, fun L _ hL ↦ H L hL h hh⟩

theorem hasUniformTwoFieldOrder_of_boxDecay {a β J h₀ : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (hJ : 0 < J)
    (hh₀ : 0 ≤ h₀) (hcrit : HasFiniteCriterion a β) (hbox : HasBoxDecay a (-(2 * β)) J h₀) :
    HasUniformTwoFieldOrder a (-(2 * β)) J h₀ := by
  obtain ⟨C, c, g, hc, hg, L₀, H⟩ := exists_hasFourLevels_of_timeStability ha hβ hJ hh₀ hcrit
    (hasTimeStability_of_boxDecay ha (by linarith) hJ.le hbox)
  refine ⟨C, c, g, hc, hg, L₀, fun L _ hL h hh ↦ ?_⟩
  rcases le_total 0 h with h0 | h0
  · exact H L hL h ⟨h0, (le_abs_self h).trans hh⟩
  · rw [← neg_neg h]
    exact hasFourLevels_neg (H L hL (-h) ⟨neg_nonneg.2 h0, (neg_le_abs h).trans hh⟩)

/-- **The toric code in two fields, conditionally.** `l` is the critical value of the `ℤ₂` gauge
theory. Let `a < l |β|` and `J > 0`. If shells that are not good are rare and the surface of a box
has a small influence on its middle, for infinitely many time steps, then there is `h₀ > 0` such
that the four levels and the gap hold with the same constants for all `|h| ≤ h₀`. The two hypotheses
are not proved here, so this is not a proof of topological order for `h ≠ 0`. -/
theorem exists_uniformTwoFieldOrder_of_shells : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J h : ℝ, 0 < J → 0 < h → ∀ M : Set ℕ, (∃ᶠ m in atTop, m ∈ M) →
        HasRareBadShells M a (2 * |β|) J h → HasSmallOscillation M a (2 * |β|) J h →
          ∃ h₀ > 0, HasUniformTwoFieldOrder a (2 * |β|) J h₀) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 J h hJ hh M hM hbad hosc ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) ha hβ h1
  obtain ⟨h₀, hh₀, -, h2⟩ := exists_hasBoxDecay hM ha.le (by positivity) hJ.le hh hbad hosc
  rw [abs_of_neg hβ, mul_neg] at h2 ⊢
  exact ⟨h₀, hh₀, hasUniformTwoFieldOrder_of_boxDecay ha.le hβ hJ hh₀.le hcrit h2⟩

end LGT.Z2
