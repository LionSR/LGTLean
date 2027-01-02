/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballBlochThree
import LGTLean.Models.YangMills.RelativeThree
import LGTLean.Reduction.BlochDifference
import LGTLean.Models.YangMills.OrientedBandSymmetry

/-!
# The `SU(3)` dispersion relation with an error relative to the energy above rest

Let `H = a ∑_e E_e² + β ∑_p (tr U_p + h.c.)`, `β < 0`, be the Hamiltonian of pure `SU(3)` gauge
theory on the torus `(ℤ/L)^D`, and let `t(k)` be the matrix of its first band at the momentum `k`,
minus the vacuum energy (`IsLinkBasis.IsCovariantBand`, `blochMatrix`). Its indices are the
coordinate planes with an orientation. Let `m₀` be the eigenvalue of `t(0)` on the constant
vector, and `q_k(v) ≥ 0` the quadratic form of the second-order matrix `blochThree a β k` minus
its least value `evenThreshold D a β · |v|²` (`modelExcessThree`). Then for `D ≥ 2`, `L ≥ 5` and
`|β| D ≤ a`

    |Re ⟨v, t(k) v⟩ - m₀ |v|² - q_k(v)| ≤ C (|β| / a) q_k(v).

So the error is small compared with the energy above rest, also for momenta close to `0`.

The proof uses the lattice symmetries and charge conjugation, by which the third-order remainder
is a Dirichlet form and vanishes on constant vectors at `k = 0`.

## Main definitions

* `LGT.YangMills.relativeConstantThree`: the constant `C`.

## Main results

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.exists_relative_three`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

local notation "G₃" => specialUnitaryGroup (Fin 3) ℂ
local notation "D₃" => specialUnitaryHom (Fin 3)

variable {L D : ℕ} {p q r w : PlaquetteIndex L D} {s t : Bool}

variable [NeZero L] {μ : Measure G₃} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D₃} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₃)} {ev : κ → ℝ} {o : κ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem
    T b ev o (fundamentalCasimir (Fin 3))}

variable {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 (TorusEdge L D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : OrientedIndex L D → ConfigL2 (TorusEdge L D) κ}
  {t : Matrix (OrientedIndex L D) (OrientedIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}

variable {β : ℝ}

/-- The constant `C` of the relative error, if the third-order error of the hopping matrix has the
constant `K`. The factor `306 / 11` is half the inverse of the hopping coefficient `11 / 612` of the
even states, and `waveCost` compares the remainder with the quadratic form of the model. -/
def relativeConstantThree (D : ℕ) (K : ℝ) :=
  K * (306 / 11) * waveCost D (Fintype.card (Plane D × Bool)) (D - 1)

theorem relativeConstantThree_pos (hD : 2 ≤ D) (hK : 0 < K) :
    0 < relativeConstantThree D K := by
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
  exact mul_pos (by positivity) (waveCost_pos hD _ (by linarith))

private theorem relative_error_three (hD : 2 ≤ D) (ha : 0 < a) (hβ : β < 0)
    (hsm : |β| * D ≤ a) (hK : 0 < K) (k : Fin D → ℝ) (v : Plane D × Bool → ℂ) :
    K * (|β| ^ 3 / a ^ 2) / 2 * blochVariation k v ≤
    relativeConstantThree D K * (|β| / a) * modelExcessThree a β k v := by
  have h1 := blochVariation_le hD (weightThree_nonneg ha β)
    (modelExcessThree_spread hD ha hβ.le hsm k v)
    (modelExcessThree_lower hD ha hβ.le hsm k v)
  have h2 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ K * (306 / 11) * (|β| / a) by positivity)
  rw [weightThree, scaleThree, ← sq_abs] at h2
  unfold relativeConstantThree
  exact le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))

private theorem glueballMatrixThree_real (hL : 3 ≤ L) (a β : ℝ) (i j : PlaquetteIndex L D × Bool) :
    ((glueballMatrixThree a (fun _ ↦ (β : ℂ)) i j).re : ℂ) =
      glueballMatrixThree a (fun _ ↦ (β : ℂ)) i j := by
  rw [show (fun _ : PlaquetteIndex L D ↦ (β : ℂ)) = (fun _ ↦ -((-β : ℝ) : ℂ)) by simp,
    glueballMatrixThree_const_neg hL, Complex.ofReal_re]

/-- Let `D ≥ 2`, `L ≥ 5`, `β < 0` and `|β| D ≤ a`. There is an eigenvalue `m₀` of the band matrix at
momentum `0`, for the constant vector and relative to the vacuum, such that at every momentum `k` of
the torus the form of the band matrix minus `m₀ |v|²` differs from the energy `q_k(v)` of the model
above its threshold by at most `relativeConstantThree D K · (|β| / a) q_k(v)`. Moreover, the
difference between the band matrix and the model varies with the momentum by at most the stated
multiple of `|β|³ / a²` (`ControlsDifference`). -/
theorem IsLinkBasis.IsCovariantBand.exists_relative_three
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (β : ℂ)) a |β| K g Ψ E Φ t lam)
    (hT : IsColourBasis T) (hL : 5 ≤ L) (hD : 2 ≤ D)
    (ha : 0 < a) (hβ : β < 0) (hsm : |β| * D ≤ a) (hK : 0 < K) :
    (∀ x y : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ x μ) → IsTorusMomentum L (fun μ ↦ y μ) →
      ControlsDifference (fun k ↦ blochMatrix t (fun μ ↦ k μ) - (E 0 : ℂ) • 1 -
        blochThree a β fun μ ↦ k μ)
        (4 * (relativeConstantThree D K * (|β| / a)) * weightThree a β) x y) ∧
    ∃ m₀ : ℝ, (blochMatrix t (fun _ ↦ 0) - (E 0 : ℂ) • 1) *ᵥ (fun _ ↦ 1) =
        (m₀ : ℂ) • (fun _ ↦ 1) ∧
      ∀ k : Fin D → ℝ, IsTorusMomentum L (fun μ ↦ k μ) → ∀ v : Plane D × Bool → ℂ,
        |(formRe (blochMatrix t (fun μ ↦ k μ) - (E 0 : ℂ) • 1) v - m₀ * normSqSum v) -
          modelExcessThree a β k v| ≤
        relativeConstantThree D K * (|β| / a) * modelExcessThree a β k v := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  let τ (z : Fin D → ZMod L) (q q' : Plane D × Bool) :=
    (if (z, q) = (0, q') then 16 / 3 * a else 0) +
      (glueballMatrixThree a (fun _ ↦ (β : ℂ)) ((z, q.1), q.2) ((0, q'.1), q'.2)).re
  have hτ (k : Fin D → ℝ) (χ : AddChar (Fin D → ZMod L) ℂ)
      (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
      (q q' : Plane D × Bool) :
      blochThree a β (fun μ ↦ k μ) q q' = ∑ z, χ (-z) * (τ z q q' : ℂ) := by
    obtain ⟨q, s⟩ := q
    obtain ⟨q', s'⟩ := q'
    simpa only [τ, Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero,
      Prod.mk.injEq, and_assoc, glueballMatrixThree_real (by omega : 3 ≤ L)] using
        (fourier_glueballMatrixThree (by omega : 3 ≤ L) a β hk q q' s s').symm
  have ht (z) (q q' : Plane D × Bool) (hne : (z, q) ≠ (0, q')) :
      |(t (z, q) (0, q')).re - τ z q q'| ≤
        K * (|β| ^ 3 / a ^ 2) * Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist 0 z)) := by
    rw [one_div_mul_eq_div (4 : ℝ), SimpleGraph.dist_comm]
    have h1 := h.hopping_three_real hT hL ha (z, q) (0, q')
    simpa only [τ, ite_eq_right hne, zero_add, sub_zero, Complex.sub_re] using
      (Complex.abs_re_le_norm _).trans h1
  have hT' : IsTransitiveHopping t :=
    ⟨h.isHermitian, h.im_eq_zero_oriented continuous_specialUnitaryConj
      surjective_specialUnitaryConj specialUnitaryConj_specialUnitaryConj
      isDualHom_specialUnitaryConj specialUnitaryHom_injective hT (by simp), h.shift_matrix,
      h.oriented_transitive hT specialUnitaryHom_injective continuous_specialUnitaryConj
        surjective_specialUnitaryConj isDualHom_specialUnitaryConj (by simp)⟩
  refine ⟨fun _ _ hx hy ↦ hT'.controls_difference (E 0) (by positivity) ?_ ht hτ hx hy, ?_⟩
  · have hd : 2 ≤ (D : ℝ) := by exact_mod_cast hD
    have h1 := moment_le_waveCost hD (Fintype.card (Plane D × Bool))
      (show 0 ≤ (D : ℝ) - 1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ K * (|β| ^ 3 / a ^ 2) by positivity)
    rw [relativeConstantThree, weightThree, scaleThree, ← sq_abs β]
    exact le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))
  obtain ⟨m₀, h₀, h1⟩ := hT'.exists_relative_form (E 0) (S := fun k ↦ blochThree a β fun μ ↦ k μ)
    (by positivity) ht (blochThree_hermitian _ _ _) (blochThree_constant hD a β) hτ
  exact ⟨m₀, h₀, fun k hk v ↦
    (h1 k hk v).trans (relative_error_three hD ha hβ hsm hK k v)⟩
end LGT.YangMills

end
