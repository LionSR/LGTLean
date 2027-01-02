/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingOddLevel
import LGTLean.Examples.Z2Square.ToricCodeField
import LGTLean.Net.TraceIntertwiner

/-!
# The partition function of the toric code in a field and four Ising models

`M = -κ Σ_e (1 - X_e) + b Σ_p W_p` is a real matrix on the configurations of the links of the
`L × L` torus (`LGT.Z2.configMatrix`), and `M + J Σ_v A_v` that of the toric code in a field along
one axis (`LGT.Z2.chargedMatrix`), up to the sign. For `κ, b, J, u ≥ 0`

`tr e^{u (M + J Σ_v A_v)} ≤ (2 cosh (u J))^{L²} e^{u b L²} Σ_s tr e^{u N_s}`

(`LGT.Z2.trace_chargedMatrix_le`), where `N_s` are the matrices of the dual Ising model with the
four pairs of periodic and antiperiodic boundary conditions. Since
`2 cosh (u J) = e^{u J} (1 + e^{-2 u J})`, all states with charges together contribute at most the
fraction `(1 + e^{-2 u J})^{L²} - 1`.

*Proof.* The kernel `K(g; s, U) = χ_s(w(g)) χ_U(Φ(g))`, with the windings `w`, the fluxes `Φ`, a
sector `s` of the boundary conditions and a configuration `U` of the dual spins, intertwines `M`
with the `N_s` (`LGT.Z2.configMatrix_mul_sectorKernel`), and `K Kᵀ` is a multiple of the sum over
all gauge transformations (`LGT.Z2.sectorKernel_mul_transpose`), since a configuration is
determined up to a gauge transformation by `Φ` and `w`.

## Main definitions

* `LGT.Z2.gaugeMatrix`, `LGT.Z2.chargedMatrix`, `LGT.Z2.sectorKernel`, `LGT.Z2.sectorMatrix`.

## Main results

* `LGT.Z2.configMatrix_mul_sectorKernel`, `LGT.Z2.sectorKernel_mul_transpose`,
  `LGT.Z2.trace_chargedMatrix_le`.
-/

open LGT.GroupElement (sgn)
open Finset Matrix
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {L : ℕ} [NeZero L]

/-- The configurations of the links. -/
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-- The configurations of the dual spins and the sector. -/
local notation "𝒟" => ((Fin 2 → ZMod L) → ℤ₂) × (ℤˣ × ℤˣ)

local notation "Φ" => fluxMap (squareTorus L) (squareTorusPlaquettes L)

/-! ### Gauge transformations as matrices -/

/-- The matrices of the gauge transformations. -/
def gaugeMatrix : (ZMod L × ZMod L → ℤˣ) →* Matrix 𝒞 𝒞 ℝ where
  toFun k := .of fun g g' ↦ if g' = gaugeAct (Λ := squareTorus L) k g then 1 else 0
  map_one' := by
    ext g g'
    rw [of_apply, gaugeAct_one, Matrix.one_apply]
    simp only [eq_comm]
  map_mul' k k' := by
    ext g g'
    rw [Matrix.mul_apply]
    simp only [of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [gaugeAct_gaugeAct, mul_comm k']

theorem gaugeMatrix_apply (k : ZMod L × ZMod L → ℤˣ) (g g' : 𝒞) :
    gaugeMatrix k g g' = if g' = gaugeAct (Λ := squareTorus L) k g then 1 else 0 := rfl

theorem gaugeMatrix_nonneg (k : ZMod L × ZMod L → ℤˣ) (g g' : 𝒞) : 0 ≤ gaugeMatrix k g g' := by
  rw [gaugeMatrix_apply]
  split_ifs <;> norm_num

/-- The gauge transformations commute with the matrix of the gauge theory. -/
theorem commute_gaugeMatrix (κ b : ℝ) (k : ZMod L × ZMod L → ℤˣ) :
    Commute (gaugeMatrix k) (configMatrix (L := L) κ b) := by
  ext g g'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [gaugeMatrix_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have h1 : ∀ x : 𝒞, g' = gaugeAct (Λ := squareTorus L) k x ↔
      x = gaugeAct (Λ := squareTorus L) k⁻¹ g' := fun x ↦ by
    constructor
    · rintro rfl
      rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
    · rintro rfl
      rw [gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]
  simp only [h1, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have h2 := configMatrix_gauge κ b k g (gaugeAct (Λ := squareTorus L) k⁻¹ g')
  rw [← h2]
  change _ = configMatrix κ b (gaugeAct (Λ := squareTorus L) k g)
    (gaugeAct (Λ := squareTorus L) k (gaugeAct (Λ := squareTorus L) k⁻¹ g'))
  rw [gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]

/-- The matrix of `-κ Σ_e (1 - X_e) + b Σ_p W_p + J Σ_v A_v`. -/
def chargedMatrix (κ b J : ℝ) : Matrix 𝒞 𝒞 ℝ :=
  configMatrix κ b + J • ∑ v, gaugeMatrix (Pi.mulSingle v (-1))

/-! ### The kernel of the duality -/

/-- The kernel of the duality in all four sectors. -/
def sectorKernel : Matrix 𝒞 𝒟 ℝ :=
  .of fun g q ↦ sgnR (sectorSign q.2 (winding g)) * sgnR (spinCharacter q.1 (Φ g))

theorem sectorKernel_apply (g : 𝒞) (q : 𝒟) : sectorKernel g q =
    sgnR (sectorSign q.2 (winding g)) * sgnR (spinCharacter q.1 (Φ g)) := rfl

/-- The kernel of the duality is gauge invariant. -/
theorem sectorKernel_gaugeAct (k : ZMod L × ZMod L → ℤˣ) (g : 𝒞) (q : 𝒟) :
    sectorKernel (gaugeAct (Λ := squareTorus L) k g) q = sectorKernel g q := by
  rw [sectorKernel_apply, sectorKernel_apply, fluxMap_gaugeAct, winding_gaugeAct]

theorem sum_gaugeMatrix_mul_sectorKernel :
    (∑ k, gaugeMatrix (L := L) k) * sectorKernel (L := L) =
      (Fintype.card (ZMod L × ZMod L → ℤˣ) : ℝ) • sectorKernel := by
  ext g q
  rw [Matrix.sum_mul, Matrix.sum_apply, Matrix.smul_apply]
  have h1 : ∀ k, (gaugeMatrix (L := L) k * sectorKernel (L := L)) g q =
      sectorKernel g q := fun k ↦ by
    rw [Matrix.mul_apply]
    simp only [gaugeMatrix_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    exact sectorKernel_gaugeAct k g q
  rw [sum_congr rfl fun k _ ↦ h1 k, sum_const, card_univ, nsmul_eq_mul, smul_eq_mul]

/-- A configuration is determined up to a gauge transformation by its fluxes and windings. -/
theorem exists_gaugeAct_iff (g g' : 𝒞) :
    (∃ k, g' = gaugeAct (Λ := squareTorus L) k g) ↔ winding g = winding g' ∧ Φ g = Φ g' := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(winding_gaugeAct k g).symm,
      (fluxMap_gaugeAct (squareTorus L) (squareTorusPlaquettes L) k g).symm⟩
  · rintro ⟨h1, h2⟩
    exact exists_gaugeAct_of_plaquetteSign_eq g g'
      (fun v ↦ by rw [← fluxMap_torus, h2, fluxMap_torus]) h1

variable (L) in
/-- The number of the gauge transformations that act trivially. -/
def trivialCount : ℕ :=
  (univ.filter fun k : ZMod L × ZMod L → ℤˣ ↦ gaugeAct (Λ := squareTorus L) k (1 : 𝒞) = 1).card

theorem trivialCount_pos : 0 < trivialCount L :=
  card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, gaugeAct_one _⟩⟩

/-- The sum over all gauge transformations has the entry `trivialCount L` at two configurations
with the same windings and fluxes, and zero otherwise. -/
theorem sum_gaugeMatrix_apply (g g' : 𝒞) : (∑ k, gaugeMatrix k) g g' =
    if winding g = winding g' ∧ Φ g = Φ g' then (trivialCount L : ℝ) else 0 := by
  rw [Matrix.sum_apply]
  simp only [gaugeMatrix_apply, sum_boole]
  split_ifs with h
  · obtain ⟨k₀, hk₀⟩ := (exists_gaugeAct_iff g g').2 h
    rw [trivialCount]
    congr 1
    refine card_bij' (fun k _ ↦ k * k₀⁻¹) (fun k _ ↦ k * k₀) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      (fun k _ ↦ inv_mul_cancel_right _ _) fun k _ ↦ mul_inv_cancel_right _ _
    · have h1 := (mem_filter.1 hk).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h2 : gaugeAct (Λ := squareTorus L) (k * k₀⁻¹) g' = g' := by
        nth_rw 1 [hk₀]
        rw [gaugeAct_gaugeAct, inv_mul_cancel_right, ← h1]
      rw [gaugeAct_eq_mul] at h2
      exact mul_eq_right.1 h2
    · have h1 := (mem_filter.1 hk).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← gaugeAct_gaugeAct, ← hk₀, gaugeAct_eq_mul, h1, one_mul]
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun k _ hk ↦ h ((exists_gaugeAct_iff g g').1 ⟨k, hk⟩)

theorem units_mul_eq_one_iff (a b : ℤˣ) : a * b = 1 ↔ a = b := by
  rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self]

/-- **`K Kᵀ` is a multiple of the sum over the gauge transformations.** -/
theorem sectorKernel_mul_transpose : sectorKernel (L := L) * (sectorKernel (L := L))ᵀ =
    (4 * 2 ^ Fintype.card (ZMod L × ZMod L) / trivialCount L : ℝ) • ∑ k, gaugeMatrix k := by
  ext g g'
  rw [Matrix.smul_apply, sum_gaugeMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type_right]
  have h1 : ∀ s U, sectorKernel g (U, s) * sectorKernelᵀ (U, s) g' =
      (sgnR (sectorSign s (winding g)) * sgnR (sectorSign s (winding g'))) *
        sgnR (spinCharacter U (Φ g * Φ g')) := fun s U ↦ by
    rw [transpose_apply, sectorKernel_apply, sectorKernel_apply, spinCharacter_mul, sgnR_mul]
    ring
  simp only [h1, ← mul_sum, ← sum_mul]
  have h2 : ∑ s, sgnR (sectorSign s (winding g)) * sgnR (sectorSign s (winding g')) =
      if winding g = winding g' then 4 else 0 := by
    have h3 := sum_sectorSign_mul (winding g) (winding g')
    simp only [sectorSign_comm (winding g), sectorSign_comm (winding g')] at h3
    simp only [sgnR]
    exact_mod_cast h3
  have h4 : ∑ U, sgnR (spinCharacter U (Φ g * Φ g')) =
      if Φ g = Φ g' then (2 : ℝ) ^ Fintype.card (ZMod L × ZMod L) else 0 := by
    have h5 := sum_spinCharacter (L := L) (Φ g * Φ g')
    have h6 : Φ g * Φ g' = 1 ↔ Φ g = Φ g' := by
      simp only [funext_iff, Pi.mul_apply, Pi.one_apply, units_mul_eq_one_iff]
    simp only [h6] at h5
    simp only [sgnR]
    exact_mod_cast h5
  have h7 : (trivialCount L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 trivialCount_pos.ne'
  rw [h2, h4, smul_eq_mul]
  by_cases a1 : winding g = winding g' <;> by_cases a2 : Φ g = Φ g' <;> simp [a1, a2, h7]

/-! ### The duality intertwines the matrices -/

/-- The matrices of the four dual Ising models as one matrix. -/
def sectorMatrix (κ b : ℝ) : Matrix 𝒟 𝒟 ℝ :=
  blockDiagonal fun s : ℤˣ × ℤˣ ↦ twistedMatrix (torusSign (l := L) ![s.2, s.1]) κ b

theorem isHermitian_sectorMatrix (κ b : ℝ) : (sectorMatrix (L := L) κ b).IsHermitian := by
  rw [IsHermitian, sectorMatrix, blockDiagonal_conjTranspose]
  exact congrArg _ (funext fun s ↦ (isHermitian_twistedMatrix _ κ b).eq)

/-- The kernel of the duality maps the flip of a link to the coupling of the two dual spins at the
dual link, with the sign of the boundary condition. -/
theorem sectorKernel_flip (g : 𝒞) (e : (ZMod L × ZMod L) × Bool) (U : (Fin 2 → ZMod L) → ℤ₂)
    (s : ℤˣ × ℤˣ) : sectorKernel (g * Pi.mulSingle e (-1)) (U, s) =
      sgnR (torusSign ![s.2, s.1] (dualLink e)) * (sgn (U (dualLink e).1) *
        sgn (U ((dualLink e).1 + Pi.single (dualLink e).2 1))) * sectorKernel g (U, s) := by
  have h1 : sgnR (spinCharacter U (bondSign (squareTorus L) (squareTorusPlaquettes L) e)) =
      sgn (U (dualLink e).1) * sgn (U ((dualLink e).1 + Pi.single (dualLink e).2 1)) := by
    have h := spinCharacter_bondSign U e
    rw [sgnR]
    exact_mod_cast h
  rw [sectorKernel_apply, sectorKernel_apply, winding_mul, sectorSign_mul_right,
    fluxMap_mul_mulSingle, spinCharacter_mul, sgnR_mul, sgnR_mul, h1, ← twistSign_eq, twistSign]
  ring

/-- The kernel of the duality maps the flip of a dual spin to the holonomy of the plaquette. -/
theorem sectorKernel_flipSpin (g : 𝒞) (p : ZMod L × ZMod L) (U : (Fin 2 → ZMod L) → ℤ₂)
    (s : ℤˣ × ℤˣ) : sectorKernel g (flipSpin (vertexEquiv L p) U, s) =
      ((plaquetteSign g p : ℤ) : ℝ) * sectorKernel g (U, s) := by
  rw [sectorKernel_apply, sectorKernel_apply, spinCharacter_flipSpin, sgnR_mul, fluxMap_torus,
    sgnR, sgnR]
  ring

/-- **The kernel intertwines the gauge theory with the four Ising models.** -/
theorem configMatrix_mul_sectorKernel (κ b : ℝ) :
    configMatrix (L := L) κ b * sectorKernel (L := L) =
      sectorKernel (L := L) * (sectorMatrix (L := L) κ b + (b * L ^ 2) • (1 : Matrix 𝒟 𝒟 ℝ)) := by
  ext g ⟨U, s⟩
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type_right]
  have hsym : ∀ U', twistedMatrix (torusSign (l := L) ![s.2, s.1]) κ b U' U =
      twistedMatrix (torusSign (l := L) ![s.2, s.1]) κ b U U' := fun U' ↦ by
    have h := (isHermitian_twistedMatrix (torusSign (l := L) ![s.2, s.1]) κ b).apply U U'
    rwa [star_trivial] at h
  have h1 : ∑ s', ∑ U', sectorKernel g (U', s') * sectorMatrix κ b (U', s') (U, s) =
      (twistedMatrix (torusSign (l := L) ![s.2, s.1]) κ b *ᵥ fun U ↦ sectorKernel g (U, s)) U := by
    rw [sum_eq_single s]
    · rw [mulVec, dotProduct]
      refine sum_congr rfl fun U' _ ↦ ?_
      rw [sectorMatrix, blockDiagonal_apply_eq, hsym, mul_comm]
    · intro s' _ hs'
      exact sum_eq_zero fun U' _ ↦ by
        rw [sectorMatrix, blockDiagonal_apply_ne _ _ _ hs', mul_zero]
    · exact fun h ↦ (h (mem_univ _)).elim
  rw [h1, twistedMatrix_mulVec_real, ← Equiv.sum_comp (vertexEquiv L)]
  simp only [sectorKernel_flipSpin]
  simp only [configMatrix, of_apply, add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, sectorKernel_flip]
  have h2 : isingPotential (torusSign (l := L) ![s.2, s.1]) κ U =
      -(κ * ∑ e : (ZMod L × ZMod L) × Bool, (1 - sgnR (torusSign ![s.2, s.1] (dualLink e)) *
        (sgn (U (dualLink e).1) *
          sgn (U ((dualLink e).1 + Pi.single (dualLink e).2 1))))) := by
    rw [isingPotential, ← Equiv.sum_comp (dualLinkEquiv (L := L))]
    rfl
  have h3 : (Fintype.card (ZMod L × ZMod L) : ℝ) = L ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [h2]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_mul,
    ← mul_assoc, smul_eq_mul, h3]
  simp only [mul_assoc, ← mul_sum]
  ring

/-! ### The bound of the partition function -/

/-- The trace of `e^{uN}` for the four Ising models together is the sum of the four traces. -/
theorem trace_exp_sectorMatrix (κ b u : ℝ) :
    (NormedSpace.exp (u • sectorMatrix (L := L) κ b)).trace =
      ∑ s : ℤˣ × ℤˣ, twistedTrace (torusSign (l := L) ![s.2, s.1]) κ b u := by
  rw [sectorMatrix, ← blockDiagonal_smul, Matrix.exp_blockDiagonal, trace_blockDiagonal]
  refine sum_congr rfl fun s _ ↦ ?_
  exact congrArg Matrix.trace (Pi.coe_exp _ s)

/-- **The partition function of the toric code in a field along one axis** is at most the sum of
those of the four dual Ising models, up to the factor `(1 + e^{-2 u J})^{L²}` for the charges. -/
theorem trace_chargedMatrix_le {κ b J u : ℝ} (hκ : 0 ≤ κ) (hJ : 0 ≤ J) (hu : 0 ≤ u) :
    (NormedSpace.exp (u • chargedMatrix (L := L) κ b J)).trace ≤
      (1 + Real.exp (-(2 * u * J))) ^ L ^ 2 * Real.exp (u * ((b + J) * L ^ 2)) *
        ∑ s : ℤˣ × ℤˣ, twistedTrace (torusSign (l := L) ![s.2, s.1]) κ b u := by
  have hV : Fintype.card (ZMod L × ZMod L) = L ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have h1 := trace_exp_add_flip_le (configMatrix_nonneg (L := L) hκ b) gaugeMatrix
    gaugeMatrix_nonneg (commute_gaugeMatrix κ b) hJ hu
  have hc : (0 : ℝ) < 4 * 2 ^ Fintype.card (ZMod L × ZMod L) / trivialCount L :=
    div_pos (by positivity) (Nat.cast_pos.2 trivialCount_pos)
  have hN : (sectorMatrix (L := L) κ b + (b * L ^ 2) • (1 : Matrix 𝒟 𝒟 ℝ)).IsHermitian := by
    refine (isHermitian_sectorMatrix κ b).add ?_
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
  have h2 := trace_mul_exp_le_of_intertwines hN (configMatrix_mul_sectorKernel κ b) hc
    (Nat.cast_pos.2 Fintype.card_pos) sectorKernel_mul_transpose
    sum_gaugeMatrix_mul_sectorKernel u
  have h3 : NormedSpace.exp (u • (sectorMatrix (L := L) κ b + (b * L ^ 2) • (1 : Matrix 𝒟 𝒟 ℝ))) =
      Real.exp (u * (b * L ^ 2)) • NormedSpace.exp (u • sectorMatrix κ b) := by
    have h4 : NormedSpace.exp ((u * (b * L ^ 2)) • (1 : Matrix 𝒟 𝒟 ℝ)) =
        Real.exp (u * (b * L ^ 2)) • 1 := by
      rw [smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [smul_add, smul_smul, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
      h4, mul_smul_comm, mul_one]
  have h5 : Fintype.card (ZMod L × ZMod L → ℤˣ) = 2 ^ L ^ 2 := by
    rw [Fintype.card_fun, hV, Fintype.card_units_int]
  rw [h3, trace_smul, trace_exp_sectorMatrix, smul_eq_mul, h5] at h2
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (pow_nonneg (Real.cosh_pos _).le _)).trans_eq ?_)
  have h6 : Real.cosh (u * J) * 2 = Real.exp (u * J) * (1 + Real.exp (-(2 * u * J))) := by
    rw [Real.cosh_eq, mul_add, ← Real.exp_add, mul_one]
    rw [show u * J + -(2 * u * J) = -(u * J) by ring]
    ring
  rw [hV]
  push_cast
  rw [← mul_assoc, ← mul_pow, h6, mul_pow, ← Real.exp_natCast_mul, ← mul_assoc]
  congr 1
  rw [mul_right_comm, ← Real.exp_add, mul_comm]
  congr 2
  push_cast
  ring

end LGT.Z2

end
