/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianPottsDuality
import LGTLean.Net.ClassHeatKernel
import LGTLean.Net.LoopTraces
import LGTLean.Net.PottsLevels
import LGTLean.Net.ReflectionTransfer
import LGTLean.Net.TwistedPottsLevels

/-!
# Traces of the gauge theory of a finite abelian group over all states and over the flux sectors

`G` is a finite abelian group with `q` elements. The states of the links of the `L × L` torus are
the functions of the configurations `g` of the links.

* `LGT.AbelianFields.groupMatrix a b`: the matrix of `a Σ_e P_e + b Σ_p Q_p`.
* `LGT.AbelianFields.gaugeMatrix`: the gauge transformations as matrices.
* `LGT.AbelianFields.trace_gaugeSum_mul_exp`: **the trace of `e^{u M}` over the gauge-invariant
  states is the sum over the `q²` twists of the traces of the dual Potts models over the invariant
  functions.**
* `LGT.AbelianFields.exists_sectorTrace`: for couplings with decaying dual clusters this trace is
  `q² e^{u E}` at the times `u = L, 2 L, 3 L`, up to an exponentially small relative error, with
  the same constants for all smaller `a`.

*Proof.* The kernels `D_γ(g, s)`, the phases of the duality `LGT.AbelianPotts.dualMap`, satisfy
`M D_γ = D_γ N_γ`; the sum of `D_γ D_γ^*` over the twists `γ` is a multiple of the sum of all gauge
transformations, and `D_γ^* D_γ` is a multiple of the sum over the global group.
-/

open Finset Matrix
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement TwistedPotts PottsTrace

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### The matrices -/

variable (G L) in
/-- The matrix of `a Σ_e P_e + b Σ_p Q_p`. -/
def groupMatrix (a b : ℝ) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ :=
  a • siteSum (TorusLink L L) G + b • diagonal fun g ↦
    ∑ p, if flux (torusPlaquettes L L) g p = 1 then 1 else 0

/-- The gauge transformations as matrices. -/
def gaugeMatrix : (ZMod L × ZMod L → G) →*
    Matrix (TorusLink L L → G) (TorusLink L L → G) ℝ where
  toFun k := .of fun g g' ↦ if g' = gaugeAct (Λ := rectangularTorus L L) k g then 1 else 0
  map_one' := by
    ext g g'
    rw [of_apply, gaugeAct_one, Matrix.one_apply]
    simp only [eq_comm]
  map_mul' k k' := by
    ext g g'
    rw [Matrix.mul_apply]
    simp only [of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [gaugeAct_gaugeAct, mul_comm k']

theorem gaugeMatrix_apply (k : ZMod L × ZMod L → G) (g g' : TorusLink L L → G) :
    gaugeMatrix k g g' = if g' = gaugeAct (Λ := rectangularTorus L L) k g then 1 else 0 := rfl

theorem gaugeMatrix_nonneg (k : ZMod L × ZMod L → G) (g g' : TorusLink L L → G) :
    0 ≤ gaugeMatrix k g g' := by
  rw [gaugeMatrix_apply]
  split_ifs <;> norm_num

theorem isHermitian_siteSum' {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K]
    [DecidableEq K] : (siteSum X K).IsHermitian := by
  ext s s'
  simp only [siteSum, conjTranspose_apply, of_apply, star_trivial]
  exact sum_congr rfl fun v _ ↦ by simp only [eq_comm]

theorem isHermitian_groupMatrix (a b : ℝ) : (groupMatrix G L a b).IsHermitian :=
  (isHermitian_siteSum'.smul (IsSelfAdjoint.all a)).add
    ((isHermitian_diagonal _).smul (IsSelfAdjoint.all b))

theorem groupMatrix_nonneg {a b : ℝ} (ha : 0 ≤ a) {g g' : TorusLink L L → G} (h : g ≠ g') :
    0 ≤ groupMatrix G L a b g g' := by
  simp only [groupMatrix, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_ne _ h, siteSum,
    of_apply, smul_eq_mul, mul_zero, add_zero]
  refine mul_nonneg ha (sum_nonneg fun v _ ↦ mul_nonneg (by positivity) (prod_nonneg fun u _ ↦ ?_))
  split_ifs <;> norm_num

/-- The action on the wave functions. -/
theorem groupMatrix_mulVec (a b : ℝ) (f : (TorusLink L L → G) → ℂ) (g : TorusLink L L → G) :
    ((groupMatrix G L a b).map ((↑) : ℝ → ℂ) *ᵥ f) g =
      (((2 * a + b) * L ^ 2 : ℝ) : ℂ) * f g - gaugeHamiltonian a b f g := by
  have h0 : (groupMatrix G L a b).map ((↑) : ℝ → ℂ) =
      (a : ℂ) • (siteSum (TorusLink L L) G).map ((↑) : ℝ → ℂ) + (b : ℂ) • diagonal fun g ↦
        ∑ p, if flux (torusPlaquettes L L) g p = 1 then (1 : ℂ) else 0 := by
    ext g g'
    simp only [groupMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      diagonal_apply]
    split_ifs <;> push_cast <;> simp only [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one,
      Complex.ofReal_zero]
  have h1 : (Fintype.card (TorusLink L L) : ℂ) = 2 * L ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast
    ring
  have h2 : (Fintype.card (ZMod L × ZMod L) : ℂ) = L ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [h0, add_mulVec, smul_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    siteSum_mulVec, mulVec_diagonal, gaugeHamiltonian, sum_sub_distrib, sum_sub_distrib, sum_const,
    sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul, h1, h2, sum_mul]
  simp only [smul_eq_mul, ite_mul, one_mul, zero_mul]
  push_cast
  ring

/-! ### The kernels of the duality -/

/-- The kernel of the duality map of the twist `γ`. -/
def dualKernel (γ : Dual G × Dual G) : Matrix (TorusLink L L → G) ((Fin 2 → ZMod L) → Dual G) ℂ :=
  .of fun g s ↦ phase γ (configEquiv (Dual G) L s) g

theorem dualKernel_mulVec (γ : Dual G × Dual G) (φ : (ZMod L × ZMod L → Dual G) → ℂ) :
    dualKernel γ *ᵥ (fun s ↦ φ (configEquiv (Dual G) L s)) = dualMap γ φ := by
  funext g
  rw [dualMap_apply, ← Equiv.sum_comp (configEquiv (Dual G) L)]
  exact sum_congr rfl fun s _ ↦ mul_comm _ _

/-- The matrix of the Potts model with the twist `γ`, with complex entries. -/
def dualMatrix (γ : Dual G × Dual G) (a b : ℝ) :
    Matrix ((Fin 2 → ZMod L) → Dual G) ((Fin 2 → ZMod L) → Dual G) ℂ :=
  (SpaceTime.pottsMatrix (M := L) (spaceTwists γ) a b).map ((↑) : ℝ → ℂ)

/-- **The kernel intertwines** the gauge theory with the Potts model with the twist `γ`. -/
theorem groupMatrix_mul_dualKernel (γ : Dual G × Dual G) (a b : ℝ) :
    (groupMatrix G L a b).map ((↑) : ℝ → ℂ) * dualKernel (L := L) γ =
      dualKernel (L := L) γ * dualMatrix (L := L) γ a b := by
  have key : ∀ f : ((Fin 2 → ZMod L) → Dual G) → ℂ,
      ((groupMatrix G L a b).map ((↑) : ℝ → ℂ) * dualKernel (L := L) γ) *ᵥ f =
        (dualKernel (L := L) γ * dualMatrix (L := L) γ a b) *ᵥ f := by
    intro f
    set φ : (ZMod L × ZMod L → Dual G) → ℂ := fun s ↦ f ((configEquiv (Dual G) L).symm s) with hφ
    have hf : f = fun s ↦ φ (configEquiv (Dual G) L s) := by
      funext s; simp only [hφ, Equiv.symm_apply_apply]
    set c : ℂ := (((2 * a + b) * L ^ 2 : ℝ) : ℂ) with hc
    have h1 : dualMatrix (L := L) γ a b *ᵥ f =
        fun s ↦ (c • φ - hamiltonian γ a b φ) (configEquiv (Dual G) L s) := by
      rw [hf]
      funext s
      rw [dualMatrix, pottsMatrix_mulVec]
      rfl
    rw [← mulVec_mulVec, ← mulVec_mulVec, h1, dualKernel_mulVec, hf, dualKernel_mulVec, map_sub,
      map_smul, ← gaugeHamiltonian_dualMap]
    funext g
    rw [groupMatrix_mulVec]
    rfl
  ext g s
  simpa using congrFun (key (Pi.single s 1)) g

omit [Fintype G] [DecidableEq G] in
/-- Gauge transformations without an effect are constant. -/
theorem gaugeAct_eq_iff {k k' : ZMod L × ZMod L → G} :
    gaugeAct (Λ := rectangularTorus L L) k 1 = gaugeAct (Λ := rectangularTorus L L) k' 1 ↔
      ∃ c, k = fun v ↦ c * k' v := by
  constructor
  · intro h
    have hZ : ∀ {n : ℕ} [NeZero n] (f : ZMod n → G), (∀ x, f (x + 1) = f x) → ∀ x, f x = f 0 :=
      fun {n} _ f hf x ↦ by
        have h1 : ∀ i : ℕ, f i = f 0 := fun i ↦ by
          induction i with
          | zero => rw [Nat.cast_zero]
          | succ i ih => rw [Nat.cast_succ, hf, ih]
        have h2 := h1 x.val
        rwa [ZMod.natCast_zmod_val] at h2
    set r : ZMod L × ZMod L → G := fun v ↦ k v * (k' v)⁻¹ with hr
    have h1 : ∀ e : TorusLink L L, r ((rectangularTorus L L).dst e) =
        r ((rectangularTorus L L).src e) := fun e ↦ by
      have h2 := congrFun h e
      simp only [gaugeAct, Pi.one_apply, mul_one] at h2
      simp only [hr]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul] at h2 ⊢
      rw [mul_comm, ← h2, mul_comm]
    refine ⟨r (0, 0), funext fun v ↦ ?_⟩
    have h3 : r v = r (0, 0) := by
      have h4 := hZ (fun x ↦ r (x, v.2)) (fun x ↦ h1 ((x, v.2), false)) v.1
      have h5 := hZ (fun y ↦ r (0, y)) (fun y ↦ h1 ((0, y), true)) v.2
      exact h4.trans h5
    rw [← h3, hr]
    simp
  · rintro ⟨c, rfl⟩
    funext e
    simp only [gaugeAct, Pi.one_apply, mul_one, mul_inv]
    exact (mul_mul_mul_comm _ _ _ _).trans (by rw [mul_inv_cancel, one_mul])

/-- The number of the gauge transformations from `g` to `g'`. -/
theorem sum_gaugeMatrix_apply (g g' : TorusLink L L → G) : (∑ k, gaugeMatrix k) g g' = if
    flux (torusPlaquettes L L) (g * g'⁻¹) = 1 ∧ rowHolonomy (M := L) (0 : ZMod L) (g * g'⁻¹) = 1 ∧
      columnHolonomy (N := L) (0 : ZMod L) (g * g'⁻¹) = 1 then (Fintype.card G : ℝ) else 0 := by
  classical
  rw [Matrix.sum_apply]
  simp only [gaugeMatrix_apply]
  rw [sum_boole]
  have h1 : ∀ k, g' = gaugeAct (Λ := rectangularTorus L L) k g ↔
      gaugeAct (Λ := rectangularTorus L L) k 1 = g' * g⁻¹ := fun k ↦ by
    rw [gaugeAct_eq_mul]
    exact ⟨fun h ↦ by rw [h, mul_inv_cancel_right], fun h ↦ by rw [h, inv_mul_cancel_right]⟩
  simp only [h1]
  have hinv : g * g'⁻¹ = (g' * g⁻¹)⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
  split_ifs with h
  · rw [hinv, map_inv, map_inv, map_inv, inv_eq_one, inv_eq_one, inv_eq_one] at h
    obtain ⟨k₀, hk₀⟩ := exists_gaugeAct_of_flux_torus h.1 h.2.1 h.2.2
    rw [hk₀]
    have h2 : (univ.filter fun k ↦ gaugeAct (Λ := rectangularTorus L L) k 1 =
        gaugeAct (Λ := rectangularTorus L L) k₀ 1) = univ.image fun (c : G) v ↦ c * k₀ v := by
      ext k
      rw [mem_filter, gaugeAct_eq_iff, mem_image]
      exact ⟨fun ⟨_, c, hc⟩ ↦ ⟨c, mem_univ c, hc.symm⟩, fun ⟨c, _, hc⟩ ↦ ⟨mem_univ _, c, hc.symm⟩⟩
    rw [h2, card_image_of_injective _ fun c c' h ↦ mul_right_cancel (congrFun h (0, 0)), card_univ]
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro k _ hk
    refine h ?_
    obtain ⟨h2, h3⟩ := holonomy_gaugeAct_one (M := L) (N := L) k 0 0
    rw [hinv, ← hk, map_inv, map_inv, map_inv, flux_gaugeAct_one, h2, h3]
    simp

/-- **The kernels of all twists** give the sum over the gauge transformations. -/
theorem sum_dualKernel_mul :
    ∑ γ : Dual G × Dual G, dualKernel (L := L) γ * (dualKernel (L := L) γ)ᴴ =
      ((Fintype.card G : ℂ) ^ (L ^ 2 + 1)) • (∑ k, gaugeMatrix (G := G) (L := L) k).map
        ((↑) : ℝ → ℂ) := by
  classical
  ext g g'
  have hconj : ∀ (γ : Dual G × Dual G) s, star (phase γ s g') = phase γ s g'⁻¹ := fun γ s ↦ by
    rw [phase_eq, phase_eq, star_prod]
    exact prod_congr rfl fun e _ ↦ conj_chr _ _
  have h1 : ∀ γ : Dual G × Dual G, (dualKernel (L := L) γ * (dualKernel (L := L) γ)ᴴ) g g' =
      ∑ s : ZMod L × ZMod L → Dual G, phase γ s (g * g'⁻¹) := fun γ ↦ by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (configEquiv (Dual G) L)]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [conjTranspose_apply, dualKernel, of_apply, of_apply, hconj, phase_mul]
  set t := g * g'⁻¹ with ht
  have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h2 : ∑ s : ZMod L × ZMod L → Dual G, ∏ p, chr (s p) (flux (torusPlaquettes L L) t p) =
      if flux (torusPlaquettes L L) t = 1 then (Fintype.card G : ℂ) ^ L ^ 2 else 0 := by
    have h3 := (prod_univ_sum (fun _ : ZMod L × ZMod L ↦ (univ : Finset (Dual G)))
      fun p χ ↦ chr χ (flux (torusPlaquettes L L) t p)).symm
    rw [Fintype.piFinset_univ] at h3
    rw [h3]
    simp only [sum_dual_chr]
    split_ifs with h
    · simp only [h, Pi.one_apply, ite_true]
      rw [prod_const, card_univ,
        Fintype.card_prod, ZMod.card, sq]
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
      exact prod_eq_zero (mem_univ p) (ite_eq_right hp)
  rw [Matrix.sum_apply, sum_congr rfl fun γ _ ↦ h1 γ]
  simp only [phase, ← sum_mul, h2]
  rw [← mul_sum, Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul, sum_dual_chr]
  rw [Matrix.smul_apply, Matrix.map_apply, sum_gaugeMatrix_apply, ← ht, smul_eq_mul]
  by_cases h3 : flux (torusPlaquettes L L) t = 1 <;>
    by_cases h4 : rowHolonomy (M := L) (0 : ZMod L) t = 1 <;>
      by_cases h5 : columnHolonomy (N := L) (0 : ZMod L) t = 1 <;> simp [h3, h4, h5, pow_succ]
  ring

/-- **One kernel** gives the sum over the global group. -/
theorem conjTranspose_dualKernel_mul (γ : Dual G × Dual G) :
    (dualKernel (L := L) γ)ᴴ * dualKernel (L := L) γ = ((Fintype.card G : ℂ) ^ (2 * L ^ 2)) •
      (SpaceTime.globalSum 2 L (Dual G)).map ((↑) : ℝ → ℂ) := by
  classical
  ext s s'
  have h0 : Fintype.card (TorusLink L L) = 2 * L ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    ring
  have h1 : ((dualKernel (L := L) γ)ᴴ * dualKernel (L := L) γ) s s' =
      dot (phase γ (configEquiv (Dual G) L s)) (phase γ (configEquiv (Dual G) L s')) := by
    rw [Matrix.mul_apply]; rfl
  have h2 : SpaceTime.globalSum 2 L (Dual G) s s' =
      if ∃ k : Dual G, s' = fun v ↦ k * s v then 1 else 0 := by
    rw [SpaceTime.globalSum, Matrix.sum_apply]
    simp only [shiftOperator, of_apply]
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      rw [sum_eq_single k⁻¹]
      · refine ite_eq_left (funext fun v ↦ ?_)
        simp only [Pi.mul_apply]
        rw [mul_comm k, mul_inv_cancel_right]
      · intro k' _ hk'
        refine ite_eq_right fun h3 ↦ hk' ?_
        have h4 := congrFun h3 0
        simp only [Pi.mul_apply] at h4
        rw [mul_comm k, mul_assoc, left_eq_mul] at h4
        exact eq_inv_of_mul_eq_one_right h4
      · exact fun h3 ↦ (h3 (mem_univ _)).elim
    · refine sum_eq_zero fun k _ ↦ ite_eq_right fun h3 ↦ h ⟨k⁻¹, funext fun v ↦ ?_⟩
      rw [h3, Pi.mul_apply, mul_comm (s' v), inv_mul_cancel_left]
  have h3 : ratio (configEquiv (Dual G) L s') = ratio (configEquiv (Dual G) L s) ↔
      ∃ k : Dual G, s' = fun v ↦ k * s v := by
    rw [ratio_eq_iff]
    exact exists_congr fun k ↦ (configEquiv (Dual G) L).injective.eq_iff
      (a := s') (b := fun v ↦ k * s v)
  rw [h1, dot_phase, Matrix.smul_apply, Matrix.map_apply, h2, h0]
  simp only [h3, smul_eq_mul]
  split_ifs <;> simp

/-! ### The trace over the gauge-invariant states -/

/-- The exponential of a real matrix as a complex matrix. -/
theorem map_exp_ofReal {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℝ) (u : ℝ) :
    (NormedSpace.exp (u • A)).map ((↑) : ℝ → ℂ) =
      NormedSpace.exp ((u : ℂ) • A.map ((↑) : ℝ → ℂ)) := by
  set f : Matrix X X ℝ →+* Matrix X X ℂ := Complex.ofRealHom.mapMatrix with hf
  have hfc : Continuous f := continuous_id.matrix_map Complex.continuous_ofReal
  have h1 : f (NormedSpace.exp (u • A)) = NormedSpace.exp (f (u • A)) :=
    NormedSpace.map_exp f hfc _
  have h2 : f (u • A) = (u : ℂ) • A.map ((↑) : ℝ → ℂ) := by
    ext i j
    simp [hf]
  rw [h2] at h1
  exact h1

theorem trace_map_ofReal {X : Type*} [Fintype X] (A : Matrix X X ℝ) :
    (A.map ((↑) : ℝ → ℂ)).trace = (A.trace : ℂ) := by
  simp [trace]

/-- **The trace over the gauge-invariant states** is a sum over the twists of the dual Potts
model. -/
theorem trace_gaugeSum_mul_exp (a b u : ℝ) :
    (Fintype.card G : ℝ) ^ (L ^ 2 + 1) *
      ((∑ k, gaugeMatrix (G := G) (L := L) k) * NormedSpace.exp (u • groupMatrix G L a b)).trace =
    (Fintype.card G : ℝ) ^ (2 * L ^ 2) * ∑ γ : Dual G × Dual G,
      (SpaceTime.globalSum 2 L (Dual G) *
        NormedSpace.exp (u • SpaceTime.pottsMatrix (spaceTwists γ) a b)).trace := by
  set eM := NormedSpace.exp ((u : ℂ) • (groupMatrix G L a b).map ((↑) : ℝ → ℂ)) with heM
  have hmul : ∀ {X : Type _} [Fintype X] (A B : Matrix X X ℝ), (A * B).map ((↑) : ℝ → ℂ) =
      A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) := fun A B ↦ by
    ext i j
    simp [Matrix.mul_apply]
  have h1 : ∀ γ : Dual G × Dual G,
      eM * dualKernel (L := L) γ = dualKernel (L := L) γ *
        NormedSpace.exp ((u : ℂ) • dualMatrix (L := L) γ a b) := fun γ ↦ by
    refine LGT.exp_mul_eq_mul_exp ?_
    rw [Matrix.smul_mul, groupMatrix_mul_dualKernel, Matrix.mul_smul]
  have h2 : ∀ γ : Dual G × Dual G,
      (dualKernel (L := L) γ * (dualKernel (L := L) γ)ᴴ * eM).trace =
        (Fintype.card G : ℂ) ^ (2 * L ^ 2) * ((SpaceTime.globalSum 2 L (Dual G) *
          NormedSpace.exp (u • SpaceTime.pottsMatrix (spaceTwists γ) a b)).trace : ℂ) := fun γ ↦ by
    rw [trace_mul_comm, ← Matrix.mul_assoc, h1, trace_mul_comm, ← Matrix.mul_assoc,
      conjTranspose_dualKernel_mul, ← trace_map_ofReal, hmul, map_exp_ofReal, Matrix.smul_mul,
      trace_smul, smul_eq_mul]
    rfl
  have h3 : ((∑ γ : Dual G × Dual G, dualKernel (L := L) γ * (dualKernel (L := L) γ)ᴴ) *
      eM).trace = (Fintype.card G : ℂ) ^ (L ^ 2 + 1) *
        (((∑ k, gaugeMatrix (G := G) (L := L) k) *
          NormedSpace.exp (u • groupMatrix G L a b)).trace : ℂ) := by
    rw [sum_dualKernel_mul, ← trace_map_ofReal, hmul, map_exp_ofReal, Matrix.smul_mul, trace_smul,
      smul_eq_mul]
  rw [Matrix.sum_mul, trace_sum, sum_congr rfl fun γ _ ↦ h2 γ, ← mul_sum] at h3
  exact_mod_cast h3.symm

/-! ### The traces for decaying dual clusters -/

/-- **The trace over the gauge-invariant functions** in terms of the dual Potts models. -/
theorem trace_gauge_eq_sum (a b u : ℝ) :
    ((Fintype.card G : ℝ) ^ L ^ 2)⁻¹ * ((∑ g, gaugeMatrix (G := G) (L := L) g) *
      NormedSpace.exp (u • groupMatrix G L a b)).trace =
        (Fintype.card G : ℝ)⁻¹ * ∑ γ : Dual G × Dual G, (SpaceTime.globalSum 2 L (Dual G) *
          NormedSpace.exp (u • SpaceTime.pottsMatrix (spaceTwists γ) a b)).trace := by
  have h1 := trace_gaugeSum_mul_exp (G := G) (L := L) a b u
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have h3 : q ^ (2 * L ^ 2) = q ^ L ^ 2 * q ^ L ^ 2 := by rw [two_mul, pow_add]
  rw [h3, pow_succ] at h1
  have h4 : q ^ L ^ 2 ≠ 0 := pow_ne_zero _ hq0.ne'
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff h4 hq0.ne']
  refine mul_left_cancel₀ h4 ?_
  linear_combination h1

open SpaceTime in
/-- **The trace over the gauge-invariant states** is `q² e^{k L E}` at the times `k L`,
`k = 1, 2, 3`, up to an exponentially small relative error. The constants are the same for all
smaller couplings `a`. -/
theorem exists_sectorTrace {a' b c : ℝ} (H : HasDecay (Dual G) 2 a' b c) (hc : 0 < c)
    (hb : 0 < b) : ∃ c' : ℝ, 0 < c' ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ a ∈ Set.Ioc 0 a', ∃ E : ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        ((Fintype.card G : ℝ) ^ L ^ 2)⁻¹ * ((∑ g, gaugeMatrix (G := G) (L := L) g) *
          NormedSpace.exp ((k * L : ℝ) • groupMatrix G L a b)).trace ∈ Set.Icc
            ((Fintype.card G : ℝ) ^ 2 * Real.exp (k * L * E - 4 * L * Real.exp (-(c' * L))))
            ((Fintype.card G : ℝ) ^ 2 * Real.exp (k * L * E + 4 * L * Real.exp (-(c' * L)))) := by
  obtain ⟨Δ, c', hΔ, hc', M₀, hlev⟩ := H.exists_levels hc hb
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.1 (eventually_mul_pow_le hc' (2 / Δ) 0)
  refine ⟨c', hc', max M₀ L₁, fun L _ hL a ha ↦ ?_⟩
  have hsmall := hL₁ L ((le_max_right _ _).trans hL)
  simp only [pow_zero, mul_one, zero_mul, neg_zero, Real.exp_zero] at hsmall
  rw [div_mul_eq_mul_div, div_le_one hΔ] at hsmall
  obtain ⟨E, hE⟩ := hlev L ((le_max_left _ _).trans hL) a ha
  refine ⟨E, fun k hk1 hk3 ↦ ?_⟩
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hqD : (Fintype.card (Dual G) : ℝ) = q := by rw [card_dual]
  set x := Real.exp (-(c' * L)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n := L)
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk3r : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  have hkL : (0 : ℝ) ≤ k * L := by positivity
  -- one twist
  have key : ∀ γ : Dual G × Dual G, (globalSum 2 L (Dual G) *
      NormedSpace.exp ((k * L : ℝ) • pottsMatrix (spaceTwists γ) a b)).trace ∈ Set.Icc
        (q * Real.exp (k * L * E - 4 * L * x)) (q * Real.exp (k * L * E + 4 * L * x)) := fun γ ↦ by
    obtain ⟨i₀, h1, h2, h3⟩ := hE (spaceTwists γ)
    set M := pottsMatrix (M := L) (spaceTwists γ) a b with hM
    have hMh : M.IsHermitian := isHermitian_pottsMatrix (spaceTwists γ) a b
    change |hMh.eigenvalues i₀ - E| ≤ x at h1
    change ∀ i ≠ i₀, hMh.eigenvalues i ≤ E - Δ at h2
    change ∑ i ∈ univ.erase i₀, Real.exp (L * (hMh.eigenvalues i - hMh.eigenvalues i₀)) ≤ x at h3
    have h1' := abs_le.1 h1
    have h₀ : ∀ i, i ≠ i₀ → hMh.eigenvalues i < hMh.eigenvalues i₀ := fun i hi ↦ by
      linarith [h2 i hi]
    have hP := isHermitian_globalSum (d := 2) (M := L) (K := Dual G)
    have hP2 : globalSum 2 L (Dual G) * globalSum 2 L (Dual G) = q • globalSum 2 L (Dual G) := by
      rw [← hqD]; exact globalSum_mul_self
    have hr : globalSum 2 L (Dual G) *ᵥ hMh.eigenfunction i₀ = q • hMh.eigenfunction i₀ := by
      rw [← hqD]
      refine globalSum_mulVec_of_invariant fun g s ↦ ?_
      exact hMh.top_comp_eq h₀ (fun U U' hU ↦ pottsMatrix_nonneg _ hb.le hU)
        (Equiv.piCongrRight fun _ ↦ Equiv.mulLeft g) (fun U U' ↦ pottsMatrix_mul _ a b g U U') s
    have hdiff : |k * L * hMh.eigenvalues i₀ - k * L * E| ≤ 3 * L * x := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hkL]
      have h4 : (k : ℝ) * L ≤ 3 * L := by nlinarith
      exact mul_le_mul h4 h1 (abs_nonneg _) (by positivity)
    have hdiff' := abs_le.1 hdiff
    have hLx : x ≤ L * x := le_mul_of_one_le_left hx0.le hL1
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hq0.le)
        (hMh.le_trace_mul_exp hP hP2 hq0 hr (hMh.dotProduct_eigenfunction_self i₀)
          (hMh.mulVec_eigenfunction i₀) (k * L))
      linarith
    · rw [hMh.trace_mul_exp_smul]
      have h4 : ∑ i, Real.exp (k * L * hMh.eigenvalues i) ≤
          Real.exp (k * L * hMh.eigenvalues i₀) * (1 + x) := by
        rw [← add_sum_erase _ _ (mem_univ i₀), mul_add, mul_one]
        refine add_le_add_right ?_ _
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
        rw [mul_sum]
        refine sum_le_sum fun i hi ↦ ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h5 := h₀ i (ne_of_mem_erase hi)
        have h6 : (L : ℝ) ≤ k * L := le_mul_of_one_le_left (by linarith) hk1r
        nlinarith
      calc _ ≤ ∑ i, Real.exp (k * L * hMh.eigenvalues i) * q := sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hMh.element_le hP hP2 hq0 i) (Real.exp_pos _).le
        _ ≤ Real.exp (k * L * hMh.eigenvalues i₀) * (1 + x) * q := by
            rw [← sum_mul]; exact mul_le_mul_of_nonneg_right h4 hq0.le
        _ ≤ Real.exp (k * L * hMh.eigenvalues i₀) * Real.exp x * q := by
            have := Real.add_one_le_exp x
            gcongr
            linarith
        _ = q * Real.exp (k * L * hMh.eigenvalues i₀ + x) := by rw [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hq0.le
  have hcard : (Fintype.card (Dual G × Dual G) : ℝ) = q ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, hqD, sq]
  rw [trace_gauge_eq_sum, ← hq]
  have h5 : ∀ y : ℝ, q⁻¹ * ∑ _γ : Dual G × Dual G, q * y = q ^ 2 * y := fun y ↦ by
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
    field_simp
  rw [Set.mem_Icc, ← h5, ← h5]
  exact ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun γ _ ↦ (key γ).1) (inv_nonneg.2 hq0.le),
    mul_le_mul_of_nonneg_left (sum_le_sum fun γ _ ↦ (key γ).2) (inv_nonneg.2 hq0.le)⟩

end LGT.AbelianFields

end
