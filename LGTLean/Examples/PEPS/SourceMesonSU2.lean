/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.SourceSymmetrySU2
import LGTLean.States.PEPS.Fermionic.MatterPairing

/-!
# The `SU(2)` state at `x = z = 0` is a condensate of mesons on single links

For `x = z = 0` the matrix `T(t, x, z)` of Zohar, Wahl, Burrello and Cirac couples the virtual modes
only to the matter (`LGT.FermionicPEPS.SU2.IsMatterForm`). In every background field `𝒢` the state
without the virtual modes is then

`∏_{e, m, n} (1 - τ_e U_{mn}(𝒢_e) ψ†_m(x) ψ†_n(x')) |Ω⟩`,

a product over the links `e` from `x` to `x'` and the colours `m, n`, with commuting factors
(`LGT.FermionicPEPS.SU2.legState_projectedState_eq_prod`). Here `τ_e` is the product of the
couplings of `ψ` to the two legs of the link, that is `-η⁻² t²` on a horizontal and `-η⁻⁴ t²` on a
vertical link, which is `i t²` and `t²` for `η = e^{iπ/4}`; and `U` is the doublet if `x` is even
and its contragredient if `x` is odd. This is the function `f` that the source leaves open. The
graph is any finite bipartite graph whose links have one of two directions.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, `T0matrix`, lines
569–580, and lines 1654–1661.

## Main definitions

* `LGT.FermionicPEPS.SU2.IsMatterForm` — the virtual modes couple only to the matter.
* `LGT.FermionicPEPS.SU2.mesonCoupling` — the coupling `τ_e`.
* `LGT.FermionicPEPS.SU2.mesonAmplitude` — the amplitude of a meson in a background field.
* `LGT.FermionicPEPS.SU2.mesonOperator` — the operator that creates the mesons.

## Main results

* `LGT.FermionicPEPS.SU2.legState_projectedState_of_isMatterForm` — the state as a Gaussian state of
  the matter.
* `LGT.FermionicPEPS.SU2.legState_projectedState_eq_prod` — the state as a product.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace SU2

open PlaquetteExpansion FermionFock SU2Half SU2Irreps GaugedSU2

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} (dir : E → Bool)

/-- **The virtual modes couple only to the matter**: the matrix in the legs `ψ, l, d, r, u` vanishes
except in the row and the column of `ψ`. Source: arXiv:1607.08115, `T0matrix`, lines 569–580. -/
def IsMatterForm (T : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  ∀ p q, (p = 0 ↔ q = 0) → T p q = 0

/-- **At `x = z = 0` the virtual modes couple only to the matter.** Source: arXiv:1607.08115, lines
569–581. -/
theorem isMatterForm_sourceMatrix (η t : ℂ) : IsMatterForm (sourceMatrix η t 0 0) := by
  intro p q
  fin_cases p <;> fin_cases q <;> simp [sourceMatrix]

/-- **The coupling of a meson on a link** of the direction `b`: the product of the couplings of `ψ`
to the outgoing and to the incoming leg. -/
def mesonCoupling (T : Matrix (Fin 5) (Fin 5) ℂ) (b : Bool) : ℂ :=
  T 0 (outLabel b) * T 0 (inLabel b)

/-- On a horizontal link the coupling is `-η⁻² t²`. -/
theorem mesonCoupling_sourceMatrix_false (η t x z : ℂ) :
    mesonCoupling (sourceMatrix η t x z) false = -(η⁻¹ ^ 2 * t ^ 2) := by
  simp only [mesonCoupling, outLabel, inLabel, sourceMatrix, of_apply, Bool.false_eq_true,
    ite_false, cons_val]
  ring

/-- On a vertical link the coupling is `-η⁻⁴ t²`. -/
theorem mesonCoupling_sourceMatrix_true (η t x z : ℂ) :
    mesonCoupling (sourceMatrix η t x z) true = -(η⁻¹ ^ 4 * t ^ 2) := by
  simp only [mesonCoupling, outLabel, inLabel, sourceMatrix, of_apply, ite_true, cons_val]
  ring

variable {even : V → Prop} [DecidablePred even] {T : Matrix (Fin 5) (Fin 5) ℂ}

omit [Fintype V] in
/-- The pairs created at the vertices, mode by mode. -/
theorem vertexPairs_leg_apply (hT : IsLegForm T) (i j : SiteMode V E (Fin 2) (Fin 2)) :
    vertexPairs (vertexMatrix fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v)) i j =
      if modeVertex Λ j = modeVertex Λ i then
        legBlock T (label dir i) (label dir j) (component i) (component j) else 0 := by
  rw [vertexPairs, blockDiagonal'_vertexEquiv]
  split_ifs with h
  · exact vertexMatrix_leg_apply dir hT _ _ _
  · rfl

omit [Fintype V] in
/-- **The amplitudes of the mesons on a link**: `τ_e U_{mn}(g)` for the colour `m` at the origin and
`n` at the end of the link. -/
theorem mesonMatrix_leg_apply (hT : IsLegForm T) (e : E) (g : SU2) (i j : Σ _ : V, Fin 2) :
    mesonMatrix (fun e ↦ stagger (¬even (Λ.src e)) doublet)
        (vertexMatrix fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v))
        (fun _ ↦ ε) e g i j =
      if i.1 = Λ.src e ∧ j.1 = Λ.dst e then
        mesonCoupling T (dir e) * stagger (even (Λ.src e)) doublet g i.2 j.2 else 0 := by
  have hO : ∀ a, outCoupling (vertexMatrix fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v)
      (legIndex dir v)) e i a = if i.1 = Λ.src e then
        T 0 (outLabel (dir e)) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i.2 a else 0 := fun a ↦ by
    rw [outCoupling, of_apply, vertexPairs_leg_apply dir hT]
    refine ite_congr (propext eq_comm) (fun _ ↦ ?_) fun _ ↦ rfl
    cases h : dir e <;> simp [legBlock, label, component, outLabel, h]
  have hI : ∀ a, inCoupling (vertexMatrix fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v)
      (legIndex dir v)) e j a = if j.1 = Λ.dst e then
        T 0 (inLabel (dir e)) * ε j.2 a else 0 := fun a ↦ by
    rw [inCoupling, of_apply, vertexPairs_leg_apply dir hT]
    refine ite_congr (propext eq_comm) (fun _ ↦ ?_) fun _ ↦ rfl
    cases h : dir e <;> simp [legBlock, label, component, inLabel, h]
  have hU : dualHom (stagger (¬even (Λ.src e)) doublet) g = stagger (even (Λ.src e)) doublet g := by
    by_cases h : even (Λ.src e)
    · rw [stagger_of_pos h, stagger_of_neg (not_not.mpr h), dualHom_apply, dualHom_apply, inv_inv,
        transpose_transpose]
    · rw [stagger_of_neg h, stagger_of_pos h]
  have hε : ε.map star * εᵀ = 1 := by
    rw [show ε.map star = ε by ext i j; fin_cases i <;> fin_cases j <;> simp [ε], ε_mul_transpose]
  rw [mesonMatrix, hU]
  generalize stagger (even (Λ.src e)) doublet g = U
  by_cases h1 : i.1 = Λ.src e
  · by_cases h2 : j.1 = Λ.dst e
    · have h4 := congrFun₂ (show U * ε.map star * εᵀ = U by rw [Matrix.mul_assoc, hε,
        Matrix.mul_one]) i.2 j.2
      rw [ite_eq_left ⟨h1, h2⟩, ← h4]
      simp only [Matrix.mul_apply, transpose_apply, hO, hI, ite_eq_left h1, ite_eq_left h2,
        mesonCoupling, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.sum_univ_two]
      ring
    · rw [ite_eq_right fun h ↦ h2 h.2, Matrix.mul_apply]
      simp [hI, h2]
  · rw [ite_eq_right fun h ↦ h1 h.1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
    simp [hO, h1]

variable {hbip : ∀ e, even (Λ.dst e) ↔ ¬even (Λ.src e)}

/-- **The state at `x = z = 0` in a background field is a Gaussian state of the matter** whose pairs
are mesons on single links. Source: arXiv:1607.08115, lines 1654–1661. -/
theorem legState_projectedState_of_isMatterForm (hT : IsLegForm T) (h0 : IsMatterForm T)
    (g : E → SU2) :
    (legState dir hbip hT).projectedState g =
      prodVec (gaussianState (-∑ e, mesonMatrix (fun e ↦ stagger (¬even (Λ.src e)) doublet)
        (vertexMatrix fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v))
        (fun _ ↦ ε) e (g e))) 1 := by
  unfold legState staggeredState staggeredGaussian
  refine gaussian_projectedState_of_matter (fun i j ↦ ?_) (fun i j ↦ ?_) (fun e ↦ ?_) g
  · rw [vertexPairs_leg_apply dir hT]
    split_ifs
    · simp [legBlock, label, h0 0 0 Iff.rfl]
    · rfl
  · rw [vertexPairs_leg_apply dir hT]
    split_ifs
    · have h1 : ∀ i : (Σ _ : E, Fin 2) ⊕ Σ _ : E, Fin 2,
          label dir (.inr i : SiteMode V E (Fin 2) (Fin 2)) ≠ 0 := by
        rintro (i | i) <;> cases h : dir i.1 <;> simp [label, h]
      rw [legBlock, h0 _ _ (iff_of_false (h1 i) (h1 j))]
      simp
    · rfl
  · rw [singletBond_sub_transpose, one_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ε]

variable (Λ even T) in
/-- **The amplitude `-τ_e U_{mn}(g_e)` of a meson** with the colours `m` and `n` at the two ends of
the link `e`. -/
def mesonAmplitude (g : E → SU2) (i : E × Fin 2 × Fin 2) : ℂ :=
  -(mesonCoupling T (dir i.1) * stagger (even (Λ.src i.1)) doublet (g i.1) i.2.1 i.2.2)

variable (Λ even T) in
/-- **The operator that creates the mesons** in the background field `g`:
`∏_{e, m, n} (1 - τ_e U_{mn}(g_e) ψ†_m(x) ψ†_n(x'))` over the links `e` from `x` to `x'` and the
colours. Source: arXiv:1607.08115, lines 1654–1661. -/
def mesonOperator (g : E → SU2) : Module.End ℂ (Fock (Σ _ : V, Fin 2)) :=
  pairProduct Finset.univ (fun i : E × Fin 2 × Fin 2 ↦ ⟨Λ.src i.1, i.2.1⟩)
    (fun i ↦ ⟨Λ.dst i.1, i.2.2⟩) (mesonAmplitude Λ dir even T g)

/-- The Gaussian state of the mesons as a product. -/
private theorem gaussianOp_mesonMatrix (hT : IsLegForm T) (g : E → SU2) :
    gaussianOp (-∑ e, mesonMatrix (fun e ↦ stagger (¬even (Λ.src e)) doublet)
        (vertexMatrix fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v))
        (fun _ ↦ ε) e (g e)) = mesonOperator Λ dir even T g := by
  rw [mesonOperator, ← exp_sum_pair, gaussianOp, map_neg, map_sum, Fintype.sum_prod_type,
    ← Finset.sum_neg_distrib]
  refine congrArg IsNilpotent.exp (Finset.sum_congr rfl fun e _ ↦ ?_)
  rw [quadratic, pairingOf_apply]
  simp only [mesonMatrix_leg_apply dir hT, mesonAmplitude, id, neg_smul, Finset.sum_neg_distrib,
    ite_smul, zero_smul, Fintype.sum_sigma, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_single (Λ.src e) (fun x _ hx ↦ by simp [hx]) (by simp)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single (Λ.dst e) (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp

/-- **The state at `x = z = 0` is a condensate of mesons on single links**: in the background field
`g` it is the product over the links and the colours of `1 - τ_e U_{mn}(g_e) ψ†_m(x) ψ†_n(x')`,
applied to the vacuum. Source: arXiv:1607.08115, lines 1654–1661, where the coefficient is written
`t² f(m, n, x, x')`. -/
theorem legState_projectedState_eq_prod (hT : IsLegForm T) (h0 : IsMatterForm T) (g : E → SU2) :
    (legState dir hbip hT).projectedState g = prodVec (mesonOperator Λ dir even T g 1) 1 := by
  rw [legState_projectedState_of_isMatterForm dir hT h0, gaussianState,
    gaussianOp_mesonMatrix dir hT]

end SU2

end FermionicPEPS

end LGT

end
