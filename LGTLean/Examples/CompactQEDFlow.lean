/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDEquationsOfMotion
import LGTLean.Net.LocalFlow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Existence and uniqueness for the equations of motion of the periodic Gaussian states

The equations of motion of the source for the parameters `γ_k = γ_k^R + iγ_k^I` of the periodic
Gaussian states of compact QED on the `L × L` torus are an autonomous differential equation
`ż = F(z)` for `z ∈ ℂ^𝒦`, `𝒦` a set of representatives of the momenta `k ≠ 0` modulo the sign, on
the open set of the admissible parameters `Re z_k > 0`. The vector field is

`F(z)_k = -(i/2) Σ_{k' ∈ 𝒦} (G⁻¹)_{kk'} (∂E/∂γ_{k'}^R + i ∂E/∂γ_{k'}^I)`

(`LGT.CompactQED.velocity`). It is smooth (`LGT.CompactQED.contDiffAt_velocity`), because the
vectors of `ℓ²` with the coordinates `P(n) Φ_z(n)`, `P` of polynomial growth, are holomorphic
functions of `z` in the norm of `ℓ²`, and `G` and the gradient are made of their scalar products.
So, for all initial values with `γ_k^R > 0`:

* there is a solution for a short time (`LGT.CompactQED.exists_isSolution`);
* two solutions on an open interval that agree at one time are equal
  (`LGT.CompactQED.IsSolution.eqOn`);
* a solution on `(a, b)` with `m ≤ γ_k^R` and `|γ_k^R|, |γ_k^I| ≤ M`, `m > 0`, extends beyond `b`
  (`LGT.CompactQED.IsSolution.exists_extension`);
* the variational energy is constant along the solutions
  (`LGT.CompactQED.IsSolution.varEnergy_eq`).

**Open: existence for all times.** By the third statement a solution ends at a finite time only if
some `γ_k^R` comes arbitrarily close to `0` or some `γ_k` is unbounded. The conservation of the
energy bounds the electric energy, but does not by itself exclude this. For example, for `ε = 0`
and real `γ → 0` the state tends to the vacuum of the electric field, whose energy is finite, while
the tangent vectors divided by `‖Φ_z‖` tend to zero and `G⁻¹` is unbounded.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 486–500.
-/

open Finset Complex LGT.SquareTorus LGT.ConstrainedTheta ManyBody ManyBody.ExpFamily Matrix
open Filter Topology
open scoped Real ComplexConjugate InnerProductSpace lp ComplexOrder

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ} [NeZero L] {ι : Type*} {ρ : ι → Momentum L}

/-! ### The parameters of the representatives -/

/-- The representative of the class `{k, -k}`. -/
def IsHalfSystem.index (hρ : IsHalfSystem ρ) (k : Momentum L) : ι :=
  (hρ k).choose

theorem IsHalfSystem.index_eq (hρ : IsHalfSystem ρ) {k : Momentum L} {i : ι}
    (h : k = ρ i ∨ k = (ρ i).neg) : hρ.index k = i :=
  (hρ k).unique (hρ k).choose_spec.1 h

/-- The parameters `γ_k`, `k ≠ 0`, with `γ_{-k} = γ_k` and the values `z` on the representatives;
the value at `k = 0`, which does not occur, is `0`. -/
def IsHalfSystem.extend (hρ : IsHalfSystem ρ) (z : ι → ℂ) (k : ZMod L × ZMod L) : ℂ :=
  open Classical in if hk : k ≠ 0 then z (hρ.index ⟨k, hk⟩) else 0

section Extend

variable (hρ : IsHalfSystem ρ) (z : ι → ℂ)

theorem IsHalfSystem.extend_momentum (k : Momentum L) : hρ.extend z k = z (hρ.index k) :=
  dite_eq_left k.property

theorem IsHalfSystem.extend_apply (i : ι) : hρ.extend z (ρ i) = z i := by
  rw [hρ.extend_momentum, hρ.index_eq (.inl rfl)]

theorem IsHalfSystem.extend_neg (k : ZMod L × ZMod L) : hρ.extend z (-k) = hρ.extend z k := by
  by_cases hk : k = 0
  · rw [hk, neg_zero]
  · let q : Momentum L := ⟨k, hk⟩
    change hρ.extend z q.neg = hρ.extend z q
    rw [hρ.extend_momentum, hρ.extend_momentum]
    refine congrArg z (hρ.index_eq ?_)
    rcases (hρ q).choose_spec.1 with h | h
    · exact .inr (congrArg Momentum.neg h)
    · exact .inl ((congrArg Momentum.neg h).trans (Momentum.neg_neg _))

/-- Even parameters are determined by their values on the representatives. -/
theorem IsHalfSystem.extend_eq {f : ZMod L × ZMod L → ℂ} (hf : ∀ k ≠ 0, f (-k) = f k)
    {k : ZMod L × ZMod L} (hk : k ≠ 0) : hρ.extend (fun i ↦ f (ρ i)) k = f k := by
  let q : Momentum L := ⟨k, hk⟩
  change hρ.extend (fun i ↦ f (ρ i)) q = f q
  rw [hρ.extend_momentum]
  rcases (hρ q).choose_spec.1 with h | h
  · exact congrArg (fun q : Momentum L ↦ f q) h.symm
  · refine Eq.trans ?_ (congrArg (fun q : Momentum L ↦ f q) h).symm
    exact (hf _ (ρ _).property).symm

theorem IsHalfSystem.re_extend_pos {z : ι → ℂ} (hz : ∀ i, 0 < (z i).re) (k : ZMod L × ZMod L)
    (hk : k ≠ 0) : 0 < (hρ.extend z k).re := by
  rw [show hρ.extend z k = _ from hρ.extend_momentum z ⟨k, hk⟩]
  exact hz _

end Extend

/-! ### Only the parameters at `k ≠ 0` occur -/

theorem stateVec_congr {g h g₁ h₁ : ZMod L × ZMod L → ℝ} (hg : ∀ k ≠ 0, g k = g₁ k)
    (hh : ∀ k ≠ 0, h k = h₁ k) (ε : ZMod L × ZMod L → ℝ) (u : Heights L ℤ → ℂ) :
    stateVec g h ε u = stateVec g₁ h₁ ε u := by
  have h1 : stateParam g h = stateParam g₁ h₁ := funext fun k ↦ by
    rw [stateParam, stateParam, zParam, zParam, hg k k.property, hh k k.property]
  rw [stateVec, stateVec, h1]

theorem tangentVec_congr {g h g₁ h₁ : ZMod L × ZMod L → ℝ} (hg : ∀ k ≠ 0, g k = g₁ k)
    (hh : ∀ k ≠ 0, h k = h₁ k) (ε : ZMod L × ZMod L → ℝ) (k : Momentum L) :
    tangentVec g h ε k = tangentVec g₁ h₁ ε k := by
  rw [tangentVec, tangentVec, stateVec_congr hg hh, zParam, zParam, hg k k.property,
    hh k k.property]

section Congr

variable [Fintype ι] [DecidableEq ι] {g h g₁ h₁ g' h' g₁' h₁' : ZMod L × ZMod L → ℝ}

/-- The equations of motion depend only on the parameters and velocities at `k ≠ 0`. -/
theorem equationsOfMotion_congr (hg : ∀ k ≠ 0, g k = g₁ k) (hh : ∀ k ≠ 0, h k = h₁ k)
    (hg' : ∀ k ≠ 0, g' k = g₁' k) (hh' : ∀ k ≠ 0, h' k = h₁' k) (even_g : ∀ k, g (-k) = g k)
    (even_h : ∀ k, h (-k) = h k) (even_g₁ : ∀ k, g₁ (-k) = g₁ k) (even_h₁ : ∀ k, h₁ (-k) = h₁ k)
    (h0 : ∀ k ≠ 0, 0 < g k) (hρ : IsHalfSystem ρ) (e : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    EquationsOfMotion e ε ρ g h g' h' ↔ EquationsOfMotion e ε ρ g₁ h₁ g₁' h₁' := by
  have h0' : ∀ k ≠ 0, 0 < g₁ k := fun k hk ↦ hg k hk ▸ h0 k hk
  rw [← isRealTimeVelocity_iff_equationsOfMotion even_g even_h h0 e 0 ε hρ,
    ← isRealTimeVelocity_iff_equationsOfMotion even_g₁ even_h₁ h0' e 0 ε hρ]
  have h1 : gaussianElt e 0 g h ε h0 = gaussianElt e 0 g₁ h₁ ε h0' :=
    Subtype.ext (stateVec_congr hg hh ε _)
  simp only [h1, tangentVec_congr hg hh, hg' _ (ρ _).property, hh' _ (ρ _).property]

end Congr

/-! ### The vector field -/

section Velocity

variable [Fintype ι] [DecidableEq ι]

/-- **The vector field of the equations of motion**,
`F(z)_k = -(i/2) Σ_{k' ∈ 𝒦} (G⁻¹)_{kk'} (∂E/∂γ_{k'}^R + i ∂E/∂γ_{k'}^I)`. Source:
arXiv:2006.10038v2, lines 497–500. -/
def velocity (e : ℝ) (ε : ZMod L × ZMod L → ℝ) (hρ : IsHalfSystem ρ) (z : ι → ℂ) (i : ι) : ℂ :=
  let g := fun k ↦ (hρ.extend z k).re
  let h := fun k ↦ (hρ.extend z k).im
  1 / 2 * (-I * ∑ j, (of fun i j ↦ gram g h ε (ρ i) (ρ j))⁻¹ i j *
    (gradRe e g h ε (ρ j) + I * gradIm e g h ε (ρ j)))

theorem re_add_I_mul_im (z : ℂ) : (z.re + I * z.im : ℂ) = z := by
  rw [mul_comm, re_add_im]

/-- The equations of motion are the differential equation of the vector field. -/
theorem equationsOfMotion_iff_velocity (e : ℝ) (ε : ZMod L × ZMod L → ℝ) (hρ : IsHalfSystem ρ)
    (z z' : ι → ℂ) :
    EquationsOfMotion e ε ρ (fun k ↦ (hρ.extend z k).re) (fun k ↦ (hρ.extend z k).im)
      (fun k ↦ (hρ.extend z' k).re) (fun k ↦ (hρ.extend z' k).im) ↔
        z' = velocity e ε hρ z := by
  rw [EquationsOfMotion, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [re_add_I_mul_im, hρ.extend_apply, velocity]
  constructor <;> intro h
  · linear_combination -I * h + z' i * I_mul_I
  · rw [h]
    linear_combination -(1 / 2 * ∑ j,
      (of fun i j ↦ gram (fun k ↦ (hρ.extend z k).re) (fun k ↦ (hρ.extend z k).im) ε
        (ρ i) (ρ j))⁻¹ i j *
        (gradRe e (fun k ↦ (hρ.extend z k).re) (fun k ↦ (hρ.extend z k).im) ε (ρ j) +
          I * gradIm e (fun k ↦ (hρ.extend z k).re) (fun k ↦ (hρ.extend z k).im) ε (ρ j))) *
        I_mul_I

/-! ### Smoothness -/

/-- The admissible parameters. -/
def admissible (ι : Type*) : Set (ι → ℂ) :=
  {z | ∀ i, 0 < (z i).re}

omit [Fintype ι] [DecidableEq ι] in
theorem isOpen_admissible [Finite ι] : IsOpen (admissible ι) := by
  have : admissible ι = ⋂ i, {z | 0 < (z i).re} := by ext; simp [admissible]
  rw [this]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (continuous_re.comp (continuous_apply i))

variable {z : ι → ℂ}

omit [DecidableEq ι] in
/-- The vectors `P(n) Φ_z(n)` are smooth functions of the parameters, in the norm of `ℓ²`. -/
theorem contDiffAt_stateVec (hρ : IsHalfSystem ρ) (hz : z ∈ admissible ι)
    (ε : ZMod L × ZMod L → ℝ) {u : Heights L ℤ → ℂ} (hu : HeightPoly ε u) (n : ℕ) :
    ContDiffAt ℝ n (fun z ↦ stateVec (fun k ↦ (hρ.extend z k).re)
      (fun k ↦ (hρ.extend z k).im) ε u) z := by
  have h1 : ∀ z : ι → ℂ, stateParam (fun k ↦ (hρ.extend z k).re) (fun k ↦ (hρ.extend z k).im) =
      fun k : Momentum L ↦ π / 2 * (z (hρ.index k))⁻¹ := fun z ↦ funext fun k ↦ by
    rw [stateParam, zParam, re_add_I_mul_im, hρ.extend_momentum]
  have h2 : ContDiffAt ℂ n (fun (z : ι → ℂ) (k : Momentum L) ↦
      (π / 2 * (z (hρ.index k))⁻¹ : ℂ)) z :=
    contDiffAt_pi.mpr fun k ↦ contDiffAt_const.mul
      ((contDiff_apply ℂ (fun _ ↦ ℂ) (hρ.index k)).contDiffAt.inv fun h ↦ by
        have := hz (hρ.index k)
        rw [h] at this
        exact lt_irrefl _ this)
  have h3 := contDiffAt_vec (sum_heightWeight_nonneg ε) (fun _ ↦ summable_exp_heightWeight ε)
    (heightWeight_isPolyBounded ε) hu (isAdmissible_stateParam (hρ.re_extend_pos hz) ε
      (h := fun k ↦ (hρ.extend z k).im)) n
  rw [h1] at h3
  refine ((h3.comp z h2).restrict_scalars ℝ).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
  simp only [stateVec, h1, Function.comp_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- The inverse of a matrix is a smooth function of its entries. -/
theorem contDiffAt_inv_apply {E n : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E → Matrix n n ℂ} {x : E} {m : ℕ}
    (hA : ∀ i j, ContDiffAt ℝ m (fun x ↦ A x i j) x) (h0 : (A x).det ≠ 0) (i j : n) :
    ContDiffAt ℝ m (fun x ↦ (A x)⁻¹ i j) x := by
  have hdet : ∀ B : E → Matrix n n ℂ, (∀ i j, ContDiffAt ℝ m (fun x ↦ B x i j) x) →
      ContDiffAt ℝ m (fun x ↦ (B x).det) x := fun B hB ↦ by
    simp only [Matrix.det_apply]
    exact ContDiffAt.sum fun σ _ ↦ (contDiffAt_prod fun k _ ↦ hB _ _).const_smul _
  have h1 : (fun x ↦ (A x)⁻¹ i j) =
      fun x ↦ (A x).det⁻¹ * ((A x).updateRow j (Pi.single i 1)).det := funext fun x ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  rw [h1]
  refine ((hdet A hA).inv h0).mul (hdet _ fun k l ↦ ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hA k l

/-- **The vector field of the equations of motion is smooth** on the admissible parameters. -/
theorem contDiffAt_velocity (e : ℝ) (ε : ZMod L × ZMod L → ℝ) (hρ : IsHalfSystem ρ)
    (hz : z ∈ admissible ι) (n : ℕ) : ContDiffAt ℝ n (velocity e ε hρ) z := by
  let g : (ι → ℂ) → ZMod L × ZMod L → ℝ := fun z k ↦ (hρ.extend z k).re
  let h : (ι → ℂ) → ZMod L × ZMod L → ℝ := fun z k ↦ (hρ.extend z k).im
  have hg : ∀ z k, g z (-k) = g z k := fun z k ↦ congrArg re (hρ.extend_neg z k)
  have hh : ∀ z k, h z (-k) = h z k := fun z k ↦ congrArg im (hρ.extend_neg z k)
  let Φ := fun z ↦ gaussianState (g z) (h z) ε
  let v := fun z (i : ι) ↦ tangentVec (g z) (h z) ε (ρ i)
  let HΦ := fun z ↦ stateVec (g z) (h z) ε (fun q ↦ (electricEnergy e 0 ε q : ℂ)) +
    extendL2 (heightBasis L) (∑ p, magneticTerm e p) (Φ z)
  have hΦ : ContDiffAt ℝ n Φ z := contDiffAt_stateVec hρ hz ε (heightPoly_one ε) n
  have hv : ∀ i, ContDiffAt ℝ n (fun z ↦ v z i) z := fun i ↦ by
    refine ContDiffAt.smul (𝕜' := ℂ) ?_ (contDiffAt_stateVec hρ hz ε (heightPoly_weight ε _) n)
    have h1 : (fun z ↦ (π / 2 * mult (ρ i : ZMod L × ZMod L) *
        (zParam (g z) (h z) (ρ i) ^ 2)⁻¹ : ℂ)) = fun z ↦
          (π / 2 * mult (ρ i : ZMod L × ZMod L) * (z i ^ 2)⁻¹ : ℂ) := funext fun z ↦ by
      rw [zParam, re_add_I_mul_im, hρ.extend_apply]
    rw [h1]
    refine contDiffAt_const.mul (((contDiff_apply ℝ (fun _ ↦ ℂ) i).contDiffAt.pow 2).inv
      (pow_ne_zero 2 ?_))
    intro h
    have := hz i
    rw [h] at this
    exact lt_irrefl _ this
  have hH : ContDiffAt ℝ n HΦ z :=
    (contDiffAt_stateVec hρ hz ε (heightPoly_electricEnergy e 0 ε) n).add
      (((extendL2 (heightBasis L) (∑ p, magneticTerm e p)).restrictScalars ℝ).contDiff.contDiffAt
        |>.comp z hΦ)
  have hne : Φ z ≠ 0 := gaussianState_ne_zero (hg z) (hh z) (hρ.re_extend_pos hz) ε
  have hN : ContDiffAt ℝ n (fun z ↦ ((‖Φ z‖ ^ 2 : ℝ) : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (hΦ.norm_sq ℂ)
  have hN0 : ((‖Φ z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  have hP : ∀ i, ContDiffAt ℝ n (fun z ↦ orthPart (Φ z) (v z i)) z := fun i ↦ by
    simp only [orthPart_apply, ofReal_inv]
    exact (hv i).sub (((hN.inv hN0).mul (hΦ.inner ℂ (hv i))).smul hΦ)
  have hdiv : ∀ {F : (ι → ℂ) → ℂ}, ContDiffAt ℝ n F z →
      ContDiffAt ℝ n (fun z ↦ F z / ((‖Φ z‖ ^ 2 : ℝ) : ℂ)) z := fun hF ↦ by
    simp only [div_eq_mul_inv]
    exact hF.mul (hN.inv hN0)
  have hG : ∀ i j, ContDiffAt ℝ n (fun z ↦ tangentGram (Φ z) (v z) i j) z := fun i j ↦
    hdiv ((hP i).inner ℂ (hP j))
  have hdet : (tangentGram (Φ z) (v z)).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp
    (posDef_tangentGram hne (linearIndependent_orthPart_tangentVec
      (hρ.re_extend_pos hz) ε hρ)).isUnit).ne_zero
  have key : ContDiffAt ℝ n (fun z i ↦ -I * ∑ j, (tangentGram (Φ z) (v z))⁻¹ i j *
      (⟪orthPart (Φ z) (v z j), HΦ z⟫_ℂ / ((‖Φ z‖ ^ 2 : ℝ) : ℂ))) z :=
    contDiffAt_pi.mpr fun i ↦ contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦
      (contDiffAt_inv_apply hG hdet i j).mul (hdiv ((hP j).inner ℂ hH)))
  refine key.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_admissible.mem_nhds hz) fun z hz ↦ funext fun i ↦ ?_)
  have h0 : ∀ k ≠ 0, 0 < g z k := hρ.re_extend_pos hz
  have h1 : tangentGram (Φ z) (v z) = of fun i j ↦ gram (g z) (h z) ε (ρ i) (ρ j) := by
    ext i j
    exact tangentGram_eq_gram (hg z) (hh z) h0 ε ρ i j
  have h2 : ∀ j, ⟪orthPart (Φ z) (v z j), HΦ z⟫_ℂ / ((‖Φ z‖ ^ 2 : ℝ) : ℂ) =
      1 / 2 * (gradRe e (g z) (h z) ε (ρ j) + I * gradIm e (g z) (h z) ε (ρ j)) := fun j ↦ by
    have h3 := congrFun (energyGradient_eq (hg z) (hh z) h0 e 0 ε hρ) j
    rw [energyGradient, hamiltonianL2_gaussianElt h0] at h3
    exact h3
  simp only [h1, h2]
  rw [velocity, mul_left_comm, mul_sum]
  refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
  exact mul_left_comm _ _ _

end Velocity

/-! ### Solutions -/

section Solutions

variable [Fintype ι] [DecidableEq ι]

/-- **A solution of the equations of motion** on a set `J` of times: admissible parameters
`γ_k = g_k + i h_k`, that is `γ_{-k} = γ_k` and `γ_k^R > 0`, differentiable at the times in `J`,
whose derivatives satisfy the equations of motion. Source: arXiv:2006.10038v2, lines 497–500. -/
structure IsSolution (e : ℝ) (ε : ZMod L × ZMod L → ℝ) (ρ : ι → Momentum L) (J : Set ℝ)
    (g h : ℝ → ZMod L × ZMod L → ℝ) : Prop where
  even_re : ∀ t ∈ J, ∀ k, g t (-k) = g t k
  even_im : ∀ t ∈ J, ∀ k, h t (-k) = h t k
  pos : ∀ t ∈ J, ∀ k ≠ 0, 0 < g t k
  motion : ∀ t ∈ J, ∃ g' h' : ZMod L × ZMod L → ℝ,
    (∀ k ≠ 0, HasDerivAt (fun s ↦ g s k) (g' k) t) ∧
    (∀ k ≠ 0, HasDerivAt (fun s ↦ h s k) (h' k) t) ∧ EquationsOfMotion e ε ρ (g t) (h t) g' h'

variable {e : ℝ} {ε : ZMod L × ZMod L → ℝ} {J : Set ℝ} {g h : ℝ → ZMod L × ZMod L → ℝ}

/-- A solution of the differential equation of the vector field gives a solution of the equations of
motion. -/
theorem isSolution_of_hasDerivAt (hρ : IsHalfSystem ρ) {z : ℝ → ι → ℂ}
    (hz : ∀ t ∈ J, HasDerivAt z (velocity e ε hρ (z t)) t ∧ z t ∈ admissible ι)
    (g₀ h₀ : ℝ) :
    IsSolution e ε ρ J (fun t k ↦ if k = 0 then g₀ else (hρ.extend (z t) k).re)
      fun t k ↦ if k = 0 then h₀ else (hρ.extend (z t) k).im := by
  have hneg : ∀ (a : ℝ) (f : ℂ → ℝ) (t : ℝ) (k : ZMod L × ZMod L),
      (if -k = 0 then a else f (hρ.extend (z t) (-k))) =
        if k = 0 then a else f (hρ.extend (z t) k) := fun a f t k ↦ by
    simp only [neg_eq_zero, hρ.extend_neg]
  have hd : ∀ t ∈ J, ∀ k ≠ 0, HasDerivAt (fun s ↦ hρ.extend (z s) k)
      (hρ.extend (velocity e ε hρ (z t)) k) t := fun t ht k hk ↦ by
    have h1 : ∀ z, hρ.extend z k = z (hρ.index ⟨k, hk⟩) := fun z ↦ hρ.extend_momentum z ⟨k, hk⟩
    simp only [h1]
    exact hasDerivAt_pi.mp (hz t ht).1 _
  have hpos : ∀ t ∈ J, ∀ k ≠ 0, 0 < if k = 0 then g₀ else (hρ.extend (z t) k).re :=
    fun t ht k hk ↦ by
      rw [ite_eq_right hk]
      exact hρ.re_extend_pos (hz t ht).2 k hk
  refine ⟨fun t _ ↦ hneg g₀ re t, fun t _ ↦ hneg h₀ im t, hpos, fun t ht ↦
    ⟨fun k ↦ (hρ.extend (velocity e ε hρ (z t)) k).re,
      fun k ↦ (hρ.extend (velocity e ε hρ (z t)) k).im, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩⟩
  · simp only [ite_eq_right hk]
    exact reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht k hk)
  · simp only [ite_eq_right hk]
    exact imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht k hk)
  · exact (equationsOfMotion_congr (g₁ := fun k ↦ (hρ.extend (z t) k).re)
      (h₁ := fun k ↦ (hρ.extend (z t) k).im) (fun k hk ↦ ite_eq_right hk)
      (fun k hk ↦ ite_eq_right hk) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (hneg g₀ re t) (hneg h₀ im t)
      (fun k ↦ congrArg re (hρ.extend_neg _ k)) (fun k ↦ congrArg im (hρ.extend_neg _ k))
      (hpos t ht) hρ e ε).mpr ((equationsOfMotion_iff_velocity e ε hρ _ _).mpr rfl)

/-- The parameters of the representatives along a solution solve the differential equation of the
vector field. -/
theorem IsSolution.hasDerivAt (H : IsSolution e ε ρ J g h) (hρ : IsHalfSystem ρ) {t : ℝ}
    (ht : t ∈ J) (hJ : J ∈ 𝓝 t) :
    HasDerivAt (fun s i ↦ zParam (g s) (h s) (ρ i))
      (velocity e ε hρ fun i ↦ zParam (g t) (h t) (ρ i)) t ∧
        (fun i ↦ zParam (g t) (h t) (ρ i)) ∈ admissible ι := by
  obtain ⟨g', h', hdg, hdh, hm⟩ := H.motion t ht
  have hz : ∀ s k, (zParam (g s) (h s) k).re = g s k ∧ (zParam (g s) (h s) k).im = h s k :=
    fun s k ↦ by simp [zParam]
  have hev : ∀ k ≠ 0, zParam (g t) (h t) (-k) = zParam (g t) (h t) k := fun k _ ↦ by
    simp only [zParam, H.even_re t ht, H.even_im t ht]
  have hg' : ∀ k ≠ 0, g' (-k) = g' k := fun k hk ↦
    ((hdg (-k) (neg_ne_zero.mpr hk)).congr_of_eventuallyEq
      (eventually_of_mem hJ fun s hs ↦ (H.even_re s hs k).symm)).unique (hdg k hk)
  have hh' : ∀ k ≠ 0, h' (-k) = h' k := fun k hk ↦
    ((hdh (-k) (neg_ne_zero.mpr hk)).congr_of_eventuallyEq
      (eventually_of_mem hJ fun s hs ↦ (H.even_im s hs k).symm)).unique (hdh k hk)
  have hev' : ∀ k ≠ 0, zParam g' h' (-k) = zParam g' h' k := fun k hk ↦ by
    simp only [zParam, hg' k hk, hh' k hk]
  have hz' : ∀ k, (zParam g' h' k).re = g' k ∧ (zParam g' h' k).im = h' k := fun k ↦ by
    simp [zParam]
  have h1 : (fun i ↦ zParam g' h' (ρ i)) =
      velocity e ε hρ fun i ↦ zParam (g t) (h t) (ρ i) := by
    refine (equationsOfMotion_iff_velocity e ε hρ _ _).mp
      ((equationsOfMotion_congr ?_ ?_ ?_ ?_ (H.even_re t ht) (H.even_im t ht)
        (fun k ↦ congrArg re (hρ.extend_neg _ k)) (fun k ↦ congrArg im (hρ.extend_neg _ k))
        (H.pos t ht) hρ e ε).mp hm)
    · exact fun k hk ↦ by rw [hρ.extend_eq hev hk, (hz t k).1]
    · exact fun k hk ↦ by rw [hρ.extend_eq hev hk, (hz t k).2]
    · exact fun k hk ↦ by rw [hρ.extend_eq hev' hk, (hz' k).1]
    · exact fun k hk ↦ by rw [hρ.extend_eq hev' hk, (hz' k).2]
  refine ⟨h1 ▸ hasDerivAt_pi.mpr fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (hdg _ (ρ i).property).ofReal_comp.add ((hdh _ (ρ i).property).ofReal_comp.const_mul I)
  · rw [(hz t _).1]
    exact H.pos t ht _ (ρ i).property

/-- **Existence for a short time**: through all admissible parameters there is a solution of the
equations of motion. -/
theorem exists_isSolution (e : ℝ) (ε : ZMod L × ZMod L → ℝ) (hρ : IsHalfSystem ρ)
    {g₀ h₀ : ZMod L × ZMod L → ℝ} (hg : ∀ k, g₀ (-k) = g₀ k) (hh : ∀ k, h₀ (-k) = h₀ k)
    (h0 : ∀ k ≠ 0, 0 < g₀ k) (t₀ : ℝ) :
    ∃ τ > 0, ∃ g h, IsSolution e ε ρ (Set.Ioo (t₀ - τ) (t₀ + τ)) g h ∧ g t₀ = g₀ ∧ h t₀ = h₀ := by
  have hz : ∀ k, (zParam g₀ h₀ k).re = g₀ k ∧ (zParam g₀ h₀ k).im = h₀ k := fun k ↦ by
    simp [zParam]
  have hev : ∀ k ≠ 0, zParam g₀ h₀ (-k) = zParam g₀ h₀ k := fun k _ ↦ by simp only [zParam, hg, hh]
  obtain ⟨z, hz0, τ, hτ, H⟩ := exists_hasDerivAt_mem isOpen_admissible
    (fun x hx ↦ contDiffAt_velocity e ε hρ hx 1) (x := fun i ↦ zParam g₀ h₀ (ρ i))
    (fun i ↦ by rw [(hz _).1]; exact h0 _ (ρ i).property) t₀
  refine ⟨τ, hτ, _, _, isSolution_of_hasDerivAt hρ H (g₀ 0) (h₀ 0), funext fun k ↦ ?_,
    funext fun k ↦ ?_⟩
  · by_cases hk : k = 0
    · rw [ite_eq_left hk, hk]
    · rw [ite_eq_right hk, hz0, hρ.extend_eq hev hk, (hz k).1]
  · by_cases hk : k = 0
    · rw [ite_eq_left hk, hk]
    · rw [ite_eq_right hk, hz0, hρ.extend_eq hev hk, (hz k).2]

/-- **Uniqueness**: two solutions of the equations of motion on an open interval that agree at one
time are equal. The parameters at `k = 0` do not occur. -/
theorem IsSolution.eqOn (hρ : IsHalfSystem ρ) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    {g₁ h₁ : ℝ → ZMod L × ZMod L → ℝ} (H : IsSolution e ε ρ (Set.Ioo a b) g h)
    (H₁ : IsSolution e ε ρ (Set.Ioo a b) g₁ h₁) (hg : ∀ k ≠ 0, g t₀ k = g₁ t₀ k)
    (hh : ∀ k ≠ 0, h t₀ k = h₁ t₀ k) :
    ∀ t ∈ Set.Ioo a b, ∀ k ≠ 0, g t k = g₁ t k ∧ h t k = h₁ t k := by
  have h1 := eqOn_Ioo_of_hasDerivAt (fun x hx ↦ contDiffAt_velocity e ε hρ hx 1) ht₀
    (fun t ht ↦ H.hasDerivAt hρ ht (isOpen_Ioo.mem_nhds ht))
    (fun t ht ↦ H₁.hasDerivAt hρ ht (isOpen_Ioo.mem_nhds ht))
    (funext fun i ↦ by simp only [zParam, hg _ (ρ i).property, hh _ (ρ i).property])
  intro t ht k hk
  have h2 : zParam (g t) (h t) k = zParam (g₁ t) (h₁ t) k := by
    rw [← hρ.extend_eq (f := zParam (g t) (h t))
        (fun k _ ↦ by simp only [zParam, H.even_re t ht, H.even_im t ht]) hk,
      ← hρ.extend_eq (f := zParam (g₁ t) (h₁ t))
        (fun k _ ↦ by simp only [zParam, H₁.even_re t ht, H₁.even_im t ht]) hk]
    exact congrArg (fun z ↦ hρ.extend z k) (h1 ht)
  have h3 := congrArg re h2
  have h4 := congrArg im h2
  simp only [zParam] at h3 h4
  exact ⟨by simpa using h3, by simpa using h4⟩

/-- **Continuation**: a solution of the equations of motion on `(a, b)`, `b` finite, along which the
parameters are bounded and the `γ_k^R` are bounded below by a positive number, extends to a longer
interval. -/
theorem IsSolution.exists_extension (hρ : IsHalfSystem ρ) {a b : ℝ} (hab : a < b)
    (H : IsSolution e ε ρ (Set.Ioo a b) g h) {m M : ℝ} (hm : 0 < m)
    (hgm : ∀ t ∈ Set.Ioo a b, ∀ k ≠ 0, m ≤ g t k ∧ g t k ≤ M ∧ |h t k| ≤ M) :
    ∃ b' > b, ∃ g₁ h₁, IsSolution e ε ρ (Set.Ioo a b') g₁ h₁ ∧
      ∀ t ∈ Set.Ioo a b, ∀ k ≠ 0, g₁ t k = g t k ∧ h₁ t k = h t k := by
  let K : Set (ι → ℂ) := Set.univ.pi fun _ ↦ Set.Icc m M ×ℂ Set.Icc (-M) M
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc.reProdIm isCompact_Icc
  have hKU : K ⊆ admissible ι := fun z hz i ↦ hm.trans_le (hz i trivial).1.1
  obtain ⟨b', hb', z, hzeq, hz⟩ := exists_extension_of_isCompact isOpen_admissible
    (fun x hx ↦ contDiffAt_velocity e ε hρ hx 1) hab hK hKU
    (α := fun s i ↦ zParam (g s) (h s) (ρ i)) fun t ht ↦
      ⟨(H.hasDerivAt hρ ht (isOpen_Ioo.mem_nhds ht)).1, fun i _ ↦ by
        obtain ⟨h1, h2, h3⟩ := hgm t ht _ (ρ i).property
        refine mem_reProdIm.mpr ?_
        simpa [zParam] using ⟨⟨h1, h2⟩, abs_le.mp h3⟩⟩
  refine ⟨b', hb', _, _, isSolution_of_hasDerivAt hρ hz 0 0, fun t ht k hk ↦ ?_⟩
  have h1 : hρ.extend (z t) k = zParam (g t) (h t) k := by
    rw [hzeq ht]
    exact hρ.extend_eq (fun k _ ↦ by simp only [zParam, H.even_re t ht, H.even_im t ht]) hk
  rw [ite_eq_right hk, ite_eq_right hk, h1]
  simp [zParam]

private theorem hasDerivAt_varEnergy_zero (hρ : IsHalfSystem ρ) (EC : ℝ)
    (hg : ∀ t k, g t (-k) = g t k) (hh : ∀ t k, h t (-k) = h t k)
    (h0 : ∀ t, ∀ k ≠ 0, 0 < g t k)
    {t : ℝ} {g' h' : ZMod L × ZMod L → ℝ}
    (hdg : ∀ k ≠ 0, HasDerivAt (fun s ↦ g s k) (g' k) t)
    (hdh : ∀ k ≠ 0, HasDerivAt (fun s ↦ h s k) (h' k) t)
    (hm : EquationsOfMotion e ε ρ (g t) (h t) g' h') :
    HasDerivAt (fun s ↦ varEnergy e EC (g s) (h s) ε) 0 t := by
  have hg' : ∀ k ≠ 0, g' (-k) = g' k := fun k hk ↦
    ((hdg (-k) (neg_ne_zero.mpr hk)).congr_of_eventuallyEq
      (.of_forall fun s ↦ (hg s k).symm)).unique (hdg k hk)
  have hh' : ∀ k ≠ 0, h' (-k) = h' k := fun k hk ↦
    ((hdh (-k) (neg_ne_zero.mpr hk)).congr_of_eventuallyEq
      (.of_forall fun s ↦ (hh s k).symm)).unique (hdh k hk)
  have h1 := ((isRealTimeVelocity_iff_equationsOfMotion (hg t) (hh t)
    (h0 t) e EC ε hρ g' h').mpr hm).hasDerivAt_energy
      (isFormalAdjoint_hamiltonianL2 e EC ε)
      (u := fun s ↦ gaussianElt e EC (g s) (h s) ε (h0 s))
      (hasDerivAt_gaussianState (g := g) (h := h)
        (hg t) (hh t) (h0 t) hg' hh' hdg hdh ε hρ)
      (continuousAt_hamiltonianL2 (g := g) (h := h) h0 hdg hdh e EC ε)
      (gaussianState_ne_zero (hg t) (hh t) (h0 t) ε)
  exact (h1.ofReal_comp.congr_deriv ofReal_zero).congr_of_eventuallyEq
    (.of_forall fun s ↦ (energy_gaussianElt (hg s) (hh s) (h0 s) e EC ε).symm)

/-- **Conservation of the energy**: the variational energy is constant along a solution of the
equations of motion on an open interval. Source: arXiv:2006.10038v2, lines 487 and 535, where
this is checked numerically. -/
theorem IsSolution.varEnergy_eq (hρ : IsHalfSystem ρ) {a b : ℝ}
    (H : IsSolution e ε ρ (Set.Ioo a b) g h) (EC : ℝ) {s t : ℝ} (hs : s ∈ Set.Ioo a b)
    (ht : t ∈ Set.Ioo a b) : varEnergy e EC (g s) (h s) ε = varEnergy e EC (g t) (h t) ε := by
  have key : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s ↦ varEnergy e EC (g s) (h s) ε) 0 t := by
    intro t ht
    obtain ⟨g', h', hdg, hdh, hm⟩ := H.motion t ht
    have hJ := isOpen_Ioo.mem_nhds ht
    -- Outside the interval the solution is replaced by its value at `t`.
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ → ℝ, (∀ s, r s ∈ Set.Ioo a b) ∧ r =ᶠ[𝓝 t] id := by
      classical
      refine ⟨fun s ↦ if s ∈ Set.Ioo a b then s else t, fun s ↦ ?_,
        eventually_of_mem hJ fun s hs ↦ ite_eq_left hs⟩
      dsimp only
      split_ifs with h
      exacts [h, ht]
    have hrt : r t = t := hr'.eq_of_nhds
    have hdg' : ∀ k ≠ 0, HasDerivAt (fun s ↦ g (r s) k) (g' k) t := fun k hk ↦
      (hdg k hk).congr_of_eventuallyEq (hr'.mono fun s hs ↦ congrArg (g · k) hs)
    have hdh' : ∀ k ≠ 0, HasDerivAt (fun s ↦ h (r s) k) (h' k) t := fun k hk ↦
      (hdh k hk).congr_of_eventuallyEq (hr'.mono fun s hs ↦ congrArg (h · k) hs)
    refine (hasDerivAt_varEnergy_zero (g := g ∘ r) (h := h ∘ r) (ε := ε)
      (e := e) hρ EC (fun s ↦ H.even_re _ (hr s)) (fun s ↦ H.even_im _ (hr s))
      (fun s ↦ H.pos _ (hr s)) (g' := g') (h' := h') hdg' hdh' ?_).congr_of_eventuallyEq
        (hr'.mono fun s hs ↦ congrArg (fun s ↦ varEnergy e EC (g s) (h s) ε) hs.symm)
    simpa only [Function.comp_apply, hrt] using hm
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := fun s ↦ varEnergy e EC (g s) (h s) ε)
    (fun t ht ↦ (key t ht).differentiableAt.differentiableWithinAt)
    (fun {t} ht ↦ (key t ht).deriv) hs ht

end Solutions

end CompactQED

end LGT

end
