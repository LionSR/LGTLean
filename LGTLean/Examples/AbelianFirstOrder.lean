/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FiniteGroupTransition
import LGTLean.Net.PottsCharges
import LGTLean.Net.PottsWindow
import LGTLean.Net.ProjectionKernel

/-!
# A first-order deconfinement transition for large abelian gauge groups

Let `G` be a finite **commutative** group with `q` elements, with the link space `ℂ[G]`, and let

`H = a Σ_e (1 - P_e)`, `a > 0`,

on the torus `(ℤ/L)^d`, `d ≥ 2`, `4 ∣ L`, with the Gauss law, where `P_e` is the projection of the
link `e` on zero flux. There is no magnetic term. For every `0 < δ ≤ 1` there are `q₀` and `C` such
that for `q ≥ q₀` and `L ≥ L₀(q)` there is a temperature `T_L = a / s₀`,

`|s₀ - (1 - 1/d) log q| ≤ 5`,

with the following properties (`LGT.GroupElement.exists_first_order_transition`).

* For `T ≥ T_L (1 + C / L^d)` the mean energy per link is at least `(1 - δ) a`, and the partition
  function `Z_{xy}` with a static charge at `x` and the conjugate one at `y` is at least
  `(1 - δ) N² Z`, for **all** `x ≠ y`: deconfinement.
* For `T ≤ T_L (1 - C / L^d)` the mean energy per link is at most `δ a`, and
  `Z_{xy} ≤ δ N² Z` for **all** `x ≠ y`.

So the energy per link jumps by at least `(1 - 2 δ) a` in a window of temperatures of the relative
width `2 C / L^d`: a transition of first order with a latent heat, in finite volume.

*Proof.* The average over the gauge transformations gives the partition function of the Potts model
with `q` colours, with the spins at the vertices (`LGT.GroupElement.loopWeight_projection`). An
ordered link has nearly the energy `a`, a disordered one nearly zero, and the static charges are a
correlation of characters. The jump is that of `LGTLean/Net/PottsWindow.lean`, from reflection
positivity.

**Scope.** The number `q₀` is finite but not realistic. `T_L` may depend on `L`; that it
converges is not proved. "First order" means the jump of the mean energy in the window; at finite
`q` and `L` all quantities are analytic in the temperature. The electric energy is special: it is
the same for all nonzero fluxes. Groups that are not commutative are not treated.

**Prior work.** That the Potts model has a first-order transition for many colours is known:
R. Kotecký, S. B. Shlosman, *First-order phase transitions in large entropy lattice models*,
Commun. Math. Phys. 83, 493 (1982), of which only the abstract was read.
-/

open ManyBody Matrix Finset LGT.YangMills LGT.Potts
open scoped TensorProduct

noncomputable section

namespace LGT

namespace GroupElement

section Energy

variable {Ω : Type*} [Fintype Ω]

/-- **The mean energy increases with the temperature.** -/
theorem mean_energy_mono (ω : Ω → ℝ) {β β' : ℝ} (h : β ≤ β') :
    (∑ i, ω i * Real.exp (-(β' * ω i))) * ∑ i, Real.exp (-(β * ω i)) ≤
      (∑ i, ω i * Real.exp (-(β * ω i))) * ∑ i, Real.exp (-(β' * ω i)) := by
  have h1 := sum_mul_sum_le_of_monovary_weight (w := fun i ↦ Real.exp (-(β' * ω i)))
    (fun i ↦ (Real.exp_pos _).le) (f := ω) (h := fun i ↦ Real.exp ((β' - β) * ω i))
    fun i j hij ↦ by
      by_contra! h2
      exact absurd hij (not_lt.2 (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 h))))
  have h2 : ∀ i, Real.exp (-(β' * ω i)) * Real.exp ((β' - β) * ω i) = Real.exp (-(β * ω i)) :=
    fun i ↦ by rw [← Real.exp_add]; congr 1; ring
  have h3 : ∀ i, Real.exp (-(β' * ω i)) * (ω i * Real.exp ((β' - β) * ω i)) =
      ω i * Real.exp (-(β * ω i)) := fun i ↦ by rw [← h2]; ring
  simp only [h2, h3] at h1
  calc _ = (∑ i, Real.exp (-(β' * ω i)) * ω i) * ∑ i, Real.exp (-(β * ω i)) := by
        congr 1; exact sum_congr rfl fun i _ ↦ mul_comm _ _
    _ ≤ _ := h1
    _ = _ := mul_comm _ _

end Energy

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {d L : ℕ} [NeZero L]

/-! ### The Potts model -/

variable (G d L) in
/-- The number of the links of the torus. -/
abbrev linkNumber : ℕ := Fintype.card ((Fin d → ZMod L) × Fin d)

/-- The weight of a gauge transformation, for all `s`. -/
theorem loopWeight_projection_eq (s : ℝ) (g : (Fin d → ZMod L) → G) :
    loopWeight (hypercubicTorus L d) (ClassHeat.laplace (ClassHeat.projectionWeight G)) s g =
      (1 - Real.exp (-s)) ^ #(orderedLinks g)ᶜ *
        (1 + (Fintype.card G - 1) * Real.exp (-s)) ^ #(orderedLinks g) := by
  have h1 : ∀ e : (Fin d → ZMod L) × Fin d,
      ClassHeat.loop (ClassHeat.laplace (ClassHeat.projectionWeight G)) s
        (g ((hypercubicTorus L d).src e)) (g ((hypercubicTorus L d).dst e)) =
          if e ∈ orderedLinks g then 1 + (Fintype.card G - 1) * Real.exp (-s)
            else 1 - Real.exp (-s) := fun e ↦ by
    rw [ClassHeat.loop_projection]
    change _ + _ * (if g e.1 = g (e.1 + Pi.single e.2 1) then 1 else 0) = _
    by_cases h : g e.1 = g (e.1 + Pi.single e.2 1)
    · rw [ite_eq_left h, ite_eq_left (mem_orderedLinks.2 h)]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (mem_orderedLinks.1 h')]
      ring
  rw [loopWeight]
  simp only [h1]
  rw [prod_ite, prod_const, prod_const, mul_comm]
  congr 3
  · ext e; simp
  · ext e; simp

/-- **The gauge theory is a Potts model** with the spins `g_x ∈ G` at the vertices. -/
theorem loopWeight_projection {s : ℝ} (hs : 0 < s) (g : (Fin d → ZMod L) → G) :
    loopWeight (hypercubicTorus L d) (ClassHeat.laplace (ClassHeat.projectionWeight G)) s g =
      (1 - Real.exp (-s)) ^ linkNumber d L * weight 1 (bond (Fintype.card G) s) g := by
  have hA : 0 < 1 - Real.exp (-s) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h1 : 1 + (Fintype.card G - 1) * Real.exp (-s) =
      (1 - Real.exp (-s)) * bond (Fintype.card G) s := by
    have h2 := exp_sub_one_pos hs
    have h3 : Real.exp (-s) = (Real.exp s)⁻¹ := Real.exp_neg s
    have h4 := (Real.exp_pos s).ne'
    rw [bond, h3]
    field_simp
    ring
  rw [loopWeight_projection_eq, h1, weight, one_pow, one_mul, mul_pow, ← mul_assoc, ← pow_add,
    linkNumber, ← card_compl_add_card (orderedLinks g)]

variable {J₀ J : Type*} [Fintype J₀] [Fintype J] {a : ℝ}
  {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ] (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
  {ω₀ : J₀ → ℝ}

/-- The common factor of the partition functions. -/
def pottsFactor (G : Type*) [Fintype G] (d L : ℕ) [NeZero L] (s : ℝ) : ℝ :=
  (Fintype.card ((Fin d → ZMod L) → G) : ℝ)⁻¹ * (1 - Real.exp (-s)) ^ linkNumber d L

omit [CommGroup G] [DecidableEq G] in
theorem pottsFactor_pos [Nonempty G] {s : ℝ} (hs : 0 < s) : 0 < pottsFactor G d L s :=
  mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
    (pow_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))) _)

/-- The partition function of the gauge-invariant states. -/
theorem sum_exp_projection
    (h₀ : IsPureEnergies (hypercubicTorus L d) D
      (ClassHeat.laplace (ClassHeat.projectionWeight G)) a φ₀ ω₀) {β : ℝ} (hs : 0 < β * a) :
    ∑ i, Real.exp (-(β * ω₀ i)) = pottsFactor G d L (β * a) *
      ∑ g : (Fin d → ZMod L) → G, weight 1 (bond (Fintype.card G) (β * a)) g := by
  rw [h₀.sum_exp (ClassHeat.isReal_laplace ClassHeat.isLaplaceWeight_projectionWeight), pottsFactor,
    mul_assoc, mul_sum univ _ (_ ^ _)]
  simp only [loopWeight_projection hs]

/-- **The mean energy** in terms of the ordered links. -/
theorem sum_energy_projection
    (h₀ : IsPureEnergies (hypercubicTorus L d) D
      (ClassHeat.laplace (ClassHeat.projectionWeight G)) a φ₀ ω₀) {β : ℝ} (hs : 0 < β * a) :
    ∑ i, ω₀ i * Real.exp (-(β * ω₀ i)) = a * (pottsFactor G d L (β * a) *
      ∑ g : (Fin d → ZMod L) → G, weight 1 (bond (Fintype.card G) (β * a)) g *
        (#(orderedLinks g) * ((Fintype.card G - 1) / (Fintype.card G - 1 + Real.exp (β * a))) -
          (linkNumber d L - #(orderedLinks g)) / (Real.exp (β * a) - 1))) := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq1 : 1 ≤ q := Nat.one_le_cast.2 Fintype.card_pos
  -- the derivative of the partition function
  have h1 : HasDerivAt (fun β ↦ ∑ i, Real.exp (-(β * ω₀ i)))
      (∑ i, Real.exp (-(β * ω₀ i)) * -(ω₀ i)) β := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h2 := ((hasDerivAt_id β).mul_const (ω₀ i)).neg.exp
    simpa using h2
  have hE : HasDerivAt (fun β ↦ Real.exp (-(β * a))) (Real.exp (-(β * a)) * -a) β := by
    have h2 := ((hasDerivAt_id β).mul_const a).neg.exp
    simpa using h2
  set E := Real.exp (-(β * a)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : 0 < 1 - E := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hC : 0 < 1 + (q - 1) * E := by nlinarith
  have hexp : Real.exp (β * a) = E⁻¹ := by rw [hEdef, Real.exp_neg, inv_inv]
  have hpow : ∀ (m : ℕ) (x : ℝ), 0 < x → (m : ℝ) * x ^ (m - 1) = m * x ^ m / x := fun m x hx ↦ by
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, pow_succ]; field_simp
  have h3 : HasDerivAt (fun β ↦ ∑ i, Real.exp (-(β * ω₀ i)))
      ((Fintype.card ((Fin d → ZMod L) → G) : ℝ)⁻¹ * ∑ g : (Fin d → ZMod L) → G,
        (1 - E) ^ #(orderedLinks g)ᶜ * (1 + (q - 1) * E) ^ #(orderedLinks g) *
          (a * (#(orderedLinks g)ᶜ * E / (1 - E) -
            #(orderedLinks g) * ((q - 1) * E) / (1 + (q - 1) * E)))) β := by
    have h4 : (fun β ↦ ∑ i, Real.exp (-(β * ω₀ i))) = fun β ↦
        (Fintype.card ((Fin d → ZMod L) → G) : ℝ)⁻¹ * ∑ g : (Fin d → ZMod L) → G,
          (1 - Real.exp (-(β * a))) ^ #(orderedLinks g)ᶜ *
            (1 + (q - 1) * Real.exp (-(β * a))) ^ #(orderedLinks g) := by
      funext β
      rw [h₀.sum_exp (ClassHeat.isReal_laplace ClassHeat.isLaplaceWeight_projectionWeight)]
      simp only [loopWeight_projection_eq, hq]
    rw [h4]
    refine (HasDerivAt.fun_sum fun g _ ↦ ?_).const_mul _
    have h5 := ((hE.const_sub 1).fun_pow #(orderedLinks g)ᶜ).mul
      (((hE.const_mul (q - 1)).const_add 1).fun_pow #(orderedLinks g))
    refine h5.congr_deriv ?_
    rw [hpow _ _ hE1, hpow _ _ hC]
    ring
  have h6 := h1.unique h3
  have h7 : ∑ i, ω₀ i * Real.exp (-(β * ω₀ i)) = -∑ i, Real.exp (-(β * ω₀ i)) * -(ω₀ i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h7, h6, pottsFactor, ← hEdef, mul_assoc, ← mul_neg, mul_left_comm a, ← sum_neg_distrib,
    mul_sum univ _ (_ ^ _), mul_sum univ _ a]
  congr 1
  refine sum_congr rfl fun g _ ↦ ?_
  have h8 := loopWeight_projection hs g
  rw [loopWeight_projection_eq, ← hEdef, ← hq] at h8
  rw [h8, ← mul_assoc _ (weight 1 _ g), ← mul_assoc a]
  have h9 : (#(orderedLinks g)ᶜ : ℝ) = linkNumber d L - #(orderedLinks g) := by
    rw [linkNumber, ← card_compl_add_card (orderedLinks g)]
    push_cast
    ring
  have h10 : (q - 1) / (q - 1 + E⁻¹) = (q - 1) * E / (1 + (q - 1) * E) := by
    have : q - 1 + E⁻¹ = (1 + (q - 1) * E) / E := by field_simp; ring
    rw [this, div_div_eq_mul_div]
  have h11 : ((linkNumber d L : ℝ) - #(orderedLinks g)) / (E⁻¹ - 1) =
      (linkNumber d L - #(orderedLinks g)) * E / (1 - E) := by
    have : E⁻¹ - 1 = (1 - E) / E := by field_simp
    rw [this, div_div_eq_mul_div]
  rw [hexp, h10, h11, h9]
  ring

/-- The partition function with the two static charges. -/
theorem sum_exp_pair_projection (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {x y : Fin d → ZMod L}
    (hxy : x ≠ y)
    {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω : J → ℝ}
    (h : IsPairEnergies (hypercubicTorus L d) D
      (ClassHeat.laplace (ClassHeat.projectionWeight G)) a x y φ ω) {β : ℝ} (hs : 0 < β * a) :
    ((∑ j, Real.exp (-(β * ω j)) : ℝ) : ℂ) = (pottsFactor G d L (β * a) : ℂ) *
      ∑ g : (Fin d → ZMod L) → G,
        (weight 1 (bond (Fintype.card G) (β * a)) g : ℂ) *
          ((D (g x)).trace * star (D (g y)).trace) := by
  rw [h.sum_exp (ClassHeat.isReal_laplace ClassHeat.isLaplaceWeight_projectionWeight) hU hxy,
    pottsFactor, Complex.ofReal_mul, mul_assoc, mul_sum univ _ ((_ ^ _ : ℝ) : ℂ)]
  congr 1
  · push_cast
    rfl
  · refine sum_congr rfl fun g _ ↦ ?_
    rw [loopWeight_projection hs, Complex.ofReal_mul]
    ring

/-! ### The two phases -/

/-- **The disordered phase**: the energy is small. -/
theorem energy_le_of_disordered (ha : 0 < a)
    (h₀ : IsPureEnergies (hypercubicTorus L d) D
      (ClassHeat.laplace (ClassHeat.projectionWeight G)) a φ₀ ω₀) {β κ : ℝ} (hs : 0 < β * a)
    (h : ∑ g : (Fin d → ZMod L) → G,
        weight 1 (bond (Fintype.card G) (β * a)) g * #(orderedLinks g) ≤
      κ * linkNumber d L * ∑ g : (Fin d → ZMod L) → G,
        weight 1 (bond (Fintype.card G) (β * a)) g) :
    ∑ i, ω₀ i * Real.exp (-(β * ω₀ i)) ≤
      κ * a * linkNumber d L * ∑ i, Real.exp (-(β * ω₀ i)) := by
  have hq1 : (1 : ℝ) ≤ Fintype.card G := Nat.one_le_cast.2 Fintype.card_pos
  have hP := pottsFactor_pos (G := G) (d := d) (L := L) hs
  have hE := exp_sub_one_pos hs
  have hb := one_le_bond (by linarith : (0 : ℝ) ≤ Fintype.card G) hs
  rw [sum_energy_projection h₀ hs, sum_exp_projection h₀ hs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((sum_le_sum fun g _ ↦
    mul_le_mul_of_nonneg_left (?_ : _ ≤ (#(orderedLinks g) : ℝ))
      (mul_nonneg (by simp) (pow_nonneg (by linarith) _))).trans h) hP.le) ha.le).trans
        (le_of_eq (by ring))
  have h1 : (#(orderedLinks g) : ℝ) ≤ linkNumber d L := Nat.cast_le.2 (card_le_univ _)
  have h2 : ((Fintype.card G : ℝ) - 1) / (Fintype.card G - 1 + Real.exp (β * a)) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith)
  have h3 : 0 ≤ ((linkNumber d L : ℝ) - #(orderedLinks g)) / (Real.exp (β * a) - 1) :=
    div_nonneg (sub_nonneg.2 h1) hE.le
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) #(orderedLinks g))
  linarith

/-- **The ordered phase**: the energy is large. -/
theorem le_energy_of_ordered (ha : 0 < a)
    (h₀ : IsPureEnergies (hypercubicTorus L d) D
      (ClassHeat.laplace (ClassHeat.projectionWeight G)) a φ₀ ω₀) {β κ η : ℝ} (hs : 0 < β * a)
    (hη : 0 ≤ η) (hη1 : 1 ≤ η * (Real.exp (β * a) - 1))
    (hη2 : Real.exp (β * a) ≤ η * Fintype.card G)
    (h : (1 - κ) * linkNumber d L * ∑ g : (Fin d → ZMod L) → G,
        weight 1 (bond (Fintype.card G) (β * a)) g ≤
      ∑ g : (Fin d → ZMod L) → G,
        weight 1 (bond (Fintype.card G) (β * a)) g * #(orderedLinks g)) :
    (1 - κ - 2 * η) * a * linkNumber d L * ∑ i, Real.exp (-(β * ω₀ i)) ≤
      ∑ i, ω₀ i * Real.exp (-(β * ω₀ i)) := by
  have hq1 : (1 : ℝ) ≤ Fintype.card G := Nat.one_le_cast.2 Fintype.card_pos
  have hP := pottsFactor_pos (G := G) (d := d) (L := L) hs
  have hE := exp_sub_one_pos hs
  have hb := one_le_bond (by linarith : (0 : ℝ) ≤ Fintype.card G) hs
  have hw : ∀ g : (Fin d → ZMod L) → G, 0 ≤ weight 1 (bond (Fintype.card G) (β * a)) g :=
    fun g ↦ mul_nonneg (by simp) (pow_nonneg (by linarith) _)
  rw [sum_energy_projection h₀ hs, sum_exp_projection h₀ hs]
  set W := ∑ g : (Fin d → ZMod L) → G, weight 1 (bond (Fintype.card G) (β * a)) g with hW
  have h5 : ∑ g : (Fin d → ZMod L) → G, weight 1 (bond (Fintype.card G) (β * a)) g *
      (#(orderedLinks g) - 2 * η * linkNumber d L) ≤
      ∑ g : (Fin d → ZMod L) → G, weight 1 (bond (Fintype.card G) (β * a)) g *
        (#(orderedLinks g) * ((Fintype.card G - 1) / (Fintype.card G - 1 + Real.exp (β * a))) -
          (linkNumber d L - #(orderedLinks g)) / (Real.exp (β * a) - 1)) := by
    refine sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left ?_ (hw g)
    have h1 : (#(orderedLinks g) : ℝ) ≤ linkNumber d L := Nat.cast_le.2 (card_le_univ _)
    have h0 : (0 : ℝ) ≤ #(orderedLinks g) := Nat.cast_nonneg _
    have h2 : 1 - η ≤ ((Fintype.card G : ℝ) - 1) / (Fintype.card G - 1 + Real.exp (β * a)) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg hη hE.le]
    have h3 : ((linkNumber d L : ℝ) - #(orderedLinks g)) / (Real.exp (β * a) - 1) ≤
        η * linkNumber d L := by
      rw [div_le_iff₀ hE]
      have := mul_le_mul_of_nonneg_left hη1 (h0.trans h1)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 h0
    have h6 := mul_le_mul_of_nonneg_left h1 hη
    linarith
  have h6 : (1 - κ - 2 * η) * linkNumber d L * W ≤
      ∑ g : (Fin d → ZMod L) → G, weight 1 (bond (Fintype.card G) (β * a)) g *
        (#(orderedLinks g) - 2 * η * linkNumber d L) := by
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, ← hW]
    linarith
  calc _ = a * (pottsFactor G d L (β * a) * ((1 - κ - 2 * η) * linkNumber d L * W)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h6.trans h5) hP.le) ha.le

/-- **The disordered phase**: the charges are confined. -/
theorem pair_le_of_disordered (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {z : G} {ζ : ℂ}
    (hz : D z = ζ • 1) (hζ : ζ ≠ 1) {x y : Fin d → ZMod L} (hxy : x ≠ y)
    (h₀ : IsPureEnergies (hypercubicTorus L d) D
      (ClassHeat.laplace (ClassHeat.projectionWeight G)) a φ₀ ω₀)
    {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω : J → ℝ}
    (h₁ : IsPairEnergies (hypercubicTorus L d) D
      (ClassHeat.laplace (ClassHeat.projectionWeight G)) a x y φ ω) {β κ : ℝ} (hs : 0 < β * a)
    (h : ∑ g : (Fin d → ZMod L) → G,
        weight 1 (bond (Fintype.card G) (β * a)) g * #(orderedLinks g) ≤
      κ * linkNumber d L * ∑ g : (Fin d → ZMod L) → G,
        weight 1 (bond (Fintype.card G) (β * a)) g) :
    ∑ j, Real.exp (-(β * ω j)) ≤
      2 * κ * d * (Fintype.card n : ℝ) ^ 2 * ∑ i, Real.exp (-(β * ω₀ i)) := by
  have hP := pottsFactor_pos (G := G) (d := d) (L := L) hs
  have hb := one_le_bond (Nat.cast_nonneg (α := ℝ) (Fintype.card G)) hs
  set N : ℝ := (Fintype.card n : ℝ) with hN
  by_cases hN0 : N = 0
  · have hn : IsEmpty n := Fintype.card_eq_zero_iff.1 (Nat.cast_eq_zero.1 hN0)
    have h2 := sum_exp_pair_projection hU hxy h₁ hs
    simp only [trace, univ_eq_empty, sum_empty, zero_mul, mul_zero, sum_const_zero,
      Complex.ofReal_eq_zero] at h2
    rw [h2, hN0]
    simp
  have hNpos : 0 < N := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hN0)
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN0
  have hdiv : ∀ w : ℂ, ‖w‖ ≤ N → ‖w / (N : ℂ)‖ ≤ 1 := fun w hw ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hNpos.le]
    exact (div_le_one hNpos).2 hw
  have h1 := norm_sum_charge_le (X := G) hb (x := x) (χ := fun u ↦ (D u).trace / (N : ℂ))
    (fun u ↦ hdiv _ (norm_trace_le hU u)) (σ := Equiv.mulLeft z) hζ
    (fun u ↦ by
      rw [Equiv.coe_mulLeft, map_mul, hz, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul,
        mul_div_assoc])
    (F := fun g ↦ star (D (g y)).trace / (N : ℂ))
    (fun g ↦ hdiv _ (by rw [norm_star]; exact norm_trace_le hU _))
    (fun g u ↦ by rw [Function.update_of_ne hxy.symm])
  have h2 := h1.trans (sum_exists_ordered_le hb h x)
  have h3 : ((∑ j, Real.exp (-(β * ω j)) : ℝ) : ℂ) =
      ((pottsFactor G d L (β * a) * N ^ 2 : ℝ) : ℂ) * ∑ g : (Fin d → ZMod L) → G,
        (weight 1 (bond (Fintype.card G) (β * a)) g : ℂ) *
          ((D (g x)).trace / (N : ℂ) * (star (D (g y)).trace / (N : ℂ))) := by
    rw [sum_exp_pair_projection hU hxy h₁ hs, Complex.ofReal_mul, mul_assoc,
      mul_sum univ _ ((N ^ 2 : ℝ) : ℂ)]
    refine congrArg _ (sum_congr rfl fun g _ ↦ ?_)
    push_cast
    field_simp
  have h4 : ∑ j, Real.exp (-(β * ω j)) ≤ ‖((∑ j, Real.exp (-(β * ω j)) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]
    exact Real.le_norm_self _
  refine h4.trans ?_
  rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    sum_exp_projection h₀ hs]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))

/-- **The ordered phase**: the charges are free. -/
theorem le_pair_of_ordered {ℓ : ℕ} [NeZero ℓ] (hd : 2 ≤ d)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hcen : ∀ z, ∃ ζ : ℂ, D z = ζ • 1)
    {x y : Fin d → ZMod (2 * (2 * ℓ))} (hxy : x ≠ y)
    {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod (2 * (2 * ℓ)), ℂ) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod (2 * (2 * ℓ))) × Fin d, (G →₀ ℂ))}
    (h₀ : IsPureEnergies (hypercubicTorus (2 * (2 * ℓ)) d) D
      (ClassHeat.laplace (ClassHeat.projectionWeight G)) a φ₀ ω₀)
    {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod (2 * (2 * ℓ))) × Fin d, (G →₀ ℂ))} {ω : J → ℝ}
    (h₁ : IsPairEnergies (hypercubicTorus (2 * (2 * ℓ)) d) D
      (ClassHeat.laplace (ClassHeat.projectionWeight G)) a x y φ ω) {β κ u δ : ℝ}
    (hs : 0 < β * a) (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1)
    (hfew : HasFewMixedCubes (D := d) (ℓ := ℓ) G (law (bond (Fintype.card G) (β * a))) u)
    (hδ : κ * d + (256 * Real.exp 1 * d + 1) * u ≤ δ / 2)
    (h : (1 - κ) * linkNumber d (2 * (2 * ℓ)) * ∑ g : (Fin d → ZMod (2 * (2 * ℓ))) → G,
        weight 1 (bond (Fintype.card G) (β * a)) g ≤
      ∑ g : (Fin d → ZMod (2 * (2 * ℓ))) → G,
        weight 1 (bond (Fintype.card G) (β * a)) g * #(orderedLinks g)) :
    (Fintype.card n : ℝ) ^ 2 * (1 - δ) * ∑ i, Real.exp (-(β * ω₀ i)) ≤
      ∑ j, Real.exp (-(β * ω j)) := by
  classical
  have hP := pottsFactor_pos (G := G) (d := d) (L := 2 * (2 * ℓ)) hs
  have hb := one_le_bond (Nat.cast_nonneg (α := ℝ) (Fintype.card G)) hs
  set b := bond (Fintype.card G) (β * a) with hbdef
  have hw : ∀ g : (Fin d → ZMod (2 * (2 * ℓ))) → G, 0 ≤ weight 1 b g :=
    fun g ↦ mul_nonneg (by simp) (pow_nonneg (by linarith) _)
  have hZ : 0 < ∑ g : (Fin d → ZMod (2 * (2 * ℓ))) → G, weight 1 b g := sum_weight_pos hb
  have hev : ∀ (p : ((Fin d → ZMod (2 * (2 * ℓ))) → G) → Prop) [DecidablePred p] {v : ℝ},
      eventWeight (law b) {g | p g} ≤ v ↔ ∑ g with p g, weight 1 b g ≤
        v * ∑ g : (Fin d → ZMod (2 * (2 * ℓ))) → G, weight 1 b g := fun p _ v ↦ by
    have h1 : eventWeight (law b) {g | p g} =
        (∑ g : (Fin d → ZMod (2 * (2 * ℓ))) → G, weight 1 b g)⁻¹ *
          ∑ g with p g, weight 1 b g := by
      have h2 := eventWeight_eq_sum_filter (law b) {g | p g}
      simp only [Set.mem_ofPred_eq] at h2
      rw [h2, mul_sum]
      rfl
    rw [h1, inv_mul_le_iff₀ hZ]
    exact ⟨fun h ↦ h.trans_eq (mul_comm _ _), fun h ↦ h.trans_eq (mul_comm _ _)⟩
  have h2 := hfew.ne_le hd hu0 hu x y ⟨0, by omega⟩ (v := κ * d)
    ((hev _).2 (sum_disordered_le hb h x _))
  have h3 := (hev fun g ↦ g x ≠ g y).1 (h2.trans hδ)
  rw [sum_filter] at h3
  have h4 : ∑ g : (Fin d → ZMod (2 * (2 * ℓ))) → G, weight 1 b g * (open scoped Classical in
      if g x = g y ∧ g x ∈ Subgroup.center G then 0 else 1) ≤
        δ / 2 * ∑ g : (Fin d → ZMod (2 * (2 * ℓ))) → G, weight 1 b g := by
    refine (sum_le_sum fun g _ ↦ le_of_eq ?_).trans h3
    have hc : g x ∈ Subgroup.center G := by
      rw [CommGroup.center_eq_top]
      exact Subgroup.mem_top _
    by_cases hg : g x = g y
    · rw [ite_eq_left ⟨hg, hc⟩, ite_eq_right (fun h' ↦ h' hg), mul_zero]
    · rw [ite_eq_right fun h' ↦ hg h'.1, ite_eq_left hg, mul_one]
  have h5 := le_mul_sum_trace hU (fun z _ ↦ hcen z) hP.le hw h4
  have h6 := congrArg Complex.re (sum_exp_pair_projection hU hxy h₁ hs)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at h6
  simp only [Complex.re_ofReal_mul] at h6
  rw [h6, sum_exp_projection h₀ hs]
  refine h5.trans (le_of_eq ?_)
  exact congrArg _ (sum_congr rfl fun g _ ↦ mul_comm _ _)

/-! ### The transition -/

/-- **A first-order deconfinement transition for a finite abelian gauge group of large order**, in
finite volume. Let `d ≥ 2` and `0 < δ ≤ 1`. There are `q₀` and `C > 0` such that for every finite
commutative group `G` with `|G| ≥ q₀` there is `L₀` such that for every `L ≥ L₀` with `4 ∣ L` there
is `s₀ > 0`, `|s₀ - (1 - 1/d) log |G|| ≤ 5`, with the following property. Let `D` be a unitary
representation of dimension `N` in which the elements act by numbers, not all of them by `1`, let
`a > 0`, `T_L = a / s₀`, and let `H = a Σ_e (1 - P_e)` on the torus `(ℤ/L)^d` with the Gauss law.
Then `Z > 0` and for all `x ≠ y`:

1. for `T ≥ T_L (1 + C / L^d)` the mean energy is at least `(1 - δ) a` per link and
   `Z_{xy} ≥ (1 - δ) N² Z`;
2. for `0 < T ≤ T_L (1 - C / L^d)` the mean energy is at most `δ a` per link and
   `Z_{xy} ≤ δ N² Z`.

Here `Z = Σ_i e^{-ω₀_i / T}` and `Z_{xy} = Σ_j e^{-ω_j / T}` are the sums over the energies of the
gauge-invariant states, without charges and with a static charge `D` at `x` and the conjugate one at
`y`. "First order" is the jump of the mean energy in the window. The number `q₀` is not realistic,
and `T_L` may depend on `L`. -/
theorem exists_first_order_transition {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (q₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G],
      q₀ ≤ Fintype.card G → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L → ∃ s₀ : ℝ, 0 < s₀ ∧
      |s₀ - (1 - (d : ℝ)⁻¹) * Real.log (Fintype.card G)| ≤ 5 ∧
      ∀ {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ},
        (∀ g, D g ∈ Matrix.unitaryGroup n ℂ) → (∀ z, ∃ ζ : ℂ, D z = ζ • 1) → (∃ z, D z ≠ 1) →
      ∀ {a T : ℝ}, 0 < a → 0 < T → ∀ {x y : Fin d → ZMod L}, x ≠ y →
      ∀ {J₀ J : Type*} [Fintype J₀] [Fintype J]
        {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
        {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
        IsPureEnergies (hypercubicTorus L d) D
          (ClassHeat.laplace (ClassHeat.projectionWeight G)) a φ₀ ω₀ →
        IsPairEnergies (hypercubicTorus L d) D
          (ClassHeat.laplace (ClassHeat.projectionWeight G)) a x y φ ω →
          0 < ∑ i, Real.exp (-(T⁻¹ * ω₀ i)) ∧
          (a / s₀ * (1 + C / (L : ℝ) ^ d) ≤ T →
            (1 - δ) * a * linkNumber d L * ∑ i, Real.exp (-(T⁻¹ * ω₀ i)) ≤
              ∑ i, ω₀ i * Real.exp (-(T⁻¹ * ω₀ i)) ∧
            (1 - δ) * (Fintype.card n : ℝ) ^ 2 * ∑ i, Real.exp (-(T⁻¹ * ω₀ i)) ≤
              ∑ j, Real.exp (-(T⁻¹ * ω j))) ∧
          (T ≤ a / s₀ * (1 - C / (L : ℝ) ^ d) →
            ∑ i, ω₀ i * Real.exp (-(T⁻¹ * ω₀ i)) ≤
              δ * a * linkNumber d L * ∑ i, Real.exp (-(T⁻¹ * ω₀ i)) ∧
            ∑ j, Real.exp (-(T⁻¹ * ω j)) ≤
              δ * (Fintype.card n : ℝ) ^ 2 * ∑ i, Real.exp (-(T⁻¹ * ω₀ i))) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  -- the constants
  set ε : ℝ := δ / (16 * d) with hε
  have hε0 : 0 < ε := by positivity
  have hεd : ε * d = δ / 16 := by rw [hε]; field_simp
  have hε1 : ε ≤ δ / 32 := by nlinarith
  set A : ℝ := 256 * Real.exp 1 * d + 1 with hA
  have hA0 : 0 < A := by positivity
  set u : ℝ := δ / (8 * A) with hu
  have hu0 : 0 < u := by positivity
  have hAu : A * u = δ / 8 := by rw [hu]; field_simp
  have hAe : 32 * Real.exp 1 ≤ A := by nlinarith
  have hue : 32 * Real.exp 1 * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hAe hu0.le
    linarith
  have hu1 : u ≤ 1 := by nlinarith
  set Y : ℝ := 16 / δ + 1 with hY
  have hδY : δ / 8 * Y = 2 + δ / 8 := by rw [hY]; field_simp; ring
  have hδi : 16 ≤ 16 / δ := by rw [le_div_iff₀ hδ]; linarith
  obtain ⟨q₁, hq₁⟩ := exists_window d hd hε0 (by linarith) (Y := Y) (by linarith)
  obtain ⟨q₂, hq₂⟩ := exists_hasFewMixedCubes (D := d) hd hu0 hu1
  set C₁ : ℝ := 2 * Real.log (16 / ε ^ 2) with hC₁
  have hC₁0 : 0 < C₁ := by
    refine mul_pos two_pos (Real.log_pos ?_)
    rw [one_lt_div (by positivity)]
    nlinarith
  refine ⟨max q₁ q₂, 2 * C₁, by positivity, fun {G} _ _ _ hq ↦ ?_⟩
  obtain ⟨ℓ₀, hℓ₀⟩ := hq₁ ((le_max_left _ _).trans hq)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (4 * C₁)
  refine ⟨4 * ℓ₀ + (d + 1) + (n₁ + 1), fun L _ hL h4 ↦ ?_⟩
  obtain ⟨ℓ, hℓ⟩ := h4
  have hℓ' : L = 2 * (2 * ℓ) := by omega
  subst hℓ'
  have : NeZero ℓ := ⟨fun h ↦ by omega⟩
  obtain ⟨s₀, hs₀, hloc, hYl, hYu, hup, hdown⟩ := hℓ₀ ℓ (by omega)
  refine ⟨s₀, hs₀, hloc, fun {n} _ _ {D} hU hcen hne {a T} ha hT {x y} hxy {J₀ J} _ _
    {φ₀ φ ω₀ ω} h₀ h₁ ↦ ?_⟩
  -- the window
  set M : ℝ := ((2 * (2 * ℓ) : ℕ) : ℝ) ^ d with hM
  have hML : 4 * C₁ + 1 ≤ M := by
    have h1 : (n₁ + 1 : ℝ) ≤ ((2 * (2 * ℓ) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n₁ + 1 ≤ 2 * (2 * ℓ))
    have h2 : ((2 * (2 * ℓ) : ℕ) : ℝ) ≤ M :=
      le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * (2 * ℓ))) (by omega)
    linarith
  have hM0 : 0 < M := by linarith
  set t : ℝ := C₁ / M with ht
  have ht0 : 0 < t := div_pos hC₁0 hM0
  have ht1 : t ≤ 1 / 4 := by rw [ht, div_le_iff₀ hM0]; linarith
  have h2t : 2 * C₁ / M = 2 * t := mul_div_assoc _ _ _
  rw [h2t]
  have hs1 : 1 ≤ s₀ := by
    by_contra! h
    have h2 := Real.exp_lt_exp.2 h
    have h3 := Real.exp_one_lt_d9
    linarith
  have hsT : 0 < T⁻¹ * a := mul_pos (inv_pos.2 hT) ha
  refine ⟨?_, fun hTu ↦ ?_, fun hTl ↦ ?_⟩
  · rw [sum_exp_projection h₀ hsT]
    exact mul_pos (pottsFactor_pos hsT)
      (sum_weight_pos (one_le_bond (Nat.cast_nonneg _) hsT))
  · -- high temperature
    have hs2 : 0 < s₀ - t := by linarith
    have hsle : T⁻¹ * a ≤ s₀ - t := by
      rw [inv_mul_le_iff₀ hT]
      have h1 : a ≤ a / s₀ * (1 + 2 * t) * (s₀ - t) := by
        have h2 : a / s₀ * (1 + 2 * t) * (s₀ - t) - a = a / s₀ * (t * (2 * s₀ - 1 - 2 * t)) := by
          field_simp
          ring
        have h3 : 0 ≤ a / s₀ * (t * (2 * s₀ - 1 - 2 * t)) :=
          mul_nonneg (div_pos ha hs₀).le (mul_nonneg ht0.le (by linarith))
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hTu hs2.le)
    constructor
    · set β₁ : ℝ := (s₀ - t) / a with hβ₁
      have hβa : β₁ * a = s₀ - t := div_mul_cancel₀ _ ha.ne'
      have hexp1 : 1 ≤ δ / 8 * (Real.exp (β₁ * a) - 1) := by
        have h0 : Real.exp (s₀ - t) = Real.exp s₀ * Real.exp (-t) := by
          rw [← Real.exp_add, ← sub_eq_add_neg]
        rw [hβa, h0]
        have h1 : 3 / 4 ≤ Real.exp (-t) := by have := Real.add_one_le_exp (-t); linarith
        have h2 : (1 + Y) * (3 / 4) ≤ Real.exp s₀ * Real.exp (-t) :=
          mul_le_mul (by linarith) h1 (by norm_num) (Real.exp_pos _).le
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ δ / 8)
        linarith
      have hexp2 : Real.exp (β₁ * a) ≤ δ / 8 * Fintype.card G := by
        rw [hβa]
        have h1 : Real.exp (s₀ - t) ≤ Real.exp s₀ := Real.exp_le_exp.2 (by linarith)
        have h2 := mul_le_mul_of_nonneg_left hYu (by positivity : 0 ≤ δ / 8)
        rw [← mul_assoc, hδY] at h2
        nlinarith [mul_nonneg hδ.le (by linarith : 0 ≤ Real.exp s₀ - 1)]
      have h1 := le_energy_of_ordered ha h₀ (β := β₁) (κ := 4 * ε) (η := δ / 8)
        (by rw [hβa]; exact hs2) (by positivity) hexp1 hexp2
        (by rw [hβa]; exact hup _ hs2 le_rfl)
      have h2 := mean_energy_mono ω₀ (β := T⁻¹) (β' := β₁) (by
        rw [hβ₁, le_div_iff₀ ha]
        exact hsle)
      set Z₁ := ∑ i, Real.exp (-(β₁ * ω₀ i)) with hZ₁
      set Z := ∑ i, Real.exp (-(T⁻¹ * ω₀ i)) with hZ
      have hZ₁0 : 0 < Z₁ := by
        rw [hZ₁, sum_exp_projection h₀ (by rw [hβa]; exact hs2)]
        exact mul_pos (pottsFactor_pos (by rw [hβa]; exact hs2))
          (sum_weight_pos (one_le_bond (Nat.cast_nonneg _) (by rw [hβa]; exact hs2)))
      have hZ0 : 0 ≤ Z := sum_nonneg fun i _ ↦ (Real.exp_pos _).le
      have h3 : (1 - δ) * a * linkNumber d (2 * (2 * ℓ)) * Z₁ ≤
          ∑ i, ω₀ i * Real.exp (-(β₁ * ω₀ i)) := by
        refine le_trans ?_ h1
        have h5 : 0 ≤ a * linkNumber d (2 * (2 * ℓ)) * Z₁ := by positivity
        have h6 := mul_le_mul_of_nonneg_right
          (by linarith : 1 - δ ≤ 1 - 4 * ε - 2 * (δ / 8)) h5
        linarith
      refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_)
        ((mul_le_mul_of_nonneg_right h3 hZ0).trans h2)) hZ₁0
      ring
    · have h1 := le_pair_of_ordered hd hU hcen hxy h₀ h₁ (β := T⁻¹) (κ := 4 * ε) (δ := δ) hsT
        hu0.le hue (hq₂ ((le_max_right _ _).trans hq) ℓ (by omega)
          (one_le_bond (Nat.cast_nonneg _) hsT)) (by rw [← hA, hAu]; linarith) (hup _ hsT hsle)
      exact le_trans (le_of_eq (by ring)) h1
  · -- low temperature
    have hsle : s₀ + t ≤ T⁻¹ * a := by
      rw [le_inv_mul_iff₀ hT]
      have h1 : a / s₀ * (1 - 2 * t) * (s₀ + t) ≤ a := by
        have h2 : a - a / s₀ * (1 - 2 * t) * (s₀ + t) =
            a / s₀ * (t * (2 * s₀ - 1 + 2 * t)) := by
          field_simp
          ring
        have h3 : 0 ≤ a / s₀ * (t * (2 * s₀ - 1 + 2 * t)) :=
          mul_nonneg (div_pos ha hs₀).le (mul_nonneg ht0.le (by linarith))
        linarith
      exact (mul_le_mul_of_nonneg_right hTl (by linarith)).trans h1
    have h2 := hdown _ hsle
    have hZ0 : 0 ≤ ∑ i, Real.exp (-(T⁻¹ * ω₀ i)) := sum_nonneg fun i _ ↦ (Real.exp_pos _).le
    constructor
    · refine (energy_le_of_disordered ha h₀ hsT h2).trans ?_
      gcongr
      linarith
    · obtain ⟨z, hz1⟩ := hne
      obtain ⟨ζ, hζ⟩ := hcen z
      refine (pair_le_of_disordered hU hζ (fun h ↦ hz1 (by rw [hζ, h, one_smul])) hxy h₀ h₁ hsT
        h2).trans ?_
      gcongr
      linarith

end GroupElement

end LGT

end
