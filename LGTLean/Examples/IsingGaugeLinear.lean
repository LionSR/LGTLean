/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugeZeroTemperature
import LGTLean.Examples.SpaceTimeOrder
import LGTLean.Net.SeamEnergy
import Mathlib.Algebra.CharP.Two

/-!
# The sharp quantum phase transition of the `ℤ₂` gauge theory in two dimensions

`H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β < 0`, with the Gauss law on the tori
`(ℤ/L)²`, at zero temperature. Let `E₀` be the lowest energy without charges and `E_{xy}` that with
static charges at `x ≠ y`. There is **one** number `l ∈ (0, ∞)` such that
(`LGT.GroupElement.exists_sharp_zeroTemperature_transition`)

* for every `a < l |β|`: `E_{xy} - E₀ ≤ C` for all `L` and all positions of the charges;
* for every `a > l |β|` there is `σ > 0` such that for every `r` and all `L ≥ L₀(r)`:
  `E_{xy} - E₀ ≥ σ |x-y|` for all charges at a distance of at most `r`.

*Proof.* `l` is the supremum of the `a/|β|` with a bounded energy, which is monotone in `a/|β|`.
Above it the finite criterion for the dual spins fails
(`LGT.GroupElement.HasFiniteCriterion.hasBoundedEnergy`), so the dual spins are ordered at every
larger `a/|β|` (`LGT.GroupElement.exists_box_order`). Then every square of plaquettes at one time
that contains one of the charges costs at least `2 c²` for the derivative of the energy in `a`,
`c` the lower bound for the correlations (`LGT.GroupElement.two_mul_sq_le_square`), whatever the
electric field is. The squares around `x` that do not contain `y` are disjoint, and there are at
least `|x-y|/2` of them (`LGT.GroupElement.mul_sq_le_sum_signCost`). The integral over `a` gives
the bound.

**What is known.** For the classical gauge theory in three dimensions the corresponding theorem is
Theorem `thm:LGM_sharp` of arXiv:2509.02850v3, where the area law is taken from the work of Lebowitz
and Pfister. The sharpness of the transition of the quantum Ising model is Theorem `ed_thm` of
arXiv:0901.0328v2; it is not used here. A statement for the Hamiltonian of the gauge theory was not
found in two searches, which is no evidence that there is none.

**Scope.** Two space dimensions. The linear bound is for every fixed distance on large tori; that it
holds uniformly in `L` is known only for large `a/|β|`
(`LGT.GroupElement.exists_zeroTemperature_threshold`). Nothing is said at `a = l |β|`, on the value
of `l`, or on whether the energy is continuous there.
-/

open Finset Filter
open scoped TensorProduct

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace GroupElement

open Ising YangMills

variable {L : ℕ} [NeZero L] {n : ℕ}

/-! ### The signs of an electric field -/

/-- The signs of the links of the torus in space and time for an electric field `h` at the last time
and the parities `k` of the plaquettes. -/
def planeSign (n : ℕ) (h : (Fin 2 → ZMod L) × Fin 2 → ZMod 2) (k : PlaneSquare L → ZMod 2)
    (e : Box (sides L (n + 1)) × Option (Fin 2)) : ℤˣ :=
  dualSign n h k ((boxLinkEquiv L n).symm e)

/-- The dual partition function in the plane, with any signs. -/
theorem dualSum_plane_sign (β₀ a β : ℝ) (h : (Fin 2 → ZMod L) × Fin 2 → ZMod 2)
    (k : PlaneSquare L → ZMod 2) :
    dualSum (squareLinks L) n (stepCouplings _ (PlaneSquare L) n β₀ a β) h k =
      ∑ σ, coupledWeight (fun e ↦ symmDiff {bsrc _ e} {bdst _ e})
        (fun e ↦ sgnR (planeSign n h k e) * dirCoupling (sides L (n + 1))
          (planeCoupling (((n + 1 : ℕ) : ℝ)⁻¹ * (β₀ * a))
            (((n + 1 : ℕ) : ℝ)⁻¹ * (2 * -(β₀ * β)))) e) σ := by
  rw [dualSum, ← Equiv.sum_comp ((boxEquiv L n).arrowCongr (Equiv.refl ℤˣ)).symm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [coupledWeight, coupledWeight, ← Equiv.prod_comp (boxLinkEquiv L n)]
  refine prod_congr rfl fun z _ ↦ ?_
  have h1 := spin_dualSets n σ z
  have h2 : (((boxEquiv L n).arrowCongr (Equiv.refl ℤˣ)).symm σ) = fun q ↦ σ (boxEquiv L n q) := rfl
  rw [h2, h1, planeSign, Equiv.symm_apply_apply]
  congr 2
  rcases z with q | q <;> rfl

/-- The vertex at the position `(a, b)` relative to `x`. -/
def gridVertex (x : Fin 2 → ZMod L) (a b : ℤ) : Fin 2 → ZMod L :=
  ![x 0 + a, x 1 + b]

/-- The same position at a time. -/
def gridPoint (x : Fin 2 → ZMod L) (τ : Fin (n + 1)) (a b : ℤ) : Box (sides L (n + 1)) :=
  boxEquiv L n ((gridVertex x a b, thePlane), τ)

theorem gridVertex_add (x : Fin 2 → ZMod L) (a b : ℤ) :
    gridVertex x a b + Pi.single 0 1 = gridVertex x (a + 1) b ∧
      gridVertex x a b + Pi.single 1 1 = gridVertex x a (b + 1) := by
  constructor <;> funext μ <;> fin_cases μ <;> simp [gridVertex, add_assoc]

theorem gridPoint_add (x : Fin 2 → ZMod L) (τ : Fin (n + 1)) (a b : ℤ) :
    gridPoint x τ a b + Pi.single (some 0) 1 = gridPoint x τ (a + 1) b ∧
      gridPoint x τ a b + Pi.single (some 1) 1 = gridPoint x τ a (b + 1) := by
  have h := gridVertex_add x a b
  constructor
  · have h1 := boxEquiv_sub_single n (gridVertex x (a + 1) b) τ 0
    rwa [← h.1, add_sub_cancel_right, h.1] at h1
  · have h1 := boxEquiv_sub_single n (gridVertex x a (b + 1)) τ 1
    rwa [← h.2, add_sub_cancel_right, h.2] at h1

/-- The sign of a link in space is given by the link of the lattice that it crosses. -/
theorem planeSign_grid (h : (Fin 2 → ZMod L) × Fin 2 → ZMod 2) (k : PlaneSquare L → ZMod 2)
    (x : Fin 2 → ZMod L) (τ : Fin (n + 1)) (a b : ℤ) :
    planeSign n h k (gridPoint x τ a b, some 0) = signTwo (h (gridVertex x (a + 1) b, 1)) ∧
      planeSign n h k (gridPoint x τ a b, some 1) = signTwo (h (gridVertex x a (b + 1), 0)) := by
  have hg := gridVertex_add x a b
  constructor
  · rw [← hg.1]
    simp only [planeSign, boxLinkEquiv, gridPoint, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply,
      dualSign]
    rfl
  · rw [← hg.2]
    simp only [planeSign, boxLinkEquiv, gridPoint, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply,
      dualSign]
    rfl

/-- The boundary at a vertex. -/
theorem linkBoundary_apply (h : (Fin 2 → ZMod L) × Fin 2 → ZMod 2) (x : Fin 2 → ZMod L) (a b : ℤ) :
    linkBoundary (hypercubicTorus L 2) h (gridVertex x (a + 1) (b + 1)) =
      h (gridVertex x (a + 1) (b + 1), 0) + h (gridVertex x a (b + 1), 0) +
        (h (gridVertex x (a + 1) (b + 1), 1) + h (gridVertex x (a + 1) b, 1)) := by
  set v := gridVertex x (a + 1) (b + 1) with hv
  have h0 : gridVertex x a (b + 1) + Pi.single 0 1 = v := (gridVertex_add x a (b + 1)).1
  have h1 : gridVertex x (a + 1) b + Pi.single 1 1 = v := (gridVertex_add x (a + 1) b).2
  rw [linkBoundary, Finset.sum_apply, Fintype.sum_prod_type_right, Fin.sum_univ_two]
  have h2 : ∀ (μ : Fin 2) (w : Fin 2 → ZMod L), w + Pi.single μ 1 = v →
      ∑ u : Fin 2 → ZMod L, (h (u, μ) • (Pi.single ((hypercubicTorus L 2).src (u, μ)) 1 +
        Pi.single ((hypercubicTorus L 2).dst (u, μ)) 1 : (Fin 2 → ZMod L) → ZMod 2)) v =
          h (v, μ) + h (w, μ) := fun μ w hw ↦ by
    have h3 : ∀ u : Fin 2 → ZMod L, (h (u, μ) • (Pi.single ((hypercubicTorus L 2).src (u, μ)) 1 +
        Pi.single ((hypercubicTorus L 2).dst (u, μ)) 1 : (Fin 2 → ZMod L) → ZMod 2)) v =
          (if u = v then h (u, μ) else 0) + if u = w then h (u, μ) else 0 := fun u ↦ by
      rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, Pi.single_apply, Pi.single_apply]
      change h (u, μ) * (if v = u then 1 else 0) +
        h (u, μ) * (if v = u + Pi.single μ 1 then 1 else 0) = _
      have h4 : v = u + Pi.single μ 1 ↔ u = w := by
        rw [← hw, add_left_inj, eq_comm]
      simp only [h4, @eq_comm _ v u, mul_ite, mul_one, mul_zero]
    rw [sum_congr rfl fun u _ ↦ h3 u, sum_add_distrib]
    simp
  rw [h2 0 _ h0, h2 1 _ h1]

theorem sum_telescope (f : ℕ → ZMod 2) (l : ℕ) :
    ∑ i ∈ range l, (f (i + 1) + f i) = f l + f 0 := by
  induction l with
  | zero => rw [sum_range_zero, CharTwo.add_self_eq_zero]
  | succ l ih =>
    rw [sum_range_succ, ih]
    generalize f (l + 1) = a
    generalize f l = b
    generalize f 0 = c
    revert a b c
    decide

/-- **The flux through a square** is the number of charges in it, modulo two. -/
theorem sum_boundary_square (h : (Fin 2 → ZMod L) × Fin 2 → ZMod 2) (x : Fin 2 → ZMod L)
    (a b : ℤ) (l : ℕ) :
    ∑ i ∈ range l, ∑ j ∈ range l,
      linkBoundary (hypercubicTorus L 2) h (gridVertex x (a + i + 1) (b + j + 1)) =
        (∑ i ∈ range l, h (gridVertex x (a + i + 1) b, 1) +
          ∑ j ∈ range l, h (gridVertex x (a + l) (b + j + 1), 0)) +
        (∑ j ∈ range l, h (gridVertex x a (b + j + 1), 0) +
          ∑ i ∈ range l, h (gridVertex x (a + i + 1) (b + l), 1)) := by
  simp only [linkBoundary_apply, sum_add_distrib]
  have h1 : ∑ i ∈ range l, ∑ j ∈ range l, h (gridVertex x (a + i + 1) (b + j + 1), 0) +
      ∑ i ∈ range l, ∑ j ∈ range l, h (gridVertex x (a + i) (b + j + 1), 0) =
        ∑ j ∈ range l, h (gridVertex x (a + l) (b + j + 1), 0) +
          ∑ j ∈ range l, h (gridVertex x a (b + j + 1), 0) := by
    rw [sum_comm, sum_comm (f := fun i j : ℕ ↦ h (gridVertex x (a + i) (b + j + 1), 0)),
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have h2 := sum_telescope (fun i ↦ h (gridVertex x (a + i) (b + j + 1), 0)) l
    rw [← sum_add_distrib]
    push_cast at h2
    simp only [add_zero, ← add_assoc] at h2
    exact h2
  have h2 : ∑ i ∈ range l, ∑ j ∈ range l, h (gridVertex x (a + i + 1) (b + j + 1), 1) +
      ∑ i ∈ range l, ∑ j ∈ range l, h (gridVertex x (a + i + 1) (b + j), 1) =
        ∑ i ∈ range l, h (gridVertex x (a + i + 1) (b + l), 1) +
          ∑ i ∈ range l, h (gridVertex x (a + i + 1) b, 1) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have h2 := sum_telescope (fun j ↦ h (gridVertex x (a + i + 1) (b + j), 1)) l
    rw [← sum_add_distrib]
    push_cast at h2
    simp only [add_zero, ← add_assoc] at h2
    exact h2
  rw [h1, h2]
  ring

/-! ### The energy of a square around a charge -/

/-- The energy that the reversed signs cost at a link. -/
def signCost (t : Box (sides L (n + 1)) × Option (Fin 2) → ℝ)
    (J : Box (sides L (n + 1)) × Option (Fin 2) → ℤˣ)
    (e : Box (sides L (n + 1)) × Option (Fin 2)) : ℝ :=
  coupledMean (fun e ↦ symmDiff {bsrc _ e} {bdst _ e}) t (spin (symmDiff {bsrc _ e} {bdst _ e})) -
    sgnR (J e) * signedMean (fun e ↦ symmDiff {bsrc _ e} {bdst _ e}) t J
      (spin (symmDiff {bsrc _ e} {bdst _ e}))

variable {t : Box (sides L (n + 1)) × Option (Fin 2) → ℝ}
  {J : Box (sides L (n + 1)) × Option (Fin 2) → ℤˣ}

theorem signCost_eq (e : Box (sides L (n + 1)) × Option (Fin 2)) : signCost t J e =
    coupledMean (fun e ↦ symmDiff {bsrc _ e} {bdst _ e}) t (pairSpin (bsrc _ e) (bdst _ e)) -
      sgnR (J e) * signedMean (fun e ↦ symmDiff {bsrc _ e} {bdst _ e}) t J
        (pairSpin (bsrc _ e) (bdst _ e)) := by
  have h1 : pairSpin (bsrc _ e) (bdst _ e) = spin (symmDiff {bsrc _ e} {bdst _ e}) :=
    funext fun σ ↦ pairSpin_eq _ _ σ
  rw [h1, signCost]

theorem signCost_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1)
    (e : Box (sides L (n + 1)) × Option (Fin 2)) : 0 ≤ signCost t J e := by
  rw [signCost_eq]
  exact (abs_nonneg _).trans (abs_sub_le_pairMean_sub (S := fun e ↦ symmDiff {bsrc _ e} {bdst _ e})
    J ht ht1 (J e) (bsrc _ e) (bdst _ e) (bsrc _ e))

/-- **One square costs energy**, if it contains an odd number of charges. -/
theorem two_mul_sq_le_square (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1)
    {h : (Fin 2 → ZMod L) × Fin 2 → ZMod 2} {k : PlaneSquare L → ZMod 2}
    (x : Fin 2 → ZMod L) (τ : Fin (n + 1)) (a b : ℤ) (l : ℕ) {m : ℝ} (hm : 0 < m)
    (hflux : ∑ i ∈ range l, ∑ j ∈ range l,
      linkBoundary (hypercubicTorus L 2) h (gridVertex x (a + i + 1) (b + j + 1)) = 1)
    (horder : ∀ i j : ℕ, i ≤ l → j ≤ l → m ≤ coupledMean
      (fun e ↦ symmDiff {bsrc _ e} {bdst _ e}) t
        (pairSpin (gridPoint x τ a b) (gridPoint x τ (a + i) (b + j)))) :
    2 * m ^ 2 ≤ ∑ i ∈ range l,
      ((signCost t (planeSign n h k) (gridPoint x τ (a + i) b, some 0) +
        signCost t (planeSign n h k) (gridPoint x τ (a + i) (b + l), some 0)) +
      (signCost t (planeSign n h k) (gridPoint x τ a (b + i), some 1) +
        signCost t (planeSign n h k) (gridPoint x τ (a + l) (b + i), some 1))) := by
  set J := planeSign n h k with hJ
  set S : Box (sides L (n + 1)) × Option (Fin 2) → Finset (Box (sides L (n + 1))) :=
    fun e ↦ symmDiff {bsrc _ e} {bdst _ e} with hS
  set z := gridPoint x τ a b with hz
  have hstep0 : ∀ a b : ℤ, bdst _ (gridPoint x τ a b, some 0) = gridPoint x τ (a + 1) b :=
    fun a b ↦ (gridPoint_add x τ a b).1
  have hstep1 : ∀ a b : ℤ, bdst _ (gridPoint x τ a b, some 1) = gridPoint x τ a (b + 1) :=
    fun a b ↦ (gridPoint_add x τ a b).2
  -- the two directions
  have hpath0 : ∀ j : ℕ, j ≤ l → m ^ 2 * |sgnR (∏ i ∈ range l, J (gridPoint x τ (a + i) (b + j),
      some 0)) * twistRatio S t J z (gridPoint x τ (a + l) (b + j)) -
        twistRatio S t J z (gridPoint x τ a (b + j))| ≤
          ∑ i ∈ range l, signCost t J (gridPoint x τ (a + i) (b + j), some 0) := fun j hj ↦ by
    have h1 := sq_mul_abs_le_sum_path (S := S) J ht ht1 z
      (fun i : ℕ ↦ gridPoint x τ (a + i) (b + j))
      (fun i ↦ J (gridPoint x τ (a + i) (b + j), some 0)) hm l fun i hi ↦ horder i j hi hj
    simp only [Nat.cast_zero, add_zero] at h1
    refine h1.trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
    rw [signCost_eq, hstep0]
    push_cast
    rw [← add_assoc]
    rfl
  have hpath1 : ∀ i : ℕ, i ≤ l → m ^ 2 * |sgnR (∏ j ∈ range l, J (gridPoint x τ (a + i) (b + j),
      some 1)) * twistRatio S t J z (gridPoint x τ (a + i) (b + l)) -
        twistRatio S t J z (gridPoint x τ (a + i) b)| ≤
          ∑ j ∈ range l, signCost t J (gridPoint x τ (a + i) (b + j), some 1) := fun i hi ↦ by
    have h1 := sq_mul_abs_le_sum_path (S := S) J ht ht1 z
      (fun j : ℕ ↦ gridPoint x τ (a + i) (b + j))
      (fun j ↦ J (gridPoint x τ (a + i) (b + j), some 1)) hm l fun j hj ↦ horder i j hi hj
    simp only [Nat.cast_zero, add_zero] at h1
    refine h1.trans (le_of_eq (sum_congr rfl fun j _ ↦ ?_))
    rw [signCost_eq, hstep1]
    push_cast
    rw [← add_assoc]
    rfl
  have e1 := hpath0 0 (Nat.zero_le l)
  have e2 := hpath1 l le_rfl
  have e3 := hpath1 0 (Nat.zero_le l)
  have e4 := hpath0 l le_rfl
  simp only [Nat.cast_zero, add_zero] at e1 e3
  have hprod : (∏ i ∈ range l, J (gridPoint x τ (a + i) b, some 0)) *
      (∏ j ∈ range l, J (gridPoint x τ (a + l) (b + j), some 1)) *
        ((∏ j ∈ range l, J (gridPoint x τ a (b + j), some 1)) *
          ∏ i ∈ range l, J (gridPoint x τ (a + i) (b + l), some 0)) = -1 := by
    simp only [hJ, (planeSign_grid h k x τ _ _).1, (planeSign_grid h k x τ _ _).2, ← signTwo_sum,
      ← signTwo_add]
    rw [← sum_boundary_square, hflux]
    rfl
  have h1 := two_mul_sq_le_of_corners (S := S) J ht ht1 hprod e1 e2 e3 e4
  refine h1.trans (le_of_eq ?_)
  simp only [sum_add_distrib]
  ring

/-! ### All squares and times -/

theorem intCast_inj_of_lt {R : ℕ} (hR : 2 * R ≤ L) {p q : ℤ} (hp : -(R : ℤ) ≤ p ∧ p < R)
    (hq : -(R : ℤ) ≤ q ∧ q < R) (h : (p : ZMod L) = q) : p = q := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub p q L).1 h
  obtain ⟨c, hc⟩ := h1
  have hL : (2 * R : ℤ) ≤ L := by exact_mod_cast hR
  have h2 : c = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h3 | h3
    · nlinarith [hp.1, hp.2, hq.1, hq.2]
    · nlinarith [hp.1, hp.2, hq.1, hq.2]
  rw [h2, mul_zero] at hc
  linarith

theorem gridPoint_inj {R : ℕ} (hR : 2 * R ≤ L) (x : Fin 2 → ZMod L) {τ τ' : Fin (n + 1)}
    {a b a' b' : ℤ} (ha : -(R : ℤ) ≤ a ∧ a < R) (hb : -(R : ℤ) ≤ b ∧ b < R)
    (ha' : -(R : ℤ) ≤ a' ∧ a' < R) (hb' : -(R : ℤ) ≤ b' ∧ b' < R)
    (h : gridPoint x τ a b = gridPoint x τ' a' b') : τ = τ' ∧ a = a' ∧ b = b' := by
  have h1 := (boxEquiv L n).injective h
  rw [Prod.mk.injEq, Prod.mk.injEq] at h1
  obtain ⟨⟨h2, -⟩, h3⟩ := h1
  have h4 : x 0 + (a : ZMod L) = x 0 + a' := congrFun h2 0
  have h5 : x 1 + (b : ZMod L) = x 1 + b' := congrFun h2 1
  exact ⟨h3, intCast_inj_of_lt hR ha ha' (add_left_cancel h4),
    intCast_inj_of_lt hR hb hb' (add_left_cancel h5)⟩

/-- The sides of the squares in one of the two directions are different links. -/
theorem sum_sides_le {R : ℕ} (f : Box (sides L (n + 1)) × Option (Fin 2) → ℝ)
    (hf : ∀ e, 0 ≤ f e) (μ : Fin 2) (g : Fin (n + 1) → ℤ → ℤ → Box (sides L (n + 1)))
    (hg : ∀ τ τ' (a b a' b' : ℤ), (-(R : ℤ) ≤ a ∧ a < R) → (-(R : ℤ) ≤ b ∧ b < R) →
      (-(R : ℤ) ≤ a' ∧ a' < R) → (-(R : ℤ) ≤ b' ∧ b' < R) → g τ a b = g τ' a' b' →
        τ = τ' ∧ a = a' ∧ b = b') :
    ∑ τ, ∑ ρ ∈ range R, ∑ i ∈ range (2 * ρ + 1),
      (f (g τ (-(ρ + 1 : ℤ) + i) (-(ρ + 1 : ℤ)), some μ) +
        f (g τ (-(ρ + 1 : ℤ) + i) ρ, some μ)) ≤
      ∑ e with e.2 = some μ, f e := by
  set T : Finset (Σ _ : Fin (n + 1), Σ _ : ℕ, Bool × ℕ) := univ.sigma fun _ ↦
    (range R).sigma fun ρ ↦ univ ×ˢ range (2 * ρ + 1) with hT
  set Φ : (Σ _ : Fin (n + 1), Σ _ : ℕ, Bool × ℕ) → Box (sides L (n + 1)) × Option (Fin 2) :=
    fun q ↦ (g q.1 (-(q.2.1 + 1 : ℤ) + q.2.2.2)
      (if q.2.2.1 then (q.2.1 : ℤ) else -(q.2.1 + 1 : ℤ)), some μ) with hΦ
  have h1 : ∑ τ, ∑ ρ ∈ range R, ∑ i ∈ range (2 * ρ + 1),
      (f (g τ (-(ρ + 1 : ℤ) + i) (-(ρ + 1 : ℤ)), some μ) +
        f (g τ (-(ρ + 1 : ℤ) + i) ρ, some μ)) = ∑ q ∈ T, f (Φ q) := by
    rw [hT, sum_sigma]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [sum_sigma]
    refine sum_congr rfl fun ρ _ ↦ ?_
    rw [sum_product, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [add_comm]
    simp [hΦ]
  have hinj : Set.InjOn Φ T := by
    rintro ⟨τ, ρ, s, i⟩ hq ⟨τ', ρ', s', i'⟩ hq' h
    simp only [hT, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, true_and, mem_range,
      mem_product] at hq hq'
    have h2 := (Prod.mk.inj h).1
    dsimp only at h2
    obtain ⟨rfl, h3, h4⟩ := hg _ _ _ _ _ _ (by omega) (by split_ifs <;> omega) (by omega)
      (by split_ifs <;> omega) h2
    have h5 : s = s' ∧ ρ = ρ' := by
      cases s <;> cases s' <;> simp at h4 ⊢ <;> omega
    obtain ⟨rfl, rfl⟩ := h5
    have h6 : i = i' := by omega
    rw [h6]
  rw [h1, ← sum_image fun q hq q' hq' h ↦ hinj hq hq' h]
  refine sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e _ _ ↦ hf e
  obtain ⟨q, -, rfl⟩ := mem_image.1 he
  exact mem_filter.2 ⟨mem_univ _, rfl⟩

/-- The squares around `x` that do not contain `y` have one charge. -/
theorem flux_eq_one {x y : Fin 2 → ZMod L} {h : (Fin 2 → ZMod L) × Fin 2 → ZMod 2}
    (hh : linkBoundary (hypercubicTorus L 2) h = pairCharge x y) {R : ℕ} (hR : 2 * R ≤ L)
    (hy : ∃ μ, R ≤ torusDist (x μ) (y μ)) {ρ : ℕ} (hρ : ρ < R) :
    ∑ i ∈ range (2 * ρ + 1), ∑ j ∈ range (2 * ρ + 1),
      linkBoundary (hypercubicTorus L 2) h
        (gridVertex x (-(ρ + 1 : ℤ) + i + 1) (-(ρ + 1 : ℤ) + j + 1)) = 1 := by
  have h1 : ∀ i ∈ range (2 * ρ + 1), ∀ j ∈ range (2 * ρ + 1),
      linkBoundary (hypercubicTorus L 2) h
        (gridVertex x (-(ρ + 1 : ℤ) + i + 1) (-(ρ + 1 : ℤ) + j + 1)) =
          if i = ρ then (if j = ρ then 1 else 0) else 0 := fun i hi j hj ↦ by
    have hi' := mem_range.1 hi
    have hj' := mem_range.1 hj
    set v := gridVertex x (-(ρ + 1 : ℤ) + i + 1) (-(ρ + 1 : ℤ) + j + 1) with hv
    have hv0 : v 0 = x 0 + ((-(ρ + 1 : ℤ) + i + 1 : ℤ) : ZMod L) := rfl
    have hv1 : v 1 = x 1 + ((-(ρ + 1 : ℤ) + j + 1 : ℤ) : ZMod L) := rfl
    have hvy : v ≠ y := fun h2 ↦ by
      obtain ⟨μ, hμ⟩ := hy
      have h3 : ∃ c : ℤ, c.natAbs < R ∧ y μ = x μ + (c : ZMod L) := by
        rw [← h2]
        fin_cases μ
        · exact ⟨_, by omega, hv0⟩
        · exact ⟨_, by omega, hv1⟩
      obtain ⟨c, hc, h4⟩ := h3
      have h5 := natAbs_valMinAbs_intCast_le (L := L) c
      rw [torusDist, h4, add_sub_cancel_left] at hμ
      omega
    have hvx : v = x ↔ i = ρ ∧ j = ρ := by
      constructor
      · intro h2
        have h3 : ((-(ρ + 1 : ℤ) + i + 1 : ℤ) : ZMod L) = ((0 : ℤ) : ZMod L) := by
          have h4 := hv0
          rw [h2] at h4
          rw [Int.cast_zero]
          exact (left_eq_add.1 h4)
        have h4 : ((-(ρ + 1 : ℤ) + j + 1 : ℤ) : ZMod L) = ((0 : ℤ) : ZMod L) := by
          have h4 := hv1
          rw [h2] at h4
          rw [Int.cast_zero]
          exact (left_eq_add.1 h4)
        have h5 := intCast_inj_of_lt hR (by omega) (by omega) h3
        have h6 := intCast_inj_of_lt hR (by omega) (by omega) h4
        omega
      · rintro ⟨rfl, rfl⟩
        funext μ
        fin_cases μ
        · refine hv0.trans ?_
          simp
        · refine hv1.trans ?_
          simp
    rw [hh, pairCharge, Pi.add_apply, Pi.single_apply, Pi.single_apply, ite_eq_right hvy, add_zero]
    simp only [hvx]
    split_ifs <;> first | rfl | tauto
  rw [sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ h1 i hi j hj]
  have h2 : ρ ∈ range (2 * ρ + 1) := mem_range.2 (by omega)
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', h2, ite_true]

/-- **All squares and all times together.** -/
theorem mul_sq_le_sum_signCost (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1)
    {x y : Fin 2 → ZMod L} {h : (Fin 2 → ZMod L) × Fin 2 → ZMod 2} {k : PlaneSquare L → ZMod 2}
    (hh : linkBoundary (hypercubicTorus L 2) h = pairCharge x y) {R : ℕ} (hR : 2 * R ≤ L)
    (hy : ∃ μ, R ≤ torusDist (x μ) (y μ)) {m : ℝ} (hm : 0 < m)
    (horder : ∀ i j : ℕ, i ≤ 2 * R → j ≤ 2 * R → ∀ u : Box (sides L (n + 1)), m ≤ coupledMean
      (fun e ↦ symmDiff {bsrc _ e} {bdst _ e}) t (pairSpin u (u +
        (Pi.single (some 0) (i : ZMod (sides L (n + 1) (some 0))) +
          Pi.single (some 1) (j : ZMod (sides L (n + 1) (some 1))))))) :
    (n + 1 : ℕ) * (R * (2 * m ^ 2)) ≤ ∑ e with e.2 ≠ none, signCost t (planeSign n h k) e := by
  set J := planeSign n h k with hJ
  have hD := signCost_nonneg (J := J) ht ht1
  have hdisp : ∀ (τ : Fin (n + 1)) (a b : ℤ) (i j : ℕ), gridPoint x τ (a + i) (b + j) =
      gridPoint x τ a b + (Pi.single (some 0) (i : ZMod (sides L (n + 1) (some 0))) +
        Pi.single (some 1) (j : ZMod (sides L (n + 1) (some 1)))) := fun τ a b i j ↦ by
    funext q
    rcases q with - | μ
    · rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne (by simp), Pi.single_eq_of_ne (by simp),
        add_zero, add_zero]
      rfl
    · fin_cases μ
      · have e : (Pi.single (some 0) (i : ZMod (sides L (n + 1) (some 0))) +
            Pi.single (some 1) (j : ZMod (sides L (n + 1) (some 1))) : Box (sides L (n + 1)))
              (some 0) = (i : ZMod (sides L (n + 1) (some 0))) := by
          rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), add_zero]
        refine Eq.trans ?_ (congrArg (gridPoint x τ a b (some 0) + ·) e).symm
        change x 0 + ((a + i : ℤ) : ZMod L) = x 0 + (a : ZMod L) + (i : ZMod L)
        push_cast
        ring
      · have e : (Pi.single (some 0) (i : ZMod (sides L (n + 1) (some 0))) +
            Pi.single (some 1) (j : ZMod (sides L (n + 1) (some 1))) : Box (sides L (n + 1)))
              (some 1) = (j : ZMod (sides L (n + 1) (some 1))) := by
          rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), zero_add]
        refine Eq.trans ?_ (congrArg (gridPoint x τ a b (some 1) + ·) e).symm
        change x 1 + ((b + j : ℤ) : ZMod L) = x 1 + (b : ZMod L) + (j : ZMod L)
        push_cast
        ring
  have hsq : ∀ (τ : Fin (n + 1)), ∀ ρ ∈ range R, 2 * m ^ 2 ≤ ∑ i ∈ range (2 * ρ + 1),
      ((signCost t J (gridPoint x τ (-(ρ + 1 : ℤ) + i) (-(ρ + 1 : ℤ)), some 0) +
        signCost t J (gridPoint x τ (-(ρ + 1 : ℤ) + i) ρ, some 0)) +
      (signCost t J (gridPoint x τ (-(ρ + 1 : ℤ)) (-(ρ + 1 : ℤ) + i), some 1) +
        signCost t J (gridPoint x τ ρ (-(ρ + 1 : ℤ) + i), some 1))) := fun τ ρ hρ ↦ by
    have hρ' := mem_range.1 hρ
    have h1 := two_mul_sq_le_square (k := k) ht ht1 x τ (-(ρ + 1 : ℤ)) (-(ρ + 1 : ℤ)) (2 * ρ + 1) hm
      (flux_eq_one hh hR hy hρ') fun i j hi hj ↦ by
        rw [hdisp]
        exact horder i j (by omega) (by omega) _
    have h2 : -(ρ + 1 : ℤ) + ((2 * ρ + 1 : ℕ) : ℤ) = ρ := by
      push_cast
      ring
    rw [h2] at h1
    exact h1
  have h1 : (n + 1 : ℕ) * (R * (2 * m ^ 2)) = ∑ _τ : Fin (n + 1), ∑ _ρ ∈ range R, 2 * m ^ 2 := by
    simp only [sum_const, card_univ, Fintype.card_fin, card_range, nsmul_eq_mul]
  rw [h1]
  refine (sum_le_sum fun τ _ ↦ sum_le_sum (hsq τ)).trans ?_
  simp only [sum_add_distrib (s := range (2 * _ + 1)), sum_add_distrib]
  have e0 := sum_sides_le (L := L) (n := n) (R := R) (signCost t J) hD 0
    (fun τ a b ↦ gridPoint x τ a b) fun τ τ' a b a' b' ha hb ha' hb' h ↦
      gridPoint_inj hR x ha hb ha' hb' h
  have e1 := sum_sides_le (L := L) (n := n) (R := R) (signCost t J) hD 1
    (fun τ a b ↦ gridPoint x τ b a) fun τ τ' a b a' b' ha hb ha' hb' h ↦ by
      obtain ⟨h1, h2, h3⟩ := gridPoint_inj hR x hb ha hb' ha' h
      exact ⟨h1, h3, h2⟩
  simp only [sum_add_distrib] at e0 e1
  have h2 : ∑ e with e.2 ≠ none, signCost t J e =
      ∑ e with e.2 = some 0, signCost t J e + ∑ e with e.2 = some 1, signCost t J e := by
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ ↦ rfl
      ext ⟨v, i⟩
      simp only [mem_filter, mem_univ, true_and, mem_union]
      rcases i with - | μ
      · simp
      · fin_cases μ <;> simp
    · refine disjoint_filter.2 fun e _ h3 h4 ↦ ?_
      rw [h3] at h4
      exact absurd h4 (by decide)
  rw [h2]
  linarith

/-! ### The energies -/

local notation "ℤ₂" => Multiplicative (ZMod 2)

theorem spaceCoupling_eq_tanh (s : ℝ) : spaceCoupling s = Real.tanh s := by
  have h2 : Real.exp (-(2 * s)) = Real.exp (-s) * Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos s
  have h5 := Real.exp_pos (-s)
  rw [spaceCoupling, h2, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-Real.exp (-s)) * h3

/-- The couplings of the dual spins as a function of the coupling in space. -/
theorem dirCoupling_stepPlane (N : ℕ) [NeZero N] (a β : ℝ) (m : ℕ) :
    dirCoupling (sides L N) (stepPlane a β m) = partCoupling
      (univ.filter fun e : Box (sides L N) × Option (Fin 2) ↦ e.2 ≠ none)
        (fun _ ↦ timeCoupling (-(2 * β) / (m + 1))) (a / (m + 1)) := by
  funext ⟨v, i⟩
  rcases i with - | i
  · exact (ite_eq_right (by simp)).symm
  · refine Eq.trans ?_ (ite_eq_left (by simp)).symm
    exact spaceCoupling_eq_tanh _

/-- **The dual partition functions with charges** at the inverse temperature `T + 1`, if the dual
spins are ordered at `a₁ < a₂`. -/
theorem dualSum_le_exp {a₁ a₂ β c : ℝ} (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (hβ : β < 0) (hc : 0 < c)
    {x y : Fin 2 → ZMod L} {R T m : ℕ} (hR : 2 * R ≤ L) (hy : ∃ μ, R ≤ torusDist (x μ) (y μ))
    (horder : ∀ i j : ℕ, i ≤ 2 * R → j ≤ 2 * R →
      ∀ u : Box (sides L (T * (m + 1) + m + 1)),
        c ≤ mean (bsrc _) (bdst _) (dirCoupling _ (stepPlane a₁ β m)) fun σ ↦
          spin {u} σ * spin {u + (Pi.single (some 0) (i : ZMod (sides L _ (some 0))) +
            Pi.single (some 1) (j : ZMod (sides L _ (some 1))))} σ)
    {h : (Fin 2 → ZMod L) × Fin 2 → ZMod 2}
    (hh : linkBoundary (hypercubicTorus L 2) h = pairCharge x y) (k : PlaneSquare L → ZMod 2) :
    dualSum (squareLinks L) (T * (m + 1) + m)
        (stepCouplings _ (PlaneSquare L) (T * (m + 1) + m) (T + 1) a₂ β) h k ≤
      Real.exp (-((a₂ - a₁) * (R * (2 * c ^ 2)) * (T + 1))) *
        dualSum (squareLinks L) (T * (m + 1) + m)
          (stepCouplings _ (PlaneSquare L) (T * (m + 1) + m) (T + 1) a₂ β) 0 0 := by
  have hk : (0 : ℝ) < m + 1 := by positivity
  set A := univ.filter fun e : Box (sides L (T * (m + 1) + m + 1)) × Option (Fin 2) ↦ e.2 ≠ none
    with hA
  set w : Box (sides L (T * (m + 1) + m + 1)) × Option (Fin 2) → ℝ :=
    fun _ ↦ timeCoupling (-(2 * β) / (m + 1)) with hw
  have hr : 0 < -(2 * β) / ((m : ℝ) + 1) := div_pos (by linarith) hk
  have hw0 : ∀ e, 0 ≤ w e := fun _ ↦ timeCoupling_nonneg hr.le
  have hw1 : ∀ e, w e < 1 := fun _ ↦ timeCoupling_lt_one hr
  have hmain := signed_mul_exp_le (S := fun e : Box (sides L (T * (m + 1) + m + 1)) ×
      Option (Fin 2) ↦ symmDiff {bsrc _ e} {bdst _ e}) (A := A) hw0 hw1 (planeSign _ h k)
    (K₁ := a₁ / (m + 1)) (K₂ := a₂ / (m + 1))
    (Γ := (T * (m + 1) + m + 1 : ℕ) * (R * (2 * c ^ 2))) (by positivity)
    (div_le_div_of_nonneg_right ha hk.le) fun K hK ↦ by
      have hK0 : 0 ≤ K := (by positivity : 0 ≤ a₁ / ((m : ℝ) + 1)).trans hK.1
      refine mul_sq_le_sum_signCost (n := T * (m + 1) + m) (partCoupling_nonneg hw0 hK0)
        (partCoupling_lt_one hw1 K) hh hR hy hc fun i j hi hj u ↦ ?_
      refine (horder i j hi hj u).trans ?_
      rw [dirCoupling_stepPlane]
      set v := u + (Pi.single (some 0) (i : ZMod (sides L (T * (m + 1) + m + 1) (some 0))) +
        Pi.single (some 1) (j : ZMod (sides L (T * (m + 1) + m + 1) (some 1))))
      have h1 : (fun σ : Box (sides L (T * (m + 1) + m + 1)) → ℤˣ ↦ spin {u} σ * spin {v} σ) =
          pairSpin u v := funext fun σ ↦ by simp [spin, pairSpin]
      rw [h1]
      refine mean_mono (partCoupling_nonneg hw0 (by positivity)) (fun e ↦ ?_)
        (partCoupling_lt_one hw1 K) (isPositive_pairSpin u v)
      unfold partCoupling
      split_ifs
      · exact tanh_mono hK.1
      · exact le_rfl
  have hT : ((T * (m + 1) + m + 1 : ℕ) : ℝ) = (T + 1) * (m + 1) := by push_cast; ring
  have hexp : (a₂ / ((m : ℝ) + 1) - a₁ / (m + 1)) *
      ((T * (m + 1) + m + 1 : ℕ) * (R * (2 * c ^ 2))) =
        (a₂ - a₁) * (R * (2 * c ^ 2)) * (T + 1) := by
    rw [hT]
    field_simp
  rw [hexp] at hmain
  have h0 := dualSum_plane_zero (L := L) (T * (m + 1) + m) (T + 1) a₂ β
  have h1 := dualSum_plane_sign (L := L) (n := T * (m + 1) + m) (T + 1) a₂ β h k
  rw [planeCoupling_eq, dirCoupling_stepPlane] at h0
  rw [planeCoupling_eq, dirCoupling_stepPlane] at h1
  rw [h0, h1, Real.exp_neg]
  rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  exact hmain

/-- **Linear confinement on large tori**: there is `σ > 0` such that for all charges at a distance
of at most `r` and all `L ≥ L₀(r)`, `E_{xy} - E₀ ≥ σ |x-y|`. -/
def HasLinearEnergyLimit (a β : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ r : ℕ, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ {x y : Fin 2 → ZMod L}, x ≠ y → latticeDist y x ≤ r →
      ∀ {J₀ J : Type} [Fintype J₀] [Fintype J]
        {φ₀ : J₀ → (⨂[ℂ] _ : Fin 2 → ZMod L, ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))}
        {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
        IsTorusEnergies L 2 (cyclicCharge 2) (cyclicWeight 2) a β φ₀ ω₀ →
        IsTorusPairEnergies L 2 (cyclicCharge 2) (cyclicWeight 2) a β x y φ ω →
        ∀ E₀ E₁ : ℝ, IsLeast (Set.range ω₀) E₀ → IsLeast (Set.range ω) E₁ →
          σ * latticeDist y x ≤ E₁ - E₀

/-- **If the finite criterion fails, the charges are confined at every larger coupling.** -/
theorem hasLinearEnergyLimit_of_not {a β ρ a₂ : ℝ} (ha : 0 < a) (hβ : β < 0)
    (hno : ¬ HasFiniteCriterion a β) (hρ : 1 < ρ) (ha₂ : ρ * a < a₂) :
    HasLinearEnergyLimit a₂ (β / ρ) := by
  obtain ⟨c, hc, horder⟩ := exists_box_order ha hβ hno hρ
  have hρ0 : 0 < ρ := by linarith
  have hβρ : β / ρ < 0 := div_neg_of_neg_of_pos hβ hρ0
  have hgap : 0 < a₂ - ρ * a := by linarith
  have ha₁ : 0 < ρ * a := by positivity
  refine ⟨(a₂ - ρ * a) * c ^ 2, by positivity, fun r ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := horder (2 * r)
  refine ⟨L₀ + 1, fun L _ hL x y hxy hdist J₀ J _ _ φ₀ φ ω₀ ω h₀ h₁ E₀ E₁ hE₀ hE₁ ↦ ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  set R := max (torusDist (x 0) (y 0)) (torusDist (x 1) (y 1)) with hR
  have hhalf : ∀ u v : ZMod (M + 1), 2 * torusDist u v ≤ M + 1 := fun u v ↦ by
    have h1 := ZMod.natAbs_valMinAbs_le (v - u)
    unfold torusDist
    omega
  have hRL : 2 * R ≤ M + 1 := by
    rcases max_choice (torusDist (x 0) (y 0)) (torusDist (x 1) (y 1)) with h | h <;>
      rw [hR, h] <;> exact hhalf _ _
  have hy : ∃ μ, R ≤ torusDist (x μ) (y μ) := by
    rcases max_choice (torusDist (x 0) (y 0)) (torusDist (x 1) (y 1)) with h | h
    · exact ⟨0, by rw [hR, h]⟩
    · exact ⟨1, by rw [hR, h]⟩
  have hd : latticeDist y x = torusDist (x 0) (y 0) + torusDist (x 1) (y 1) := by
    rw [latticeDist_comm, latticeDist, Fin.sum_univ_two]
  have hRr : R ≤ r := by
    rw [hd] at hdist
    exact max_le (by omega) (by omega)
  have hdR : (latticeDist y x : ℝ) ≤ 2 * R := by
    have h1 := le_max_left (torusDist (x 0) (y 0)) (torusDist (x 1) (y 1))
    have h2 := le_max_right (torusDist (x 0) (y 0)) (torusDist (x 1) (y 1))
    have h3 : latticeDist y x ≤ 2 * R := by rw [hd]; omega
    exact_mod_cast h3
  -- the energies
  have hC : (a₂ - ρ * a) * (R * (2 * c ^ 2)) ≤ E₁ - E₀ := by
    refine le_sub_of_frequently hE₀ hE₁ (M := 2 ^ (Fintype.card
      ((Fin 2 → ZMod (M + 1)) × Fin 2) + 2 * Fintype.card (PlaneSquare (M + 1)))) (by positivity) ?_
    have hT : Tendsto (fun T : ℕ ↦ (T : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine hT.frequently ((eventually_ge_atTop L₀).mono fun T hT ↦ ?_).frequently
    refine sum_exp_pair_le (A := squareLinks (M + 1)) sgn_holonomy_square linkBoundary_square hxy
      h₀ h₁ (by nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]) (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) hβρ.le) (Real.exp_pos _).le ?_
    have hn : Tendsto (fun m : ℕ ↦ T * (m + 1) + m) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ Nat.le_add_left m _) tendsto_id
    refine hn.frequently ((hL₀ M T (by omega) hT).mono fun m hm h hh k ↦ ?_).frequently
    exact dualSum_le_exp ha₁ ha₂.le hβρ hc hRL hy (fun i j hi hj u ↦
      hm (T * (m + 1) + m + 1) (by ring) i j (by omega) (by omega) u) hh k
  refine le_trans ?_ hC
  have h1 := mul_le_mul_of_nonneg_left hdR (by positivity : 0 ≤ (a₂ - ρ * a) * c ^ 2)
  linarith

/-- Linear confinement on large tori persists if the electric coupling increases in units of the
magnetic one. -/
theorem HasLinearEnergyLimit.mono {a β a' β' : ℝ} (h : HasLinearEnergyLimit a' β') {c : ℝ}
    (hc : 0 < c) (ha' : 0 < a') (haa : a' ≤ c * a) (hβ : β ≤ 0) (hββ : β' ≤ c * β) :
    HasLinearEnergyLimit a β := by
  obtain ⟨σ, hσ, h⟩ := h
  refine ⟨σ / c, by positivity, fun r ↦ ?_⟩
  obtain ⟨L₀, h⟩ := h r
  refine ⟨L₀, fun L _ hL x y hxy hr J₀ J _ _ φ₀ φ ω₀ ω h₀ h₁ E₀ E₁ hE₀ hE₁ ↦ ?_⟩
  obtain ⟨J₀', J', _, _, φ₀', φ', ω₀', ω', h₀', h₁'⟩ := exists_torusEnergies_two 2 L a' β' x y
  have := nonempty_of_isTorusEnergies h₀'
  have := nonempty_of_isTorusPairEnergies hxy h₁'
  obtain ⟨E₀', hE₀'⟩ := exists_isLeast_range ω₀'
  obtain ⟨E₁', hE₁'⟩ := exists_isLeast_range ω'
  have h1 := h L hL hxy hr h₀' h₁' E₀' E₁' hE₀' hE₁'
  have h2 := energy_mono hc hxy ha' haa hβ hββ h₀ h₁ h₀' h₁' hE₀ hE₁ hE₀' hE₁'
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  linarith

/-- A bounded energy persists if the electric coupling decreases in units of the magnetic one. -/
theorem HasBoundedEnergy.mono {a β a' β' : ℝ} (h : HasBoundedEnergy a β) {c : ℝ} (hc : 0 < c)
    (ha' : 0 < a') (haa : a' ≤ c * a) (hβ : β ≤ 0) (hββ : β' ≤ c * β) :
    HasBoundedEnergy a' β' := by
  obtain ⟨C, h⟩ := h
  refine ⟨c * C, fun L _ x y hxy J₀' J' _ _ φ₀' φ' ω₀' ω' h₀' h₁' E₀' E₁' hE₀' hE₁' ↦ ?_⟩
  obtain ⟨J₀, J, _, _, φ₀, φ, ω₀, ω, h₀, h₁⟩ := exists_torusEnergies_two 2 L a β x y
  have := nonempty_of_isTorusEnergies h₀
  have := nonempty_of_isTorusPairEnergies hxy h₁
  obtain ⟨E₀, hE₀⟩ := exists_isLeast_range ω₀
  obtain ⟨E₁, hE₁⟩ := exists_isLeast_range ω
  have h1 := h L hxy h₀ h₁ E₀ E₁ hE₀ hE₁
  have h2 := energy_mono hc hxy ha' haa hβ hββ h₀ h₁ h₀' h₁' hE₀ hE₁ hE₀' hE₁'
  exact h2.trans (mul_le_mul_of_nonneg_left h1 hc.le)

/-- **The quantum phase transition of the `ℤ₂` gauge theory in two dimensions is sharp.** For
`H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β < 0`, with the Gauss law on the tori
`(ℤ/L)²` there is one number `l ∈ (0, ∞)` such that for the lowest energies with and without static
charges at `x ≠ y`

* for `a < l |β|`: `E_{xy} - E₀ ≤ C` for all `L` and all positions of the charges;
* for `a > l |β|` there is `σ > 0` such that `E_{xy} - E₀ ≥ σ |x-y|` for all charges at a distance
  of at most `r` and all `L ≥ L₀(r)`, for every `r`. -/
theorem exists_sharp_zeroTemperature_transition : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (a < l * |β| → HasBoundedEnergy a β) ∧ (l * |β| < a → HasLinearEnergyLimit a β) := by
  obtain ⟨x₀, hx₀, hlin⟩ := exists_hasLinearEnergy 2
  set B : Set ℝ := {s | 0 < s ∧ HasBoundedEnergy s (-1)} with hB
  have hne : (1 / 64 : ℝ) ∈ B := ⟨by norm_num, hasBoundedEnergy_of_le (by norm_num)
    (by norm_num) (by norm_num)⟩
  have hup : ∀ s ∈ B, s ≤ x₀⁻¹ := fun s hs ↦ by
    by_contra! h
    refine hs.2.not_hasLinearEnergy (hlin hs.1 ?_)
    rw [abs_neg, abs_one]
    have h1 := mul_lt_mul_of_pos_left h hx₀
    rw [mul_inv_cancel₀ hx₀.ne'] at h1
    exact h1.le
  have habove : BddAbove B := ⟨x₀⁻¹, hup⟩
  refine ⟨sSup B, lt_of_lt_of_le (by norm_num) (le_csSup habove hne), fun {a β} ha hβ ↦
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hβ0 : 0 < |β| := abs_pos.2 hβ.ne
    rw [← div_lt_iff₀ hβ0] at h
    obtain ⟨s, hs, hsa⟩ := exists_lt_of_lt_csSup ⟨_, hne⟩ h
    refine hs.2.mono (c := |β|) hβ0 ha ?_ (by norm_num) ?_
    · rw [mul_comm]
      exact ((div_lt_iff₀ hβ0).1 hsa).le
    · rw [mul_neg_one, abs_of_neg hβ, neg_neg]
  · have hβ0 : 0 < |β| := abs_pos.2 hβ.ne
    rw [← lt_div_iff₀ hβ0] at h
    -- a coupling between the threshold and `a/|β|` at which the criterion fails
    set l := sSup B with hl
    set q := a / |β| with hq
    have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) (le_csSup habove hne)
    set s := (l + q) / 2 with hs
    have hls : l < s := by rw [hs]; linarith
    have hsq : s < q := by rw [hs]; linarith
    have hs0 : 0 < s := hl0.trans hls
    have hno : ¬ HasFiniteCriterion s (-1) := fun h1 ↦ hls.not_ge
      (le_csSup habove ⟨hs0, h1.hasBoundedEnergy hs0.le (by norm_num)⟩)
    -- `ρ² s < q`
    set ρ := Real.sqrt ((1 + q / s) / 2) with hρ
    have hqs : 1 < q / s := (one_lt_div hs0).2 hsq
    have hρsq : ρ ^ 2 = (1 + q / s) / 2 := Real.sq_sqrt (by linarith)
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ1 : 1 < ρ := by
      by_contra! h1
      nlinarith
    have hρ' : 0 < ρ := by linarith
    have hlt : ρ ^ 2 * s < q := by
      rw [hρsq]
      have h1 : q / s * s = q := div_mul_cancel₀ _ hs0.ne'
      nlinarith
    have h1 := hasLinearEnergyLimit_of_not (a₂ := q / ρ) hs0 (by norm_num : (-1 : ℝ) < 0) hno hρ1
      (by rw [lt_div_iff₀ hρ']; nlinarith)
    have hq0 : 0 < q := hs0.trans hsq
    refine h1.mono (c := (ρ * |β|)⁻¹) (by positivity) (by positivity) ?_ hβ.le ?_
    · rw [hq]
      refine le_of_eq ?_
      field_simp
    · refine le_of_eq ?_
      rw [abs_of_neg hβ]
      have := hβ.ne
      field_simp

end GroupElement

end LGT

end
