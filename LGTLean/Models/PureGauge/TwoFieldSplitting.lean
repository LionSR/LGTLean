/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TwoFieldCut
import LGTLean.Net.SplittingLowerBound

/-!
# On every finite lattice the gap is at least exponentially small in the number of the links

The theory in two fields of a finite group on a finite lattice with `N` links. One electric term
renews one link, so `N` of them join any two configurations.

* `LGT.TwoFieldSplitting.le_pow_apply`: the entries of the `N`-th power of `C - H` are at least
  `N! (a / |G|) ^ N`.
* `LGT.TwoFieldSplitting.hasGap`: **for all couplings `a > 0`, `b, J, h ≥ 0` there is one ground
  state, with a gap of at least `a |G| ^ (-N) e^{- C / a}`**, where
  `C = a |E| + b |P| + J |V| + h |E|`.

At a transition of first order this is a lower bound for the distance of the two lowest levels. On a
torus `N` and `C` are proportional to the volume.
-/

open Finset Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT.TwoFieldSplitting

open GroupElement TwoFieldCut

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
  {plaq : P → Σ x, Λ.Path x x} {a b J h : ℝ}

open scoped Classical in
/-- **An entry of `C - H`** is at least `a / |G|` for every link outside of which the two
configurations agree. -/
theorem le_eventMatrix (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (g g' : E → G) :
    ∑ e, a * (Fintype.card G : ℝ)⁻¹ * (if g' = Function.update g e (g' e) then 1 else 0) ≤
      eventMatrix Λ plaq a b J h g g' := by
  classical
  have h1 := eventMatrix_mulVec (Λ := Λ) (plaq := plaq) (a := a) (b := b) (J := J) (h := h)
    (Pi.single g' 1) g
  rw [mulVec_single_one] at h1
  have h2 : ∀ x : E → G, 0 ≤ (Pi.single g' 1 : (E → G) → ℝ) x := fun x ↦ by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have h3 : ∀ (Q : Prop) [Decidable Q], 0 ≤ if Q then (Pi.single g' 1 : (E → G) → ℝ) g else 0 :=
    fun Q _ ↦ by split_ifs <;> simp [h2]
  refine le_of_le_of_eq ?_ h1.symm
  rw [add_assoc]
  refine le_add_of_le_of_nonneg ?_ (add_nonneg (mul_nonneg hb (sum_nonneg fun p _ ↦ h3 _))
    (add_nonneg (mul_nonneg hJ (sum_nonneg fun v _ ↦ mul_nonneg (by positivity)
      (sum_nonneg fun x _ ↦ h2 _))) (mul_nonneg hh (sum_nonneg fun e _ ↦ h3 _))))
  rw [mul_sum]
  refine sum_le_sum fun e _ ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (single_le_sum (f := fun x ↦ (Pi.single g' 1 : (E → G) → ℝ)
    (Function.update g e x)) (fun x _ ↦ h2 _) (mem_univ (g' e)))
  rw [Pi.single_apply]
  simp only [eq_comm, le_refl]

/-- **The powers of `C - H`**, for two configurations that agree outside of `s`. -/
theorem le_pow_apply (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (n : ℕ) :
    ∀ (s : Finset E), #s = n → ∀ g g' : E → G, (∀ e ∉ s, g e = g' e) →
      n.factorial * (a * (Fintype.card G : ℝ)⁻¹) ^ n ≤ (eventMatrix Λ plaq a b J h ^ n) g g' := by
  classical
  set M := eventMatrix (G := G) Λ plaq a b J h with hM
  have hM0 : ∀ g g', 0 ≤ M g g' := eventMatrix_nonneg ha hb hJ hh
  set q := a * (Fintype.card G : ℝ)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hpow : ∀ k g g', 0 ≤ (M ^ k) g g' := fun k ↦ by
    induction k with
    | zero =>
      intro g g'
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro g g'
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun x _ ↦ mul_nonneg (ih _ _) (hM0 _ _)
  induction n with
  | zero =>
    intro s hs g g' hg
    obtain rfl := card_eq_zero.1 hs
    obtain rfl : g = g' := funext fun e ↦ hg e (notMem_empty e)
    simp
  | succ n ih =>
    intro s hs g g' hg
    set y : E → E → G := fun e ↦ Function.update g' e (g e) with hy
    have h1 : ∀ e ∈ s, n.factorial * q ^ n ≤ (M ^ n) g (y e) := fun e he ↦ by
      refine ih (s.erase e) (by rw [card_erase_of_mem he, hs]; rfl) g (y e) fun e' he' ↦ ?_
      by_cases h2 : e' = e
      · subst h2
        simp [hy]
      · refine Eq.trans ?_ (Function.update_of_ne h2 (g e) g').symm
        exact hg e' fun h3 ↦ he' (mem_erase.2 ⟨h2, h3⟩)
    have h2 : ∀ e, g' = Function.update (y e) e (g' e) := fun e ↦ by simp [hy]
    calc ((n + 1).factorial : ℝ) * q ^ (n + 1) = ∑ _e ∈ s, n.factorial * q ^ n * q := by
          rw [sum_const, hs, Nat.factorial_succ, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ∑ e ∈ s, (M ^ n) g (y e) * q :=
          sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_right (h1 e he) hq0
      _ ≤ ∑ e, (M ^ n) g (y e) * q :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ ↦ mul_nonneg (hpow _ _ _) hq0
      _ ≤ ∑ e, ∑ x, (M ^ n) g x * (q * if g' = Function.update x e (g' e) then 1 else 0) :=
          sum_le_sum fun e _ ↦ by
            refine le_trans (le_of_eq ?_) (single_le_sum (f := fun x ↦ (M ^ n) g x *
              (q * if g' = Function.update x e (g' e) then 1 else 0))
                (fun x _ ↦ mul_nonneg (hpow _ _ _) (mul_nonneg hq0 (by split_ifs <;> norm_num)))
                  (mem_univ (y e)))
            simp only [← h2 e, ite_true, mul_one]
      _ = ∑ x, (M ^ n) g x * ∑ e, q * (if g' = Function.update x e (g' e) then 1 else 0) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ x, (M ^ n) g x * M x g' := sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (le_eventMatrix ha hb hJ hh x g') (hpow _ _ _)
      _ = _ := by rw [pow_succ, Matrix.mul_apply]

/-- The eigenvalue of the positive eigenvector is at most `C`. -/
theorem le_totalCoupling (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l : ℝ}
    {Ω : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω) :
    l ≤ totalCoupling V E P a b J h := by
  classical
  obtain ⟨g, hg⟩ := Finite.exists_max Ω
  have hm : ∀ x : G → ℝ, (∀ i, x i ≤ Ω g) → (Fintype.card G : ℝ)⁻¹ * ∑ i, x i ≤ Ω g :=
    fun x hx ↦ by
      rw [inv_mul_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
      refine (sum_le_sum fun i _ ↦ hx i).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]
  have hi : ∀ (Q : Prop) [Decidable Q], (if Q then Ω g else 0) ≤ Ω g := fun Q _ ↦ by
    split_ifs
    exacts [le_rfl, (hΩ g).le]
  have hs : ∀ {ι : Type _} [Fintype ι] (x : ι → ℝ), (∀ i, x i ≤ Ω g) →
      ∑ i, x i ≤ Fintype.card ι * Ω g := fun x hx ↦ by
    refine (sum_le_sum fun i _ ↦ hx i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h1 : l * Ω g = _ := (congrFun hl g).symm.trans (eventMatrix_mulVec Ω g)
  refine le_of_mul_le_mul_right ?_ (hΩ g)
  rw [h1, totalCoupling]
  have e1 := mul_le_mul_of_nonneg_left (hs (fun e ↦ (Fintype.card G : ℝ)⁻¹ *
    ∑ x, Ω (Function.update g e x)) fun e ↦ hm _ fun x ↦ hg _) ha
  have e2 := mul_le_mul_of_nonneg_left
    (sum_le_sum fun p (_ : p ∈ (univ : Finset P)) ↦ hi ((plaq p).2.holonomy g = 1)) hb
  have e3 := mul_le_mul_of_nonneg_left
    (sum_le_sum fun v (_ : v ∈ (univ : Finset V)) ↦
      hm (fun x ↦ Ω (gaugeAct (Λ := Λ) (Pi.mulSingle v x) g)) fun x ↦ hg _) hJ
  have e4 := mul_le_mul_of_nonneg_left
    (sum_le_sum fun e (_ : e ∈ (univ : Finset E)) ↦ hi (g e = 1)) hh
  simp only [sum_const, card_univ, nsmul_eq_mul] at e2 e3 e4
  linarith

/-- **On every finite lattice there is one ground state with a gap that is at least exponentially
small in the number of the links.** -/
theorem hasGap (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    HasGapTwoField G Λ plaq a b J h (a * ((Fintype.card G : ℝ)⁻¹) ^ Fintype.card E *
      Real.exp (-(totalCoupling V E P a b J h / a))) := by
  classical
  obtain ⟨l, Ω₀, hΩ₀, hl₀⟩ := exists_pos_eigenvector (Λ := Λ) (plaq := plaq) (G := G) ha hb hJ hh
  have hC := le_totalCoupling ha.le hb hJ hh hΩ₀ hl₀
  have hS : 0 < Ω₀ ⬝ᵥ Ω₀ :=
    sum_pos (fun g _ ↦ mul_pos (hΩ₀ g) (hΩ₀ g)) ⟨1, mem_univ _⟩
  set r := (√(Ω₀ ⬝ᵥ Ω₀))⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hS)
  set Ω := r • Ω₀ with hΩd
  have hΩ : ∀ g, 0 < Ω g := fun g ↦ mul_pos hr0 (hΩ₀ g)
  have h1 : Ω ⬝ᵥ Ω = 1 := by
    rw [hΩd, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hr, ← mul_inv,
      Real.mul_self_sqrt hS.le, inv_mul_cancel₀ hS.ne']
  have hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω := by rw [hΩd, mulVec_smul, hl₀, smul_comm]
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  set N := Fintype.card E with hN
  have key : ∀ u : (E → G) → ℝ, Ω ⬝ᵥ u = 0 → u ⬝ᵥ eventMatrix Λ plaq a b J h *ᵥ u ≤
      (l - a * ((Fintype.card G : ℝ)⁻¹) ^ N * Real.exp (-(totalCoupling V E P a b J h / a))) *
        (u ⬝ᵥ u) := fun u hu ↦ by
    refine (PositiveSplitting.form_le isHermitian_eventMatrix (eventMatrix_nonneg ha.le hb hJ hh) hΩ
      h1 hl hu (c := N.factorial * (a * (Fintype.card G : ℝ)⁻¹) ^ N) (n := N) (t := a⁻¹)
      (by positivity) (fun g g' ↦ le_pow_apply ha.le hb hJ hh N univ card_univ g g'
        fun e he ↦ absurd (mem_univ e) he) (inv_pos.2 ha)).trans ?_
    refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ l)
      (sum_nonneg fun g _ ↦ mul_self_nonneg _)
    have h2 : N.factorial * (a * (Fintype.card G : ℝ)⁻¹) ^ N * a⁻¹ ^ N / N.factorial =
        ((Fintype.card G : ℝ)⁻¹) ^ N := by
      have h3 : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
      rw [mul_assoc, ← mul_pow, mul_div_cancel_left₀ _ h3]
      congr 1
      field_simp
    rw [h2, div_inv_eq_mul, mul_comm _ a, ← mul_assoc, inv_mul_eq_div]
    gcongr
  refine ⟨_, _, isLowest_realState ha.le hb hJ hh hΩ hl, fun f hf ↦ ?_⟩
  have hin : ⟪realState Ω, f⟫_ℂ = ∑ g, (Ω g : ℂ) * f g := by
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun g _ ↦ ?_
    simp [realState, mul_comm]
  rw [hin] at hf
  have hre : Ω ⬝ᵥ (fun g ↦ (f g).re) = 0 := by
    have := congrArg Complex.re hf
    simpa [dotProduct, Complex.re_sum] using this
  have him : Ω ⬝ᵥ (fun g ↦ (f g).im) = 0 := by
    have := congrArg Complex.im hf
    simpa [dotProduct, Complex.im_sum] using this
  have h2 := add_le_add (key _ hre) (key _ him)
  have h4 : ‖f‖ ^ 2 = (fun g ↦ (f g).re) ⬝ᵥ (fun g ↦ (f g).re) +
      (fun g ↦ (f g).im) ⬝ᵥ (fun g ↦ (f g).im) := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, dotProduct, ← sum_add_distrib]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [re_inner_twoFieldHamiltonian, sum_add_distrib]
  rw [← mul_add, ← h4] at h2
  simp only [dotProduct] at h2
  linarith

end LGT.TwoFieldSplitting

end
