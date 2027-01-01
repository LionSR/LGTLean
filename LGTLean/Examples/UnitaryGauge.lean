/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupTwoFields
import LGTLean.Examples.MatterEnergyDensity

/-!
# The theory in two fields and the matter variables

For a finite group `G` let `H` be the Hamiltonian in two fields on all wave functions of the links
of the `L × L` torus (`LGT.GroupElement.torusTwoFieldHamiltonian`),

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`,

with `R_v` the mean over the gauge transformations at `v` and `P'_e` the projection on `g_e = 1`.
For a configuration of links `g` and matter variables `φ` the *dressed* links are
`φ_x⁻¹ g_e φ_y` (`LGT.MatterCells.dress`).

* `LGT.MatterCells.op_dress`: on the functions `f (dress U)` the operator
  `Σ_e a P_e + Σ_v J P_v + b #{flat plaquettes} + h #{aligned links}` acts as `C - H` on `f`,
  `C = (2 a + b + J + 2 h) L²`. In it every variable changes alone, also those at the vertices.
* `LGT.MatterCells.lowest_eq`: **the lowest energy of `H` is `C - l`**, with `l` the eigenvalue of
  that operator that has a positive eigenvector, on all functions of the links and matter variables.
  No Gauss law is imposed on them: the positive eigenvector is gauge invariant.

So `H` is the theory with matter variables in the unitary gauge.
-/

open Finset Function
open scoped InnerProductSpace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CircleLaw VariableRates
open LinkPotential (mean)

variable {G : Type*} [Group G] {L : ℕ}

/-! ### Dressed links -/

/-- The configurations of the links. -/
abbrev LinkConf (G : Type*) (L : ℕ) : Type _ := (ZMod L × ZMod L) × Bool → G

/-- **The dressed links** `φ_x⁻¹ g_e φ_y`. -/
def dress (U : Var L → G) : LinkConf G L :=
  gaugeAct (Λ := squareTorus L) (fun v ↦ (U (.inr v))⁻¹) fun e ↦ U (.inl e)

theorem dst_eq (e : (ZMod L × ZMod L) × Bool) : (squareTorus L).dst e = target e := by
  obtain ⟨p, _ | _⟩ := e <;> rfl

theorem dress_apply (U : Var L → G) (e : (ZMod L × ZMod L) × Bool) :
    dress U e = (U (.inr e.1))⁻¹ * U (.inl e) * U (.inr (target e)) := by
  rw [dress, gaugeAct, inv_inv, dst_eq]

theorem aligned_iff (e : (ZMod L × ZMod L) × Bool) (U : Var L → G) :
    Aligned e U ↔ dress U e = 1 := by
  rw [dress_apply, Aligned, mul_assoc, inv_mul_eq_one]
  exact eq_comm

theorem flatAt_iff (p : ZMod L × ZMod L) (U : Var L → G) : FlatAt p U ↔ Flat p (dress U) := by
  rw [FlatAt, Flat, Flat, dress, holonomy_gaugeAct, inv_inv, mul_assoc, inv_mul_eq_one]
  constructor
  · intro h
    rw [h, one_mul]
  · intro h
    exact right_eq_mul.1 h

/-- The configuration with trivial matter variables. -/
def bare (g : LinkConf G L) : Var L → G := Sum.elim g fun _ ↦ 1

theorem dress_bare (g : LinkConf G L) : dress (bare g) = g := by
  funext e
  simp [dress_apply, bare]

/-- A gauge transformation of links and matter variables. -/
def gauge (θ : ZMod L × ZMod L → G) (U : Var L → G) : Var L → G :=
  Sum.elim (fun e ↦ θ e.1 * U (.inl e) * (θ (target e))⁻¹) fun v ↦ θ v * U (.inr v)

theorem dress_gauge (θ : ZMod L × ZMod L → G) (U : Var L → G) : dress (gauge θ U) = dress U := by
  funext e
  simp only [dress_apply, gauge, Sum.elim_inl, Sum.elim_inr]
  group

theorem gauge_bare_dress (θ : ZMod L × ZMod L → G) (U : Var L → G) :
    gauge θ (bare (dress U)) = gauge (fun v ↦ θ v * (U (.inr v))⁻¹) U := by
  funext x
  rcases x with e | v
  · simp only [gauge, bare, Sum.elim_inl, dress_apply]
    group
  · simp [gauge, bare]

section Operator

variable [Fintype G] [DecidableEq G] [NeZero L]

/-- A mean over one variable commutes with bijections of the values. -/
theorem mean_comp {E : Type*} [Fintype E] [DecidableEq E] (σ : E → G ≃ G) (e : E)
    (f : (E → G) → ℝ) (U : E → G) :
    mean e (fun U ↦ f fun x ↦ σ x (U x)) U = mean e f fun x ↦ σ x (U x) := by
  unfold LinkPotential.mean
  congr 1
  refine Fintype.sum_equiv (σ e) _ _ fun g ↦ congrArg f (funext fun x ↦ ?_)
  by_cases h : x = e
  · subst h; simp
  · simp [update_of_ne h]

/-- The bijection of the values of a variable for a gauge transformation. -/
def gaugeEquiv (θ : ZMod L × ZMod L → G) : Var L → G ≃ G :=
  Sum.elim (fun e ↦ (Equiv.mulLeft (θ e.1)).trans (Equiv.mulRight (θ (target e))⁻¹))
    fun v ↦ Equiv.mulLeft (θ v)

omit [Fintype G] [DecidableEq G] [NeZero L] in
theorem gauge_eq (θ : ZMod L × ZMod L → G) (U : Var L → G) :
    gauge θ U = fun x ↦ gaugeEquiv θ x (U x) := by
  funext x
  rcases x with e | v <;> rfl

omit [Fintype G] [DecidableEq G] in
theorem pot_congr {b h : ℝ} {U U' : Var L → G} (H : dress U = dress U') :
    pot b h U = pot b h U' := by
  classical
  unfold pot count
  simp only [flatAt_iff, aligned_iff, H]

/-- **The operator commutes with the gauge transformations.** -/
theorem op_gauge (a b J h : ℝ) (θ : ZMod L × ZMod L → G) (f : (Var L → G) → ℝ) (U : Var L → G) :
    op (rate a J) (pot b h) (fun U ↦ f (gauge θ U)) U =
      op (rate a J) (pot b h) f (gauge θ U) := by
  rw [op, op, pot_congr (dress_gauge θ U)]
  congr 1
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [gauge_eq]
  rw [mean_comp (gaugeEquiv θ) e f U]

open scoped Classical in
/-- The operator `C - H` on the functions of the links with real or complex values. -/
def linkOp {𝕜 : Type*} [Field 𝕜] (a b J h : 𝕜) (f : LinkConf G L → 𝕜) (g : LinkConf G L) : 𝕜 :=
  a * ∑ e, (Fintype.card G : 𝕜)⁻¹ * ∑ x, f (update g e x) +
    b * ∑ p, (if Flat p g then f g else 0) +
    (J * ∑ v, (Fintype.card G : 𝕜)⁻¹ *
        ∑ x, f (gaugeAct (Λ := squareTorus L) (Pi.mulSingle v x) g) +
      h * ∑ e, if g e = 1 then f g else 0)

omit [NeZero L] in
/-- A new value of a link. -/
theorem dress_update_link (U : Var L → G) (e : (ZMod L × ZMod L) × Bool) (x : G) :
    dress (update U (.inl e) x) =
      update (dress U) e ((U (.inr e.1))⁻¹ * x * U (.inr (target e))) := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp [dress_apply]
  · rw [update_of_ne h, dress_apply, dress_apply]
    simp [h]

omit [NeZero L] in
/-- A new value of a matter variable is a gauge transformation of the dressed links. -/
theorem dress_update_vertex (U : Var L → G) (v : ZMod L × ZMod L) (x : G) :
    dress (update U (.inr v) x) =
      gaugeAct (Λ := squareTorus L) (Pi.mulSingle v (x⁻¹ * U (.inr v))) (dress U) := by
  have h1 : (fun e ↦ update U (.inr v) x (.inl e)) = fun e ↦ U (.inl e) := by
    funext e
    simp
  rw [dress, dress, h1, gaugeAct_gaugeAct]
  congr 1
  funext u
  by_cases h : u = v
  · subst h; simp
  · simp [h]

/-- **The operator on functions of the dressed links.** -/
theorem op_dress (a b J h : ℝ) (f : LinkConf G L → ℝ) (U : Var L → G) :
    op (rate a J) (pot b h) (fun U ↦ f (dress U)) U = linkOp a b J h f (dress U) := by
  classical
  have h1 : ∀ e, mean (.inl e) (fun U : Var L → G ↦ f (dress U)) U =
      (Fintype.card G : ℝ)⁻¹ * ∑ x, f (update (dress U) e x) := fun e ↦ by
    unfold LinkPotential.mean
    congr 1
    exact Fintype.sum_equiv ((Equiv.mulLeft (U (.inr e.1))⁻¹).trans
      (Equiv.mulRight (U (.inr (target e))))) _ _ fun x ↦ by
        change f (dress (update U (.inl e) x)) = _
        rw [dress_update_link]
        rfl
  have h2 : ∀ v, mean (.inr v) (fun U : Var L → G ↦ f (dress U)) U = (Fintype.card G : ℝ)⁻¹ *
      ∑ x, f (gaugeAct (Λ := squareTorus L) (Pi.mulSingle v x) (dress U)) := fun v ↦ by
    unfold LinkPotential.mean
    congr 1
    exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight (U (.inr v)))) _ _ fun x ↦ by
      change f (dress (update U (.inr v) x)) = _
      rw [dress_update_vertex]
      rfl
  have h3 : pot b h U = b * (∑ p, if Flat p (dress U) then 1 else 0) +
      h * ∑ e, if dress U e = 1 then 1 else 0 := by
    unfold pot count
    simp only [flatAt_iff, aligned_iff]
  have h4 : ∀ {ι : Type _} [Fintype ι] (P : ι → Prop) [DecidablePred P] (y : ℝ),
      ∑ i, (if P i then y else 0) = (∑ i, if P i then (1 : ℝ) else 0) * y := fun P _ y ↦ by
    rw [sum_mul]
    exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [op, linkOp, Fintype.sum_sum_type]
  simp only [rate, Sum.elim_inl, Sum.elim_inr, h1, h2, ← mul_sum]
  rw [h3, h4 (fun p ↦ Flat p (dress U)) (f (dress U)),
    h4 (fun e ↦ dress U e = 1) (f (dress U))]
  ring

/-- **The Hamiltonian in two fields.** -/
theorem hamiltonian_apply (a b J h : ℝ) (f : EuclideanSpace ℂ (LinkConf G L)) (g : LinkConf G L) :
    torusTwoFieldHamiltonian G L a b J h f g =
      ((2 * a + b + J + 2 * h) * L ^ 2 : ℝ) * f g -
        linkOp (a : ℂ) b J h (fun g ↦ f g) g := by
  classical
  have hE : (Fintype.card ((ZMod L × ZMod L) × Bool) : ℂ) = 2 * L ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast
    ring
  have hV : (Fintype.card (ZMod L × ZMod L) : ℂ) = L ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have h1 : torusTwoFieldHamiltonian G L a b J h f g =
      a * ∑ e, (f g - (Fintype.card G : ℂ)⁻¹ * ∑ x, f (update g e x)) +
        b * ∑ p, (f g - if Flat p g then f g else 0) +
        (J * ∑ v, (f g - (Fintype.card G : ℂ)⁻¹ *
            ∑ x, f (gaugeAct (Λ := squareTorus L) (Pi.mulSingle v x) g)) +
          h * ∑ e, (f g - if g e = 1 then f g else 0)) := by
    simp only [torusTwoFieldHamiltonian, twoFieldHamiltonian, waveHamiltonian,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
      LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum,
      Finset.sum_apply, smul_eq_mul, linkAverage_apply, flatPart_apply, vertexAverage_apply,
      unitPart_apply]
    congr!
  rw [h1, linkOp]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hE, hV]
  push_cast
  ring

theorem linkOp_ofReal (a b J h : ℝ) (F : LinkConf G L → ℝ) (g : LinkConf G L) :
    linkOp (a : ℂ) b J h (fun g ↦ (F g : ℂ)) g = ((linkOp a b J h F g : ℝ) : ℂ) := by
  classical
  have h1 : ∀ (P : Prop) [Decidable P], (if P then (F g : ℂ) else 0) =
      ((if P then F g else 0 : ℝ) : ℂ) := fun P _ ↦ by split_ifs <;> simp
  unfold linkOp
  simp only [h1]
  push_cast
  simp

/-- The operator increases with the absolute values. -/
theorem norm_linkOp_le {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (f : LinkConf G L → ℂ) (g : LinkConf G L) :
    ‖linkOp (a : ℂ) b J h f g‖ ≤ linkOp a b J h (fun g ↦ ‖f g‖) g := by
  classical
  have hq : ‖(Fintype.card G : ℂ)⁻¹‖ = (Fintype.card G : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  have hc : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hx]
  have h1 : ∀ (P : Prop) [Decidable P], ‖if P then f g else 0‖ = if P then ‖f g‖ else 0 :=
    fun P _ ↦ by split_ifs <;> simp
  unfold linkOp
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_mul]
    refine mul_le_mul (hc a ha).le ((norm_sum_le _ _).trans (sum_le_sum fun e _ ↦ ?_))
      (norm_nonneg _) ha
    rw [norm_mul, hq]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  · rw [norm_mul]
    refine mul_le_mul (hc b hb).le ((norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ (h1 _).le))
      (norm_nonneg _) hb
  · rw [norm_mul]
    refine mul_le_mul (hc J hJ).le ((norm_sum_le _ _).trans (sum_le_sum fun v _ ↦ ?_))
      (norm_nonneg _) hJ
    rw [norm_mul, hq]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  · rw [norm_mul]
    refine mul_le_mul (hc h hh).le ((norm_sum_le _ _).trans (sum_le_sum fun e _ ↦ (h1 _).le))
      (norm_nonneg _) hh

/-- **A positive eigenvector on the links**, from the one of the theory with matter variables: its
mean over the gauge transformations. -/
theorem exists_positive {a b J h l : ℝ} {φ : (Var L → G) → ℝ}
    (hφ : IsTop (rate a J) (pot b h) l φ) :
    ∃ F : LinkConf G L → ℝ, (∀ g, 0 < F g) ∧ ∀ g, linkOp a b J h F g = l * F g := by
  classical
  set F : LinkConf G L → ℝ := fun g ↦ ∑ θ, φ (gauge θ (bare g)) with hF
  have hF0 : ∀ g, 0 < F g := fun g ↦ sum_pos (fun θ _ ↦ hφ.pos _) univ_nonempty
  have h1 : ∀ U : Var L → G, F (dress U) = ∑ θ, φ (gauge θ U) := fun U ↦ by
    simp only [hF, gauge_bare_dress]
    exact Fintype.sum_equiv (Equiv.mulRight fun v ↦ (U (.inr v))⁻¹) _ _ fun θ ↦ rfl
  have h2 : ∀ g, linkOp a b J h F g = l * F g := fun g ↦ by
    have h3 := op_dress a b J h F (bare g)
    rw [dress_bare] at h3
    rw [← h3]
    have h4 : (fun U ↦ F (dress U)) = fun U : Var L → G ↦ ∑ θ, φ (gauge θ U) := funext h1
    have h5 : op (rate a J) (pot b h) (fun U : Var L → G ↦ ∑ θ, φ (gauge θ U)) (bare g) =
        ∑ θ, op (rate a J) (pot b h) (fun U ↦ φ (gauge θ U)) (bare g) := by
      simp only [op, LinkPotential.mean, sum_add_distrib, mul_sum]
      congr 1
      exact (sum_congr rfl fun e _ ↦ sum_comm).trans sum_comm
    rw [h4, h5, sum_congr rfl fun θ _ ↦ (op_gauge a b J h θ φ (bare g)).trans (hφ.op_eq _),
      ← mul_sum]
  exact ⟨F, hF0, h2⟩

/-- **The lowest energy of the theory in two fields** is that of the theory with matter variables,
without a Gauss law. -/
theorem lowest_eq {a b J h E₀ l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    {f : EuclideanSpace ℂ (LinkConf G L)} (hf : IsLowest a b J h E₀ f) {φ : (Var L → G) → ℝ}
    (hφ : IsTop (rate a J) (pot b h) l φ) : E₀ = (2 * a + b + J + 2 * h) * L ^ 2 - l := by
  classical
  set C := (2 * a + b + J + 2 * h) * (L : ℝ) ^ 2 with hC
  refine le_antisymm ?_ ?_
  · -- the mean of the positive eigenvector over the gauge transformations
    obtain ⟨F, hF0, h2⟩ := exists_positive hφ
    set f' : EuclideanSpace ℂ (LinkConf G L) := WithLp.toLp 2 fun g ↦ (F g : ℂ) with hf'
    have h3 : torusTwoFieldHamiltonian G L a b J h f' = ((C - l : ℝ) : ℂ) • f' := by
      ext g
      rw [hamiltonian_apply]
      have h4 : linkOp (a : ℂ) b J h (fun g ↦ f' g) g = (l : ℂ) * (F g : ℂ) := by
        rw [← Complex.ofReal_mul, ← h2 g]
        exact linkOp_ofReal a b J h F g
      rw [h4, PiLp.smul_apply, smul_eq_mul]
      change ((C : ℝ) : ℂ) * (F g : ℂ) - _ = _ * (F g : ℂ)
      push_cast
      ring
    have h4 : f' ≠ 0 := fun h0 ↦ by
      have h5 : (F 1 : ℂ) = 0 := by
        have := congrArg (fun f : EuclideanSpace ℂ (LinkConf G L) ↦ f 1) h0
        exact this
      exact (hF0 1).ne' (Complex.ofReal_eq_zero.1 h5)
    have h5 := hf.lowest f'
    have hn : 0 < ‖f'‖ ^ 2 := by positivity
    rw [h3, inner_smul_right, inner_self_eq_norm_sq_to_K] at h5
    have h6 : RCLike.re (((C - l : ℝ) : ℂ) * ((‖f'‖ : ℂ) ^ 2)) = (C - l) * ‖f'‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact Complex.ofReal_re _
    exact le_of_mul_le_mul_right (h5.trans_eq h6) hn
  · -- the absolute value of the lowest state
    have h1 : ∀ g, (C - E₀) * ‖f g‖ ≤ linkOp a b J h (fun g ↦ ‖f g‖) g := fun g ↦ by
      have h2 := hamiltonian_apply a b J h f g
      rw [hf.energy, PiLp.smul_apply, smul_eq_mul] at h2
      have h3 : linkOp (a : ℂ) b J h (fun g ↦ f g) g = ((C - E₀ : ℝ) : ℂ) * f g := by
        push_cast
        linear_combination h2
      calc _ ≤ |C - E₀| * ‖f g‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        _ = ‖linkOp (a : ℂ) b J h (fun g ↦ f g) g‖ := by
            rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ _ := norm_linkOp_le ha hb hJ hh _ g
    have h2 := hφ.ge_of_le_op (μ := C - E₀) (Φ := fun U ↦ ‖f (dress U)‖)
      (fun U ↦ norm_nonneg _) (by
        by_contra! h0
        refine hf.ne_zero ?_
        ext g
        have h3 := h0 (bare g)
        rw [dress_bare] at h3
        exact norm_eq_zero.1 h3) fun U ↦ by
          rw [op_dress a b J h fun g ↦ ‖f g‖]
          exact h1 (dress U)
    linarith

end Operator

end LGT.MatterCells

end
