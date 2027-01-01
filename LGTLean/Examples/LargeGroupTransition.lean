/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryPressure
import LGTLean.Examples.LargeGroupCrossover
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function

/-!
# A corner of the ground-state energy at large order of the gauge group

For a finite group `G` with `q` elements, abelian or not, `L ≥ 2`, and on the `L × L` torus

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`,

with the notation of `LGTLean/Examples/LargeGroupCrossover.lean`:

* `LGT.GroupElement.exists_corner_large_group` — **for all finite groups of large order the lowest
  energy per plaquette, as a function of `b`, has a corner at some `b_c` near `2 a`**: its slopes
  are at least `1 - ε` before `b_c` and at most `ε` after it, `ε = C q ^ (-1/1792) ≤ 1/4`. So for
  large `L` nearly all plaquettes are excited in every gauge-invariant ground state for `b < b_c`,
  and nearly none for `b > b_c`.
* `LGT.GroupElement.IsGroundState.isTop` — the lowest energy of the gauge-invariant states is
  `2 a L² + b L² - l`, with `l` the eigenvalue of `a Σ_e P_e + b Σ_p Q_p` that has a positive
  eigenvector. So no other state has a lower energy.
* `LGT.GroupElement.IsGroundState.eq_smul` — on a finite torus the gauge-invariant ground state is
  unique up to a factor.
* `LGT.GroupElement.IsGroundState.energy_le_add` — the number of the excited plaquettes in any
  ground state bounds the energy at all other `b`.

*Proof.* The closed histories in discrete time of `LGTLean/Examples/HistoryPressure.lean` have a
density of flat plaquettes that is nearly zero or nearly one; the iterated limit of short steps and
large `L` gives a jump of the slope of the pressure `2 a + b - e(b)`. The two-sided bound of the
energy of `LGT.GroupElement.exists_groundEnergy_large_group` places it near `2 a`, and concavity
extends the bounds of the slopes to all `b ≥ 0`.

**What is not proved.** The theorem is about the energy per plaquette and the mean number of the
excited plaquettes. It says nothing on gaps, on the number of the low levels or on the string
tension. The ground states of the infinite plane at `b_c` are in
`LGTLean/Examples/LargeGroupPlaneStates.lean`. How large `L` has to be depends on `G`, `a`, `b` and `δ`.
The order `q₀` from which it holds is not computed here; the constant of this proof gives about
`10 ^ 4900`. The electric term is the projection on zero flux, and not the Casimir operator of a
compact group.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.GroupElement

open LinkPotential TorusDensity HistoryCells

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### The lowest energy and the positive eigenvector -/

theorem waveHamiltonian_apply (a b : ℝ)
    (x : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)) (g : (ZMod L × ZMod L) × Bool → G) :
    waveHamiltonian (squareTorus L) (squareTorusPlaquettes L) a b x g =
      ((2 * a * L ^ 2 + b * L ^ 2 : ℝ) : ℂ) * x g -
        a * ∑ e, (Fintype.card G : ℂ)⁻¹ * ∑ h, x (update g e h) -
          ((b * flatNumber L g : ℝ) : ℂ) * x g := by
  classical
  have h1 : ∀ v, flatPart (squareTorus L) (squareTorusPlaquettes L v).2 x g =
      (if Flat v g then 1 else 0 : ℂ) * x g := fun v ↦ by
    rw [flatPart_apply, ite_mul, one_mul, zero_mul]
    by_cases hF : Flat v g
    · rw [ite_eq_left hF, ite_eq_left (show _ = (1 : G) from hF)]
    · rw [ite_eq_right hF, ite_eq_right (show ¬ _ = (1 : G) from hF)]
  have h2 : (Fintype.card ((ZMod L × ZMod L) × Bool) : ℂ) = 2 * L ^ 2 := by
    exact_mod_cast card_squareTorus_links L
  have h3 : (Fintype.card (ZMod L × ZMod L) : ℂ) = L ^ 2 := by
    exact_mod_cast card_plaquettes (L := L)
  have h4 : ((flatNumber L g : ℝ) : ℂ) = ∑ v, (if Flat v g then 1 else 0 : ℂ) := by
    rw [flatNumber, Complex.ofReal_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hF : Flat v g <;> simp [hF]
  simp only [waveHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.sub_apply, linkAverage_apply, h1]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h2, h3, smul_eq_mul, ← sum_mul,
    ← h4]
  push_cast
  ring

/-- The operator commutes with the gauge transformations. -/
theorem op_gaugeAct (a b : ℝ) (f : ((ZMod L × ZMod L) × Bool → G) → ℝ) (k : ZMod L × ZMod L → G)
    (g : (ZMod L × ZMod L) × Bool → G) :
    op a (fun h ↦ b * flatNumber L h) (fun h ↦ f (gaugeAct (Λ := squareTorus L) k h)) g =
      op a (fun h ↦ b * flatNumber L h) f (gaugeAct (Λ := squareTorus L) k g) := by
  have h1 : flatNumber L (gaugeAct (Λ := squareTorus L) k g) = flatNumber L g := by
    refine sum_congr rfl fun p _ ↦ ?_
    have : Flat p (gaugeAct (Λ := squareTorus L) k g) ↔ Flat p g := by
      rw [Flat, Flat, holonomy_gaugeAct, conj_eq_one_iff]
    by_cases hF : Flat p g
    · rw [ite_eq_left hF, ite_eq_left (this.2 hF)]
    · rw [ite_eq_right hF, ite_eq_right fun h ↦ hF (this.1 h)]
  have h2 : ∀ e, mean e (fun h ↦ f (gaugeAct (Λ := squareTorus L) k h)) g =
      mean e f (gaugeAct (Λ := squareTorus L) k g) := fun e ↦ by
    rw [mean, mean]
    congr 1
    refine Fintype.sum_equiv ((Equiv.mulLeft (k ((squareTorus L).src e))).trans
      (Equiv.mulRight (k ((squareTorus L).dst e))⁻¹)) _ _ fun h ↦ ?_
    congr 1
    funext e'
    by_cases he : e' = e
    · subst he
      simp [gaugeAct]
    · simp [gaugeAct, he]
  simp only [op, VariableRates.op, h1, h2]

/-- **The lowest energy of the gauge-invariant states is that of all states**: the constant minus
the eigenvalue with a positive eigenvector. -/
theorem IsGroundState.isTop {a b E₀ : ℝ}
    {φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)} (h : IsGroundState a b E₀ φ)
    (ha : 0 < a) : ∃ ψ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      IsTop a (fun h ↦ b * flatNumber L h) (2 * a * L ^ 2 + b * L ^ 2 - E₀) ψ := by
  classical
  obtain ⟨l, ψ, hψ⟩ := exists_isTop (G := G) ha
    fun h : (ZMod L × ZMod L) × Bool → G ↦ b * flatNumber L h
  suffices hl : l = 2 * a * L ^ 2 + b * L ^ 2 - E₀ from ⟨ψ, hl ▸ hψ⟩
  set U := waveEquiv G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) with hU
  refine le_antisymm ?_ ?_
  · -- the mean of the positive eigenvector over the gauge transformations
    set Φ : ((ZMod L × ZMod L) × Bool → G) → ℝ :=
      fun g ↦ ∑ k, ψ (gaugeAct (Λ := squareTorus L) k g) with hΦ
    have hop : ∀ g, op a (fun h ↦ b * flatNumber L h) Φ g = l * Φ g := fun g ↦ by
      have h1 : op a (fun h ↦ b * flatNumber L h) Φ g = ∑ k, op a (fun h ↦ b * flatNumber L h)
          (fun h ↦ ψ (gaugeAct (Λ := squareTorus L) k h)) g := by
        simp only [op, VariableRates.op, mean, hΦ, sum_add_distrib, mul_sum]
        congr 1
        symm
        rw [sum_comm]
        exact sum_congr rfl fun e _ ↦ sum_comm
      rw [h1, hΦ, mul_sum]
      exact sum_congr rfl fun k _ ↦ by rw [op_gaugeAct]; exact hψ.op_eq _
    set x : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G) := WithLp.toLp 2 fun g ↦ (Φ g : ℂ)
      with hx
    have hxW : x ∈ wavePhysical G L := toLp_mem_wavePhysical fun k g ↦ by
      congr 1
      simp only [hΦ, gaugeAct_gaugeAct]
      exact Fintype.sum_equiv (Equiv.mulRight k) _ _ fun k' ↦ rfl
    have hx0 : U.symm x ≠ 0 := fun h0 ↦ by
      rw [LinearEquiv.map_eq_zero_iff] at h0
      have h1 : (Φ 1 : ℂ) = 0 := congrFun (congrArg WithLp.ofLp h0) 1
      exact (sum_pos (fun k _ ↦ hψ.pos _) univ_nonempty : 0 < Φ 1).ne' (by exact_mod_cast h1)
    have hxE : waveHamiltonian (squareTorus L) (squareTorusPlaquettes L) a b x =
        ((2 * a * L ^ 2 + b * L ^ 2 - l : ℝ) : ℂ) • x := by
      ext g
      rw [waveHamiltonian_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 := hop g
      rw [op, VariableRates.op, ← Finset.mul_sum] at h1
      simp only [mean] at h1
      have h2 := congrArg (fun y : ℝ ↦ (y : ℂ)) h1
      push_cast at h2 ⊢
      simp only [hx]
      linear_combination -h2
    obtain ⟨y, hy, h1⟩ := h.lowest (U.symm x) ((mem_wavePhysical_iff x).1 hxW) hx0
      ((2 * a * L ^ 2 + b * L ^ 2 - l : ℝ) : ℂ) (by
        apply U.injective
        rw [waveEquiv_projectionHamiltonian, ← hU, map_smul, U.apply_symm_apply, hxE])
    have h2 : 2 * a * L ^ 2 + b * L ^ 2 - l = y := by exact_mod_cast hy
    linarith
  · -- the absolute value of the ground state
    set y := U φ with hy
    have hyE : waveHamiltonian (squareTorus L) (squareTorusPlaquettes L) a b y = (E₀ : ℂ) • y := by
      rw [hy, hU, ← waveEquiv_projectionHamiltonian]
      have := h.energy
      rw [torusProjectionHamiltonian] at this
      rw [this, map_smul]
    have hy0 : ∃ g, ‖y g‖ ≠ 0 := by
      by_contra! h0
      refine h.ne_zero (U.map_eq_zero_iff.1 ?_)
      ext g
      exact norm_eq_zero.1 (h0 g)
    refine hψ.ge_of_le_op (Φ := fun g ↦ ‖y g‖) (fun g ↦ norm_nonneg _) hy0 fun g ↦ ?_
    have h1 := congrFun (congrArg WithLp.ofLp hyE) g
    rw [waveHamiltonian_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have h2 : ((2 * a * L ^ 2 + b * L ^ 2 - E₀ - b * flatNumber L g : ℝ) : ℂ) * y g =
        a * ∑ e, (Fintype.card G : ℂ)⁻¹ * ∑ h, y (update g e h) := by
      push_cast at h1 ⊢
      linear_combination h1
    have h3 := congrArg norm h2
    rw [norm_mul, Complex.norm_real, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le] at h3
    have h4 : ‖∑ e, (Fintype.card G : ℂ)⁻¹ * ∑ h, y (update g e h)‖ ≤
        ∑ e, mean e (fun g ↦ ‖y g‖) g := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun e _ ↦ ?_)
      rw [norm_mul, norm_inv, Complex.norm_natCast, mean]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h4 ha.le
    have h6 := mul_le_mul_of_nonneg_right
      (le_abs_self (2 * a * L ^ 2 + b * L ^ 2 - E₀ - b * flatNumber L g)) (norm_nonneg (y g))
    rw [← Real.norm_eq_abs, h3] at h6
    rw [op, VariableRates.op, ← Finset.mul_sum]
    linarith

/-- The energy of a ground state is unique. -/
theorem IsGroundState.energy_unique {a b E₀ E₁ : ℝ}
    {φ φ' : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
    (h : IsGroundState a b E₀ φ) (h' : IsGroundState a b E₁ φ') : E₀ = E₁ := by
  obtain ⟨x, hx, h1⟩ := h.lowest φ' h'.mem h'.ne_zero _ h'.energy
  obtain ⟨y, hy, h2⟩ := h'.lowest φ h.mem h.ne_zero _ h.energy
  have h3 : E₁ = x := by exact_mod_cast hx
  have h4 : E₀ = y := by exact_mod_cast hy
  linarith

/-- The real and imaginary parts of a wave eigenfunction are real eigenfunctions
of the link operator. No Gauss law is needed. -/
theorem waveEigen_re_im {a b E₀ : ℝ}
    {φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
    (h : torusProjectionHamiltonian G L a b φ = (E₀ : ℂ) • φ) :
    let y := waveEquiv G _ _ φ
    let U := fun g ↦ b * flatNumber L (G := G) g
    let l := 2 * a * L ^ 2 + b * L ^ 2 - E₀
    (∀ g, op a U (fun x ↦ (y x).re) g = l * (y g).re) ∧
    (∀ g, op a U (fun x ↦ (y x).im) g = l * (y g).im) := by
  set y := waveEquiv G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) φ with hy
  have h2 : ∀ g, (a : ℂ) * ∑ e, ((Fintype.card G : ℝ)⁻¹ : ℝ) * ∑ h, y (update g e h) +
      ((b * flatNumber L g : ℝ) : ℂ) * y g =
        ((2 * a * L ^ 2 + b * L ^ 2 - E₀ : ℝ) : ℂ) * y g := fun g ↦ by
    have hyE : waveHamiltonian (squareTorus L) (squareTorusPlaquettes L) a b y = (E₀ : ℂ) • y := by
      rw [hy, ← waveEquiv_projectionHamiltonian]
      have := h
      rw [torusProjectionHamiltonian] at this
      rw [this, map_smul]
    have h1 := congrFun (congrArg WithLp.ofLp hyE) g
    rw [waveHamiltonian_apply, PiLp.smul_apply, smul_eq_mul] at h1
    push_cast at h1 ⊢
    linear_combination -h1
  constructor <;> intro g
  · simpa only [Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, op, VariableRates.op,
        ← Finset.mul_sum, mean] using congrArg Complex.re (h2 g)
  · simpa only [Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum, op, VariableRates.op,
        ← Finset.mul_sum, mean] using congrArg Complex.im (h2 g)

/-- The wave function of a ground state is a multiple of the positive eigenvector. -/
theorem IsGroundState.exists_eq_mul {a b E₀ : ℝ}
    {φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)} (h : IsGroundState a b E₀ φ)
    (ha : 0 < a) {ψ : ((ZMod L × ZMod L) × Bool → G) → ℝ}
    (hψ : IsTop a (fun h ↦ b * flatNumber L h) (2 * a * L ^ 2 + b * L ^ 2 - E₀) ψ) :
    ∃ z : ℂ, ∀ g, waveEquiv G _ _ φ g = z * ψ g := by
  obtain ⟨hr, hi⟩ := waveEigen_re_im h.energy
  obtain ⟨c, hc⟩ := hψ.eq_mul ha hr
  obtain ⟨c', hc'⟩ := hψ.eq_mul ha hi
  refine ⟨⟨c, c'⟩, fun g ↦ Complex.ext ?_ ?_⟩
  · rw [Complex.re_mul_ofReal]
    exact hc g
  · rw [Complex.im_mul_ofReal]
    exact hc' g

/-- **On a finite torus the gauge-invariant ground state is unique up to a factor**, for `a > 0`. -/
theorem IsGroundState.eq_smul {a b E₀ E₁ : ℝ}
    {φ φ' : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
    (h : IsGroundState a b E₀ φ) (h' : IsGroundState a b E₁ φ') (ha : 0 < a) :
    ∃ z : ℂ, φ' = z • φ := by
  obtain rfl := h.energy_unique h'
  obtain ⟨ψ, hψ⟩ := h.isTop ha
  obtain ⟨z, hz⟩ := h.exists_eq_mul ha hψ
  obtain ⟨z', hz'⟩ := h'.exists_eq_mul ha hψ
  have hz0 : z ≠ 0 := fun h0 ↦ by
    refine h.ne_zero ((waveEquiv G _ _).map_eq_zero_iff.1 ?_)
    ext g
    rw [hz, h0, zero_mul]
    rfl
  refine ⟨z' / z, (waveEquiv G _ _).injective ?_⟩
  ext g
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, hz, hz', ← mul_assoc, div_mul_cancel₀ _ hz0]

/-- **The energy at another magnetic coupling**, from any ground state: the excited plaquettes are a
slope. -/
theorem IsGroundState.energy_le_add {a b b' E₀ E₁ : ℝ}
    {φ φ' : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
    (h : IsGroundState a b E₀ φ) (h' : IsGroundState a b' E₁ φ') :
    E₁ ≤ E₀ + (b' - b) * excitedPlaquettes φ := by
  obtain ⟨E₂, φ₂, h2, h3⟩ := exists_isGroundState G L a b'
  have h4 := h3 φ h.mem h.ne_zero
  have h5 : E₀ = a * excitedLinks φ + b * excitedPlaquettes φ := by
    exact_mod_cast energy_eq h.ne_zero h.energy
  rw [h'.energy_unique h2]
  linarith

/-! ### A concave function with two slopes -/

section Corner

variable {e : ℝ → ℝ} {a c η Q : ℝ}

theorem slope_left (he : ConcaveOn ℝ (Set.Ici 0) e) {m x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hyz : y < z) (h : m * (z - y) ≤ e z - e y) : m * (y - x) ≤ e y - e x := by
  have h1 := he.slope_anti_adjacent (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (by linarith)) hxy hyz
  have h2 : m ≤ (e z - e y) / (z - y) := (le_div_iff₀ (sub_pos.2 hyz)).2 h
  exact (le_div_iff₀ (sub_pos.2 hxy)).1 (h2.trans h1)

theorem slope_right (he : ConcaveOn ℝ (Set.Ici 0) e) {m x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hyz : y < z) (h : e y - e x ≤ m * (y - x)) : e z - e y ≤ m * (z - y) := by
  have h1 := he.slope_anti_adjacent (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (by linarith)) hxy hyz
  have h2 : (e y - e x) / (y - x) ≤ m := (div_le_iff₀ (sub_pos.2 hxy)).2 h
  exact (div_le_iff₀ (sub_pos.2 hyz)).1 (h1.trans h2)

/-- The place of the corner, from the bounds of the energy. -/
theorem corner_near (ha : 0 < a) (hQ : 16 < Q) (hη : η ≤ 1 / 4) (hc : c ∈ Set.Icc a (4 * a))
    (hlow : ∀ b, 0 ≤ b → min (2 * a) b - √(2 * a * b / Q) ≤ e b)
    (hup : ∀ b, 0 ≤ b → e b ≤ min (2 * a) b)
    (h1 : ∀ x y, a < x → x < y → y < c → (1 - η) * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → y < 4 * a → e y - e x ≤ η * (y - x)) :
    |c - 2 * a| ≤ 4 * a / √Q := by
  have hs : 0 < √Q := Real.sqrt_pos.2 (by linarith)
  have h3 : 2 * a - 2 * a / √Q ≤ e (2 * a) := by
    have h4 := hlow (2 * a) (by linarith)
    rwa [min_self, Real.sqrt_div (mul_self_nonneg _), Real.sqrt_mul_self (by linarith)] at h4
  have h5 : 4 * a / √Q = 2 * (2 * a / √Q) := by ring
  have h6 : 0 < 2 * a / √Q := by positivity
  rw [abs_le]
  constructor
  · by_contra! h7
    have h8 : c < 2 * a := by linarith
    set x := (c + (2 * a - 4 * a / √Q)) / 2 with hx
    have h9 := h2 x (2 * a) (by linarith) (by linarith) (by linarith)
    have h10 := (hup x (by linarith [hc.1])).trans (min_le_right _ _)
    nlinarith
  · by_contra! h7
    set y := (c + (2 * a + 4 * a / √Q)) / 2 with hy
    have h9 := h1 (2 * a) y (by linarith) (by linarith) (by linarith)
    have h10 := (hup y (by linarith)).trans (min_le_left _ _)
    nlinarith

theorem corner_lt (ha : 0 < a) (hQ : 16 < Q) (h : |c - 2 * a| ≤ 4 * a / √Q) :
    a < c ∧ c < 4 * a := by
  have h1 : 4 < √Q := Real.lt_sqrt_of_sq_lt (by linarith)
  have h2 : 4 * a / √Q < a := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have h3 := abs_le.1 h
  constructor <;> linarith [h3.1, h3.2]

/-- The slopes on the whole half-line. -/
theorem corner_slopes (ha : 0 < a) (he : ConcaveOn ℝ (Set.Ici 0) e) (hac : a < c) (hc : c < 4 * a)
    (h1 : ∀ x y, a < x → x < y → y < c → (1 - η) * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → y < 4 * a → e y - e x ≤ η * (y - x)) :
    (∀ x y, 0 ≤ x → x < y → y < c → (1 - η) * (y - x) ≤ e y - e x) ∧
      ∀ x y, c < x → x < y → e y - e x ≤ η * (y - x) := by
  constructor
  · intro x y hx hxy hy
    rcases lt_or_ge a y with h3 | h3
    · exact slope_left he (z := (y + c) / 2) hx hxy (by linarith)
        (h1 _ _ h3 (by linarith) (by linarith))
    · refine slope_left he (z := (a + c) / 2) hx hxy (by linarith) ?_
      exact slope_left he (z := ((a + c) / 2 + c) / 2) (by linarith) (by linarith) (by linarith)
        (h1 _ _ (by linarith) (by linarith) (by linarith))
  · intro x y hx hxy
    rcases lt_or_ge x (4 * a) with h3 | h3
    · exact slope_right he (x := (c + x) / 2) (by linarith) (by linarith) hxy
        (h2 _ _ (by linarith) (by linarith) h3)
    · refine slope_right he (x := (c + 4 * a) / 2) (by linarith) (by linarith) hxy ?_
      exact slope_right he (x := (c + (c + 4 * a) / 2) / 2) (by linarith) (by linarith)
        (by linarith) (h2 _ _ (by linarith) (by linarith) (by linarith))

/-- The two bounds on the slopes extend to the endpoint by continuity. -/
theorem corner_slopes_at (hcont : ContinuousAt e c)
    (h1 : ∀ x y, 0 ≤ x → x < y → y < c → (1 - η) * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → e y - e x ≤ η * (y - x)) :
    (∀ x, 0 ≤ x → x < c → (1 - η) * (c - x) ≤ e c - e x) ∧
      ∀ y, c < y → e y - e c ≤ η * (y - c) := by
  have hcont : Tendsto e (𝓝 c) (𝓝 (e c)) := hcont
  have hid : Tendsto (fun y : ℝ ↦ y) (𝓝 c) (𝓝 c) := tendsto_id
  have h3 : ∀ x, 0 ≤ x → x < c → (1 - η) * (c - x) ≤ e c - e x := fun x hx hxc ↦ by
    refine le_of_tendsto_of_tendsto (b := 𝓝[<] c)
      (((hid.sub_const x).const_mul (1 - η)).mono_left nhdsWithin_le_nhds)
      ((hcont.sub_const (e x)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hxc] with y hy
    exact h1 x y hx hy.1 hy.2
  have h4 : ∀ y, c < y → e y - e c ≤ η * (y - c) := fun y hy ↦ by
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] c)
      ((hcont.const_sub (e y)).mono_left nhdsWithin_le_nhds)
      (((hid.const_sub y).const_mul η).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with x hx
    exact h2 x y hx.1 hx.2
  exact ⟨h3, h4⟩

/-- A function with these slopes is not differentiable at the corner. -/
theorem corner_not_differentiableAt (hc : 0 < c) (hη : η ≤ 1 / 4)
    (h1 : ∀ x y, 0 ≤ x → x < y → y < c → (1 - η) * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → e y - e x ≤ η * (y - x)) : ¬ DifferentiableAt ℝ e c := by
  intro hd
  obtain ⟨h3, h4⟩ := corner_slopes_at hd.continuousAt h1 h2
  have h5 := hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
  have h6 : 1 - η ≤ deriv e c := by
    refine ge_of_tendsto (h5.mono_left (nhdsWithin_mono c
      (show Set.Iio c ⊆ {c}ᶜ from fun _ hx ↦ (Set.mem_Iio.1 hx).ne))) ?_
    filter_upwards [Ioo_mem_nhdsLT hc] with x hx
    rw [slope_comm, slope_def_field, le_div_iff₀ (sub_pos.2 hx.2)]
    exact h3 x hx.1.le hx.2
  have h7 : deriv e c ≤ η := by
    refine le_of_tendsto (h5.mono_left (nhdsWithin_mono c
      (show Set.Ioi c ⊆ {c}ᶜ from fun _ hx ↦ (Set.mem_Ioi.1 hx).ne'))) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hy)]
    exact h4 y hy
  linarith

end Corner

/-! ### The numbers for a group of large order -/

/-- The conditions of `LGT.HistoryCells.exists_jump_eigenvalue` hold for a large order `q`, with
`η = C q ^ (-1/1792)`. -/
theorem exists_large : ∃ (C : ℝ) (q₀ : ℕ), 0 < C ∧ 16 < q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
    C * (q : ℝ) ^ (-(1 / 1792) : ℝ) ≤ 1 / 4 ∧ ∃ t u : ℝ, 1 < t ∧ t ^ 224 = q ∧
      4928 * Real.log (t ^ 4) ≤ t ^ 4 ∧ 0 ≤ u ∧ 32 * Real.exp 1 * u ≤ 1 ∧ 24 / t ≤ u ^ 4 ∧
        4 * (768 * Real.exp 1 + 2) * u ≤ (C * (q : ℝ) ^ (-(1 / 1792) : ℝ)) ^ 2 := by
  set D : ℝ := 24 ^ (1 / 4 : ℝ) with hD
  have hD0 : 0 < D := by positivity
  have hD4 : D ^ 4 = 24 := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  set C := √(4 * (768 * Real.exp 1 + 2) * D) with hC
  have hC0 : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hC2 : C ^ 2 = 4 * (768 * Real.exp 1 + 2) * D := Real.sq_sqrt (by positivity)
  have hcast : Tendsto (fun q : ℕ ↦ (q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := ((tendsto_rpow_neg_atTop (y := 1 / 1792) (by norm_num)).comp hcast).const_mul C
  have h2 := ((tendsto_rpow_neg_atTop (y := 1 / 896) (by norm_num)).comp hcast).const_mul
    (32 * Real.exp 1 * D)
  rw [mul_zero] at h1 h2
  have h3 : Tendsto (fun q : ℕ ↦ ((q : ℝ) ^ (1 / 224 : ℝ)) ^ 4) atTop atTop :=
    (tendsto_pow_atTop four_ne_zero).comp ((tendsto_rpow_atTop (by norm_num)).comp hcast)
  have h4 := h3.eventually (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 4928 by norm_num))
  obtain ⟨q₀, h5⟩ := eventually_atTop.1 ((h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by
    norm_num))).and ((h2.eventually (gt_mem_nhds one_pos)).and h4))
  refine ⟨C, max q₀ 17, hC0, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun q hq ↦ ?_⟩
  obtain ⟨h6, h7, h8⟩ := h5 q ((le_max_left _ _).trans hq)
  have hq17 : 17 ≤ q := (le_max_right _ _).trans hq
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hpow : ∀ (x : ℝ) (n : ℕ), ((q : ℝ) ^ x) ^ n = (q : ℝ) ^ (x * n) := fun x n ↦ by
    rw [Real.rpow_mul hq0, Real.rpow_natCast]
  refine ⟨h6.le, (q : ℝ) ^ (1 / 224 : ℝ), D * (q : ℝ) ^ (-(1 / 896) : ℝ),
    Real.one_lt_rpow hq1 (by norm_num), ?_, ?_, by positivity, ?_, le_of_eq ?_, le_of_eq ?_⟩
  · rw [hpow]
    norm_num
  · have h9 : (0 : ℝ) ≤ ((q : ℝ) ^ (1 / 224 : ℝ)) ^ 4 := by positivity
    simp only [id, Real.norm_eq_abs, abs_of_nonneg h9] at h8
    linarith [le_abs_self (Real.log (((q : ℝ) ^ (1 / 224 : ℝ)) ^ 4))]
  · simp only [comp_apply] at h7
    linarith
  · rw [mul_pow, hD4, hpow, div_eq_mul_inv, ← Real.rpow_neg hq0]
    norm_num
  · rw [mul_pow, hC2, hpow, show (-(1 / 1792) : ℝ) * (2 : ℕ) = -(1 / 896) by norm_num]
    ring

/-! ### The corner -/

/-- Choose the ground energies simultaneously in the coupling and the side length. -/
theorem exists_groundEnergies (G : Type*) [Group G] [Fintype G] [DecidableEq G] (a : ℝ) :
    ∃ E : ℝ → ℕ → ℝ, ∀ b, ∀ (L : ℕ) [NeZero L], ∃ φ,
      IsGroundState (G := G) (L := L) a b (E b L) φ := by
  have h0 : ∀ (b : ℝ) (L : ℕ), ∃ E, ∀ [NeZero L], ∃ φ, IsGroundState (G := G) (L := L) a b E φ :=
    fun b L ↦ by
      by_cases hL : L = 0
      · exact ⟨0, fun {h} ↦ absurd hL h.out⟩
      · have : NeZero L := ⟨hL⟩
        obtain ⟨E, φ, h, -⟩ := exists_isGroundState G L a b
        exact ⟨E, ⟨φ, h⟩⟩
  choose E hE using h0
  exact ⟨E, hE⟩

/-- **The energy per plaquette has a corner as a function of the coupling**, for every finite gauge
group of large order `q`, abelian or not, in two space dimensions.

Let `H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)` on the `L × L` torus. There are `C` and `q₀`, which do
not depend on the group, such that with `ε = C q ^ (-1/1792) ≤ 1/4` the following holds for all `G`
with `q ≥ q₀` elements and all `a > 0`. The lowest energy `E₀(L)` of the gauge-invariant states has
a limit `E₀(L) / L² → e(b)` for all `b ≥ 0`, `e` is concave, and there is a coupling `b_c` with
`|b_c - 2 a| ≤ 4 a / √q` such that

* all slopes of `e` before `b_c` are at least `1 - ε`, and all slopes after `b_c` at most `ε`. So
  the slope at `b_c` from the left is at least `3/4` and that from the right at most `1/4`, and `e`
  is not differentiable at `b_c`;
* for `b < b_c` and `δ > 0`, if `L` is large, **every** gauge-invariant ground state has at least
  `L² (1 - ε - δ)` excited plaquettes in the mean, and for `b > b_c` every one at most `L² (ε + δ)`.

This is a first-order transition in this sense only: the energy per plaquette has a corner as a
function of the coupling. The theorem says nothing on gaps, on the number of the ground states, or
on the string tension, and no value of `q₀` is given. -/
theorem exists_corner_large_group : ∃ (C : ℝ) (q₀ : ℕ), 0 < C ∧
    (∀ q : ℕ, q₀ ≤ q → C * (q : ℝ) ^ (-(1 / 1792) : ℝ) ≤ 1 / 4) ∧
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ ε : ℝ, ε = C * (Fintype.card G : ℝ) ^ (-(1 / 1792) : ℝ) → ∀ a : ℝ, 0 < a → ∃ e : ℝ → ℝ,
      (∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ φ, IsGroundState (G := G) (L := L) a b (E₀ L) φ) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) ∧
      ConcaveOn ℝ (Set.Ici 0) e ∧
      ∃ b_c : ℝ, a < b_c ∧ |b_c - 2 * a| ≤ 4 * a / √(Fintype.card G) ∧
        (∀ x y, 0 ≤ x → x < y → y < b_c → (1 - ε) * (y - x) ≤ e y - e x) ∧
        (∀ x y, b_c < x → x < y → e y - e x ≤ ε * (y - x)) ∧
        ¬ DifferentiableAt ℝ e b_c ∧
        (∀ b δ : ℝ, 0 ≤ b → b < b_c → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (E₀ : ℝ) φ,
          IsGroundState (G := G) (L := L) a b E₀ φ →
            (L : ℝ) ^ 2 * (1 - ε - δ) ≤ excitedPlaquettes φ) ∧
        ∀ b δ : ℝ, b_c < b → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (E₀ : ℝ) φ,
          IsGroundState (G := G) (L := L) a b E₀ φ →
            excitedPlaquettes φ ≤ (L : ℝ) ^ 2 * (ε + δ) := by
  obtain ⟨C, q₀, hC0, hq₀, hlarge⟩ := exists_large
  refine ⟨C, q₀, hC0, fun q hq ↦ (hlarge q hq).1, fun G _ _ _ hG ε hε a ha ↦ ?_⟩
  obtain ⟨hε4, t, u, ht, hq, hlog, hu0, hu, htu, huη⟩ := hlarge _ hG
  rw [← hε] at hε4 huη
  have hQ : (16 : ℝ) < Fintype.card G := by exact_mod_cast hq₀.trans_le hG
  have hε0 : 0 < ε := by
    rw [hε]
    exact mul_pos hC0 (Real.rpow_pos_of_pos (by linarith) _)
  -- the energies
  obtain ⟨E, hE⟩ := exists_groundEnergies G a
  have hl : ∀ b, ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      IsTop a (fun h ↦ b * flatNumber L h) (2 * a * L ^ 2 + b * L ^ 2 - E b L) φ := fun b L _ ↦ by
    obtain ⟨φ, h⟩ := hE b L
    exact h.isTop ha
  have h1 : ∀ b, ∃ g, 0 ≤ b → Tendsto (fun L : ℕ ↦
      (2 * a * L ^ 2 + b * L ^ 2 - E b L) / (L : ℝ) ^ 2) atTop (𝓝 g) := fun b ↦ by
    by_cases hb : 0 ≤ b
    · obtain ⟨g, hg⟩ := TorusDensity.exists_tendsto (G := G) ha hb
      exact ⟨g, fun _ ↦ hg _ (hl b)⟩
    · exact ⟨0, fun h ↦ absurd h hb⟩
  choose g hg using h1
  set e : ℝ → ℝ := fun b ↦ 2 * a + b - g b with he
  have hElim : ∀ b, 0 ≤ b → Tendsto (fun L : ℕ ↦ E b L / (L : ℝ) ^ 2) atTop (𝓝 (e b)) :=
    fun b hb ↦ by
      refine ((hg b hb).const_sub (2 * a + b)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL
      have : (0 : ℝ) < L := Nat.cast_pos.2 hL
      field_simp
      ring
  -- concavity
  have hconc : ConcaveOn ℝ (Set.Ici 0) e := by
    refine ⟨convex_Ici 0, fun x hx y hy s s' hs hs' hss ↦ ?_⟩
    rw [Set.mem_Ici] at hx hy
    simp only [smul_eq_mul]
    refine le_of_tendsto_of_tendsto (((hElim x hx).const_mul s).add ((hElim y hy).const_mul s'))
      (hElim (s * x + s' * y) (by positivity)) ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have : NeZero L := ⟨by omega⟩
    have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    obtain ⟨φ, hφ⟩ := hE (s * x + s' * y) L
    obtain ⟨φ₁, hφ₁⟩ := hE x L
    obtain ⟨φ₂, hφ₂⟩ := hE y L
    have h2 := mul_le_mul_of_nonneg_left (hφ.energy_le_add hφ₁) hs
    have h3 := mul_le_mul_of_nonneg_left (hφ.energy_le_add hφ₂) hs'
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ((add_le_add h2 h3).trans (le_of_eq ?_)) hL2.le
    have h4 : s' = 1 - s := by linarith
    rw [h4]
    ring
  -- the bounds of the energy
  have hbounds : ∀ b, 0 ≤ b → min (2 * a) b - √(2 * a * b / Fintype.card G) ≤ e b ∧
      e b ≤ min (2 * a) b := fun b hb ↦ by
    have h2 : ∀ᶠ L : ℕ in atTop, min (2 * a) b - √(2 * a * b / Fintype.card G) ≤
        E b L / (L : ℝ) ^ 2 ∧ E b L / (L : ℝ) ^ 2 ≤ min (2 * a) b := by
      filter_upwards [eventually_ge_atTop 2] with L hL
      have : NeZero L := ⟨by omega⟩
      have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
      obtain ⟨⟨E₁, φ₁, h3, h4, h5⟩, -⟩ := exists_groundEnergy_large_group (G := G) hL ha.le hb
      obtain ⟨φ, hφ⟩ := hE b L
      rw [hφ.energy_unique h3, le_div_iff₀ hL2, div_le_iff₀ hL2]
      constructor <;> linarith
    exact ⟨ge_of_tendsto (hElim b hb) (h2.mono fun _ h ↦ h.1),
      le_of_tendsto (hElim b hb) (h2.mono fun _ h ↦ h.2)⟩
  -- the jump
  obtain ⟨c, hc, hj1, hj2⟩ := exists_jump_eigenvalue (G := G) ht hq hlog hu0 hu htu hε0
    (by linarith) huη ha (g := g) hl fun b hb ↦ hg b (ha.le.trans hb.1.le)
  have hs1 : ∀ x y, a < x → x < y → y < c → (1 - ε) * (y - x) ≤ e y - e x :=
      fun x y hx hxy hy ↦ by
    have := hj1 x y hx hxy hy
    simp only [he]
    linarith
  have hs2 : ∀ x y, c < x → x < y → y < 4 * a → e y - e x ≤ ε * (y - x) := fun x y hx hxy hy ↦ by
    have := hj2 x y hx hxy hy
    simp only [he]
    linarith
  have hnear := corner_near ha hQ hε4 hc (fun b hb ↦ (hbounds b hb).1)
    (fun b hb ↦ (hbounds b hb).2) hs1 hs2
  obtain ⟨hac, hc4⟩ := corner_lt ha hQ hnear
  obtain ⟨hS1, hS2⟩ := corner_slopes ha hconc hac hc4 hs1 hs2
  -- the difference of two energies
  have hdiff : ∀ x y, 0 ≤ x → 0 ≤ y → Tendsto (fun L : ℕ ↦ (E y L - E x L) / (L : ℝ) ^ 2) atTop
      (𝓝 (e y - e x)) := fun x y hx hy ↦ by
    simpa only [sub_div] using (hElim y hy).sub (hElim x hx)
  refine ⟨e, fun b hb E₀ hE₀ ↦ ?_, hconc, c, hac, hnear, hS1, hS2,
    corner_not_differentiableAt (ha.trans hac) hε4 hS1 hS2, fun b δ hb hbc hδ ↦ ?_,
    fun b δ hbc hδ ↦ ?_⟩
  · refine (hElim b hb).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with L hL
    have : NeZero L := ⟨by omega⟩
    obtain ⟨φ, hφ⟩ := hE b L
    obtain ⟨φ', hφ'⟩ := hE₀ L hL
    rw [hφ.energy_unique hφ']
  · set y := (b + c) / 2 with hy
    have hby : 0 < y - b := by linarith
    have h2 := hS1 b y hb (by linarith) (by linarith)
    filter_upwards [(hdiff b y hb (by linarith)).eventually (lt_mem_nhds
      (show (1 - ε - δ) * (y - b) < e y - e b by linarith only [h2, mul_pos hδ hby])), eventually_ge_atTop 1]
      with L h3 hL _ E₀ φ hφ
    have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    obtain ⟨φ₁, h4⟩ := hE y L
    obtain ⟨φ₂, h5⟩ := hE b L
    have h6 := hφ.energy_le_add h4
    rw [hφ.energy_unique h5] at h6
    rw [lt_div_iff₀ hL2] at h3
    refine le_of_mul_le_mul_right ?_ hby
    linarith
  · set y := (b + c) / 2 with hy
    have hyb : 0 < b - y := by linarith
    have h2 := hS2 y b (by linarith) (by linarith)
    filter_upwards [(hdiff y b (by linarith) (by linarith)).eventually (gt_mem_nhds
      (show e b - e y < (ε + δ) * (b - y) by linarith only [h2, mul_pos hδ hyb])), eventually_ge_atTop 1]
      with L h3 hL _ E₀ φ hφ
    have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    obtain ⟨φ₁, h4⟩ := hE y L
    obtain ⟨φ₂, h5⟩ := hE b L
    have h6 := hφ.energy_le_add h4
    rw [hφ.energy_unique h5] at h6
    rw [div_lt_iff₀ hL2] at h3
    refine le_of_mul_le_mul_right ?_ hyb
    linarith

end LGT.GroupElement

end
