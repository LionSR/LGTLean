/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupGap
import LGTLean.Models.PureGauge.ChargeComparison

/-!
# An energy bound per charged vertex on the square torus

Consider the projection Hamiltonian with positive electric coupling `a` and
nonnegative magnetic coupling `b`. On a torus of side at least two, each
violation of the Gauss law costs at least

$$
\frac{a}{8}\left(\frac{a}{a + 2|G|b}\right)^3.
$$

The estimate holds as a quadratic form on the whole Hilbert space. In
particular, the energy cost grows at least linearly with the number of
vertices carrying a nontrivial representation, even for a nonabelian group.
This refines the comparison in §1 of `docs/conjectures/toric_code_critical_point.md`
and applies to the zero second field in §2.1 of
`docs/conjectures/large_group_quantum_transition.md`. There is no estimate
here of the cost per unit distance between two charges.
-/

open Finset Function
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

open LinkPotential TorusDensity HistoryCells

/-- A lower bound on the energy per charged vertex for a group of order `q`. -/
def chargeRate (q : ℕ) (a b : ℝ) : ℝ := a / 8 * linkRatio q a (2 * b) ^ 3

theorem chargeRate_pos {q : ℕ} (hq : 0 < q) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 < chargeRate q a b := by
  unfold chargeRate linkRatio
  positivity

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "V" => ZMod L × ZMod L
local notation "Link" => V × Bool
local notation "𝓗" => EuclideanSpace ℂ (Link → G)
local notation "𝕋" => squareTorus L
local notation "P" => squareTorusPlaquettes L
local notation "T" => gaugeAct (Λ := 𝕋)

variable {a b E₀ : ℝ}

/-- **The energy controls the expected number of charged vertices.**
The wave function need not be normalized or an eigenfunction. -/
theorem IsGroundState.chargeForm_le {φ : PureState ℂ G V Link} (h : IsGroundState a b E₀ φ)
    (hL : 2 ≤ L) (ha : 0 < a) (hb : 0 ≤ b) (f : 𝓗) :
    E₀ * ‖f‖ ^ 2 + chargeRate (Fintype.card G) a b * chargeForm 𝕋 f ≤
      a * fluxForm f + b * vortexForm 𝕋 P f := by
  let : Fact (1 < L) := ⟨hL⟩
  have hd (v : V) : #((𝕋).linksAt v) ≤ 4 := by
    have hs : (𝕋).linksAt v = [(v, false), (v, true), rectLeft v, rectDown v].toFinset := by
      ext e
      simp only [Lattice.linksAt, mem_filter, mem_univ, true_and, List.mem_toFinset,
        rectLinks_iff]
    rw [hs, List.toFinset_card_of_nodup (nodup_rectLinks v)]
    exact le_rfl
  obtain ⟨u, hu⟩ := h.isTop ha
  let U := fun z : Link → G ↦ b * flatNumber L z
  have hU (z i y) : U (update z i y) - U z ≤ 2 * b := by
    have h1 := flatNumber_update hL z i y
    unfold U
    rw [← mul_sub, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hb
  have hfix (g : V → G) (z) : u (T g z) = u z := by
    let σ : Equiv.Perm (Link → G) :=
      ⟨T g, T g⁻¹, fun _ ↦ by simp [gaugeAct_gaugeAct, gaugeAct_one],
        fun _ ↦ by simp [gaugeAct_gaugeAct, gaugeAct_one]⟩
    exact congrFun (hu.perm_eq ha σ fun t ↦ funext (op_gaugeAct a b t g)) z
  have h1 := chargeForm_le_inner 𝕋 rect_src_ne_dst hd hu ha (by positivity : 0 ≤ 2 * b)
    hU hfix f (waveHamiltonian 𝕋 P a b f - (E₀ : ℂ) • f) (by
      intro x
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, waveHamiltonian_apply]
      push_cast
      ring)
  have h0 : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [inner_sub_right, inner_smul_right, h0, inner_waveHamiltonian, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re] at h1
  norm_num at h1
  unfold chargeRate
  linarith

/-- **Stability under a charge reward.** If the penalty `J` is at least
`-chargeRate`, even an unrestricted test vector has energy at least `E₀`
times its squared norm. -/
theorem IsGroundState.twoField_energy_ge {φ : PureState ℂ G V Link}
    (h : IsGroundState a b E₀ φ) (hL : 2 ≤ L) (ha : 0 < a) (hb : 0 ≤ b) (J : ℝ) (f : 𝓗) :
    E₀ * ‖f‖ ^ 2 + (chargeRate (Fintype.card G) a b + J) * chargeForm 𝕋 f ≤
      (⟪f, twoFieldHamiltonian 𝕋 P a b J 0 f⟫_ℂ).re := by
  rw [inner_twoFieldHamiltonian, Complex.ofReal_re, zero_mul, add_zero, add_mul, ← add_assoc]
  exact add_le_add_left (h.chargeForm_le hL ha hb f) _

/-- Each vertex at which the state has zero gauge average costs at least
`chargeRate + J`. We make no assumption on the charge elsewhere. -/
theorem IsGroundState.charged_vertices_le {φ : PureState ℂ G V Link}
    (h : IsGroundState a b E₀ φ) (hL : 2 ≤ L) (ha : 0 < a) (hb : 0 ≤ b)
    {J : ℝ} (hJ : 0 ≤ chargeRate (Fintype.card G) a b + J)
    {f : 𝓗} (hf : f ≠ 0) {E : ℝ}
    (he : twoFieldHamiltonian 𝕋 P a b J 0 f = (E : ℂ) • f)
    (s : Finset V) (hs : ∀ v ∈ s, vertexAverage 𝕋 v f = 0) :
    E₀ + (chargeRate (Fintype.card G) a b + J) * #s ≤ E := by
  have hm := h.twoField_energy_ge hL ha hb J f
  have h0 : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [he, inner_smul_right, h0, ← Complex.ofReal_mul, Complex.ofReal_re] at hm
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hf) 2)
  rw [add_mul, mul_assoc]
  exact le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (card_mul_le_chargeForm 𝕋 f s hs) hJ) _) hm

/-- **The Gauss law throughout an energy interval.** An eigenfunction
less than `chargeRate + J` above the physical ground level is invariant
under every gauge transformation, without any charge ansatz. -/
theorem IsGroundState.gauge_fixed_of_lt_chargeRate {φ : PureState ℂ G V Link}
    (h : IsGroundState a b E₀ φ) (hL : 2 ≤ L) (ha : 0 < a) (hb : 0 ≤ b)
    {J : ℝ} (hJ : 0 ≤ chargeRate (Fintype.card G) a b + J)
    {f : 𝓗} {E : ℝ} (he : twoFieldHamiltonian 𝕋 P a b J 0 f = (E : ℂ) • f)
    (hlt : E < E₀ + (chargeRate (Fintype.card G) a b + J)) (k : V → G) (x : Link → G) :
    f (T k x) = f x := by
  refine QuantumDouble.gauge_fixed (Λ := 𝕋) (z := f) (D := univ) ?_ k (by simp) x
  intro v _
  by_contra hv
  have hd := twoFieldHamiltonian_vertex_sub 𝕋 P he v
  have h1 := h.charged_vertices_le hL ha hb hJ (sub_ne_zero.mpr hv) hd {v} (by
    simp [vertexAverage_vertexAverage])
  exact hlt.not_ge (by simpa using h1)

/-- **Twice the interval for the centre.** For an abelian group this is
the full Gauss law. For a general group the argument uses only that a
constant gauge with values in the centre acts trivially. -/
theorem IsGroundState.center_fixed_of_lt_two_chargeRate {φ : PureState ℂ G V Link}
    (h : IsGroundState a b E₀ φ) (hL : 2 ≤ L) (ha : 0 < a) (hb : 0 ≤ b)
    {J : ℝ} (hJ : 0 ≤ chargeRate (Fintype.card G) a b + J)
    {f : 𝓗} {E : ℝ} (he : twoFieldHamiltonian 𝕋 P a b J 0 f = (E : ℂ) • f)
    (hlt : E < E₀ + 2 * (chargeRate (Fintype.card G) a b + J))
    (k : V → G) (hk : ∀ v g, Commute (k v) g) (x : Link → G) :
    f (T k x) = f x := by
  refine center_fixed_of_no_pair 𝕋 f ?_ k hk x
  intro v w hw
  by_contra hv
  let d := vertexAverage 𝕋 v f - f
  have hd := twoFieldHamiltonian_vertex_sub 𝕋 P (twoFieldHamiltonian_vertex_sub 𝕋 P he v) w
  have hs : ∀ z ∈ ({w, v} : Finset V), vertexAverage 𝕋 z (vertexAverage 𝕋 w d - d) = 0 := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · rw [map_sub, vertexAverage_vertexAverage, sub_self]
    obtain rfl := mem_singleton.mp hz
    have hc : vertexAverage 𝕋 z (vertexAverage 𝕋 w d) = vertexAverage 𝕋 w (vertexAverage 𝕋 z d) :=
      LinearMap.congr_fun (QuantumDouble.stars (Λ := 𝕋) (G := G) z w).eq d
    have h0 : vertexAverage 𝕋 z d = 0 := by
      unfold d
      rw [map_sub, vertexAverage_vertexAverage, sub_self]
    rw [map_sub, hc, h0, map_zero, sub_zero]
  have h1 := h.charged_vertices_le hL ha hb hJ (sub_ne_zero.mpr hv) hd {w, v} hs
  exact hlt.not_ge (by simpa [hw, mul_comm _ (2 : ℝ)] using h1)

end LGT.GroupElement

end
