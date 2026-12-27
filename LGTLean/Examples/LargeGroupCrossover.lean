/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Models.PureGauge.ProjectionHamiltonian

/-!
# Gauge theories with a finite group of large order in two dimensions

Let `G` be a finite group with `q` elements, abelian or not, `L ≥ 2`, and on the `L × L` torus

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b ≥ 0`,

`P_e` the projection of a link on zero flux, `Q_p` the projection on trivial holonomy
(`LGT.GroupElement.projectionHamiltonian`).

* `LGT.GroupElement.exists_groundEnergy_large_group` — **the lowest energy `E₀` of the
  gauge-invariant states satisfies**

  `L² (min (2a) b - √(2ab/q)) ≤ E₀ ≤ L² min (2a) b`,

  and the lower bound holds for every eigenvector, gauge invariant or not.
* `LGT.GroupElement.excited_of_lt`, `LGT.GroupElement.excited_of_gt` — **a crossover that is sharp
  for large `q`**: in every gauge-invariant ground state, uniformly in `L`,
  - for `2a < b` the mean number of the excited links per plaquette is at least
    `2 - 2b/(√q (b - 2a))`, and that of the excited plaquettes at most `2a/(√q (b - 2a))`;
  - for `2a > b` the first is at most `2b/(√q (2a - b))`, and the second at least
    `1 - 2a/(√q (2a - b))`.

*Proof.* Each link is in two plaquettes, so `H` is a sum over the plaquettes of
`2a + b - (b Q_p + (a/2) Σ_{e ∈ p} P_e)`, and the projections in the bracket are nearly orthogonal
(`LGT.sum_projection_le`). The state with zero flux and the state with trivial holonomy everywhere
give the upper bound. For the crossover the lower bound at other couplings is applied to the ground
state.

**Scope.** This is not a phase transition: at one finite `q` these bounds allow the number of the
excited links to change continuously in a window of the width of the order `b/√q` about `a = b/2`.
That the slope of the energy jumps for all large `q` is
`LGT.GroupElement.exists_corner_large_group` in `LGTLean/Examples/LargeGroupTransition.lean`.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- The plaquettes of the square torus. -/
abbrev torusPlaquettes (L : ℕ) (v : ZMod L × ZMod L) :
    Σ x : ZMod L × ZMod L, (squareTorus L).Path x x := ⟨v, squarePlaquette v⟩

local notation "𝓗" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)

/-- The four links of a plaquette. -/
def sideSet (v : ZMod L × ZMod L) : Finset ((ZMod L × ZMod L) × Bool) :=
  {(v, false), ((v.1 + 1, v.2), true), ((v.1, v.2 + 1), false), (v, true)}

theorem sum_sideSet (hL : 2 ≤ L) (v : ZMod L × ZMod L) (N : (ZMod L × ZMod L) × Bool → ℝ) :
    ∑ e ∈ sideSet v, N e = N (v, false) + (N ((v.1 + 1, v.2), true) +
      (N ((v.1, v.2 + 1), false) + N (v, true))) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h1 : (v.1 + 1, v.2) ≠ v := fun h ↦ one_ne_zero (add_eq_left.1 (congrArg Prod.fst h))
  have h2 : (v.1, v.2 + 1) ≠ v := fun h ↦ one_ne_zero (add_eq_left.1 (congrArg Prod.snd h))
  rw [sideSet, sum_insert, sum_insert, sum_insert, sum_singleton]
  · simp
  · simp [h1]
  · simp [h2.symm]

theorem card_sideSet (hL : 2 ≤ L) (v : ZMod L × ZMod L) : (#(sideSet v) : ℝ) = 4 := by
  have h1 := sum_sideSet hL v fun _ ↦ 1
  rw [sum_const, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  norm_num

/-- Every link is in two plaquettes. -/
theorem sum_sum_sideSet (hL : 2 ≤ L) (N : (ZMod L × ZMod L) × Bool → ℝ) :
    ∑ v, ∑ e ∈ sideSet v, N e = 2 * ∑ e, N e := by
  have h1 : ∑ v : ZMod L × ZMod L, N ((v.1 + 1, v.2), true) = ∑ v, N (v, true) :=
    Equiv.sum_comp ((Equiv.addRight (1 : ZMod L)).prodCongr (Equiv.refl (ZMod L)))
      fun v ↦ N (v, true)
  have h2 : ∑ v : ZMod L × ZMod L, N ((v.1, v.2 + 1), false) = ∑ v, N (v, false) :=
    Equiv.sum_comp ((Equiv.refl (ZMod L)).prodCongr (Equiv.addRight (1 : ZMod L)))
      fun v ↦ N (v, false)
  have h3 : ∑ e, N e = ∑ v, N (v, true) + ∑ v, N (v, false) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sum_add_distrib]
  simp only [sum_sideSet hL, sum_add_distrib, h1, h2, h3]
  ring

/-- **One value of a link makes the holonomy trivial**, given the others. -/
theorem holonomy_update_unique (hL : 2 ≤ L) (v : ZMod L × ZMod L)
    {e : (ZMod L × ZMod L) × Bool} (he : e ∈ sideSet v) (g : (ZMod L × ZMod L) × Bool → G)
    (h h' : G) (h1 : (squarePlaquette v).holonomy (Function.update g e h) = 1)
    (h2 : (squarePlaquette v).holonomy (Function.update g e h') = 1) : h = h' := by
  have : Fact (1 < L) := ⟨hL⟩
  have hv1 : (v.1 + 1, v.2) ≠ v := fun h ↦ one_ne_zero (add_eq_left.1 (congrArg Prod.fst h))
  have hv2 : (v.1, v.2 + 1) ≠ v := fun h ↦ one_ne_zero (add_eq_left.1 (congrArg Prod.snd h))
  have h3 := h1.trans h2.symm
  rw [holonomy_squarePlaquette, holonomy_squarePlaquette] at h3
  simp only [sideSet, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [Function.update_apply, hv1, hv2] using h3
  · simpa [Function.update_apply, hv1.symm, hv2] using h3
  · simpa [Function.update_apply, hv1, hv2.symm] using h3
  · simpa [Function.update_apply, hv1, hv2] using h3

theorem card_plaquettes : (Fintype.card (ZMod L × ZMod L) : ℝ) = L ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring

theorem card_links : (Fintype.card ((ZMod L × ZMod L) × Bool) : ℝ) = 2 * L ^ 2 := by
  rw [Fintype.card_prod, Nat.cast_mul, card_plaquettes, Fintype.card_bool]
  push_cast
  ring

/-- The bound at one plaquette, for a set `s` of links each of which determines the holonomy. -/
theorem plaquette_le {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    [DecidableEq E]
    (Λ : Lattice V E) {x : V} (ℓ : Λ.Path x x) (s : Finset E)
    (hs : ∀ e ∈ s, ∀ (g : E → G) (h h' : G), ℓ.holonomy (Function.update g e h) = 1 →
      ℓ.holonomy (Function.update g e h') = 1 → h = h')
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (f : EuclideanSpace ℂ (E → G)) :
    b * ‖flatPart Λ ℓ f‖ ^ 2 + c * ∑ e ∈ s, ‖linkAverage e f‖ ^ 2 ≤
      (max b (c * #s) + √(b * c * #s / Fintype.card G)) * ‖f‖ ^ 2 := by
  have hP : ∀ e ∈ s, (linkAverage (G := G) e).IsSymmetric := fun e _ ↦ isSymmetric_linkAverage e
  have hP2 : ∀ e ∈ s, ∀ x, linkAverage (G := G) e (linkAverage e x) = linkAverage e x :=
    fun e _ x ↦ linkAverage_linkAverage e x
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hPQ : ∀ e ∈ s, ∀ x, ‖linkAverage e (flatPart Λ ℓ x)‖ ^ 2 ≤ ‖x‖ ^ 2 / Fintype.card G :=
    fun e he x ↦ norm_sq_linkAverage_flatPart_le Λ ℓ e (hs e he) x
  exact sum_projection_le (isSymmetric_flatPart Λ ℓ) (flatPart_flatPart Λ ℓ) hP hP2 hb hc hq hPQ f

/-- **The lower bound of the quadratic form.** -/
theorem le_form (hL : 2 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : 𝓗) :
    L ^ 2 * (min (2 * a) b - √(2 * a * b / Fintype.card G)) * ‖f‖ ^ 2 ≤
      a * fluxForm f + b * vortexForm (squareTorus L) (torusPlaquettes L) f := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ v : ZMod L × ZMod L,
      b * ‖flatPart (squareTorus L) (squarePlaquette v) f‖ ^ 2 +
        a / 2 * ∑ e ∈ sideSet v, ‖linkAverage e f‖ ^ 2 ≤
          (max b (2 * a) + √(2 * a * b / q)) * ‖f‖ ^ 2 := fun v ↦ by
    have h2 := plaquette_le (squareTorus L) (squarePlaquette v) (sideSet v)
      (fun e he ↦ holonomy_update_unique hL v he) hb (div_nonneg ha zero_le_two) f
    rw [card_sideSet hL] at h2
    rwa [show a / 2 * 4 = 2 * a by ring, show b * (a / 2) * 4 = 2 * a * b by ring] at h2
  have h2 := sum_le_sum fun v (_ : v ∈ (univ : Finset (ZMod L × ZMod L))) ↦ h1 v
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sum_sideSet hL, sum_const, card_univ,
    nsmul_eq_mul, card_plaquettes] at h2
  have h3 : fluxForm f = 2 * L ^ 2 * ‖f‖ ^ 2 - ∑ e, ‖linkAverage e f‖ ^ 2 := by
    rw [fluxForm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_links]
  have h4 : vortexForm (squareTorus L) (torusPlaquettes L) f = L ^ 2 * ‖f‖ ^ 2 -
      ∑ v, ‖flatPart (squareTorus L) (squarePlaquette v) f‖ ^ 2 := by
    rw [vortexForm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card_plaquettes]
  have h5 : min (2 * a) b = 2 * a + b - max b (2 * a) := by
    rw [max_comm, eq_sub_iff_add_eq, min_add_max]
  rw [h3, h4, h5]
  linarith

/-! ### The ground state -/

/-- The gauge-invariant states. -/
def torusPhysical (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] :
    Submodule ℂ (PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :=
  (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (squareTorus L)).physical

/-- **The Hamiltonian on the torus**, `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`. -/
abbrev torusProjectionHamiltonian (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ)
    [NeZero L] (a b : ℝ) :
    Module.End ℂ (PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :=
  projectionHamiltonian G (squareTorus L) (torusPlaquettes L) a b

/-- `φ` is a gauge-invariant ground state with the energy `E₀`. -/
structure IsGroundState (a b E₀ : ℝ)
    (φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) : Prop where
  mem : φ ∈ torusPhysical G L
  ne_zero : φ ≠ 0
  energy : torusProjectionHamiltonian G L a b φ = (E₀ : ℂ) • φ
  lowest : ∀ ψ ∈ torusPhysical G L, ψ ≠ 0 → ∀ μ : ℂ,
    torusProjectionHamiltonian G L a b ψ = μ • ψ → ∃ x : ℝ, μ = x ∧ E₀ ≤ x

/-- The mean number of excited links, `Σ_e ⟨1 - P_e⟩`, in a state. -/
def excitedLinks (φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) : ℝ :=
  fluxForm (waveEquiv G _ _ φ) / ‖waveEquiv G _ _ φ‖ ^ 2

/-- The mean number of excited plaquettes, `Σ_p ⟨1 - Q_p⟩`, in a state. -/
def excitedPlaquettes (φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) : ℝ :=
  vortexForm (squareTorus L) (torusPlaquettes L) (waveEquiv G _ _ φ) / ‖waveEquiv G _ _ φ‖ ^ 2

section States

variable {a b E₀ : ℝ} {φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}

theorem norm_wave_pos (hφ : φ ≠ 0) : 0 < ‖waveEquiv G _ _ φ‖ ^ 2 := by
  have : waveEquiv G _ _ φ ≠ 0 := fun h ↦ hφ ((waveEquiv G _ _).map_eq_zero_iff.1 h)
  positivity

/-- The energy of an eigenvector is a real number, the mean of the Hamiltonian. -/
theorem energy_eq (hφ : φ ≠ 0) {μ : ℂ} (h : torusProjectionHamiltonian G L a b φ = μ • φ) :
    μ = ((a * excitedLinks φ + b * excitedPlaquettes φ : ℝ) : ℂ) := by
  have hn := norm_wave_pos hφ
  have h1 := congrArg (waveEquiv G _ _) h
  rw [waveEquiv_projectionHamiltonian, map_smul] at h1
  have h2 := inner_waveHamiltonian (squareTorus L) (torusPlaquettes L) a b (waveEquiv G _ _ φ)
  rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K] at h2
  have h3 : ((‖waveEquiv G _ _ φ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  refine mul_right_cancel₀ h3 ?_
  rw [← Complex.ofReal_mul]
  have h4 : (a * excitedLinks φ + b * excitedPlaquettes φ) * ‖waveEquiv G _ _ φ‖ ^ 2 =
      a * fluxForm (waveEquiv G _ _ φ) +
        b * vortexForm (squareTorus L) (torusPlaquettes L) (waveEquiv G _ _ φ) := by
    rw [excitedLinks, excitedPlaquettes, add_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hn.ne',
      div_mul_cancel₀ _ hn.ne']
  rw [h4, ← h2]
  push_cast
  rfl

/-- **The lower bound for all couplings**, in any state. -/
theorem le_excited (hL : 2 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : φ ≠ 0) :
    L ^ 2 * (min (2 * a) b - √(2 * a * b / Fintype.card G)) ≤
      a * excitedLinks φ + b * excitedPlaquettes φ := by
  have hn := norm_wave_pos hφ
  rw [excitedLinks, excitedPlaquettes, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    le_div_iff₀ hn]
  exact le_form hL ha hb _

end States

theorem mem_torusPhysical_iff
    {φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)} : φ ∈ torusPhysical G L ↔
      ∀ k g, groupFun G _ _ φ (gaugeAct (Λ := squareTorus L) k g) = groupFun G _ _ φ g := by
  rw [torusPhysical, GaugeSystem.mem_physical_iff, gauge_invariant_iff]
  exact ⟨fun h k g ↦ h k (fun _ ↦ (), g), fun h k p ↦ h k p.2⟩

/-- The gauge-invariant states as wave functions. -/
def wavePhysical (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] :
    Submodule ℂ (EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)) :=
  (torusPhysical G L).map (waveEquiv G _ _).toLinearMap

theorem mem_wavePhysical_iff (x : 𝓗) :
    x ∈ wavePhysical G L ↔ (waveEquiv G _ _).symm x ∈ torusPhysical G L := by
  rw [wavePhysical, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ ↦ by rw [← h]; simpa using hy,
    fun h ↦ ⟨_, h, (waveEquiv G _ _).apply_symm_apply x⟩⟩

theorem toLp_mem_wavePhysical {F : ((ZMod L × ZMod L) × Bool → G) → ℂ}
    (hF : ∀ k g, F (gaugeAct (Λ := squareTorus L) k g) = F g) :
    WithLp.toLp 2 F ∈ wavePhysical G L := by
  rw [mem_wavePhysical_iff, mem_torusPhysical_iff]
  have h1 : ∀ g, groupFun G _ _ ((waveEquiv G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)).symm
      (WithLp.toLp 2 F)) g = F g := fun g ↦
    congrFun (congrArg WithLp.ofLp ((waveEquiv G _ _).apply_symm_apply (WithLp.toLp 2 F))) g
  simpa only [h1] using hF

/-- **There is a gauge-invariant ground state, and its energy is the least mean energy of the
gauge-invariant states**, for all real couplings. -/
theorem exists_isGroundState (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b : ℝ) : ∃ (E₀ : ℝ) (φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
      IsGroundState a b E₀ φ ∧ ∀ ψ ∈ torusPhysical G L, ψ ≠ 0 →
        E₀ ≤ a * excitedLinks ψ + b * excitedPlaquettes ψ := by
  set U := waveEquiv G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) with hU
  have hTU : ∀ x, waveHamiltonian (squareTorus L) (torusPlaquettes L) a b x =
      U (torusProjectionHamiltonian G L a b (U.symm x)) := fun x ↦ by
    rw [waveEquiv_projectionHamiltonian, ← hU, U.apply_symm_apply]
  have hinv : ∀ x ∈ wavePhysical G L,
      waveHamiltonian (squareTorus L) (torusPlaquettes L) a b x ∈ wavePhysical G L :=
    fun x hx ↦ by
      rw [mem_wavePhysical_iff, hTU, U.symm_apply_apply]
      have h1 := (mem_wavePhysical_iff x).1 hx
      exact add_mem (GaugeSystem.KogutSusskind.mapsTo_physical _ _ h1)
        (Submodule.smul_mem _ _ h1)
  have hW0 : wavePhysical G L ≠ ⊥ := fun h ↦ by
    have h1 := toLp_mem_wavePhysical (G := G) (L := L) (F := fun _ ↦ 1) fun _ _ ↦ rfl
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero (congrFun (congrArg WithLp.ofLp h1) 1)
  obtain ⟨E₀, x, hxW, hx0, hx, hmin⟩ := exists_lowest
    (isSymmetric_waveHamiltonian (squareTorus L) (torusPlaquettes L) a b) hinv hW0
  have hφ0 : U.symm x ≠ 0 := fun h ↦ hx0 (U.symm.map_eq_zero_iff.1 h)
  have hφ : torusProjectionHamiltonian G L a b (U.symm x) = (E₀ : ℂ) • U.symm x := by
    apply U.injective
    rw [← hTU, hx, map_smul, U.apply_symm_apply]
  have hmean : ∀ ψ ∈ torusPhysical G L, ψ ≠ 0 →
      E₀ ≤ a * excitedLinks ψ + b * excitedPlaquettes ψ := fun ψ hψ hψ0 ↦ by
    have hn := norm_wave_pos hψ0
    rw [excitedLinks, excitedPlaquettes, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      le_div_iff₀ hn]
    have h1 := hmin _ (Submodule.mem_map_of_mem hψ)
    rw [inner_waveHamiltonian] at h1
    exact h1
  exact ⟨E₀, U.symm x, ⟨(mem_wavePhysical_iff x).1 hxW, hφ0, hφ, fun ψ hψ hψ0 μ hμ ↦
    ⟨_, energy_eq hψ0 hμ, hmean ψ hψ hψ0⟩⟩, hmean⟩

/-- **The lowest energy for a group of large order.** There is a gauge-invariant ground state, its
energy is between `L² (min (2a) b - √(2ab/q))` and `L² min (2a) b`, and every eigenvector, gauge
invariant or not, has at least the energy of the lower bound. -/
theorem exists_groundEnergy_large_group (hL : 2 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ (E₀ : ℝ) (φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
      IsGroundState a b E₀ φ ∧
        L ^ 2 * (min (2 * a) b - √(2 * a * b / Fintype.card G)) ≤ E₀ ∧
          E₀ ≤ L ^ 2 * min (2 * a) b) ∧
    ∀ ψ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool), ψ ≠ 0 → ∀ μ : ℂ,
      torusProjectionHamiltonian G L a b ψ = μ • ψ →
        ∃ x : ℝ, μ = x ∧ L ^ 2 * (min (2 * a) b - √(2 * a * b / Fintype.card G)) ≤ x := by
  have hlow : ∀ ψ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool), ψ ≠ 0 →
      ∀ μ : ℂ, torusProjectionHamiltonian G L a b ψ = μ • ψ →
        ∃ x : ℝ, μ = x ∧ L ^ 2 * (min (2 * a) b - √(2 * a * b / Fintype.card G)) ≤ x :=
    fun ψ hψ μ hμ ↦ ⟨_, energy_eq hψ hμ, le_excited hL ha hb hψ⟩
  refine ⟨?_, hlow⟩
  obtain ⟨E₀, φ, hφ, hmean⟩ := exists_isGroundState G L a b
  -- the two trial states
  set U := waveEquiv G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) with hU
  have hmin' : ∀ y ∈ wavePhysical G L, 0 < ‖y‖ ^ 2 → E₀ * ‖y‖ ^ 2 ≤
      a * fluxForm y + b * vortexForm (squareTorus L) (torusPlaquettes L) y := fun y hy hn ↦ by
    have h1 := hmean _ ((mem_wavePhysical_iff y).1 hy) fun h ↦ by
      rw [LinearEquiv.map_eq_zero_iff] at h
      rw [h, norm_zero] at hn
      norm_num at hn
    rw [excitedLinks, excitedPlaquettes, ← hU, U.apply_symm_apply, ← mul_div_assoc, ← mul_div_assoc,
      ← add_div, le_div_iff₀ hn] at h1
    exact h1
  set f₁ : 𝓗 := WithLp.toLp 2 fun _ ↦ 1 with hf₁
  set f₂ : 𝓗 := WithLp.toLp 2 fun g ↦ open scoped Classical in
    if IsFlat (torusPlaquettes L) g then 1 else 0 with hf₂
  have hne : ∀ f : 𝓗, f 1 = 1 → 0 < ‖f‖ ^ 2 := fun f hf ↦ by
    have : f ≠ 0 := fun h ↦ by simp [h] at hf
    positivity
  have h₁ : 0 < ‖f₁‖ ^ 2 := hne _ rfl
  have h₂ : 0 < ‖f₂‖ ^ 2 := hne _ (ite_eq_left fun v ↦ by
    rw [holonomy_squarePlaquette]
    simp)
  have hf₁W : f₁ ∈ wavePhysical G L := toLp_mem_wavePhysical fun _ _ ↦ rfl
  have hf₂W : f₂ ∈ wavePhysical G L := toLp_mem_wavePhysical fun k g ↦ by
    have h1 := isFlat_gaugeAct_iff (Λ := squareTorus L) (torusPlaquettes L) k g
    by_cases h : IsFlat (torusPlaquettes L) g
    · rw [ite_eq_left h, ite_eq_left (h1.2 h)]
    · rw [ite_eq_right h, ite_eq_right fun h2 ↦ h (h1.1 h2)]
  have hflux : fluxForm f₁ = 0 := sum_eq_zero fun e _ ↦ by
    have h1 : linkAverage e f₁ = f₁ := by
      ext g
      rw [linkAverage_apply]
      simp [hf₁]
    rw [h1, sub_self]
  have hvortex : vortexForm (squareTorus L) (torusPlaquettes L) f₂ = 0 :=
    sum_eq_zero fun v _ ↦ by
      have h1 : flatPart (squareTorus L) (torusPlaquettes L v).2 f₂ = f₂ := by
        ext g
        rw [flatPart_apply]
        split_ifs with h2
        · rfl
        · exact (ite_eq_right fun h3 ↦ h2 (h3 v)).symm
      rw [h1, sub_self]
  refine ⟨E₀, φ, hφ, ?_, ?_⟩
  · obtain ⟨y, hy, h1⟩ := hlow _ hφ.ne_zero _ hφ.energy
    have h2 : E₀ = y := by exact_mod_cast hy
    rwa [h2]
  · have hL2 : (0 : ℝ) ≤ L ^ 2 := sq_nonneg _
    rw [mul_min_of_nonneg _ _ hL2, le_min_iff]
    constructor
    · have h1 := hmin' f₂ hf₂W h₂
      have h2 := (fluxForm_mem f₂).2
      rw [card_links] at h2
      rw [hvortex, mul_zero, add_zero] at h1
      refine le_of_mul_le_mul_right (h1.trans ?_) h₂
      calc a * fluxForm f₂ ≤ a * (2 * L ^ 2 * ‖f₂‖ ^ 2) := mul_le_mul_of_nonneg_left h2 ha
        _ = _ := by ring
    · have h1 := hmin' f₁ hf₁W h₁
      have h2 := (vortexForm_mem (squareTorus L) (torusPlaquettes L) f₁).2
      rw [card_plaquettes] at h2
      rw [hflux, mul_zero, zero_add] at h1
      refine le_of_mul_le_mul_right (h1.trans ?_) h₁
      calc _ ≤ b * (L ^ 2 * ‖f₁‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hb
        _ = _ := by ring

/-! ### The crossover -/

section Crossover

variable {a b E₀ : ℝ} {φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}

/-- The energy of a ground state is at most `L² min (2a) b`. -/
theorem IsGroundState.energy_le (h : IsGroundState a b E₀ φ) (hL : 2 ≤ L) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : a * excitedLinks φ + b * excitedPlaquettes φ ≤ L ^ 2 * min (2 * a) b := by
  obtain ⟨⟨E₁, φ₁, h₁, -, h2⟩, -⟩ := exists_groundEnergy_large_group (G := G) hL ha hb
  obtain ⟨x, hx, h3⟩ := h.lowest φ₁ h₁.mem h₁.ne_zero _ h₁.energy
  have h4 : E₁ = x := by exact_mod_cast hx
  have h5 := energy_eq h.ne_zero h.energy
  have h6 : E₀ = a * excitedLinks φ + b * excitedPlaquettes φ := by exact_mod_cast h5
  linarith

theorem sqrt_div_card {c : ℝ} (hc : 0 ≤ c) :
    √(c * c / Fintype.card G) = c / √(Fintype.card G) := by
  rw [Real.sqrt_div (mul_self_nonneg c), Real.sqrt_mul_self hc]

/-- **Below the crossover**, `2a < b`: in every gauge-invariant ground state nearly all links are
excited, and nearly no plaquette, for large `q` and uniformly in `L`. -/
theorem excited_of_lt (h : IsGroundState a b E₀ φ) (hL : 2 ≤ L) (ha : 0 ≤ a) (hab : 2 * a < b) :
    L ^ 2 * (2 - 2 * b / (√(Fintype.card G) * (b - 2 * a))) ≤ excitedLinks φ ∧
      excitedPlaquettes φ ≤ L ^ 2 * (2 * a / (√(Fintype.card G) * (b - 2 * a))) := by
  have hb : 0 < b := by linarith
  have hs : 0 < √(Fintype.card G : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hd : 0 < b - 2 * a := by linarith
  have h1 := h.energy_le hL ha hb.le
  rw [min_eq_left hab.le] at h1
  constructor
  · -- compare with the electric coupling `b/2`
    have h2 := le_excited hL (a := b / 2) (half_pos hb).le hb.le h.ne_zero
    rw [mul_div_cancel₀ _ two_ne_zero, min_self, sqrt_div_card hb.le] at h2
    have h3 : L ^ 2 * (2 - 2 * b / (√(Fintype.card G) * (b - 2 * a))) * ((b - 2 * a) / 2) =
        L ^ 2 * (b - b / √(Fintype.card G)) - L ^ 2 * (2 * a) := by
      field_simp
      ring
    refine le_of_mul_le_mul_right ?_ (half_pos hd)
    rw [h3]
    linarith
  · -- compare with the magnetic coupling `2a`
    have h2 := le_excited hL (b := 2 * a) ha (by linarith) h.ne_zero
    rw [min_self, sqrt_div_card (by linarith)] at h2
    have h3 : L ^ 2 * (2 * a / (√(Fintype.card G) * (b - 2 * a))) * (b - 2 * a) =
        L ^ 2 * (2 * a / √(Fintype.card G)) := by
      field_simp
    refine le_of_mul_le_mul_right ?_ hd
    rw [h3]
    linarith

/-- **Above the crossover**, `2a > b`: in every gauge-invariant ground state nearly no link is
excited, and nearly all plaquettes are, for large `q` and uniformly in `L`. -/
theorem excited_of_gt (h : IsGroundState a b E₀ φ) (hL : 2 ≤ L) (hb : 0 ≤ b) (hab : b < 2 * a) :
    excitedLinks φ ≤ L ^ 2 * (2 * b / (√(Fintype.card G) * (2 * a - b))) ∧
      L ^ 2 * (1 - 2 * a / (√(Fintype.card G) * (2 * a - b))) ≤ excitedPlaquettes φ := by
  have ha : 0 < a := by linarith
  have hs : 0 < √(Fintype.card G : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hd : 0 < 2 * a - b := by linarith
  have h1 := h.energy_le hL ha.le hb
  rw [min_eq_right hab.le] at h1
  constructor
  · have h2 := le_excited hL (a := b / 2) (by linarith) hb h.ne_zero
    rw [mul_div_cancel₀ _ two_ne_zero, min_self, sqrt_div_card hb] at h2
    have h3 : L ^ 2 * (2 * b / (√(Fintype.card G) * (2 * a - b))) * ((2 * a - b) / 2) =
        L ^ 2 * (b / √(Fintype.card G)) := by
      field_simp
    refine le_of_mul_le_mul_right ?_ (half_pos hd)
    rw [h3]
    linarith
  · have h2 := le_excited hL (b := 2 * a) ha.le (by linarith) h.ne_zero
    rw [min_self, sqrt_div_card (by linarith)] at h2
    have h3 : L ^ 2 * (1 - 2 * a / (√(Fintype.card G) * (2 * a - b))) * (2 * a - b) =
        L ^ 2 * (2 * a - 2 * a / √(Fintype.card G)) - L ^ 2 * b := by
      field_simp
      ring
    refine le_of_mul_le_mul_right ?_ hd
    rw [h3]
    linarith

end Crossover

end LGT.GroupElement

end
