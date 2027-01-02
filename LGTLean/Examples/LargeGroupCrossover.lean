/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Models.PureGauge.LargeGroupEnergy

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

The bounds of the energy are an instance of `LGT.GroupElement.exists_lowest_pure` for any lattice
with uniform plaquettes, with the better lower bound `(1 - 1/√q) L² min (2a) b`. For the crossover
the lower bound at other couplings is applied to the ground state. For other dimensions see
`LGTLean/Examples/LargeGroupDimensions.lean`.

**Scope.** This is not a phase transition: at one finite `q` these bounds allow the number of the
excited links to change continuously in a window of the width of the order `b/√q` about `a = b/2`.
That the slope of the energy jumps for all large `q` is
`LGT.GroupElement.exists_corner_large_group` in `LGTLean/Examples/LargeGroupTransition.lean`.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "𝓗" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)

theorem sum_sideSet (hL : 2 ≤ L) (v : ZMod L × ZMod L) (N : (ZMod L × ZMod L) × Bool → ℝ) :
    ∑ e ∈ plaquetteLinks v, N e = N (v, false) + (N ((v.1 + 1, v.2), true) +
      (N ((v.1, v.2 + 1), false) + N (v, true))) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h1 : (v.1 + 1, v.2) ≠ v := fun h ↦ one_ne_zero (add_eq_left.1 (congrArg Prod.fst h))
  have h2 : (v.1, v.2 + 1) ≠ v := fun h ↦ one_ne_zero (add_eq_left.1 (congrArg Prod.snd h))
  rw [plaquetteLinks, sum_insert, sum_insert, sum_insert, sum_singleton]
  · simp
  · simp [h1]
  · simp [h2.symm]

theorem card_sideSet (hL : 2 ≤ L) (v : ZMod L × ZMod L) : (#(plaquetteLinks v) : ℝ) = 4 := by
  have h1 := sum_sideSet hL v fun _ ↦ 1
  rw [sum_const, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  norm_num

/-- Every link is in two plaquettes. -/
theorem sum_sum_sideSet (hL : 2 ≤ L) (N : (ZMod L × ZMod L) × Bool → ℝ) :
    ∑ v, ∑ e ∈ plaquetteLinks v, N e = 2 * ∑ e, N e := by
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
    {e : (ZMod L × ZMod L) × Bool} (he : e ∈ plaquetteLinks v) (g : (ZMod L × ZMod L) × Bool → G)
    (h h' : G) (h1 : (squarePlaquette v).holonomy (Function.update g e h) = 1)
    (h2 : (squarePlaquette v).holonomy (Function.update g e h') = 1) : h = h' := by
  have : Fact (1 < L) := ⟨hL⟩
  have hv1 : (v.1 + 1, v.2) ≠ v := fun h ↦ one_ne_zero (add_eq_left.1 (congrArg Prod.fst h))
  have hv2 : (v.1, v.2 + 1) ≠ v := fun h ↦ one_ne_zero (add_eq_left.1 (congrArg Prod.snd h))
  have h3 := h1.trans h2.symm
  rw [holonomy_squarePlaquette, holonomy_squarePlaquette] at h3
  simp only [plaquetteLinks, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [Function.update_apply, hv1, hv2] using h3
  · simpa [Function.update_apply, hv1.symm, hv2] using h3
  · simpa [Function.update_apply, hv1, hv2.symm] using h3
  · simpa [Function.update_apply, hv1, hv2] using h3

theorem card_plaquettes : (Fintype.card (ZMod L × ZMod L) : ℝ) = L ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring

variable (G) in
/-- The plaquettes of the square torus have four sides, and every link is in two of them. -/
theorem hasUniformSides_square (hL : 2 ≤ L) :
    HasUniformSides G (squareTorusPlaquettes L) plaquetteLinks 4 2 := by
  refine ⟨fun v e he g h h' ↦ holonomy_update_unique hL v he g h h',
    fun v ↦ by exact_mod_cast card_sideSet hL v, fun e ↦ ?_, by norm_num⟩
  have h1 := sum_sum_sideSet hL fun e' ↦ if e' = e then 1 else 0
  simp only [sum_ite_eq', mem_univ, ite_true, mul_one] at h1
  rw [card_filter]
  exact_mod_cast h1

/-! ### The ground state -/

/-- The gauge-invariant states. -/
abbrev torusPhysical (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] :
    Submodule ℂ (PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :=
  physicalStates G (squareTorus L)

/-- **The Hamiltonian on the torus**, `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`. -/
abbrev torusProjectionHamiltonian (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ)
    [NeZero L] (a b : ℝ) :
    Module.End ℂ (PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :=
  projectionHamiltonian G (squareTorus L) (squareTorusPlaquettes L) a b

/-- `φ` is a gauge-invariant ground state with the energy `E₀`. -/
abbrev IsGroundState (a b E₀ : ℝ)
    (φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) : Prop :=
  IsPhysicalGround (squareTorus L) (squareTorusPlaquettes L) a b E₀ φ

/-- The mean number of excited links, `Σ_e ⟨1 - P_e⟩`, in a state. -/
abbrev excitedLinks (φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) : ℝ :=
  fluxNumber φ

/-- The mean number of excited plaquettes, `Σ_p ⟨1 - Q_p⟩`, in a state. -/
abbrev excitedPlaquettes (φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) : ℝ :=
  vortexNumber (squareTorus L) (squareTorusPlaquettes L) φ

section States

variable {a b E₀ : ℝ} {φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}

/-- The energy of an eigenvector is a real number, the mean of the Hamiltonian. -/
theorem energy_eq (hφ : φ ≠ 0) {μ : ℂ} (h : torusProjectionHamiltonian G L a b φ = μ • φ) :
    μ = ((a * excitedLinks φ + b * excitedPlaquettes φ : ℝ) : ℂ) := energy_eq_numbers hφ h

/-- `m / √q ≤ √(2 a b / q)` for `m = min (2a) b`. -/
theorem min_sub_sqrt_le (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (2 * a) b - √(2 * a * b / Fintype.card G) ≤
      (1 - 1 / √(Fintype.card G)) * min (2 * a) b := by
  have hm : 0 ≤ min (2 * a) b := le_min (by positivity) hb
  have h1 : min (2 * a) b ≤ √(2 * a * b) := Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm (by positivity))
  have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg (Fintype.card G : ℝ))
  rw [Real.sqrt_div (by positivity)]
  linarith [show (1 - 1 / √(Fintype.card G : ℝ)) * min (2 * a) b =
    min (2 * a) b - min (2 * a) b / √(Fintype.card G : ℝ) by ring]

theorem min_cards_square (a b : ℝ) :
    min (a * Fintype.card ((ZMod L × ZMod L) × Bool)) (b * Fintype.card (ZMod L × ZMod L)) =
      L ^ 2 * min (2 * a) b := by
  rw [card_squareTorus_links _, card_plaquettes, mul_min_of_nonneg _ _ (sq_nonneg (L : ℝ))]
  congr 1 <;> ring

/-- **The lower bound for all couplings**, in any state. -/
theorem le_excited (hL : 2 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : φ ≠ 0) :
    L ^ 2 * (min (2 * a) b - √(2 * a * b / Fintype.card G)) ≤
      a * excitedLinks φ + b * excitedPlaquettes φ := by
  have h1 := (hasUniformSides_square G hL).le_numbers ha hb hφ
  rw [min_cards_square, mul_left_comm] at h1
  exact (mul_le_mul_of_nonneg_left (min_sub_sqrt_le ha hb) (sq_nonneg _)).trans h1

end States

theorem mem_torusPhysical_iff
    {φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)} : φ ∈ torusPhysical G L ↔
      ∀ k g, groupFun G _ _ φ (gaugeAct (Λ := squareTorus L) k g) = groupFun G _ _ φ g :=
  mem_physicalStates_iff (squareTorus L)

/-- The gauge-invariant states as wave functions. -/
abbrev wavePhysical (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L] :
    Submodule ℂ (EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)) :=
  physicalWaves G (squareTorus L)

theorem mem_wavePhysical_iff (x : 𝓗) :
    x ∈ wavePhysical G L ↔ (waveEquiv G _ _).symm x ∈ torusPhysical G L :=
  mem_physicalWaves_iff x

theorem toLp_mem_wavePhysical {F : ((ZMod L × ZMod L) × Bool → G) → ℂ}
    (hF : ∀ k g, F (gaugeAct (Λ := squareTorus L) k g) = F g) :
    WithLp.toLp 2 F ∈ wavePhysical G L := mem_physicalWaves hF

/-- **There is a gauge-invariant ground state, and its energy is the least mean energy of the
gauge-invariant states**, for all real couplings. -/
theorem exists_isGroundState (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b : ℝ) : ∃ (E₀ : ℝ) (φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
      IsGroundState a b E₀ φ ∧ ∀ ψ ∈ torusPhysical G L, ψ ≠ 0 →
        E₀ ≤ a * excitedLinks ψ + b * excitedPlaquettes ψ :=
  exists_isPhysicalGround G (squareTorus L) (squareTorusPlaquettes L) a b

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
  obtain ⟨E₀, φ, hφ, -⟩ := exists_isGroundState G L a b
  refine ⟨⟨E₀, φ, hφ, ?_, ?_⟩, hlow⟩
  · obtain ⟨y, hy, h1⟩ := hlow _ hφ.ne_zero _ hφ.energy
    have h2 : E₀ = y := by exact_mod_cast hy
    rwa [h2]
  · rw [← min_cards_square]
    exact hφ.le_min ha hb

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
