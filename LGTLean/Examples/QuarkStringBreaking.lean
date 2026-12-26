/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorusConnected
import LGTLean.Gauge.ShortestPath
import LGTLean.Models.YangMills.BrokenString
import LGTLean.Models.YangMills.CentralChargeBound

/-!
# String breaking in the static potential of `SU(N)` with dynamical quarks

Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 2`, with quarks in the defining representation, on the
hypercubic torus of any dimension `d ≥ 1` and side `L`, without truncation of the links:

`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.) + Σ_x m_x ψ†_x ψ_x + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`,

with `|β_p|, |t_e| ≤ θ` and a staggered mass, `m_x = ± M` with opposite signs at neighbouring
vertices, which exists for even `L` (`LGT.YangMills.exists_isStaggeredMass`). Let `E₀` be the lowest
energy, `E(x, y)` the one with a static quark at `x` and a static antiquark at `y ≠ x`, `r` the
distance of `x` and `y`, `σ = a C_F` with `C_F = (N² - 1)/(2N)`, and `Δ = min(σ, M)`.
If `256 e N d θ ≤ Δ`, then

`(1 - 64 e N d θ/Δ) min(σ r, 2 M) ≤ E(x, y) - E₀ ≤ min(σ r, 2 M + 2 σ + 16 N d θ)`

(`LGT.YangMills.staticEnergy_staggered_mem_Icc`). So for every `δ > 0` there is a number `x₀ > 0`,
that depends on `N`, `d` and `δ` only, such that for `θ ≤ x₀ min(σ, M)` the energy rises linearly
with the slope `σ`, up to the factor `1 - δ`, until about `r = 2 M/σ`, and then stays between
`(1 - δ) 2 M` and a constant (`LGT.YangMills.exists_quark_string_breaking`; the two regimes are
stated separately in `LGT.YangMills.staticEnergy_staggered_regimes`). The constants do not
depend on `L`, on the distance, or on the ratio of `M` and `σ`.

* The lower bound holds for masses of any signs with `|m_x| ≥ M`
  (`LGT.YangMills.add_min_mul_le_staticEnergy`), and has no additive constant. It uses the centre of
  the group: at most one excited vertex cannot screen a charge of nontrivial `N`-ality.
* The bound `σ r` holds at every coupling (`LGT.YangMills.minMaxValue_pair_le_string`).
* The bound by a constant is the energy of a hole next to the static quark and a fermion next to the
  static antiquark (`LGT.YangMills.pairEnergy_le_broken`). A vertex with `m_x > 0` is empty in the
  lowest state and can have no hole; then the hole is at a neighbour, at the end of a string of one
  link. This is the origin of `2 σ`. **Open:** the upper bound `2 M + C`
  for masses of one sign. There is then no hole, and a static quark screened by `N - 1` quarks of
  its vertex gives a trial state with the bare energy `N M` for the pair, equal to `2 M` for `N = 2`
  only; no statement on the true energy at large distances is made.

A bound of the energy by a constant at every coupling, with `2 N M` in place of `2 M`, is
`LGT.YangMills.staticEnergy_specialUnitary_pair_le`. The abelian counterpart of this file is
`LGTLean/Examples/StaggeredQEDStringBreaking.lean`.

The lattice spacing is fixed and the coupling is strong; nothing is claimed about the continuum
theory. The time in which a string breaks is a different question. That the potential follows the
string and saturates is expected at all couplings; the statement, the proof and the constants are
the library's own.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

universe u

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem StaticColour FermionFock

/-! ### The lower bound for masses of any sign -/

section Lower

variable {G : Type*} [Group G] {n : Type u} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {m : V → ℝ} [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] {μ : Measure G} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {P : Type*} [Fintype P]
  {hT : IsColourBasis T} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {ε : E → ℂ}

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] in
/-- A central element acts on the occupation basis by numbers. -/
theorem exists_charge_massiveMatter {z : G} {ζ : ℂ} (hζ : ζ ≠ 0) (hz : D z = ζ • 1) (m : ℝ)
    (s : Finset n) : ∃ ρ : Additive ℂˣ,
      ((massiveMatter D m).charge z : Module.End ℂ (Fock n)) (basis n s) =
        chargeNumber ρ • basis n s := by
  have h1 : (D z⁻¹).det ≠ 0 := by
    have h2 : (D z⁻¹).det * (D z).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one h2
  refine ⟨Additive.ofMul (Units.mk0 ((D z⁻¹).det ^ (if m < 0 then 1 else 0) * ζ ^ s.card)
    (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ hζ))), ?_⟩
  rw [massiveMatter, staggeredMatter_charge, LinearMap.smul_apply, hz, secondQ_smul_one_basis,
    smul_smul]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] [Fintype V] in
/-- A central element acts on the static pair by opposite numbers. -/
theorem pairRep_center {z : G} {ζ : ℂ} (hζ : ζ ≠ 0) (hz : D z = ζ • 1) {x y : V} (hxy : x ≠ y)
    (v : V) (u : (pairColour x y v).Index n → ℂ) : pairRep D x y v z u =
      chargeNumber (Lattice.pairCharge x y (Additive.ofMul (Units.mk0 ζ hζ)) v) • u := by
  have hz' : D z⁻¹ = ζ⁻¹ • 1 := by
    have h1 : D z⁻¹ * D z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hz, Matrix.mul_smul, mul_one] at h1
    rw [← h1, smul_smul, inv_mul_cancel₀ hζ, one_smul]
  have hs : ∀ (a : ℂ) (w : n → ℂ), (a • (1 : Matrix n n ℂ)) *ᵥ w = a • w := fun a w ↦ by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  set num : StaticColour → ℂ := fun c ↦ match c with
    | .none => 1
    | .quark => ζ
    | .antiquark => ζ⁻¹ with hnum
  have key : ∀ (c : StaticColour) (u : c.Index n → ℂ), c.hom D z *ᵥ u = num c • u := by
    rintro (_ | _ | _) u
    · exact (Matrix.one_mulVec (α := ℂ) (m := PUnit) u).trans (one_smul ℂ u).symm
    · exact (congrArg (fun A : Matrix n n ℂ ↦ A *ᵥ (u : n → ℂ)) hz).trans (hs ζ u)
    · exact (congrArg (fun A : Matrix n n ℂ ↦ Aᵀ *ᵥ (u : n → ℂ)) hz').trans (by
        rw [Matrix.transpose_smul, Matrix.transpose_one]
        exact hs ζ⁻¹ u)
  refine (key _ u).trans (congrArg (· • u) ?_)
  rw [Lattice.pairCharge_apply]
  by_cases hx : v = x
  · subst hx
    rw [pairColour_left, ite_eq_left rfl, ite_eq_right hxy.symm, sub_zero]
    rfl
  · by_cases hy : v = y
    · subst hy
      rw [pairColour_right hxy, ite_eq_right hxy, ite_eq_left rfl, zero_sub]
      exact (Units.val_inv_eq_inv_val (Units.mk0 ζ hζ)).symm
    · rw [pairColour_of_ne hx hy, ite_eq_right (Ne.symm hx), ite_eq_right (Ne.symm hy), sub_zero]
      rfl

/-- **The static potential with dynamical quarks grows linearly until the string can break**, on a
lattice of bounded degree, for masses of any sign with `|m_x| ≥ M` and a group with a central
element that is represented by a number `ζ ≠ 1`. A link with electric energy costs at least `σ`.
With `n |β_p|, n |ε_e| ≤ v`, at most `z` links at a vertex, and `128 e z v ≤ Δ`,
`Δ ≤ σ`, `Δ ≤ M`,

`E(x, y) ≥ E₀ + (1 - 32 e z v/Δ) min(σ r, 2 M)`. -/
theorem add_min_mul_le_pairEnergy (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    {a₀ σ M c Δ v : ℝ} (hc : HasLinkGap T c) (hΔ : 0 < Δ) (hσ : σ ≤ a₀ * c) (hΔσ : Δ ≤ σ)
    (hΔM : Δ ≤ M) (hm : ∀ x, M ≤ |m x|) (hv : 0 ≤ v)
    (hβ : ∀ p, Fintype.card n * ‖β p‖ ≤ v) (hε : ∀ e, Fintype.card n * ‖ε e‖ ≤ v) {q z : ℕ}
    (hlen : ∀ p, (plaq p).2.length ≤ 4) (hq : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ q)
    (hz : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} ≤ z) (hqz : q + 1 ≤ z)
    (hweak : 128 * Real.exp 1 * z * v ≤ Δ) {g : G} (hg : g ∈ Subgroup.center G) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) (hgζ : D g = ζ • 1) {x y : V} (hxy : x ≠ y) {r : ℕ}
    (hr : ∀ p : Λ.Path x y, r ≤ p.length)
    (hne : (system Λ fun v ↦ (massiveMatter D (m v)).withStatic (pairRep D x y v)).physical ≠ ⊥) :
    minMaxValue (fun _ ↦ basis n) μ (massiveHamiltonian hT β plaq ε (fun _ ↦ a₀) m)
          (system Λ fun v ↦ massiveMatter D (m v)).physical 0 +
        (1 - 32 * Real.exp 1 * z * v / Δ) * min (σ * r) (2 * M) ≤
      pairEnergy (fun _ ↦ basis n) μ (massiveCouplings Λ hT (fun _ ↦ a₀) β plaq m ε)
        (fun _ ↦ parity) x y := by
  have hzv : 0 ≤ Real.exp 1 * z * v := by positivity
  have hK := isWeaklyCoupled_massive (hT := hT) (a := fun _ : E ↦ a₀) hc hΔ
    (fun _ ↦ hΔσ.trans hσ) (fun x ↦ hΔM.trans (hm x)) hv hβ hε hlen hq hz hqz (by linarith)
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  have hsite : ∀ v s, s ≠ massiveVacuum n (m v) →
      m v * (massiveVacuum n (m v)).card + M ≤ m v * s.card := fun v ↦
    (isGappedSite_massiveMatter D (hΔ.trans_le hΔM) (hm v)).le_energy
  choose ρ hρ using fun v ↦ exists_charge_massiveMatter hζ0 hgζ (m v)
  have h4 : √(2 : ℝ) ^ 4 = 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have h5 : 1 - 4 * Real.exp 1 * (√2 ^ 4 * v / Δ) * ((2 * z : ℕ) : ℝ) =
      1 - 32 * Real.exp 1 * z * v / Δ := by
    rw [h4]
    push_cast
    ring
  have h6 : Real.exp 1 * (√2 ^ 4 * v / Δ) * ((2 * z : ℕ) : ℝ) * (3 * ((4 : ℕ) : ℝ) + 4) ≤ 1 := by
    rw [h4]
    push_cast
    rw [show Real.exp 1 * (4 * v / Δ) * (2 * z) * (3 * 4 + 4) =
      128 * Real.exp 1 * z * v / Δ by ring, div_le_one hΔ]
    exact hweak
  have h7 := hK.add_min_mul_le_minMaxValue_static
    (bW := fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) (R := pairRep D x y) μ hD hU hT
    (fun _ ↦ hσ) hsite hΔσ hΔM h6 hg hζ hgζ hρ hxy
    (α := Additive.ofMul (Units.mk0 ζ hζ0))
    (fun h ↦ hζ1 (congrArg chargeNumber h)) (pairRep_center hζ0 hgζ hxy) hr hne
  rw [h5] at h7
  exact h7

end Lower

/-! ### A staggered mass -/

section Staggered

variable {L d : ℕ}

/-- **A staggered mass on the torus**: the masses are `M` or `-M`, with opposite signs at the ends
of every link. -/
structure IsStaggeredMass (L d : ℕ) (M : ℝ) (m : (Fin d → ZMod L) → ℝ) : Prop where
  /-- The size of the masses. -/
  abs_eq : ∀ x, |m x| = M
  /-- Neighbours have opposite masses. -/
  neg : ∀ e, m ((hypercubicTorus L d).dst e) = -m ((hypercubicTorus L d).src e)

/-- For every even side there is a staggered mass, `m_x = (-1)^{Σ_i x_i} M`. -/
theorem exists_isStaggeredMass [NeZero L] (hL : Even L) {M : ℝ} (hM : 0 ≤ M) :
    ∃ m, IsStaggeredMass L d M m := by
  have hval : ∀ a : ZMod L, (-1 : ℝ) ^ (a + 1).val = -(-1) ^ a.val := fun a ↦ by
    have h1 : (a + 1).val % 2 = (a.val + 1) % 2 := by
      rw [ZMod.val_add, ← Nat.mod_mod_of_dvd _ hL.two_dvd]
      have h2 : (1 : ZMod L).val % L = 1 % L := by
        rw [ZMod.val_one_eq_one_mod, Nat.mod_mod]
      rw [Nat.add_mod, h2, ← Nat.add_mod, Nat.mod_mod, Nat.mod_mod_of_dvd _ hL.two_dvd]
    rw [neg_one_pow_eq_pow_mod_two, h1, ← neg_one_pow_eq_pow_mod_two, pow_succ]
    ring
  refine ⟨fun x ↦ (∏ i, (-1 : ℝ) ^ (x i).val) * M, fun x ↦ ?_, fun e ↦ ?_⟩
  · rw [abs_mul, Finset.abs_prod, abs_of_nonneg hM, Finset.prod_eq_one, one_mul]
    exact fun i _ ↦ by rw [abs_pow, abs_neg, abs_one, one_pow]
  · obtain ⟨x, μ⟩ := e
    change (∏ i, (-1 : ℝ) ^ ((x + Pi.single μ 1 : Fin d → ZMod L) i).val) * M =
      -((∏ i, (-1 : ℝ) ^ (x i).val) * M)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ),
      ← Finset.mul_prod_erase _ (fun i ↦ (-1 : ℝ) ^ (x i).val) (Finset.mem_univ μ),
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]]
    rw [Pi.add_apply, Pi.single_eq_same, hval]
    ring

namespace IsStaggeredMass

variable {M : ℝ} {m : (Fin d → ZMod L) → ℝ} (h : IsStaggeredMass L d M m)

include h

/-- A vertex or a neighbour is filled in the lowest state. -/
theorem exists_path_neg (hM : 0 < M) (hd : 1 ≤ d) (x : Fin d → ZMod L) :
    ∃ (x' : Fin d → ZMod L) (p : (hypercubicTorus L d).Path x x'),
      m x' < 0 ∧ p.links.card = p.length ∧ p.length ≤ 1 := by
  rcases lt_or_ge (m x) 0 with h1 | h1
  · exact ⟨x, .nil x, h1, rfl, zero_le_one⟩
  · refine ⟨_, .forward (x, ⟨0, hd⟩) (.nil _), ?_, by
      simp [Lattice.Path.links, Lattice.Path.length], le_rfl⟩
    have h2 := h.neg (x, ⟨0, hd⟩)
    have h3 : m x ≠ 0 := fun h0 ↦ by
      have := h.abs_eq x
      rw [h0, abs_zero] at this
      exact hM.ne this
    rw [h2]
    exact neg_lt_zero.2 (lt_of_le_of_ne h1 h3.symm)

/-- A vertex or a neighbour is empty in the lowest state. -/
theorem exists_path_pos (hM : 0 < M) (hd : 1 ≤ d) (y : Fin d → ZMod L) :
    ∃ (y' : Fin d → ZMod L) (p : (hypercubicTorus L d).Path y' y),
      0 < m y' ∧ p.links.card = p.length ∧ p.length ≤ 1 := by
  rcases lt_or_ge 0 (m y) with h1 | h1
  · exact ⟨y, .nil y, h1, rfl, zero_le_one⟩
  · refine ⟨_, .backward (y, ⟨0, hd⟩) (.nil _), ?_, by
      simp [Lattice.Path.links, Lattice.Path.length], le_rfl⟩
    have h2 := h.neg (y, ⟨0, hd⟩)
    have h3 : m y ≠ 0 := fun h0 ↦ by
      have := h.abs_eq y
      rw [h0, abs_zero] at this
      exact hM.ne this
    rw [h2]
    exact neg_pos.2 (lt_of_le_of_ne h1 h3)

end IsStaggeredMass

end Staggered

/-! ### `SU(N)` on the hypercubic torus -/

section SpecialUnitary

variable {L d : ℕ} [NeZero L] [LinearOrder (Fin d → ZMod L)] {n : Type u} [Fintype n]
  [LinearOrder n] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial n]
  {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]

omit [LinearOrder (Fin d → ZMod L)] in
/-- A torus with two different vertices has a side of at least two. -/
theorem fact_one_lt_of_ne {x y : Fin d → ZMod L} (hxy : x ≠ y) : Fact (1 < L) := by
  refine ⟨?_⟩
  by_contra h
  obtain rfl : L = 1 := by
    have := NeZero.ne L
    omega
  exact hxy (Subsingleton.elim x y)

/-- The lowest energy with a static quark at `x` and a static antiquark at `y`. -/
theorem staticEnergy_pairColour {a : (Fin d → ZMod L) × Fin d → ℝ} {m : (Fin d → ZMod L) → ℝ}
    {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
    {t : (Fin d → ZMod L) × Fin d → ℂ} (x y : Fin d → ZMod L) :
    staticEnergy (Λ := hypercubicTorus L d) μ hT a β (hypercubicSquares L d) m t (pairColour x y) =
      pairEnergy (fun _ ↦ basis n) μ
        (massiveCouplings (hypercubicTorus L d) hT a β (hypercubicSquares L d) m t)
        (fun _ ↦ parity) x y :=
  rfl

variable {a₀ M θ : ℝ} {m : (Fin d → ZMod L) → ℝ}
  {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
  {t : (Fin d → ZMod L) × Fin d → ℂ}

/-- **The static potential of `SU(N)` with dynamical quarks grows linearly until the string can
break**: with `σ = a C_F`, `|m_x| ≥ M` of any signs, `|β_p|, |t_e| ≤ θ`, `Δ = min(σ, M)` and
`256 e N d θ ≤ Δ`,

`E(x, y) ≥ E₀ + (1 - 64 e N d θ/Δ) min(σ r, 2 M)`

if every path from `x` to `y` has at least `r` links. -/
theorem add_min_mul_le_staticEnergy (hd : 1 ≤ d) (ha : 0 < a₀) (hM : 0 < M) (hθ : 0 ≤ θ)
    (hm : ∀ x, M ≤ |m x|) (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ)
    (hstrong : 256 * Real.exp 1 * Fintype.card n * d * θ ≤ min (a₀ * fundamentalCasimir n) M)
    {x y : Fin d → ZMod L} (hxy : x ≠ y) {r : ℕ}
    (hr : ∀ p : (hypercubicTorus L d).Path x y, r ≤ p.length) :
    minMaxValue (fun _ ↦ basis n) μ
          (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
            (fun _ ↦ a₀) m)
          (system (hypercubicTorus L d) fun x ↦ massiveMatter (specialUnitaryHom n) (m x)).physical
            0 +
        (1 - 64 * Real.exp 1 * Fintype.card n * d * θ / min (a₀ * fundamentalCasimir n) M) *
          min (a₀ * fundamentalCasimir n * r) (2 * M) ≤
      staticEnergy (Λ := hypercubicTorus L d) μ hT (fun _ ↦ a₀) β (hypercubicSquares L d) m t
        (pairColour x y) := by
  have : Fact (1 < L) := fact_one_lt_of_ne hxy
  have hC : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hΔ : 0 < min (a₀ * fundamentalCasimir n) M := lt_min (by positivity) hM
  have hN : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hlen : ∀ p, (hypercubicSquares L d p).2.length ≤ 4 := fun p ↦ by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  have hq : ∀ e, #{p | e ∈ (hypercubicSquares L d p).2.links} ≤ 2 * (d - 1) := fun e ↦ by
    convert card_filter_mem_links_hypercubicSquares_le e
  have hz : ∀ x, #{e | x = (hypercubicTorus L d).src e ∨ x = (hypercubicTorus L d).dst e} ≤
      2 * d := fun x ↦ by
    convert card_filter_incident_hypercubicTorus_le x
  obtain ⟨g, hg, ζ, hζ1, hζ0, hgζ⟩ := exists_mem_center_specialUnitaryGroup n
  have hζ : ‖ζ‖ = 1 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty n)
    have h1 := congrFun (congrFun (mem_unitaryGroup_iff.1 (specialUnitaryHom_mem_unitaryGroup g)) i)
      i
    rw [hgζ, star_smul, star_one, smul_mul_smul_comm, one_mul, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def, Complex.mul_conj'] at h1
    have h2 : ‖ζ‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  obtain ⟨p⟩ := hypercubicTorus_connected x y
  have h0 := physical_massiveMatter_ne_bot (Λ := hypercubicTorus L d) (D := specialUnitaryHom n) m
  have hne := physical_pair_ne_bot μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT hxy h0 p fun _ ↦ basis n
  have h1 := add_min_mul_le_pairEnergy (Λ := hypercubicTorus L d) (μ := μ) (hT := hT) (β := β)
    (plaq := hypercubicSquares L d) (ε := t) (m := m) (v := Fintype.card n * θ)
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
    (hasLinkGap_specialUnitary hT) hΔ le_rfl (min_le_left _ _) (min_le_right _ _) hm
    (mul_nonneg hN hθ) (fun p ↦ mul_le_mul_of_nonneg_left (hβ p) hN)
    (fun e ↦ mul_le_mul_of_nonneg_left (ht e) hN) hlen hq hz (by omega) (by
      push_cast
      linarith) hg hζ hζ1 hgζ hxy hr hne
  rw [staticEnergy_pairColour]
  refine le_trans (le_of_eq ?_) h1
  congr 3
  push_cast
  ring

/-- **The static potential of `SU(N)` with staggered quarks is linear and then constant**: the
bounds of the module docstring, for a shortest path `p` from `x` to `y`. -/
theorem staticEnergy_staggered_mem_Icc (hd : 1 ≤ d) (ha : 0 < a₀) (hM : 0 < M) (hθ : 0 ≤ θ)
    (hm : IsStaggeredMass L d M m) (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ)
    (hstrong : 256 * Real.exp 1 * Fintype.card n * d * θ ≤ min (a₀ * fundamentalCasimir n) M)
    {x y : Fin d → ZMod L} (hxy : x ≠ y) (p : (hypercubicTorus L d).Path x y)
    (hp : ∀ p' : (hypercubicTorus L d).Path x y, p.length ≤ p'.length) :
    staticEnergy (Λ := hypercubicTorus L d) μ hT (fun _ ↦ a₀) β (hypercubicSquares L d) m t
          (pairColour x y) -
        minMaxValue (fun _ ↦ basis n) μ
          (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
            (fun _ ↦ a₀) m)
          (system (hypercubicTorus L d) fun x ↦ massiveMatter (specialUnitaryHom n) (m x)).physical
            0 ∈
      Set.Icc
        ((1 - 64 * Real.exp 1 * Fintype.card n * d * θ / min (a₀ * fundamentalCasimir n) M) *
          min (a₀ * fundamentalCasimir n * p.length) (2 * M))
        (min (a₀ * fundamentalCasimir n * p.length)
          (2 * M + 2 * (a₀ * fundamentalCasimir n) + 16 * Fintype.card n * d * θ)) := by
  have : Fact (1 < L) := fact_one_lt_of_ne hxy
  have hC : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hΔ : 0 < min (a₀ * fundamentalCasimir n) M := lt_min (by positivity) hM
  have hN : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hmM : ∀ x, M ≤ |m x| := fun x ↦ (hm.abs_eq x).ge
  have h0 := physical_massiveMatter_ne_bot (Λ := hypercubicTorus L d) (D := specialUnitaryHom n) m
  have htr : ∀ i, (T i).val.trace = 0 := fun i ↦ (mem_lieAlgebra_specialUnitary _).1 (T i).property
  have hCas := hT.sum_mul_self_eq_fundamentalCasimir
  have hlower := add_min_mul_le_staticEnergy hT μ hd ha hM hθ hmM hβ ht hstrong hxy hp
  refine ⟨by linarith, le_min ?_ ?_⟩
  · have h1 := minMaxValue_pair_le_string (Λ := hypercubicTorus L d)
      (K := massiveCouplings (hypercubicTorus L d) hT (fun _ ↦ a₀) β (hypercubicSquares L d) m t)
      (bM := fun _ ↦ basis n) (τ := fun _ ↦ parity) μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hT ha.le (fun _ ↦ rfl) hCas htr
      (fun v ↦ isFermionSite_massiveMatter _ (m v)) hxy h0 p
      (Lattice.Path.card_links_eq_length_of_shortest p hp)
    rw [staticEnergy_pairColour, sub_le_iff_le_add']
    exact h1
  · obtain ⟨x', p₁, hx', hp₁, hp₁1⟩ := hm.exists_path_neg hM hd x
    obtain ⟨y', p₂, hy', hp₂, hp₂1⟩ := hm.exists_path_pos hM hd y
    have hlen : ∀ p, (hypercubicSquares L d p).2.length ≤ 4 := fun p ↦ by
      simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
    have hq : ∀ e, #{p | e ∈ (hypercubicSquares L d p).2.links} ≤ 2 * (d - 1) := fun e ↦ by
      convert card_filter_mem_links_hypercubicSquares_le e
    have hz : ∀ x, #{e | x = (hypercubicTorus L d).src e ∨ x = (hypercubicTorus L d).dst e} ≤
        2 * d := fun x ↦ by
      convert card_filter_incident_hypercubicTorus_le x
    have hθ' : 0 ≤ Real.exp 1 * Fintype.card n * d * θ := by positivity
    have h1 := pairEnergy_le_broken (Λ := hypercubicTorus L d) (μ := μ) (hT := hT) (β := β)
      (plaq := hypercubicSquares L d) (ε := t) (m := m) (v := Fintype.card n * θ)
      continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      (hasLinkGap_specialUnitary hT) hΔ (min_le_left _ _)
      (fun x ↦ (min_le_right _ _).trans (hmM x))
      (mul_nonneg hN hθ) (fun p ↦ mul_le_mul_of_nonneg_left (hβ p) hN)
      (fun e ↦ mul_le_mul_of_nonneg_left (ht e) hN) hlen hq hz (by omega) (by
        push_cast
        linarith) hCas htr hxy hx' hy' p₁ (by convert hp₁) p₂ (by convert hp₂)
    have h2 : hoppingCost n (hypercubicTorus L d) t x' y' ≤ 8 * Fintype.card n * d * θ := by
      have h3 := sum_norm_incident_hypercubicTorus_le ht ({x', y'} : Finset (Fin d → ZMod L))
      have h4 : ((({x', y'} : Finset (Fin d → ZMod L)).card : ℕ) : ℝ) ≤ 2 := by
        exact_mod_cast Finset.card_le_two
      have h5 : ∑ e with (hypercubicTorus L d).src e = x' ∨ (hypercubicTorus L d).dst e = x' ∨
          (hypercubicTorus L d).src e = y' ∨ (hypercubicTorus L d).dst e = y', ‖t e‖ ≤
            2 * (2 * d * θ) := by
        refine le_trans (le_of_eq (Finset.sum_congr (Finset.filter_congr fun e _ ↦ ?_)
          fun _ _ ↦ rfl)) (h3.trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hoppingCost]
      nlinarith [mul_le_mul_of_nonneg_left h5 hN]
    have h6 : ((p₁.length : ℝ) + p₂.length) ≤ 2 := by
      have h7 : (p₁.length : ℝ) ≤ 1 := by exact_mod_cast hp₁1
      have h8 : (p₂.length : ℝ) ≤ 1 := by exact_mod_cast hp₂1
      linarith
    have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ a₀ * fundamentalCasimir n)
    rw [hm.abs_eq, hm.abs_eq] at h1
    rw [staticEnergy_pairColour, sub_le_iff_le_add']
    refine h1.trans ?_
    linarith

/-- **The two regimes of the static potential**, under the conditions of
`LGT.YangMills.staticEnergy_staggered_mem_Icc` and with `η = 64 e N d θ/Δ`: for `σ r ≤ 2 M` the
energy of the pair divided by that of the string `σ r` lies in `[1 - η, 1]`; for `σ r ≥ 2 M` the
energy lies in `[(1 - η) 2 M, 2 M + 2 σ + 16 N d θ]`, whatever the distance. -/
theorem staticEnergy_staggered_regimes (hd : 1 ≤ d) (ha : 0 < a₀) (hM : 0 < M) (hθ : 0 ≤ θ)
    (hm : IsStaggeredMass L d M m) (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ)
    (hstrong : 256 * Real.exp 1 * Fintype.card n * d * θ ≤ min (a₀ * fundamentalCasimir n) M)
    {x y : Fin d → ZMod L} (hxy : x ≠ y) (p : (hypercubicTorus L d).Path x y)
    (hp : ∀ p' : (hypercubicTorus L d).Path x y, p.length ≤ p'.length) :
    let V := staticEnergy (Λ := hypercubicTorus L d) μ hT (fun _ ↦ a₀) β (hypercubicSquares L d) m
          t (pairColour x y) -
        minMaxValue (fun _ ↦ basis n) μ
          (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
            (fun _ ↦ a₀) m)
          (system (hypercubicTorus L d) fun x ↦ massiveMatter (specialUnitaryHom n) (m x)).physical
            0
    let η := 64 * Real.exp 1 * Fintype.card n * d * θ / min (a₀ * fundamentalCasimir n) M
    (a₀ * fundamentalCasimir n * p.length ≤ 2 * M →
      V / (a₀ * fundamentalCasimir n * p.length) ∈ Set.Icc (1 - η) 1) ∧
    (2 * M ≤ a₀ * fundamentalCasimir n * p.length → V ∈ Set.Icc ((1 - η) * (2 * M))
      (2 * M + 2 * (a₀ * fundamentalCasimir n) + 16 * Fintype.card n * d * θ)) := by
  intro V η
  obtain ⟨h1, h2⟩ := staticEnergy_staggered_mem_Icc hT μ hd ha hM hθ hm hβ ht hstrong hxy p hp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr : 0 < p.length := by
      rcases p with _ | _ | _
      · exact absurd rfl hxy
      all_goals exact Nat.succ_pos _
    have hσ : 0 < a₀ * fundamentalCasimir n * p.length :=
      mul_pos (mul_pos ha fundamentalCasimir_pos) (by exact_mod_cast hr)
    rw [min_eq_left h] at h1
    exact ⟨(le_div_iff₀ hσ).2 h1, (div_le_one hσ).2 (h2.trans (min_le_left _ _))⟩
  · rw [min_eq_right h] at h1
    exact ⟨h1, h2.trans (min_le_right _ _)⟩

end SpecialUnitary

/-- **String breaking in the static potential of `SU(N)` with staggered quarks**, `N ≥ 2`, in any
dimension `d ≥ 1`. For every `δ > 0` there is a number `x₀ > 0` with the following property. Let
`σ = a C_F` be the energy of a link in the defining representation, `M > 0` the staggered mass, and
let the couplings of the plaquettes and of the hopping terms be at most `θ ≤ x₀ min(σ, M)`. Then for
every side `L` and all vertices `x ≠ y`, at the distance `r = |p|`,

`(1 - δ) min(σ r, 2 M) ≤ E(x, y) - E₀ ≤ min(σ r, 2 M + 2 σ + 16 N d θ)`.

The number `x₀` does not depend on `L`, on `x` and `y`, or on `a` and `M`. -/
theorem exists_quark_string_breaking (n : Type u) [Fintype n] [LinearOrder n] [Nontrivial n]
    {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (L : ℕ) [NeZero L] [LinearOrder (Fin d → ZMod L)] {ι : Type}
      [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
      (μ : Measure (specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
      [μ.IsOpenPosMeasure] {a₀ M θ : ℝ} {m : (Fin d → ZMod L) → ℝ}
      {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
      {t : (Fin d → ZMod L) × Fin d → ℂ}, 0 < a₀ → 0 < M → 0 ≤ θ →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir n) M → IsStaggeredMass L d M m →
      (∀ p, ‖β p‖ ≤ θ) → (∀ e, ‖t e‖ ≤ θ) →
      ∀ {x y : Fin d → ZMod L}, x ≠ y → ∀ p : (hypercubicTorus L d).Path x y,
        (∀ p' : (hypercubicTorus L d).Path x y, p.length ≤ p'.length) →
        staticEnergy (Λ := hypercubicTorus L d) μ hT (fun _ ↦ a₀) β (hypercubicSquares L d) m t
              (pairColour x y) -
            minMaxValue (fun _ ↦ basis n) μ
              (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
                (fun _ ↦ a₀) m)
              (system (hypercubicTorus L d) fun x ↦
                massiveMatter (specialUnitaryHom n) (m x)).physical 0 ∈
          Set.Icc ((1 - δ) * min (a₀ * fundamentalCasimir n * p.length) (2 * M))
            (min (a₀ * fundamentalCasimir n * p.length)
              (2 * M + 2 * (a₀ * fundamentalCasimir n) + 16 * Fintype.card n * d * θ)) := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : 0 < 256 * Real.exp 1 * Fintype.card n * d := by positivity
  refine ⟨min 1 δ / (256 * Real.exp 1 * Fintype.card n * d), div_pos (lt_min one_pos hδ) hK, ?_⟩
  intro L _ _ ι _ _ T hT μ _ _ _ a₀ M θ m β t ha hM hθ hθx hm hβ ht x y hxy p hp
  have hC : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  set Δ := min (a₀ * fundamentalCasimir n) M with hΔdef
  have hΔ : 0 < Δ := lt_min (by positivity) hM
  have h1 : 256 * Real.exp 1 * Fintype.card n * d * θ ≤ min 1 δ * Δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hK] at hθx
    linarith
  have h2 : 256 * Real.exp 1 * Fintype.card n * d * θ ≤ Δ :=
    h1.trans (mul_le_of_le_one_left hΔ.le (min_le_left _ _))
  have h3 : 64 * Real.exp 1 * Fintype.card n * d * θ / Δ ≤ δ := by
    rw [div_le_iff₀ hΔ]
    have h4 := h1.trans (mul_le_mul_of_nonneg_right (min_le_right 1 δ) hΔ.le)
    have h5 : 0 ≤ Real.exp 1 * Fintype.card n * d * θ := by positivity
    linarith
  obtain ⟨h4, h5⟩ := staticEnergy_staggered_mem_Icc hT μ hd ha hM hθ hm hβ ht h2 hxy p hp
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) ?_) h4, h5⟩
  exact le_min (by positivity) (by positivity)

end YangMills

end LGT

end
