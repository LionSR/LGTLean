/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FeshbachFourth
import LGTLean.Reduction.ParityOrders

/-!
# The loop method: the plaquette at fourth order, with an error bound

In the loop method of Zohar, Cirac and Reznik a heavy ancilla, held at a special vertex by an
energy penalty `Δ`, hops virtually around a plaquette through gauge-invariant link
interactions `ε (ψ†_{x+1} U_{x,x+1} ψ_x + h.c.)`, carrying the link operators along; the
closed loop generates the plaquette interaction. This file treats one ancilla on one plaquette
with vertices `ZMod 4`, the special vertex `0`, on a finite-dimensional space `E` (the position
of the ancilla tensored with the link space). The model is given by its hypotheses
(`LGT.LoopMethodBound.Plaquette`): orthogonal projections `p_x` onto the ancilla at vertex `x`,
pairwise orthogonal and summing to `1`, and the unitary hop `S` once around the plaquette in
the positive direction, `S p_x = p_{x+1} S`; on `ℂ⁴ ⊗ ℋ_links`,
`S = Σ_x |x+1⟩⟨x| ⊗ U_{x,x+1}`, and `S⁴` at the vertex `0` is the plaquette operator
`U_□ = U_{30} U_{23} U_{12} U_{01}`, with `S⁻⁴` its adjoint.

The Hamiltonian is `H = H₀ + V` with `H₀ = Δ (1 - p₀)` and `V = ε (S + S⁻¹)`; the low-energy
space is `K = ran p₀`, with reduced resolvent `R = Δ⁻¹ (1 - p₀)`. The parity
`Π = p₀ - p₁ + p₂ - p₃` anticommutes with `V` and commutes with `H₀` and `R`, and `p₀ Π = p₀`,
so the first and third orders vanish by `LGT.ParityOrders`. The terms of the fourth-order
effective Hamiltonian of `LGT.Feshbach.fourthOrder` are computed exactly:

* second order: `-P V R V P = -(2 ε² / Δ) p₀`, a constant on `K` (the ancilla hops to a
  neighbour and back);
* `P V R² V P = (2 ε² / Δ²) p₀`;
* connected fourth order: `-P V R V R V R V P = -(ε⁴ / Δ³) (p₀ (S⁴ + S⁻⁴) + 2 p₀)`, the two
  loops around the plaquette and the two paths to the opposite vertex and back;
* `H_eff = (-2 ε² / Δ + 2 ε⁴ / Δ³) - (ε⁴ / Δ³) (U_□ + U_□†)` on `K`.

With `‖V‖ ≤ 2 |ε|` and `8 |ε| ≤ Δ`, every eigenvalue `e` of `H` with `2 |e| ≤ Δ` lies within
`1024 |ε|⁵ / Δ⁴` of `-2 ε² / Δ + 2 ε⁴ / Δ³ - (ε⁴ / Δ³) ν` for an eigenvalue `ν` of the plaquette
operator `U_□ + U_□†` on `K`, and within `64 |ε|³ / Δ²` of the constant `-2 ε² / Δ`.

The effective Hamiltonian for the fermions of the source on the whole torus is
`LGT.LoopMethodSeries.loopMethod_torus` (`LGTLean.Examples.LoopMethodFock`). The bound of this file
is for a single ancilla on a single plaquette, with the hops as hypotheses on an abstract
finite-dimensional space rather than the fermionic ancillas of two species on every plaquette of the
source. This file proves the direction "eigenvalues of `H` are close to eigenvalues of `H_eff`";
both directions, with multiplicities and the error `O(ε⁶ / Δ⁵)`, are in `LGT.LoopMethodConverse`.
The source prints no coefficient; the coefficient `-ε⁴ / Δ³` and the constant are those of this
model. See `docs/paper-gaps/zcr16_penalty_second_order.tex`.

One ancilla on each of several plaquettes, with the cross terms between plaquettes cancelling
at fourth order, is treated in `LGT.LoopMethodLattice`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 2367–2379 (the loop method: heavy
ancillary fermions constrained to special vertices, virtual loops along plaquettes, "fourth-order
processes", "the perturbative series … contains only even orders") and the figure `loopfig`
(lines 2403–2412); the fourth-order Schrieffer–Wolff effective Hamiltonian, Bravyi, DiVincenzo
and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675.

## Main definitions

* `LGT.LoopMethodBound.Plaquette` — one ancilla on one plaquette.
* `LGT.LoopMethodBound.Plaquette.penalty`, `.hopping`, `.resolvent`, `.lowSpace`, `.parity`.
* `LGT.LoopMethodBound.Plaquette.plaquette` — `U_□ + U_□†` on the low-energy space.

## Main results

* `LGT.LoopMethodBound.Plaquette.effective_eq`, `.admixture_eq`, `.connectedFourth_eq`,
  `.fourthOrder_eq` — the terms of the effective Hamiltonian.
* `LGT.LoopMethodBound.Plaquette.fourthOrderOn_eq` — `H_eff = c - (ε⁴ / Δ³) (U_□ + U_□†)` on `K`.
* `LGT.LoopMethodBound.Plaquette.abs_sub_secondOrder_le` — the second order is a constant.
* `LGT.LoopMethodBound.Plaquette.exists_hasEigenvalue_plaquette` — the plaquette at fourth
  order, with an error `O(ε⁵ / Δ⁴)`.
-/

namespace LGT

namespace LoopMethodBound

open Feshbach ParityOrders Module.End

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **One ancilla on one plaquette.** The projections `proj x` onto the ancilla at the vertex
`x : ZMod 4` of the plaquette are symmetric, pairwise orthogonal and sum to `1`; `hop` is the
hop of the ancilla once in the positive direction, carrying the link operator of the link it
crosses, unitary with inverse `hopInv`, and moves the ancilla by one vertex. Source:
arXiv:1503.02312, lines 2367–2379 and the figure `loopfig`. -/
structure Plaquette (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- The projection onto the ancilla at the vertex `x`. -/
  proj : ZMod 4 → Module.End ℂ E
  /-- The hop in the positive direction, `Σ_x |x+1⟩⟨x| ⊗ U_{x,x+1}`. -/
  hop : Module.End ℂ E
  /-- The hop in the negative direction, the inverse and adjoint of `hop`. -/
  hopInv : Module.End ℂ E
  isSymmetric_proj : ∀ x, (proj x).IsSymmetric
  proj_mul_proj : ∀ x y, proj x * proj y = if x = y then proj x else 0
  sum_proj : ∑ x, proj x = 1
  inner_hop : ∀ u w, ⟪hop u, w⟫_ℂ = ⟪u, hopInv w⟫_ℂ
  hop_mul_hopInv : hop * hopInv = 1
  hopInv_mul_hop : hopInv * hop = 1
  hop_mul_proj : ∀ x, hop * proj x = proj (x + 1) * hop

namespace Plaquette

variable (L : Plaquette E)

/-! ### The algebra of the hops -/

theorem proj_mul_self (x : ZMod 4) : L.proj x * L.proj x = L.proj x := by
  rw [L.proj_mul_proj]
  simp

theorem proj_proj_apply (x : ZMod 4) (u : E) : L.proj x (L.proj x u) = L.proj x u := by
  rw [← Module.End.mul_apply, L.proj_mul_self]

theorem commute_proj (x y : ZMod 4) : Commute (L.proj x) (L.proj y) := by
  unfold Commute SemiconjBy
  rw [L.proj_mul_proj, L.proj_mul_proj]
  by_cases h : x = y
  · subst h
    rfl
  · simp [h, Ne.symm h]

theorem proj_mul_proj_mul (x y : ZMod 4) (X : Module.End ℂ E) :
    L.proj x * (L.proj y * X) = if x = y then L.proj x * X else 0 := by
  rw [← mul_assoc, L.proj_mul_proj]
  split_ifs <;> simp

theorem hop_mul_proj_mul (x : ZMod 4) (X : Module.End ℂ E) :
    L.hop * (L.proj x * X) = L.proj (x + 1) * (L.hop * X) := by
  rw [← mul_assoc, L.hop_mul_proj, mul_assoc]

theorem hopInv_mul_proj (x : ZMod 4) : L.hopInv * L.proj x = L.proj (x - 1) * L.hopInv := by
  have h := L.hop_mul_proj (x - 1)
  rw [sub_add_cancel] at h
  calc L.hopInv * L.proj x = L.hopInv * (L.proj x * L.hop) * L.hopInv := by
        rw [mul_assoc, mul_assoc, L.hop_mul_hopInv, mul_one]
    _ = L.proj (x - 1) * L.hopInv := by
        rw [← h, ← mul_assoc, L.hopInv_mul_hop, one_mul]

theorem hopInv_mul_proj_mul (x : ZMod 4) (X : Module.End ℂ E) :
    L.hopInv * (L.proj x * X) = L.proj (x - 1) * (L.hopInv * X) := by
  rw [← mul_assoc, L.hopInv_mul_proj, mul_assoc]

theorem hop_mul_hopInv_mul (X : Module.End ℂ E) : L.hop * (L.hopInv * X) = X := by
  rw [← mul_assoc, L.hop_mul_hopInv, one_mul]

theorem hopInv_mul_hop_mul (X : Module.End ℂ E) : L.hopInv * (L.hop * X) = X := by
  rw [← mul_assoc, L.hopInv_mul_hop, one_mul]

/-- `S⁴` commutes with the projections: four hops return the ancilla to its vertex. -/
theorem hop_pow_mul_proj (n : ℕ) (x : ZMod 4) :
    L.hop ^ n * L.proj x = L.proj (x + n) * L.hop ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, L.hop_mul_proj, ← mul_assoc, ih, mul_assoc]
    push_cast
    rw [add_assoc, add_comm 1 (n : ZMod 4)]

theorem hopInv_pow_mul_proj (n : ℕ) (x : ZMod 4) :
    L.hopInv ^ n * L.proj x = L.proj (x - n) * L.hopInv ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, L.hopInv_mul_proj, ← mul_assoc, ih, mul_assoc]
    push_cast
    rw [sub_sub, add_comm 1 (n : ZMod 4)]

theorem plaquetteOp_mul_proj :
    (L.hop ^ 4 + L.hopInv ^ 4) * L.proj 0 = L.proj 0 * (L.hop ^ 4 + L.hopInv ^ 4) := by
  have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
  rw [add_mul, mul_add, L.hop_pow_mul_proj, L.hopInv_pow_mul_proj, h4, add_zero, sub_zero]

/-- **Two hops**: `p₀ (S + S⁻¹) (1 - p₀) (S + S⁻¹) p₀ = 2 p₀`, the ancilla hops to one of the
two neighbours of `0` and back. -/
theorem proj_hops_two : L.proj 0 * ((L.hop + L.hopInv) * ((1 - L.proj 0) *
    ((L.hop + L.hopInv) * L.proj 0))) = L.proj 0 + L.proj 0 := by
  simp (config := {decide := true}) only [add_mul, mul_add, sub_mul, one_mul,
    L.hop_mul_proj, L.hopInv_mul_proj, L.hop_mul_proj_mul, L.hopInv_mul_proj_mul,
    L.proj_mul_proj, L.proj_mul_proj_mul, L.hop_mul_hopInv, L.hopInv_mul_hop, mul_one, sub_zero,
    add_zero, zero_add, sub_self, ite_true, ite_false]

/-- `p₀ (S + S⁻¹) (1 - p₀)² (S + S⁻¹) p₀ = 2 p₀`. -/
theorem proj_hops_two' : L.proj 0 * ((L.hop + L.hopInv) * ((1 - L.proj 0) * ((1 - L.proj 0) *
    ((L.hop + L.hopInv) * L.proj 0)))) = L.proj 0 + L.proj 0 := by
  simp (config := {decide := true}) only [add_mul, mul_add, sub_mul, one_mul,
    L.hop_mul_proj, L.hopInv_mul_proj, L.hop_mul_proj_mul, L.hopInv_mul_proj_mul,
    L.proj_mul_proj, L.proj_mul_proj_mul, L.hop_mul_hopInv, L.hopInv_mul_hop, mul_one, sub_zero,
    add_zero, zero_add, sub_self, ite_true, ite_false]

/-- **Four hops**: `p₀ (S + S⁻¹) [(1 - p₀) (S + S⁻¹)]³ p₀ = p₀ (S⁴ + S⁻⁴) + 2 p₀`: the two
loops around the plaquette, and the two paths to the opposite vertex and back. Source:
arXiv:1503.02312, lines 2367–2379 and the figure `loopfig`. -/
theorem proj_hops_four : L.proj 0 * ((L.hop + L.hopInv) * ((1 - L.proj 0) *
    ((L.hop + L.hopInv) * ((1 - L.proj 0) * ((L.hop + L.hopInv) * ((1 - L.proj 0) *
    ((L.hop + L.hopInv) * L.proj 0))))))) =
      L.proj 0 * (L.hop ^ 4 + L.hopInv ^ 4) + (L.proj 0 + L.proj 0) := by
  have h4 : ∀ X : Module.End ℂ E, X ^ 4 = X * (X * (X * X)) := fun X ↦ by
    rw [pow_succ, pow_succ, pow_succ, pow_one, mul_assoc, mul_assoc]
  rw [h4, h4]
  simp (config := {decide := true}) only [add_mul, mul_add, sub_mul, mul_sub, one_mul,
    L.hop_mul_proj, L.hopInv_mul_proj, L.hop_mul_proj_mul, L.hopInv_mul_proj_mul,
    L.proj_mul_proj, L.proj_mul_proj_mul, L.hop_mul_hopInv_mul, L.hopInv_mul_hop_mul,
    L.hop_mul_hopInv, L.hopInv_mul_hop, mul_one, sub_zero, add_zero, zero_add, sub_self,
    ite_true, ite_false]
  abel

/-- **One hop**: `p₀ (S + S⁻¹) p₀ = 0`. -/
theorem proj_hops_one : L.proj 0 * ((L.hop + L.hopInv) * L.proj 0) = 0 := by
  simp (config := {decide := true}) only [add_mul, mul_add, L.hop_mul_proj, L.hopInv_mul_proj,
    L.proj_mul_proj_mul, ite_false, add_zero]

/-- **Two hops without the projection in between**: `p₀ (S + S⁻¹)² p₀ = 2 p₀`. -/
theorem proj_hops_two_full : L.proj 0 * ((L.hop + L.hopInv) * ((L.hop + L.hopInv) *
    L.proj 0)) = L.proj 0 + L.proj 0 := by
  simp (config := {decide := true}) only [add_mul, mul_add, L.hop_mul_proj, L.hopInv_mul_proj,
    L.hop_mul_proj_mul, L.hopInv_mul_proj_mul, L.proj_mul_proj, L.proj_mul_proj_mul,
    L.hop_mul_hopInv, L.hopInv_mul_hop, mul_one, add_zero, zero_add, ite_true, ite_false]

/-- **Four hops without the projections in between**:
`p₀ (S + S⁻¹)⁴ p₀ = p₀ (S⁴ + S⁻⁴) + 6 p₀`: the two loops around the plaquette and the six
closed paths that retrace their steps. -/
theorem proj_hops_four_full : L.proj 0 * ((L.hop + L.hopInv) * ((L.hop + L.hopInv) *
    ((L.hop + L.hopInv) * ((L.hop + L.hopInv) * L.proj 0)))) =
      L.proj 0 * (L.hop ^ 4 + L.hopInv ^ 4) + 6 • L.proj 0 := by
  have h4 : ∀ X : Module.End ℂ E, X ^ 4 = X * (X * (X * X)) := fun X ↦ by
    rw [pow_succ, pow_succ, pow_succ, pow_one, mul_assoc, mul_assoc]
  rw [h4, h4]
  simp (config := {decide := true}) only [add_mul, mul_add, L.hop_mul_proj, L.hopInv_mul_proj,
    L.hop_mul_proj_mul, L.hopInv_mul_proj_mul, L.proj_mul_proj, L.proj_mul_proj_mul,
    L.hop_mul_hopInv_mul, L.hopInv_mul_hop_mul, L.hop_mul_hopInv, L.hopInv_mul_hop, mul_one,
    add_zero, zero_add, ite_true, ite_false]
  abel

/-! ### The model -/

/-- The penalty `H₀ = Δ (1 - p₀)`: the ancilla costs `Δ` away from the special vertex. Source:
arXiv:1503.02312, lines 2367–2372 ("constrained to populate only some special vertices"). -/
noncomputable def penalty (Δ : ℝ) : Module.End ℂ E :=
  (Δ : ℂ) • (1 - L.proj 0)

/-- The gauge-invariant hopping `V = ε (S + S⁻¹)` of the ancilla around the plaquette. Source:
arXiv:1503.02312, lines 2367–2372 (the on-link interactions `eq:gip`). -/
noncomputable def hopping (ε : ℝ) : Module.End ℂ E :=
  (ε : ℂ) • (L.hop + L.hopInv)

/-- The reduced resolvent `R = Δ⁻¹ (1 - p₀)` of the penalty. -/
noncomputable def resolvent (Δ : ℝ) : Module.End ℂ E :=
  (Δ : ℂ)⁻¹ • (1 - L.proj 0)

/-- The low-energy space `K = ran p₀`: the ancilla at the special vertex. -/
def lowSpace : Submodule ℂ E :=
  LinearMap.range (L.proj 0)

/-- The parity `Π = p₀ - p₁ + p₂ - p₃` of the sublattice occupied by the ancilla. Source:
arXiv:1503.02312, lines 2373–2379. -/
def parity : Module.End ℂ E :=
  L.proj 0 - L.proj 1 + L.proj 2 - L.proj 3

theorem mem_lowSpace {u : E} : u ∈ L.lowSpace ↔ L.proj 0 u = u :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ L.proj_proj_apply 0 y, fun h ↦ ⟨u, h⟩⟩

theorem starProjection_lowSpace [L.lowSpace.HasOrthogonalProjection] (u : E) :
    L.lowSpace.starProjection u = L.proj 0 u := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨u, rfl⟩ fun w hw ↦ ?_
  obtain ⟨y, rfl⟩ := hw
  rw [← L.isSymmetric_proj 0, map_sub, L.proj_proj_apply, sub_self, inner_zero_left]

theorem coe_starProjection_lowSpace [L.lowSpace.HasOrthogonalProjection] :
    (L.lowSpace.starProjection : E →ₗ[ℂ] E) = L.proj 0 :=
  LinearMap.ext L.starProjection_lowSpace

theorem proj_apply_of_mem_orthogonal [L.lowSpace.HasOrthogonalProjection] {u : E}
    (hu : u ∈ L.lowSpaceᗮ) : L.proj 0 u = 0 := by
  rw [← L.starProjection_lowSpace]
  exact (L.lowSpace.starProjection_apply_eq_zero_iff).mpr hu

theorem isSymmetric_penalty (Δ : ℝ) : (L.penalty Δ).IsSymmetric :=
  (LinearMap.IsSymmetric.one.sub (L.isSymmetric_proj 0)).smul (by simp)

theorem penalty_apply_of_mem (Δ : ℝ) {u : E} (hu : u ∈ L.lowSpace) : L.penalty Δ u = 0 := by
  rw [penalty, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply,
    L.mem_lowSpace.mp hu, sub_self, smul_zero]

/-- **The gap of the penalty**: `H₀ = Δ` on `Kᗮ`. -/
theorem gap_penalty [L.lowSpace.HasOrthogonalProjection] (Δ : ℝ) :
    ∀ u ∈ L.lowSpaceᗮ, Δ * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, L.penalty Δ u⟫_ℂ := by
  intro u hu
  rw [penalty, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply,
    L.proj_apply_of_mem_orthogonal hu, sub_zero, inner_smul_right, inner_self_eq_norm_sq_to_K]
  apply le_of_eq
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, mul_eq_mul_left_iff]
  left
  norm_cast

theorem inner_hopInv (u w : E) : ⟪L.hopInv u, w⟫_ℂ = ⟪u, L.hop w⟫_ℂ := by
  rw [← inner_conj_symm (𝕜 := ℂ) (L.hopInv u) w, ← L.inner_hop w u, inner_conj_symm]

theorem isSymmetric_hopping (ε : ℝ) : (L.hopping ε).IsSymmetric := by
  refine LinearMap.IsSymmetric.smul (by simp) fun u w ↦ ?_
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, L.inner_hop,
    L.inner_hopInv, add_comm]

theorem norm_hop_apply (u : E) : ‖L.hop u‖ = ‖u‖ := by
  have h : ⟪L.hop u, L.hop u⟫_ℂ = ⟪u, u⟫_ℂ := by
    rw [L.inner_hop, ← Module.End.mul_apply, L.hopInv_mul_hop, Module.End.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖L.hop u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'

theorem norm_hopInv_apply (u : E) : ‖L.hopInv u‖ = ‖u‖ := by
  rw [← L.norm_hop_apply, ← Module.End.mul_apply, L.hop_mul_hopInv, Module.End.one_apply]

/-- `‖V u‖ ≤ 2 |ε| ‖u‖`. -/
theorem norm_hopping_apply_le (ε : ℝ) (u : E) : ‖L.hopping ε u‖ ≤ 2 * |ε| * ‖u‖ := by
  rw [hopping, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    LinearMap.add_apply]
  have := norm_add_le (L.hop u) (L.hopInv u)
  rw [L.norm_hop_apply, L.norm_hopInv_apply] at this
  nlinarith [abs_nonneg ε]

/-- **The reduced resolvent**: `R u ∈ Kᗮ` and `H₀ R u = u - P u`. -/
theorem resolvent_spec [L.lowSpace.HasOrthogonalProjection] {Δ : ℝ} (hΔ : Δ ≠ 0) (u : E) :
    L.resolvent Δ u ∈ L.lowSpaceᗮ ∧
      L.penalty Δ (L.resolvent Δ u) = u - L.lowSpace.starProjection u := by
  have hq : L.proj 0 (u - L.proj 0 u) = 0 := by rw [map_sub, L.proj_proj_apply, sub_self]
  have hR : L.resolvent Δ u = (Δ : ℂ)⁻¹ • (u - L.proj 0 u) := rfl
  refine ⟨?_, ?_⟩
  · rw [hR]
    refine Submodule.smul_mem _ _ ((Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_)
    rw [← L.mem_lowSpace.mp hw, L.isSymmetric_proj 0, hq, inner_zero_right]
  · rw [hR, penalty, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, map_smul,
      hq, smul_zero, sub_zero, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hΔ),
      one_smul, L.starProjection_lowSpace]

/-! ### The parity -/

theorem parity_mul_hop : L.parity * L.hop = -(L.hop * L.parity) := by
  have h : ∀ x : ZMod 4, L.proj (x + 1) * L.hop = L.hop * L.proj x := fun x ↦
    (L.hop_mul_proj x).symm
  have h0 := h 3
  have h1 := h 0
  have h2 := h 1
  have h3 := h 2
  rw [show (3 : ZMod 4) + 1 = 0 by decide] at h0
  rw [show (0 : ZMod 4) + 1 = 1 by decide] at h1
  rw [show (1 : ZMod 4) + 1 = 2 by decide] at h2
  rw [show (2 : ZMod 4) + 1 = 3 by decide] at h3
  simp only [parity, sub_mul, add_mul, mul_sub, mul_add, h0, h1, h2, h3]
  abel

theorem parity_mul_hopInv : L.parity * L.hopInv = -(L.hopInv * L.parity) := by
  have h : ∀ x : ZMod 4, L.proj (x - 1) * L.hopInv = L.hopInv * L.proj x := fun x ↦
    (L.hopInv_mul_proj x).symm
  have h0 := h 1
  have h1 := h 2
  have h2 := h 3
  have h3 := h 0
  rw [show (1 : ZMod 4) - 1 = 0 by decide] at h0
  rw [show (2 : ZMod 4) - 1 = 1 by decide] at h1
  rw [show (3 : ZMod 4) - 1 = 2 by decide] at h2
  rw [show (0 : ZMod 4) - 1 = 3 by decide] at h3
  simp only [parity, sub_mul, add_mul, mul_sub, mul_add, h0, h1, h2, h3]
  abel

/-- **A hop anticommutes with the parity.** Source: arXiv:1503.02312, lines 2373–2379. -/
theorem antiCommute_hopping (ε : ℝ) : AntiCommute L.parity (L.hopping ε) := by
  unfold AntiCommute hopping
  rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]
  congr 1
  rw [mul_add, add_mul, L.parity_mul_hop, L.parity_mul_hopInv, neg_add]

theorem commute_parity_proj (x : ZMod 4) : Commute L.parity (L.proj x) := by
  unfold parity
  exact ((((L.commute_proj 0 x).sub_left (L.commute_proj 1 x)).add_left
    (L.commute_proj 2 x)).sub_left (L.commute_proj 3 x))

/-- The resolvent commutes with the parity. -/
theorem commute_resolvent (Δ : ℝ) : Commute L.parity (L.resolvent Δ) :=
  ((Commute.one_right _).sub_right (L.commute_parity_proj 0)).smul_right _

theorem proj_mul_parity : L.proj 0 * L.parity = L.proj 0 := by
  simp (config := {decide := true}) only [parity, mul_add, mul_sub, L.proj_mul_proj, ite_true,
    ite_false, sub_zero, add_zero]

theorem parity_mul_proj : L.parity * L.proj 0 = L.proj 0 := by
  rw [(L.commute_parity_proj 0).eq, L.proj_mul_parity]

/-- **The odd orders vanish**: `p₀ X p₀ = 0` for `X` anticommuting with the parity. Source:
arXiv:1503.02312, lines 2373–2379. -/
theorem proj_mul_proj_eq_zero {X : Module.End ℂ E} (hX : AntiCommute L.parity X) :
    L.proj 0 * X * L.proj 0 = 0 := by
  have h2 : (2 : Module.End ℂ E) = (2 : ℂ) • 1 := by rw [two_smul, one_add_one_eq_two]
  have : Invertible (2 : Module.End ℂ E) := by
    refine ⟨(1 / 2 : ℂ) • 1, ?_, ?_⟩ <;> rw [h2, smul_mul_smul_comm, one_mul] <;> norm_num
  exact ParityOrders.proj_mul_proj_eq_zero L.proj_mul_parity L.parity_mul_proj hX

/-- First order: `P V P = 0`. -/
theorem firstOrder_eq_zero [L.lowSpace.HasOrthogonalProjection] (ε : ℝ) :
    ∀ u ∈ L.lowSpace, L.lowSpace.starProjection (L.hopping ε u) = 0 := by
  intro u hu
  rw [L.starProjection_lowSpace, ← L.mem_lowSpace.mp hu, ← Module.End.mul_apply,
    ← Module.End.mul_apply, L.proj_mul_proj_eq_zero (L.antiCommute_hopping ε),
    LinearMap.zero_apply]

/-- Third order: `P V R V R V P = 0`. -/
theorem thirdOrder_eq_zero [L.lowSpace.HasOrthogonalProjection] (Δ ε : ℝ) :
    ∀ u ∈ L.lowSpace, L.lowSpace.starProjection (L.hopping ε (L.resolvent Δ (L.hopping ε
      (L.resolvent Δ (L.hopping ε u))))) = 0 := by
  intro u hu
  have hV := L.antiCommute_hopping ε
  have hR := L.commute_resolvent Δ
  have hX : AntiCommute L.parity (L.hopping ε * L.resolvent Δ * L.hopping ε * L.resolvent Δ *
      L.hopping ε) :=
    AntiCommute.commute_mul ((hV.mul_commute hR).mul hV |>.mul_right hR) hV
  have h := congrArg (fun X : Module.End ℂ E ↦ X u) (L.proj_mul_proj_eq_zero hX)
  simp only [Module.End.mul_apply, LinearMap.zero_apply, L.mem_lowSpace.mp hu] at h
  rw [L.starProjection_lowSpace, h]

/-! ### The effective Hamiltonian -/

variable [L.lowSpace.HasOrthogonalProjection]

/-- **The second order is a constant**: `-P V R V P = -(2 ε² / Δ) p₀`. Source:
arXiv:1503.02312, lines 2373–2379 (the second order does not produce the plaquette). -/
theorem effective_eq (Δ ε : ℝ) :
    effective L.lowSpace (L.hopping ε) (L.resolvent Δ) =
      (-(2 * (ε : ℂ) ^ 2 / Δ)) • L.proj 0 := by
  change -((L.lowSpace.starProjection : E →ₗ[ℂ] E) * (L.hopping ε * (L.resolvent Δ *
    (L.hopping ε * (L.lowSpace.starProjection : E →ₗ[ℂ] E))))) = _
  rw [coe_starProjection_lowSpace, hopping, resolvent]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, L.proj_hops_two]
  module

/-- `P V R² V P = (2 ε² / Δ²) p₀`. -/
theorem admixture_eq (Δ ε : ℝ) :
    admixture L.lowSpace (L.hopping ε) (L.resolvent Δ) = (2 * (ε : ℂ) ^ 2 / Δ ^ 2) • L.proj 0 := by
  change (L.lowSpace.starProjection : E →ₗ[ℂ] E) * (L.hopping ε * (L.resolvent Δ *
    (L.resolvent Δ * (L.hopping ε * (L.lowSpace.starProjection : E →ₗ[ℂ] E))))) = _
  rw [coe_starProjection_lowSpace, hopping, resolvent]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, L.proj_hops_two']
  module

/-- **The connected fourth order contains the plaquette**:
`-P V R V R V R V P = -(ε⁴ / Δ³) (p₀ (S⁴ + S⁻⁴) + 2 p₀)`. Source: arXiv:1503.02312,
lines 2367–2379 and the figure `loopfig` (virtual loops of the ancilla along the plaquette). -/
theorem connectedFourth_eq (Δ ε : ℝ) :
    connectedFourth L.lowSpace (L.hopping ε) (L.resolvent Δ) =
      -(((ε : ℂ) ^ 4 / Δ ^ 3) • (L.proj 0 * (L.hop ^ 4 + L.hopInv ^ 4) + (2 : ℂ) • L.proj 0)) := by
  change -((L.lowSpace.starProjection : E →ₗ[ℂ] E) * (L.hopping ε * (L.resolvent Δ *
    (L.hopping ε * (L.resolvent Δ * (L.hopping ε * (L.resolvent Δ * (L.hopping ε *
    (L.lowSpace.starProjection : E →ₗ[ℂ] E))))))))) = _
  rw [coe_starProjection_lowSpace, hopping, resolvent]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, L.proj_hops_four]
  module

/-- **The fourth-order effective Hamiltonian of the loop method**:
`H_eff = (-2 ε² / Δ + 2 ε⁴ / Δ³) p₀ - (ε⁴ / Δ³) p₀ (S⁴ + S⁻⁴)`. Source: arXiv:1503.02312,
lines 2367–2379; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem fourthOrder_eq (Δ ε : ℝ) :
    fourthOrder L.lowSpace (L.hopping ε) (L.resolvent Δ) =
      (-(2 * (ε : ℂ) ^ 2 / Δ) + 2 * (ε : ℂ) ^ 4 / Δ ^ 3) • L.proj 0 -
        ((ε : ℂ) ^ 4 / Δ ^ 3) • (L.proj 0 * (L.hop ^ 4 + L.hopInv ^ 4)) := by
  rw [fourthOrder, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, L.effective_eq,
    L.admixture_eq, L.connectedFourth_eq]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, L.proj_mul_self]
  module

/-- `U_□ + U_□†`, the plaquette operator `S⁴ + S⁻⁴` on the low-energy space. Source:
arXiv:1503.02312, lines 2367–2379 (the plaquette interactions). -/
noncomputable def plaquette : L.lowSpace →ₗ[ℂ] L.lowSpace :=
  (L.hop ^ 4 + L.hopInv ^ 4).restrict fun u hu ↦ by
    rw [mem_lowSpace] at hu ⊢
    rw [← Module.End.mul_apply, ← plaquetteOp_mul_proj, Module.End.mul_apply, hu]

/-- **On the low-energy space, `H_eff = c - (ε⁴ / Δ³) (U_□ + U_□†)`** with
`c = -2 ε² / Δ + 2 ε⁴ / Δ³`. Source: arXiv:1503.02312, lines 2367–2379. -/
theorem fourthOrderOn_eq (Δ ε : ℝ) :
    fourthOrderOn L.lowSpace (L.hopping ε) (L.resolvent Δ) =
      (-(2 * (ε : ℂ) ^ 2 / Δ) + 2 * (ε : ℂ) ^ 4 / Δ ^ 3) • 1 -
        ((ε : ℂ) ^ 4 / Δ ^ 3) • L.plaquette := by
  ext φ
  have hφ := L.mem_lowSpace.mp φ.property
  have hP := L.mem_lowSpace.mp (L.plaquette φ).property
  change fourthOrder L.lowSpace (L.hopping ε) (L.resolvent Δ) φ = _
  rw [L.fourthOrder_eq]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, hφ,
    Submodule.coe_sub, Submodule.coe_smul, Module.End.one_apply]
  congr 2

/-! ### The bounds -/

variable [FiniteDimensional ℂ E]

/-- **The second order of the loop method is a constant**: if `8 |ε| ≤ Δ`, every eigenvalue
`e` of `H₀ + V` with `2 |e| ≤ Δ` is within `64 |ε|³ / Δ²` of `-2 ε² / Δ`. Source:
arXiv:1503.02312, lines 2373–2379 (the fourth order is the second-leading one);
Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_sub_secondOrder_le {Δ ε : ℝ} (hΔ : 0 < Δ) (h8 : 8 * |ε| ≤ Δ) {e : ℝ}
    (he : 2 * |e| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : (L.penalty Δ + L.hopping ε) ψ = (e : ℂ) • ψ) :
    |e - -(2 * ε ^ 2 / Δ)| ≤ 64 * |ε| ^ 3 / Δ ^ 2 := by
  have hR : ∀ x ∈ L.lowSpace, L.resolvent Δ (L.hopping ε x) ∈ L.lowSpaceᗮ ∧
      L.penalty Δ (L.resolvent Δ (L.hopping ε x)) = L.hopping ε x := fun x hx ↦
    ⟨(L.resolvent_spec hΔ.ne' _).1, by
      rw [(L.resolvent_spec hΔ.ne' _).2, L.firstOrder_eq_zero ε x hx, sub_zero]⟩
  obtain ⟨μ, hμ, hle⟩ := exists_hasEigenvalue_effectiveOn (L.isSymmetric_penalty Δ)
    (fun x hx ↦ L.penalty_apply_of_mem Δ hx) hΔ (L.gap_penalty Δ) (L.isSymmetric_hopping ε)
    (by positivity) (L.norm_hopping_apply_le ε) (by linarith) hR he hψ0 hψ
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hxe := mem_eigenspace_iff.mp hx.1
  have hc : (μ : ℂ) = -(2 * (ε : ℂ) ^ 2 / Δ) := by
    have h1 : (effectiveOn L.lowSpace (L.hopping ε) (L.resolvent Δ) x : E) =
        (-(2 * (ε : ℂ) ^ 2 / Δ)) • (x : E) := by
      change effective L.lowSpace (L.hopping ε) (L.resolvent Δ) x = _
      rw [L.effective_eq, LinearMap.smul_apply, L.mem_lowSpace.mp x.property]
    rw [hxe, Submodule.coe_smul] at h1
    exact smul_left_injective ℂ (fun h ↦ hx.2 (Subtype.ext h)) h1
  have hμ' : μ = -(2 * ε ^ 2 / Δ) := by exact_mod_cast hc
  rw [← hμ']
  refine hle.trans_eq ?_
  rw [mul_pow]
  ring

/-- **The plaquette at fourth order.** If `ε ≠ 0` and `8 |ε| ≤ Δ`, every eigenvalue `e` of
`H₀ + V` with `2 |e| ≤ Δ` lies within `1024 |ε|⁵ / Δ⁴` of `-2 ε² / Δ + 2 ε⁴ / Δ³ - (ε⁴ / Δ³) ν`
for an eigenvalue `ν` of the plaquette operator `U_□ + U_□†` on the low-energy space. Source:
arXiv:1503.02312, lines 2367–2379 (the plaquette interactions as fourth-order processes, the
odd orders vanishing); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_plaquette {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : ε ≠ 0) (h8 : 8 * |ε| ≤ Δ)
    {e : ℝ} (he : 2 * |e| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : (L.penalty Δ + L.hopping ε) ψ = (e : ℂ) • ψ) :
    ∃ ν : ℝ, HasEigenvalue L.plaquette ν ∧
      |e - (-(2 * ε ^ 2 / Δ) + 2 * ε ^ 4 / Δ ^ 3 - ε ^ 4 / Δ ^ 3 * ν)| ≤
        1024 * |ε| ^ 5 / Δ ^ 4 := by
  obtain ⟨μ, hμ, hle⟩ := exists_hasEigenvalue_fourthOrderOn (L.isSymmetric_penalty Δ)
    (fun x hx ↦ L.penalty_apply_of_mem Δ hx) hΔ (L.gap_penalty Δ) (L.isSymmetric_hopping ε)
    (by positivity) (L.norm_hopping_apply_le ε) (by linarith) (L.resolvent_spec hΔ.ne')
    (L.firstOrder_eq_zero ε) (L.thirdOrder_eq_zero Δ ε) he hψ0 hψ
  set c : ℝ := -(2 * ε ^ 2 / Δ) + 2 * ε ^ 4 / Δ ^ 3
  set b : ℝ := ε ^ 4 / Δ ^ 3
  have hb : b ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hxe := mem_eigenspace_iff.mp hx.1
  rw [L.fourthOrderOn_eq] at hxe
  refine ⟨(c - μ) / b, hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr ?_, hx.2⟩, ?_⟩
  · have h : ((b : ℝ) : ℂ) • L.plaquette x = ((c : ℝ) : ℂ) • x - (μ : ℂ) • x := by
      rw [← hxe]
      simp only [c, b, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      push_cast
      abel
    have hb' : ((b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    rw [← sub_smul] at h
    calc L.plaquette x = ((b : ℝ) : ℂ)⁻¹ • (((b : ℝ) : ℂ) • L.plaquette x) := by
          rw [smul_smul, inv_mul_cancel₀ hb', one_smul]
      _ = (((c - μ) / b : ℝ) : ℂ) • x := by
          rw [h, smul_smul]
          push_cast
          congr 1
          field_simp
  · have e1 : c - b * ((c - μ) / b) = μ := by field_simp; ring
    rw [show -(2 * ε ^ 2 / Δ) + 2 * ε ^ 4 / Δ ^ 3 - ε ^ 4 / Δ ^ 3 * ((c - μ) / b) = μ from e1]
    refine hle.trans_eq ?_
    rw [mul_pow]
    ring

end Plaquette

end LoopMethodBound

end LGT
