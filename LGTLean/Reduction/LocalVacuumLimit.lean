/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantNet
import LGTLean.Net.InvariantSector
import LGTLean.Net.LocalCore
import LGTLean.Reduction.BandLocality
import LGTLean.Reduction.LocalStability
import LGTLean.Reduction.SectorPerturbation

/-!
# The limit of ground states with couplings in growing regions

Let `𝔄` be a net of local algebras in the bounded operators on `ℓ²(X)`, for example the net of the
gauge-invariant even operators of an infinite lattice, `d` an unbounded on-site term and `h_k`
infinitely many bounded local terms, with the dynamics `τ_t` in infinite volume
(`LGT.limitDynamics`). For finite sets `F_n` of terms that exhaust all terms let `u_n` be a ground
state of `d + Σ_{k ∈ F_n} h_k` in a sector with a gap of at least `m`
(`LGT.FluxTail.IsSectorGroundState`), where the sector contains the vectors `A u_n` for local `A`
and large `n`, and let the mean values of the operators of a region converge **uniformly on the
operators of norm one** (`LGT.IsLocalVacuumSequence`). Then

* the mean values converge to a state `ω` of the C*-algebra of the net
  (`LGT.IsLocalVacuumSequence.exists_state`), with the same error for the operators of a region
  (`LGT.IsLocalVacuumSequence.norm_state_sub_le`);
* the `u_n` are vacua that converge to `ω` in the sense of `ManyBody.IsVacuumLimit`
  (`LGT.IsLocalVacuumSequence.isVacuumLimit`), so that `ω` is invariant under `τ`;
* the pairs `(O, [H, O])` of the operators `O` with a bounded commutator with the formal Hamiltonian
  (`LGT.boundedCommutators`) are a symmetric relation in the Hilbert space of `ω`, with a dense
  domain (`LGT.IsLocalVacuumSequence.isSymmetricRelation`);
* **`τ` is implemented in the Hilbert space of `ω` by a strongly continuous unitary group whose
  generator has `0` as a simple eigenvalue and the rest of its spectrum in `[m, ∞)`**
  (`LGT.IsLocalVacuumSequence.isGappedOperator`). So `ω` is a ground state of `τ` with a gap.

*Proof of the density.* Because of the uniform convergence `ω` is on every region a limit in the
norm of vector states. So the vector of `A - χ A χ` is small in the Hilbert space of `ω`, where `χ`
is the projection on the local energies of at most `M`, for large `M`, and `χ A χ` has a bounded
commutator with `d`.

The configurations `X` may be uncountable.
-/

open Filter Finset ManyBody MeasureTheory Topology
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace LGT

open FluxTail UniformTrotter LocalNet

variable {X V K : Type*}

/-! ### The unitary group -/

section Flow

variable {d : X → ℝ} {W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hW : IsSelfAdjoint W)

variable (d) in
/-- The unitary group `e^{-it(d + W)}` of an unbounded diagonal term and a bounded operator. -/
def propagatorFlow : UnitaryFlow ℓ²(X, ℂ) where
  toFun t := (propagator d hW t).toLinearIsometry
  map_zero' x := by
    change propagator d hW 0 x = x
    rw [propagator_zero]
  map_add' s t x := propagator_add d hW s t x
  continuous' x := continuous_propagator d hW x

theorem propagatorFlow_apply (t : ℝ) (x : ℓ²(X, ℂ)) :
    propagatorFlow d hW t x = propagator d hW t x := rfl

/-- The evolution of the operators. -/
theorem conj_propagatorFlow (t : ℝ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    (propagatorFlow d hW).conj t A = heisenberg d hW t A :=
  ContinuousLinearMap.ext fun x ↦ by
    rw [UnitaryFlow.conj_apply, heisenberg_apply_apply]
    rfl

/-- **The domain of the generator is the domain of `d`.** -/
theorem mem_generator_propagatorFlow {x y : ℓ²(X, ℂ)} :
    (x, y) ∈ (propagatorFlow d hW).generator.graph ↔ ∀ k, y k = d k * x k + W x k := by
  rw [UnitaryFlow.mem_graph_generator, UnitaryFlow.mem_generatorGraph]
  refine ⟨fun h ↦ eq_domain_of_hasDerivAt_propagator hW h, fun h ↦ ?_⟩
  have h1 := hasDerivAt_propagator hW h 0
  rwa [propagator_zero] at h1

/-- The generator with the energy `e` subtracted. -/
theorem mem_generator_rotate_propagatorFlow {x y : ℓ²(X, ℂ)} {e : ℝ} :
    (x, y) ∈ ((propagatorFlow d hW).rotate e).generator.graph ↔
      ∀ k, y k = d k * x k + W x k - e * x k := by
  have h0 : ∀ {z : ℓ²(X, ℂ)}, (x, z) ∈ (propagatorFlow d hW).generator.graph →
      (x, z - (e : ℂ) • x) ∈ ((propagatorFlow d hW).rotate e).generator.graph :=
    fun h ↦ UnitaryFlow.mem_generator_graph_rotate e h
  constructor
  · intro h k
    have h1 := UnitaryFlow.mem_generator_graph_of_rotate e h
    have h2 := (mem_generator_propagatorFlow hW).1 h1 k
    rw [← h2, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      add_sub_cancel_right]
  · intro h
    have h1 : (x, y + (e : ℂ) • x) ∈ (propagatorFlow d hW).generator.graph :=
      (mem_generator_propagatorFlow hW).2 fun k ↦ by
        rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h k,
          sub_add_cancel]
    have h2 := h0 h1
    rwa [add_sub_cancel_right] at h2

/-- **The gap of a sector as a condition on the correlation functions** of the vectors of the
sector. -/
theorem FluxTail.IsSectorGroundState.im_gapIntegral_nonpos {P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {ψ : ℓ²(X, ℂ)} {e m : ℝ} (h : IsSectorGroundState P d W ψ e m) (hP : IsSector P d)
    (hPW : Commute P W) {x : ℓ²(X, ℂ)} (hx : P x = x) :
    (((propagatorFlow d hW).rotate e).gapIntegral m (x - ⟪ψ, x⟫_ℂ • ψ)).im ≤ 0 := by
  set U := (propagatorFlow d hW).rotate e with hU
  set F : Submodule ℂ ℓ²(X, ℂ) := LinearMap.ker ((P - 1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) with hF
  have hmem : ∀ y, y ∈ F ↔ P y = y := fun y ↦ by
    rw [hF, LinearMap.mem_ker]
    exact sub_eq_zero
  have hcl : IsClosed (F : Set ℓ²(X, ℂ)) := (P - 1).isClosed_ker
  have : CompleteSpace F := hcl.completeSpace_coe
  have hpres : U.Preserves F := fun t y hy ↦ by
    rw [hmem] at hy ⊢
    rw [hU, UnitaryFlow.rotate_apply, map_smul, propagatorFlow_apply, hP.propagator_apply hW hPW,
      hy]
  have h0 : (ψ, 0) ∈ U.generator.graph := (mem_generator_rotate_propagatorFlow hW).2 fun k ↦ by
    rw [h.eigen k, sub_self]
    rfl
  have h1 := UnitaryFlow.im_nonpos_of_gap (V := UnitaryFlow.restrict hpres) (Δ := m)
    (Ω := ⟨ψ, (hmem ψ).2 h.apply_eq⟩) h.norm_eq_one
    ((UnitaryFlow.mem_generator_graph_restrict hpres).2 h0) (fun y z hyz ↦ ?_) ⟨x, (hmem x).2 hx⟩
  · rwa [UnitaryFlow.gapIntegral_restrict] at h1
  replace hyz := (UnitaryFlow.mem_generator_graph_restrict hpres).1 hyz
  obtain ⟨y, hy⟩ := y
  obtain ⟨z, hz⟩ := z
  change m * (‖y‖ ^ 2 - ‖⟪ψ, y⟫_ℂ‖ ^ 2) ≤ (⟪y, z⟫_ℂ).re
  change (y, z) ∈ U.generator.graph at hyz
  set c := ⟪ψ, y⟫_ℂ with hc
  set w := y - c • ψ with hw
  have hψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  have h2 : ⟪ψ, w⟫_ℂ = 0 := by rw [hw, inner_sub_right, inner_smul_right, hψ, mul_one, sub_self]
  have h2' : ⟪w, ψ⟫_ℂ = 0 := by rw [← inner_conj_symm, h2, map_zero]
  have h3 : ⟪ψ, z⟫_ℂ = 0 := by
    rw [← UnitaryFlow.inner_comm_of_mem_graph hyz h0, inner_zero_left]
  have h4 := (mem_generator_rotate_propagatorFlow hW).1 hyz
  have h5 := h.gap w (z + (e : ℂ) • w) (by rw [hw, map_sub, map_smul, (hmem y).1 hy, h.apply_eq])
    h2 fun k ↦ by
      change z k + e * (y k - c * ψ k) = d k * (y k - c * ψ k) + (W (y - c • ψ)) k
      rw [map_sub, map_smul, h4 k]
      change _ = d k * (y k - c * ψ k) + (W y k - c * W ψ k)
      linear_combination c * h.eigen k
  have h6 : ⟪y, z⟫_ℂ = ⟪w, z⟫_ℂ := by
    rw [hw, inner_sub_left, inner_smul_left, h3, mul_zero, sub_zero]
  have h7 : ‖y‖ ^ 2 = ‖w‖ ^ 2 + ‖c‖ ^ 2 := by
    have h8 : y = w + c • ψ := (sub_add_cancel _ _).symm
    rw [h8, norm_add_sq (𝕜 := ℂ), inner_smul_right, h2', norm_smul, h.norm_eq_one]
    simp
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
    show (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) w] at h5
  rw [h6, h7]
  linarith

end Flow
/-! ### The local parts of the energy -/

/-- **An on-site term with its local parts**: for every region `Y` it is a sum `d = d₁ + d₂` of two
functions such that the bounded functions of `d₁` are localized in `Y` and those of `d₂` commute
with the operators localized in `Y`. The functions may be unbounded. -/
def HasLocalParts (𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) (d : X → ℝ) : Prop :=
  ∀ Y, ∃ d₁ d₂ : X → ℝ, (∀ x, d x = d₁ x + d₂ x) ∧
    (∀ (θ : ℝ → ℝ) (hθ : ∀ a, |θ a| ≤ 1),
      mulOp (fun x ↦ θ (d₁ x)) 1 (fun _ ↦ hθ _) ∈ 𝔄.region Y) ∧
    ∀ (θ : ℝ → ℝ) (hθ : ∀ a, |θ a| ≤ 1), ∀ A ∈ 𝔄.region Y,
      Commute (mulOp (fun x ↦ θ (d₂ x)) 1 (fun _ ↦ hθ _)) A

variable {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {d : X → ℝ} {n q : ℕ} {J m : ℝ}

theorem HasLocalParts.isOnSite (h : HasLocalParts 𝔄 d) : IsOnSite 𝔄 d := .of_add h

/-- An operator that commutes with the functions of `d₂` does not change the value of `d₂`. -/
theorem eq_of_commute_mulOp {d₂ : X → ℝ} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : ∀ (θ : ℝ → ℝ) (hθ : ∀ a, |θ a| ≤ 1), Commute (mulOp (fun x ↦ θ (d₂ x)) 1 (fun _ ↦ hθ _)) A)
    {x y : X} (hxy : A (ketL2 y) x ≠ 0) : d₂ x = d₂ y := by
  classical
  have h1 := h (fun a ↦ if a = d₂ x then 1 else 0) fun a ↦ by split_ifs <;> simp
  have h2 := congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (ketL2 y) x) h1.eq
  simp only [mul_apply_eq_comp, mulOp_apply] at h2
  have h3 : mulOp (fun z ↦ if d₂ z = d₂ x then (1 : ℝ) else 0) 1
      (fun z ↦ by split_ifs <;> simp) (ketL2 y) =
        ((if d₂ y = d₂ x then (1 : ℝ) else 0 : ℝ) : ℂ) • ketL2 y := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    split_ifs with h4 h5 h6 <;> simp_all
  rw [h3, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h2
  simp only [ite_true, Complex.ofReal_one, one_mul] at h2
  by_contra h4
  rw [ite_eq_right fun h ↦ h4 h.symm, Complex.ofReal_zero, zero_mul] at h2
  exact hxy h2

variable [DecidableEq X]

/-! ### The bounded commutators -/

variable (Φ d) in
/-- **The operators with a bounded commutator with the formal Hamiltonian** `d + Σ_k h_k`, together
with the commutator: the pairs `(O, C)` with `C = [d, O] + [Σ_{k ∈ F} h_k, O]` for all large finite
sets `F` of terms. -/
def boundedCommutators (h𝔄 : 𝔄.IsCommutantNet) :
    Submodule ℂ (starQuasiLocal h𝔄 × starQuasiLocal h𝔄) where
  carrier := {p | ∀ᶠ F : Finset K in atTop, IsDiagCommutator d (p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    (p.2 - (Φ.hamiltonianOn F * p.1 - p.1 * Φ.hamiltonianOn F))}
  zero_mem' := .of_forall fun F x z ↦ by simp [kernel]
  add_mem' {p p'} h h' := by
    filter_upwards [h, h'] with F h1 h2 x z
    have h3 := h1 x z
    have h4 := h2 x z
    simp only [kernel] at h3 h4 ⊢
    have h5 : ((p + p').2 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) - (Φ.hamiltonianOn F * (p + p').1 -
        (p + p').1 * Φ.hamiltonianOn F) =
          (p.2 - (Φ.hamiltonianOn F * p.1 - p.1 * Φ.hamiltonianOn F)) +
            (p'.2 - (Φ.hamiltonianOn F * p'.1 - p'.1 * Φ.hamiltonianOn F)) := by
      change ((p.2 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) + p'.2) - (Φ.hamiltonianOn F * (p.1 + p'.1) -
        (p.1 + p'.1) * Φ.hamiltonianOn F) = _
      rw [mul_add, add_mul]
      abel
    rw [h5, add_apply, lp.coeFn_add, Pi.add_apply, h3, h4]
    change _ = _ * ((p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (lp.single 2 z 1) x +
      (p'.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (lp.single 2 z 1) x)
    ring
  smul_mem' c p h := by
    filter_upwards [h] with F h1 x z
    have h3 := h1 x z
    simp only [kernel] at h3 ⊢
    have h5 : ((c • p).2 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) - (Φ.hamiltonianOn F * (c • p).1 -
        (c • p).1 * Φ.hamiltonianOn F) =
          c • (p.2 - (Φ.hamiltonianOn F * p.1 - p.1 * Φ.hamiltonianOn F)) := by
      change (c • p.2 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) - (Φ.hamiltonianOn F * (c • p.1) -
        (c • p.1) * Φ.hamiltonianOn F) = _
      rw [mul_smul_comm, smul_mul_assoc, smul_sub, smul_sub]
    rw [h5, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h3]
    change _ = _ * (c * (p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (lp.single 2 z 1) x)
    ring

theorem mem_boundedCommutators {h𝔄 : 𝔄.IsCommutantNet}
    {p : starQuasiLocal h𝔄 × starQuasiLocal h𝔄} : p ∈ boundedCommutators Φ d h𝔄 ↔
      ∀ᶠ F : Finset K in atTop, IsDiagCommutator d (p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
        (p.2 - (Φ.hamiltonianOn F * p.1 - p.1 * Φ.hamiltonianOn F)) := Iff.rfl

theorem one_zero_mem_boundedCommutators (h𝔄 : 𝔄.IsCommutantNet) :
    (1, 0) ∈ boundedCommutators Φ d h𝔄 := mem_boundedCommutators.2 <| .of_forall fun F x z ↦ by
  change kernel ((0 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) - (Φ.hamiltonianOn F * 1 -
    1 * Φ.hamiltonianOn F)) x z = _ * kernel (1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) x z
  rw [mul_one, one_mul, sub_self, sub_self]
  change (0 : ℂ) = _ * (lp.single 2 z (1 : ℂ) : ℓ²(X, ℂ)) x
  by_cases h : x = z
  · rw [h, sub_self, Complex.ofReal_zero, zero_mul]
  · rw [lp.single_apply_ne _ _ _ h, mul_zero]

omit [DecidableEq X] in
/-- The matrix elements of an operator between two projections. -/
theorem mem_of_cut_mul_mul_cut_apply_ne_zero {s : Set X} {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {x z : X}
    (h : (cut s * B * cut s : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ketL2 z) x ≠ 0) : x ∈ s ∧ z ∈ s := by
  constructor
  · by_contra hx
    exact h (by rw [mul_assoc, mul_apply_eq_comp, cut_apply_of_notMem hx])
  · by_contra hz
    refine h ?_
    have h6 : cut s (ketL2 z) = 0 := lp.ext (funext fun y ↦ by
      by_cases hy : y ∈ s
      · rw [cut_apply_of_mem hy, ketL2_apply, ite_eq_right fun h7 : y = z ↦ hz (h7 ▸ hy)]
        rfl
      · rw [cut_apply_of_notMem hy]
        rfl)
    rw [mul_apply_eq_comp, h6, map_zero]
    rfl

/-- **The commutator of a local operator between bounded local energies.** The projection `χ` on the
local energies `|d₁| ≤ M` is localized in `Y`, and `χ A χ` has a bounded commutator with the
Hamiltonian. -/
theorem exists_mem_boundedCommutators [IsLocallyFinite S] (h𝔄 : 𝔄.IsCommutantNet) {Y : Finset V}
    {d₁ d₂ : X → ℝ} (hd : ∀ x, d x = d₁ x + d₂ x) (h₁ : ∀ (θ : ℝ → ℝ) (hθ : ∀ a, |θ a| ≤ 1),
      mulOp (fun x ↦ θ (d₁ x)) 1 (fun _ ↦ hθ _) ∈ 𝔄.region Y)
    (h₂ : ∀ (θ : ℝ → ℝ) (hθ : ∀ a, |θ a| ≤ 1), ∀ A ∈ 𝔄.region Y,
      Commute (mulOp (fun x ↦ θ (d₂ x)) 1 (fun _ ↦ hθ _)) A) (M : ℕ)
    {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : A ∈ 𝔄.region Y) :
    ∃ p ∈ boundedCommutators Φ d h𝔄, (p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ 𝔄.region Y ∧
      (p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) = cut {x | |d₁ x| ≤ M} * A * cut {x | |d₁ x| ≤ M} := by
  have hM : (0 : ℝ) < M + 1 := by positivity
  set χ := cut {x | |d₁ x| ≤ M} with hχ
  have hχY : χ ∈ 𝔄.region Y := by
    have h3 := h₁ (fun a ↦ if |a| ≤ M then 1 else 0) fun a ↦ by split_ifs <;> simp
    convert h3 using 1
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    rw [mulOp_apply]
    by_cases hx : |d₁ x| ≤ M
    · rw [hχ, cut_apply_of_mem hx, ite_eq_left hx, Complex.ofReal_one, one_mul]
    · rw [hχ, cut_apply_of_notMem hx, ite_eq_right hx, Complex.ofReal_zero, zero_mul]
  -- the bounded local energy
  set θ : ℝ → ℝ := fun a ↦ if |a| ≤ M then a / (M + 1) else 0 with hθ
  have hθ1 : ∀ a, |θ a| ≤ 1 := fun a ↦ by
    simp only [hθ]
    split_ifs with h
    · rw [abs_div, abs_of_pos hM, div_le_one hM]
      linarith
    · simp
  set g : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
    ((M + 1 : ℝ) : ℂ) • mulOp (fun x ↦ θ (d₁ x)) 1 (fun _ ↦ hθ1 _) with hg
  have hgY : g ∈ 𝔄.region Y := Subalgebra.smul_mem _ (h₁ θ hθ1) _
  set O := χ * A * χ with hO
  have hOY : O ∈ 𝔄.region Y := mul_mem (mul_mem hχY hA) hχY
  obtain ⟨T, hT⟩ : ∃ T : Finset K, ∀ k ∉ T, Disjoint (S k) Y :=
    ⟨(finite_setOf_not_disjoint S Y).toFinset, fun k hk ↦ by simpa using hk⟩
  have hTq : Φ.hamiltonianOn T ∈ starQuasiLocal h𝔄 := (termsOn Φ h𝔄 T).property
  have hq := fun {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hB : B ∈ 𝔄.region Y) ↦
    mem_starQuasiLocal_of_mem_region h𝔄 hB
  set C := (g * O - O * g) + (Φ.hamiltonianOn T * O - O * Φ.hamiltonianOn T) with hC
  have hCq : C ∈ starQuasiLocal h𝔄 := add_mem (sub_mem (mul_mem (hq hgY) (hq hOY))
    (mul_mem (hq hOY) (hq hgY))) (sub_mem (mul_mem hTq (hq hOY)) (mul_mem (hq hOY) hTq))
  refine ⟨(⟨O, hq hOY⟩, ⟨C, hCq⟩), mem_boundedCommutators.2 ?_, hOY, rfl⟩
  filter_upwards [eventually_ge_atTop T] with F hF
  change IsDiagCommutator d O (C - (Φ.hamiltonianOn F * O - O * Φ.hamiltonianOn F))
  rw [hamiltonianOn_mul_sub_mul hOY hT hF, hC, add_sub_cancel_right]
  -- the matrix elements
  have hket : ∀ z, (lp.single 2 z (1 : ℂ) : ℓ²(X, ℂ)) = ketL2 z := fun z ↦
    lp.ext (funext fun x ↦ by
      rw [ketL2_apply]
      by_cases h : x = z
      · subst h
        rw [lp.single_apply_self, ite_eq_left rfl]
      · rw [lp.single_apply_ne _ _ _ h, ite_eq_right h])
  have hgz : ∀ z, g (ketL2 z) = (((M + 1) * θ (d₁ z) : ℝ) : ℂ) • ketL2 z := fun z ↦ by
    refine lp.ext (funext fun x ↦ ?_)
    rw [hg, smul_apply, lp.coeFn_smul, Pi.smul_apply, mulOp_apply, lp.coeFn_smul, Pi.smul_apply,
      ketL2_apply]
    split_ifs with h
    · rw [h]
      push_cast
      simp only [smul_eq_mul]
      ring
    · simp
  intro x z
  simp only [kernel, hket]
  have h3 : (g * O - O * g) (ketL2 z) x =
      (((M + 1) * θ (d₁ x) : ℝ) : ℂ) * O (ketL2 z) x -
        (((M + 1) * θ (d₁ z) : ℝ) : ℂ) * O (ketL2 z) x := by
    change g (O (ketL2 z)) x - O (g (ketL2 z)) x = _
    rw [hgz, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hg, smul_apply, lp.coeFn_smul,
      Pi.smul_apply, mulOp_apply, smul_eq_mul]
    push_cast
    ring
  rw [h3]
  by_cases hxz : O (ketL2 z) x = 0
  · rw [hxz, mul_zero, mul_zero, mul_zero, sub_zero]
  obtain ⟨h4, h5⟩ : |d₁ x| ≤ M ∧ |d₁ z| ≤ M := mem_of_cut_mul_mul_cut_apply_ne_zero hxz
  have h6 := eq_of_commute_mulOp (fun θ hθ ↦ h₂ θ hθ O hOY) hxz
  have h7 : ∀ y, |d₁ y| ≤ M → (M + 1) * θ (d₁ y) = d₁ y := fun y hy ↦ by
    simp only [hθ]
    rw [ite_eq_left hy, mul_div_cancel₀ _ hM.ne']
  rw [h7 x h4, h7 z h5, hd x, hd z, h6]
  push_cast
  ring

/-! ### The limit -/

omit [DecidableEq X] in
theorem norm_cut_mul_mul_cut_le (s : Set X) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖cut s * B * cut s‖ ≤ ‖B‖ := by
  have h6 : ‖(cut s : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]
      exact norm_cut_apply_le _ _
  calc _ ≤ ‖(cut s : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ * ‖B‖ * ‖(cut s : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖B‖ * 1 := by gcongr
    _ = ‖B‖ := by ring

omit [DecidableEq X] in
/-- The projections on bounded values of a function converge strongly on both sides. -/
theorem tendsto_sub_cut_mul_mul_cut (f : X → ℝ) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (v : ℓ²(X, ℂ)) :
    Tendsto (fun M : ℕ ↦ (B - cut {x | f x ≤ M} * B * cut {x | f x ≤ M}) v) atTop (𝓝 0) := by
  have h1 : Tendsto (fun M : ℕ ↦ cut {x | f x ≤ M} (B (cut {x | f x ≤ M} v) - B v)) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun M : ℕ ↦ ‖B (cut {x | f x ≤ M} v) - B v‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 ((B.continuous.tendsto _).comp (tendsto_cut_le f v))
    exact squeeze_zero_norm (fun M ↦ norm_cut_apply_le _ _) h2
  have h2 := (tendsto_const_nhds (x := B v)).sub (h1.add (tendsto_cut_le f (B v)))
  rw [zero_add, sub_self] at h2
  refine h2.congr fun M ↦ ?_
  rw [map_sub, sub_add_cancel]
  rfl

omit [DecidableEq X] in
/-- The vectors of the local operators are dense in the Hilbert space of a state. -/
theorem dense_gnsVector_region {h𝔄 : 𝔄.IsCommutantNet} (ω : starQuasiLocal h𝔄 →ₚ[ℂ] ℂ) :
    Dense (gnsVector ω '' {A | ∃ Y, (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ 𝔄.region Y}) :=
  (denseRange_gnsVector ω).dense_image (continuous_gnsVector ω) fun A ↦
    Metric.mem_closure_iff.2 fun η hη ↦ by
      obtain ⟨Y, B, hB, hAB⟩ := exists_norm_sub_lt h𝔄 A.property hη
      exact ⟨⟨B, mem_starQuasiLocal_of_mem_region h𝔄 hB⟩, ⟨Y, hB⟩, by rwa [dist_eq_norm]⟩

variable (Φ d m) in
/-- **Ground states with couplings in growing regions**: normalized eigenvectors `u_n` of
`d + Σ_{k ∈ F_n} h_k`, where the finite sets `F_n` exhaust all terms, such that

* the mean values of the operators localized in a region converge, uniformly on the operators of
  norm one;
* for every region `Y` and large `n` the vector `u_n` is a ground state with the gap `m` in a sector
  that contains the vectors `A u_n` for `A` localized in `Y`. -/
structure IsLocalVacuumSequence (F : ℕ → Finset K) (u : ℕ → ℓ²(X, ℂ)) (e : ℕ → ℝ) : Prop where
  /-- The sets of terms exhaust all terms. -/
  tendsto : Tendsto F atTop atTop
  /-- The vectors are normalized. -/
  norm_eq_one : ∀ n, ‖u n‖ = 1
  /-- They are eigenvectors. -/
  eigen : ∀ n x, d x * u n x + Φ.hamiltonianOn (F n) (u n) x = e n * u n x
  /-- The mean values converge uniformly. -/
  cauchy : ∀ Y, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n n', n ≤ n' → ∀ A ∈ 𝔄.region Y,
    ‖vectorFunctional (u n') A - vectorFunctional (u n) A‖ ≤ ε n * ‖A‖
  /-- They are ground states with a gap on the states reached from them by local operators. -/
  gap : ∀ Y, ∀ᶠ n in atTop, ∃ P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), IsSector P d ∧
    Commute P (Φ.hamiltonianOn (F n)) ∧
      IsSectorGroundState P d (Φ.hamiltonianOn (F n)) (u n) (e n) m ∧
        ∀ A ∈ 𝔄.region Y, P (A (u n)) = A (u n)


namespace IsLocalVacuumSequence

variable {F : ℕ → Finset K} {u : ℕ → ℓ²(X, ℂ)} {e : ℕ → ℝ} (h : IsLocalVacuumSequence Φ d m F u e)
include h

omit [DecidableEq X] in
theorem norm_vectorFunctional_le (k : ℕ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖vectorFunctional (u k) A‖ ≤ ‖A‖ :=
  (norm_vectorFunctional_apply_le _ _).trans_eq (by rw [h.norm_eq_one, one_pow, mul_one])

omit [DecidableEq X] in
/-- The mean values of the quasi-local operators converge. -/
theorem exists_tendsto (h𝔄 : 𝔄.IsCommutantNet) (A : starQuasiLocal h𝔄) :
    ∃ z, Tendsto (fun k ↦ vectorFunctional (u k) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) atTop (𝓝 z) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun η hη ↦ ?_)
  obtain ⟨Y, B, hB, hAB⟩ := exists_norm_sub_lt h𝔄 A.property (by positivity : 0 < η / 3)
  obtain ⟨ε, hε, hY⟩ := h.cauchy Y
  have h1 : Tendsto (fun k ↦ ε k * ‖B‖) atTop (𝓝 0) := by simpa using hε.mul_const ‖B‖
  obtain ⟨k₀, hk₀⟩ := (h1.eventually_lt_const (by positivity : 0 < η / 3)).exists
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have h2 := (hY k₀ k hk B hB).trans_lt hk₀
  have h3 := (h.norm_vectorFunctional_le k (A - B)).trans_lt hAB
  have h4 := (h.norm_vectorFunctional_le k₀ (A - B)).trans_lt hAB
  rw [map_sub] at h3 h4
  rw [dist_eq_norm]
  calc _ = ‖(vectorFunctional (u k) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) - vectorFunctional (u k) B) +
        (vectorFunctional (u k) B - vectorFunctional (u k₀) B) -
          (vectorFunctional (u k₀) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) - vectorFunctional (u k₀) B)‖ := by
        congr 1
        ring
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < η := by linarith

omit [DecidableEq X] in
/-- **The limit state.** -/
theorem exists_state (h𝔄 : 𝔄.IsCommutantNet) : ∃ ω : starQuasiLocal h𝔄 →ₚ[ℂ] ℂ, ω 1 = 1 ∧
    ∀ A : starQuasiLocal h𝔄, Tendsto (fun k ↦ vectorFunctional (u k)
      (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) atTop (𝓝 (ω A)) := by
  choose ω hω using h.exists_tendsto h𝔄
  let φ : starQuasiLocal h𝔄 →ₗ[ℂ] ℂ :=
    { toFun := ω
      map_add' := fun A B ↦ tendsto_nhds_unique (hω (A + B)) (((hω A).add (hω B)).congr fun k ↦
        (map_add (vectorFunctional (u k)) _ _).symm)
      map_smul' := fun c A ↦ tendsto_nhds_unique (hω (c • A)) (((hω A).const_mul c).congr fun k ↦
        (map_smul (vectorFunctional (u k)) _ _).symm) }
  refine ⟨PositiveLinearMap.mk₀ φ fun A hA ↦ ?_, ?_, hω⟩
  · obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA
    refine ge_of_tendsto (hω _) (Eventually.of_forall fun k ↦ ?_)
    change 0 ≤ ⟪u k, (star (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) * B) (u k)⟫_ℂ
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    have h1 := Complex.zero_le_real.2 (sq_nonneg ‖(B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (u k)‖)
    rwa [Complex.ofReal_pow] at h1
  · refine tendsto_nhds_unique (hω 1) (tendsto_const_nhds.congr fun k ↦ ?_)
    change (1 : ℂ) = ⟪u k, u k⟫_ℂ
    rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]
    simp

omit [DecidableEq X] h in
/-- **The error of a finite region**: the bound for the differences of the mean values is one for
the difference to the limit. -/
theorem norm_state_sub_le {h𝔄 : 𝔄.IsCommutantNet} {ω : starQuasiLocal h𝔄 →ₚ[ℂ] ℂ}
    (hω : ∀ A : starQuasiLocal h𝔄, Tendsto (fun k ↦ vectorFunctional (u k)
      (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) atTop (𝓝 (ω A))) {A : starQuasiLocal h𝔄} {k : ℕ} {r : ℝ}
    (hr : ∀ n', k ≤ n' → ‖vectorFunctional (u n') (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) -
      vectorFunctional (u k) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ ≤ r) :
    ‖ω A - vectorFunctional (u k) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ ≤ r :=
  le_of_tendsto ((hω A).sub_const _).norm ((eventually_ge_atTop k).mono hr)

variable {h𝔄 : 𝔄.IsCommutantNet} (hΦ : Φ.IsUniform n q J) (hd : HasLocalParts 𝔄 d)
  {ω : starQuasiLocal h𝔄 →ₚ[ℂ] ℂ} (hω : ∀ A : starQuasiLocal h𝔄, Tendsto (fun k ↦
    vectorFunctional (u k) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) atTop (𝓝 (ω A)))

omit [DecidableEq X] in
include hω in
/-- **The ground states are vacua with a limit** in the sense of `ManyBody.IsVacuumLimit`. -/
theorem isVacuumLimit :
    IsVacuumLimit atTop (starQuasiLocal h𝔄).subtype ω
      (fun t ↦ StarAlgHom.ofClass (limitDynamics h𝔄 hΦ hd.isOnSite t)) u
        fun k ↦ (propagatorFlow d (Interaction.isSelfAdjoint_hamiltonianOn
          hΦ.isSelfAdjoint_term (F k))).rotate (e k) where
  norm_eq_one := h.norm_eq_one
  fixed k := UnitaryFlow.mem_generator_graph_zero_iff.1
    ((mem_generator_rotate_propagatorFlow _).2 fun x ↦ by rw [h.eigen k x, sub_self]; rfl)
  tendsto_state := hω
  tendsto_flow t A := by
    simp only [UnitaryFlow.conj_rotate, conj_propagatorFlow]
    exact (tendsto_limitDynamics h𝔄 hΦ hd.isOnSite t A).comp h.tendsto
  zero A := limitDynamics_zero h𝔄 hΦ hd.isOnSite A
  add s t A := limitDynamics_add h𝔄 hΦ hd.isOnSite s t A

/-- `(H - e) O u = [H, O] u`, for large `n`. -/
theorem eventually_mem_generator_graph {p : starQuasiLocal h𝔄 × starQuasiLocal h𝔄}
    (hp : p ∈ boundedCommutators Φ d h𝔄) :
    ∀ᶠ k in atTop, ((starQuasiLocal h𝔄).subtype p.1 (u k), (starQuasiLocal h𝔄).subtype p.2 (u k)) ∈
      ((propagatorFlow d (Interaction.isSelfAdjoint_hamiltonianOn
        hΦ.isSelfAdjoint_term (F k))).rotate (e k)).generator.graph := by
  filter_upwards [h.tendsto.eventually hp] with k hk
  refine (mem_generator_rotate_propagatorFlow _).2 fun x ↦ ?_
  have h1 : IsMul d (u k) ((e k : ℂ) • u k - Φ.hamiltonianOn (F k) (u k)) := fun y ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← h.eigen k y,
      add_sub_cancel_right]
  have h2 := hk.apply_of_isMul h1 x
  change (p.2 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (u k) x = d x * (p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (u k) x +
    Φ.hamiltonianOn (F k) ((p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (u k)) x -
      e k * (p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (u k) x
  rw [← h2, map_sub, map_smul]
  change _ = ((e k * (p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (u k) x -
    (p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (Φ.hamiltonianOn (F k) (u k)) x) +
      ((p.2 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (u k) x -
        (Φ.hamiltonianOn (F k) ((p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (u k)) x -
          (p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (Φ.hamiltonianOn (F k) (u k)) x))) + _ - _
  ring

omit [DecidableEq X] h in
include hω in
-- The linter takes too long on this theorem.
set_option linter.unusedSectionVars false in
/-- The square of the norm of the vector of a local operator, in the limit and for the sequence. -/
theorem norm_gnsVector_sq_le {Y : Finset V} {ε : ℕ → ℝ} (hε : ∀ n n', n ≤ n' →
      ∀ A ∈ 𝔄.region Y, ‖vectorFunctional (u n') A - vectorFunctional (u n) A‖ ≤ ε n * ‖A‖)
    {A : starQuasiLocal h𝔄} (hA : (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ 𝔄.region Y) (k : ℕ)
    (hk : 0 ≤ ε k) : ‖gnsVector ω A‖ ^ 2 ≤
      ‖(A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (u k)‖ ^ 2 + ε k * ‖A‖ ^ 2 := by
  let B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := A
  have hAB : ((star A * A : starQuasiLocal h𝔄) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) = star B * B := rfl
  have h1 : ‖gnsVector ω A‖ ^ 2 = (ω (star A * A)).re := by
    rw [← inner_gnsVector]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (gnsVector ω A)).symm
  have h2 : (vectorFunctional (u k) (star B * B)).re = ‖B (u k)‖ ^ 2 := by
    rw [vectorFunctional_apply, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h4 : ‖star B * B‖ ≤ ‖A‖ ^ 2 := by
    refine (norm_mul_le _ _).trans_eq ?_
    rw [norm_star, sq]
    rfl
  have h3 : ‖ω (star A * A) - vectorFunctional (u k) (star B * B)‖ ≤ ε k * ‖A‖ ^ 2 := by
    rw [← hAB]
    refine norm_state_sub_le hω fun n' hn' ↦ ?_
    rw [hAB]
    exact (hε k n' hn' _ (mul_mem (h𝔄.star_mem hA) hA)).trans (mul_le_mul_of_nonneg_left h4 hk)
  have h5 := (Complex.abs_re_le_norm _).trans h3
  rw [Complex.sub_re, h2, ← h1] at h5
  linarith [le_abs_self (‖gnsVector ω A‖ ^ 2 - ‖B (u k)‖ ^ 2)]

omit [DecidableEq X] in
include hω in
-- The linter takes too long on this theorem.
set_option linter.unusedSectionVars false in
/-- **The cutoff of a function approximates the vector of a local operator.** -/
theorem exists_norm_gnsVector_sub_cut_lt {Y : Finset V} {A : starQuasiLocal h𝔄}
    (hA : (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ 𝔄.region Y) (f : X → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, ∀ p : starQuasiLocal h𝔄, (p : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ 𝔄.region Y →
      (p : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) = cut {x | f x ≤ M} * A * cut {x | f x ≤ M} →
        ‖gnsVector ω A - gnsVector ω p‖ < η := by
  obtain ⟨ε, hε, hY⟩ := h.cauchy Y
  -- the region
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * ‖A‖) ^ 2 + 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hε' : Tendsto (fun k ↦ |ε k| * c) atTop (𝓝 0) := by simpa using hε.abs.mul_const c
  obtain ⟨k, hk⟩ := (hε'.eventually_lt_const (by positivity : 0 < η ^ 2 / 2)).exists
  -- the cutoff
  have hlim3 := (tendsto_sub_cut_mul_mul_cut f (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (u k)).norm.pow 2
  rw [norm_zero, zero_pow two_ne_zero] at hlim3
  obtain ⟨M, hM⟩ := (hlim3.eventually_lt_const (by positivity : 0 < η ^ 2 / 2)).exists
  refine ⟨M, fun p hpY hpA ↦ ?_⟩
  rw [← map_sub]
  have hε2 : ∀ n n', n ≤ n' → ∀ A ∈ 𝔄.region Y,
      ‖vectorFunctional (u n') A - vectorFunctional (u n) A‖ ≤ |ε n| * ‖A‖ := fun n n' hn C hC ↦
    (hY n n' hn C hC).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have h3 := norm_gnsVector_sq_le hω hε2 (A := A - p) (sub_mem hA hpY) k (abs_nonneg _)
  have h4 : ‖A - p‖ ≤ 2 * ‖A‖ := by
    have h5 : ‖(p : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ ≤ ‖(A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ := by
      rw [hpA]
      exact norm_cut_mul_mul_cut_le _ _
    have h6 := norm_sub_le A p
    have h7 : ‖p‖ ≤ ‖A‖ := h5
    linarith
  have h5 : |ε k| * ‖A - p‖ ^ 2 ≤ |ε k| * c := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := pow_le_pow_left₀ (norm_nonneg _) h4 2
    linarith
  have h6 : ‖((A - p : starQuasiLocal h𝔄) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (u k)‖ ^ 2 < η ^ 2 / 2 := by
    rw [← hpA] at hM
    exact hM
  refine lt_of_pow_lt_pow_left₀ 2 hη.le ?_
  linarith

include hΦ hd hω in
-- The linter takes too long on this theorem.
set_option linter.unusedSectionVars false in
/-- **The vectors of the operators with a bounded commutator are dense.** -/
theorem dense_boundedCommutators :
    Dense ((fun p : starQuasiLocal h𝔄 × starQuasiLocal h𝔄 ↦ gnsVector ω p.1) ''
      boundedCommutators Φ d h𝔄) := by
  classical
  have := hΦ.isLocallyFinite
  refine dense_closure.1 ((dense_gnsVector_region ω).mono ?_)
  rintro _ ⟨A, ⟨Y, hA⟩, rfl⟩
  refine Metric.mem_closure_iff.2 fun η hη ↦ ?_
  obtain ⟨d₁, d₂, hd0, hd1, hd2⟩ := hd Y
  -- the cutoff of the local energies
  obtain ⟨M, hM⟩ := h.exists_norm_gnsVector_sub_cut_lt hω hA (fun x ↦ |d₁ x|) hη
  obtain ⟨p, hp, hpY, hpA⟩ := exists_mem_boundedCommutators (Φ := Φ) h𝔄 hd0 hd1 hd2 M hA
  exact ⟨_, ⟨p, hp, rfl⟩, by rw [dist_eq_norm]; exact hM p.1 hpY hpA⟩

include hΦ hd hω in
/-- **The commutator with the formal Hamiltonian is symmetric in the limit**, with a dense
domain. -/
theorem isSymmetricRelation : IsSymmetricRelation ω (boundedCommutators Φ d h𝔄) where
  symm p hp p' hp' := by
    refine tendsto_nhds_unique (hω _) ((hω _).congr' ?_)
    filter_upwards [h.eventually_mem_generator_graph hΦ hp,
      h.eventually_mem_generator_graph hΦ hp'] with k hk hk'
    have h1 := UnitaryFlow.inner_comm_of_mem_graph hk' hk
    change ⟪_, (star (p.2 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) * p'.1) _⟫_ℂ =
      ⟪_, (star (p.1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) * p'.2) _⟫_ℂ
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
    exact h1
  dense := h.dense_boundedCommutators hΦ hd hω

omit [DecidableEq X] in
include h hω in
/-- **The dynamics in infinite volume is implemented in the Hilbert space of the limit state** by a
strongly continuous unitary group. -/
theorem isStateFlow : IsStateFlow ω fun t ↦
    (StarAlgHom.ofClass (limitDynamics h𝔄 hΦ hd.isOnSite t) :
      starQuasiLocal h𝔄 →⋆ₐ[ℂ] starQuasiLocal h𝔄).toAlgHom.toLinearMap := by
  classical
  exact (h.isVacuumLimit hΦ hd hω).isStateFlow (h.isSymmetricRelation hΦ hd hω)
    fun _ hp ↦ h.eventually_mem_generator_graph hΦ hp

-- The linter takes too long on this theorem.
set_option linter.unusedSectionVars false in
/-- The generator extends the operator `O Ω ↦ [H, O] Ω`. -/
theorem gnsHamiltonian_le : gnsHamiltonian ω (boundedCommutators Φ d h𝔄) ≤
    (h.isStateFlow hΦ hd hω).unitaryFlow.generator :=
  (h.isVacuumLimit hΦ hd hω).gnsHamiltonian_le (h.isSymmetricRelation hΦ hd hω)
    fun _ hp ↦ h.eventually_mem_generator_graph hΦ hp

omit [DecidableEq X] in
/-- **The limit state is a ground state with a gap**: the generator of the dynamics in the Hilbert
space of the limit state has `0` as a simple eigenvalue and the rest of its spectrum in
`[m, ∞)`. -/
theorem isGappedOperator (hm : 0 < m) :
    IsGappedOperator (h.isStateFlow hΦ hd hω).unitaryFlow.generator 0 m := by
  classical
  refine (h.isVacuumLimit hΦ hd hω).isGappedOperator (h.isSymmetricRelation hΦ hd hω)
    (fun _ hp ↦ h.eventually_mem_generator_graph hΦ hp) (one_zero_mem_boundedCommutators h𝔄) hm
    (dense_gnsVector_region ω) ?_
  rintro A ⟨Y, hA⟩
  filter_upwards [h.gap Y] with k ⟨P, hP, hPV, hg, hPA⟩
  exact hg.im_gapIntegral_nonpos _ hP hPV (hPA _ hA)

end IsLocalVacuumSequence

end LGT
