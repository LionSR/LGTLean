/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Generator
import LGTLean.Reduction.LipschitzODE
import LGTLean.Reduction.UniformTrotter.DiagonalPhase
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The unitary group of an unbounded diagonal operator plus a bounded one

Let `d : X → ℝ` be any function of the configuration, unbounded in general, and `V` a bounded
self-adjoint operator on `ℓ²(X)`. The Hamiltonian `H = d + V` is defined on the domain of `d`, the
states `ψ` with `d ψ ∈ ℓ²(X)`. This file constructs its dynamics `U(t) = e^{-i t H}`
(`LGT.propagator`) and proves that `u(t) = U(t) ψ` is the only solution of `u' = -i H u` with
`u(0) = ψ`, for every `ψ` in the domain. There is no assumption that relates `V` to `d`.

In the interaction picture `u(t) = e^{-i t d} w(t)` the equation becomes `w' = A(t) w` with the
bounded operators `A(t) = -i e^{i t d} V e^{-i t d}`, which are strongly continuous in `t`, not
continuous in the norm. This equation has a global solution for every initial state
(`LGT.exists_forall_hasDerivAt_of_lipschitzWith`; the series behind it is the Dyson series), and
`U(t) ψ = e^{-i t d} w(t)` is the definition. The group law follows from the uniqueness of the
solutions. At `t = 0`, `U(t) ψ` is differentiable if and only if `e^{-i t d} ψ` is, that is, if and
only if `ψ` lies in the domain of `d`; by the group law `U(t)` therefore maps the domain into
itself.

That a bounded perturbation of a self-adjoint operator is self-adjoint on the same domain and
generates a unitary group is a standard fact (the Kato–Rellich theorem and Stone's theorem);
Mathlib does not have it for unbounded operators, and the proof here is for a diagonal `d`. For
the Kogut–Susskind Hamiltonian, on infinite lattices as well, see arXiv:1512.06319.

For a Hamiltonian given by a diagonal term and hopping terms (`LGT.FluxTail.HopData`), the dynamics
is `LGT.FluxTail.HopData.propagator`. The theorems of the library on the truncation of the fluxes
and on their spreading take a solution `u` of `u' = -i h`, `h(t) = H u(t)`, as a hypothesis;
`LGT.FluxTail.HopData.hasDerivAt_propagator` and `LGT.FluxTail.HopData.propagator_act` provide it
for every initial state in the domain. Every state on whose support the diagonal term is bounded
lies in the domain (`LGT.FluxTail.HopData.exists_act_of_bounded`), in particular every finitely
supported one.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.propagator` — the unitary operator `U(t) = e^{-i t (d + V)}`.
* `LGT.FluxTail.HopData.propagator` — the same for a diagonal term and hopping terms.

## Main results

* `LGT.propagator_zero`, `LGT.propagator_add`, `LGT.continuous_propagator` — `U` is a **strongly
  continuous unitary group**.
* `LGT.hasDerivAt_propagator`, `LGT.propagator_apply_of_domain` — `U(t) ψ` **solves the equation**
  for `ψ` in the domain, and `H U(t) ψ = U(t) H ψ`.
* `LGT.eq_domain_of_hasDerivAt_propagator` — `U(t) ψ` is differentiable at `t = 0` only for `ψ` in
  the domain: the generator is `d + V` with the domain of `d`, no smaller operator.
* `LGT.eq_propagator` — **uniqueness**.
* `LGT.existsUnique_solution`, `LGT.FluxTail.HopData.existsUnique_solution` — existence and
  uniqueness in one statement.
* `LGT.map_propagator`, `LGT.FluxTail.HopData.propagator_cut` — the symmetries and the invariant
  sets of configurations of the Hamiltonian are those of the dynamics.
* `LGT.FluxTail.HopData.propagator_evolution` — a superposition of eigenvectors evolves by the
  phases of its energies.
-/

open scoped ENNReal ComplexConjugate lp NNReal
open Filter Topology

noncomputable section

namespace LGT

open FluxTail UniformTrotter

variable {X : Type*}

/-! ### The interaction picture -/

namespace UniformTrotter

/-- The phases are the unitary group `ManyBody.diagonalFlow`. -/
theorem phase_eq_diagonalFlow (f : X → ℝ) (s : ℝ) (ψ : ℓ²(X, ℂ)) :
    phase f s ψ = ManyBody.diagonalFlow f s ψ :=
  lp.ext (funext fun x ↦ by rw [phase_apply, ManyBody.diagonalFlow_apply])

/-- The phases act jointly continuously. -/
theorem continuous_phase_apply (f : X → ℝ) {𝓕 : Type*} [TopologicalSpace 𝓕] {g : 𝓕 → ℝ}
    (hg : Continuous g) {y : 𝓕 → ℓ²(X, ℂ)} (hy : Continuous y) :
    Continuous fun p ↦ phase f (g p) (y p) := by
  simp only [phase_eq_diagonalFlow]
  exact (ManyBody.diagonalFlow f).continuous_comp hg hy

/-- `⟨e^{-i s f} ψ, χ⟩ = ⟨ψ, e^{i s f} χ⟩`. -/
theorem inner_phase_left (f : X → ℝ) (s : ℝ) (ψ χ : ℓ²(X, ℂ)) :
    inner ℂ (phase f s ψ) χ = inner ℂ ψ (phase f (-s) χ) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [phase_apply, phase_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h : ((-(-s * f x) : ℝ) : ℂ) * Complex.I = ((-(s * f x) : ℝ) : ℂ) * -Complex.I := by
    push_cast
    ring
  rw [h]
  ring

end UniformTrotter

namespace Propagator

variable (d : X → ℝ) (V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))

/-- The field of the interaction picture, `A(t) = -i e^{i t d} V e^{-i t d}`. -/
def field (t : ℝ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  -Complex.I • (phase d (-t) * V * phase d t)

theorem field_apply (t : ℝ) (ψ : ℓ²(X, ℂ)) :
    field d V t ψ = -Complex.I • phase d (-t) (V (phase d t ψ)) :=
  rfl

theorem lipschitzWith_field (t : ℝ) : LipschitzWith ‖V‖₊ (field d V t) :=
  AddMonoidHomClass.lipschitz_of_bound_nnNorm (field d V t) ‖V‖₊ fun ψ ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, coe_nnNorm, field_apply,
      norm_smul, norm_neg, Complex.norm_I, one_mul, norm_phase_apply]
    simpa using V.le_opNorm (phase d t ψ)

/-- The field is strongly continuous. -/
theorem continuous_field (ψ : ℓ²(X, ℂ)) : Continuous fun t ↦ field d V t ψ := by
  have h : Continuous fun t ↦ phase d (-t) (V (phase d t ψ)) :=
    continuous_phase_apply d continuous_neg
      (V.continuous.comp (continuous_phase_apply d continuous_id continuous_const))
  exact h.const_smul (-Complex.I)

theorem exists_solution (ψ : ℓ²(X, ℂ)) :
    ∃ w : ℝ → ℓ²(X, ℂ), w 0 = ψ ∧ ∀ t, HasDerivAt w (field d V t (w t)) t :=
  exists_forall_hasDerivAt_of_lipschitzWith (lipschitzWith_field d V) (continuous_field d V) 0 ψ

/-- The solution of `w' = A(t) w`, `w(0) = ψ`. -/
def solution (ψ : ℓ²(X, ℂ)) : ℝ → ℓ²(X, ℂ) :=
  (exists_solution d V ψ).choose

@[simp]
theorem solution_zero (ψ : ℓ²(X, ℂ)) : solution d V ψ 0 = ψ :=
  (exists_solution d V ψ).choose_spec.1

theorem hasDerivAt_solution (ψ : ℓ²(X, ℂ)) (t : ℝ) :
    HasDerivAt (solution d V ψ) (field d V t (solution d V ψ t)) t :=
  (exists_solution d V ψ).choose_spec.2 t

variable {d V}

/-- Uniqueness in the interaction picture. -/
theorem eq_solution {w : ℝ → ℓ²(X, ℂ)} (hw : ∀ t, HasDerivAt w (field d V t (w t)) t) :
    w = solution d V (w 0) :=
  ODE_solution_unique_univ (v := fun t ↦ field d V t) (s := fun _ ↦ Set.univ) (t₀ := 0)
    (fun t ↦ (lipschitzWith_field d V t).lipschitzOnWith) (fun t ↦ ⟨hw t, trivial⟩)
    (fun t ↦ ⟨hasDerivAt_solution d V _ t, trivial⟩) (solution_zero d V _).symm

/-- The norm is conserved in the interaction picture. -/
theorem norm_solution (hV : IsSelfAdjoint V) (ψ : ℓ²(X, ℂ)) (t : ℝ) :
    ‖solution d V ψ t‖ = ‖ψ‖ := by
  set w := solution d V ψ with hw
  let : InnerProductSpace ℝ ℓ²(X, ℂ) := InnerProductSpace.rclikeToReal ℂ _
  have hd : ∀ s, HasDerivAt (fun s ↦ ‖w s‖ ^ 2) 0 s := fun s ↦ by
    refine (hasDerivAt_solution d V ψ s).norm_sq.congr_deriv ?_
    have him : (inner ℂ (phase d s (w s)) (V (phase d s (w s)))).im = 0 :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hV).im_inner_self_apply _
    rw [real_inner_eq_re_inner ℂ, field_apply, inner_smul_right, ← inner_phase_left]
    simpa using him
  have h := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  rwa [hw, solution_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h

/-- The group law, before the operators are defined. -/
theorem phase_solution_add (ψ : ℓ²(X, ℂ)) (s t : ℝ) :
    phase d (s + t) (solution d V ψ (s + t)) =
      phase d s (solution d V (phase d t (solution d V ψ t)) s) := by
  have h : ∀ s, HasDerivAt (fun s ↦ phase d t (solution d V ψ (s + t)))
      (field d V s (phase d t (solution d V ψ (s + t)))) s := fun s ↦ by
    have h1 := ((phase d t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_solution d V ψ (s + t)).comp_add_const s t)
    refine h1.congr_deriv ?_
    change phase d t (field d V (s + t) _) = _
    rw [field_apply, field_apply, map_smul, phase_phase, phase_phase]
    congr 3
    ring
  have h2 := congrFun (eq_solution h) s
  simp only [zero_add] at h2
  rw [← h2, phase_phase]

end Propagator

/-! ### The unitary group -/

section Group

open Propagator

variable (d : X → ℝ) {V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hV : IsSelfAdjoint V)

/-- **The dynamics of `H = d + V`**, the unitary operator `U(t) = e^{-i t H}`, for an arbitrary
function `d : X → ℝ` and a bounded self-adjoint operator `V` on `ℓ²(X)`. -/
def propagator (t : ℝ) : ℓ²(X, ℂ) ≃ₗᵢ[ℂ] ℓ²(X, ℂ) where
  toFun ψ := phase d t (solution d V ψ t)
  invFun ψ := phase d (-t) (solution d V ψ (-t))
  map_add' ψ χ := by
    have h := congrFun (eq_solution (d := d) (V := V)
      (w := fun t ↦ solution d V ψ t + solution d V χ t) fun t ↦
        ((hasDerivAt_solution d V ψ t).fun_add (hasDerivAt_solution d V χ t)).congr_deriv
          (map_add _ _ _).symm) t
    simp only [solution_zero] at h
    rw [← h, map_add]
  map_smul' c ψ := by
    have h := congrFun (eq_solution (d := d) (V := V) (w := fun t ↦ c • solution d V ψ t) fun t ↦
      ((hasDerivAt_solution d V ψ t).fun_const_smul c).congr_deriv (map_smul _ _ _).symm) t
    simp only [solution_zero] at h
    rw [← h, map_smul, RingHom.id_apply]
  left_inv ψ := by
    change phase d (-t) (solution d V (phase d t (solution d V ψ t)) (-t)) = ψ
    rw [← phase_solution_add, neg_add_cancel, solution_zero, phase_zero]
  right_inv ψ := by
    change phase d t (solution d V (phase d (-t) (solution d V ψ (-t))) t) = ψ
    rw [← phase_solution_add, add_neg_cancel, solution_zero, phase_zero]
  norm_map' ψ := (norm_phase_apply _ _ _).trans (norm_solution hV ψ t)

theorem propagator_apply (t : ℝ) (ψ : ℓ²(X, ℂ)) :
    propagator d hV t ψ = phase d t (solution d V ψ t) :=
  rfl

/-- **The dynamics is the unitary group of `LGTLean.Net.Leakage.Existence`**, the group of phases
`e^{-i t d}` perturbed by the bounded operator `V`. -/
theorem propagator_eq_perturb (hV' : (V : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)).IsSymmetric) (t : ℝ)
    (ψ : ℓ²(X, ℂ)) : propagator d hV t ψ = (ManyBody.diagonalFlow d).perturb V hV' t ψ := by
  have h := congrFun (eq_solution (d := d) (V := V)
    (w := fun t ↦ ManyBody.diagonalFlow d (-t) ((ManyBody.diagonalFlow d).perturb V hV' t ψ))
    fun t ↦ ((ManyBody.diagonalFlow d).hasDerivAt_perturb hV' ψ t).congr_deriv (by
      rw [field_apply, phase_eq_diagonalFlow, phase_eq_diagonalFlow]
      rfl)) t
  simp only [neg_zero, ManyBody.UnitaryFlow.map_zero] at h
  rw [propagator_apply, ← h, phase_eq_diagonalFlow, ManyBody.UnitaryFlow.apply_neg_apply]

@[simp]
theorem propagator_zero (ψ : ℓ²(X, ℂ)) : propagator d hV 0 ψ = ψ := by
  rw [propagator_apply, solution_zero, phase_zero]

/-- **The group law** `U(s + t) = U(s) U(t)`. -/
theorem propagator_add (s t : ℝ) (ψ : ℓ²(X, ℂ)) :
    propagator d hV (s + t) ψ = propagator d hV s (propagator d hV t ψ) :=
  phase_solution_add ψ s t

theorem propagator_symm (t : ℝ) : (propagator d hV t).symm = propagator d hV (-t) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- **The group is strongly continuous.** -/
theorem continuous_propagator (ψ : ℓ²(X, ℂ)) : Continuous fun t ↦ propagator d hV t ψ :=
  continuous_phase_apply d continuous_id
    (continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_solution d V ψ t).continuousAt)

/-- The dynamics depends only on the two parts of the Hamiltonian. -/
theorem propagator_congr {d d' : X → ℝ} {V V' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hd : d = d')
    (h : V = V') (hV : IsSelfAdjoint V) (hV' : IsSelfAdjoint V') :
    propagator d hV = propagator d' hV' := by
  subst hd h
  rfl

variable {d}

private theorem isMul_of_domain {ψ h : ℓ²(X, ℂ)} (hh : ∀ x, h x = d x * ψ x + V ψ x) :
    IsMul d ψ (h - V ψ) := fun x ↦ by
  rw [lp.coeFn_sub, Pi.sub_apply, hh, add_sub_cancel_right]

/-- The derivative of the solution of the interaction picture at the time `0`. -/
private theorem hasDerivAt_solution_zero (ψ : ℓ²(X, ℂ)) :
    HasDerivAt (solution d V ψ) (-Complex.I • V ψ) 0 := by
  simpa [field_apply] using hasDerivAt_solution d V ψ 0

/-- The derivative at the time `0`, for `ψ` in the domain. -/
private theorem hasDerivAt_propagator_zero {ψ h : ℓ²(X, ℂ)}
    (hh : ∀ x, h x = d x * ψ x + V ψ x) :
    HasDerivAt (fun t ↦ propagator d hV t ψ) (-Complex.I • h) 0 := by
  have h1 := hasDerivAt_phase_apply (f := d) 1 (hasDerivAt_solution_zero (d := d) (V := V) ψ)
    (φ := h - V ψ) (by rw [solution_zero]; exact isMul_of_domain hh)
  simp only [one_mul, phase_zero] at h1
  refine h1.congr_deriv ?_
  push_cast
  module

/-- **`U(t) ψ` solves `u' = -i H u`** for every `ψ` in the domain of `d`: the derivative at the time
`t` is `-i U(t) H ψ`, and `U(t) H ψ = H U(t) ψ` by `LGT.propagator_apply_of_domain`. The hypothesis
says that `ψ` lies in the domain and `h = H ψ`. -/
theorem hasDerivAt_propagator {ψ h : ℓ²(X, ℂ)} (hh : ∀ x, h x = d x * ψ x + V ψ x) (t : ℝ) :
    HasDerivAt (fun t ↦ propagator d hV t ψ) (-Complex.I • propagator d hV t h) t := by
  have h0 : HasDerivAt (fun s ↦ propagator d hV s ψ) (-Complex.I • h) (t - t) := by
    rw [sub_self]
    exact hasDerivAt_propagator_zero hV hh
  have h1 := ((propagator d hV t : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt t (h0.comp_sub_const t t)
  refine (h1.congr_deriv (map_smul (propagator d hV t) _ _)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)
  change propagator d hV s ψ = propagator d hV t (propagator d hV (s - t) ψ)
  rw [← propagator_add, add_sub_cancel]

/-- **The domain of the generator is the domain of `d`**: if `U(t) ψ` is differentiable at `t = 0`,
with the derivative `-i h`, then `d ψ` lies in `ℓ²(X)` and `h = d ψ + V ψ`. -/
theorem eq_domain_of_hasDerivAt_propagator {ψ h : ℓ²(X, ℂ)}
    (hd : HasDerivAt (fun t ↦ propagator d hV t ψ) (-Complex.I • h) 0) (x : X) :
    h x = d x * ψ x + V ψ x := by
  -- the phases differ from the group by a differentiable function
  have h1 := hasDerivAt_phase_apply (f := d) 1
    ((hasDerivAt_solution_zero (d := d) (V := V) ψ).sub_const ψ) (φ := 0) (by
      rw [solution_zero, sub_self]
      exact IsMul.zero d)
  simp only [one_mul, phase_zero, smul_zero, sub_zero] at h1
  have h2 : HasDerivAt (fun t ↦ phase d t ψ) (-Complex.I • h - -Complex.I • V ψ) 0 :=
    (hd.fun_sub h1).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      beta_reduce
      rw [propagator_apply, map_sub, sub_sub_cancel])
  -- the derivative of one component
  have h3 : HasDerivAt (fun t ↦ phase d t ψ x) ((-Complex.I • h - -Complex.I • V ψ) x) 0 :=
    ((lp.evalCLM (E := fun _ : X ↦ ℂ) (p := 2) ℂ x).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt 0 h2
  have h4 : HasDerivAt (fun t : ℝ ↦ phase d t ψ x) (-Complex.I * d x * ψ x) 0 := by
    simp only [phase_apply]
    have h5 : HasDerivAt (fun t : ℝ ↦ ((-(t * d x) : ℝ) : ℂ) * Complex.I)
        (((-(1 * d x) : ℝ) : ℂ) * Complex.I) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (d x)).neg.ofReal_comp).mul_const Complex.I
    refine (h5.cexp.mul_const (ψ x)).congr_deriv ?_
    simp [mul_comm]
  have h6 := h3.unique h4
  rw [← smul_sub, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply, smul_eq_mul, mul_assoc,
    mul_right_inj' (neg_ne_zero.2 Complex.I_ne_zero)] at h6
  linear_combination h6

/-- **The dynamics preserves the domain and commutes with the Hamiltonian**:
`H U(t) ψ = U(t) H ψ` for every `ψ` in the domain of `d`. -/
theorem propagator_apply_of_domain {ψ h : ℓ²(X, ℂ)} (hh : ∀ x, h x = d x * ψ x + V ψ x) (t : ℝ)
    (x : X) : propagator d hV t h x = d x * propagator d hV t ψ x + V (propagator d hV t ψ) x := by
  refine eq_domain_of_hasDerivAt_propagator hV ?_ x
  have h0 : HasDerivAt (fun s ↦ propagator d hV s ψ) (-Complex.I • propagator d hV t h)
      (0 + t) := by
    rw [zero_add]
    exact hasDerivAt_propagator hV hh t
  simpa only [propagator_add] using h0.comp_add_const 0 t

/-- **Uniqueness**: every solution of `u' = -i H u` in the domain of `d` is `U(t) u(0)`. -/
theorem eq_propagator {u h : ℝ → ℓ²(X, ℂ)} (hu : ∀ t, HasDerivAt u (-Complex.I • h t) t)
    (hh : ∀ t x, h t x = d x * u t x + V (u t) x) (t : ℝ) : u t = propagator d hV t (u 0) := by
  have hw : ∀ t, HasDerivAt (fun t ↦ phase d (-t) (u t)) (field d V t (phase d (-t) (u t))) t :=
    fun t ↦ by
      have h1 := hasDerivAt_phase_apply (-1) (hu t) (isMul_of_domain (hh t))
      simp only [neg_one_mul] at h1
      refine h1.congr_deriv ?_
      rw [field_apply, phase_phase, add_neg_cancel, phase_zero, ← map_smul]
      congr 1
      push_cast
      module
  have h2 := congrFun (eq_solution hw) t
  simp only [neg_zero, phase_zero] at h2
  rw [propagator_apply, ← h2, phase_phase, add_neg_cancel, phase_zero]

include hV in
/-- **Existence and uniqueness of the dynamics.** Let `d : X → ℝ` be arbitrary, let `V` be bounded
and self-adjoint on `ℓ²(X)`, and let `ψ` lie in the domain of `d`. Then there is exactly one
`u : ℝ → ℓ²(X)` with `u(0) = ψ` that is differentiable, stays in the domain of `d`, and satisfies
`u'(t) = -i (d + V) u(t)` for all `t`. -/
theorem existsUnique_solution {ψ φ : ℓ²(X, ℂ)} (hψ : IsMul d ψ φ) :
    ∃! u : ℝ → ℓ²(X, ℂ), u 0 = ψ ∧ ∃ h : ℝ → ℓ²(X, ℂ),
      (∀ t, HasDerivAt u (-Complex.I • h t) t) ∧ ∀ t x, h t x = d x * u t x + V (u t) x := by
  have hh : ∀ x, (φ + V ψ) x = d x * ψ x + V ψ x := fun x ↦ by
    rw [lp.coeFn_add, Pi.add_apply, hψ x]
  refine ⟨fun t ↦ propagator d hV t ψ, ⟨propagator_zero d hV ψ, fun t ↦ propagator d hV t (φ + V ψ),
    hasDerivAt_propagator hV hh, propagator_apply_of_domain hV hh⟩, ?_⟩
  rintro u ⟨h0, h, hu, hh'⟩
  exact funext fun t ↦ by rw [eq_propagator hV hu hh' t, h0]

/-- A constant added to the Hamiltonian multiplies the dynamics by a phase. -/
theorem propagator_add_const {b : ℝ} (hb : IsSelfAdjoint (V + (b : ℂ) • 1)) (t : ℝ)
    (ψ : ℓ²(X, ℂ)) : propagator d hb t ψ =
      Complex.exp (((-(b * t) : ℝ) : ℂ) * Complex.I) • propagator d hV t ψ := by
  have h : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ ↦ Complex.exp (((-(b * t) : ℝ) : ℂ) * Complex.I) • solution d V ψ t)
      (field d (V + (b : ℂ) • 1) t
        (Complex.exp (((-(b * t) : ℝ) : ℂ) * Complex.I) • solution d V ψ t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((-(b * t) : ℝ) : ℂ) * Complex.I)
        (((-(b * 1) : ℝ) : ℂ) * Complex.I) t :=
      (((hasDerivAt_id t).const_mul b).neg.ofReal_comp).mul_const Complex.I
    refine (h1.cexp.fun_smul (hasDerivAt_solution d V ψ t)).congr_deriv ?_
    rw [map_smul, field_apply, field_apply, add_apply, smul_apply, one_apply_eq_self, map_add,
      map_smul (phase d (-t)), phase_phase, neg_add_cancel, phase_zero]
    push_cast
    module
  have h1 := congrFun (eq_solution h) t
  simp only [mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    solution_zero] at h1
  rw [propagator_apply, propagator_apply, ← h1, map_smul]

/-- **The symmetries of the Hamiltonian are symmetries of the dynamics**: a bounded operator that
commutes with the phases of `d` and with `V` commutes with `U(t)`. -/
theorem map_propagator {S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hd : ∀ t ψ, S (phase d t ψ) = phase d t (S ψ)) (hS : ∀ ψ, S (V ψ) = V (S ψ)) (t : ℝ)
    (ψ : ℓ²(X, ℂ)) : S (propagator d hV t ψ) = propagator d hV t (S ψ) := by
  have h : ∀ t, HasDerivAt (fun t ↦ S (solution d V ψ t)) (field d V t (S (solution d V ψ t))) t :=
    fun t ↦ ((S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_solution d V ψ t)).congr_deriv (by
        change S (field d V t _) = _
        rw [field_apply, field_apply, map_smul, hd, hS, hd])
  have h1 := congrFun (eq_solution h) t
  simp only [solution_zero] at h1
  rw [propagator_apply, propagator_apply, hd, h1]

end Group

/-! ### A diagonal term and hopping terms -/

namespace FluxTail

namespace HopData

variable {K : Type*} [Fintype K] (𝓗 : HopData X K)

/-- **The dynamics of a diagonal term and hopping terms**, `U(t) = e^{-i t H}`, with no assumption
on the diagonal term. It is a strongly continuous unitary group: `LGT.propagator_add`,
`LGT.continuous_propagator`. -/
abbrev propagator (t : ℝ) : ℓ²(X, ℂ) ≃ₗᵢ[ℂ] ℓ²(X, ℂ) :=
  LGT.propagator 𝓗.diag (isSelfAdjoint_hoppingPart 𝓗) t

variable {𝓗}

/-- **The domain of the Hamiltonian** is that of its diagonal term: `H ψ` lies in `ℓ²(X)` if and
only if `Σ_x d(x)² |ψ(x)|² < ∞`. -/
theorem exists_act_iff {ψ : ℓ²(X, ℂ)} :
    (∃ h : ℓ²(X, ℂ), ∀ x, h x = 𝓗.act ψ x) ↔ Summable fun x ↦ (𝓗.diag x * ‖ψ x‖) ^ 2 := by
  rw [← IsMul.exists_iff]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h - hoppingPart 𝓗 ψ, isMul_of_domain fun x ↦ by rw [hh, act_eq]⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ + hoppingPart 𝓗 ψ, fun x ↦ by rw [lp.coeFn_add, Pi.add_apply, hφ x, act_eq]⟩

/-- **`U(t) ψ` solves `u' = -i H u`** for every `ψ` in the domain, `h = H ψ`. With
`LGT.FluxTail.HopData.propagator_act` this gives the hypotheses on `u(t) = U(t) ψ` and
`h(t) = U(t) h` of the theorems on the truncation and the spreading of the fluxes. -/
theorem hasDerivAt_propagator {ψ h : ℓ²(X, ℂ)} (hh : ∀ x, h x = 𝓗.act ψ x) (t : ℝ) :
    HasDerivAt (fun t ↦ 𝓗.propagator t ψ) (-Complex.I • 𝓗.propagator t h) t :=
  LGT.hasDerivAt_propagator _ (fun x ↦ (hh x).trans (act_eq 𝓗 ψ x)) t

/-- **`U(t) H ψ = H U(t) ψ`** for every `ψ` in the domain. -/
theorem propagator_act {ψ h : ℓ²(X, ℂ)} (hh : ∀ x, h x = 𝓗.act ψ x) (t : ℝ) (x : X) :
    𝓗.propagator t h x = 𝓗.act (𝓗.propagator t ψ) x := by
  rw [act_eq]
  exact propagator_apply_of_domain _ (fun x ↦ (hh x).trans (act_eq 𝓗 ψ x)) t x

/-- **Uniqueness**: every solution of `u' = -i H u` is `U(t) u(0)`. -/
theorem eq_propagator {u h : ℝ → ℓ²(X, ℂ)} (hu : ∀ t, HasDerivAt u (-Complex.I • h t) t)
    (hh : ∀ t x, h t x = 𝓗.act (u t) x) (t : ℝ) : u t = 𝓗.propagator t (u 0) :=
  LGT.eq_propagator _ hu (fun t x ↦ (hh t x).trans (act_eq 𝓗 (u t) x)) t

/-- A state on whose support the diagonal term is bounded lies in the domain, in particular every
state of finite support. -/
theorem exists_act_of_bounded {ψ : ℓ²(X, ℂ)} {C : ℝ} (hC : ∀ x, ψ x ≠ 0 → |𝓗.diag x| ≤ C) :
    ∃ h : ℓ²(X, ℂ), ∀ x, h x = 𝓗.act ψ x := by
  refine exists_act_iff.2 (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
    ((summable_norm_sq ψ).mul_left (C ^ 2)))
  by_cases hx : ψ x = 0
  · simp [hx]
  · rw [mul_pow, ← sq_abs (𝓗.diag x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hC x hx) 2) (by positivity)

variable (𝓗) in
/-- **Existence and uniqueness of the dynamics.** For every `ψ` with `Σ_x d(x)² |ψ(x)|² < ∞`, `d`
the diagonal term, there is exactly one solution of `u' = -i H u` with `u(0) = ψ`, at all
times. -/
theorem existsUnique_solution {ψ : ℓ²(X, ℂ)} (hψ : Summable fun x ↦ (𝓗.diag x * ‖ψ x‖) ^ 2) :
    ∃! u : ℝ → ℓ²(X, ℂ), u 0 = ψ ∧ ∃ h : ℝ → ℓ²(X, ℂ),
      (∀ t, HasDerivAt u (-Complex.I • h t) t) ∧ ∀ t x, h t x = 𝓗.act (u t) x := by
  obtain ⟨φ, hφ⟩ := IsMul.exists_iff.2 hψ
  simpa only [act_eq] using LGT.existsUnique_solution (isSelfAdjoint_hoppingPart 𝓗) hφ

/-- **A superposition of eigenvectors** evolves by the phases of its energies: the evolution in the
theorems on low-energy windows is the dynamics `U(t)`. -/
theorem propagator_evolution {ι : Type*} [Fintype ι] {ψ : ι → ℓ²(X, ℂ)} {ε : ι → ℝ}
    (hε : ∀ i x, 𝓗.act (ψ i) x = ε i * ψ i x) (c : ι → ℂ) (t : ℝ) :
    𝓗.propagator t (evolution ψ ε c 0) = evolution ψ ε c t :=
  (eq_propagator (hasDerivAt_evolution ψ ε c) (act_evolution 𝓗 hε c) t).symm

/-- **A set of configurations that no hopping term leaves is preserved by the dynamics.** -/
theorem propagator_cut {B : Set X} (hB : ∀ k x, 𝓗.perm k x ∈ B ↔ x ∈ B) (t : ℝ)
    (ψ : ℓ²(X, ℂ)) : cut B (𝓗.propagator t ψ) = 𝓗.propagator t (cut B ψ) := by
  have hhop : ∀ (c : X → ℂ) {C : ℝ} (hc : ∀ x, ‖c x‖ ≤ C) (σ : Equiv.Perm X),
      (∀ x, σ x ∈ B ↔ x ∈ B) → ∀ ψ, cut B (hopOp c hc σ ψ) = hopOp c hc σ (cut B ψ) :=
    fun c C hc σ hσ ψ ↦ lp.ext <| funext fun x ↦ by
      rw [hopOp_apply]
      by_cases hx : x ∈ B
      · rw [cut_apply_of_mem hx, cut_apply_of_mem ((hσ x).2 hx), hopOp_apply]
      · rw [cut_apply_of_notMem hx, cut_apply_of_notMem (mt (hσ x).1 hx), mul_zero]
  refine map_propagator _ (fun t ψ ↦ hhop _ _ _ (fun x ↦ Iff.rfl) ψ) (fun ψ ↦ ?_) t ψ
  simp only [hoppingPart, sum_apply, map_sum, add_apply, map_add, adjoint_hopOp]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg₂ _ (hhop _ _ _ (hB k) ψ)
    (hhop _ _ _ (fun x ↦ ?_) ψ)
  rw [← hB k, Equiv.apply_symm_apply]

end HopData

end FluxTail

end LGT
