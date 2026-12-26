/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.WegnerDual.Homology
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Ground states of a deformed `ℤ_N` gauge theory with Wegner duality

arXiv:2409.10612 deforms the `ℤ₂` lattice gauge theory in `3 + 1` dimensions without breaking its
non-invertible Wegner duality, and proves that at one point of the deformation the ground space on
the periodic cubic lattice has dimension `2³ + 1`. In Section `sec:discuss` it states, without proof,
that for `ℤ_N` there is a similar point with exactly `N³ + 1` ground states.

**The Hamiltonian.** The source writes it for `N = 2` only, eq. (3d-deformedtH'):
`(J/2) ∑_{l ⟂ p} P_l Q_p` with `P_l = (1 - X_l)/2`, `Q_p = (1 - ∏_{l ∈ p} Z_l)/2`, the sum over the pairs of
a link and a plaquette which are orthogonal and meet at a site. Here `P_l = 1 - (1/N) ∑_k X_l^k` and
`Q_p = 1 - (1/N) ∑_k B_p^k`, with `B_p` the product of the `Z_l^{±1}` around `p`: the projections on
`X_l ≠ 1` and `B_p ≠ 1`. For `N = 2` these are the projections of the source. The factor `J/2 > 0` is
left out.

**Result.** The ground space has dimension `N³ + 1` for every `N ≥ 2` if at most one of the three
extents is `1` (`finrank_groundSpace`).

The states are functions of the electric fluxes `σ : Link L → ℤ/N`, the eigenbasis of the `X_l`, as in the
source's proof for `N = 2`.
-/

open Finset

namespace LGT.WegnerDual

variable {L : Fin 3 → ℕ} [∀ i, NeZero (L i)] {N : ℕ} [NeZero N]

variable (L N) in
/-- Wave functions of the electric fluxes. -/
abbrev Wave : Type := (Link L → ZMod N) → ℂ

/-- The electric operator `X_l |σ⟩ = e^{2πi σ_l / N} |σ⟩`. -/
noncomputable def opX (l : Link L) : Module.End ℂ (Wave L N) where
  toFun ψ σ := ZMod.stdAddChar (σ l) * ψ σ
  map_add' _ _ := by funext σ; simp [mul_add]
  map_smul' _ _ := by funext σ; simp [mul_left_comm]

/-- The operator `|σ⟩ ↦ |σ + b⟩`. -/
def translate (b : Link L → ZMod N) : Module.End ℂ (Wave L N) where
  toFun ψ σ := ψ (σ - b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The operator `Z_l`, raising the flux of `l` by one. -/
def opZ (l : Link L) : Module.End ℂ (Wave L N) := translate (Pi.single l 1)

/-- The inverse of `Z_l`. -/
def opZinv (l : Link L) : Module.End ℂ (Wave L N) := translate (-Pi.single l 1)

/-- The product of the `Z_l^{±1}` around the plaquette at `r` in the directions `μ`, `ν`. -/
def opB (μ ν : Fin 3) (r : Site L) : Module.End ℂ (Wave L N) :=
  opZ (r, μ) * opZ (r + u μ, ν) * opZinv (r + u ν, μ) * opZinv (r, ν)

/-- The projection on `X_l ≠ 1`. -/
noncomputable def projX (l : Link L) : Module.End ℂ (Wave L N) :=
  1 - (N : ℂ)⁻¹ • ∑ k ∈ range N, opX l ^ k

/-- The projection on `B_p ≠ 1`. -/
noncomputable def projB (μ ν : Fin 3) (r : Site L) : Module.End ℂ (Wave L N) :=
  1 - (N : ℂ)⁻¹ • ∑ k ∈ range N, opB μ ν r ^ k

variable (L N) in
/-- **The Hamiltonian** `∑_{l ⟂ p} P_l Q_p`; the plaquettes are labelled by their normal direction `d`
and their site. -/
noncomputable def hamiltonian : Module.End ℂ (Wave L N) :=
  open Classical in ∑ l : Link L, ∑ d : Fin 3, ∑ r : Site L,
    if Perp l (d + 1) (d + 2) r then projX l * projB (d + 1) (d + 2) r else 0

/-- The Gauss operator `∏_i X_{(v,i)} X_{(v-î,i)}⁻¹`. -/
noncomputable def opG (v : Site L) : Module.End ℂ (Wave L N) where
  toFun ψ σ := (∏ i, (ZMod.stdAddChar (σ (v, i)) * ZMod.stdAddChar (-σ (v - u i, i)))) * ψ σ
  map_add' _ _ := by funext σ; simp [mul_add]
  map_smul' _ _ := by funext σ; simp [mul_left_comm]

variable (L N) in
/-- The gauge-invariant states. -/
noncomputable def physical : Submodule ℂ (Wave L N) := ⨅ v, LinearMap.ker (opG v - 1)

variable (L N) in
/-- **The ground space**: the gauge-invariant states of energy zero. The Hamiltonian is
nonnegative (`energy_nonneg`), and zero is an eigenvalue. -/
noncomputable def groundSpace : Submodule ℂ (Wave L N) :=
  physical L N ⊓ LinearMap.ker (hamiltonian L N)

/-! ### The operators in the electric basis -/

omit [∀ i, NeZero (L i)] [NeZero N] in
lemma translate_mul (b c : Link L → ZMod N) :
    (translate b * translate c : Module.End ℂ (Wave L N)) = translate (b + c) := by
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  change ψ (σ - b - c) = ψ (σ - (b + c))
  rw [sub_sub]

omit [∀ i, NeZero (L i)] [NeZero N] in
lemma opB_eq (μ ν : Fin 3) (r : Site L) :
    (opB μ ν r : Module.End ℂ (Wave L N)) = translate (bd μ ν r 1) := by
  rw [opB, opZ, opZ, opZinv, opZinv, translate_mul, translate_mul, translate_mul, bd]
  congr 1; abel

omit [∀ i, NeZero (L i)] [NeZero N] in
lemma opB_pow (μ ν : Fin 3) (r : Site L) (k : ℕ) :
    (opB μ ν r ^ k : Module.End ℂ (Wave L N)) = translate (bd μ ν r (k : ZMod N)) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, bd_zero]
    exact LinearMap.ext fun ψ ↦ funext fun σ ↦ by
      change ψ σ = ψ (σ - 0); rw [sub_zero]
  | succ k ih => rw [pow_succ, ih, opB_eq, translate_mul, ← bd_add, Nat.cast_succ]

lemma sum_range_cast (f : ZMod N → ℂ) : ∑ k ∈ range N, f k = ∑ a, f a := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.succ_pred (NeZero.ne N)).symm⟩
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f (k : ZMod (m + 1)))]
  exact sum_congr rfl fun t _ ↦ congrArg f (ZMod.natCast_zmod_val (n := m + 1) t)

omit [∀ i, NeZero (L i)] in
lemma projB_apply (μ ν : Fin 3) (r : Site L) (ψ : Wave L N) (σ : Link L → ZMod N) :
    projB μ ν r ψ σ = ψ σ - (N : ℂ)⁻¹ * ∑ a, ψ (σ - bd μ ν r a) := by
  rw [← sum_range_cast fun a ↦ ψ (σ - bd μ ν r a)]
  simp only [projB, opB_pow, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Module.End.one_apply]
  rfl

omit [∀ i, NeZero (L i)] in
lemma opX_pow_apply (l : Link L) (k : ℕ) (ψ : Wave L N) (σ : Link L → ZMod N) :
    (opX l ^ k) ψ σ = ZMod.stdAddChar ((k : ZMod N) * σ l) * ψ σ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ZMod.stdAddChar (σ l) * ((opX l ^ k) ψ σ) = _
    rw [ih, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; push_cast; ring

omit [∀ i, NeZero (L i)] in
lemma projX_apply (l : Link L) (ψ : Wave L N) (σ : Link L → ZMod N) :
    projX l ψ σ = if σ l = 0 then 0 else ψ σ := by
  have h : projX l ψ σ = ψ σ - (N : ℂ)⁻¹ * ∑ k ∈ range N, (opX l ^ k) ψ σ := by
    simp [projX, LinearMap.sum_apply, Finset.sum_apply]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [h]
  simp only [opX_pow_apply, ← sum_mul]
  rw [sum_range_cast fun a ↦ ZMod.stdAddChar (a * σ l)]
  have h2 : ∑ a : ZMod N, ZMod.stdAddChar (a * σ l) = if σ l = 0 then (N : ℂ) else 0 := by
    have := AddChar.sum_mulShift (σ l) (ZMod.isPrimitive_stdAddChar N)
    simpa [ZMod.card] using this
  rw [h2]
  split_ifs with h0
  · rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul, sub_self]
  · simp

lemma mem_physical {ψ : Wave L N} :
    ψ ∈ physical L N ↔ ∀ σ, σ ∉ cycles L (ZMod N) → ψ σ = 0 := by
  have hG (v : Site L) (σ : Link L → ZMod N) :
      opG v ψ σ = ZMod.stdAddChar ((cubicTorus L).divergence σ v) * ψ σ := by
    change (∏ i, _) * ψ σ = _
    rw [divergence_apply, AddChar.map_sum_eq_prod]
    congr 1
    exact prod_congr rfl fun i _ ↦ by rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  have hinj : Function.Injective (ZMod.stdAddChar (N := N)) := ZMod.injective_stdAddChar
  simp only [physical, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    Module.End.one_apply]
  constructor
  · intro h σ hσ
    obtain ⟨v, hv⟩ : ∃ v, (cubicTorus L).divergence σ v ≠ 0 := by
      by_contra! h'; exact hσ h'
    have h1 := congrFun (h v) σ
    rw [hG] at h1
    by_contra h0
    have h2 : ZMod.stdAddChar ((cubicTorus L).divergence σ v) = (1 : ℂ) :=
      mul_right_cancel₀ h0 (by rw [h1, one_mul])
    exact hv (hinj (by rw [h2, AddChar.map_zero_eq_one]))
  · intro h v
    funext σ
    rw [hG]
    by_cases hσ : σ ∈ cycles L (ZMod N)
    · rw [hσ v, AddChar.map_zero_eq_one, one_mul]
    · rw [h σ hσ, mul_zero]

end LGT.WegnerDual
