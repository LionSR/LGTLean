/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionExchange
import LGTLean.Models.TruncatedU1.StrongCouplingEffective

/-!
# The electric vacuum of a truncated `U(1)` theory at strong coupling, to second order

Consider the Hamiltonian of a `U(1)` lattice gauge theory with fermionic matter on any finite
lattice,
```
H = λ Σ_e E_e² + Σ_v m_v n_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.),
```
`λ = e²/2`, with links of finitely many integer fluxes (`LGT.TruncatedU1.model`), and let `P` be the
projection onto the configurations without electric flux (`LGT.TruncatedU1.vacuumProj`). A hop
along a link excites this link to `E_e² = 1`, and a plaquette that follows no link twice excites
its links, `|p|` in number, to `Σ_e E_e² = |p|`. Hence the second-order effective Hamiltonian on
this space is explicit,
```
Σ_v m_v n_v - λ⁻¹ Σ_e |t_e|² (n_x - n_y)² - λ⁻¹ Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p')
```
where `x`, `y` are the ends of `e` and the last sum is over the pairs of plaquettes with opposite
flows: a charge that hops to the next vertex and back lowers the energy of a link by
`|t_e|² / λ` if exactly one of its ends is occupied. With `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`,
`J = 2 g e^{2 κ₀} t + e^{κ₀} μ + p e^{l κ₀} β`, there is for every order `1 ≤ n ≤ λ / λ₁` a unitary
`Y` such that `Y H Y* P` differs from this operator times `P` by at most
```
2^{-n} · 2 J + (5 / 8) n (λ₁ / λ)² J
```
per vertex (`LGT.TruncatedU1.exists_norm_conj_mul_vacuumProj_sub_le`). Neither the volume nor the
cutoff of the flux enters. For several components of the fermions `(n_x - n_y)²` is replaced by
`N_x + N_y - 2 Π_{xy}` with the exchange `Π_{xy}` of the components. It is assumed that the link
variable is unitary at zero flux (`LGT.FluxLink.IsUnitaryAtZero`), as it is for the truncation to
the fluxes `-f, …, f`, `f ≥ 1`.

**Scope restriction (truncation):** the flux takes finitely many values on every link. The constants
do not depend on the cutoff. See `docs/paper-gaps/truncated_u1_protection.tex`.

Source of the Hamiltonian: arXiv:1409.3085v2, `Hint` (lines 343–351), `mag` (lines 387–390),
`electricp` (lines 403–406), with the truncation of lines 569–573. The effective Hamiltonian is an
application of `LGTLean/Net/LocalSchriefferWolff/KernelSecondOrder.lean` and is ours.

## Main definitions

* `LGT.TruncatedU1.vacuumProj` — the projection onto the configurations without flux.
* `LGT.FluxLink.IsUnitaryAtZero` — the link variable and its adjoint are inverse to each other on
  the states of flux zero.

## Main results

* `LGT.TruncatedU1.isReducedResolvent_vacuumProj`.
* `LGT.TruncatedU1.ShiftsFlux.vacuumProj_mul_inv_mul`,
  `LGT.TruncatedU1.ShiftsFlux.vacuumProj_mul_inv_mul_eq_zero` — the reduced resolvent
  between two matrices that shift the flux.
* `LGT.TruncatedU1.IsFluxFermionSystem.hop_mul_hop_mul_vacuumProj` — a hop and its return.
* `LGT.TruncatedU1.IsFluxFermionSystem.vacuumProj_mul_inv_mul_vacuumProj` — the second order.
* `LGT.TruncatedU1.IsFluxFermionSystem.exists_norm_conj_mul_vacuumProj_sub_le`,
  `LGT.TruncatedU1.IsFluxFermionSystem.exists_norm_conj_sub_exchange_mul_le` — any number of
  components, and the states with one fermion at every vertex.
* `LGT.TruncatedU1.exists_norm_conj_mul_vacuumProj_sub_le`,
  `LGT.TruncatedU1.exists_norm_conj_mul_vacuumProj_sub_le_hypercubic`.
-/

open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

/-- **The link variable is unitary at zero flux**: `U† U |x⟩ = U U† |x⟩ = |x⟩` for the basis states
`x` of flux zero. -/
def FluxLink.IsUnitaryAtZero {X : Type*} (F : FluxLink ℂ X) : Prop :=
  ∀ x, F.flux x = 0 → (F.lower * F.raise) (Finsupp.single x 1) = Finsupp.single x 1 ∧
    (F.raise * F.lower) (Finsupp.single x 1) = Finsupp.single x 1

/-- The truncation of the link of `U(1)` to the fluxes `-f, …, f` with `f ≥ 1` is unitary at zero
flux. -/
theorem FluxLink.isUnitaryAtZero_truncated {f : ℕ} (hf : 0 < f) :
    (FluxLink.truncated f).IsUnitaryAtZero := by
  rintro ⟨x, hx⟩ (rfl : x = 0)
  have hl (y : Icc (-f : ℤ) f) : (FluxLink.truncated f).lower (Finsupp.single y 1) =
      if h : y.val - 1 ∈ Icc (-f : ℤ) f then Finsupp.single ⟨y.val - 1, h⟩ 1 else 0 := by
    change Finsupp.lsum ℂ _ _ = _
    rw [Finsupp.lsum_single]
    split_ifs <;> simp
  have hr (y : Icc (-f : ℤ) f) := FluxLink.weighted_raise_single (Icc (-f : ℤ) f) (fun _ ↦ 1) y
  constructor
  · rw [mul_apply_eq_comp, FluxLink.truncated, hr, dite_eq_left (by simp; lia)]
    exact (hl _).trans (by simp)
  · rw [mul_apply_eq_comp, hl, dite_eq_left (by simp; lia)]
    exact (hr _).trans (by simp)

namespace TruncatedU1

open ManyBody ManyBody.Potential PeriodicAverage GaugeSystem HardCoreBoson

/-! ### The configurations without flux -/

section Vacuum

variable {M E : Type*} [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E] {X : E → Type*}
  [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] (F : ∀ e, FluxLink ℂ (X e))

variable (M) in
/-- **The projection onto the configurations without electric flux.** -/
def vacuumProj : Matrix ((∀ e, X e) × M) ((∀ e, X e) × M) ℂ :=
  Matrix.diagonal fun q ↦ if electricSquare F q = 0 then 1 else 0

omit [Fintype M] [DecidableEq M] [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
theorem electricSquare_eq_zero_iff {q : (∀ e, X e) × M} :
    electricSquare F q = 0 ↔ ∀ e, (F e).flux (q.1 e) = 0 := by
  rw [electricSquare, sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- **The reduced resolvent of the electric energy at the vacuum** is the diagonal matrix
`1 / Σ_e E_e²` off the vacuum. -/
theorem isReducedResolvent_vacuumProj :
    IsReducedResolvent (vacuumProj M F) (intDiagonal (electricSquare (M := M) F)) 0
      (Matrix.diagonal fun q ↦ ((electricSquare F q : ℤ) : ℂ)⁻¹) := by
  refine .of_zero ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [intDiagonal, vacuumProj, diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_sub, ← Matrix.diagonal_zero (n := (∀ e, X e) × M) (α := ℂ)]
    congr 1
    funext q
    by_cases h : electricSquare F q = 0
    · simp [h]
    · simp [h]

namespace ShiftsFlux

variable {F} {a b : E → ℤ} {K K' : Matrix ((∀ e, X e) × M) ((∀ e, X e) × M) ℂ}

/-- A matrix that changes the flux of some link has no matrix elements in the vacuum. -/
theorem vacuumProj_mul_mul_vacuumProj (h : ShiftsFlux F a K) (ha : a ≠ 0) :
    vacuumProj M F * K * vacuumProj M F = 0 := by
  ext q q'
  rw [vacuumProj, mul_diagonal, diagonal_mul, Matrix.zero_apply]
  by_contra hne
  have h1 := right_ne_zero_of_mul hne
  have h2 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have h1' := (electricSquare_eq_zero_iff F).mp (ite_ne_right_iff.mp h1).1
  have h2' := (electricSquare_eq_zero_iff F).mp (ite_ne_right_iff.mp h2).1
  refine ha (funext fun e ↦ ?_)
  have h4 := h q q' h3 e
  rw [h1', h2', zero_add] at h4
  exact h4.symm

/-- A matrix that does not change the flux commutes with the projection onto the vacuum. -/
theorem commute_vacuumProj (h : ShiftsFlux F 0 K) :
    Commute (intDiagonal (electricSquare F)) K := by
  ext q q'
  rw [intDiagonal, diagonal_mul, mul_diagonal]
  by_cases h0 : K q q' = 0
  · rw [h0, mul_zero, zero_mul]
  · have h1 : electricSquare F q = electricSquare F q' := sum_congr rfl fun e _ ↦ by
      rw [h q q' h0 e, Pi.zero_apply, add_zero]
    rw [h1, mul_comm]

/-- **The energy of an excitation of the vacuum**: a matrix that shifts the fluxes by `a` takes the
vacuum to the eigenspace `Σ_e a_e²` of the electric energy. -/
theorem mul_vacuumProj (h : ShiftsFlux F a K) :
    intDiagonal (electricSquare F) * (K * vacuumProj M F) =
      ((∑ e, a e ^ 2 : ℤ) : ℂ) • (K * vacuumProj M F) := by
  ext q q'
  rw [Matrix.smul_apply, intDiagonal, diagonal_mul, vacuumProj, mul_diagonal, smul_eq_mul]
  by_cases h0 : K q q' = 0
  · simp [h0]
  by_cases h1 : electricSquare F q' = 0
  · have h2 := (electricSquare_eq_zero_iff F).mp h1
    have h3 : electricSquare F q = ∑ e, a e ^ 2 := sum_congr rfl fun e _ ↦ by
      rw [h q q' h0 e, h2 e, zero_add]
    rw [h3]
  · simp [h1]

variable {R : Matrix ((∀ e, X e) × M) ((∀ e, X e) × M) ℂ}
  (hR : IsReducedResolvent (vacuumProj M F) (intDiagonal (electricSquare F)) 0 R)
include hR

/-- **The reduced resolvent between two matrices that shift the fluxes** by `a` and `b ≠ 0`:
`P K R K' P = (Σ_e b_e²)⁻¹ P K K' P`. -/
theorem vacuumProj_mul_inv_mul (h' : ShiftsFlux F b K') (hb : ∑ e, b e ^ 2 ≠ 0) :
    vacuumProj M F * K * R * K' * vacuumProj M F =
      ((∑ e, b e ^ 2 : ℤ) : ℂ)⁻¹ • (vacuumProj M F * (K * K') * vacuumProj M F) := by
  rw [mul_assoc _ K', mul_assoc _ R, hR.res_mul_eq (Int.cast_ne_zero.mpr hb) h'.mul_vacuumProj,
    sub_zero, mul_smul_comm]
  simp only [mul_assoc]

/-- The product of two matrices that shift the fluxes by `a` and `b` contributes to the second order
only if `a + b = 0`. -/
theorem vacuumProj_mul_inv_mul_eq_zero (h : ShiftsFlux F a K) (h' : ShiftsFlux F b K')
    (hb : ∑ e, b e ^ 2 ≠ 0) (hab : a + b ≠ 0) :
    vacuumProj M F * K * R * K' * vacuumProj M F = 0 := by
  rw [vacuumProj_mul_inv_mul hR h' hb, (h.mul h').vacuumProj_mul_mul_vacuumProj hab, smul_zero]

end ShiftsFlux

end Vacuum

/-! ### A hop and its return -/

section Hop

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] {XM : V → Type*}
  [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)] {F : ∀ e, FluxLink ℂ (X e)}
  {link : ∀ e, GaugeLink D (Module.End ℂ (X e →₀ ℂ))}
  {matter : ∀ v, Matter D (Module.End ℂ (XM v →₀ ℂ))} {τ : ∀ v, Module.End ℂ (XM v →₀ ℂ)}

set_option hygiene false in
/-- The gauge system on the matrices of the configurations. -/
local notation "𝕊" => configurationSystem Λ link matter

set_option quotPrecheck false in
/-- The projection onto the configurations without flux. -/
local notation "𝒫" => vacuumProj (∀ v, XM v) F

/-- An operator of a link that fixes the states of flux zero acts trivially on the vacuum. -/
theorem linkEmb_mul_vacuumProj {e : E} {K : Module.End ℂ (X e →₀ ℂ)}
    (hK : ∀ x, (F e).flux x = 0 → K (Finsupp.single x 1) = Finsupp.single x 1) :
    (𝕊).linkEmb e K * 𝒫 = 𝒫 := by
  ext q q'
  rw [vacuumProj, mul_diagonal, configurationSystem_linkEmb_apply, diagonal_apply]
  by_cases h : electricSquare F q' = 0
  · rw [ite_eq_left h, mul_one, hK _ ((electricSquare_eq_zero_iff F).mp h e),
      Finsupp.single_apply]
    by_cases hq : q = q'
    · subst hq
      simp [h]
    · rw [ite_eq_right hq]
      by_cases h1 : q.2 = q'.2 ∧ ∀ f, f ≠ e → q.1 f = q'.1 f
      · rw [ite_eq_left h1, ite_eq_right]
        intro h2
        refine hq (Prod.ext (funext fun f ↦ ?_) h1.1)
        by_cases hf : f = e
        · rw [hf, h2]
        · exact h1.2 f hf
      · rw [ite_eq_right h1]
  · by_cases hq : q = q'
    · subst hq
      simp [h]
    · simp [h, hq]

/-- The shift of the flux by a hop along a link. -/
private def hopShift : E × Bool → E → ℤ
  | (e, false) => Pi.single e 1
  | (e, true) => -Pi.single e 1

private theorem sum_hopShift_sq (i : E × Bool) : ∑ e, hopShift i e ^ 2 = 1 := by
  obtain ⟨e, _ | _⟩ := i <;>
    simp [hopShift, Pi.single_apply, ite_pow]

omit [Fintype E] in
private theorem hopShift_add_ne_zero {i j : E × Bool} (hij : j ≠ (i.1, !i.2)) :
    hopShift i + hopShift j ≠ 0 := by
  obtain ⟨e, x⟩ := i
  obtain ⟨f, y⟩ := j
  intro h0
  have h1 := congrFun h0 e
  by_cases hf : e = f
  · subst hf
    cases x <;> cases y <;> simp_all [hopShift]
  · cases x <;> cases y <;> simp [hopShift, hf] at h1

namespace IsFluxFermionSystem

variable (hS : IsFluxFermionSystem F link matter τ) {P : Type*} {h : ∀ e, X e → ℝ}
  {M : ∀ v, Module.End ℂ (XM v →₀ ℂ)} {hM : ∀ v, M v ∈ (matter v).invariants}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

/-- The Kogut–Susskind structure of the Hamiltonian. -/
local notation "𝕂" => hS.hamiltonian Λ h M hM plaq β t

private theorem shiftsFlux_hop (i : E × Bool) :
    ShiftsFlux F (hopShift i) ((𝕂).fermionicTerm τ (.inr (.inr (.inr i)))) := by
  obtain ⟨e, _ | _⟩ := i
  · have h1 := (ShiftsFlux.fermionHopping (Λ := Λ) (matter := matter) hS.isLinkVariable τ
      (.forward e (.nil _))).smul (t e)
    rwa [Lattice.Path.flow, Lattice.Path.flow, add_zero] at h1
  · have h1 := (ShiftsFlux.fermionHopping (Λ := Λ) (matter := matter) hS.isLinkVariable τ
      (.backward e (.nil _))).smul (star (t e))
    rwa [Lattice.Path.flow, Lattice.Path.flow, add_zero] at h1

private theorem fermionicTerm_hop_false (e : E) :
    (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, false)))) =
      t e • ∑ a, (𝕊).jwCreation τ (Λ.src e) a *
        ((𝕊).linkEmb e (F e).raise * (𝕊).jwAnnihilation τ (Λ.dst e) a) := by
  change t e • GaugeSystem.fermionHopping _ _ (.forward e (.nil _)) = _
  rw [GaugeSystem.fermionHopping, wilsonLine_forward, wilsonLine_nil, Matrix.mul_one]
  refine congrArg _ (sum_congr rfl fun a _ ↦ congrArg _ ?_)
  refine (sum_eq_single a (fun b _ hb ↦ ?_) fun h ↦ absurd (mem_univ a) h).trans ?_
  · change (𝕊).linkEmb e ((link e).U a b) * _ = 0
    rw [(hS.isLinkVariable e).U, ite_eq_right hb.symm, map_zero, zero_mul]
  · change (𝕊).linkEmb e ((link e).U a a) * _ = _
    rw [(hS.isLinkVariable e).U, ite_eq_left rfl]

private theorem fermionicTerm_hop_true (e : E) :
    (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, true)))) =
      star (t e) • ∑ a, (𝕊).jwCreation τ (Λ.dst e) a *
        ((𝕊).linkEmb e (F e).lower * (𝕊).jwAnnihilation τ (Λ.src e) a) := by
  change star (t e) • GaugeSystem.fermionHopping _ _ (.backward e (.nil _)) = _
  rw [GaugeSystem.fermionHopping, wilsonLine_backward, wilsonLine_nil, Matrix.mul_one]
  refine congrArg _ (sum_congr rfl fun a _ ↦ congrArg _ ?_)
  refine (sum_eq_single a (fun b _ hb ↦ ?_) fun h ↦ absurd (mem_univ a) h).trans ?_
  · change (𝕊).linkEmb e ((link e).Urev a b) * _ = 0
    rw [(hS.isLinkVariable e).Urev, ite_eq_right hb.symm, map_zero, zero_mul]
  · change (𝕊).linkEmb e ((link e).Urev a a) * _ = _
    rw [(hS.isLinkVariable e).Urev, ite_eq_left rfl]

/-- **The two hops along a link, one after the other in both orders, on the vacuum**: with
`x ≠ y` the ends of the link they add up to `|t_e|² (N_x + N_y - 2 Π_{xy})`. -/
theorem hop_mul_hop_mul_vacuumProj {e : E} (hloop : Λ.src e ≠ Λ.dst e)
    (hU : (F e).IsUnitaryAtZero) :
    ∑ x : Bool, (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, x)))) *
        (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, !x)))) * 𝒫 =
      ((‖t e‖ ^ 2 : ℝ) : ℂ) • (((𝕊).fermionNumber τ (Λ.src e) + (𝕊).fermionNumber τ (Λ.dst e) -
        2 • (𝕊).fermionExchange τ (Λ.src e) (Λ.dst e)) * 𝒫) := by
  have ht : t e * star (t e) = ((‖t e‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hJ := hS.isJWString
  have hc := hS.isCAR
  have h1 : (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, false)))) *
      (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, true)))) * 𝒫 =
      ((‖t e‖ ^ 2 : ℝ) : ℂ) • (((𝕊).fermionNumber τ (Λ.src e) -
        (𝕊).fermionExchange τ (Λ.src e) (Λ.dst e)) * 𝒫) := by
    rw [fermionicTerm_hop_false, fermionicTerm_hop_true, smul_mul_smul_comm, ht,
      hop_mul_hop hJ hc hloop, smul_mul_assoc, mul_assoc,
      linkEmb_mul_vacuumProj fun x hx ↦ (hU x hx).2]
  have h2 : (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, true)))) *
      (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, false)))) * 𝒫 =
      ((‖t e‖ ^ 2 : ℝ) : ℂ) • (((𝕊).fermionNumber τ (Λ.dst e) -
        (𝕊).fermionExchange τ (Λ.src e) (Λ.dst e)) * 𝒫) := by
    rw [fermionicTerm_hop_false, fermionicTerm_hop_true, smul_mul_smul_comm, mul_comm (star _), ht,
      hop_mul_hop hJ hc hloop.symm, smul_mul_assoc, mul_assoc,
      linkEmb_mul_vacuumProj fun x hx ↦ (hU x hx).1, fermionExchange_comm hJ hc hloop.symm]
  rw [Fintype.sum_bool]
  refine (congrArg₂ (· + ·) h2 h1).trans ?_
  rw [← smul_add, ← add_mul, two_nsmul]
  congr 2
  abel

variable [Fintype P]

/-- **The second order on the vacuum.** For plaquettes that follow no link twice and have at least
two links, on a lattice without loops, `P H R H P` is
`Σ_e |t_e|² (N_x + N_y - 2 Π_{xy}) P + Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p') P`,
where `H` is the sum of the plaquettes and the hops and the last sum is over the pairs of
plaquettes with opposite flows. -/
theorem vacuumProj_mul_inv_mul_vacuumProj (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hU : ∀ e, (F e).IsUnitaryAtZero) (hcard : ∀ p, #(plaq p).2.links = (plaq p).2.length)
    (hlen : ∀ p, 2 ≤ (plaq p).2.length)
    {R : Matrix ((∀ e, X e) × (∀ v, XM v)) ((∀ e, X e) × (∀ v, XM v)) ℂ}
    (hR : IsReducedResolvent 𝒫 (intDiagonal (electricSquare F)) 0 R) :
    𝒫 * (∑ i : P ⊕ (E × Bool), (𝕂).fermionicTerm τ (.inr (.inr i))) * R *
        (∑ i : P ⊕ (E × Bool), (𝕂).fermionicTerm τ (.inr (.inr i))) * 𝒫 =
      (∑ e, ((‖t e‖ ^ 2 : ℝ) : ℂ) • ((𝕊).fermionNumber τ (Λ.src e) +
            (𝕊).fermionNumber τ (Λ.dst e) - 2 • (𝕊).fermionExchange τ (Λ.src e) (Λ.dst e)) +
        ∑ q : P × P with (plaq q.1).2.flow + (plaq q.2).2.flow = 0,
          (β q.1 * β q.2 / (plaq q.2).2.length) •
            ((𝕊).wilsonLoop (plaq q.1).2 * (𝕊).wilsonLoop (plaq q.2).2)) * 𝒫 := by
  have hpl (p : P) : ShiftsFlux F (plaq p).2.flow ((𝕂).fermionicTerm τ (.inr (.inr (.inl p)))) :=
    (ShiftsFlux.wilsonLoop hS.isLinkVariable (plaq p).2).smul (β p)
  have hh (i : E × Bool) : ShiftsFlux F (hopShift i) ((𝕂).fermionicTerm τ (.inr (.inr (.inr i)))) :=
    hS.shiftsFlux_hop i
  have h2 (p : P) : ∑ e, (plaq p).2.flow e ^ 2 = (plaq p).2.length :=
    Lattice.Path.sum_flow_sq_eq_length _ (hcard p)
  have h20 (p : P) : ∑ e, (plaq p).2.flow e ^ 2 ≠ 0 := by rw [h2]; have := hlen p; lia
  have h10 (i : E × Bool) : ∑ e, hopShift i e ^ 2 ≠ 0 := by rw [sum_hopShift_sq]; exact one_ne_zero
  have hne (p : P) (i : E × Bool) : (plaq p).2.flow ≠ -hopShift i := fun h0 ↦ by
    have h1 := h2 p
    rw [h0] at h1
    simp only [Pi.neg_apply, neg_sq, sum_hopShift_sq] at h1
    have := hlen p
    lia
  simp only [mul_sum, sum_mul]
  rw [sum_comm, ← Fintype.sum_prod_type', Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type]
  have hph (p : P) (i : E × Bool) : 𝒫 * (𝕂).fermionicTerm τ (.inr (.inr (.inl p))) * R *
      (𝕂).fermionicTerm τ (.inr (.inr (.inr i))) * 𝒫 = 0 :=
    (hpl p).vacuumProj_mul_inv_mul_eq_zero hR (hh i) (h10 i) fun h0 ↦
      hne p i (eq_neg_of_add_eq_zero_left h0)
  have hhp (p : P) (i : E × Bool) : 𝒫 * (𝕂).fermionicTerm τ (.inr (.inr (.inr i))) * R *
      (𝕂).fermionicTerm τ (.inr (.inr (.inl p))) * 𝒫 = 0 :=
    (hh i).vacuumProj_mul_inv_mul_eq_zero hR (hpl p) (h20 p) fun h0 ↦
      hne p i (eq_neg_of_add_eq_zero_right h0)
  have hred {K : Matrix ((∀ e, X e) × (∀ v, XM v)) ((∀ e, X e) × (∀ v, XM v)) ℂ}
      (hK : ShiftsFlux F 0 K) : 𝒫 * K * 𝒫 = K * 𝒫 := by
    rw [(hR.commute_proj hK.commute_vacuumProj).eq, mul_assoc, hR.isIdempotentElem.eq]
  have hpp (p p' : P) : 𝒫 * (𝕂).fermionicTerm τ (.inr (.inr (.inl p))) * R *
      (𝕂).fermionicTerm τ (.inr (.inr (.inl p'))) * 𝒫 =
      if (plaq p).2.flow + (plaq p').2.flow = 0 then
        (β p * β p' / (plaq p').2.length) • ((𝕊).wilsonLoop (plaq p).2 *
          (𝕊).wilsonLoop (plaq p').2) * 𝒫 else 0 := by
    split_ifs with h0
    · rw [ShiftsFlux.vacuumProj_mul_inv_mul hR (hpl p') (h20 p'), hred (h0 ▸ (hpl p).mul (hpl p')),
        h2]
      change _ • ((β p • _) * (β p' • _) * _) = _
      rw [smul_mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, Int.cast_natCast]
      congr 1
      ring
    · exact (hpl p).vacuumProj_mul_inv_mul_eq_zero hR (hpl p') (h20 p') h0
  have hhh (i j : E × Bool) : 𝒫 * (𝕂).fermionicTerm τ (.inr (.inr (.inr i))) * R *
      (𝕂).fermionicTerm τ (.inr (.inr (.inr j))) * 𝒫 =
      if j = (i.1, !i.2) then (𝕂).fermionicTerm τ (.inr (.inr (.inr i))) *
        (𝕂).fermionicTerm τ (.inr (.inr (.inr j))) * 𝒫 else 0 := by
    split_ifs with h0
    · have h3 : hopShift i + hopShift j = 0 := by
        obtain ⟨e, _ | _⟩ := i <;> simp [h0, hopShift]
      rw [ShiftsFlux.vacuumProj_mul_inv_mul hR (hh j) (h10 j), hred (h3 ▸ (hh i).mul (hh j)),
        sum_hopShift_sq, Int.cast_one, inv_one, one_smul]
    · exact (hh i).vacuumProj_mul_inv_mul_eq_zero hR (hh j) (h10 j) (hopShift_add_ne_zero h0)
  simp only [hpp, hph, hhp, hhh, sum_const_zero, add_zero, zero_add, sum_ite_eq', mem_univ,
    ite_true]
  rw [add_comm, add_mul, sum_mul, sum_mul, sum_filter,
    ← Fintype.sum_prod_type', Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (sum_congr rfl fun e _ ↦ ?_) rfl
  rw [smul_mul_assoc]
  exact hS.hop_mul_hop_mul_vacuumProj (hloop e) (hU e)

/-! ### The effective Hamiltonian -/

omit h

variable {ρ : P → P} (hρ : (𝕊).IsOrientationReversal plaq β ρ)
  (hMτ : ∀ v, Commute (τ v) (M v)) (hMs : ∀ v, IsSelfAdjoint ((𝕊).matterEmb v (M v)))
  (hU : ∀ e, (F e).IsUnitaryAtZero) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
  (hcard : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hlen : ∀ p, 2 ≤ (plaq p).2.length)
  {g p l : ℕ} {μ β₀ t₀ : ℝ≥0} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
  (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ l)
  (hμ : ∀ v, ‖(𝕊).matterEmb v (M v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
  {κ₀ κ' lam J : ℝ} {m : ℕ}
  (hJ : J = couplingStrength g p l 0 0 (Fintype.card n) 0 μ β₀ t₀ 0 κ₀)
  (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hm : 0 < m)
  (hlam : m * energyScale J κ₀ κ' ≤ lam)
include hρ hMτ hMs hU hloop hcard hlen hg hp hsz hμ hβ ht hJ hl hκ' hκ hm hlam

/-- **The effective Hamiltonian of fermions with integer electric flux at strong coupling on the
electric vacuum, to second order**, on any finite lattice without loops whose plaquettes follow no
link twice and have at least two links. For `0 ≤ κ' < κ₀`, `m ≥ 1` and `λ ≥ m λ₁`,
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, with `N_c` components of the fermions and
`J = 2 g e^{2 κ₀} N_c t + e^{κ₀} μ + p e^{l κ₀} N_c β`, there is a unitary `Y` such that on the
configurations without flux `Y H Y*` is
```
Σ_v M_v - λ⁻¹ (Σ_e |t_e|² (N_x + N_y - 2 Π_{xy}) + Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p'))
```
with the last sum over the pairs of plaquettes with opposite flows, up to
`|V| (2^{-m} · 2 J + (5 / 8) m (λ₁ / λ)² J)`. `Y` commutes with every operator that commutes with
the electric energy and with the terms of the Hamiltonian. The operators `M_v` are arbitrary even
invariant ones: masses, chemical potentials of the components, a repulsion. -/
theorem exists_norm_conj_mul_vacuumProj_sub_le :
    ∃ Y ∈ unitary (Matrix ((∀ e, X e) × (∀ v, XM v)) ((∀ e, X e) × (∀ v, XM v)) ℂ),
      (∀ A, Commute A (intDiagonal (electricSquare F)) →
        (∀ i, Commute A ((hS.hamiltonian Λ (fun _ _ ↦ 0) M hM plaq β t).fermionicTerm τ i)) →
          Commute A Y) ∧
      ‖Y * (hS.hamiltonian Λ (fun e x ↦ lam * ((F e).flux x : ℝ) ^ 2) M hM plaq β
            t).fermionicHamiltonian τ * star Y * vacuumProj _ F -
          (∑ v, (𝕊).matterEmb v (M v) -
            lam⁻¹ • (∑ e, ((‖t e‖ ^ 2 : ℝ) : ℂ) • ((𝕊).fermionNumber τ (Λ.src e) +
                (𝕊).fermionNumber τ (Λ.dst e) - 2 • (𝕊).fermionExchange τ (Λ.src e) (Λ.dst e)) +
              ∑ q : P × P with (plaq q.1).2.flow + (plaq q.2).2.flow = 0,
                (β q.1 * β q.2 / (plaq q.2).2.length) •
                  ((𝕊).wilsonLoop (plaq q.1).2 * (𝕊).wilsonLoop (plaq q.2).2))) *
              vacuumProj _ F‖ ≤
        Fintype.card V * ((1 / 2) ^ m * (2 * J) +
          5 / 8 * m * (energyScale J κ₀ κ' / lam) ^ 2 * J) := by
  subst hJ
  obtain ⟨Y, D', V', K₂, H⟩ := hS.exists_isEffectiveHamiltonian_electric (J := Empty) (b := 0)
    (r := 0) (δ := 0) (T := Empty.elim) (W := Empty.elim) (m := m) (Q := 0) hM hρ hMτ hMs
    ⟨fun _ _ ↦ .zero_left _, fun _ _ _ _ _ ↦ .zero_right _, fun _ _ _ _ ↦ .zero_right _,
      fun _ ↦ .zero_right _⟩ (fun _ _ _ ↦ .zero_right _) (fun j ↦ j.elim) hg hp
    hsz (fun x ↦ by simp) (fun j ↦ j.elim) hμ hβ ht (fun j ↦ j.elim) (fun j ↦ j.elim)
    (fun j ↦ j.elim) hl hκ' hκ hm (by simpa using hlam)
  refine ⟨Y, H.mem_unitary, fun A hA hAi ↦ (H.commute A hA fun i ↦ ?_).1, ?_⟩
  · obtain i | j := i
    exacts [hAi i, j.elim]
  have hR := isReducedResolvent_vacuumProj (M := ∀ v, XM v) F
  have h1 := H.norm_conj_mul_proj_sub_le (q := 0) (P := 𝒫)
    (by rwa [Complex.ofReal_zero])
  set K := hS.hamiltonian Λ (fun _ _ ↦ 0) M hM plaq β t with hK
  set B := ∑ i : P ⊕ (E × Bool), K.fermionicTerm τ (.inr (.inr i)) with hB
  set M₀ := ∑ v, (𝕊).matterEmb v (M v) with hM₀
  have h2 : K.fermionicHamiltonian τ = M₀ + B := by
    rw [KogutSusskind.fermionicHamiltonian, Fintype.sum_sum_type, Fintype.sum_sum_type, ← hB]
    have h3 (e : E) : K.fermionicTerm τ (.inl e) = 0 := by
      change (𝕊).linkEmb e (diagEnd fun _ ↦ ((0 : ℝ) : ℂ)) = 0
      rw [configurationSystem_linkEmb_diagEnd, Complex.ofReal_zero]
      exact Matrix.diagonal_zero
    rw [sum_eq_zero fun e _ ↦ h3 e, zero_add]
    rfl
  have hc : Commute (intDiagonal (electricSquare F)) M₀ :=
    Commute.sum_right _ _ _ fun v _ ↦ (ShiftsFlux.matterEmb v (M v)).commute_vacuumProj
  have hB0 : 𝒫 * B * 𝒫 = 0 := by
    rw [hB, mul_sum, sum_mul]
    refine sum_eq_zero fun i _ ↦ ?_
    have hne {a : E → ℤ} (ha : ∑ e, a e ^ 2 ≠ 0) : a ≠ 0 := by
      rintro rfl
      simp at ha
    rcases i with p | i
    · refine ((ShiftsFlux.wilsonLoop hS.isLinkVariable (plaq p).2).smul
        (β p)).vacuumProj_mul_mul_vacuumProj (hne ?_)
      rw [Lattice.Path.sum_flow_sq_eq_length _ (hcard p)]
      have := hlen p
      lia
    · refine (hS.shiftsFlux_hop i).vacuumProj_mul_mul_vacuumProj (hne ?_)
      rw [sum_hopShift_sq]
      exact one_ne_zero
  have h3 := hS.vacuumProj_mul_inv_mul_vacuumProj (Λ := Λ) (h := fun _ _ ↦ 0)
    (M := M) (hM := hM) (plaq := plaq) (β := β) (t := t) hloop hU hcard hlen hR
  rw [← hK, ← hB] at h3
  have h4 : ∑ i, Sum.elim (K.fermionicTerm τ) (Empty.elim : Empty → _) i =
      M₀ + B := by
    rw [Fintype.sum_sum_type, ← h2]
    simp [KogutSusskind.fermionicHamiltonian]
  rw [h4, hR.second_order_of_commute hc, h3, mul_add _ M₀, add_mul _ _ (𝒫), hB0,
    add_zero, (hR.commute_proj hc).eq, mul_assoc M₀, hR.isIdempotentElem.eq, mul_zero, zero_smul,
    zero_add, ← smul_mul_assoc, ← sub_mul] at h1
  rw [hS.fermionicHamiltonian_eq_smul_add, ← hK, h2]
  simpa only [NNReal.coe_zero] using h1

/-- **The exchange of the flavours at strong coupling**: in the setting of the theorem above, and on
every operator `B` with values in the states without flux and with one fermion at every vertex,
`Y H Y*` is
```
Σ_v M_v + Σ_e (2 |t_e|² / λ) (Π_{xy} - 1) - λ⁻¹ Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p')
```
up to `|V| (2^{-m} · 2 J + (5 / 8) m (λ₁ / λ)² J) ‖B‖`. The background charge of these states is one
per vertex. -/
theorem exists_norm_conj_sub_exchange_mul_le :
    ∃ Y ∈ unitary (Matrix ((∀ e, X e) × (∀ v, XM v)) ((∀ e, X e) × (∀ v, XM v)) ℂ), ∀ B,
      vacuumProj _ F * B = B → (∀ v, (𝕊).fermionNumber τ v * B = B) →
      ‖(Y * (hS.hamiltonian Λ (fun e x ↦ lam * ((F e).flux x : ℝ) ^ 2) M hM plaq β
            t).fermionicHamiltonian τ * star Y -
          (∑ v, (𝕊).matterEmb v (M v) + ∑ e, (2 * ‖t e‖ ^ 2 / lam) •
              ((𝕊).fermionExchange τ (Λ.src e) (Λ.dst e) - 1) -
            lam⁻¹ • ∑ q : P × P with (plaq q.1).2.flow + (plaq q.2).2.flow = 0,
              (β q.1 * β q.2 / (plaq q.2).2.length) •
                ((𝕊).wilsonLoop (plaq q.1).2 * (𝕊).wilsonLoop (plaq q.2).2))) * B‖ ≤
        Fintype.card V * ((1 / 2) ^ m * (2 * J) +
          5 / 8 * m * (energyScale J κ₀ κ' / lam) ^ 2 * J) * ‖B‖ := by
  obtain ⟨Y, hY, -, h1⟩ := hS.exists_norm_conj_mul_vacuumProj_sub_le (hM := hM) hρ hMτ hMs hU hloop
    hcard hlen hg hp hsz hμ hβ ht hJ hl hκ' hκ hm hlam
  refine ⟨Y, hY, fun B hB hN ↦ ?_⟩
  refine Eq.trans_le (congrArg _ ?_) ((norm_mul_le _ B).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg B)))
  have h2 (e : E) : (((‖t e‖ ^ 2 : ℝ) : ℂ) • ((𝕊).fermionNumber τ (Λ.src e) +
        (𝕊).fermionNumber τ (Λ.dst e) - 2 • (𝕊).fermionExchange τ (Λ.src e) (Λ.dst e))) * B =
      -(lam • ((2 * ‖t e‖ ^ 2 / lam) • (((𝕊).fermionExchange τ (Λ.src e) (Λ.dst e) - 1) * B))) := by
    rw [smul_mul_assoc, sub_mul, add_mul, hN, hN, sub_mul, one_mul, smul_mul_assoc, smul_smul,
      mul_div_cancel₀ _ hl.ne', Complex.coe_smul]
    module
  have h3 : (∑ e, ((‖t e‖ ^ 2 : ℝ) : ℂ) • ((𝕊).fermionNumber τ (Λ.src e) +
        (𝕊).fermionNumber τ (Λ.dst e) - 2 • (𝕊).fermionExchange τ (Λ.src e) (Λ.dst e))) * B =
      -(lam • ((∑ e, (2 * ‖t e‖ ^ 2 / lam) •
        ((𝕊).fermionExchange τ (Λ.src e) (Λ.dst e) - 1)) * B)) := by
    rw [sum_mul, sum_congr rfl fun e _ ↦ h2 e, sum_neg_distrib, ← smul_sum, sum_mul]
    simp only [smul_mul_assoc]
  rw [← sub_mul, mul_assoc _ (vacuumProj _ F) B, hB, ← sub_eq_zero, ← sub_mul,
    sub_sub_sub_cancel_left, sub_mul, sub_eq_zero, sub_mul, smul_mul_assoc, add_mul, h3, smul_add,
    smul_neg, inv_smul_smul₀ hl.ne', sub_mul, add_mul, smul_mul_assoc]
  abel

end IsFluxFermionSystem

end Hop

/-! ### One mode of matter at every vertex -/

section OneMode

variable {G : Type*} [Group G] {c : G →* ℂˣ} {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E} {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
  {F : ∀ e, FluxLink ℂ (X e)} {s : V → ℤ} {P : Type*} [Fintype P] {m : V → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {ρ : P → P}

variable (c Λ F s) in
/-- The number of fermions at `v`, as an operator of the system. -/
abbrev numberAt (v : V) : Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ :=
  (system c Λ F s).matterEmb v (number ℂ)

/-- For one mode at every vertex `N_x + N_y - 2 Π_{xy} = (n_x - n_y)²`. -/
theorem fermionNumber_add_sub_exchange {x y : V} (hxy : x ≠ y) :
    (system c Λ F s).fermionNumber (fun _ ↦ parity ℂ) x +
        (system c Λ F s).fermionNumber (fun _ ↦ parity ℂ) y -
        2 • (system c Λ F s).fermionExchange (fun _ ↦ parity ℂ) x y =
      (numberAt c Λ F s x - numberAt c Λ F s y) ^ 2 := by
  have h1 (v : V) : (system c Λ F s).fermionNumber (fun _ ↦ parity ℂ) v = numberAt c Λ F s v := by
    rw [fermionNumber_eq fun _ ↦ parity_mul_self, univ_unique, sum_singleton]
    refine congrArg _ (?_ : create ℂ * annihilate ℂ = number ℂ)
    exact ext_site fun o ↦ by cases o <;> simp
  have h2 : (system c Λ F s).fermionExchange (fun _ ↦ parity ℂ) x y =
      numberAt c Λ F s x * numberAt c Λ F s y := by
    rw [← h1, ← h1]
    exact flavourExchange_of_unique _ _ x y
  have hn (v : V) : numberAt c Λ F s v * numberAt c Λ F s v = numberAt c Λ F s v := by
    rw [← map_mul]
    exact congrArg _ (ext_site fun o ↦ by cases o <;> simp)
  have hc : Commute (numberAt c Λ F s x) (numberAt c Λ F s y) :=
    (system c Λ F s).matter_commute hxy _ _
  rw [h1, h1, h2, sq, sub_mul, mul_sub, mul_sub, hn, hn, hc.eq]
  abel

/-- **The effective Hamiltonian of a truncated `U(1)` theory at strong coupling on the electric
vacuum, to second order**, on any finite lattice without loops whose plaquettes follow no link twice
and have at least two links. For `0 ≤ κ' < κ₀`, `n ≥ 1` and `λ ≥ n λ₁`,
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, with `J = 2 g e^{2 κ₀} t + e^{κ₀} μ + p e^{l κ₀} β`, there is a
unitary `Y` such that on the configurations without flux `Y H Y*` is
```
Σ_v m_v n_v - λ⁻¹ (Σ_e |t_e|² (n_x - n_y)² + Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p'))
```
with the last sum over the pairs of plaquettes with opposite flows, up to
`|V| (2^{-n} · 2 J + (5 / 8) n (λ₁ / λ)² J)`. -/
theorem exists_norm_conj_mul_vacuumProj_sub_le
    (hρ : (system c Λ F s).IsOrientationReversal plaq β ρ) (hF : ∀ e, (F e).IsContractive)
    (hU : ∀ e, (F e).IsUnitaryAtZero) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hcard : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hlen : ∀ p, 2 ≤ (plaq p).2.length)
    {g p l : ℕ} {μ β₀ t₀ : ℝ≥0} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
    (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ l)
    (hμ : ∀ v, |m v| ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
    {κ₀ κ' lam J : ℝ} {n : ℕ} (hJ : J = couplingStrength g p l 0 0 1 0 μ β₀ t₀ 0 κ₀)
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n)
    (hlam : n * energyScale J κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary (Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ),
      ‖Y * (model c Λ F s (fun e x ↦ lam * ((F e).flux x : ℝ) ^ 2) m plaq β t).fermionicHamiltonian
            (fun _ ↦ parity ℂ) * star Y * vacuumProj (V → Bool) F -
          (∑ v, (m v : ℂ) • numberAt c Λ F s v -
            lam⁻¹ • (∑ e, ((‖t e‖ ^ 2 : ℝ) : ℂ) •
                (numberAt c Λ F s (Λ.src e) - numberAt c Λ F s (Λ.dst e)) ^ 2 +
              ∑ q : P × P with (plaq q.1).2.flow + (plaq q.2).2.flow = 0,
                (β q.1 * β q.2 / (plaq q.2).2.length) •
                  ((system c Λ F s).wilsonLoop (plaq q.1).2 *
                    (system c Λ F s).wilsonLoop (plaq q.2).2))) * vacuumProj (V → Bool) F‖ ≤
        Fintype.card V * ((1 / 2) ^ n * (2 * J) +
          5 / 8 * n * (energyScale J κ₀ κ' / lam) ^ 2 * J) := by
  obtain ⟨Y, hY, -, h1⟩ := (isFluxFermionSystem_one hF).exists_norm_conj_mul_vacuumProj_sub_le
    (hM := fun v ↦ Subalgebra.smul_mem _ (number_mem_invariants c (s v)) _) hρ
    (fun v ↦ (commute_parity_number (𝕜 := ℂ)).smul_right _) (isSelfAdjoint_mass c Λ F s m) hU hloop
    hcard hlen hg hp hsz (norm_mass_le c Λ F s hμ) hβ ht hJ hl hκ' hκ hn hlam
  refine ⟨Y, hY, ?_⟩
  simp only [fermionNumber_add_sub_exchange (hloop _), map_smul] at h1
  exact h1

end OneMode

/-! ### The hypercubic torus -/

section Hypercubic

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

open FiniteGroupFermion

/-- **The electric vacuum of truncated `U(1)` at strong coupling on the hypercubic torus**
`(ℤ/L)^d`, `L ≥ 2`, to second order: with
`J = 4 d e^{2 κ₀} t + e^{κ₀} μ + 4 d (d - 1) e^{4 κ₀} |λ_B|` and `λ ≥ n λ₁`,
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, there is a unitary `Y` such that on the configurations
without flux `Y H Y*` is
```
Σ_v m_v n_v - λ⁻¹ (Σ_e |t_e|² (n_x - n_y)² + Σ_{p, p'} (β_p β_{p'} / 4) W(p) W(p'))
```
with the last sum over the pairs of plaquettes with opposite flows, up to
`L^d (2^{-n} · 2 J + (5 / 8) n (λ₁ / λ)² J)`. The constants depend neither on `L` nor on the cutoff
of the flux. -/
theorem exists_norm_conj_mul_vacuumProj_sub_le_hypercubic {G : Type*} [Group G] {c : G →* ℂˣ}
    {L d : ℕ} [NeZero L] [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)]
    {X : (Fin d → ZMod L) × Fin d → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
    {F : ∀ e, FluxLink ℂ (X e)} {s : (Fin d → ZMod L) → ℤ} {m : (Fin d → ZMod L) → ℝ}
    {t : (Fin d → ZMod L) × Fin d → ℂ} (hF : ∀ e, (F e).IsContractive)
    (hU : ∀ e, (F e).IsUnitaryAtZero) (lamB : ℂ) {μ t₀ : ℝ≥0} (hμ : ∀ v, |m v| ≤ μ)
    (ht : ∀ e, ‖t e‖ ≤ t₀) {κ₀ κ' lam J : ℝ} {n : ℕ}
    (hJ : J = couplingStrength (2 * d) (4 * (d * d - d)) 4 0 0 1 0 μ ‖lamB‖₊ t₀ 0 κ₀)
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n)
    (hlam : n * energyScale J κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary (Matrix ((∀ e, X e) × ((Fin d → ZMod L) → Bool))
        ((∀ e, X e) × ((Fin d → ZMod L) → Bool)) ℂ),
      ‖Y * (hypercubicModel c F s (fun e x ↦ lam * ((F e).flux x : ℝ) ^ 2) m t
            lamB).fermionicHamiltonian (fun _ ↦ parity ℂ) * star Y * vacuumProj _ F -
          (∑ v, (m v : ℂ) • numberAt c (hypercubicTorus L d) F s v -
            lam⁻¹ • (∑ e : (Fin d → ZMod L) × Fin d, ((‖t e‖ ^ 2 : ℝ) : ℂ) •
                (numberAt c (hypercubicTorus L d) F s e.1 -
                  numberAt c (hypercubicTorus L d) F s (e.1 + Pi.single e.2 1)) ^ 2 +
              ∑ q : HypercubicPlaquetteIndex L d × HypercubicPlaquetteIndex L d with
                  (hypercubicOrientedPlaquette q.1).2.flow +
                    (hypercubicOrientedPlaquette q.2).2.flow = 0,
                (hypercubicCoupling lamB q.1 * hypercubicCoupling lamB q.2 / 4) •
                  ((system c (hypercubicTorus L d) F s).wilsonLoop
                      (hypercubicOrientedPlaquette q.1).2 *
                    (system c (hypercubicTorus L d) F s).wilsonLoop
                      (hypercubicOrientedPlaquette q.2).2))) * vacuumProj _ F‖ ≤
        (L : ℝ) ^ d * ((1 / 2) ^ n * (2 * J) +
          5 / 8 * n * (energyScale J κ₀ κ' / lam) ^ 2 * J) := by
  have h2 : (Fintype.card (Fin d → ZMod L) : ℝ) = (L : ℝ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  have hlen (q : HypercubicPlaquetteIndex L d) : (hypercubicOrientedPlaquette q).2.length = 4 := by
    simp [hypercubicOrientedPlaquette, hypercubicPlaquette, Lattice.Path.length]
  have h := exists_norm_conj_mul_vacuumProj_sub_le
    (isOrientationReversal_hypercubic (system c (hypercubicTorus L d) F s) lamB) hF hU
    hypercubic_src_ne_dst
    (fun q ↦ by
      rw [hlen, ← card_links_hypercubicPlaquette q.1 q.2.property]
      change #(hypercubicPlaquette q.1 q.2.val.1 q.2.val.2).links = _
      congr!)
    (fun q ↦ by rw [hlen]; lia)
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    hμ (norm_hypercubicCoupling lamB) ht hJ hl hκ' hκ hn hlam
  rw [h2] at h
  simp only [hlen, Nat.cast_ofNat] at h
  exact h

end Hypercubic

end TruncatedU1

end LGT
