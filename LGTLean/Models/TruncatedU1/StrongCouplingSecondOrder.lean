/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TruncatedU1.StrongCouplingEffective
import LGTLean.Reduction.ElectricVacuum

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
do not depend on the cutoff. See `docs/paper-gaps/truncated_u1_protection.tex`. The theory without a
cutoff is in `LGTLean/Models/FluxMatter/FlavourExchange.lean`.

Source of the Hamiltonian: arXiv:1409.3085v2, `Hint` (lines 343–351), `mag` (lines 387–390),
`electricp` (lines 403–406), with the truncation of lines 569–573. The effective Hamiltonian is an
application of `LGTLean/Net/LocalSchriefferWolff/KernelSecondOrder.lean` and is ours.

## Main definitions

* `LGT.TruncatedU1.vacuumProj` — the projection onto the configurations without flux.
* `LGT.FluxLink.IsUnitaryAtZero` — the link variable and its adjoint are inverse to each other on
  the states of flux zero.

## Main results

* `LGT.TruncatedU1.isReducedResolvent_vacuumProj`.
* `LGT.TruncatedU1.IsFluxFermionSystem.isElectricVacuum` — the hypotheses of the second order in
  `LGTLean/Reduction/ElectricVacuum.lean`.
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

namespace IsFluxFermionSystem

variable (hS : IsFluxFermionSystem F link matter τ) {P : Type*} {h : ∀ e, X e → ℝ}
  {M : ∀ v, Module.End ℂ (XM v →₀ ℂ)} {hM : ∀ v, M v ∈ (matter v).invariants}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

include hS in
/-- **The electric vacuum of the truncated theory**: the matrices are graded by the change of the
fluxes, and the projection onto the configurations without flux and the reduced resolvent of
`Σ_e E_e²` are diagonal. -/
theorem isElectricVacuum (hU : ∀ e, (F e).IsUnitaryAtZero)
    {R : Matrix ((∀ e, X e) × (∀ v, XM v)) ((∀ e, X e) × (∀ v, XM v)) ℂ}
    (hR : IsReducedResolvent 𝒫 (intDiagonal (electricSquare F)) 0 R) :
    (𝕊).IsElectricVacuum (ShiftsFlux F) (fun e ↦ (F e).raise) (fun e ↦ (F e).lower) 𝒫 R where
  one := .one
  zero _ := .zero
  add := .add
  smul := .smul
  mul := .mul
  U_eq e := (hS.isLinkVariable e).U
  Urev_eq e := (hS.isLinkVariable e).Urev
  raise e := .linkEmb (F e).flux_raise
  lower e := by
    rw [← Pi.single_neg]
    exact .linkEmb fun x y h ↦ by rw [(F e).flux_lower h]; ring
  matterEmb := .matterEmb
  isIdempotentElem := hR.isIdempotentElem
  proj_mul_res := hR.proj_mul_res
  res_mul_proj := hR.res_mul_proj
  commute_proj h := hR.commute_proj h.commute_vacuumProj
  proj_mul_mul_proj h ha := h.vacuumProj_mul_mul_vacuumProj ha
  res_mul_mul_proj {a K} h ha := by
    have h1 : ∑ e, a e ^ 2 ≠ 0 := fun h0 ↦ ha <| funext fun e ↦ by
      simpa using (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 e (mem_univ e)
    rw [hR.res_mul_eq (Int.cast_ne_zero.mpr h1) h.mul_vacuumProj, sub_zero]
  lower_mul_raise e := linkEmb_mul_vacuumProj fun x hx ↦ (hU e x hx).1
  raise_mul_lower e := linkEmb_mul_vacuumProj fun x hx ↦ (hU e x hx).2

variable [Fintype P]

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
  have h4 : ∑ i, Sum.elim (K.fermionicTerm τ) (Empty.elim : Empty → _) i =
      K.fermionicHamiltonian τ := by
    rw [Fintype.sum_sum_type]
    simp [KogutSusskind.fermionicHamiltonian]
  have h3 := (hS.isElectricVacuum hU hR).effective_eq
    (helec := fun e ↦ (hS.isLinkVariable e).diagEnd_mem _) (hmass := hM) (β := β) (t := t)
    hS.isJWString hS.isCAR hloop hcard hlen (elec := fun _ ↦ diagEnd fun _ ↦ ((0 : ℝ) : ℂ))
    (fun e ↦ by
      rw [configurationSystem_linkEmb_diagEnd, Complex.ofReal_zero]
      exact Matrix.diagonal_zero) lam
  rw [h4, mul_zero, zero_smul, zero_add] at h1
  rw [hS.fermionicHamiltonian_eq_smul_add, ← hK]
  refine (congrArg (fun A ↦ ‖_ - A‖) h3.symm).trans_le ?_
  simp only [NNReal.coe_zero] at h1
  exact h1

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
  rw [sub_mul, ← vacuumExchange_mul hl.ne' hN, ← sub_mul, ← sub_mul, mul_assoc _ (vacuumProj _ F) B,
    hB]
  rfl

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
