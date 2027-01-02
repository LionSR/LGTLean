/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionExchange
import LGTLean.Reduction.GaussPenaltyLinkHopping

/-!
# The second order of a lattice gauge theory on the electric vacuum

Consider a lattice gauge theory in which every link carries an integer flux `E_e` that the link
variable raises by one: a `U(1)` theory, or fermions with several components that couple to it in
the same way. The sum `B` of the plaquettes and of the hops changes the fluxes. Let `P` be the
projection onto the states without flux and `R` the inverse of `Σ_e E_e²` on its complement. The
second order `P B R B P` of perturbation theory in `1/λ` for the leading term `λ Σ_e E_e²` uses only
that the observables are graded by the change of the fluxes
(`LGT.GaugeSystem.IsFluxGrading`), and that `P` and `R` are diagonal for this grading
(`LGT.GaugeSystem.IsElectricVacuum`). This file computes it in any algebra of observables:
```
P B R B P = (Σ_e |t_e|² (N_x + N_y - 2 Π_{xy}) + Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p')) P,
```
where `x`, `y` are the ends of `e`, `N_x` is the number of fermions at `x`, `Π_{xy}` exchanges the
components of the fermions at `x` and `y`, and the last sum is over the pairs of plaquettes with
opposite flows. On states with one fermion at every vertex `N_x + N_y - 2 Π_{xy}` is
`2 (1 - Π_{xy})`.

The matrices of a theory with a cutoff of the flux and the bounded operators of the untruncated
theory are both instances.

## Main definitions

* `LGT.GaugeSystem.IsFluxGrading` — observables graded by the change of the fluxes.
* `LGT.GaugeSystem.IsElectricVacuum` — the projection onto the states without flux and the inverse
  of the electric energy on its complement.
* `LGT.GaugeSystem.vacuumExchange` — the operator above.

## Main results

* `LGT.GaugeSystem.IsFluxGrading.wilsonLoop`, `LGT.GaugeSystem.IsFluxGrading.fermionHopping` — the
  change of the fluxes by a loop and by a hop along a path is the flow of the path.
* `LGT.GaugeSystem.IsElectricVacuum.proj_mul_mul_res_mul_mul_proj` — **the second order**.
* `LGT.GaugeSystem.IsElectricVacuum.effective_eq` — the effective Hamiltonian with the operators
  of the matter at the vertices.
* `LGT.GaugeSystem.vacuumExchange_mul` — one fermion at every vertex.
-/

open Finset Matrix

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] [Ring 𝒜] [Algebra ℂ 𝒜]

/-- **Observables graded by the change of the fluxes**: `Sh a K` says that `K` changes the flux of
every link `e` by `a_e`. The link variable of `e` is `U_{ab} = δ_{ab} u_e`, where `u_e` raises the
flux of `e` by one, the reverse link variable is `δ_{ab} u'_e`, where `u'_e` lowers it, and the
operators of the matter do not change the flux. -/
structure IsFluxGrading (S : GaugeSystem Λ D AL AM 𝒜) (Sh : (E → ℤ) → 𝒜 → Prop)
    (u u' : ∀ e, AL e) : Prop where
  one : Sh 0 1
  zero : ∀ a, Sh a 0
  add : ∀ {a K K'}, Sh a K → Sh a K' → Sh a (K + K')
  smul : ∀ {a K}, Sh a K → ∀ c : ℂ, Sh a (c • K)
  mul : ∀ {a b K K'}, Sh a K → Sh b K' → Sh (a + b) (K * K')
  U_eq : ∀ e a b, (S.link e).U a b = if a = b then u e else 0
  Urev_eq : ∀ e a b, (S.link e).Urev a b = if a = b then u' e else 0
  raise : ∀ e, Sh (Pi.single e 1) (S.linkEmb e (u e))
  lower : ∀ e, Sh (-Pi.single e 1) (S.linkEmb e (u' e))
  matterEmb : ∀ v K, Sh 0 (S.matterEmb v K)

variable {S : GaugeSystem Λ D AL AM 𝒜} {Sh : (E → ℤ) → 𝒜 → Prop} {u u' : ∀ e, AL e}

namespace IsFluxGrading

variable (hS : S.IsFluxGrading Sh u u')
include hS

theorem sum {ι : Type*} {t : Finset ι} {a : E → ℤ} {K : ι → 𝒜} (h : ∀ i ∈ t, Sh a (K i)) :
    Sh a (∑ i ∈ t, K i) :=
  sum_induction K (Sh a) (fun _ _ ↦ hS.add) (hS.zero a) h

/-- **The Wilson line along a path changes the fluxes by the flow of the path.** -/
theorem wilsonLine : ∀ {x y : V} (p : Λ.Path x y) (a b : n), Sh p.flow (S.wilsonLine p a b)
  | _, _, .nil _, a, b => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [hS.one, hS.zero _]
  | _, _, .forward e p, a, b => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    refine hS.sum fun k _ ↦ hS.mul (a := Pi.single e 1) ?_ (wilsonLine p k b)
    change Sh _ (S.linkEmb e ((S.link e).U a k))
    rw [hS.U_eq]
    split_ifs
    · exact hS.raise e
    · rw [map_zero]
      exact hS.zero _
  | _, _, .backward e p, a, b => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    refine hS.sum fun k _ ↦ hS.mul (a := -Pi.single e 1) ?_ (wilsonLine p k b)
    change Sh _ (S.linkEmb e ((S.link e).Urev a k))
    rw [hS.Urev_eq]
    split_ifs
    · exact hS.lower e
    · rw [map_zero]
      exact hS.zero _

/-- The Wilson loop of a closed path changes the fluxes by the flow of the path. -/
theorem wilsonLoop {x : V} (p : Λ.Path x x) : Sh p.flow (S.wilsonLoop p) :=
  hS.sum fun a _ ↦ hS.wilsonLine p a a

variable [Fintype V] [LinearOrder V]

theorem jwString (τ : ∀ v, AM v) (y : V) : Sh 0 (S.jwString τ y) :=
  noncommProd_induction _ _ (fun _ _ _ _ h ↦ S.matter_commute h _ _) (Sh 0)
    (fun _ _ h h' ↦ by simpa using hS.mul h h') hS.one fun v _ ↦ hS.matterEmb v _

/-- The fermionic hopping term along a path changes the fluxes by the flow of the path. -/
theorem fermionHopping (τ : ∀ v, AM v) {x y : V} (p : Λ.Path x y) :
    Sh p.flow (S.fermionHopping τ p) := by
  refine hS.sum fun a _ ↦ ?_
  have h1 : Sh (0 + 0) (S.jwCreation τ x a) := hS.mul (hS.jwString τ x) (hS.matterEmb x _)
  have h2 : Sh p.flow ((S.wilsonLine p *ᵥ S.jwAnnihilation τ y) a) := by
    refine hS.sum fun b _ ↦ ?_
    have h3 : Sh (0 + 0) (S.jwAnnihilation τ y b) := hS.mul (hS.jwString τ y) (hS.matterEmb y _)
    simpa using hS.mul (hS.wilsonLine p a b) h3
  simpa using hS.mul h1 h2

end IsFluxGrading

/-- **The electric vacuum**: a projection `P` and an operator `R` in a system graded by the change
of the fluxes, where `P` projects onto the states without flux and `R` is the inverse of the
electric energy `Σ_e E_e²` on its complement. An operator that changes the fluxes by `a ≠ 0` takes
the vacuum to states of the electric energy `Σ_e a_e²`. The link variables are unitary at zero
flux. -/
structure IsElectricVacuum [Fintype E] (S : GaugeSystem Λ D AL AM 𝒜) (Sh : (E → ℤ) → 𝒜 → Prop)
    (u u' : ∀ e, AL e) (P R : 𝒜) : Prop extends S.IsFluxGrading Sh u u' where
  isIdempotentElem : IsIdempotentElem P
  proj_mul_res : P * R = 0
  res_mul_proj : R * P = 0
  commute_proj : ∀ {K}, Sh 0 K → Commute P K
  proj_mul_mul_proj : ∀ {a K}, Sh a K → a ≠ 0 → P * K * P = 0
  res_mul_mul_proj : ∀ {a K}, Sh a K → a ≠ 0 →
    R * (K * P) = ((∑ e, a e ^ 2 : ℤ) : ℂ)⁻¹ • (K * P)
  lower_mul_raise : ∀ e, S.linkEmb e (u' e * u e) * P = P
  raise_mul_lower : ∀ e, S.linkEmb e (u e * u' e) * P = P

/-- The change of the flux by a hop along a link, forward or backward. -/
def hopShift : E × Bool → E → ℤ
  | (e, false) => Pi.single e 1
  | (e, true) => -Pi.single e 1

theorem sum_hopShift_sq [Fintype E] (i : E × Bool) : ∑ e, hopShift i e ^ 2 = 1 := by
  obtain ⟨e, _ | _⟩ := i <;>
    simp [hopShift, Pi.single_apply, ite_pow]

theorem hopShift_add_ne_zero {i j : E × Bool} (hij : j ≠ (i.1, !i.2)) :
    hopShift i + hopShift j ≠ 0 := by
  obtain ⟨e, x⟩ := i
  obtain ⟨f, y⟩ := j
  intro h0
  have h1 := congrFun h0 e
  by_cases hf : e = f
  · subst hf
    cases x <;> cases y <;> simp_all [hopShift]
  · cases x <;> cases y <;> simp [hopShift, hf] at h1

variable [LinearOrder V] [Fintype V] {τ : ∀ v, AM v} {P : Type*}

variable (S τ) in
/-- **The second order of the hops and of the plaquettes on the electric vacuum**:
`Σ_e |t_e|² (N_x + N_y - 2 Π_{xy}) + Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p')`, with `x`, `y` the
ends of `e` and the last sum over the pairs of plaquettes with opposite flows. -/
def vacuumExchange [Fintype E] [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
    (t : E → ℂ) : 𝒜 :=
  ∑ e, ((‖t e‖ ^ 2 : ℝ) : ℂ) • (S.fermionNumber τ (Λ.src e) +
      S.fermionNumber τ (Λ.dst e) - 2 • S.fermionExchange τ (Λ.src e) (Λ.dst e)) +
    ∑ q : P × P with (plaq q.1).2.flow + (plaq q.2).2.flow = 0,
      (β q.1 * β q.2 / (plaq q.2).2.length) •
        (S.wilsonLoop (plaq q.1).2 * S.wilsonLoop (plaq q.2).2)

variable {elec : ∀ e, AL e}
  {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  {t : E → ℂ}

/-- The Kogut–Susskind structure of the Hamiltonian. -/
local notation "𝕂" =>
  KogutSusskind.linkHopping S elec helec mass hmass plaq β t fun e ↦ star (t e)

section Hop

variable (hS : S.IsFluxGrading Sh u u')
include hS

private theorem sh_hop (i : E × Bool) :
    Sh (hopShift i) ((𝕂).fermionicTerm τ (.inr (.inr (.inr i)))) := by
  obtain ⟨e, _ | _⟩ := i
  · have h1 := hS.smul (hS.fermionHopping τ (.forward e (.nil _))) (t e)
    rwa [Lattice.Path.flow, Lattice.Path.flow, add_zero] at h1
  · have h1 := hS.smul (hS.fermionHopping τ (.backward e (.nil _))) (star (t e))
    rwa [Lattice.Path.flow, Lattice.Path.flow, add_zero] at h1

private theorem fermionicTerm_hop_false (e : E) :
    (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, false)))) =
      t e • ∑ a, S.jwCreation τ (Λ.src e) a *
        (S.linkEmb e (u e) * S.jwAnnihilation τ (Λ.dst e) a) := by
  change t e • GaugeSystem.fermionHopping _ _ (.forward e (.nil _)) = _
  rw [GaugeSystem.fermionHopping, wilsonLine_forward, wilsonLine_nil, Matrix.mul_one]
  refine congrArg _ (sum_congr rfl fun a _ ↦ congrArg _ ?_)
  refine (sum_eq_single a (fun b _ hb ↦ ?_) fun h ↦ absurd (mem_univ a) h).trans ?_
  · change S.linkEmb e ((S.link e).U a b) * _ = 0
    rw [hS.U_eq, ite_eq_right hb.symm, map_zero, zero_mul]
  · change S.linkEmb e ((S.link e).U a a) * _ = _
    rw [hS.U_eq, ite_eq_left rfl]

private theorem fermionicTerm_hop_true (e : E) :
    (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, true)))) =
      star (t e) • ∑ a, S.jwCreation τ (Λ.dst e) a *
        (S.linkEmb e (u' e) * S.jwAnnihilation τ (Λ.src e) a) := by
  change star (t e) • GaugeSystem.fermionHopping _ _ (.backward e (.nil _)) = _
  rw [GaugeSystem.fermionHopping, wilsonLine_backward, wilsonLine_nil, Matrix.mul_one]
  refine congrArg _ (sum_congr rfl fun a _ ↦ congrArg _ ?_)
  refine (sum_eq_single a (fun b _ hb ↦ ?_) fun h ↦ absurd (mem_univ a) h).trans ?_
  · change S.linkEmb e ((S.link e).Urev a b) * _ = 0
    rw [hS.Urev_eq, ite_eq_right hb.symm, map_zero, zero_mul]
  · change S.linkEmb e ((S.link e).Urev a a) * _ = _
    rw [hS.Urev_eq, ite_eq_left rfl]

end Hop

namespace IsElectricVacuum

variable [Fintype E] {P₀ R : 𝒜} (hS : S.IsElectricVacuum Sh u u' P₀ R)
  (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
include hS

omit [LinearOrder V] [Fintype V] in
/-- **The inverse of the electric energy between two operators that change the fluxes** by `a` and
`b ≠ 0`: `P K R K' P = (Σ_e b_e²)⁻¹ P K K' P`. -/
theorem proj_mul_res_mul_proj {b : E → ℤ} {K K' : 𝒜} (h' : Sh b K') (hb : b ≠ 0) :
    P₀ * K * R * K' * P₀ = ((∑ e, b e ^ 2 : ℤ) : ℂ)⁻¹ • (P₀ * (K * K') * P₀) := by
  rw [mul_assoc _ K', mul_assoc _ R, hS.res_mul_mul_proj h' hb, mul_smul_comm]
  simp only [mul_assoc]

omit [LinearOrder V] [Fintype V] in
/-- The product of two operators that change the fluxes by `a` and `b` contributes to the second
order only if `a + b = 0`. -/
theorem proj_mul_res_mul_proj_eq_zero {a b : E → ℤ} {K K' : 𝒜} (h : Sh a K) (h' : Sh b K')
    (hb : b ≠ 0) (hab : a + b ≠ 0) : P₀ * K * R * K' * P₀ = 0 := by
  rw [hS.proj_mul_res_mul_proj h' hb, hS.proj_mul_mul_proj (hS.mul h h') hab, smul_zero]

omit [LinearOrder V] [Fintype V] in
/-- An operator that does not change the fluxes preserves the vacuum. -/
theorem proj_mul_mul_proj_of_zero {K : 𝒜} (hK : Sh 0 K) : P₀ * K * P₀ = K * P₀ := by
  rw [(hS.commute_proj hK).eq, mul_assoc, hS.isIdempotentElem.eq]

include hJ hc

/-- **The two hops along a link, one after the other in both orders, on the vacuum**: with
`x ≠ y` the ends of the link they add up to `|t_e|² (N_x + N_y - 2 Π_{xy})`. -/
theorem hop_mul_hop_mul_proj {e : E} (hloop : Λ.src e ≠ Λ.dst e) :
    ∑ x : Bool, (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, x)))) *
        (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, !x)))) * P₀ =
      ((‖t e‖ ^ 2 : ℝ) : ℂ) • ((S.fermionNumber τ (Λ.src e) + S.fermionNumber τ (Λ.dst e) -
        2 • S.fermionExchange τ (Λ.src e) (Λ.dst e)) * P₀) := by
  have ht : t e * star (t e) = ((‖t e‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, false)))) *
      (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, true)))) * P₀ =
      ((‖t e‖ ^ 2 : ℝ) : ℂ) • ((S.fermionNumber τ (Λ.src e) -
        S.fermionExchange τ (Λ.src e) (Λ.dst e)) * P₀) := by
    rw [fermionicTerm_hop_false hS.toIsFluxGrading, fermionicTerm_hop_true hS.toIsFluxGrading,
      smul_mul_smul_comm, ht, hop_mul_hop hJ hc hloop, smul_mul_assoc, mul_assoc,
      hS.raise_mul_lower]
  have h2 : (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, true)))) *
      (𝕂).fermionicTerm τ (.inr (.inr (.inr (e, false)))) * P₀ =
      ((‖t e‖ ^ 2 : ℝ) : ℂ) • ((S.fermionNumber τ (Λ.dst e) -
        S.fermionExchange τ (Λ.src e) (Λ.dst e)) * P₀) := by
    rw [fermionicTerm_hop_false hS.toIsFluxGrading, fermionicTerm_hop_true hS.toIsFluxGrading,
      smul_mul_smul_comm, mul_comm (star _), ht, hop_mul_hop hJ hc hloop.symm, smul_mul_assoc,
      mul_assoc, hS.lower_mul_raise, fermionExchange_comm hJ hc hloop.symm]
  rw [Fintype.sum_bool]
  refine (congrArg₂ (· + ·) h2 h1).trans ?_
  rw [← smul_add, ← add_mul, two_nsmul]
  congr 2
  abel

variable [Fintype P] (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
  (hcard : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hlen : ∀ p, 2 ≤ (plaq p).2.length)
include hloop hcard hlen

/-- **The second order on the vacuum.** For plaquettes that follow no link twice and have at least
two links, on a lattice without loops, `P B R B P` is
`Σ_e |t_e|² (N_x + N_y - 2 Π_{xy}) P + Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p') P`,
where `B` is the sum of the plaquettes and the hops and the last sum is over the pairs of
plaquettes with opposite flows. -/
theorem proj_mul_mul_res_mul_mul_proj :
    P₀ * (∑ i : P ⊕ (E × Bool), (𝕂).fermionicTerm τ (.inr (.inr i))) * R *
        (∑ i : P ⊕ (E × Bool), (𝕂).fermionicTerm τ (.inr (.inr i))) * P₀ =
      S.vacuumExchange τ plaq β t * P₀ := by
  have hpl (p : P) : Sh (plaq p).2.flow ((𝕂).fermionicTerm τ (.inr (.inr (.inl p)))) :=
    hS.smul (hS.wilsonLoop (plaq p).2) (β p)
  have hh (i : E × Bool) : Sh (hopShift i) ((𝕂).fermionicTerm τ (.inr (.inr (.inr i)))) :=
    sh_hop hS.toIsFluxGrading i
  have h2 (p : P) : ∑ e, (plaq p).2.flow e ^ 2 = (plaq p).2.length :=
    Lattice.Path.sum_flow_sq_eq_length _ (hcard p)
  have h0' {a : E → ℤ} (ha : ∑ e, a e ^ 2 ≠ 0) : a ≠ 0 := by
    rintro rfl
    simp at ha
  have h20 (p : P) : (plaq p).2.flow ≠ 0 := h0' (by rw [h2]; have := hlen p; lia)
  have h10 (i : E × Bool) : hopShift i ≠ 0 := h0' (by rw [sum_hopShift_sq]; exact one_ne_zero)
  have hne (p : P) (i : E × Bool) : (plaq p).2.flow ≠ -hopShift i := fun h0 ↦ by
    have h1 := h2 p
    rw [h0] at h1
    simp only [Pi.neg_apply, neg_sq, sum_hopShift_sq] at h1
    have := hlen p
    lia
  simp only [mul_sum, sum_mul]
  rw [sum_comm, ← Fintype.sum_prod_type', Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type]
  have hph (p : P) (i : E × Bool) : P₀ * (𝕂).fermionicTerm τ (.inr (.inr (.inl p))) * R *
      (𝕂).fermionicTerm τ (.inr (.inr (.inr i))) * P₀ = 0 :=
    hS.proj_mul_res_mul_proj_eq_zero (hpl p) (hh i) (h10 i) fun h0 ↦
      hne p i (eq_neg_of_add_eq_zero_left h0)
  have hhp (p : P) (i : E × Bool) : P₀ * (𝕂).fermionicTerm τ (.inr (.inr (.inr i))) * R *
      (𝕂).fermionicTerm τ (.inr (.inr (.inl p))) * P₀ = 0 :=
    hS.proj_mul_res_mul_proj_eq_zero (hh i) (hpl p) (h20 p) fun h0 ↦
      hne p i (eq_neg_of_add_eq_zero_right h0)
  have hpp (p p' : P) : P₀ * (𝕂).fermionicTerm τ (.inr (.inr (.inl p))) * R *
      (𝕂).fermionicTerm τ (.inr (.inr (.inl p'))) * P₀ =
      if (plaq p).2.flow + (plaq p').2.flow = 0 then
        (β p * β p' / (plaq p').2.length) • (S.wilsonLoop (plaq p).2 *
          S.wilsonLoop (plaq p').2) * P₀ else 0 := by
    split_ifs with h0
    · rw [hS.proj_mul_res_mul_proj (hpl p') (h20 p'),
        hS.proj_mul_mul_proj_of_zero (h0 ▸ hS.mul (hpl p) (hpl p')), h2]
      change _ • ((β p • _) * (β p' • _) * _) = _
      rw [smul_mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, Int.cast_natCast]
      congr 1
      ring
    · exact hS.proj_mul_res_mul_proj_eq_zero (hpl p) (hpl p') (h20 p') h0
  have hhh (i j : E × Bool) : P₀ * (𝕂).fermionicTerm τ (.inr (.inr (.inr i))) * R *
      (𝕂).fermionicTerm τ (.inr (.inr (.inr j))) * P₀ =
      if j = (i.1, !i.2) then (𝕂).fermionicTerm τ (.inr (.inr (.inr i))) *
        (𝕂).fermionicTerm τ (.inr (.inr (.inr j))) * P₀ else 0 := by
    split_ifs with h0
    · have h3 : hopShift i + hopShift j = 0 := by
        obtain ⟨e, _ | _⟩ := i <;> simp [h0, hopShift]
      rw [hS.proj_mul_res_mul_proj (hh j) (h10 j),
        hS.proj_mul_mul_proj_of_zero (h3 ▸ hS.mul (hh i) (hh j)), sum_hopShift_sq, Int.cast_one,
        inv_one, one_smul]
    · exact hS.proj_mul_res_mul_proj_eq_zero (hh i) (hh j) (h10 j) (hopShift_add_ne_zero h0)
  simp only [hpp, hph, hhp, hhh, sum_const_zero, add_zero, zero_add, sum_ite_eq', mem_univ,
    ite_true]
  rw [vacuumExchange, add_comm, add_mul, sum_mul, sum_mul, sum_filter,
    ← Fintype.sum_prod_type', Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (sum_congr rfl fun e _ ↦ ?_) rfl
  rw [smul_mul_assoc]
  exact hS.hop_mul_hop_mul_proj hJ hc (hloop e)

/-- **The effective Hamiltonian on the vacuum to second order**: for `H` the sum of the matter
operators `M_v`, the plaquettes and the hops, `P H P - λ⁻¹ P H R H P` is
`(Σ_v M_v - λ⁻¹ (Σ_e |t_e|² (N_x + N_y - 2 Π_{xy}) + Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p'))) P`.
-/
theorem effective_eq (hel : ∀ e, S.linkEmb e (elec e) = 0) (lam : ℝ) :
    P₀ * (𝕂).fermionicHamiltonian τ * P₀ - lam⁻¹ • (P₀ * (𝕂).fermionicHamiltonian τ * R *
        (𝕂).fermionicHamiltonian τ * P₀) =
      (∑ v, S.matterEmb v (mass v) - lam⁻¹ • S.vacuumExchange τ plaq β t) * P₀ := by
  set B := ∑ i : P ⊕ (E × Bool), (𝕂).fermionicTerm τ (.inr (.inr i)) with hB
  set M₀ := ∑ v, S.matterEmb v (mass v) with hM₀
  have h2 : (𝕂).fermionicHamiltonian τ = M₀ + B := by
    rw [KogutSusskind.fermionicHamiltonian, Fintype.sum_sum_type, Fintype.sum_sum_type, ← hB,
      sum_eq_zero fun e _ ↦ show (𝕂).fermionicTerm τ (.inl e) = 0 from hel e, zero_add]
    rfl
  have hM : Commute P₀ M₀ := hS.commute_proj (hS.sum fun v _ ↦ hS.matterEmb v _)
  have hB0 : P₀ * B * P₀ = 0 := by
    rw [hB, mul_sum, sum_mul]
    refine sum_eq_zero fun i _ ↦ ?_
    have hne {a : E → ℤ} (ha : ∑ e, a e ^ 2 ≠ 0) : a ≠ 0 := by
      rintro rfl
      simp at ha
    rcases i with p | i
    · refine hS.proj_mul_mul_proj (hS.smul (hS.wilsonLoop (plaq p).2) (β p)) (hne ?_)
      rw [Lattice.Path.sum_flow_sq_eq_length _ (hcard p)]
      have := hlen p
      lia
    · refine hS.proj_mul_mul_proj (sh_hop hS.toIsFluxGrading i) (hne ?_)
      rw [sum_hopShift_sq]
      exact one_ne_zero
  have h3 := hS.proj_mul_mul_res_mul_mul_proj (elec := elec) (helec := helec) (mass := mass)
    (hmass := hmass) (β := β) (t := t) hJ hc hloop hcard hlen
  rw [← hB] at h3
  have h4 : P₀ * M₀ * R = 0 := by rw [hM.eq, mul_assoc, hS.proj_mul_res, mul_zero]
  have h5 : R * M₀ * P₀ = 0 := by
    rw [mul_assoc, ← hM.eq, ← mul_assoc, hS.res_mul_proj, zero_mul]
  have h6 : P₀ * (M₀ + B) * R * (M₀ + B) * P₀ = P₀ * B * R * B * P₀ := by
    rw [mul_add P₀, add_mul _ _ R, h4, zero_add, mul_add _ M₀, add_mul _ _ P₀,
      show P₀ * B * R * M₀ * P₀ = P₀ * B * (R * M₀ * P₀) by simp only [mul_assoc], h5, mul_zero,
      zero_add]
  rw [h2, h6, h3, mul_add, add_mul, hB0, add_zero, hM.eq, mul_assoc M₀, hS.isIdempotentElem.eq,
    sub_mul, smul_mul_assoc]

end IsElectricVacuum

/-- **One fermion at every vertex**: on an operator `B` with values in such states the second order
of the hops is the exchange of the components,
`-λ⁻¹ Σ_e |t_e|² (N_x + N_y - 2 Π_{xy}) = Σ_e (2 |t_e|² / λ) (Π_{xy} - 1)`. -/
theorem vacuumExchange_mul [Fintype E] [Fintype P] {lam : ℝ} (hl : lam ≠ 0) {B : 𝒜}
    (hN : ∀ v, S.fermionNumber τ v * B = B) (M₀ : 𝒜) :
    (M₀ - lam⁻¹ • S.vacuumExchange τ plaq β t) * B =
      (M₀ + ∑ e, (2 * ‖t e‖ ^ 2 / lam) • (S.fermionExchange τ (Λ.src e) (Λ.dst e) - 1) -
        lam⁻¹ • ∑ q : P × P with (plaq q.1).2.flow + (plaq q.2).2.flow = 0,
          (β q.1 * β q.2 / (plaq q.2).2.length) •
            (S.wilsonLoop (plaq q.1).2 * S.wilsonLoop (plaq q.2).2)) * B := by
  have h2 (e : E) : (((‖t e‖ ^ 2 : ℝ) : ℂ) • (S.fermionNumber τ (Λ.src e) +
        S.fermionNumber τ (Λ.dst e) - 2 • S.fermionExchange τ (Λ.src e) (Λ.dst e))) * B =
      -(lam • ((2 * ‖t e‖ ^ 2 / lam) • ((S.fermionExchange τ (Λ.src e) (Λ.dst e) - 1) * B))) := by
    rw [smul_mul_assoc, sub_mul, add_mul, hN, hN, sub_mul, one_mul, smul_mul_assoc, smul_smul,
      mul_div_cancel₀ _ hl, Complex.coe_smul]
    module
  have h3 : (∑ e, ((‖t e‖ ^ 2 : ℝ) : ℂ) • (S.fermionNumber τ (Λ.src e) +
        S.fermionNumber τ (Λ.dst e) - 2 • S.fermionExchange τ (Λ.src e) (Λ.dst e))) * B =
      -(lam • ((∑ e, (2 * ‖t e‖ ^ 2 / lam) •
        (S.fermionExchange τ (Λ.src e) (Λ.dst e) - 1)) * B)) := by
    rw [sum_mul, sum_congr rfl fun e _ ↦ h2 e, sum_neg_distrib, ← smul_sum, sum_mul]
    simp only [smul_mul_assoc]
  rw [vacuumExchange, sub_mul, smul_mul_assoc, add_mul, h3, smul_add,
    smul_neg, inv_smul_smul₀ hl, sub_mul, add_mul, smul_mul_assoc]
  abel

end GaugeSystem

end LGT
