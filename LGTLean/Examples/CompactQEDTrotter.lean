/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDFluxTail
import LGTLean.Models.PureFlux.SparsePlaquettes
import LGTLean.Reduction.UniformTrotter.ProductFormula
import LGTLean.Reduction.UniformTrotter.TrialState

/-!
# Compact QED: the error of the product formula, uniformly in the coupling

The Kogut–Susskind Hamiltonian of compact QED on an arbitrary finite lattice is `H = H_E + H_B`,
`H_E = (g²/2) Σ_e l_e²` diagonal and unbounded in the fluxes, and
`H_B = -(1/(2g²)) Σ_p (U_p + U_p†)`, which is diagonal in the angles and bounded by `|P|/g²`. A
quantum simulation alternates the two evolutions, one step of length `τ` being

`S(τ) = e^{-i τ H_E / 2} e^{-i τ H_B} e^{-i τ H_E / 2}`.

At weak coupling `g → 0`, where the continuum limit lies, the norm of `H_B` grows as `1/g²`, and
so do the nested commutators that bound the error of the product formula in the operator norm;
`H_E` has no norm at all without a truncation of the fluxes. On a state `u` of energy at most `ω`
above the ground state the error is uniform in `g`. Let every link lie in at most `n` plaquettes,
let the plaquettes have at most `q` links, and let `n q τ ≤ 1`. Then `r` steps reach the time
`t = rτ` with

`‖S(τ)^r u(0) - u(t)‖ ≤ (nq/2) t τ² (ω + |E|/2 + (3 + max(1, g²)) q |P| / 2) ‖u(0)‖`

(`LGT.CompactQED.norm_trotter_evolution_sub_le`). The number of steps for an error `ε` is therefore
of order `t^{3/2} (nq)^{1/2} ((ω + |E| + q|P|)/ε)^{1/2}` for every `g ≤ 1`, with no truncation of
the fluxes. The energy of the ground state enters through a trial state:
`E₀ + |P|/g² ≤ |E|/2 + (3/2) q |P|` for every coupling
(`LGT.CompactQED.lowerBound_add_le`). For a state `ψ` in the domain of `H` that is not a combination
of eigenvectors, the same bound holds against the dynamics `e^{-i t H}` of
`LGTLean/Reduction/Propagator.lean`, with `𝓔 = ‖(H + |P|/g²) ψ‖ / ‖ψ‖` in the place of the energies
(`LGT.CompactQED.norm_trotter_propagator_sub_le`).

One step is exactly a circuit of commuting gates on single links, `e^{-i τ g² l_e² / 4}`, and on
single plaquettes, `e^{i τ (U_p + U_p†)/(2g²)}` (`LGT.CompactQED.strangStep_eq_gates`), so the
bound is the whole error of the digital simulation with untruncated links.

Sources: the Hamiltonian is that of arXiv:1503.02312, `eq:abKS` (line 726); the alternation of the
two evolutions is that of the digital simulation of arXiv:1607.03656.

## Main definitions

* `LGT.CompactQED.linkGate`, `LGT.CompactQED.plaquetteGate` — the gates of one link and of one
  plaquette.

## Main results

* `LGT.CompactQED.hoppingPart_add_eq` — `H_B + |P|/g²` as a sum of squares.
* `LGT.CompactQED.lowerBound_add_le` — the energy of the ground state, uniformly in `g`.
* `LGT.CompactQED.norm_trotter_propagator_sub_le` — **the error of the product formula**.
* `LGT.CompactQED.norm_trotter_evolution_sub_le` — the same in terms of the energies above the
  ground state.
* `LGT.CompactQED.strangStep_eq_gates` — one step as a circuit of gates.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace CompactQED

open FluxTail UniformTrotter

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n q : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- **The magnetic term as a sum of squares**: `H_B + |P|/g² = (1/(2g²)) Σ_p (2 - U_p - U_p†)`. -/
theorem hoppingPart_add_eq (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ) :
    hoppingPart (hopData Λ plaq g) + ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • 1 =
      magneticEnergy (fun p ↦ (plaq p).2.flow) g := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  have h := act_eq (hopData Λ plaq g) ψ x
  rw [HopData.act, add_right_inj] at h
  rw [add_apply, lp.coeFn_add, Pi.add_apply, ← h, isShiftSum_magneticEnergy _ _ ψ x,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib, smul_apply, one_apply_eq_self, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [hopData, Equiv.coe_addRight, Equiv.addRight_symm, Complex.conj_ofReal, signedShift,
    Sum.elim_inl, Sum.elim_inr, translate_eq_add]

omit [Fintype V] [DecidableEq V] in
/-- **The energy of the ground state is bounded uniformly in the coupling**: a lower bound `E₀` of
the energy satisfies `E₀ + |P|/g² ≤ |E|/2 + (3/2) q |P|`. The constant `|P|/g²` makes the magnetic
term nonnegative. -/
theorem lowerBound_add_le (hg : g ≠ 0) {E₀ : ℝ} (hE : (hopData Λ plaq g).IsLowerBound E₀)
    (hw : IsSparse (fun p ↦ (plaq p).2.flow) n q) :
    E₀ + Fintype.card P / g ^ 2 ≤ Fintype.card E / 2 + 3 / 2 * q * Fintype.card P :=
  lowerBound_add_le_of_embedding hg hw hE (Function.Embedding.refl _) (Function.Embedding.refl _)
    (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun p hp ↦ absurd (Set.mem_range_self p) hp

omit [Fintype V] [DecidableEq V] in
/-- **The error of the product formula for compact QED, for a general initial state.** Let `H` be
the Kogut–Susskind Hamiltonian, with no truncation of the fluxes, and `U(t) = e^{-i t H}`. Let `ψ`
lie in its domain, with `‖(H + |P|/g²) ψ‖ ≤ 𝓔 ‖ψ‖`; the constant makes the magnetic term
nonnegative, and the ground state has `𝓔 ≤ |E|/2 + (3/2) q |P|` for every coupling
(`LGT.CompactQED.lowerBound_add_le`). Let every link lie in at most `n ≥ 1` plaquettes, each passing
it at most once, and let the plaquettes have at most `q ≥ 2` links. Then `r` steps
`S(τ) = e^{-i τ H_E / 2} e^{-i τ H_B} e^{-i τ H_E / 2}` with `n q τ ≤ 1` satisfy

`‖S(τ)^r ψ - U(rτ) ψ‖ ≤ (nq/2) (rτ) τ² (𝓔 + max(1, g²) q |P| / 2) ‖ψ‖`. -/
theorem norm_trotter_propagator_sub_le (hg : g ≠ 0) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn1 : 1 ≤ n) (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    (hq2 : 2 ≤ q) (hq : ∀ p, (plaq p).2.length ≤ q) {ψ h : ℓ²(E → ℤ, ℂ)}
    (hh : ∀ l, h l = (hopData Λ plaq g).act ψ l) {𝓔 : ℝ} (h𝓔 : 0 ≤ 𝓔)
    (hE : ‖h + ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • ψ‖ ≤ 𝓔 * ‖ψ‖) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ1 : n * q * τ ≤ 1) (r : ℕ) :
    ‖(strangStep (hopData Λ plaq g).diag (hoppingPart (hopData Λ plaq g)) τ ^ r) ψ -
        (hopData Λ plaq g).propagator (r * τ) ψ‖ ≤
      n * q / 2 * (r * τ) * τ ^ 2 * (𝓔 + max 1 (g ^ 2) * (q * Fintype.card P / 2)) * ‖ψ‖ := by
  have hb := hoppingPart_add_eq Λ plaq g
  have hB : IsSelfAdjoint (hoppingPart (hopData Λ plaq g) +
      ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • 1) := by
    rw [hb]
    exact isSelfAdjoint_magnetic
  rw [← norm_strangStep_add_const_pow_sub _ (isSelfAdjoint_hoppingPart _) hB]
  have hh' : ∀ l, (h + ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • ψ) l = electricEnergy g l * ψ l +
      (hoppingPart (hopData Λ plaq g) + ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • 1) ψ l := fun l ↦ by
    rw [lp.coeFn_add, Pi.add_apply, hh, act_eq, add_apply, lp.coeFn_add, Pi.add_apply]
    exact add_assoc _ _ _
  revert hB hh'
  rw [hb]
  exact fun hB hh' ↦ norm_strangStep_pow_propagator_sub_le hg
    (PureFlux.isSparse_flow hflow hn hq) hn1 hq2 hB hh' h𝓔 hE hτ hτ1 r

omit [Fintype V] [DecidableEq V] in
/-- **The error of the product formula for compact QED, uniformly in the coupling.** Let `ψ_j` be
orthonormal eigenvectors of the Kogut–Susskind Hamiltonian, with no truncation of the fluxes, with
energies `ε_j ≤ E₀ + ω`, `E₀` a lower bound of the energy, and let
`u(t) = Σ_j c_j e^{-i ε_j t} ψ_j`. Let every link lie in at most `n ≥ 1` plaquettes, each passing
it at most once, and let the plaquettes have at most `q ≥ 2` links. Then `r` steps
`S(τ) = e^{-i τ H_E / 2} e^{-i τ H_B} e^{-i τ H_E / 2}` with `n q τ ≤ 1` satisfy

`‖S(τ)^r u(0) - u(rτ)‖ ≤
  (nq/2) (rτ) τ² (ω + |E|/2 + (3 + max(1, g²)) q |P| / 2) ‖u(0)‖`. -/
theorem norm_trotter_evolution_sub_le (hg : g ≠ 0) {E₀ ω : ℝ}
    (hE : (hopData Λ plaq g).IsLowerBound E₀) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn1 : 1 ≤ n) (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    (hq2 : 2 ≤ q) (hq : ∀ p, (plaq p).2.length ≤ q) (hω : 0 ≤ ω) {ι : Type*} [Fintype ι]
    {ψ : ι → ℓ²(E → ℤ, ℂ)} (ho : Orthonormal ℂ ψ) {ε : ι → ℝ}
    (hε : ∀ i l, (hopData Λ plaq g).act (ψ i) l = ε i * ψ i l) (h1 : ∀ i, ε i ≤ E₀ + ω)
    (c : ι → ℂ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : n * q * τ ≤ 1) (r : ℕ) :
    ‖(strangStep (hopData Λ plaq g).diag (hoppingPart (hopData Λ plaq g)) τ ^ r)
        (evolution ψ ε c 0) - evolution ψ ε c (r * τ)‖ ≤
      n * q / 2 * (r * τ) * τ ^ 2 *
        (ω + Fintype.card E / 2 + (3 + max 1 (g ^ 2)) * q * Fintype.card P / 2) *
          ‖evolution ψ ε c 0‖ := by
  have hw := PureFlux.isSparse_flow hflow hn hq
  set b : ℝ := Fintype.card P / g ^ 2 with hb
  have hb' : hoppingPart (hopData Λ plaq g) + (b : ℂ) • 1 =
      magneticEnergy (fun p ↦ (plaq p).2.flow) g := hoppingPart_add_eq Λ plaq g
  -- the eigenvalue equation of the nonnegative operator
  have hε' : ∀ j x, electricEnergy g x * ψ j x +
      magneticEnergy (fun p ↦ (plaq p).2.flow) g (ψ j) x = ((ε j + b : ℝ) : ℂ) * ψ j x :=
    fun j x ↦ by
    have h := hε j x
    rw [act_eq] at h
    rw [← hb', add_apply, lp.coeFn_add, Pi.add_apply, smul_apply, one_apply_eq_self,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, add_mul, ← h]
    exact (add_assoc _ _ _).symm
  have h0 := lowerBound_add_le hg hE hw
  have hle : ∀ j, ε j + b ≤ ω + Fintype.card E / 2 + 3 / 2 * q * Fintype.card P := fun j ↦ by
    linarith [h1 j]
  have hge : ∀ j, 0 ≤ ε j + b := fun j ↦ eigenvalue_nonneg (ho.ne_zero j) (hε' j)
  have h := norm_trotter_propagator_sub_le hg hflow hn1 hn hq2 hq (ψ := evolution ψ ε c 0)
    (act_evolution _ hε c 0) (𝓔 := ω + Fintype.card E / 2 + 3 / 2 * q * Fintype.card P)
    (by positivity) (by
      rw [← evolution_add_const_mul]
      exact norm_evolution_mul_le ho ε c (by positivity)
        (fun j ↦ by rw [abs_of_nonneg (hge j)]; exact hle j) 0) hτ hτ1 r
  rw [HopData.propagator_evolution hε] at h
  refine h.trans (le_of_eq ?_)
  ring

/-! ### The step as a circuit -/

/-- **The gate of one link**, `e^{-i s (g²/2) l_e²}`: a phase that depends on the flux of `e`. -/
def linkGate (g : ℝ) (e : E) (s : ℝ) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  phase (fun l ↦ g ^ 2 / 2 * (l e : ℝ) ^ 2) s

variable (plaq g) in
/-- The magnetic energy of one plaquette, `-(1/(2g²)) (U_p + U_p†)`. -/
def plaquetteEnergy (p : P) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) • (shift (plaq p).2.flow + star (shift (plaq p).2.flow))

variable (plaq g) in
/-- **The gate of one plaquette**, `e^{i s (U_p + U_p†) / (2g²)}`. -/
def plaquetteGate (p : P) (s : ℝ) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  expI (plaquetteEnergy plaq g p) s

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem pairwise_commute_linkGate (g s : ℝ) (S : Set E) :
    S.Pairwise (Function.onFun Commute fun e ↦ linkGate g e s) := fun _ _ _ _ _ ↦
  ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ by
    simp only [linkGate, mul_apply_eq_comp, phase_apply]
    ring

omit [Fintype V] [DecidableEq V] [Fintype E] [Fintype P] in
theorem commute_plaquetteEnergy (p p' : P) :
    Commute (plaquetteEnergy plaq g p) (plaquetteEnergy plaq g p') := by
  have hT := isCommutingUnitary_shift (X := E → ℤ) fun p ↦ (plaq p).2.flow
  exact ((((hT.comm p p').add_right (hT.comm_star p p')).add_left
    ((hT.comm_star p' p).symm.add_right (hT.comm p p').star_star)).smul_left _).smul_right _

omit [Fintype V] [DecidableEq V] [Fintype E] [Fintype P] in
theorem pairwise_commute_plaquetteGate (s : ℝ) (S : Set P) :
    S.Pairwise (Function.onFun Commute fun p ↦ plaquetteGate plaq g p s) := fun p _ p' _ _ ↦ by
  let : NormedAlgebra ℚ (ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)) := .restrictScalars ℚ ℂ _
  exact ((((commute_plaquetteEnergy p p').smul_left _).smul_right _).smul_left _ |>.smul_right
    _).exp

omit [Fintype V] [DecidableEq V] in
theorem sum_plaquetteEnergy :
    ∑ p, plaquetteEnergy plaq g p = hoppingPart (hopData Λ plaq g) := by
  rw [hoppingPart]
  refine Finset.sum_congr rfl fun p _ ↦ ContinuousLinearMap.ext fun ψ ↦ lp.ext <|
    funext fun x ↦ ?_
  rw [plaquetteEnergy, star_shift, adjoint_hopOp, smul_apply, lp.coeFn_smul, Pi.smul_apply,
    add_apply, add_apply, lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, shift_apply,
    shift_apply, hopOp_apply, hopOp_apply]
  simp only [hopData, Equiv.coe_addRight, Equiv.addRight_symm, Complex.conj_ofReal, smul_eq_mul,
    mul_add, translate_eq_add]

omit [Fintype V] [DecidableEq V] in
/-- **One step of the product formula is a circuit of gates on single links and single
plaquettes**, exactly: `S(τ) = (Π_e e^{-i τ g² l_e² / 4}) (Π_p e^{i τ (U_p + U_p†)/(2g²)})
(Π_e e^{-i τ g² l_e² / 4})`. In each product the gates commute. -/
theorem strangStep_eq_gates (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (g τ : ℝ) :
    strangStep (hopData Λ plaq g).diag (hoppingPart (hopData Λ plaq g)) τ =
      Finset.univ.noncommProd (fun e ↦ linkGate g e (τ / 2))
          (pairwise_commute_linkGate g _ _) *
        Finset.univ.noncommProd (fun p ↦ plaquetteGate plaq g p τ)
          (pairwise_commute_plaquetteGate _ _) *
        Finset.univ.noncommProd (fun e ↦ linkGate g e (τ / 2))
          (pairwise_commute_linkGate g _ _) := by
  have h1 : phase (hopData Λ plaq g).diag (τ / 2) =
      Finset.univ.noncommProd (fun e ↦ linkGate g e (τ / 2))
        (pairwise_commute_linkGate g _ _) := by
    have key : ∀ S : Finset E, phase (fun l : E → ℤ ↦ ∑ e ∈ S, g ^ 2 / 2 * (l e : ℝ) ^ 2) (τ / 2) =
        S.noncommProd (fun e ↦ linkGate g e (τ / 2))
          (pairwise_commute_linkGate g _ _) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty =>
        refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
        rw [phase_apply, Finset.noncommProd_empty]
        simp
      | insert e S he ih =>
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ he, ← ih]
        refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
        rw [mul_apply_eq_comp, linkGate, phase_apply, phase_apply, phase_apply, ← mul_assoc,
          ← Complex.exp_add, Finset.sum_insert he]
        congr 2
        push_cast
        ring
    rw [← key]
    congr 1
    funext l
    exact Finset.mul_sum _ _ _
  have h2 : expI (hoppingPart (hopData Λ plaq g)) τ =
      Finset.univ.noncommProd (fun p ↦ plaquetteGate plaq g p τ)
        (pairwise_commute_plaquetteGate _ _) := by
    let : NormedAlgebra ℚ (ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)) := .restrictScalars ℚ ℂ _
    rw [← sum_plaquetteEnergy, expI, Finset.smul_sum, Finset.smul_sum]
    exact NormedSpace.exp_sum_of_commute _ _ fun p _ p' _ _ ↦
      ((((commute_plaquetteEnergy p p').smul_left _).smul_right _).smul_left _).smul_right _
  rw [strangStep, h1, h2]

end CompactQED

end LGT
