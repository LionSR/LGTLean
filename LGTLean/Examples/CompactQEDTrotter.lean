/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDFluxTail
import LGTLean.Gauge.FluxTube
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
(`LGT.CompactQED.lowerBound_add_le`).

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
* `LGT.CompactQED.norm_trotter_evolution_sub_le` — **the error of the product formula**.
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
/-- The flows of the plaquettes are sparse: at most `n` plaquettes at a link, at most `q` links in
a plaquette. -/
theorem isSparse_flow (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    (hq : ∀ p, (plaq p).2.length ≤ q) :
    IsSparse (fun p ↦ (plaq p).2.flow) n q where
  abs_le_one := hflow
  sum_left_le e := by
    calc ∑ p, |(plaq p).2.flow e| ≤ ∑ p, if (plaq p).2.flow e ≠ 0 then 1 else 0 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs with h
          · exact hflow p e
          · rw [not_not] at h
            simp [h]
      _ = ((Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card : ℤ) := by
          rw [Finset.sum_boole]
      _ ≤ n := by exact_mod_cast hn e
  sum_right_le p := ((plaq p).2.sum_abs_flow_le_length).trans (by exact_mod_cast hq p)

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
    E₀ + Fintype.card P / g ^ 2 ≤ Fintype.card E / 2 + 3 / 2 * q * Fintype.card P := by
  obtain ⟨Y, S, hS, hpos, hA, hB⟩ := exists_trialState hg hw
  set y : (E → ℤ) →₀ ℂ := Finsupp.onFinset S (fun x ↦ (Y x : ℂ)) fun x hx ↦ by
    by_contra h
    exact hx (by rw [hS x h, Complex.ofReal_zero]) with hy
  have hyx : ∀ x, y x = (Y x : ℂ) := fun x ↦ rfl
  have hn : ∀ x, ‖y x‖ ^ 2 = Y x ^ 2 := fun x ↦ by
    rw [hyx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := hE y
  rw [HopData.form, tsum_eq_sum (s := S) (fun x hx ↦ by rw [hn, hS x hx]; simp),
    tsum_eq_sum (s := S) (fun x hx ↦ by rw [hn, hS x hx]; simp)] at h
  have hhop : ∀ p, (∑' x, conj (y x) * ((hopData Λ plaq g).coeff p x *
      y ((hopData Λ plaq g).perm p x))).re =
        -((g ^ 2)⁻¹ / 2) * ∑ x ∈ S, Y x * Y (x + (plaq p).2.flow) := fun p ↦ by
    rw [tsum_eq_sum (s := S) (fun x hx ↦ by rw [hyx, hS x hx]; simp), Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hyx, hopData, Equiv.coe_addRight, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  simp only [hhop, hn] at h
  set s := ∑ x ∈ S, Y x ^ 2 with hs
  have hBsum : ∑ p, (s - ∑ x ∈ S, Y x * Y (x + (plaq p).2.flow)) ≤
      Fintype.card P * (3 / 2 * q * g ^ 2 * s) := by
    refine (Finset.sum_le_sum fun p _ ↦ hB p).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hBsum
  have hg2 : 0 < g ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have h2 := mul_le_mul_of_nonneg_left hBsum (inv_nonneg.2 hg2.le)
  rw [← Finset.mul_sum] at h
  have h3 : (g ^ 2)⁻¹ * (Fintype.card P * (3 / 2 * q * g ^ 2 * s)) =
      3 / 2 * q * Fintype.card P * s := by field_simp
  have h4 : ∑ x ∈ S, (hopData Λ plaq g).diag x * Y x ^ 2 ≤ Fintype.card E / 2 * s := hA
  rw [h3] at h2
  rw [add_mul, div_eq_mul_inv]
  linarith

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
  have hw := isSparse_flow hflow hn hq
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
  have h := norm_strangStep_pow_evolution_sub_le hg hw hn1 hq2 ho hε'
    (𝓔 := ω + Fintype.card E / 2 + 3 / 2 * q * Fintype.card P) (by positivity)
    (fun j ↦ by rw [abs_of_nonneg (hge j)]; exact hle j) c hτ hτ1 r
  rw [← hb', norm_strangStep_add_const_pow_sub] at h
  have hinit : ‖evolution ψ (fun j ↦ ε j + b) c 0‖ = ‖evolution ψ ε c 0‖ := by
    simp [evolution]
  rw [hinit] at h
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
