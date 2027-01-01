/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import LGTLean.Realization.Boson
import LGTLean.Reduction.GaussPenalty
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Plaquettes from a Gauss-law penalty: bosons on the links

The first simulation proposal for compact QED in two space dimensions reviewed by Zohar, Cirac
and Reznik. Every link `e` of the lattice carries bosons of one species, whose number `N_e`
represents the electric field, and the Gauss law is imposed by a penalty `λ Σ_n G_n²` with the
*sum* Gauss law of the experiment, `G_n = Σ_{e ∋ n} N_e - Δ_n` (each link counted once at each
of its endpoints; the electric field is the excess `N_e - N_0`, and the constant `N_0` is
absorbed into `Δ_n`). Laser-assisted hops `a†_p a_q` move an atom between two links that share
a vertex. Such a hop violates the Gauss law by `+1` at the other end of `p` and `-1` at the other
end of `q`. Hence, by `LGT.GaussPenalty`:

* every hop maps the gauge-invariant sector into the eigenspace `2λ` of the penalty, and the
  second-order effective Hamiltonian is exactly `-(2λ)⁻¹ P V² P`;
* around a plaquette with links `e₁, e₂, e₃, e₄` (vertices `a, b, c, d`), the product of the
  hops `a†_{e₁} a_{e₂}` and `a†_{e₃} a_{e₄}` restores the Gauss law, and so do a hop and its
  inverse; these are the terms of the second-order Hamiltonian. In the variables of the atoms the
  plaquette is `a†₁ a₂ a†₃ a₄`, with alternating signs of the phases.

On the whole torus, in the quantum-rotor form of the hops, the effective Hamiltonian through second
order is `LGT.PenaltyPlaquette.effective_torus`. That the second-order term governs the low-energy
spectrum, a bound the source does not state, is proved in `LGT.GaussPenaltyBound` on a
finite-dimensional space with a bounded perturbation, not on the Fock space here, whose hops are
unbounded; it is instantiated on the sector of fixed atom number in
`LGTLean.Examples.PenaltyPlaquetteSector`. The quantum-rotor approximation `a ≈ √N₀ e^{iθ}` is
proved in `LGTLean.Examples.PenaltyPlaquetteRotor` only on states supported near the condensate
occupation. See `docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760), `eq:modgauss`
(lines 1842–1844) and the figure `fig:Generation-of-plaquette` (lines 1815–1834).

## Main definitions

* `LGT.PenaltyPlaquette.inc` — the number of times a link meets a vertex.
* `LGT.PenaltyPlaquette.gauss` — the sum Gauss law `G_n`.
* `LGT.PenaltyPlaquette.HopFamily` — the hops of the proposal, with arbitrary amplitudes.

## Main results

* `LGT.PenaltyPlaquette.shifts_hop` — a hop shifts the Gauss law by `inc p - inc q`.
* `LGT.PenaltyPlaquette.HopFamily.secondOrder_eq` — the second-order term of a sum of hops
  between neighbouring links is `-(2λ)⁻¹ P V² P`.
* `LGT.PenaltyPlaquette.isGaugeInvariant_plaquette`, `LGT.PenaltyPlaquette.isGaugeInvariant_back`
  — the plaquettes and the back-and-forth hops restore the Gauss law.
-/

namespace LGT

namespace PenaltyPlaquette

open Boson GaussPenalty

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E)

/-- The number of endpoints of the link `e` at the vertex `v`. -/
def inc (v : V) (e : E) : ℂ :=
  (if Λ.src e = v then 1 else 0) + (if Λ.dst e = v then 1 else 0)

/-- The sum Gauss law `G_n = Σ_e inc(n, e) N_e - Δ_n`. Source: arXiv:1503.02312,
`eq:modgauss`. -/
noncomputable def gauss (Δ : V → ℂ) (v : V) : Module.End ℂ (Fock E) :=
  diagEnd fun n ↦ ∑ e, inc Λ v e * n e - Δ v

omit [Fintype E] in
/-- A diagonal operator whose function changes by `d` under a hop `q → p` moves past the hop. -/
theorem diagEnd_mul_hop (f : (E → ℕ) → ℂ) (p q : E) (d : ℂ)
    (hf : ∀ n : E → ℕ, n q ≠ 0 → f (n - e q + e p) = f n + d) :
    diagEnd f * (cr p * an q) = cr p * an q * (diagEnd f + d • 1) :=
  Finsupp.lhom_ext fun n z ↦ by
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, an_single, cr_single, diagEnd_single,
      Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]
    by_cases h : n q = 0
    · simp [h, sq_zero]
    · rw [hf n h]
      ring_nf

omit [Fintype V] in
/-- **A hop `a†_p a_q` shifts the Gauss law by `inc p - inc q`**, for `p ≠ q`. -/
theorem shifts_hop (Δ : V → ℂ) {p q : E} (hpq : p ≠ q) :
    Shifts (gauss Λ Δ) (cr p * an q) fun v ↦ inc Λ v p - inc Λ v q := by
  intro v
  refine diagEnd_mul_hop _ p q _ fun n hn ↦ ?_
  have hcast : ∀ x : E, ((n - e q + e p) x : ℂ) =
      n x - (if x = q then 1 else 0) + (if x = p then 1 else 0) := by
    intro x
    by_cases hxq : x = q
    · subst hxq
      rw [add_e_apply_of_ne hpq.symm, Pi.sub_apply, e_self,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]
      simp [Ne.symm hpq]
    · by_cases hxp : x = p
      · subst hxp
        simp [e_self, sub_e_apply_of_ne hxq, hxq]
      · simp [hxq, hxp]
  simp only [hcast, mul_add, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

omit [Fintype E] [DecidableEq E] in
/-- The sum of the squared shifts of a hop between links meeting `a, b` and `b, c`, with
`a ≠ c`, is `2`. -/
theorem sum_sq_shift {p q : E} {a b c : V} (hac : a ≠ c)
    (hp : ∀ v, inc Λ v p = (if v = a then 1 else 0) + (if v = b then 1 else 0))
    (hq : ∀ v, inc Λ v q = (if v = b then 1 else 0) + (if v = c then 1 else 0)) :
    ∑ v, (inc Λ v p - inc Λ v q) ^ 2 = 2 := by
  have h : ∀ v, (inc Λ v p - inc Λ v q) ^ 2 =
      (if v = a then 1 else 0) + (if v = c then 1 else 0) := by
    intro v
    rw [hp, hq]
    by_cases hva : v = a <;> by_cases hvc : v = c <;> simp_all
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- **The hops of the proposal**: a family of hops `t_k a†_{p k} a_{q k}` between distinct links,
closed under reversal with conjugate amplitudes, so that their sum is Hermitian, and each changing
the Gauss law by a vector of squared length `2`. The last condition holds for links sharing one
vertex (`LGT.PenaltyPlaquette.sum_sq_shift`), as in `LGT.PenaltyPlaquette.HopFamily.uniform`. The
amplitudes may be complex and depend on the hop. Source: arXiv:1503.02312,
`fig:Generation-of-plaquette` (lines 1815–1834). -/
structure HopFamily (κ : Type*) where
  /-- The link that receives the atom. -/
  p : κ → E
  /-- The link that gives the atom. -/
  q : κ → E
  /-- The amplitude of the hop. -/
  amp : κ → ℂ
  /-- The reversal of the hops. -/
  rev : κ ≃ κ
  /-- The two links are distinct. -/
  ne (k : κ) : p k ≠ q k
  /-- The reversed hop ends where the hop starts. -/
  p_rev (k : κ) : p (rev k) = q k
  /-- The reversed hop starts where the hop ends. -/
  q_rev (k : κ) : q (rev k) = p k
  /-- The reversed hop has the conjugate amplitude. -/
  amp_rev (k : κ) : amp (rev k) = starRingEnd ℂ (amp k)
  /-- A hop violates the Gauss law by a vector of squared length `2`. -/
  sum_sq (k : κ) : ∑ v, (inc Λ v (p k) - inc Λ v (q k)) ^ 2 = 2

namespace HopFamily

variable {Λ} {κ : Type*}

/-- **Hops of one real amplitude between links meeting `a k, b k` and `b k, c k`**, `a k ≠ c k`,
closed under reversal: the hops of arXiv:1503.02312, `fig:Generation-of-plaquette`. -/
@[simps]
def uniform (κ₀ : ℝ) {p q : κ → E} {a b c : κ → V} (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) : HopFamily Λ κ where
  p := p
  q := q
  amp _ := κ₀
  rev := σ
  ne := hpq
  p_rev k := (hσ k).1
  q_rev k := (hσ k).2
  amp_rev _ := (Complex.conj_ofReal κ₀).symm
  sum_sq k := sum_sq_shift Λ (hac k) (hp k) (hq k)

/-- The hops with all amplitudes multiplied by a real number `s`. -/
@[simps]
def scale (h : HopFamily Λ κ) (s : ℝ) : HopFamily Λ κ :=
  { h with
    amp := fun k ↦ s * h.amp k
    amp_rev := fun k ↦ by simp [h.amp_rev] }

variable [Fintype κ]

section Weight

omit [Fintype E] [DecidableEq E]

/-- The total amplitude `Σ_k |t_k|` of the hops; `|κ₀| |κ|` for hops of one amplitude `κ₀`. -/
noncomputable def weight (h : HopFamily Λ κ) : ℝ :=
  ∑ k, ‖h.amp k‖

theorem weight_nonneg (h : HopFamily Λ κ) : 0 ≤ h.weight :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem weight_scale (h : HopFamily Λ κ) (s : ℝ) : (h.scale s).weight = |s| * h.weight := by
  simp [weight, Finset.mul_sum]

/-- A sum weighted by the amplitudes is bounded by the total amplitude. -/
theorem norm_sum_smul_le (h : HopFamily Λ κ) {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℂ F] {f : κ → F} {B : ℝ} (hf : ∀ k, ‖f k‖ ≤ B) :
    ‖∑ k, h.amp k • f k‖ ≤ h.weight * B := by
  rw [weight, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k _ ↦ ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hf k) (norm_nonneg _)

open scoped InnerProductSpace in
/-- **A sum of operators over the hops is symmetric** when reversed hops have adjoint
operators. -/
theorem isSymmetric_sum_smul (h : HopFamily Λ κ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {Y : κ → Module.End ℂ F}
    (hY : ∀ k x y, ⟪Y k x, y⟫_ℂ = ⟪x, Y (h.rev k) y⟫_ℂ) : (∑ k, h.amp k • Y k).IsSymmetric := by
  intro x y
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, hY, ← h.amp_rev]
  exact Equiv.sum_comp h.rev fun k ↦ h.amp k * ⟪x, Y k y⟫_ℂ

end Weight

/-- **The second-order term of the hops is `-(2λ)⁻¹ P V² P`** on the Fock space, for
`V = Σ_k t_k a†_{p k} a_{q k}` and any operator `R` inverting the penalty on its eigenspace `2λ`.
Source: arXiv:1503.02312, lines 1749–1760 and 1815–1834. -/
theorem secondOrder_eq (h : HopFamily Λ κ) (Δ : V → ℂ) (lam : ℂ) (P R : Module.End ℂ (Fock E))
    (hR : ∀ w, penalty (gauss Λ Δ) lam w = (lam * 2) • w → R w = (lam * 2)⁻¹ • w) {ψ : Fock E}
    (hψ : IsGaugeInvariant (gauss Λ Δ) ψ) :
    -(P * (∑ k, h.amp k • (cr (h.p k) * an (h.q k))) * R *
        (∑ k, h.amp k • (cr (h.p k) * an (h.q k)))) ψ =
      -(lam * 2)⁻¹ • (P * (∑ k, h.amp k • (cr (h.p k) * an (h.q k))) *
        (∑ k, h.amp k • (cr (h.p k) * an (h.q k)))) ψ :=
  GaussPenalty.secondOrder_eq lam 2 (fun k ↦ (shifts_hop Λ Δ (h.ne k)).smul _) h.sum_sq P R hR hψ

end HopFamily

omit [Fintype V] in
/-- **The plaquette restores the Gauss law**: around a plaquette with links `e₁` (between `a` and
`b`), `e₂` (`b`, `c`), `e₃` (`c`, `d`) and `e₄` (`d`, `a`), the product
`a†_{e₁} a_{e₂} a†_{e₃} a_{e₄}` keeps a vector gauge invariant. Source: arXiv:1503.02312,
`fig:Generation-of-plaquette`. -/
theorem isGaugeInvariant_plaquette (Δ : V → ℂ) {e₁ e₂ e₃ e₄ : E} {a b c d : V}
    (h₁₂ : e₁ ≠ e₂) (h₃₄ : e₃ ≠ e₄)
    (h₁ : ∀ v, inc Λ v e₁ = (if v = a then 1 else 0) + (if v = b then 1 else 0))
    (h₂ : ∀ v, inc Λ v e₂ = (if v = b then 1 else 0) + (if v = c then 1 else 0))
    (h₃ : ∀ v, inc Λ v e₃ = (if v = c then 1 else 0) + (if v = d then 1 else 0))
    (h₄ : ∀ v, inc Λ v e₄ = (if v = d then 1 else 0) + (if v = a then 1 else 0))
    {ψ : Fock E} (hψ : IsGaugeInvariant (gauss Λ Δ) ψ) :
    IsGaugeInvariant (gauss Λ Δ) ((cr e₁ * an e₂ * (cr e₃ * an e₄)) ψ) := by
  refine isGaugeInvariant_mul (shifts_hop Λ Δ h₁₂) ?_ hψ
  convert shifts_hop Λ Δ h₃₄ using 1
  funext v
  simp only [Pi.neg_apply, h₁, h₂, h₃, h₄]
  ring

omit [Fintype V] in
/-- **A hop followed by its inverse restores the Gauss law.** -/
theorem isGaugeInvariant_back (Δ : V → ℂ) {p q : E} (hpq : p ≠ q) {ψ : Fock E}
    (hψ : IsGaugeInvariant (gauss Λ Δ) ψ) :
    IsGaugeInvariant (gauss Λ Δ) ((cr p * an q * (cr q * an p)) ψ) := by
  refine isGaugeInvariant_mul (shifts_hop Λ Δ hpq) ?_ hψ
  convert shifts_hop Λ Δ hpq.symm using 1
  funext v
  simp only [Pi.neg_apply]
  ring

end PenaltyPlaquette

end LGT
