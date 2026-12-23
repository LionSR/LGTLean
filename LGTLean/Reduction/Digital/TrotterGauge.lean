/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.KogutSusskind
import LGTLean.Gauge.StringEnergy
import LGTLean.Net.TrotterLocal

/-!
# The Trotter error of the electric and magnetic Hamiltonians

For a Kogut–Susskind Hamiltonian on a gauge system whose algebra of observables is normed, the
electric term `h_E(e)` of a link commutes with the magnetic term of every plaquette that does not
contain `e`, since their supports are disjoint. Counting the remaining pairs,
`‖[H_E, H_B]‖ ≤ 2 ε β ∑_e #{p : e ∈ p}`, where `‖h_E(e)‖ ≤ ε`, every magnetic term has norm at
most `β` and `#{p : e ∈ p}` is the number of plaquettes containing the link `e`. If every link
lies in at most `c` plaquettes this is at most `2 ε β c 𝒩_links`, and the
first-order Trotter error of `H_KS = H_E + H_B` is at most `t²/N ε β c 𝒩_links`.

On the cubic lattice in `d` dimensions with both orientations of every plaquette listed, as the
Kogut–Susskind data of this library do (`H_B = λ_B ∑ Tr U_□ + H.c.`), every link lies in
`4(d - 1)` plaquette terms; with `ε = λ_E max_j |f(j)|`, the norm of `h_E`, and
`β = λ_B d_U`, a bound on `‖λ_B Tr U_□‖`, the bounds read
`‖[H_B, H_E]‖ ≤ 8(d - 1) λ_B λ_E max_j |f(j)| d_U 𝒩_links` and
`‖𝒰(t) - 𝒰_N(t)‖ ≤ t² d_U 𝒩_links/N · 4(d - 1) λ_B λ_E max_j |f(j)|`, the first term of the
first-order bound `firstordertrott`. The norms `ε` and `β` and the count `c` are hypotheses: the
lattice, the gauge group and the link algebras are arbitrary.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: the Hamiltonians `H_B`,
`H_E` and `H_KS = H_B + H_E` (lines 152–172), the first-order bound `firstordertrott`
(lines 567–573) and its electric–magnetic commutator (Appendix `App:error`, lines 1146–1152).

The terms of the source involving matter (the commutators of the gauge–matter terms with each
other, with `H_M` and with `H_E`) are in `LGTLean.Reduction.Digital.TrotterMatter`.

## Main results

* `LGT.GaugeSystem.KogutSusskind.norm_lie_electric_magnetic_le` — `‖[H_E, H_B]‖` by counting the
  plaquettes of every link.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_electric_magnetic_le` — the first-order
  Trotter error of `H_E + H_B`.
-/

open Matrix NormedSpace ManyBody

namespace LGT

namespace GaugeSystem

namespace KogutSusskind

variable {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} {Λ : Lattice V E} {P H : Type*}
  [DecidableEq E]

section Ring

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] {𝒜 : Type*} [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  (K : S.KogutSusskind P H)

/-- The electric term of a link commutes with the magnetic term of a plaquette not containing
the link. -/
theorem commute_electric_magnetic {e : E} {p : P} (he : e ∉ (K.plaquette p).2.links) :
    Commute (S.linkEmb e (K.electric e))
      (K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) := by
  classical
  refine K.interaction.commute_term_of_disjoint (K.interaction.mem (.inl e))
    (i := .inr (.inr (.inl p))) (Finset.disjoint_left.2 fun x hx hx' ↦ ?_)
  rcases x with x | x
  · simp only [support, Finset.inl_mem_disjSum, Finset.notMem_empty] at hx
  · simp only [support, Finset.inr_mem_disjSum, Finset.mem_singleton] at hx hx'
    exact he (hx ▸ hx')

end Ring

section Normed

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] {𝒜 : Type*} [NormedRing 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  (K : S.KogutSusskind P H)

variable [Fintype E] [Fintype P]

/-- **The electric–magnetic commutator.** If `‖h_E(e)‖ ≤ ε` for every link and every magnetic
term has norm at most `β`, then `‖[H_E, H_B]‖ ≤ 2 ε β ∑_e #{p : e ∈ p}`. On the cubic lattice in
`d` dimensions with both orientations of every plaquette the counts are at most `4(d - 1)`, and
with `ε = λ_E max_j |f(j)|`, `β = λ_B d_U` this is the bound
`8(d - 1) λ_B λ_E max_j |f(j)| d_U 𝒩_links` of arXiv:1804.02082, Appendix `App:error`,
lines 1146–1151. -/
theorem norm_lie_electric_magnetic_le {ε β : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β) :
    ‖⁅S.electric K.electric, ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2⁆‖ ≤
      2 * ε * β * ∑ e, ((Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) := by
  refine (ProductFormula.norm_lie_sum_le _ _ (fun e p ↦ e ∈ (K.plaquette p).2.links)
    _ _ fun e _ p _ h ↦ K.commute_electric_magnetic h).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ (Finset.sum_le_card_nsmul _ _ _ fun p _ ↦
    ProductFormula.norm_lie_le_of_le (hE e) (hB p)).trans_eq ?_
  rw [nsmul_eq_mul, mul_comm]

end Normed

section Trotter

variable {G : Type*} [Group G] {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  [Fintype E] [Fintype P] {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜]
  {S : GaugeSystem Λ D AL AM 𝒜} (K : S.KogutSusskind P H)

/-- **The first-order Trotter error of `H_KS = H_E + H_B`.** In a complete normed algebra in which
the exponentials `e^{-iuH_E}` and `e^{-iuH_B}` are contractions (self-adjoint `H_E` and `H_B` in a
C*-algebra, for instance),
`‖e^{-it(H_E + H_B)} - (e^{-i H_E t/N} e^{-i H_B t/N})^N‖ ≤ t²/N ε β c 𝒩_links`. With
`ε = λ_E max_j |f(j)|`, `β = λ_B d_U` and `c = 4(d - 1)` this is the electric–magnetic term
`t² d_U 𝒩_links/N · 4(d - 1) λ_B λ_E max_j |f(j)|` of `firstordertrott` in arXiv:1804.02082 (lines
567–573). -/
theorem norm_exp_sub_trotter_electric_magnetic_le
    (hHE : ∀ u : ℝ, ‖exp ((-Complex.I * u) • S.electric K.electric)‖ ≤ 1)
    (hHB : ∀ u : ℝ, ‖exp ((-Complex.I * u) •
      ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)‖ ≤ 1)
    {ε β : ℝ} (hβ : 0 ≤ β) (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β) {c : ℕ}
    (hc : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card ≤ c) (t : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (S.electric K.electric +
          ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)) -
        (exp ((-Complex.I * (t / N : ℝ)) • S.electric K.electric) *
          exp ((-Complex.I * (t / N : ℝ)) •
            ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)) ^ N‖ ≤
      t ^ 2 / N * (ε * β * c * Fintype.card E) := by
  have h := ProductFormula.norm_exp_sub_trotter_le
    ![S.electric K.electric, ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2]
    (fun j ↦ by fin_cases j; exacts [hHE, hHB]) t hN
  simp only [ProductFormula.trotter, Fin.sum_univ_two, Finset.sum_filter, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.succ_zero_eq_one, Fin.isValue, lt_self_iff_false, Fin.zero_lt_one,
    ite_true, ite_false, Fin.not_lt_zero, add_zero, zero_add, ← Ring.lie_def] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (K.norm_lie_electric_magnetic_le hE hB)
    (by positivity)).trans ?_)
  rcases isEmpty_or_nonempty E with hE' | ⟨⟨e⟩⟩
  · simp
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hE e)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc _ ≤ t ^ 2 / (2 * N) * (2 * ε * β * ∑ _e : E, (c : ℝ)) := by
        gcongr with e
        exact hc e
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

end Trotter

end KogutSusskind

end GaugeSystem

end LGT
