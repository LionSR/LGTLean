/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterSharp
import LGTLean.Reduction.Digital.Hermitian

/-!
# Sharp constants of the nested commutators of the second-order Trotter error

`TrotterNested` bounds the second-order Trotter error of the fermionic Kogut–Susskind
Hamiltonian by `|t|³/(12N²)` times a weighted count of overlapping triples of local terms, each
triple weighted by `4 w_a w_b w_c`. This file replaces the weights of the triples containing
gauge–matter and mass terms by the constants of the appendix of arXiv:1804.02082
(lines 1157–1171), for bonds whose link variable is a unitary matrix of commuting operators:

* **Unitary bonds** (`LGT.GaugeSystem.UnitaryBond`): a gauge–matter term
  `t ψ†_x W ψ_y + t̄ ψ†_y W† ψ_x` with `x ≠ y` and `W` unitary with entries in a coefficient
  algebra (`IsCoefficientAlgebra`). Its norm is at most `|t| d_U`, with `d_U` the number of
  colour components, and the commutator of two bonds meeting at a vertex at most `|t||t'| d_U`
  (line 1120).
* **Three bonds** (line 1171). Of three bonds pairwise meeting with a common vertex, the nested
  commutator `[[h_l, h_{l'}], h_{l''}]` is a single tunnelling term along a path of two or three
  bonds and its adjoint, of norm at most `λ_{GM}³ d_U`. Three bonds forming a triangle would give
  a different term; on a lattice with no triangles, such as a bipartite one, every pairwise
  meeting triple has a common vertex (`UnitaryBond.inter_nonempty_of_coloring`).
* **A mass and two bonds** (line 1163). Since `[N_v, ψ†_x W ψ_y] = (δ_{vx} - δ_{vy}) ψ†_x W ψ_y`,
  the commutator `[M_v, h_l]` is the current of the bond with coupling `μ_v (δ_{vx} - δ_{vy}) t`,
  and `[[M_v, h_l], h_{l'}]` has norm at most `M λ_{GM}² d_U`, or `2 M λ_{GM}² d_U` for `l = l'`.
* **Two masses and a bond** (line 1164): `‖[[M_v, h_l], M_w]‖ ≤ M² λ_{GM} d_U`.
* **An electric term, a bond and a mass**: `[[E_e, h_l], M_v] = [E_e, [h_l, M_v]]` since electric
  and mass terms commute, of norm at most `2 ε M λ_{GM} d_U`. The source omits this triple.
* The other triples keep `4 w_a w_b w_c` with `w = β, ε, λ_{GM} d_U` on the magnetic, electric
  and bond terms; with `η = λ_{GM} d_U` these are the constants of lines 1157–1162.

The assembled bound `KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_sharpNested` takes
the weights `KogutSusskind.sharpNestedWeight`, and its first-order companion
`KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond` discharges the hypotheses
`κ = 2 M λ_{GM} d_U` and `ζ = λ_{GM}² d_U` of `TrotterSharp` (lines 1120, 1136 and 1143). In
both the only norm hypotheses are `‖E_e‖ ≤ ε`, `‖B_p‖ ≤ β`, `|μ_v| ≤ M` and `|t_l| ≤ λ_{GM}`.
For the group-element basis of a finite group (`Digital`) the link variables are unitary
matrices of diagonal operators (`Digital.linkDiagonalAlgebra`), a coefficient algebra, and
every gauge–matter term of the Kogut–Susskind Hamiltonian is a unitary bond
(`Digital.gaugeMatterTerm_eq_unitaryBondTerm`).

**Local fix (number of components, omitted triples):** the source's `d_U` is the number
`card n` of colour components at a vertex. The bounds on three bonds and on a mass and two bonds
assume that distinct bonds have distinct end points and that pairwise meeting bonds share a
vertex (`hsimple`, `htri`), both true on the hypercubic lattice of the source, on which the
bound of line 1171 is computed. The triples `[[H_E, H_{GM}], H_M]` and
`[[H_B, H_E], H_{GM}]`, which the source omits, are included. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

The bounds on commutators in a normed ring and in a C*-algebra
(`ProductFormula.norm_lie_lie_sum_le_sum_norm`, `ProductFormula.norm_lie_lie_le_of_le`,
`LGT.ring_lie_self` and its companions, `LGT.norm_star_mul_self_sub_star_mul_self_le_one`)
mention no gauge theory and move to QICLean with the product formulas of `Trotter.lean`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: `secondordertrott`
(lines 579–586) and Appendix `App:error` (lines 1099–1182).

## Main definitions

* `ProductFormula.nestedCommutatorSum` — the weighted count of overlapping triples of local
  terms, summed over the parts of a splitting.
* `LGT.GaugeSystem.UnitaryBond` — a bond with a unitary matrix of coefficients;
  `LGT.GaugeSystem.unitaryBondTerm`, `LGT.GaugeSystem.unitaryBondCurrent` — its hopping term
  and current.
* `LGT.GaugeSystem.KogutSusskind.sharpNestedWeight` — the weights of the triples.
* `LGT.Digital.linkDiagonalAlgebra`, `LGT.Digital.linkBond` — the coefficient algebra of the
  group-element basis and its unitary bonds.

## Main results

* `ProductFormula.norm_exp_sub_symmetricTrotter_le_nestedCommutatorSum` — the second-order
  error by local nested commutators with arbitrary weights.
* `LGT.GaugeSystem.norm_lie_unitaryBondTerm_le`,
  `LGT.GaugeSystem.norm_lie_lie_unitaryBondTerm_le` — `λ² d_U` and `λ³ d_U`.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond` — the
  first-order error with the constants of lines 1120, 1136 and 1143.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_nestedCommutatorSum`
  — the second-order error from any local bounds on the nested commutators.
* `LGT.GaugeSystem.KogutSusskind.norm_lie_lie_splitTerm_le_sharpNestedWeight` — the local bounds
  of lines 1157–1171.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_sharpNested` — the
  second-order error with the constants of lines 1157–1171.
* `LGT.Digital.isCoefficientAlgebra_linkDiagonalAlgebra`,
  `LGT.Digital.gaugeMatterTerm_eq_unitaryBondTerm` — the group-element basis supplies unitary
  bonds.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace ProductFormula

section Exact

variable {R : Type*} [NormedRing R] {T : Type*}

/-- **The nested commutator of three sums of local terms by the nested commutators of the
terms**: if `f a` and `f b` commute unless `r a b`, and `[[f a, f b], f c]` vanishes for
`r a b` unless `s a b c`, then
`‖[[∑_A f, ∑_B f], ∑_C f]‖ ≤ ∑_{a ∈ A} ∑_{b ∈ B, r a b} ∑_{c ∈ C, s a b c} ‖[[f a, f b], f c]‖`.
Unlike `ProductFormula.norm_lie_lie_sum_le`, the local nested commutators enter exactly, so that
the sharp bounds of arXiv:1804.02082, lines 1157–1171, can be used. -/
theorem norm_lie_lie_sum_le_sum_norm (f : T → R) (r : T → T → Prop) [DecidableRel r]
    (s : T → T → T → Prop) [∀ a b c, Decidable (s a b c)]
    (hc : ∀ a b, ¬r a b → Commute (f a) (f b))
    (hs : ∀ a b c, r a b → ¬s a b c → ⁅⁅f a, f b⁆, f c⁆ = 0) (A B C : Finset T) :
    ‖⁅⁅∑ a ∈ A, f a, ∑ b ∈ B, f b⁆, ∑ c ∈ C, f c⁆‖ ≤
      ∑ a ∈ A, ∑ b ∈ B with r a b, ∑ c ∈ C with s a b c, ‖⁅⁅f a, f b⁆, f c⁆‖ := by
  have term : ∀ a b, ⁅⁅f a, f b⁆, ∑ c ∈ C, f c⁆ =
      if r a b then ∑ c ∈ C with s a b c, ⁅⁅f a, f b⁆, f c⁆ else 0 := fun a b ↦ by
    split_ifs with h
    · rw [lie_finset_sum]
      exact (Finset.sum_filter_of_ne fun c _ hc' ↦ not_not.mp fun h' ↦ hc' (hs a b c h h')).symm
    · rw [(hc a b h).lie_eq, Ring.lie_def, zero_mul, mul_zero, sub_zero]
  have e : ⁅⁅∑ a ∈ A, f a, ∑ b ∈ B, f b⁆, ∑ c ∈ C, f c⁆ =
      ∑ a ∈ A, ∑ b ∈ B with r a b, ∑ c ∈ C with s a b c, ⁅⁅f a, f b⁆, f c⁆ := by
    rw [finset_sum_lie, finset_sum_lie]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [lie_finset_sum (f a) B f, finset_sum_lie B (fun b ↦ ⁅f a, f b⁆), Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ ↦ term a b
  rw [e]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ ↦ norm_sum_le _ _))

/-- `‖[x, y]‖ ≤ 2 a b` for `‖x‖ ≤ a` and `‖y‖ ≤ b`. -/
theorem norm_lie_le_of_le {x y : R} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖⁅x, y⁆‖ ≤ 2 * a * b := by
  rw [Ring.lie_def]
  refine (norm_mul_sub_mul_le x y).trans ?_
  have := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg x).trans hx)
  linarith

/-- `‖[[x, y], z]‖ ≤ 4 a b c` for `‖x‖ ≤ a`, `‖y‖ ≤ b` and `‖z‖ ≤ c`. -/
theorem norm_lie_lie_le_of_le {x y z : R} {a b c : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b)
    (hz : ‖z‖ ≤ c) : ‖⁅⁅x, y⁆, z⁆‖ ≤ 4 * a * b * c := by
  refine (norm_lie_le_of_le (norm_lie_le_of_le hx hy) hz).trans_eq ?_
  ring

end Exact

section Count

variable {T : Type*} [Fintype T] {p : ℕ}

/-- **The weighted count of the nested commutators of the second-order formula, with weights on
triples.** For terms grouped into the parts `k` by `grp`, a relation `r` (the pairs of terms that
need not commute), a relation `s` (the triples whose nested commutator need not vanish) and
weights `ν a b c` bounding `‖[[f a, f b], f c]‖`, the sum over the parts `k` of
`∑_{a ∈ k} ∑_{b > k, r a b} (∑_{c > k, s a b c} ν a b c + ½ ∑_{c ∈ k, s a b c} ν a b c)`. With
`s a b c = r a c ∨ r b c` and `ν a b c = 4 w_a w_b w_c` it is
`ProductFormula.nestedOverlapSum`; sharper weights give the constants of arXiv:1804.02082,
lines 1157–1182. -/
noncomputable def nestedCommutatorSum (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r]
    (s : T → T → T → Prop) [∀ a b c, Decidable (s a b c)] (ν : T → T → T → ℝ) : ℝ :=
  ∑ k, (∑ a with grp a = k, ∑ b with k < grp b ∧ r a b, ∑ c with k < grp c ∧ s a b c, ν a b c +
    (∑ a with grp a = k, ∑ b with k < grp b ∧ r a b, ∑ c with grp c = k ∧ s a b c, ν a b c) / 2)

end Count

section Local

variable {n : Type*} [Fintype n] [DecidableEq n] {T : Type*} [Fintype T] {p : ℕ}

/-- **The second-order Trotter error of a sum of local terms, by local nested commutators.** Let
the terms `f a` be grouped into Hermitian parts `H_k = ∑_{grp a = k} f a`, let `f a` and `f b`
commute unless `r a b`, and let `[[f a, f b], f c]` vanish for `r a b` unless `s a b c`. If
`‖[[f a, f b], f c]‖ ≤ ν a b c` whenever `a` lies in an earlier part than `b` and not in a later
part than `c`, the symmetric product formula satisfies
`‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) nestedCommutatorSum`. This is `Secondorder` of
arXiv:1804.02082 (lines 543–555), with every nested commutator replaced by the sum of the local
ones. -/
theorem norm_exp_sub_symmetricTrotter_le_nestedCommutatorSum (f : T → Matrix n n ℂ)
    (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r] (s : T → T → T → Prop)
    [∀ a b c, Decidable (s a b c)] (hc : ∀ a b, ¬r a b → Commute (f a) (f b))
    (hs : ∀ a b c, r a b → ¬s a b c → ⁅⁅f a, f b⁆, f c⁆ = 0)
    (hH : ∀ k, (∑ a with grp a = k, f a).IsHermitian) {ν : T → T → T → ℝ}
    (hν : ∀ a b c, grp a < grp b → grp a ≤ grp c → r a b → s a b c →
      ‖⁅⁅f a, f b⁆, f c⁆‖ ≤ ν a b c) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • ∑ a, f a) -
        ((List.ofFn fun k ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ a with grp a = k, f a)).prod *
          (List.ofFn fun k ↦
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ a with grp a = k, f a)).reverse.prod) ^ N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * nestedCommutatorSum grp r s ν := by
  have h := norm_exp_sub_symmetricTrotter_le (fun k ↦ ∑ a with grp a = k, f a) hH t hN
  have hsum : ∑ k, ∑ a with grp a = k, f a = ∑ a, f a := Finset.sum_fiberwise _ _ _
  have hR : ∀ k, ∑ j with k < j, ∑ a with grp a = j, f a = ∑ a with k < grp a, f a := by
    intro k
    rw [Finset.sum_fiberwise_eq_sum_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [hsum, hR] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold nestedCommutatorSum
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 := norm_lie_lie_sum_le_sum_norm f r s hc hs (Finset.univ.filter (grp · = k))
    (Finset.univ.filter (k < grp ·)) (Finset.univ.filter (k < grp ·))
  have h2 := norm_lie_lie_sum_le_sum_norm f r s hc hs (Finset.univ.filter (grp · = k))
    (Finset.univ.filter (k < grp ·)) (Finset.univ.filter (grp · = k))
  simp only [Finset.filter_filter, Ring.lie_def] at h1 h2
  have b1 : ∑ a with grp a = k, ∑ b with k < grp b ∧ r a b, ∑ c with k < grp c ∧ s a b c,
      ‖(f a * f b - f b * f a) * f c - f c * (f a * f b - f b * f a)‖ ≤
      ∑ a with grp a = k, ∑ b with k < grp b ∧ r a b, ∑ c with k < grp c ∧ s a b c, ν a b c := by
    refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
      Finset.sum_le_sum fun c hc' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
    have := hν a b c (ha ▸ hb.1) (ha ▸ hc'.1.le) hb.2 hc'.2
    rwa [Ring.lie_def, Ring.lie_def] at this
  have b2 : ∑ a with grp a = k, ∑ b with k < grp b ∧ r a b, ∑ c with grp c = k ∧ s a b c,
      ‖(f a * f b - f b * f a) * f c - f c * (f a * f b - f b * f a)‖ ≤
      ∑ a with grp a = k, ∑ b with k < grp b ∧ r a b, ∑ c with grp c = k ∧ s a b c, ν a b c := by
    refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
      Finset.sum_le_sum fun c hc' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
    have := hν a b c (ha ▸ hb.1) (ha ▸ hc'.1.ge) hb.2 hc'.2
    rwa [Ring.lie_def, Ring.lie_def] at this
  linarith

end Local

end ProductFormula

namespace LGT

/-! ### Ring commutators -/

section RingLie

variable {R : Type*} [Ring R]

/-- `[a, a] = 0` in a ring. -/
theorem ring_lie_self (a : R) : ⁅a, a⁆ = 0 := by
  rw [Ring.lie_def, sub_self]

/-- `[b, a] = -[a, b]` in a ring. -/
theorem ring_lie_comm (a b : R) : ⁅b, a⁆ = -⁅a, b⁆ := by
  rw [Ring.lie_def, Ring.lie_def, neg_sub]

/-- `[-a, b] = -[a, b]` in a ring. -/
theorem ring_neg_lie (a b : R) : ⁅-a, b⁆ = -⁅a, b⁆ := by
  rw [Ring.lie_def, Ring.lie_def, neg_mul, mul_neg, sub_neg_eq_add, neg_sub, sub_eq_add_neg,
    add_comm]

/-- `[0, b] = 0` in a ring. -/
theorem ring_zero_lie (b : R) : ⁅(0 : R), b⁆ = 0 := by
  rw [Ring.lie_def, zero_mul, mul_zero, sub_zero]

/-- The Jacobi identity `[[a, b], c] = [a, [b, c]]` when `a` and `c` commute. -/
theorem ring_lie_lie_of_commute {a b c : R} (h : Commute a c) : ⁅⁅a, b⁆, c⁆ = ⁅a, ⁅b, c⁆⁆ := by
  rw [← sub_eq_zero]
  calc ⁅⁅a, b⁆, c⁆ - ⁅a, ⁅b, c⁆⁆ = b * (c * a - a * c) + (a * c - c * a) * b := by
        simp only [Ring.lie_def]; noncomm_ring
    _ = 0 := by rw [h.eq, sub_self, mul_zero, zero_mul, add_zero]

/-- `[[a, b], c] = 0` when `c` commutes with `a` and with `b`. -/
theorem ring_lie_lie_eq_zero_of_commute {a b c : R} (ha : Commute a c) (hb : Commute b c) :
    ⁅⁅a, b⁆, c⁆ = 0 := by
  rw [Ring.lie_def a b, ← commute_iff_lie_eq]
  exact (ha.mul_left hb).sub_left (hb.mul_left ha)

/-- `[k • a, b] = k • [a, b]` in an algebra. -/
theorem ring_smul_lie {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R] (k : 𝕜) (a b : R) :
    ⁅k • a, b⁆ = k • ⁅a, b⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- `[a, k • b] = k • [a, b]` in an algebra. -/
theorem ring_lie_smul {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R] (k : 𝕜) (a b : R) :
    ⁅a, k • b⁆ = k • ⁅a, b⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

end RingLie

/-! ### The difference of two occupation numbers -/

section CStar

variable {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]

/-- **The difference of the occupation numbers of two fermion modes has norm at most one**: if
`f` and `g` are annihilation operators of two modes satisfying the canonical anticommutation
relations in a C*-algebra, then `‖f† f - g† g‖ ≤ 1`, its square `n_f + n_g - 2 n_f n_g` being a
projection. This is the commutator `[φ† χ, χ† φ] = n_φ - n_χ` of a tunnelling term with its
adjoint, behind the factor `d_U` of `[[H_M, H_{GM}], H_{GM}]` in arXiv:1804.02082, line 1163. -/
theorem norm_star_mul_self_sub_star_mul_self_le_one {f g : 𝒜} (hff : f * f = 0)
    (hgg : g * g = 0) (hf : f * star f + star f * f = 1) (hg : g * star g + star g * g = 1)
    (hfg : f * g + g * f = 0) (hfg' : f * star g + star g * f = 0) :
    ‖star f * f - star g * g‖ ≤ 1 := by
  have r₁ : f * star f = 1 - star f * f := eq_sub_of_add_eq hf
  have r₂ : g * star g = 1 - star g * g := eq_sub_of_add_eq hg
  have r₃ : f * star g = -(star g * f) := by rw [eq_neg_iff_add_eq_zero]; exact hfg'
  have hs : g * star f + star f * g = 0 := by
    have := congrArg star hfg'
    simpa only [star_add, star_mul, star_star, star_zero] using this
  have r₄' : star f * g = -(g * star f) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs
  have r₅ : f * g = -(g * f) := by rw [eq_neg_iff_add_eq_zero]; exact hfg
  have hss : star g * star f + star f * star g = 0 := by
    have := congrArg star hfg
    simpa only [star_add, star_mul, star_zero] using this
  have r₆ : star f * star g = -(star g * star f) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hss
  have cf₁ : star f * f * g = g * (star f * f) := by
    calc star f * f * g = -(star f * (g * f)) := by rw [mul_assoc, r₅]; noncomm_ring
      _ = g * (star f * f) := by rw [← mul_assoc, r₄']; noncomm_ring
  have cf₂ : star f * f * star g = star g * (star f * f) := by
    calc star f * f * star g = -(star f * (star g * f)) := by rw [mul_assoc, r₃]; noncomm_ring
      _ = star g * (star f * f) := by rw [← mul_assoc, r₆]; noncomm_ring
  have hpq : Commute (star f * f) (star g * g) := by
    unfold Commute SemiconjBy
    calc star f * f * (star g * g) = star f * f * star g * g := by noncomm_ring
      _ = star g * (star f * f * g) := by rw [cf₂]; noncomm_ring
      _ = star g * g * (star f * f) := by rw [cf₁]; noncomm_ring
  have hp : IsIdempotentElem (star f * f) := by
    unfold IsIdempotentElem
    calc star f * f * (star f * f) = star f * (f * star f) * f := by noncomm_ring
      _ = star f * f - star f * star f * (f * f) := by rw [r₁]; noncomm_ring
      _ = star f * f := by rw [hff, mul_zero, sub_zero]
  have hq : IsIdempotentElem (star g * g) := by
    unfold IsIdempotentElem
    calc star g * g * (star g * g) = star g * (g * star g) * g := by noncomm_ring
      _ = star g * g - star g * star g * (g * g) := by rw [r₂]; noncomm_ring
      _ = star g * g := by rw [hgg, mul_zero, sub_zero]
  set p := star f * f
  set q := star g * g
  have hQ : IsStarProjection (p + q - p * q - q * p) := by
    refine ⟨isIdempotentElem_add_sub_mul_sub_mul hp hq hpq, ?_⟩
    simp only [p, q, IsSelfAdjoint, star_sub, star_add, star_mul, star_star]
    abel
  have hsq : star (p - q) * (p - q) = p + q - p * q - q * p := by
    have hps : star p = p := by simp only [p, star_mul, star_star]
    have hqs : star q = q := by simp only [q, star_mul, star_star]
    rw [star_sub, hps, hqs]
    calc (p - q) * (p - q) = p * p + q * q - p * q - q * p := by noncomm_ring
      _ = _ := by rw [hp.eq, hq.eq]
  have h := hQ.norm_le
  rw [← hsq, CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg (p - q)]

end CStar

namespace GaugeSystem

/-! ### Commutators of dressed bonds -/

section Bonds

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  {τ : ∀ v, AM v} [LinearOrder V] [Fintype V] {A : Subalgebra 𝕜 𝒜}

/-- **Dressed bonds with disjoint end points commute**, for coefficients in an algebra of
coefficients and fermions satisfying the canonical anticommutation relations, whether or not
the bonds share links: the one-body commutator `lie_dressedHop_dressedHop` vanishes. In
arXiv:1804.02082, lines 1104–1122, only bonds meeting at a vertex contribute. -/
theorem lie_dressedBond_dressedBond_eq_zero (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hA : S.IsCoefficientAlgebra τ A) {W W' X X' : Matrix n n 𝒜}
    (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A) (hX : ∀ a b, X a b ∈ A)
    (hX' : ∀ a b, X' a b ∈ A) {x y a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) (t t' s s' : 𝕜) :
    ⁅S.dressedBond τ t t' x W W' y, S.dressedBond τ s s' a X X' b⁆ = 0 := by
  rw [dressedBond, dressedBond, lie_smul_add_smul, lie_dressedHop_dressedHop hτ hc hA hW hX,
    lie_dressedHop_dressedHop hτ hc hA hW hX', lie_dressedHop_dressedHop hτ hc hA hW' hX,
    lie_dressedHop_dressedHop hτ hc hA hW' hX']
  simp [hxa, hxb, hya, hyb, hxa.symm, hxb.symm, hya.symm, hyb.symm]

/-- The difference of a hop and a scaled reverse hop is a dressed bond. -/
theorem smul_dressedHop_sub_smul_dressedHop (c c' : 𝕜) (y z : V) (M M' : Matrix n n 𝒜) :
    c • S.dressedHop τ y M z - c' • S.dressedHop τ z M' y = S.dressedBond τ c (-c') y M M' z := by
  rw [dressedBond, neg_smul, sub_eq_add_neg]

/-- **The nested commutator of three dressed bonds along a path**: for bonds from `v` to `y`, from
`v` to `z` and from `z` to `w`, with `v, y, z` distinct and `w ∉ {y, z}`,
`[[t A + t' A', s B + s' B'], r C + r' C'] = t' s r ψ†_y W' X Z ψ_w + t s' r' ψ†_w Z' X' W ψ_y`.
The commutator of the first two bonds is a tunnelling term from `y` to `z`
(`lie_dressedBond_dressedBond`), and its commutator with a bond leaving `z` is a tunnelling
term from `y` to `w`: the computation behind `[[H_{GM,i}, H_{GM,j}], H_{GM,l}]` in
arXiv:1804.02082, line 1171. -/
theorem lie_lie_dressedBond (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hA : S.IsCoefficientAlgebra τ A)
    {W W' X X' Z Z' : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A)
    (hX : ∀ a b, X a b ∈ A) (hX' : ∀ a b, X' a b ∈ A) (hZ : ∀ a b, Z a b ∈ A)
    (hZ' : ∀ a b, Z' a b ∈ A) {v y z w : V} (hvy : v ≠ y) (hvz : v ≠ z) (hyz : y ≠ z)
    (hzw : z ≠ w) (hyw : y ≠ w) (t t' s s' r r' : 𝕜) :
    ⁅⁅S.dressedBond τ t t' v W W' y, S.dressedBond τ s s' v X X' z⁆,
        S.dressedBond τ r r' z Z Z' w⁆ =
      S.dressedBond τ (t' * s * r) (t * s' * r') y (W' * X * Z) (Z' * (X' * W)) w := by
  rw [lie_dressedBond_dressedBond hτ hc hA hW hW' hX hX' hvy hvz hyz,
    smul_dressedHop_sub_smul_dressedHop, dressedBond_comm,
    lie_dressedBond_dressedBond hτ hc hA (mul_apply_mem hX' hW) (mul_apply_mem hW' hX) hZ hZ'
      hyz.symm hzw hyw, smul_dressedHop_sub_smul_dressedHop]
  congr 1
  ring

/-- **The nested commutator vanishes away from the path**: if the end points of the third bond
avoid the end points `y, z` of the tunnelling term `[A, B]`, then `[[A, B], C] = 0`. -/
theorem lie_lie_dressedBond_eq_zero (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hA : S.IsCoefficientAlgebra τ A)
    {W W' X X' Z Z' : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A)
    (hX : ∀ a b, X a b ∈ A) (hX' : ∀ a b, X' a b ∈ A) (hZ : ∀ a b, Z a b ∈ A)
    (hZ' : ∀ a b, Z' a b ∈ A) {v y z a b : V} (hvy : v ≠ y) (hvz : v ≠ z) (hyz : y ≠ z)
    (hya : y ≠ a) (hyb : y ≠ b) (hza : z ≠ a) (hzb : z ≠ b) (t t' s s' r r' : 𝕜) :
    ⁅⁅S.dressedBond τ t t' v W W' y, S.dressedBond τ s s' v X X' z⁆,
        S.dressedBond τ r r' a Z Z' b⁆ = 0 := by
  rw [lie_dressedBond_dressedBond hτ hc hA hW hW' hX hX' hvy hvz hyz,
    smul_dressedHop_sub_smul_dressedHop]
  exact lie_dressedBond_dressedBond_eq_zero hτ hc hA (mul_apply_mem hW' hX)
    (mul_apply_mem hX' hW) hZ hZ' hya hyb hza hzb _ _ _ _

omit [Fintype V] [LinearOrder V] in
/-- The elements of an algebra of coefficients commute with the fermion bilinears
`ψ†_{x a} ψ_{y b}`. -/
theorem IsCoefficientAlgebra.commute_dressedHop [Fintype V] [LinearOrder V]
    (hA : S.IsCoefficientAlgebra τ A) {w : 𝒜} (hw : w ∈ A) {W : Matrix n n 𝒜}
    (hW : ∀ a b, W a b ∈ A) (x y : V) : Commute w (S.dressedHop τ x W y) := by
  rw [S.dressedHop_eq_sum τ fun a b ↦ hA.commute_jwCreation _ (hW a b) x a]
  exact Commute.sum_right _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦
    (hA.commute w hw _ (hW a b)).mul_right
      ((hA.commute_jwCreation w hw x a).mul_right (hA.commute_jwAnnihilation w hw y b))

/-- **The number operator of a vertex is the free tunnelling term from the vertex to itself**,
`N_v = Σ_a ψ†_{v a} ψ_{v a}`: the strings cancel. -/
theorem matterEmb_number_eq_dressedHop (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (v : V) :
    S.matterEmb v (S.matter v).number = S.dressedHop τ v 1 v := by
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hτ v).mul_self
  simp only [dressedHop, Matrix.one_mulVec, dotProduct, jwCreation, jwAnnihilation, creation,
    annihilation, Function.comp_apply, S.jw_same τ hτ2, Matter.number, map_sum]

/-- **The number operator of a vertex and a dressed bond**:
`[N_v, t A + t' A'] = (δ_{vx} - δ_{vy}) (t A - t' A')` for the bond from `x` to `y` with
coefficients in an algebra of coefficients. arXiv:1804.02082, lines 1125–1133. -/
theorem lie_matterEmb_number_dressedBond (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hA : S.IsCoefficientAlgebra τ A) {W W' : Matrix n n 𝒜}
    (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A) (v x y : V) (t t' : 𝕜) :
    ⁅S.matterEmb v (S.matter v).number, S.dressedBond τ t t' x W W' y⁆ =
      ((if v = x then 1 else 0) - (if v = y then 1 else 0) : 𝕜) •
        S.dressedBond τ t (-t') x W W' y := by
  have hN : ∀ {M : Matrix n n 𝒜}, (∀ a b, M a b ∈ A) →
      ∀ a b, Commute (S.matterEmb v (S.matter v).number) (M a b) := fun hM a b ↦ by
    rw [matterEmb_number_eq_dressedHop hτ]
    exact (hA.commute_dressedHop (hM a b) (fun _ _ ↦ by
      rw [Matrix.one_apply]; split_ifs <;> simp) v v).symm
  set N := S.matterEmb v (S.matter v).number
  calc ⁅N, S.dressedBond τ t t' x W W' y⁆ =
      t • (N * S.dressedHop τ x W y - S.dressedHop τ x W y * N) +
        t' • (N * S.dressedHop τ y W' x - S.dressedHop τ y W' x * N) := by
        rw [Ring.lie_def, dressedBond]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
    _ = _ := by
        rw [S.number_mul_dressedHop_sub τ hτ hc v x y (hN hW),
          S.number_mul_dressedHop_sub τ hτ hc v y x (hN hW'), dressedBond]
        rcases eq_or_ne v x with rfl | hx <;> rcases eq_or_ne v y with rfl | hy <;>
          simp [*]

end Bonds

/-! ### Unitary bonds in a C*-algebra -/

section UnitaryBond

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
  {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v} [LinearOrder V]
  {A : StarSubalgebra ℂ 𝒜}

/-- **A unitary bond**: the data of a gauge–matter term `t ψ†_x W ψ_y + t̄ ψ†_y W† ψ_x` with
`x ≠ y` and a unitary matrix `W` of coefficients in a star algebra, the form of the bonds
`λ_{GM} (ψ†_x U ψ_y + h.c.)` of arXiv:1804.02082, lines 395–401 and 1104–1106. -/
structure UnitaryBond (V n : Type*) [Fintype n] [DecidableEq n] (A : StarSubalgebra ℂ 𝒜) where
  /-- The vertex where the hop starts. -/
  src : V
  /-- The vertex where the hop ends. -/
  dst : V
  /-- The coupling `t` of the hop. -/
  coupling : ℂ
  /-- The matrix `W` of the hop. -/
  mat : Matrix n n 𝒜
  /-- The two end points differ. -/
  src_ne_dst : src ≠ dst
  /-- The entries of `W` lie in the coefficient algebra. -/
  mat_mem : ∀ a b, mat a b ∈ A
  /-- `W† W = 1`. -/
  conjTranspose_mul_self : matᴴ * mat = 1
  /-- `W W† = 1`. -/
  mul_conjTranspose_self : mat * matᴴ = 1

namespace UnitaryBond

variable (b : UnitaryBond V n A)

/-- The end points of a unitary bond. -/
def verts : Finset V :=
  {b.src, b.dst}

/-- The same bond read from the other end: `t̄ ψ†_y W† ψ_x + t ψ†_x W ψ_y`. -/
def reverse : UnitaryBond V n A where
  src := b.dst
  dst := b.src
  coupling := star b.coupling
  mat := b.matᴴ
  src_ne_dst := b.src_ne_dst.symm
  mat_mem a c := star_mem (b.mat_mem c a)
  conjTranspose_mul_self := by
    rw [conjTranspose_conjTranspose]; exact b.mul_conjTranspose_self
  mul_conjTranspose_self := by
    rw [conjTranspose_conjTranspose]; exact b.conjTranspose_mul_self

/-- The bond read from the end point `v`, if it is one. -/
def orient (v : V) : UnitaryBond V n A :=
  if b.src = v then b else b.reverse

/-- Reversing a bond keeps its end points. -/
theorem verts_reverse : b.reverse.verts = b.verts :=
  Finset.pair_comm _ _

/-- Orienting a bond keeps its end points. -/
theorem verts_orient (v : V) : (b.orient v).verts = b.verts := by
  unfold orient; split_ifs
  · rfl
  · exact b.verts_reverse

/-- A bond oriented at one of its end points starts there. -/
theorem orient_src {v : V} (hv : v ∈ b.verts) : (b.orient v).src = v := by
  unfold orient; split_ifs with h
  · exact h
  · simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hv
    exact (hv.resolve_left (Ne.symm h)).symm

/-- Orienting a bond keeps the modulus of its coupling. -/
theorem norm_coupling_orient (v : V) : ‖(b.orient v).coupling‖ = ‖b.coupling‖ := by
  unfold orient; split_ifs
  · rfl
  · exact norm_star _

omit [LinearOrder V] in
/-- The entries of `W†` lie in the coefficient algebra. -/
theorem conjTranspose_mem (a c : n) : b.matᴴ a c ∈ A :=
  star_mem (b.mat_mem c a)

/-- The start of a bond is an end point. -/
theorem mem_verts_src : b.src ∈ b.verts := Finset.mem_insert_self _ _

/-- The end of a bond is an end point. -/
theorem mem_verts_dst : b.dst ∈ b.verts := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The end points of a bond starting at `v`. -/
theorem verts_eq_of_src_eq {v : V} (hv : b.src = v) : b.verts = {v, b.dst} := by
  rw [verts, hv]

/-- Two bonds meeting in one end point, read from it. -/
theorem exists_orient {b' : UnitaryBond V n A} (hd : ¬Disjoint b.verts b'.verts)
    (hne : b.verts ≠ b'.verts) : ∃ v, (b.orient v).src = v ∧ (b'.orient v).src = v ∧
      (b.orient v).dst ≠ (b'.orient v).dst := by
  obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hd
  refine ⟨v, b.orient_src hv, b'.orient_src hv', fun h ↦ hne ?_⟩
  rw [← b.verts_orient v, ← b'.verts_orient v, verts_eq_of_src_eq _ (b.orient_src hv),
    verts_eq_of_src_eq _ (b'.orient_src hv'), h]

/-- Two different vertices of a bond are its two end points, in some order. -/
theorem eq_or_eq_of_mem_verts {u w : V} (hu : u ∈ b.verts) (hw : w ∈ b.verts) (huw : u ≠ w) :
    (u = b.src ∧ w = b.dst) ∨ (u = b.dst ∧ w = b.src) := by
  simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hu hw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

/-- **Three bonds of a bipartite graph that meet pairwise share a vertex**: if every bond joins
vertices of different colours `col : V → ZMod 2`, the bonds have no triangle. This is the
geometric input of the constant `λ_{GM}³ d_U` of `[[H_{GM}, H_{GM}], H_{GM}]` in
arXiv:1804.02082, line 1171, where the third bond meets the path of the first two at one end. -/
theorem inter_nonempty_of_coloring {ι : Type*} (col : V → ZMod 2) {bond : ι → UnitaryBond V n A}
    (hcol : ∀ l, col (bond l).src ≠ col (bond l).dst) (l l' l'' : ι)
    (h₁ : ¬Disjoint (bond l).verts (bond l').verts)
    (h₂ : ¬Disjoint (bond l).verts (bond l'').verts)
    (h₃ : ¬Disjoint (bond l').verts (bond l'').verts) :
    ((bond l).verts ∩ (bond l').verts ∩ (bond l'').verts).Nonempty := by
  obtain ⟨u, hu, hu'⟩ := Finset.not_disjoint_iff.mp h₁
  obtain ⟨v, hv, hv''⟩ := Finset.not_disjoint_iff.mp h₂
  obtain ⟨w, hw', hw''⟩ := Finset.not_disjoint_iff.mp h₃
  by_cases huv : u = v
  · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hu, hu'⟩, huv ▸ hv''⟩⟩
  by_cases huw : u = w
  · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hu, hu'⟩, huw ▸ hw''⟩⟩
  by_cases hvw : v = w
  · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hv, hvw ▸ hw'⟩, hv''⟩⟩
  have key : ∀ (c : UnitaryBond V n A) {x y : V}, (col c.src ≠ col c.dst) → x ∈ c.verts →
      y ∈ c.verts → x ≠ y → col x ≠ col y := fun c _ _ hb hx hy hxy ↦ by
    rcases c.eq_or_eq_of_mem_verts hx hy hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb
    · exact Ne.symm hb
  have e₁ := key _ (hcol l) hu hv huv
  have e₂ := key _ (hcol l') hu' hw' huw
  have e₃ := key _ (hcol l'') hv'' hw'' hvw
  exfalso
  revert e₁ e₂ e₃
  generalize col u = a
  generalize col v = b
  generalize col w = c
  revert a b c
  decide

end UnitaryBond

variable [Fintype V] [CStarRing 𝒜]

omit [StarModule ℂ 𝒜] in
/-- **The difference of the number operators of two vertices has norm at most `d_U`**:
`‖ψ†_x · ψ_x - ψ†_y · ψ_y‖ ≤ d_U` for `x ≠ y`, fermions with `ψ_x† = ψ†_x` satisfying the
canonical anticommutation relations in a C*-algebra. -/
theorem norm_dressedHop_one_sub_dressedHop_one_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a) {x y : V}
    (hxy : x ≠ y) :
    ‖S.dressedHop τ x 1 x - S.dressedHop τ y 1 y‖ ≤ Fintype.card n := by
  have e : ∀ z, S.dressedHop τ z 1 z =
      ∑ a, star (S.jwAnnihilation τ z a) * S.jwAnnihilation τ z a := fun z ↦ by
    simp only [dressedHop, Matrix.one_mulVec, dotProduct, hstar]
  rw [e, e, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖star (S.jwAnnihilation τ x a) * S.jwAnnihilation τ x a -
          star (S.jwAnnihilation τ y a) * S.jwAnnihilation τ y a‖ ≤ ∑ _a : n, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ ↦ by
          refine norm_star_mul_self_sub_star_mul_self_le_one
            (eq_zero_of_add_self_eq_zero (S.jwAnnihilation_anticomm hτ hc x x a a))
            (eq_zero_of_add_self_eq_zero (S.jwAnnihilation_anticomm hτ hc y y a a)) ?_ ?_
            (S.jwAnnihilation_anticomm hτ hc x y a a) ?_
          · rw [hstar, S.jwAnnihilation_jwCreation hτ hc]; simp
          · rw [hstar, S.jwAnnihilation_jwCreation hτ hc]; simp
          · rw [hstar, S.jwAnnihilation_jwCreation hτ hc]; simp [hxy]
    _ = Fintype.card n := by simp

/-- **The commutator of an anti-Hermitian and a Hermitian bond meeting at a vertex**: as
`norm_lie_dressedBond_le`, for the first bond `t A - t̄ A†`,
`‖[t A - h.c., s B + h.c.]‖ ≤ |t| |s| d_U`. The commutator of the mass term with a bond is such
a bond (`lie_matterEmb_number_dressedBond`), and this is the constant of
`[[H_M, H_{GM}], H_{GM}]` for each pair of meeting bonds, arXiv:1804.02082, line 1163. -/
theorem norm_lie_dressedBond_neg_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {W X : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A)
    (hX : ∀ a b, X a b ∈ A) (hWu : W * Wᴴ = 1) (hXu : Xᴴ * X = 1) {v y z : V} (hvy : v ≠ y)
    (hvz : v ≠ z) (hyz : y ≠ z) (t s : ℂ) :
    ‖⁅S.dressedBond τ t (-star t) v W Wᴴ y, S.dressedBond τ s (star s) v X Xᴴ z⁆‖ ≤
      ‖t‖ * ‖s‖ * Fintype.card n := by
  have hWs : ∀ a b, Wᴴ a b ∈ A := fun a b ↦ star_mem (hW b a)
  have hXs : ∀ a b, Xᴴ a b ∈ A := fun a b ↦ star_mem (hX b a)
  rw [lie_dressedBond_dressedBond hτ hc hA hW hWs hX hXs hvy hvz hyz]
  have hM : ∀ a b, (Wᴴ * X) a b ∈ A := fun a b ↦ mul_apply_mem (A := A.toSubalgebra) hWs hX a b
  have hMu : (Wᴴ * X)ᴴ * (Wᴴ * X) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc W,
      hWu, Matrix.one_mul, hXu]
  have hs : star ((-star t * s) • S.dressedHop τ y (Wᴴ * X) z) =
      -((t * star s) • S.dressedHop τ z (Xᴴ * W) y) := by
    rw [star_smul, star_dressedHop hstar hA hM, conjTranspose_mul, conjTranspose_conjTranspose,
      star_mul', star_neg, star_star, neg_mul, neg_smul]
  have h := (norm_smul_dressedHop_sub_star_le hτ hc hstar hA hM hMu hyz (-star t * s)).2
  rw [hs, ← sub_eq_add_neg, norm_mul, norm_neg, norm_star] at h
  exact h

/-- **The nested commutator of three Hermitian bonds along a path has norm at most
`|t| |s| |r| d_U`**: for bonds from `v` to `y`, from `v` to `z` and from `z` to `w`, with
`v, y, z` distinct, `w ∉ {y, z}` and unitary link matrices, `[[h, h'], h'']` is the Hermitian
tunnelling term `t̄ s r ψ†_y W† X Z ψ_w + h.c.` (`lie_lie_dressedBond`), and `W† X Z` is unitary.
This is the constant of `[[H_{GM,i}, H_{GM,j}], H_{GM,l}]` for each triple of bonds,
arXiv:1804.02082, line 1171, against the `4 λ³ d_U³` of the naive bound. -/
theorem norm_lie_lie_dressedBond_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {W X Z : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A)
    (hX : ∀ a b, X a b ∈ A) (hZ : ∀ a b, Z a b ∈ A) (hWu : W * Wᴴ = 1) (hXu : Xᴴ * X = 1)
    (hZu : Zᴴ * Z = 1) {v y z w : V} (hvy : v ≠ y) (hvz : v ≠ z) (hyz : y ≠ z) (hzw : z ≠ w)
    (hyw : y ≠ w) (t s r : ℂ) :
    ‖⁅⁅S.dressedBond τ t (star t) v W Wᴴ y, S.dressedBond τ s (star s) v X Xᴴ z⁆,
        S.dressedBond τ r (star r) z Z Zᴴ w⁆‖ ≤ ‖t‖ * ‖s‖ * ‖r‖ * Fintype.card n := by
  have hWs : ∀ a b, Wᴴ a b ∈ A := fun a b ↦ star_mem (hW b a)
  have hXs : ∀ a b, Xᴴ a b ∈ A := fun a b ↦ star_mem (hX b a)
  have hZs : ∀ a b, Zᴴ a b ∈ A := fun a b ↦ star_mem (hZ b a)
  rw [lie_lie_dressedBond hτ hc hA hW hWs hX hXs hZ hZs hvy hvz hyz hzw hyw]
  have hM : ∀ a b, (Wᴴ * X * Z) a b ∈ A := fun a b ↦
    mul_apply_mem (A := A.toSubalgebra) (mul_apply_mem (A := A.toSubalgebra) hWs hX) hZ a b
  have hMs : (Wᴴ * X * Z)ᴴ = Zᴴ * (Xᴴ * W) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have hMu : (Wᴴ * X * Z)ᴴ * (Wᴴ * X * Z) = 1 := by
    rw [hMs]
    calc Zᴴ * (Xᴴ * W) * (Wᴴ * X * Z) = Zᴴ * (Xᴴ * (W * Wᴴ) * X) * Z := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWu, Matrix.mul_one, hXu, Matrix.mul_one, hZu]
  have hc' : t * star s * star r = star (star t * s * r) := by
    simp only [star_mul', star_star]
  rw [hc', ← hMs]
  refine ((norm_dressedBond_le hτ hc hstar hA hM hMu hyw _).1).trans_eq ?_
  rw [norm_mul, norm_mul, norm_star]


variable (S τ) in
/-- **The Hermitian term of a unitary bond**, `t ψ†_x W ψ_y + t̄ ψ†_y W† ψ_x`. -/
def unitaryBondTerm (b : UnitaryBond V n A) : 𝒜 :=
  S.dressedBond τ b.coupling (star b.coupling) b.src b.mat b.matᴴ b.dst

variable (S τ) in
/-- **The current of a unitary bond**, `t ψ†_x W ψ_y - t̄ ψ†_y W† ψ_x`: the commutator of the
number operator at `x` with the bond (`lie_matterEmb_number_unitaryBondTerm`). -/
def unitaryBondCurrent (b : UnitaryBond V n A) : 𝒜 :=
  S.dressedBond τ b.coupling (-star b.coupling) b.src b.mat b.matᴴ b.dst

omit [CStarRing 𝒜] in
/-- Reading a bond from the other end does not change its term. -/
theorem unitaryBondTerm_reverse (b : UnitaryBond V n A) :
    S.unitaryBondTerm τ b.reverse = S.unitaryBondTerm τ b := by
  simp only [unitaryBondTerm, UnitaryBond.reverse, star_star, conjTranspose_conjTranspose]
  exact dressedBond_comm (S := S) (τ := τ) _ _ _ _ _ _

omit [CStarRing 𝒜] in
/-- Reading a bond from the other end changes the sign of its current. -/
theorem unitaryBondCurrent_reverse (b : UnitaryBond V n A) :
    S.unitaryBondCurrent τ b.reverse = -S.unitaryBondCurrent τ b := by
  simp only [unitaryBondCurrent, UnitaryBond.reverse, star_star, conjTranspose_conjTranspose,
    dressedBond, neg_smul, neg_add_rev, neg_neg]

omit [CStarRing 𝒜] in
/-- Orienting a bond does not change its term. -/
theorem unitaryBondTerm_orient (b : UnitaryBond V n A) (v : V) :
    S.unitaryBondTerm τ (b.orient v) = S.unitaryBondTerm τ b := by
  unfold UnitaryBond.orient; split_ifs
  · rfl
  · exact unitaryBondTerm_reverse b

omit [CStarRing 𝒜] in
/-- Orienting a bond changes its current at most by a sign. -/
theorem unitaryBondCurrent_orient (b : UnitaryBond V n A) (v : V) :
    S.unitaryBondCurrent τ b = S.unitaryBondCurrent τ (b.orient v) ∨
      S.unitaryBondCurrent τ b = -S.unitaryBondCurrent τ (b.orient v) := by
  unfold UnitaryBond.orient; split_ifs
  · exact Or.inl rfl
  · exact Or.inr (by rw [unitaryBondCurrent_reverse, neg_neg])

variable (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
  (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
  (hA : S.IsCoefficientAlgebra τ A.toSubalgebra)
include hτ hc hstar hA

omit hτ hc [CStarRing 𝒜] in
/-- The term of a unitary bond is self-adjoint. -/
theorem isSelfAdjoint_unitaryBondTerm (b : UnitaryBond V n A) :
    IsSelfAdjoint (S.unitaryBondTerm τ b) := by
  rw [IsSelfAdjoint, unitaryBondTerm, dressedBond, star_add, star_smul, star_smul,
    star_dressedHop hstar hA b.mat_mem, star_dressedHop hstar hA b.conjTranspose_mem, star_star,
    conjTranspose_conjTranspose, add_comm]

/-- `‖t ψ†_x W ψ_y + h.c.‖ ≤ |t| d_U` (arXiv:1804.02082, line 1122). -/
theorem norm_unitaryBondTerm_le (b : UnitaryBond V n A) :
    ‖S.unitaryBondTerm τ b‖ ≤ ‖b.coupling‖ * Fintype.card n :=
  (norm_dressedBond_le hτ hc hstar hA b.mat_mem b.conjTranspose_mul_self b.src_ne_dst _).1

/-- `‖t ψ†_x W ψ_y - h.c.‖ ≤ |t| d_U` (arXiv:1804.02082, line 1136). -/
theorem norm_unitaryBondCurrent_le (b : UnitaryBond V n A) :
    ‖S.unitaryBondCurrent τ b‖ ≤ ‖b.coupling‖ * Fintype.card n :=
  (norm_dressedBond_le hτ hc hstar hA b.mat_mem b.conjTranspose_mul_self b.src_ne_dst _).2

omit hstar [CStarRing 𝒜] in
/-- A dressed bond commutes with a unitary bond with which it shares no end point. -/
theorem lie_dressedBond_unitaryBondTerm_eq_zero {b : UnitaryBond V n A} {t t' : ℂ} {x y : V}
    {W W' : Matrix n n 𝒜} (hW : ∀ a c, W a c ∈ A) (hW' : ∀ a c, W' a c ∈ A)
    (hx : x ∉ b.verts) (hy : y ∉ b.verts) :
    ⁅S.dressedBond τ t t' x W W' y, S.unitaryBondTerm τ b⁆ = 0 :=
  lie_dressedBond_dressedBond_eq_zero hτ hc hA hW hW' b.mat_mem
    b.conjTranspose_mem (fun h ↦ hx (by rw [h]; exact b.mem_verts_src))
    (fun h ↦ hx (by rw [h]; exact b.mem_verts_dst)) (fun h ↦ hy (by rw [h]; exact b.mem_verts_src))
    (fun h ↦ hy (by rw [h]; exact b.mem_verts_dst)) _ _ _ _

/-- **The commutator of two unitary bonds with different end points** has norm at most
`|t| |t'| d_U`: they commute unless they meet, and two bonds meeting at one vertex have the
commutator of `norm_lie_dressedBond_le`. The constant `λ_{GM}² d_U` of arXiv:1804.02082,
line 1120. -/
theorem norm_lie_unitaryBondTerm_le {b b' : UnitaryBond V n A} (hne : b.verts ≠ b'.verts) :
    ‖⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆‖ ≤
      ‖b.coupling‖ * ‖b'.coupling‖ * Fintype.card n := by
  by_cases hd : Disjoint b.verts b'.verts
  · rw [unitaryBondTerm, lie_dressedBond_unitaryBondTerm_eq_zero hτ hc hA b.mat_mem
      b.conjTranspose_mem (Finset.disjoint_left.mp hd b.mem_verts_src)
      (Finset.disjoint_left.mp hd b.mem_verts_dst), norm_zero]
    positivity
  obtain ⟨v, hv, hv', hyz⟩ := b.exists_orient hd hne
  rw [← unitaryBondTerm_orient b v, ← unitaryBondTerm_orient b' v, ← b.norm_coupling_orient v,
    ← b'.norm_coupling_orient v]
  set c := b.orient v
  set c' := b'.orient v
  have h₁ := c.src_ne_dst
  have h₂ := c'.src_ne_dst
  rw [hv] at h₁
  rw [hv'] at h₂
  rw [unitaryBondTerm, unitaryBondTerm, hv, hv']
  exact norm_lie_dressedBond_le hτ hc hstar hA c.mat_mem c'.mat_mem c.mul_conjTranspose_self
    c'.conjTranspose_mul_self h₁ h₂ hyz _ _

/-- **The commutator of the current of a bond with the term of a bond with different end points**
has norm at most `|t| |t'| d_U`. -/
theorem norm_lie_unitaryBondCurrent_le {b b' : UnitaryBond V n A} (hne : b.verts ≠ b'.verts) :
    ‖⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b'⁆‖ ≤
      ‖b.coupling‖ * ‖b'.coupling‖ * Fintype.card n := by
  by_cases hd : Disjoint b.verts b'.verts
  · rw [unitaryBondCurrent, lie_dressedBond_unitaryBondTerm_eq_zero hτ hc hA b.mat_mem
      b.conjTranspose_mem (Finset.disjoint_left.mp hd b.mem_verts_src)
      (Finset.disjoint_left.mp hd b.mem_verts_dst), norm_zero]
    positivity
  obtain ⟨v, hv, hv', hyz⟩ := b.exists_orient hd hne
  have hcur : ‖⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b'⁆‖ =
      ‖⁅S.unitaryBondCurrent τ (b.orient v), S.unitaryBondTerm τ b'⁆‖ := by
    rcases unitaryBondCurrent_orient (S := S) (τ := τ) b v with h | h <;> rw [h]
    rw [ring_neg_lie, norm_neg]
  rw [hcur, ← unitaryBondTerm_orient b' v, ← b.norm_coupling_orient v,
    ← b'.norm_coupling_orient v]
  set c := b.orient v
  set c' := b'.orient v
  have h₁ := c.src_ne_dst
  have h₂ := c'.src_ne_dst
  rw [hv] at h₁
  rw [hv'] at h₂
  rw [unitaryBondCurrent, unitaryBondTerm, hv, hv']
  exact norm_lie_dressedBond_neg_le hτ hc hstar hA c.mat_mem c'.mat_mem c.mul_conjTranspose_self
    c'.conjTranspose_mul_self h₁ h₂ hyz _ _

/-- **The commutator of the current of a bond with its term**: `[t A - h.c., t A + h.c.] =
2|t|² (N_x - N_y)`, of norm at most `2 |t|² d_U`. -/
theorem norm_lie_unitaryBondCurrent_self_le (b : UnitaryBond V n A) :
    ‖⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b⁆‖ ≤
      2 * ‖b.coupling‖ ^ 2 * Fintype.card n := by
  set X := S.dressedHop τ b.src b.mat b.dst
  set Y := S.dressedHop τ b.dst b.matᴴ b.src
  have e : ⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b⁆ =
      (2 * b.coupling * star b.coupling) • ⁅X, Y⁆ := by
    rw [unitaryBondCurrent, unitaryBondTerm, dressedBond, dressedBond, lie_smul_add_smul,
      ring_lie_self, ring_lie_self, ring_lie_comm X Y]
    module
  have hXY : ⁅X, Y⁆ = S.dressedHop τ b.src 1 b.src - S.dressedHop τ b.dst 1 b.dst := by
    rw [lie_dressedHop_dressedHop hτ hc hA b.mat_mem b.conjTranspose_mem]
    simp only [ite_true, b.mul_conjTranspose_self, b.conjTranspose_mul_self]
  rw [e, hXY, norm_smul]
  have h := norm_dressedHop_one_sub_dressedHop_one_le hτ hc hstar b.src_ne_dst
  have hn : ‖2 * b.coupling * star b.coupling‖ = 2 * ‖b.coupling‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_two]; ring
  rw [hn]
  have : (0 : ℝ) ≤ 2 * ‖b.coupling‖ ^ 2 := by positivity
  calc 2 * ‖b.coupling‖ ^ 2 * ‖S.dressedHop τ b.src 1 b.src - S.dressedHop τ b.dst 1 b.dst‖
      ≤ 2 * ‖b.coupling‖ ^ 2 * Fintype.card n := mul_le_mul_of_nonneg_left h this

/-- The nested commutator of three bonds along a path, read from their end points. -/
theorem norm_lie_lie_unitaryBondTerm_le_of_path {c c' c'' : UnitaryBond V n A} {v : V}
    (hv : c.src = v) (hv' : c'.src = v) (hyz : c.dst ≠ c'.dst) (hz : c''.src = c'.dst)
    (hw : c''.dst ≠ c.dst) :
    ‖⁅⁅S.unitaryBondTerm τ c, S.unitaryBondTerm τ c'⁆, S.unitaryBondTerm τ c''⁆‖ ≤
      ‖c.coupling‖ * ‖c'.coupling‖ * ‖c''.coupling‖ * Fintype.card n := by
  have h₁ := c.src_ne_dst
  have h₂ := c'.src_ne_dst
  have h₃ := c''.src_ne_dst
  rw [hv] at h₁
  rw [hv'] at h₂
  rw [hz] at h₃
  rw [unitaryBondTerm, unitaryBondTerm, unitaryBondTerm, hv, hv', hz]
  exact norm_lie_lie_dressedBond_le hτ hc hstar hA c.mat_mem c'.mat_mem c''.mat_mem
    c.mul_conjTranspose_self c'.conjTranspose_mul_self c''.conjTranspose_mul_self h₁ h₂ hyz h₃
    hw.symm _ _ _

/-- **The nested commutator of three unitary bonds has norm at most `|t| |t'| |t''| d_U`**, if
the first two have different end points and no three of them form a triangle (three bonds
meeting pairwise share a vertex, as on a bipartite lattice). The commutator of the first two is
a tunnelling term between their free end points, and the third bond meets at most one of these;
the nested commutator is then a single tunnelling term (`norm_lie_lie_dressedBond_le`) or zero.
This is the constant `λ_{GM}³ d_U` of each triple in arXiv:1804.02082, line 1171. -/
theorem norm_lie_lie_unitaryBondTerm_le {b b' b'' : UnitaryBond V n A}
    (hne : b.verts ≠ b'.verts)
    (h3 : ¬Disjoint b.verts b'.verts → ¬Disjoint b.verts b''.verts →
      ¬Disjoint b'.verts b''.verts → (b.verts ∩ b'.verts ∩ b''.verts).Nonempty) :
    ‖⁅⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆, S.unitaryBondTerm τ b''⁆‖ ≤
      ‖b.coupling‖ * ‖b'.coupling‖ * ‖b''.coupling‖ * Fintype.card n := by
  by_cases hd : Disjoint b.verts b'.verts
  · rw [unitaryBondTerm, lie_dressedBond_unitaryBondTerm_eq_zero hτ hc hA b.mat_mem
      b.conjTranspose_mem (Finset.disjoint_left.mp hd b.mem_verts_src)
      (Finset.disjoint_left.mp hd b.mem_verts_dst), ring_zero_lie, norm_zero]
    positivity
  obtain ⟨v, hv, hv', hyz⟩ := b.exists_orient hd hne
  rw [← unitaryBondTerm_orient b v, ← unitaryBondTerm_orient b' v, ← b.norm_coupling_orient v,
    ← b'.norm_coupling_orient v]
  have hbv : b.verts = {v, (b.orient v).dst} := by
    rw [← b.verts_orient v, UnitaryBond.verts_eq_of_src_eq _ hv]
  have hbv' : b'.verts = {v, (b'.orient v).dst} := by
    rw [← b'.verts_orient v, UnitaryBond.verts_eq_of_src_eq _ hv']
  set c := b.orient v
  set c' := b'.orient v
  have h₁ : v ≠ c.dst := hv ▸ c.src_ne_dst
  have h₂ : v ≠ c'.dst := hv' ▸ c'.src_ne_dst
  by_cases hy : c.dst ∈ b''.verts <;> by_cases hz : c'.dst ∈ b''.verts
  · exfalso
    obtain ⟨u, hu⟩ := h3 hd (Finset.not_disjoint_iff.mpr ⟨c.dst, by simp [hbv], hy⟩)
      (Finset.not_disjoint_iff.mpr ⟨c'.dst, by simp [hbv'], hz⟩)
    simp only [Finset.mem_inter, hbv, hbv', Finset.mem_insert, Finset.mem_singleton] at hu
    have huv : u = v := by
      rcases hu.1.1 with h | h
      · exact h
      · rcases hu.1.2 with h' | h'
        · exact h'
        · exact absurd (h.symm.trans h') hyz
    have hv'' : v ∈ b''.verts := huv ▸ hu.2
    simp only [UnitaryBond.verts, Finset.mem_insert, Finset.mem_singleton] at hv'' hy hz
    rcases hv'' with h | h <;> rcases hy with h' | h' <;> rcases hz with h'' | h'' <;>
      simp_all
  · rw [ring_lie_comm (S.unitaryBondTerm τ c'), ring_neg_lie, norm_neg,
      ← unitaryBondTerm_orient b'' c.dst, ← b''.norm_coupling_orient c.dst]
    have hw : (b''.orient c.dst).dst ≠ c'.dst := by
      intro h
      apply hz
      rw [← h, ← b''.verts_orient c.dst]
      exact UnitaryBond.mem_verts_dst _
    refine (norm_lie_lie_unitaryBondTerm_le_of_path hτ hc hstar hA hv' hv hyz.symm
      (b''.orient_src hy) hw).trans_eq ?_
    ring
  · have hw : (b''.orient c'.dst).dst ≠ c.dst := by
      intro h
      apply hy
      rw [← h, ← b''.verts_orient c'.dst]
      exact UnitaryBond.mem_verts_dst _
    rw [← unitaryBondTerm_orient b'' c'.dst, ← b''.norm_coupling_orient c'.dst]
    exact norm_lie_lie_unitaryBondTerm_le_of_path hτ hc hstar hA hv hv' hyz
      (b''.orient_src hz) hw
  · simp only [UnitaryBond.verts, Finset.mem_insert, Finset.mem_singleton, not_or] at hy hz
    rw [unitaryBondTerm, unitaryBondTerm, unitaryBondTerm, hv, hv',
      lie_lie_dressedBond_eq_zero hτ hc hA c.mat_mem c.conjTranspose_mem
        c'.mat_mem c'.conjTranspose_mem b''.mat_mem
        b''.conjTranspose_mem h₁ h₂ hyz hy.1 hy.2
        hz.1 hz.2, norm_zero]
    positivity

omit hstar [CStarRing 𝒜] in
/-- `[N_v, t A + h.c.] = (δ_{vx} - δ_{vy}) (t A - h.c.)` (arXiv:1804.02082, lines 1125–1133). -/
theorem lie_matterEmb_number_unitaryBondTerm (b : UnitaryBond V n A) (v : V) :
    ⁅S.matterEmb v (S.matter v).number, S.unitaryBondTerm τ b⁆ =
      ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0) : ℂ) •
        S.unitaryBondCurrent τ b :=
  lie_matterEmb_number_dressedBond hτ hc hA b.mat_mem b.conjTranspose_mem v _ _
    _ _

omit hstar [CStarRing 𝒜] in
/-- `[N_v, t A - h.c.] = (δ_{vx} - δ_{vy}) (t A + h.c.)`. -/
theorem lie_matterEmb_number_unitaryBondCurrent (b : UnitaryBond V n A) (v : V) :
    ⁅S.matterEmb v (S.matter v).number, S.unitaryBondCurrent τ b⁆ =
      ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0) : ℂ) •
        S.unitaryBondTerm τ b := by
  rw [unitaryBondCurrent, lie_matterEmb_number_dressedBond hτ hc hA b.mat_mem
    b.conjTranspose_mem, neg_neg]
  rfl

end UnitaryBond

/-- The coefficient `δ_{vx} - δ_{vy}` of the commutator of a number operator with a hop has
norm at most one for `x ≠ y`. -/
theorem norm_ite_sub_ite_le_one {V : Type*} [DecidableEq V] {v x y : V} (hxy : x ≠ y) :
    ‖((if v = x then 1 else 0) - (if v = y then 1 else 0) : ℂ)‖ ≤ 1 := by
  rcases eq_or_ne v x with rfl | hx <;> rcases eq_or_ne v y with rfl | hy <;> simp_all

/-! ### The Kogut–Susskind Hamiltonian with unitary bonds -/

namespace KogutSusskind

/-- **The weights of the sharp nested commutators** of arXiv:1804.02082, lines 1157–1171, on the
local terms `P ⊕ E ⊕ V ⊕ L` (plaquettes, links, vertices, bonds) of the splitting, for
couplings at most `λ_{GM}`, masses at most `M` and `d_U` components:
* `[[E_e, h_l], M_v]`: `2 ε M λ_{GM} d_U`;
* `[[M_v, h_l], M_w]`: `M² λ_{GM} d_U` (line 1164);
* `[[M_v, h_l], h_{l'}]`: `M λ_{GM}² d_U`, and `2 M λ_{GM}² d_U` for `l = l'` (line 1163);
* `[[h_l, h_{l'}], h_{l''}]`: `λ_{GM}³ d_U` (line 1171);
* any other triple: `4 w_a w_b w_c`, with `w` equal to `β`, `ε` and `λ_{GM} d_U` on the
  magnetic, electric and bond terms (lines 1157–1162). -/
def sharpNestedWeight {P E V L : Type*} [DecidableEq L] (β ε M lam d : ℝ) :
    P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → ℝ
  | .inr (.inl _), .inr (.inr (.inr _)), .inr (.inr (.inl _)) => 2 * ε * M * lam * d
  | .inr (.inr (.inl _)), .inr (.inr (.inr _)), .inr (.inr (.inl _)) => M ^ 2 * lam * d
  | .inr (.inr (.inl _)), .inr (.inr (.inr l)), .inr (.inr (.inr l')) =>
      (if l = l' then 2 else 1) * M * lam ^ 2 * d
  | .inr (.inr (.inr _)), .inr (.inr (.inr _)), .inr (.inr (.inr _)) => lam ^ 3 * d
  | a, b, c =>
      let w : P ⊕ E ⊕ V ⊕ L → ℝ :=
        Sum.elim (fun _ ↦ β) (Sum.elim (fun _ ↦ ε) (Sum.elim (fun _ ↦ 0) fun _ ↦ lam * d))
      4 * w a * w b * w c

section UnitaryBonds

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {m : Type*} [Fintype m] [DecidableEq m] {S : GaugeSystem Λ D AL AM (Matrix m m ℂ)}
  {P H : Type*} {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
  {L : Type*} {grp : H → L} [DecidableEq L] {A : StarSubalgebra ℂ (Matrix m m ℂ)}

/-- **The mass term of a vertex and a unitary bond**: for `M_v = μ_v N_v`,
`[M_v, h_l] = μ_v (δ_{vx} - δ_{vy}) (t ψ†_x W ψ_y - h.c.)`. arXiv:1804.02082,
lines 1125–1133. -/
theorem lie_mass_unitaryBondTerm (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {μ : V → ℂ}
    (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (b : UnitaryBond V n A) (v : V) :
    ⁅S.matterEmb v (K.mass v), S.unitaryBondTerm τ b⁆ =
      (μ v * ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0))) •
        S.unitaryBondCurrent τ b := by
  rw [hmass, map_smul, ring_smul_lie, lie_matterEmb_number_unitaryBondTerm hτ hc hA, smul_smul]

/-- **The mass term of a vertex and the current of a unitary bond**: for `M_v = μ_v N_v`,
`[M_v, t A - h.c.] = μ_v (δ_{vx} - δ_{vy}) (t A + h.c.)`. -/
theorem lie_mass_unitaryBondCurrent (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {μ : V → ℂ}
    (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (b : UnitaryBond V n A) (v : V) :
    ⁅S.matterEmb v (K.mass v), S.unitaryBondCurrent τ b⁆ =
      (μ v * ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0))) •
        S.unitaryBondTerm τ b := by
  rw [hmass, map_smul, ring_smul_lie, lie_matterEmb_number_unitaryBondCurrent hτ hc hA,
    smul_smul]

omit [Fintype V] in
/-- The coefficient `μ_v (δ_{vx} - δ_{vy})` has norm at most `M` for `|μ_v| ≤ M`. -/
theorem norm_mul_ite_sub_ite_le {μ : V → ℂ} {M : ℝ} (hμ : ∀ v, ‖μ v‖ ≤ M)
    (b : UnitaryBond V n A) (v : V) :
    ‖μ v * ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0) : ℂ)‖ ≤ M := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_ite_sub_ite_le_one b.src_ne_dst)).trans
    (hμ v)

variable [Fintype H]

/-- **The local constant `κ` of the first-order bound, discharged**: if the bond `l` is a
unitary bond with `|t_l| ≤ λ_{GM}` and `|μ_v| ≤ M`, then
`‖Σ_{h ∈ l} (μ_{x_h} - μ_{y_h}) t_h ψ†_{x_h} W_h ψ_{y_h}‖ = ‖[H_M, h_l]‖ ≤ 2 M λ_{GM} d_U`, the
constant of arXiv:1804.02082, line 1136. -/
theorem norm_weightedBondTerm_hopShift_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {l : L} {b : UnitaryBond V n A}
    (hbond : K.bondTerm τ grp l = S.unitaryBondTerm τ b) {μ : V → ℂ}
    (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) {M lam : ℝ} (hμ : ∀ v, ‖μ v‖ ≤ M)
    (hlam : ‖b.coupling‖ ≤ lam) :
    ‖K.weightedBondTerm τ grp (K.hopShift μ) l‖ ≤ 2 * M * lam * Fintype.card n := by
  have e : K.weightedBondTerm τ grp (K.hopShift μ) l =
      (μ b.src - μ b.dst) • S.unitaryBondCurrent τ b := by
    rw [← mul_one (K.hopShift μ), ← mass_mul_weightedBondTerm_sub hτ hc hmass,
      weightedBondTerm_one, ← Ring.lie_def, hbond, ProductFormula.finset_sum_lie]
    simp only [lie_mass_unitaryBondTerm hτ hc hA hmass, ← Finset.sum_smul, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [e, norm_smul]
  have h1 : ‖μ b.src - μ b.dst‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans (by linarith [hμ b.src, hμ b.dst])
  calc _ ≤ 2 * M * (lam * Fintype.card n) :=
        mul_le_mul h1 ((norm_unitaryBondCurrent_le hτ hc hstar hA b).trans
          (mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _))) (norm_nonneg _)
          (by linarith [norm_nonneg (μ b.src), hμ b.src])
    _ = _ := by ring

/-- **The local constant `ζ` of the first-order bound, discharged**: two bonds that are unitary
bonds with couplings at most `λ_{GM}` and are equal or have different end points satisfy
`‖[h_l, h_{l'}]‖ ≤ λ_{GM}² d_U`, the constant of arXiv:1804.02082, line 1120. -/
theorem norm_bondTerm_mul_bondTerm_sub_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) (bond : L → UnitaryBond V n A)
    (hbond : ∀ l, K.bondTerm τ grp l = S.unitaryBondTerm τ (bond l))
    (hsimple : ∀ l l', (bond l).verts = (bond l').verts → l = l') {lam : ℝ}
    (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam) (l l' : L) :
    ‖K.bondTerm τ grp l * K.bondTerm τ grp l' - K.bondTerm τ grp l' * K.bondTerm τ grp l‖ ≤
      lam ^ 2 * Fintype.card n := by
  have hlam0 : 0 ≤ lam := (norm_nonneg _).trans (hlam l)
  by_cases h : l = l'
  · subst h
    rw [sub_self, norm_zero]
    positivity
  rw [← Ring.lie_def, hbond, hbond]
  refine (norm_lie_unitaryBondTerm_le hτ hc hstar hA fun h' ↦ h (hsimple l l' h')).trans ?_
  have := mul_le_mul (hlam l) (hlam l') (norm_nonneg _) hlam0
  calc _ ≤ lam * lam * Fintype.card n := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    _ = _ := by ring

variable [Fintype L] [Fintype E] [Fintype P] [DecidableEq E] {q : ℕ}
  (cls : L → Fin q)

/-- **The first-order Trotter error of the fermionic Kogut–Susskind Hamiltonian with unitary
bonds**: `norm_exp_sub_trotter_fermionic_le_sharp_of_le` with the local constants
`η = λ_{GM} d_U`, `κ = 2 M λ_{GM} d_U` and `ζ = λ_{GM}² d_U` discharged, for bonds that are
unitary bonds with couplings at most `λ_{GM}` and pairwise different end points, and masses
`μ_v N_v` with `|μ_v| ≤ M`: the constants of arXiv:1804.02082, lines 1120, 1136 and 1143, with no
norm hypothesis beyond `‖E_e‖ ≤ ε`, `‖B_p‖ ≤ β`, `|μ_v| ≤ M` and `|t_l| ≤ λ_{GM}`. -/
theorem norm_exp_sub_trotter_fermionic_le_unitaryBond
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) (bond : L → UnitaryBond V n A)
    (hbond : ∀ l, K.bondTerm τ grp l = S.unitaryBondTerm τ (bond l))
    (hsimple : ∀ l l', (bond l).verts = (bond l').verts → l = l')
    {μ : V → ℂ} (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (hU : S.LinkEntriesCommute)
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian) {β ε M lam : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖μ v‖ ≤ M) (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        (exp ((-Complex.I * (t / N : ℝ)) •
            ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) *
          exp ((-Complex.I * (t / N : ℝ)) • S.electric K.electric) *
          exp ((-Complex.I * (t / N : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
          (List.ofFn fun i ↦ exp ((-Complex.I * (t / N : ℝ)) • K.gaugeMatter τ grp cls i)).prod) ^
            N‖ ≤
      t ^ 2 / (2 * N) *
        (2 * ε * β * ∑ e, ((Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) +
          2 * (lam * Fintype.card n) * ε * ∑ l, ((K.bondLinks grp l).card : ℝ) +
          2 * M * lam * Fintype.card n * Fintype.card L +
          lam ^ 2 * Fintype.card n * ∑ i, ∑ j with i < j, ∑ l with cls l = i,
            ((Finset.univ.filter fun l' ↦ cls l' = j ∧
              (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
                ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l'))).card : ℝ)) := by
  have hHG : ∀ i, (K.gaugeMatter τ grp cls i).IsHermitian := fun i ↦ by
    rw [Matrix.isHermitian_iff_isSelfAdjoint, gaugeMatter]
    exact isSelfAdjoint_sum _ fun l _ ↦ by
      rw [hbond]; exact isSelfAdjoint_unitaryBondTerm hstar hA _
  refine norm_exp_sub_trotter_fermionic_le_sharp_of_le cls hτ hc hmass hU hHB hHE hHM hHG hE hB
    (fun l ↦ ?_) (fun l ↦ norm_weightedBondTerm_hopShift_le hτ hc hstar hA (hbond l) hmass hμ
      (hlam l))
    (fun l l' _ ↦ norm_bondTerm_mul_bondTerm_sub_le hτ hc hstar hA bond hbond hsimple hlam l l') t
    hN
  rw [hbond]
  exact (norm_unitaryBondTerm_le hτ hc hstar hA _).trans
    (mul_le_mul_of_nonneg_right (hlam l) (Nat.cast_nonneg _))


/-- **The second-order Trotter error of the fermionic Kogut–Susskind Hamiltonian from local
nested commutators.** For the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}` with commuting link
entries and Hermitian parts, and any weights `ν` bounding `‖[[f_a, f_b], f_c]‖` for the triples
of the second-order formula (`a` in an earlier part than `b` and not in a later part than `c`,
`a` interacting with `b`, and `c` with `a` or `b`), the symmetric product formula satisfies
`‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) nestedCommutatorSum`. This is `Secondorder` of
arXiv:1804.02082 (lines 543–555) for the splitting `Trott` (line 560); the weights of
`sharpNestedWeight` give the constants of lines 1157–1171. -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le_nestedCommutatorSum
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hM : ∀ v, Commute (K.mass v) (τ v))
    (hU : S.LinkEntriesCommute)
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian)
    (hHG : ∀ i, (K.gaugeMatter τ grp cls i).IsHermitian)
    {ν : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → ℝ}
    (hν : ∀ a b c, splitGroup cls a < splitGroup cls b →
      splitGroup cls a ≤ splitGroup cls c → K.TermsInteract grp a b →
        (K.TermsInteract grp a c ∨ K.TermsInteract grp b c) →
          ‖⁅⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆, K.splitTerm τ grp c⁆‖ ≤ ν a b c)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        (exp ((-Complex.I * (t / (2 * N) : ℝ)) •
            ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) *
          exp ((-Complex.I * (t / (2 * N) : ℝ)) • S.electric K.electric) *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
              (List.ofFn fun i ↦
                exp ((-Complex.I * (t / (2 * N) : ℝ)) • K.gaugeMatter τ grp cls i)).prod *
          ((List.ofFn fun i ↦
              exp ((-Complex.I * (t / (2 * N) : ℝ)) • K.gaugeMatter τ grp cls i)).reverse.prod *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
              exp ((-Complex.I * (t / (2 * N) : ℝ)) • S.electric K.electric) *
                exp ((-Complex.I * (t / (2 * N) : ℝ)) •
                  ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2))) ^ N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) *
        ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsInteract grp)
          (fun a b c ↦ K.TermsInteract grp a c ∨ K.TermsInteract grp b c) ν := by
  have hcomm : ∀ a b, ¬K.TermsInteract grp a b →
      Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b) := fun a b h ↦
    K.commute_splitTerm_of_linkEntriesCommute τ grp hτ hM hU h
  have hs : ∀ a b c, K.TermsInteract grp a b →
      ¬(K.TermsInteract grp a c ∨ K.TermsInteract grp b c) →
        ⁅⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆, K.splitTerm τ grp c⁆ = 0 := by
    intro a b c _ h
    rw [not_or] at h
    exact ring_lie_lie_eq_zero_of_commute (hcomm a c h.1) (hcomm b c h.2)
  have hH : ∀ k, (∑ a with splitGroup cls a = k, K.splitTerm τ grp a).IsHermitian := fun k ↦ by
    rw [K.sum_filter_splitGroup τ grp cls k]
    exact Fin.cases hHB (Fin.cases hHE (Fin.cases hHM hHG)) k
  have hsum : ∑ a, K.splitTerm τ grp a = K.fermionicHamiltonian τ := by
    rw [fermionicHamiltonian_eq, ← K.sum_gaugeMatter τ grp cls]
    simp only [Fintype.sum_sum_type, splitTerm, gaugeMatter]
    rw [Finset.sum_fiberwise Finset.univ cls]
    abel
  have key := ProductFormula.norm_exp_sub_symmetricTrotter_le_nestedCommutatorSum
    (K.splitTerm τ grp) (splitGroup cls) (K.TermsInteract grp) _ hcomm hs hH hν t hN
  rw [hsum] at key
  simp only [K.sum_filter_splitGroup τ grp cls, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    List.prod_cons, List.reverse_cons, List.prod_append, List.prod_nil, mul_one] at key
  simpa only [mul_assoc] using key


omit [Fintype L] [Fintype E] [Fintype P] in
/-- **The sharp local nested commutators of the fermionic Kogut–Susskind Hamiltonian**: for
unitary bonds with couplings at most `λ_{GM}`, pairwise different end points and no triangles,
masses `μ_v N_v` with `|μ_v| ≤ M`, `‖E_e‖ ≤ ε` and `‖B_p‖ ≤ β`, every triple of the
second-order formula satisfies `‖[[f_a, f_b], f_c]‖ ≤ sharpNestedWeight β ε M λ_{GM} d_U a b c`:
the constants of arXiv:1804.02082, lines 1157–1171. -/
theorem norm_lie_lie_splitTerm_le_sharpNestedWeight (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) (bond : L → UnitaryBond V n A)
    (hbond : ∀ l, K.bondTerm τ grp l = S.unitaryBondTerm τ (bond l))
    (hsimple : ∀ l l', (bond l).verts = (bond l').verts → l = l')
    (htri : ∀ l l' l'', ¬Disjoint (bond l).verts (bond l').verts →
      ¬Disjoint (bond l).verts (bond l'').verts → ¬Disjoint (bond l').verts (bond l'').verts →
        ((bond l).verts ∩ (bond l').verts ∩ (bond l'').verts).Nonempty)
    {μ : V → ℂ} (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) {β ε M lam : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖μ v‖ ≤ M) (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam) (a b c : P ⊕ E ⊕ V ⊕ L)
    (hab : splitGroup cls a < splitGroup cls b) (hac : splitGroup cls a ≤ splitGroup cls c)
    (hr : K.TermsInteract grp a b) (hs' : K.TermsInteract grp a c ∨ K.TermsInteract grp b c) :
    ‖⁅⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆, K.splitTerm τ grp c⁆‖ ≤
      sharpNestedWeight β ε M lam (Fintype.card n) a b c := by
  set d : ℝ := (Fintype.card n : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hlam0 : ∀ l, 0 ≤ lam := fun l ↦ (norm_nonneg _).trans (hlam l)
  have hM0 : ∀ v : V, 0 ≤ M := fun v ↦ (norm_nonneg _).trans (hμ v)
  have hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ lam * d := fun l ↦ by
    rw [hbond]
    exact (norm_unitaryBondTerm_le hτ hc hstar hA _).trans
      (mul_le_mul_of_nonneg_right (hlam l) hd0)
  have hcur : ∀ l, ‖S.unitaryBondCurrent τ (bond l)‖ ≤ lam * d := fun l ↦
    (norm_unitaryBondCurrent_le hτ hc hstar hA _).trans
      (mul_le_mul_of_nonneg_right (hlam l) hd0)
  have hterm : ∀ l, ‖S.unitaryBondTerm τ (bond l)‖ ≤ lam * d := fun l ↦ hbond l ▸ hη l
  have kEGM : ∀ e l v, ‖⁅⁅S.linkEmb e (K.electric e), K.bondTerm τ grp l⁆,
      S.matterEmb v (K.mass v)⁆‖ ≤ 2 * ε * M * lam * d := by
    intro e l v
    rw [ring_lie_lie_of_commute (S.link_matter_commute e v _ _),
      ring_lie_comm (S.matterEmb v (K.mass v)), hbond,
      lie_mass_unitaryBondTerm hτ hc hA hmass]
    refine (ProductFormula.norm_lie_le_of_le (hE e) (b := M * (lam * d)) ?_).trans_eq (by ring)
    rw [norm_neg, norm_smul]
    exact mul_le_mul (norm_mul_ite_sub_ite_le hμ _ v) (hcur l) (norm_nonneg _) (hM0 v)
  have kMGM : ∀ v l w, ‖⁅⁅S.matterEmb v (K.mass v), K.bondTerm τ grp l⁆,
      S.matterEmb w (K.mass w)⁆‖ ≤ M ^ 2 * lam * d := by
    intro v l w
    rw [hbond, lie_mass_unitaryBondTerm hτ hc hA hmass, ring_smul_lie,
      ring_lie_comm (S.matterEmb w (K.mass w)), lie_mass_unitaryBondCurrent hτ hc hA hmass,
      norm_smul, norm_neg, norm_smul]
    calc _ ≤ M * (M * (lam * d)) :=
          mul_le_mul (norm_mul_ite_sub_ite_le hμ _ v) (mul_le_mul
            (norm_mul_ite_sub_ite_le hμ _ w) (hterm l) (norm_nonneg _) (hM0 v))
            (by positivity) (hM0 v)
      _ = M ^ 2 * lam * d := by ring
  have kMGG : ∀ v l l', ‖⁅⁅S.matterEmb v (K.mass v), K.bondTerm τ grp l⁆,
      K.bondTerm τ grp l'⁆‖ ≤ (if l = l' then 2 else 1) * M * lam ^ 2 * d := by
    intro v l l'
    rw [hbond, hbond, lie_mass_unitaryBondTerm hτ hc hA hmass, ring_smul_lie, norm_smul]
    have hl : ‖⁅S.unitaryBondCurrent τ (bond l), S.unitaryBondTerm τ (bond l')⁆‖ ≤
        (if l = l' then 2 else 1) * lam ^ 2 * d := by
      split_ifs with h
      · subst h
        refine (norm_lie_unitaryBondCurrent_self_le hτ hc hstar hA _).trans ?_
        have := pow_le_pow_left₀ (norm_nonneg _) (hlam l) 2
        nlinarith
      · refine (norm_lie_unitaryBondCurrent_le hτ hc hstar hA
          fun h' ↦ h (hsimple l l' h')).trans ?_
        have := mul_le_mul (hlam l) (hlam l') (norm_nonneg _) (hlam0 l)
        nlinarith
    calc _ ≤ M * ((if l = l' then 2 else 1) * lam ^ 2 * d) :=
          mul_le_mul (norm_mul_ite_sub_ite_le hμ _ v) hl (norm_nonneg _) (hM0 v)
      _ = _ := by ring
  have kGGG : ∀ l l' l'', l ≠ l' → ‖⁅⁅K.bondTerm τ grp l, K.bondTerm τ grp l'⁆,
      K.bondTerm τ grp l''⁆‖ ≤ lam ^ 3 * d := by
    intro l l' l'' hne
    rw [hbond, hbond, hbond]
    refine (norm_lie_lie_unitaryBondTerm_le hτ hc hstar hA (fun h' ↦ hne (hsimple l l' h'))
      (htri l l' l'')).trans ?_
    have h1 := mul_le_mul (hlam l) (hlam l') (norm_nonneg _) (hlam0 l)
    have h2 := mul_le_mul h1 (hlam l'') (norm_nonneg _) (mul_nonneg (hlam0 l) (hlam0 l))
    calc _ ≤ lam * lam * lam * d := mul_le_mul_of_nonneg_right h2 hd0
      _ = lam ^ 3 * d := by ring
  rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
    rcases c with p'' | e'' | v'' | l'' <;>
    try first
      | (simp only [splitGroup, Fin.lt_def, Fin.val_succ, Fin.val_zero] at hab
         omega)
      | (simp only [splitGroup, Fin.le_def, Fin.val_succ, Fin.val_zero] at hac
         omega)
      | (simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond] at hr; done)
      | (simp [TermsInteract, TermsMeet, splitVertices, splitLinks, isMagneticBond] at hs';
          done)
  · exact ProductFormula.norm_lie_lie_le_of_le (hB p) (hE e') (hB p'')
  · exact ProductFormula.norm_lie_lie_le_of_le (hB p) (hE e') (hE e'')
  · exact ProductFormula.norm_lie_lie_le_of_le (hB p) (hE e') (hη l'')
  · exact ProductFormula.norm_lie_lie_le_of_le (hE e) (hη l') (hE e'')
  · exact kEGM e l' v''
  · exact ProductFormula.norm_lie_lie_le_of_le (hE e) (hη l') (hη l'')
  · exact kMGM v l' v''
  · exact kMGG v l' l''
  · exact kGGG l l' l'' fun h ↦ by subst h; exact lt_irrefl _ hab

/-- **The second-order Trotter error of the fermionic Kogut–Susskind Hamiltonian, with the sharp
nested commutators of the source.** Let every bond term be a unitary bond
`t_l ψ†_x W_l ψ_y + h.c.` with `|t_l| ≤ λ_{GM}` and coefficients in an algebra of coefficients;
let different bonds have different end points (`hsimple`) and three pairwise meeting bonds share
a vertex (`htri`, as on a bipartite graph; both hold for the links of the hypercubic lattice of
the source); let the mass terms be `μ_v N_v` with `|μ_v| ≤ M` and the link entries commute.
Then the symmetric product
formula satisfies
`‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) Σ_{(a,b,c)} ν(a,b,c)`, the sum over the triples of
`ProductFormula.nestedCommutatorSum` for `TermsInteract`, with the weights `sharpNestedWeight`:
`λ_{GM}³ d_U` for three bonds (arXiv:1804.02082, line 1171), `M λ_{GM}² d_U` and
`2 M λ_{GM}² d_U` for a mass and two bonds (line 1163), `M² λ_{GM} d_U` for two masses and a
bond (line 1164), and `4 ε λ_{GM}² d_U²`, `4 ε² λ_{GM} d_U` for an electric term and two bonds or
a bond and two electric terms (lines 1160–1162). The only norm hypotheses are `‖E_e‖ ≤ ε`,
`‖B_p‖ ≤ β`, `|μ_v| ≤ M` and `|t_l| ≤ λ_{GM}`.

**Local fix (number of components):** the source's `d_U` is the number `card n` of colour
components at a vertex, and its constants are reproduced with this `d_U`; the triples
`[[H_E, H_{GM}], H_M]` and `[[H_B, H_E], H_{GM}]`, which the source omits, enter with
`2 ε M λ_{GM} d_U` and `4 β ε λ_{GM} d_U`. See `docs/paper-gaps/bzfc18_trotter_constants.tex`. -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le_sharpNested
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) (bond : L → UnitaryBond V n A)
    (hbond : ∀ l, K.bondTerm τ grp l = S.unitaryBondTerm τ (bond l))
    (hsimple : ∀ l l', (bond l).verts = (bond l').verts → l = l')
    (htri : ∀ l l' l'', ¬Disjoint (bond l).verts (bond l').verts →
      ¬Disjoint (bond l).verts (bond l'').verts → ¬Disjoint (bond l').verts (bond l'').verts →
        ((bond l).verts ∩ (bond l').verts ∩ (bond l'').verts).Nonempty)
    {μ : V → ℂ} (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (hU : S.LinkEntriesCommute)
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian) {β ε M lam : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖μ v‖ ≤ M) (hlam : ∀ l, ‖(bond l).coupling‖ ≤ lam) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        (exp ((-Complex.I * (t / (2 * N) : ℝ)) •
            ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) *
          exp ((-Complex.I * (t / (2 * N) : ℝ)) • S.electric K.electric) *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
              (List.ofFn fun i ↦
                exp ((-Complex.I * (t / (2 * N) : ℝ)) • K.gaugeMatter τ grp cls i)).prod *
          ((List.ofFn fun i ↦
              exp ((-Complex.I * (t / (2 * N) : ℝ)) • K.gaugeMatter τ grp cls i)).reverse.prod *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
              exp ((-Complex.I * (t / (2 * N) : ℝ)) • S.electric K.electric) *
                exp ((-Complex.I * (t / (2 * N) : ℝ)) •
                  ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2))) ^ N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) *
        ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsInteract grp)
          (fun a b c ↦ K.TermsInteract grp a c ∨ K.TermsInteract grp b c)
          (sharpNestedWeight β ε M lam (Fintype.card n)) := by
  refine norm_exp_sub_symmetricTrotter_fermionic_le_nestedCommutatorSum cls hτ
    (fun v ↦ by rw [hmass]; exact (hτ v).commute_number.smul_left _) hU hHB hHE hHM
    (fun i ↦ ?_) (fun a b c hab hac hr hs ↦ norm_lie_lie_splitTerm_le_sharpNestedWeight cls hτ hc
      hstar hA bond hbond hsimple htri hmass hE hB hμ hlam a b c hab hac hr hs) t hN
  rw [Matrix.isHermitian_iff_isSelfAdjoint, gaugeMatter]
  exact isSelfAdjoint_sum _ fun l _ ↦ by
    rw [hbond]; exact isSelfAdjoint_unitaryBondTerm hstar hA _
end UnitaryBonds

end KogutSusskind

end GaugeSystem

/-! ### Bonds of the Kogut–Susskind models with hopping along the links -/

namespace GaugeSystem.KogutSusskind

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  [LinearOrder V] [Fintype V] {τ : ∀ v, AM v} {P : Type*} [Fintype E] [DecidableEq E]

/-- **The bonds of hopping along the links**: for `KogutSusskind.linkHopping`, with the bonds the
links (`grp = Prod.fst`), the bond term of a link is its gauge–matter term
`t_e ψ†_x U_e ψ_y + t'_e ψ†_y U_e^{rev} ψ_x` (arXiv:1607.08121, lines 410–418;
arXiv:1804.02082, lines 395–401). -/
theorem bondTerm_linkHopping (electric : ∀ e, AL e)
    (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) (mass : ∀ v, AM v)
    (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants) (plaquette : P → Σ x : V, Λ.Path x x)
    (β : P → 𝕜) (t t' : E → 𝕜) (e : E) :
    (linkHopping S electric electric_mem mass mass_mem plaquette β t t').bondTerm τ Prod.fst e =
      S.gaugeMatterTerm τ (t e) (t' e) e := by
  rw [bondTerm, ← fermionicTerm_linkHopping_add τ electric electric_mem mass mass_mem plaquette β
    t t' e]
  have h : (Finset.univ.filter fun h : E × Bool ↦ h.1 = e) = {(e, false), (e, true)} := by
    ext ⟨e', b⟩
    cases b <;> simp [eq_comm]
  rw [h, Finset.sum_pair (by simp)]
  rfl

end GaugeSystem.KogutSusskind

/-! ### The group-element basis -/

namespace Digital

open GaugeSystem

section GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  {Q : ∀ e, G → AL e}

variable (G E M) in
/-- **The algebra of functions of the link configuration**: the diagonal matrices
`diag(f(g))` on the configurations `(g, m)` of the links and the matter whose entries depend on
the links only. In the group-element basis it contains the entries of the link variables and is
an algebra of coefficients for the fermions (`isCoefficientAlgebra_linkDiagonalAlgebra`), so
that the link operators move through the fermions as in arXiv:1804.02082, lines 1104–1118. -/
def linkDiagonalAlgebra : StarSubalgebra ℂ (Matrix ((E → G) × M) ((E → G) × M) ℂ) where
  carrier := {X | ∃ f : (E → G) → ℂ, X = diagonal fun q ↦ f q.1}
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f * g, by rw [diagonal_mul_diagonal]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, by rw [diagonal_add]; rfl⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, by rw [algebraMap_eq_diagonal]; rfl⟩
  star_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨star f, by rw [star_eq_conjTranspose, diagonal_conjTranspose]; rfl⟩

omit [Group G] in
/-- A matrix commuting with the projections `|g⟩⟨g|_e` of every link commutes with every function
of the link configuration. -/
theorem commute_diagonal_of_forall {Y : Matrix ((E → G) × M) ((E → G) × M) ℂ}
    (hY : ∀ e g, Commute (diagonal fun q : (E → G) × M ↦ if q.1 e = g then (1 : ℂ) else 0) Y)
    (f : (E → G) → ℂ) : Commute (diagonal fun q : (E → G) × M ↦ f q.1) Y := by
  have h0 : ∀ q q' : (E → G) × M, q.1 ≠ q'.1 → Y q q' = 0 := by
    intro q q' hne
    obtain ⟨e, he⟩ := Function.ne_iff.mp hne
    have := congrFun (congrFun (hY e (q.1 e)).eq q) q'
    simpa [diagonal_mul, mul_diagonal, Ne.symm he] using this
  refine Matrix.ext fun q q' ↦ ?_
  simp only [diagonal_mul, mul_diagonal]
  by_cases h : q.1 = q'.1
  · rw [h, mul_comm]
  · rw [h0 q q' h, mul_zero, zero_mul]

variable (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e)) (hdiag : IsLinkDiagonal S Q)
  (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
include hQ hdiag

/-- In the group-element basis the entries of a link variable are functions of the link
configuration. -/
theorem U_apply_mem_linkDiagonalAlgebra (e : E) (a b : n) :
    S.U e a b ∈ linkDiagonalAlgebra G E M :=
  ⟨fun g ↦ D (g e) a b, U_apply_eq_diagonal hQ hdiag e a b⟩

include hD

/-- **The link variable is unitary**: `U_e† U_e = 1` in the group-element basis, for a unitary
representation. arXiv:1607.08121, lines 227–231. -/
theorem conjTranspose_U_mul_U (e : E) : (S.U e)ᴴ * S.U e = 1 := by
  have hU : ∀ g a c, (star (D g) * D g) a c = (1 : Matrix n n ℂ) a c := fun g a c ↦ by
    rw [(Matrix.mem_unitaryGroup_iff').1 (hD g)]
  refine Matrix.ext fun a c ↦ Matrix.ext fun q q' ↦ ?_
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [conjTranspose_apply, U_apply_eq_diagonal hQ hdiag, star_eq_conjTranspose,
    diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply]
  by_cases hq : q = q'
  · subst hq
    have h := hU (q.1 e) a c
    simp only [Matrix.mul_apply, Matrix.star_apply] at h
    simp only [↓reduceIte, Pi.star_apply, h, Matrix.one_apply]
    split_ifs <;> simp
  · simp only [hq, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply]
    split_ifs <;> simp [hq]

/-- `U_e U_e† = 1` in the group-element basis, for a unitary representation. -/
theorem U_mul_conjTranspose_U (e : E) : S.U e * (S.U e)ᴴ = 1 := by
  have hU : ∀ g a c, (D g * star (D g)) a c = (1 : Matrix n n ℂ) a c := fun g a c ↦ by
    rw [(Matrix.mem_unitaryGroup_iff).1 (hD g)]
  refine Matrix.ext fun a c ↦ Matrix.ext fun q q' ↦ ?_
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [conjTranspose_apply, U_apply_eq_diagonal hQ hdiag, star_eq_conjTranspose,
    diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply]
  by_cases hq : q = q'
  · subst hq
    have h := hU (q.1 e) a c
    simp only [Matrix.mul_apply, Matrix.star_apply] at h
    simp only [↓reduceIte, Pi.star_apply, h, Matrix.one_apply]
    split_ifs <;> simp
  · simp only [hq, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply]
    split_ifs <;> simp [hq]

/-- `U_e† = U_e^{rev}` in the group-element basis, for a unitary representation. -/
theorem conjTranspose_U (e : E) : (S.U e)ᴴ = S.Urev e :=
  Matrix.ext fun a b ↦ by rw [conjTranspose_apply, star_eq_conjTranspose,
    conjTranspose_U_apply hQ hdiag hD e b a]

variable (Λ) in
/-- **The unitary bond of a link**, `t ψ†_x U_e ψ_y + h.c.`, in the group-element basis with
coefficients the functions of the link configuration. -/
def linkBond (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (t : E → ℂ) (e : E) :
    UnitaryBond V n (linkDiagonalAlgebra G E M) where
  src := Λ.src e
  dst := Λ.dst e
  coupling := t e
  mat := S.U e
  src_ne_dst := hloop e
  mat_mem := U_apply_mem_linkDiagonalAlgebra hQ hdiag e
  conjTranspose_mul_self := conjTranspose_U_mul_U hQ hdiag hD e
  mul_conjTranspose_self := U_mul_conjTranspose_U hQ hdiag hD e

variable [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}

omit [Fintype V] in
/-- The end points of the unitary bond of a link are the end points of the link. -/
theorem verts_linkBond (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (t : E → ℂ) (e : E) :
    (linkBond Λ hQ hdiag hD hloop t e).verts = {Λ.src e, Λ.dst e} :=
  rfl

omit hQ hD in
/-- **The functions of the link configuration are an algebra of coefficients** for the fermions,
in the group-element basis: they commute with one another and, being combinations of the link
projections, with the fermions. arXiv:1804.02082, lines 1104–1118. -/
theorem isCoefficientAlgebra_linkDiagonalAlgebra :
    S.IsCoefficientAlgebra τ (linkDiagonalAlgebra G E M).toSubalgebra where
  commute := by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    change diagonal _ * diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  commute_jwCreation := by
    rintro _ ⟨f, rfl⟩ z c
    exact commute_diagonal_of_forall (fun e g ↦ by
      rw [← hdiag e g]; exact S.commute_linkEmb_jwCreation (τ := τ) e _ z c) f
  commute_jwAnnihilation := by
    rintro _ ⟨f, rfl⟩ z c
    exact commute_diagonal_of_forall (fun e g ↦ by
      rw [← hdiag e g]; exact S.commute_linkEmb_jwAnnihilation (τ := τ) e _ z c) f

/-- **The gauge–matter term of a link is the term of its unitary bond**:
`t ψ†_x U_e ψ_y + t̄ ψ†_y U_e^{rev} ψ_x`, with `U_e^{rev} = U_e†`. arXiv:1607.08121,
lines 410–418. -/
theorem gaugeMatterTerm_eq_unitaryBondTerm (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (t : E → ℂ)
    (e : E) :
    S.gaugeMatterTerm τ (t e) (star (t e)) e =
      S.unitaryBondTerm τ (linkBond Λ hQ hdiag hD hloop t e) := by
  rw [gaugeMatterTerm_eq_dressedBond, unitaryBondTerm]
  change _ = S.dressedBond τ (t e) (star (t e)) (Λ.src e) (S.U e) (S.U e)ᴴ (Λ.dst e)
  rw [conjTranspose_U hQ hdiag hD]

end GroupElement

end Digital

end LGT
