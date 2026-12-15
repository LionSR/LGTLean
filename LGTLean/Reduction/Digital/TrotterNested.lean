/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterMatter

/-!
# The second-order Trotter error of the fermionic Kogut–Susskind Hamiltonian

The second-order product formula `Secondorder` of arXiv:1804.02082 bounds the error by the
nested commutators `[[H_k, R_k], R_k]` and `[[H_k, R_k], H_k]` of the parts `H_k` of the
splitting, `R_k` the sum of the later parts. This file bounds them by local overlap counts and
obtains the second-order error of the fermionic Kogut–Susskind Hamiltonian with no hypothesis on
commutators.

The first part concerns any finite family of terms `f_a` with a relation `r` such that `f_a` and
`f_b` commute unless `r a b`. Then `[f_a, f_b]` commutes with `f_c` unless `r a c` or `r b c`,
and `‖[[∑_A f, ∑_B f], ∑_C f]‖ ≤ ∑_{a ∈ A} ∑_{b ∈ B, r a b} ∑_{c ∈ C, r a c ∨ r b c}
4 ‖f_a‖ ‖f_b‖ ‖f_c‖`; the terms may be shifted by central elements first. Grouping the terms by a
map `grp` into the parts of the splitting, the second-order error is at most `|t|³/(12N²)` times
the weighted count of the overlapping triples (`ProductFormula.nestedOverlapSum`). If every term
meets at most `Δ` terms and has norm at most `ω`, this count is at most `8 ω³ Δ² #terms`.

The second part applies this to the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}` of the fermionic
Kogut–Susskind Hamiltonian, on any lattice and for any gauge group. Its terms are the plaquette
terms, the electric terms, the mass terms and the bond terms of `TrotterMatter`; two of them meet
when they share a vertex or a link, and terms that do not meet commute. The mass terms enter
shifted by scalars, as in `norm_mass_mul_gaugeMatter_sub_le`.

**Scope restriction (constants of `secondordertrott`):** the bound is the weighted count of the
overlapping triples of local terms, `4 ‖f_a‖ ‖f_b‖ ‖f_c‖` for each, in place of the constants of
arXiv:1804.02082, lines 579–586 and 1157–1182. On the cubic lattice the triples of a plaquette
and two of its electric terms give `64(d - 1) λ_B λ_E² max_j |f(j)|² d_U 𝒩_links`, the bound of
line 1158; the other constants are larger by bounded factors. The gauge–matter terms carry
`4 λ_{GM}³ d_U³` per overlapping triple, with no use of the unitaries `𝒰_W` that give the source
its single factor `d_U`, and mass terms of several fermion components an extra factor `d_U`.
The count includes the two nested commutators that the source omits and the triples with
magnetic and gauge–matter terms. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: the formulas
`ZweiteOrdnung` and `Secondorder` (lines 543–555), the splitting `Trott` (line 560), the total
`secondordertrott` (lines 579–586) and the nested commutators of Appendix `App:error`
(lines 1153–1182).

## Main definitions

* `ProductFormula.nestedOverlapSum` — the weighted count of the overlapping triples of terms in
  the second-order formula.
* `LGT.GaugeSystem.KogutSusskind.splitTerm` — the local terms of the splitting
  `H_B + H_E + H_M + Σ_i H_{GM,i}`, with `splitGroup`, `splitVertices`, `splitLinks` and
  `TermsMeet`.

## Main results

* `ProductFormula.norm_lie_lie_sum_le_of_sub` — the nested commutator of three sums of local
  terms.
* `ProductFormula.norm_exp_sub_symmetricTrotter_le_nestedOverlapSum` — the second-order error of
  a sum of local terms grouped into parts.
* `ProductFormula.nestedOverlapSum_le` — the bound `8 ω³ Δ² #terms`.
* `LGT.GaugeSystem.KogutSusskind.commute_splitTerm` — terms that do not meet commute.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le` — the second-order
  Trotter error of the fermionic Kogut–Susskind Hamiltonian by local counts.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_of_degree` — the
  same with a uniform norm and degree, `2|t|³ ω³ Δ² #terms/(3N²)`.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace ProductFormula

section NestedCommutator

variable {R : Type*} [NormedRing R]

/-- `‖[[a, b], c]‖ ≤ 4 ‖a‖ ‖b‖ ‖c‖`. -/
theorem norm_lie_lie_le (a b c : R) : ‖⁅⁅a, b⁆, c⁆‖ ≤ 4 * ‖a‖ * ‖b‖ * ‖c‖ := by
  rw [Ring.lie_def, Ring.lie_def]
  refine (norm_mul_sub_mul_le _ _).trans ?_
  have h := norm_mul_sub_mul_le a b
  have hc := norm_nonneg c
  calc 2 * ‖a * b - b * a‖ * ‖c‖ ≤ 2 * (2 * ‖a‖ * ‖b‖) * ‖c‖ := by gcongr
    _ = 4 * ‖a‖ * ‖b‖ * ‖c‖ := by ring

variable {T : Type*}

/-- **The nested commutator of three sums of local terms.** If `f a` and `f b` commute unless
`r a b`, then `[f a, f b]` commutes with `f c` unless `r a c` or `r b c`, and
`‖[[∑_A f, ∑_B f], ∑_C f]‖ ≤ ∑_{a ∈ A} ∑_{b ∈ B, r a b} ∑_{c ∈ C, r a c ∨ r b c} 4 w_a w_b w_c`
for weights `‖f a‖ ≤ w a`. These are the nested commutators of the second-order formula of
arXiv:1804.02082 (`Secondorder`, lines 549–555). -/
theorem norm_lie_lie_sum_le (f : T → R) (r : T → T → Prop) [DecidableRel r]
    (hc : ∀ a b, ¬r a b → Commute (f a) (f b)) {w : T → ℝ} (hw : ∀ a, ‖f a‖ ≤ w a)
    (A B C : Finset T) :
    ‖⁅⁅∑ a ∈ A, f a, ∑ b ∈ B, f b⁆, ∑ c ∈ C, f c⁆‖ ≤
      ∑ a ∈ A, ∑ b ∈ B with r a b, ∑ c ∈ C with r a c ∨ r b c, 4 * w a * w b * w c := by
  have hz : ∀ a b c, ¬(r a c ∨ r b c) → ⁅⁅f a, f b⁆, f c⁆ = 0 := fun a b c h ↦ by
    rw [not_or] at h
    refine Commute.lie_eq ?_
    rw [Ring.lie_def]
    exact ((hc a c h.1).mul_left (hc b c h.2)).sub_left ((hc b c h.2).mul_left (hc a c h.1))
  have e : ⁅⁅∑ a ∈ A, f a, ∑ b ∈ B, f b⁆, ∑ c ∈ C, f c⁆ =
      ∑ a ∈ A, ∑ b ∈ B with r a b, ∑ c ∈ C with r a c ∨ r b c, ⁅⁅f a, f b⁆, f c⁆ := by
    rw [finset_sum_lie, finset_sum_lie]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [lie_finset_sum (f a) B f, finset_sum_lie B, Finset.sum_filter_of_ne fun b _ hb ↦ ?_]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [lie_finset_sum]
      exact (Finset.sum_filter_of_ne fun c _ hc ↦ not_not.mp fun h ↦ hc (hz a b c h)).symm
    · by_contra h
      refine hb (Finset.sum_eq_zero fun c _ ↦ ?_)
      rw [(hc a b h).lie_eq, Ring.lie_def, zero_mul, mul_zero, sub_zero]
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun c _ ↦ (norm_lie_lie_le _ _ _).trans ?_)))
  have ha := hw a
  have hb := hw b
  have hc := hw c
  have h0 := (norm_nonneg (f a)).trans ha
  have h1 := (norm_nonneg (f b)).trans hb
  gcongr

/-- **The nested commutator of three sums of local terms, with shifted terms.** As
`norm_lie_lie_sum_le`, with weights `‖f a - z a‖ ≤ w a` for central elements `z a`: shifting
the terms by central elements leaves the nested commutator unchanged. For mass terms `± M n_v`
the shift by `± M/2` halves the weights (arXiv:1804.02082, lines 1125–1138 and 1159–1164). -/
theorem norm_lie_lie_sum_le_of_sub (f z : T → R) (hz : ∀ a x, Commute (z a) x)
    (r : T → T → Prop) [DecidableRel r] (hc : ∀ a b, ¬r a b → Commute (f a) (f b))
    {w : T → ℝ} (hw : ∀ a, ‖f a - z a‖ ≤ w a) (A B C : Finset T) :
    ‖⁅⁅∑ a ∈ A, f a, ∑ b ∈ B, f b⁆, ∑ c ∈ C, f c⁆‖ ≤
      ∑ a ∈ A, ∑ b ∈ B with r a b, ∑ c ∈ C with r a c ∨ r b c, 4 * w a * w b * w c := by
  have h1 : ∀ (s : Finset T) (x y : R), ⁅x + ∑ a ∈ s, z a, y⁆ = ⁅x, y⁆ := fun s x y ↦ by
    rw [Ring.lie_def, Ring.lie_def, add_mul, mul_add,
      (Commute.sum_left _ _ _ fun a _ ↦ hz a y).eq]
    abel
  have h2 : ∀ (s : Finset T) (x y : R), ⁅y, x + ∑ a ∈ s, z a⁆ = ⁅y, x⁆ := fun s x y ↦ by
    rw [Ring.lie_def, Ring.lie_def, add_mul, mul_add,
      (Commute.sum_left _ _ _ fun a _ ↦ hz a y).eq]
    abel
  have hs : ∀ s : Finset T, ∑ a ∈ s, f a = ∑ a ∈ s, (f a - z a) + ∑ a ∈ s, z a := fun s ↦ by
    rw [← Finset.sum_add_distrib]
    simp only [sub_add_cancel]
  have e : ⁅⁅∑ a ∈ A, f a, ∑ b ∈ B, f b⁆, ∑ c ∈ C, f c⁆ =
      ⁅⁅∑ a ∈ A, (f a - z a), ∑ b ∈ B, (f b - z b)⁆, ∑ c ∈ C, (f c - z c)⁆ := by
    rw [hs A, hs B, hs C, h1, h2, h2]
  rw [e]
  exact norm_lie_lie_sum_le (fun a ↦ f a - z a) r (fun a b h ↦
    ((hc a b h).sub_right (hz b (f a)).symm).sub_left ((hz a (f b)).sub_right (hz a (z b)))) hw
    A B C

end NestedCommutator

section Count

variable {T : Type*} [Fintype T] {p : ℕ}

/-- **The weighted count of the overlapping triples of the second-order formula.** For terms
grouped into the parts `k` by `grp`, a relation `r` (the terms that need not commute) and weights
`w`, the sum over the parts `k` of
`∑_{a ∈ k} ∑_{b > k, r a b} (∑_{c > k, r a c ∨ r b c} 4 w_a w_b w_c +
½ ∑_{c ∈ k, r a c ∨ r b c} 4 w_a w_b w_c)`, where `b > k` means that `b` lies in a later part.
It bounds the sum of arXiv:1804.02082, `Secondorder` (lines 549–555). -/
noncomputable def nestedOverlapSum (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r]
    (w : T → ℝ) : ℝ :=
  ∑ k, (∑ a with grp a = k, ∑ b with k < grp b ∧ r a b,
      ∑ c with k < grp c ∧ (r a c ∨ r b c), 4 * w a * w b * w c +
    (∑ a with grp a = k, ∑ b with k < grp b ∧ r a b,
      ∑ c with grp c = k ∧ (r a c ∨ r b c), 4 * w a * w b * w c) / 2)

/-- **The overlap count with a uniform weight and degree**: if every weight lies in `[0, ω]` and
every term is related to at most `Δ` terms, the count is at most `8 ω³ Δ² #T`. -/
theorem nestedOverlapSum_le (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r] {w : T → ℝ}
    {ω : ℝ} {Δ : ℕ} (hw0 : ∀ a, 0 ≤ w a) (hw : ∀ a, w a ≤ ω)
    (hΔ : ∀ a, (Finset.univ.filter (r a)).card ≤ Δ) :
    nestedOverlapSum grp r w ≤ 8 * ω ^ 3 * Δ ^ 2 * Fintype.card T := by
  classical
  rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
  · simp [nestedOverlapSum]
  have hω : 0 ≤ ω := (hw0 a₀).trans (hw a₀)
  have hwww : ∀ a b c, 4 * w a * w b * w c ≤ 4 * ω ^ 3 := fun a b c ↦ by
    have := mul_le_mul (mul_le_mul (hw a) (hw b) (hw0 b) hω) (hw c) (hw0 c) (by positivity)
    nlinarith
  -- the inner sums over `c`
  have hC : ∀ k a b, ∑ c with k < grp c ∧ (r a c ∨ r b c), 4 * w a * w b * w c +
      (∑ c with grp c = k ∧ (r a c ∨ r b c), 4 * w a * w b * w c) / 2 ≤
        8 * ω ^ 3 * Δ := by
    intro k a b
    set C₁ := Finset.univ.filter fun c ↦ k < grp c ∧ (r a c ∨ r b c)
    set C₂ := Finset.univ.filter fun c ↦ grp c = k ∧ (r a c ∨ r b c)
    have h₁ : ∑ c ∈ C₁, 4 * w a * w b * w c ≤ C₁.card * (4 * ω ^ 3) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hwww a b c
    have h₂ : ∑ c ∈ C₂, 4 * w a * w b * w c ≤ C₂.card * (4 * ω ^ 3) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hwww a b c
    have h₂' : 0 ≤ ∑ c ∈ C₂, 4 * w a * w b * w c := Finset.sum_nonneg fun c _ ↦ by
      have := hw0 a; have := hw0 b; have := hw0 c; positivity
    have hcard : C₁.card + C₂.card ≤ 2 * Δ := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun c _ h h' ↦
        (ne_of_gt h.1) h'.1)]
      calc (C₁ ∪ C₂).card ≤ (Finset.univ.filter (r a) ∪ Finset.univ.filter (r b)).card :=
            Finset.card_le_card fun c hc ↦ by
              simp only [C₁, C₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and] at hc ⊢
              tauto
        _ ≤ (Finset.univ.filter (r a)).card + (Finset.univ.filter (r b)).card :=
            Finset.card_union_le _ _
        _ ≤ 2 * Δ := by have := hΔ a; have := hΔ b; omega
    have hcard' : (C₁.card : ℝ) + C₂.card ≤ 2 * Δ := by exact_mod_cast hcard
    have h4 : (0 : ℝ) ≤ 4 * ω ^ 3 := by positivity
    nlinarith
  have hB : ∀ k a, ∑ b with k < grp b ∧ r a b, (∑ c with k < grp c ∧ (r a c ∨ r b c),
      4 * w a * w b * w c + (∑ c with grp c = k ∧ (r a c ∨ r b c), 4 * w a * w b * w c) / 2) ≤
        8 * ω ^ 3 * Δ ^ 2 := by
    intro k a
    calc _ ≤ ∑ b with k < grp b ∧ r a b, 8 * ω ^ 3 * Δ := Finset.sum_le_sum fun b _ ↦ hC k a b
      _ = (Finset.univ.filter fun b ↦ k < grp b ∧ r a b).card * (8 * ω ^ 3 * Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Δ * (8 * ω ^ 3 * Δ) := by
          gcongr
          have hcard : (Finset.univ.filter fun b ↦ k < grp b ∧ r a b).card ≤ Δ :=
            (Finset.card_le_card fun b hb ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact hb.2).trans (hΔ a)
          exact_mod_cast hcard
      _ = 8 * ω ^ 3 * Δ ^ 2 := by ring
  unfold nestedOverlapSum
  calc _ = ∑ k, ∑ a with grp a = k, ∑ b with k < grp b ∧ r a b,
        (∑ c with k < grp c ∧ (r a c ∨ r b c), 4 * w a * w b * w c +
          (∑ c with grp c = k ∧ (r a c ∨ r b c), 4 * w a * w b * w c) / 2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    _ ≤ ∑ k, ∑ a with grp a = k, 8 * ω ^ 3 * Δ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun a _ ↦ hB k a
    _ = 8 * ω ^ 3 * Δ ^ 2 * Fintype.card T := by
        rw [Finset.sum_fiberwise Finset.univ grp fun _ ↦ 8 * ω ^ 3 * Δ ^ 2, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_comm]

end Count

section Local

variable {n : Type*} [Fintype n] [DecidableEq n] {T : Type*} [Fintype T] {p : ℕ}

/-- **The second-order Trotter error of a sum of local terms.** Let the terms `f a` be grouped
into the parts `H_k = ∑_{grp a = k} f a`, Hermitian, and let `f a` and `f b` commute unless
`r a b`. With weights `‖f a - z a‖ ≤ w a` for central `z a`, the symmetric product formula
`𝒰_{2,N}(t)` of the parts satisfies `‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) nestedOverlapSum`.
This is `Secondorder` of arXiv:1804.02082 (lines 543–555) with every nested commutator bounded by
the count of overlapping triples. -/
theorem norm_exp_sub_symmetricTrotter_le_nestedOverlapSum (f z : T → Matrix n n ℂ)
    (hz : ∀ a x, Commute (z a) x) (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r]
    (hc : ∀ a b, ¬r a b → Commute (f a) (f b)) (hH : ∀ k, (∑ a with grp a = k, f a).IsHermitian)
    {w : T → ℝ} (hw : ∀ a, ‖f a - z a‖ ≤ w a) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • ∑ a, f a) -
        ((List.ofFn fun k ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ a with grp a = k, f a)).prod *
          (List.ofFn fun k ↦
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ a with grp a = k, f a)).reverse.prod) ^ N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * nestedOverlapSum grp r w := by
  have h := norm_exp_sub_symmetricTrotter_le (fun k ↦ ∑ a with grp a = k, f a) hH t hN
  have hsum : ∑ k, ∑ a with grp a = k, f a = ∑ a, f a := Finset.sum_fiberwise _ _ _
  have hR : ∀ k, ∑ j with k < j, ∑ a with grp a = j, f a = ∑ a with k < grp a, f a := by
    intro k
    rw [Finset.sum_fiberwise_eq_sum_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [hsum, hR] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold nestedOverlapSum
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 := norm_lie_lie_sum_le_of_sub f z hz r hc hw (Finset.univ.filter (grp · = k))
    (Finset.univ.filter (k < grp ·)) (Finset.univ.filter (k < grp ·))
  have h2 := norm_lie_lie_sum_le_of_sub f z hz r hc hw (Finset.univ.filter (grp · = k))
    (Finset.univ.filter (k < grp ·)) (Finset.univ.filter (grp · = k))
  simp only [Finset.filter_filter, Ring.lie_def] at h1 h2
  linarith

end Local

end ProductFormula

namespace LGT

namespace GaugeSystem

/-- Wilson loops of closed paths sharing no link commute. -/
theorem commute_wilsonLoop_wilsonLoop {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G]
    {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} {Λ : Lattice V E}
    {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)]
    [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜]
    (S : GaugeSystem Λ D AL AM 𝒜) [DecidableEq E] {x y : V} {p : Λ.Path x x} {q : Λ.Path y y}
    (h : Disjoint p.links q.links) : Commute (S.wilsonLoop p) (S.wilsonLoop q) := by
  unfold wilsonLoop Matrix.trace
  exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    S.commute_wilsonLine_apply_of_disjoint h i i j j

namespace KogutSusskind

section Split

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  (K : S.KogutSusskind P H) [LinearOrder V] [Fintype V] (τ : ∀ v, AM v) [Fintype H]
  {L : Type*} (grp : H → L) [DecidableEq L]

/-- The local terms of the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}` (arXiv:1804.02082, `Trott`,
line 560): the magnetic term of a plaquette, the electric term of a link, the mass term of a
vertex and the hopping term of a bond. -/
def splitTerm : P ⊕ E ⊕ V ⊕ L → 𝒜
  | .inl p => K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2
  | .inr (.inl e) => S.linkEmb e (K.electric e)
  | .inr (.inr (.inl v)) => S.matterEmb v (K.mass v)
  | .inr (.inr (.inr l)) => K.bondTerm τ grp l

/-- The vertices of a local term of the splitting: none for a magnetic or electric term, the
vertex of a mass term and the end points of a bond. -/
def splitVertices : P ⊕ E ⊕ V ⊕ L → Finset V
  | .inl _ => ∅
  | .inr (.inl _) => ∅
  | .inr (.inr (.inl v)) => {v}
  | .inr (.inr (.inr l)) => K.bondVertices grp l

/-- The links of a local term of the splitting: the links of a plaquette, the link of an electric
term, none for a mass term and the links of the paths of a bond. -/
def splitLinks [DecidableEq E] : P ⊕ E ⊕ V ⊕ L → Finset E
  | .inl p => (K.plaquette p).2.links
  | .inr (.inl e) => {e}
  | .inr (.inr (.inl _)) => ∅
  | .inr (.inr (.inr l)) => K.bondLinks grp l

/-- Two local terms of the splitting meet when they share a vertex or a link. Terms that do not
meet commute (`commute_splitTerm`), as used for the commutators of arXiv:1804.02082, Appendix
`App:error` (lines 1099–1182). -/
def TermsMeet [DecidableEq E] (a b : P ⊕ E ⊕ V ⊕ L) : Prop :=
  ¬Disjoint (K.splitVertices grp a) (K.splitVertices grp b) ∨
    ¬Disjoint (K.splitLinks grp a) (K.splitLinks grp b)

instance [DecidableEq E] : DecidableRel (K.TermsMeet grp) := fun _ _ ↦ by
  unfold TermsMeet
  infer_instance

/-- The part of a local term in the splitting, in the order `H_B, H_E, H_M, H_{GM,1}, …,
H_{GM,q}` of the appendix of arXiv:1804.02082 (lines 1154–1182). -/
def splitGroup {q : ℕ} (cls : L → Fin q) : P ⊕ E ⊕ V ⊕ L → Fin (q + 3)
  | .inl _ => 0
  | .inr (.inl _) => (0 : Fin (q + 2)).succ
  | .inr (.inr (.inl _)) => (0 : Fin (q + 1)).succ.succ
  | .inr (.inr (.inr l)) => (cls l).succ.succ.succ

/-- **Local terms that do not meet commute**, when the string elements make the global fermions
anticommute and the mass operators commute with them. -/
theorem commute_splitTerm [DecidableEq E] (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hM : ∀ v, Commute (K.mass v) (τ v)) {a b : P ⊕ E ⊕ V ⊕ L} (h : ¬K.TermsMeet grp a b) :
    Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b) := by
  rw [TermsMeet, not_or, not_not, not_not] at h
  obtain ⟨hV, hL⟩ := h
  have hpv : ∀ (p : P) (v : V), Commute (K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)
      (S.matterEmb v (K.mass v)) := fun p v ↦ by
    refine Commute.smul_left ?_ _
    unfold wilsonLoop Matrix.trace
    exact Commute.sum_left _ _ _ fun i _ ↦ (S.commute_matterEmb_wilsonLine v _ _ i i).symm
  have hpe : ∀ (p : P) (e : E), e ∉ (K.plaquette p).2.links →
      Commute (K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)
        (S.linkEmb e (K.electric e)) := fun p e he ↦ by
    refine Commute.smul_left ?_ _
    unfold wilsonLoop Matrix.trace
    exact Commute.sum_left _ _ _ fun i _ ↦ (S.commute_linkEmb_wilsonLine_apply _ he i i).symm
  rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
    simp only [splitVertices, splitLinks, splitTerm, Finset.disjoint_singleton_left,
      Finset.disjoint_singleton_right] at hV hL ⊢
  · exact ((S.commute_wilsonLoop_wilsonLoop hL).smul_left _).smul_right _
  · exact hpe p e' hL
  · exact hpv p v'
  · exact (commute_wilsonLoop_bondTerm _ hL).smul_left _
  · exact (hpe p' e hL).symm
  · exact S.link_commute (fun h ↦ hL (Finset.mem_singleton.mpr h.symm)) _ _
  · exact S.link_matter_commute e v' _ _
  · exact commute_linkEmb_bondTerm _ hL
  · exact (hpv p' v).symm
  · exact (S.link_matter_commute e' v _ _).symm
  · exact S.matter_commute (fun h ↦ hV (Finset.mem_singleton.mpr h.symm)) _ _
  · exact commute_mass_bondTerm hM hV
  · exact ((commute_wilsonLoop_bondTerm _ hL.symm).smul_left _).symm
  · exact (commute_linkEmb_bondTerm _ hL).symm
  · exact (commute_mass_bondTerm hM hV).symm
  · exact commute_bondTerm_bondTerm hτ hV hL

/-- The parts of the splitting are `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}`. -/
theorem sum_filter_splitGroup [Fintype P] [Fintype E] [Fintype L] {q : ℕ}
    (cls : L → Fin q) (k : Fin (q + 3)) :
    ∑ a with splitGroup cls a = k, K.splitTerm τ grp a =
      (Fin.cons (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)
        (Fin.cons (S.electric K.electric) (Fin.cons (∑ v, S.matterEmb v (K.mass v))
          (K.gaugeMatter τ grp cls))) : Fin (q + 3) → 𝒜) k := by
  have e₀ : ∀ {r : ℕ} (x : Fin r), ((0 : Fin (r + 1)) = x.succ) ↔ False :=
    fun x ↦ iff_false_intro (Fin.succ_ne_zero x).symm
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun i ↦ ?_) k) k) k <;>
    simp only [splitGroup, splitTerm, Fin.succ_inj, Fin.succ_ne_zero, e₀, ↓reduceIte,
      Finset.sum_const_zero, zero_add, add_zero, Fin.cons_zero, Fin.cons_succ, gaugeMatter,
      Finset.sum_filter, GaugeSystem.electric]

end Split

section Matrix

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {m : Type*} [Fintype m] [DecidableEq m] {S : GaugeSystem Λ D AL AM (Matrix m m ℂ)}
  {P H : Type*} {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
  [Fintype H] [Fintype E] [Fintype P] [DecidableEq E] {L : Type*} {grp : H → L} [DecidableEq L]
  [Fintype L] {q : ℕ} (cls : L → Fin q)

/-- **The second-order Trotter error of the Kogut–Susskind Hamiltonian with fermionic matter**,
split as `H_B + H_E + H_M + Σ_i H_{GM,i}` (arXiv:1804.02082, `Trott`, line 560) and applied in
the symmetric order `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}, …, H_M, H_E, H_B` of `ZweiteOrdnung`
(lines 543–548). For matrices, with the bounds `‖β_p tr W(p)‖ ≤ β`, `‖h_E(e)‖ ≤ ε`,
`‖M_v - c_v‖ ≤ μ` and `‖h_l‖ ≤ η` on the local terms, string elements making the global fermions
anticommute and mass operators commuting with them, the error is at most `|t|³/(12N²)` times the
weighted count of the triples of overlapping local terms (`ProductFormula.nestedOverlapSum`,
two terms overlapping when they share a vertex or a link). No hypothesis on commutators remains:
this is `secondordertrott` (lines 579–586) with the nested commutators of the appendix
(lines 1153–1182) replaced by local counts, whose constants are those of the scope restriction
in the module docstring. -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hM : ∀ v, Commute (K.mass v) (τ v))
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian)
    (hHG : ∀ i, (K.gaugeMatter τ grp cls i).IsHermitian) (c : V → ℂ) {ε β μ η : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖S.matterEmb v (K.mass v) - algebraMap ℂ (Matrix m m ℂ) (c v)‖ ≤ μ)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η) (t : ℝ) {N : ℕ} (hN : 0 < N) :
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
      |t| ^ 3 / (12 * N ^ 2) * ProductFormula.nestedOverlapSum (splitGroup cls) (K.TermsMeet grp)
        (Sum.elim (fun _ ↦ β) (Sum.elim (fun _ ↦ ε) (Sum.elim (fun _ ↦ μ) fun _ ↦ η))) := by
  set z : P ⊕ E ⊕ V ⊕ L → Matrix m m ℂ :=
    Sum.elim 0 (Sum.elim 0 (Sum.elim (fun v ↦ algebraMap ℂ (Matrix m m ℂ) (c v)) 0)) with hzdef
  have hz : ∀ a x, Commute (z a) x := by
    rintro (p | e | v | l) x
    · exact Commute.zero_left x
    · exact Commute.zero_left x
    · exact Algebra.commute_algebraMap_left _ _
    · exact Commute.zero_left x
  have hw : ∀ a, ‖K.splitTerm τ grp a - z a‖ ≤
      Sum.elim (fun _ ↦ β) (Sum.elim (fun _ ↦ ε) (Sum.elim (fun _ ↦ μ) fun _ ↦ η)) a := by
    rintro (p | e | v | l)
    · simpa [z, splitTerm] using hB p
    · simpa [z, splitTerm] using hE e
    · simpa [z, splitTerm] using hμ v
    · simpa [z, splitTerm] using hη l
  have hH : ∀ k, (∑ a with splitGroup cls a = k, K.splitTerm τ grp a).IsHermitian := fun k ↦ by
    rw [K.sum_filter_splitGroup τ grp cls k]
    exact Fin.cases hHB (Fin.cases hHE (Fin.cases hHM hHG)) k
  have hsum : ∑ a, K.splitTerm τ grp a = K.fermionicHamiltonian τ := by
    rw [fermionicHamiltonian_eq, ← K.sum_gaugeMatter τ grp cls]
    simp only [Fintype.sum_sum_type, splitTerm, gaugeMatter]
    rw [Finset.sum_fiberwise Finset.univ cls]
    abel
  have key := ProductFormula.norm_exp_sub_symmetricTrotter_le_nestedOverlapSum (K.splitTerm τ grp)
    z hz (splitGroup cls) (K.TermsMeet grp) (fun a b h ↦ K.commute_splitTerm τ grp hτ hM h) hH hw
    t hN
  rw [hsum] at key
  simp only [K.sum_filter_splitGroup τ grp cls, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    List.prod_cons, List.reverse_cons, List.prod_append, List.prod_nil, mul_one] at key
  simpa only [mul_assoc] using key

/-- **The second-order Trotter error of the fermionic Kogut–Susskind Hamiltonian, with a uniform
norm and degree.** If every local term of the splitting has norm at most `ω` (the mass terms
after the shift by `c_v`) and meets at most `Δ` local terms, the error of
`norm_exp_sub_symmetricTrotter_fermionic_le` is at most `2|t|³ ω³ Δ² #terms/(3N²)`, with
`#terms = #P + #E + #V + #L`, the numbers of plaquette, electric, mass and bond terms. On a
lattice of bounded degree this is the scaling `|t|³ 𝒩_links/N²` of `secondordertrott`
(arXiv:1804.02082, lines 579–590), with cruder constants. -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le_of_degree
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hM : ∀ v, Commute (K.mass v) (τ v))
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian)
    (hHG : ∀ i, (K.gaugeMatter τ grp cls i).IsHermitian) (c : V → ℂ) {ω : ℝ} {Δ : ℕ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ω)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ ω)
    (hμ : ∀ v, ‖S.matterEmb v (K.mass v) - algebraMap ℂ (Matrix m m ℂ) (c v)‖ ≤ ω)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ ω)
    (hΔ : ∀ a, (Finset.univ.filter (K.TermsMeet grp a)).card ≤ Δ) (t : ℝ) {N : ℕ}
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
      |t| ^ 3 / (12 * N ^ 2) * (8 * ω ^ 3 * Δ ^ 2 *
        (Fintype.card P + Fintype.card E + Fintype.card V + Fintype.card L)) := by
  refine (norm_exp_sub_symmetricTrotter_fermionic_le cls hτ hM hHB hHE hHM hHG c hE hB hμ hη t
    hN).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hw0 : ∀ a : P ⊕ E ⊕ V ⊕ L,
      0 ≤ Sum.elim (fun _ ↦ ω) (Sum.elim (fun _ ↦ ω) (Sum.elim (fun _ ↦ ω) fun _ ↦ ω)) a := by
    rintro (p | e | v | l)
    exacts [(norm_nonneg _).trans (hB p), (norm_nonneg _).trans (hE e),
      (norm_nonneg _).trans (hμ v), (norm_nonneg _).trans (hη l)]
  refine (ProductFormula.nestedOverlapSum_le (ω := ω) _ _ hw0 (fun a ↦ ?_) hΔ).trans_eq ?_
  · rcases a with p | e | v | l <;> exact le_rfl
  · simp only [Fintype.card_sum]
    push_cast
    ring

end Matrix

end KogutSusskind

end GaugeSystem

end LGT
