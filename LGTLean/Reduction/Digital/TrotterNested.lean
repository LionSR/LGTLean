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
and `‖[[∑_A f, ∑_B f], ∑_C f]‖ ≤ ∑_{a ∈ A} ∑_{b ∈ B, r a b} ∑_{c ∈ C, r a c ∨ r b c} ν a b c` for
any weights `ν` bounding the local nested commutators, for instance `4 ‖f_a‖ ‖f_b‖ ‖f_c‖`.
Grouping the terms by a map `grp` into the parts of the splitting, the second-order error is at
most `|t|³/(12N²)` times the weighted count of the overlapping triples
(`ProductFormula.nestedCommutatorSum`). If every term meets at most `Δ` terms and every weight is
at most `κ`, this count is at most `2 κ Δ² #terms`.

The second part applies this to the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}` of the fermionic
Kogut–Susskind Hamiltonian, on any lattice and for any gauge group. Its terms are the plaquette
terms, the electric terms, the mass terms and the bond terms of `TrotterMatter`; two of them meet
when they share a vertex or a link, and terms that do not meet commute. The mass terms enter
shifted by scalars, as in `norm_lie_mass_gaugeMatter_le`.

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

* `ProductFormula.nestedCommutatorSum` — the weighted count of the overlapping triples of terms in
  the second-order formula.
* `LGT.GaugeSystem.KogutSusskind.splitTerm` — the local terms of the splitting
  `H_B + H_E + H_M + Σ_i H_{GM,i}`, with `splitGroup`, `splitVertices`, `splitLinks` and
  `TermsMeet`.

## Main results

* `ProductFormula.norm_lie_lie_sum_le` — the nested commutator of three sums of local terms.
* `ProductFormula.norm_exp_sub_symmetricTrotter_le_nestedCommutatorSum` — the second-order error
  of a sum of local terms grouped into parts.
* `ProductFormula.nestedCommutatorSum_le` — the bound `2 κ Δ² #terms`.
* `LGT.GaugeSystem.KogutSusskind.commute_splitTerm` — terms that do not meet commute.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le` — the second-order
  Trotter error of the fermionic Kogut–Susskind Hamiltonian by local counts.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_of_degree` — the
  same with a uniform norm and degree, `2|t|³ ω³ Δ² #terms/(3N²)`.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace ProductFormula

attribute [local instance 100] LieRing.ofAssociativeRing

section NestedCommutator

variable {R : Type*} [NormedRing R]

/-- `‖[[x, y], z]‖ ≤ 4 a b c` for `‖x‖ ≤ a`, `‖y‖ ≤ b` and `‖z‖ ≤ c`. -/
theorem norm_lie_lie_le_of_le {x y z : R} {a b c : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b)
    (hz : ‖z‖ ≤ c) : ‖⁅⁅x, y⁆, z⁆‖ ≤ 4 * a * b * c :=
  (norm_lie_le_of_le (norm_lie_le_of_le hx hy) hz).trans_eq (by ring)

/-- **The nested commutator of three sums of local terms.** If `f a` and `f b` commute unless
`r a b`, then `[f a, f b]` commutes with `f c` unless `r a c` or `r b c`, and
`‖[[∑_A f, ∑_B f], ∑_C f]‖ ≤ ∑_{a ∈ A} ∑_{b ∈ B, r a b} ∑_{c ∈ C, r a c ∨ r b c} ν a b c`
for weights `‖[[f a, f b], f c]‖ ≤ ν a b c`. These are the nested commutators of the second-order
formula of arXiv:1804.02082 (`Secondorder`, lines 549–555); the local ones enter exactly, so that
the sharp bounds of lines 1157–1171 can be used. -/
theorem norm_lie_lie_sum_le {T : Type*} (f : T → R) (r : T → T → Prop) [DecidableRel r]
    (hc : ∀ a b, ¬r a b → Commute (f a) (f b)) (A B C : Finset T) {ν : T → T → T → ℝ}
    (hν : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, r a b → (r a c ∨ r b c) → ‖⁅⁅f a, f b⁆, f c⁆‖ ≤ ν a b c) :
    ‖⁅⁅∑ a ∈ A, f a, ∑ b ∈ B, f b⁆, ∑ c ∈ C, f c⁆‖ ≤
      ∑ a ∈ A, ∑ b ∈ B with r a b, ∑ c ∈ C with r a c ∨ r b c, ν a b c := by
  have term (a b) : ⁅⁅f a, f b⁆, ∑ c ∈ C, f c⁆ =
      if r a b then ∑ c ∈ C with r a c ∨ r b c, ⁅⁅f a, f b⁆, f c⁆ else 0 := by
    split_ifs with h
    · rw [lie_sum]
      refine (Finset.sum_filter_of_ne fun c _ hne ↦ not_not.mp fun h' ↦ hne ?_).symm
      rw [not_or] at h'
      rw [lie_lie, (hc a c h'.1).lie_eq, (hc b c h'.2).lie_eq, lie_zero, lie_zero, sub_zero]
    · rw [(hc a b h).lie_eq, zero_lie]
  have e : ⁅⁅∑ a ∈ A, f a, ∑ b ∈ B, f b⁆, ∑ c ∈ C, f c⁆ =
      ∑ a ∈ A, ∑ b ∈ B with r a b, ∑ c ∈ C with r a c ∨ r b c, ⁅⁅f a, f b⁆, f c⁆ := by
    rw [sum_lie, sum_lie]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [lie_sum B f, sum_lie, Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ ↦ term a b
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b hb ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc' ↦ ?_)))
  rw [Finset.mem_filter] at hb hc'
  exact hν a ha b hb.1 c hc'.1 hb.2 hc'.2

end NestedCommutator

section Count

variable {T : Type*} [Fintype T] {p : ℕ} (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r]

/-- The contribution of the term `a` to `ProductFormula.nestedCommutatorSum`:
`∑_{b > a, r a b} (∑_{c > a} ν a b c + ½ ∑_{c ∼ a} ν a b c)`, the sums over `c` with `r a c` or
`r b c`, where `b > a` means that `b` lies in a later part than `a` and `c ∼ a` that `c` lies in the
part of `a`. arXiv:1804.02082, `Secondorder` (lines 549–555). -/
noncomputable def nestedCommutatorSumAt (ν : T → T → T → ℝ) (a : T) : ℝ :=
  ∑ b with grp a < grp b ∧ r a b, (∑ c with grp a < grp c ∧ (r a c ∨ r b c), ν a b c +
    (∑ c with grp c = grp a ∧ (r a c ∨ r b c), ν a b c) / 2)

/-- **The weighted count of the nested commutators of the second-order formula.** For terms
grouped into parts by `grp`, a relation `r` (the terms that need not commute) and weights
`ν a b c` bounding `‖[[f a, f b], f c]‖`, the sum over `a`, over `b` in a later part related to `a`,
and over `c` related to `a` or `b`, of `ν a b c` for `c` in a later part than `a` and of `½ ν a b c`
for `c` in the part of `a`. It bounds the sum of arXiv:1804.02082, `Secondorder` (lines 549–555);
sharp weights give the constants of lines 1157–1182. -/
noncomputable def nestedCommutatorSum (ν : T → T → T → ℝ) : ℝ :=
  ∑ a, nestedCommutatorSumAt grp r ν a

/-- **The count with a uniform weight and degree**: if every weight is at most `κ` and every term
is related to at most `Δ` terms, the count is at most `2 κ Δ² #T`. -/
theorem nestedCommutatorSum_le {ν : T → T → T → ℝ} {κ : ℝ} {Δ : ℕ} (hκ : ∀ _ : T, 0 ≤ κ)
    (hν : ∀ a b c, ν a b c ≤ κ) (hΔ : ∀ a, (Finset.univ.filter (r a)).card ≤ Δ) :
    nestedCommutatorSum grp r ν ≤ 2 * κ * Δ ^ 2 * Fintype.card T := by
  classical
  refine (Finset.sum_le_card_nsmul _ _ (2 * κ * Δ ^ 2) fun a _ ↦ ?_).trans_eq
    (by rw [nsmul_eq_mul, mul_comm, Finset.card_univ])
  have hκ := hκ a
  refine (Finset.sum_le_card_nsmul _ _ (2 * Δ * κ) fun b _ ↦ ?_).trans ?_
  · set C₁ := Finset.univ.filter fun c ↦ grp a < grp c ∧ (r a c ∨ r b c)
    set C₂ := Finset.univ.filter fun c ↦ grp c = grp a ∧ (r a c ∨ r b c)
    have h₁ := Finset.sum_le_card_nsmul C₁ (ν a b) κ fun c _ ↦ hν a b c
    have h₂ := Finset.sum_le_card_nsmul C₂ (ν a b) κ fun c _ ↦ hν a b c
    have hcard : C₁.card + C₂.card ≤ 2 * Δ := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun c _ h h' ↦
        h.1.ne' h'.1), two_mul]
      refine (Finset.card_le_card (t := Finset.univ.filter (r a) ∪ Finset.univ.filter (r b))
        fun c hc ↦ ?_).trans ((Finset.card_union_le _ _).trans (add_le_add (hΔ a) (hΔ b)))
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      tauto
    have hcard' : (C₁.card : ℝ) + C₂.card ≤ 2 * Δ := by exact_mod_cast hcard
    rw [nsmul_eq_mul] at h₁ h₂
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C₂.card) hκ]
  · have hcard : ((Finset.univ.filter fun b ↦ grp a < grp b ∧ r a b).card : ℝ) ≤ Δ :=
      Nat.cast_le.mpr ((Finset.card_le_card fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb.2).trans (hΔ a))
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The second-order Trotter error of a sum of local terms, by local nested commutators.** Let
the terms `f a` be grouped into Hermitian parts `H_k = ∑_{grp a = k} f a`, and let `f a` and `f b`
commute unless `r a b`. If `‖[[f a, f b], f c]‖ ≤ ν a b c` whenever `a` lies in an earlier part than
`b` and not in a later part than `c`, `a` is related to `b`, and `c` to `a` or `b`, the symmetric
product formula satisfies `‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) nestedCommutatorSum`. This is
`Secondorder` of arXiv:1804.02082 (lines 543–555), with every nested commutator replaced by the sum
of the local ones. -/
theorem norm_exp_sub_symmetricTrotter_le_nestedCommutatorSum (f : T → Matrix n n ℂ)
    (hc : ∀ a b, ¬r a b → Commute (f a) (f b))
    (hH : ∀ k, (∑ a with grp a = k, f a).IsHermitian) {ν : T → T → T → ℝ}
    (hν : ∀ a b c, grp a < grp b → grp a ≤ grp c → r a b → (r a c ∨ r b c) →
      ‖⁅⁅f a, f b⁆, f c⁆‖ ≤ ν a b c) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • ∑ a, f a) -
        strangEvolution (fun k ↦ ∑ a with grp a = k, f a) (List.finRange p) t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * nestedCommutatorSum grp r ν := by
  have h := norm_exp_sub_symmetricTrotter_le (fun k ↦ ∑ a with grp a = k, f a) hH t hN
  have hR : ∀ k, ∑ j with k < j, ∑ a with grp a = j, f a = ∑ a with k < grp a, f a := fun k ↦ by
    rw [Finset.sum_fiberwise_eq_sum_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Finset.sum_fiberwise, hR] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [nestedCommutatorSum, ← Finset.sum_fiberwise _ grp]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h₁ := norm_lie_lie_sum_le f r hc {a | grp a = k} {a | k < grp a} {a | k < grp a} (ν := ν)
    fun a ha b hb c hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
      exact hν a b c (ha ▸ hb) (ha ▸ hc.le)
  have h₂ := norm_lie_lie_sum_le f r hc {a | grp a = k} {a | k < grp a} {a | grp a = k} (ν := ν)
    fun a ha b hb c hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
      exact hν a b c (ha ▸ hb) (ha.trans hc.symm).le
  refine (add_le_add h₁ (div_le_div_of_nonneg_right h₂ two_pos.le)).trans_eq ?_
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [nestedCommutatorSumAt, (Finset.mem_filter.mp ha).2, Finset.sum_div,
    ← Finset.sum_add_distrib]
  simp only [Finset.filter_filter]

end Count

end ProductFormula

namespace LGT

namespace GaugeSystem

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
  have hpv (p : P) (v : V) : Commute (K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)
      (S.matterEmb v (K.mass v)) := (S.commute_wilsonLoop_matterEmb _ v _).smul_left _
  have hpe (p : P) (e : E) (he : e ∉ (K.plaquette p).2.links) :
      Commute (K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)
        (S.linkEmb e (K.electric e)) := (K.commute_electric_magnetic he).symm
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
  · exact commute_bondTerm_bondTerm hτ fun h ↦ h.elim (· hV) (· hL)

/-- The parts of the splitting are `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}`. -/
theorem sum_filter_splitGroup [Fintype P] [Fintype E] [Fintype L] {q : ℕ}
    (cls : L → Fin q) (k : Fin (q + 3)) :
    ∑ a with splitGroup cls a = k, K.splitTerm τ grp a = K.splitting τ grp cls k := by
  have e₀ : ∀ {r : ℕ} (x : Fin r), ((0 : Fin (r + 1)) = x.succ) ↔ False :=
    fun x ↦ iff_false_intro (Fin.succ_ne_zero x).symm
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun i ↦ ?_) k) k) k <;>
    simp only [splitGroup, splitTerm, Fin.succ_inj, Fin.succ_ne_zero, e₀, ↓reduceIte,
      Finset.sum_const_zero, zero_add, add_zero, ProductFormula.splitting, Fin.cons_zero,
      Fin.cons_succ, gaugeMatter, Finset.sum_filter, GaugeSystem.electric]

end Split

section Matrix

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {m : Type*} [Fintype m] [DecidableEq m] {S : GaugeSystem Λ D AL AM (Matrix m m ℂ)}
  {P H : Type*} {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
  [Fintype H] [Fintype E] [Fintype P] [DecidableEq E] {L : Type*} {grp : H → L} [DecidableEq L]
  [Fintype L] {q : ℕ} (cls : L → Fin q)

omit [DecidableEq E] in
/-- **The second-order Trotter error of the fermionic Kogut–Susskind Hamiltonian from local
nested commutators.** For the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}` with Hermitian parts, a
relation `r` such that unrelated local terms commute, and weights `ν` bounding
`‖[[f_a, f_b], f_c]‖` for the triples of the second-order formula (`a` in an earlier part than `b`
and not in a later part than `c`, `a` related to `b`, and `c` to `a` or `b`), the symmetric product
formula `ProductFormula.strangEvolution_splitting` satisfies
`‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) nestedCommutatorSum`. This is `Secondorder` of
arXiv:1804.02082 (lines 543–555) for the splitting `Trott` (line 560). -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le_nestedCommutatorSum
    (r : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → Prop) [DecidableRel r]
    (hc : ∀ a b, ¬r a b → Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b))
    (hH : ∀ k, (K.splitting τ grp cls k).IsHermitian)
    {ν : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → ℝ}
    (hν : ∀ a b c, splitGroup cls a < splitGroup cls b → splitGroup cls a ≤ splitGroup cls c →
      r a b → (r a c ∨ r b c) →
        ‖⁅⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆, K.splitTerm τ grp c⁆‖ ≤ ν a b c)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        ProductFormula.strangEvolution (K.splitting τ grp cls) (List.finRange _) t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * ProductFormula.nestedCommutatorSum (splitGroup cls) r ν := by
  have h := ProductFormula.norm_exp_sub_symmetricTrotter_le_nestedCommutatorSum (splitGroup cls) r
    (K.splitTerm τ grp) hc (fun k ↦ K.sum_filter_splitGroup τ grp cls k ▸ hH k) hν t hN
  rw [← Finset.sum_fiberwise _ (splitGroup cls)] at h
  simpa only [K.sum_filter_splitGroup, K.sum_splitting] using h

/-- The weights of the local terms: `β` for a magnetic, `ε` for an electric, `μ` for a mass and `η`
for a bond term. -/
def splitWeight (β ε μ η : ℝ) : P ⊕ E ⊕ V ⊕ L → ℝ :=
  Sum.elim (fun _ ↦ β) (Sum.elim (fun _ ↦ ε) (Sum.elim (fun _ ↦ μ) fun _ ↦ η))

attribute [local instance 100] LieRing.ofAssociativeRing

omit [Fintype E] [Fintype P] [DecidableEq E] [Fintype L] in
/-- **The local nested commutators bounded by norms**: `‖[[f_a, f_b], f_c]‖ ≤ 4 w_a w_b w_c` for
`‖β_p tr W(p)‖ ≤ β`, `‖h_E(e)‖ ≤ ε`, `‖M_v - c_v‖ ≤ μ` and `‖h_l‖ ≤ η`; shifting the mass terms by
scalars leaves the nested commutators unchanged. For mass terms `± M n_v` the shift by `± M/2`
halves the weights (arXiv:1804.02082, lines 1125–1138 and 1159–1164). -/
theorem norm_lie_lie_splitTerm_le (c : V → ℂ) {ε β μ η : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖S.matterEmb v (K.mass v) - algebraMap ℂ (Matrix m m ℂ) (c v)‖ ≤ μ)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η) (a b c' : P ⊕ E ⊕ V ⊕ L) :
    ‖⁅⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆, K.splitTerm τ grp c'⁆‖ ≤
      4 * splitWeight β ε μ η a * splitWeight β ε μ η b * splitWeight β ε μ η c' := by
  have hw : ∀ a : P ⊕ E ⊕ V ⊕ L, ∃ z : ℂ,
      ‖K.splitTerm τ grp a - algebraMap ℂ (Matrix m m ℂ) z‖ ≤ splitWeight β ε μ η a := by
    rintro (p | e | v | l)
    exacts [⟨0, by simpa [splitTerm, splitWeight] using hB p⟩,
      ⟨0, by simpa [splitTerm, splitWeight] using hE e⟩, ⟨c v, hμ v⟩,
      ⟨0, by simpa [splitTerm, splitWeight] using hη l⟩]
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := And.intro (hw a) (And.intro (hw b) (hw c'))
  have h := ProductFormula.norm_lie_lie_le_of_le hx hy hz
  simpa only [lie_sub, sub_lie, (Algebra.commute_algebraMap_left (A := Matrix m m ℂ) _ _).lie_eq,
    (Algebra.commute_algebraMap_right (A := Matrix m m ℂ) _ _).lie_eq, sub_zero] using h

/-- **The second-order Trotter error of the Kogut–Susskind Hamiltonian with fermionic matter**,
split as `H_B + H_E + H_M + Σ_i H_{GM,i}` (arXiv:1804.02082, `Trott`, line 560) and applied in
the symmetric order `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}, …, H_M, H_E, H_B` of `ZweiteOrdnung`
(lines 543–548). For matrices, with the bounds `‖β_p tr W(p)‖ ≤ β`, `‖h_E(e)‖ ≤ ε`,
`‖M_v - c_v‖ ≤ μ` and `‖h_l‖ ≤ η` on the local terms, string elements making the global fermions
anticommute and mass operators commuting with them, the error is at most `|t|³/(12N²)` times the
count of the triples of overlapping local terms (`ProductFormula.nestedCommutatorSum`, two terms
overlapping when they share a vertex or a link), each weighted by `4 w_a w_b w_c`. No hypothesis on
commutators remains: this is `secondordertrott` (lines 579–586) with the nested commutators of the
appendix (lines 1153–1182) replaced by local counts, whose constants are those of the scope
restriction in the module docstring. -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hM : ∀ v, Commute (K.mass v) (τ v)) (hH : ∀ k, (K.splitting τ grp cls k).IsHermitian)
    (c : V → ℂ) {ε β μ η : ℝ} (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖S.matterEmb v (K.mass v) - algebraMap ℂ (Matrix m m ℂ) (c v)‖ ≤ μ)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        ProductFormula.strangEvolution (K.splitting τ grp cls) (List.finRange _) t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsMeet grp)
        fun a b c ↦ 4 * splitWeight β ε μ η a * splitWeight β ε μ η b * splitWeight β ε μ η c :=
  norm_exp_sub_symmetricTrotter_fermionic_le_nestedCommutatorSum cls _
    (fun _ _ ↦ K.commute_splitTerm τ grp hτ hM) hH
    (fun a b c' _ _ _ _ ↦ norm_lie_lie_splitTerm_le c hE hB hμ hη a b c') t hN

/-- **The second-order Trotter error of the fermionic Kogut–Susskind Hamiltonian, with a uniform
norm and degree.** If every local term of the splitting has norm at most `ω` (the mass terms
after the shift by `c_v`) and meets at most `Δ` local terms, the error of
`norm_exp_sub_symmetricTrotter_fermionic_le` is at most `2|t|³ ω³ Δ² #terms/(3N²)`, with
`#terms = #P + #E + #V + #L`, the numbers of plaquette, electric, mass and bond terms. On a
lattice of bounded degree this is the scaling `|t|³ 𝒩_links/N²` of `secondordertrott`
(arXiv:1804.02082, lines 579–590), with cruder constants. -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le_of_degree
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hM : ∀ v, Commute (K.mass v) (τ v))
    (hH : ∀ k, (K.splitting τ grp cls k).IsHermitian) (c : V → ℂ) {ω : ℝ} {Δ : ℕ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ω)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ ω)
    (hμ : ∀ v, ‖S.matterEmb v (K.mass v) - algebraMap ℂ (Matrix m m ℂ) (c v)‖ ≤ ω)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ ω)
    (hΔ : ∀ a, (Finset.univ.filter (K.TermsMeet grp a)).card ≤ Δ) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        ProductFormula.strangEvolution (K.splitting τ grp cls) (List.finRange _) t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * (8 * ω ^ 3 * Δ ^ 2 *
        (Fintype.card P + Fintype.card E + Fintype.card V + Fintype.card L)) := by
  refine (norm_exp_sub_symmetricTrotter_fermionic_le cls hτ hM hH c hE hB hμ hη t hN).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hω : ∀ a : P ⊕ E ⊕ V ⊕ L, splitWeight ω ω ω ω a = ω := by
    rintro (p | e | v | l) <;> rfl
  have hω₀ : ∀ _ : P ⊕ E ⊕ V ⊕ L, 0 ≤ 4 * ω * ω * ω := by
    rintro (p | e | v | l)
    · have := (norm_nonneg _).trans (hB p); positivity
    · have := (norm_nonneg _).trans (hE e); positivity
    · have := (norm_nonneg _).trans (hμ v); positivity
    · have := (norm_nonneg _).trans (hη l); positivity
  simp only [hω]
  refine (ProductFormula.nestedCommutatorSum_le _ _ hω₀ (fun _ _ _ ↦ le_rfl) hΔ).trans_eq ?_
  simp only [Fintype.card_sum]
  push_cast
  ring

end Matrix

end KogutSusskind

end GaugeSystem

end LGT
