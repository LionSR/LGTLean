/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Reduction.Digital.TrotterGauge

/-!
# Trotter errors with fermionic matter

The digital simulation of a lattice gauge theory with fermionic matter splits the Hamiltonian as
`H_LGT = H_B + H_E + H_M + Σ_i H_{GM,i}`, the gauge–matter part divided into classes of hops that
are applied together. This file bounds the first- and second-order Trotter errors of this
splitting.

The first part is the product-formula arithmetic, for any Hermitian matrices `H_B, H_E, H_M` and
`H_{GM,1}, …, H_{GM,q}`: the first- and second-order formulas for the splitting written out
group by group; their forms when `H_M` commutes with `H_B` and `H_E` and `H_B` with every
`H_{GM,i}`; and the totals `firstordertrott` and `secondordertrott` obtained by substituting the
commutator bounds of the appendix, with `q = 2d`.

The second part bounds the commutators of the appendix for the fermionic Kogut–Susskind
Hamiltonian of this library, on any lattice and for any gauge group. A *bond* collects hopping
terms, typically a hop `ψ†_x U ψ_y` and its reverse, so that its term is the Hermitian
`ψ†_x U ψ_y + H.c.` whose norm the source bounds by `λ_{GM} d_U`; a class of bonds gives
`H_{GM,i}`. Two bond terms commute when they share no end point and no link, since the
Jordan–Wigner strings of a fermion pair cancel; a bond term commutes with the electric term of
a link outside it, with the mass term of a vertex outside it and with the Wilson loop of a
plaquette that shares no link with it. Each commutator is then at most twice the product of the
norms of the local terms times the number of overlapping pairs, with norms and counts as
hypotheses. For `[H_M, H_{GM,i}]` a shift of the mass terms by scalars halves the naive bound and
recovers the constant of the source for `d_U = 1`.

**Local fix (firstordertrott and secondordertrott):** the formalized totals differ from the
printed ones of arXiv:1804.02082 in the constant `(2d - 1)/2` in place of `(2d - 1)/4`
(line 571), in the sums over the gauge–matter groups of `‖[H_E, H_{GM,i}]‖` and
`‖[H_M, H_{GM,i}]‖` in place of the commutators with the whole `H_{GM}` (lines 570, 1136 and
1143), and in the nested commutators `[[H_B, H_E], H_{GM}]` and `[[H_E, H_{GM}], H_M]`, which the
second-order formula contains and the source omits (lines 579–586 and 1157–1166). The
commutator `[H_B, H_{GM}]`, which vanishes in the source because link operators in the group
element basis commute, is bounded by an overlap count. The local bounds on `[H_{GM,i}, H_{GM,j}]`
are `2 λ_{GM}² d_U²` per overlapping pair against the `λ_{GM}² d_U` that the source obtains from
the rewriting by `𝒰_W`. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: the splitting `Trott`
(line 560) with the classes of line 401, the formulas `Firstorder`, `ZweiteOrdnung` and
`Secondorder` (lines 536–555), the totals `firstordertrott` (lines 567–573) and
`secondordertrott` (lines 579–586), and Appendix `App:error` (lines 1099–1182).

## Main definitions

* `LGT.GaugeSystem.KogutSusskind.bondTerm` — the sum of the hopping terms of a bond.
* `LGT.GaugeSystem.KogutSusskind.gaugeMatter` — `H_{GM,i}`, the sum of the bond terms of a
  class.

## Main results

* `ProductFormula.norm_exp_sub_trotter_lgt_le`,
  `ProductFormula.norm_exp_sub_symmetricTrotter_lgt_le` — the first- and second-order formulas
  for the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}`.
* `ProductFormula.norm_exp_sub_trotter_lgt_le_of_appendix` — `firstordertrott`, corrected.
* `ProductFormula.norm_exp_sub_symmetricTrotter_lgt_le_of_appendix` — `secondordertrott`, with
  the two omitted nested commutators.
* `LGT.GaugeSystem.commute_fermionHopping_fermionHopping` — hopping terms with disjoint end
  points and links commute.
* `LGT.GaugeSystem.KogutSusskind.norm_gaugeMatter_mul_gaugeMatter_sub_le`,
  `LGT.GaugeSystem.KogutSusskind.norm_mass_mul_gaugeMatter_sub_le`,
  `LGT.GaugeSystem.KogutSusskind.norm_gaugeMatter_mul_electric_sub_le`,
  `LGT.GaugeSystem.KogutSusskind.norm_magnetic_mul_gaugeMatter_sub_le` — the commutators
  `[H_{GM,i}, H_{GM,j}]`, `[H_M, H_{GM,i}]`, `[H_{GM,i}, H_E]` and `[H_B, H_{GM,i}]`.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_fermionic_le` — the first-order Trotter
  error of the fermionic Kogut–Susskind Hamiltonian by local counts.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace ProductFormula

section Commutator

variable {R : Type*} [NormedRing R]

/-- **The commutator of two sums of local terms, with shifted right terms.** If `f a` and `g b`
commute unless `r a b`, and `z b` commutes with every `f a`, then
`‖[∑_a f a, ∑_b g b]‖ ≤ ∑_a ∑_{b, r a b} 2 ‖f a‖ ‖g b - z b‖`. -/
theorem norm_sum_mul_sum_sub_le_of_sub {α β : Type*} (s : Finset α) (s' : Finset β) (f : α → R)
    (g z : β → R) (r : α → β → Prop) [∀ a b, Decidable (r a b)]
    (hz : ∀ a ∈ s, ∀ b ∈ s', Commute (f a) (z b))
    (hc : ∀ a ∈ s, ∀ b ∈ s', ¬r a b → Commute (f a) (g b)) :
    ‖(∑ a ∈ s, f a) * ∑ b ∈ s', g b - (∑ b ∈ s', g b) * ∑ a ∈ s, f a‖ ≤
      ∑ a ∈ s, ∑ b ∈ s' with r a b, 2 * ‖f a‖ * ‖g b - z b‖ := by
  have hZ : Commute (∑ a ∈ s, f a) (∑ b ∈ s', z b) :=
    Commute.sum_left _ _ _ fun a ha ↦ Commute.sum_right _ _ _ fun b hb ↦ hz a ha b hb
  have e : (∑ a ∈ s, f a) * ∑ b ∈ s', g b - (∑ b ∈ s', g b) * ∑ a ∈ s, f a =
      (∑ a ∈ s, f a) * ∑ b ∈ s', (g b - z b) - (∑ b ∈ s', (g b - z b)) * ∑ a ∈ s, f a := by
    rw [Finset.sum_sub_distrib, mul_sub, sub_mul, hZ.eq]; abel
  rw [e]
  exact norm_sum_mul_sum_sub_le s s' f (fun b ↦ g b - z b) r fun a ha b hb h ↦
    (hc a ha b hb h).sub_right (hz a ha b hb)

end Commutator

/-- A double sum over the pairs related by `r` is at most `κ` times the number of such pairs
when every term is at most `κ`. -/
theorem sum_sum_filter_le_mul_sum_card {α β : Type*} (s : Finset α) (s' : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] (F : α → β → ℝ) {κ : ℝ}
    (hF : ∀ a ∈ s, ∀ b ∈ s', r a b → F a b ≤ κ) :
    ∑ a ∈ s, ∑ b ∈ s' with r a b, F a b ≤ κ * ∑ a ∈ s, ((s'.filter (r a)).card : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  calc ∑ b ∈ s' with r a b, F a b ≤ (s'.filter (r a)).card • κ :=
        Finset.sum_le_card_nsmul _ _ _ fun b hb ↦ by
          rw [Finset.mem_filter] at hb
          exact hF a ha b hb.1 hb.2
    _ = κ * (s'.filter (r a)).card := by rw [nsmul_eq_mul, mul_comm]

/-- `2 x y ≤ 2 α β` for `0 ≤ x ≤ α` and `0 ≤ y ≤ β`. -/
theorem two_mul_mul_le_two_mul_mul {x y α β : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxα : x ≤ α)
    (hyβ : y ≤ β) : 2 * x * y ≤ 2 * α * β := by
  have := mul_le_mul hxα hyβ hy (hx.trans hxα)
  linarith

section Groups

variable {M : Type*} [AddCommMonoid M]

private theorem sum_filter_zero_lt' {p : ℕ} (g : Fin (p + 1) → M) :
    ∑ j with (0 : Fin (p + 1)) < j, g j = ∑ j : Fin p, g j.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_pos]

private theorem sum_filter_succ_lt' {p : ℕ} (i : Fin p) (g : Fin (p + 1) → M) :
    ∑ j with i.succ < j, g j = ∑ j with i < j, g j.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_lt_succ_iff]

/-- `∑_{x < q} (x² + x/2) = (q - 1) q (2q - 1)/6 + (q - 1) q/4`. -/
theorem sum_range_sq_add_half (q : ℕ) :
    ∑ x ∈ Finset.range q, ((x : ℝ) ^ 2 + x / 2) =
      ((q : ℝ) - 1) * q * (2 * q - 1) / 6 + ((q : ℝ) - 1) * q / 4 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

section Lie

variable {R : Type*} [Ring R]

/-- `[a, Σ_i f_i] = Σ_i [a, f_i]`. -/
theorem lie_finset_sum {ι : Type*} (a : R) (s : Finset ι) (f : ι → R) :
    ⁅a, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, f i⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

/-- `[Σ_i f_i, a] = Σ_i [f_i, a]`. -/
theorem finset_sum_lie {ι : Type*} (s : Finset ι) (f : ι → R) (a : R) :
    ⁅∑ i ∈ s, f i, a⁆ = ∑ i ∈ s, ⁅f i, a⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

end Lie

/-- The nested commutators of a family against the sums of its later members:
`∑_i (‖[[G_i, R_i], R_i]‖ + ½ ‖[[G_i, R_i], G_i]‖) ≤ γ ∑_{x < q} (x² + x/2)`,
`R_i = ∑_{j > i} G_j`, if every `‖[[G_i, G_j], G_l]‖` is at most `γ`. -/
theorem sum_norm_lie_lie_le {R : Type*} [NormedRing R] {q : ℕ} (A : Fin q → R) {γ : ℝ}
    (hγ : ∀ i j l, ‖⁅⁅A i, A j⁆, A l⁆‖ ≤ γ) :
    ∑ i, (‖⁅⁅A i, ∑ j with i < j, A j⁆, ∑ j with i < j, A j⁆‖ +
        ‖⁅⁅A i, ∑ j with i < j, A j⁆, A i⁆‖ / 2) ≤
      γ * ∑ x ∈ Finset.range q, ((x : ℝ) ^ 2 + x / 2) := by
  have hterm : ∀ i : Fin q, ‖⁅⁅A i, ∑ j with i < j, A j⁆, ∑ j with i < j, A j⁆‖ +
      ‖⁅⁅A i, ∑ j with i < j, A j⁆, A i⁆‖ / 2 ≤
        γ * ((((q - 1 - i : ℕ) : ℝ)) ^ 2 + ((q - 1 - i : ℕ) : ℝ) / 2) := by
    intro i
    set s := Finset.univ.filter fun j ↦ i < j with hs
    have hc : (s.card : ℝ) = ((q - 1 - i : ℕ) : ℝ) := by
      have : s = Finset.Ioi i := by ext; simp [hs]
      rw [this, Fin.card_Ioi]
    have h1 : ‖⁅⁅A i, ∑ j ∈ s, A j⁆, ∑ j ∈ s, A j⁆‖ ≤ s.card * s.card * γ := by
      simp only [lie_finset_sum, finset_sum_lie]
      calc ‖∑ l ∈ s, ∑ j ∈ s, ⁅⁅A i, A j⁆, A l⁆‖ ≤ ∑ l ∈ s, ∑ j ∈ s, ‖⁅⁅A i, A j⁆, A l⁆‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _l ∈ s, ∑ _j ∈ s, γ := Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦
            hγ i j l
        _ = s.card * s.card * γ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ‖⁅⁅A i, ∑ j ∈ s, A j⁆, A i⁆‖ ≤ s.card * γ := by
      simp only [lie_finset_sum, finset_sum_lie]
      calc ‖∑ j ∈ s, ⁅⁅A i, A j⁆, A i⁆‖ ≤ ∑ j ∈ s, ‖⁅⁅A i, A j⁆, A i⁆‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ s, γ := Finset.sum_le_sum fun j _ ↦ hγ i j i
        _ = s.card * γ := by simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← hc]
    nlinarith
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ (((q - 1 - i : ℕ) : ℝ)) ^ 2 +
    ((q - 1 - i : ℕ) : ℝ) / 2), ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_range] at hx
  congr 3 <;> omega

/-- `∑_{x < q} x = (q - 1) q/2`. -/
theorem sum_range_cast (q : ℕ) : ∑ x ∈ Finset.range q, (x : ℝ) = ((q : ℝ) - 1) * q / 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- `∑_i ∑_{j > i} ‖[G_i, G_j]‖ ≤ γ q(q - 1)/2` if every `‖[G_i, G_j]‖` is at most `γ`. -/
theorem sum_sum_norm_lie_le {R : Type*} [NormedRing R] {q : ℕ} (A : Fin q → R) {γ : ℝ}
    (hγ : ∀ i j, ‖⁅A i, A j⁆‖ ≤ γ) :
    ∑ i, ∑ j with i < j, ‖⁅A i, A j⁆‖ ≤ γ * (((q : ℝ) - 1) * q / 2) := by
  have hterm : ∀ i : Fin q, ∑ j with i < j, ‖⁅A i, A j⁆‖ ≤ γ * ((q - 1 - i : ℕ) : ℝ) := by
    intro i
    have hs : (Finset.univ.filter fun j ↦ i < j) = Finset.Ioi i := by ext; simp
    calc ∑ j with i < j, ‖⁅A i, A j⁆‖ ≤ ∑ j with i < j, γ :=
          Finset.sum_le_sum fun j _ ↦ hγ i j
      _ = γ * ((q - 1 - i : ℕ) : ℝ) := by
          rw [Finset.sum_const, hs, Fin.card_Ioi, nsmul_eq_mul, mul_comm]
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ ((q - 1 - i : ℕ) : ℝ)),
    ← Finset.sum_range_reflect, ← sum_range_cast]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_range] at hx
  congr 1
  omega

variable {n : Type*} [Fintype n] [DecidableEq n] {q : ℕ}

/-- **The first-order formula for the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}`**
(arXiv:1804.02082, `Trott`, line 560, and `Firstorder`, lines 536–540): for Hermitian matrices,
`‖𝒰(t) - 𝒰_N(t)‖ ≤ t²/(2N) Σ_{j<k} ‖[H_j, H_k]‖`, the sum over the pairs written out
group by group. -/
theorem norm_exp_sub_trotter_lgt_le (HB HE HM : Matrix n n ℂ) (HG : Fin q → Matrix n n ℂ)
    (hB : HB.IsHermitian) (hE : HE.IsHermitian) (hM : HM.IsHermitian)
    (hG : ∀ i, (HG i).IsHermitian) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (HB + HE + HM + ∑ i, HG i)) -
        (exp ((-Complex.I * (t / N : ℝ)) • HB) * exp ((-Complex.I * (t / N : ℝ)) • HE) *
          exp ((-Complex.I * (t / N : ℝ)) • HM) *
            (List.ofFn fun i ↦ exp ((-Complex.I * (t / N : ℝ)) • HG i)).prod) ^ N‖ ≤
      t ^ 2 / (2 * N) * (‖⁅HB, HE⁆‖ + ‖⁅HB, HM⁆‖ + ∑ i, ‖⁅HB, HG i⁆‖ + ‖⁅HE, HM⁆‖ +
        ∑ i, ‖⁅HE, HG i⁆‖ + ∑ i, ‖⁅HM, HG i⁆‖ + ∑ i, ∑ j with i < j, ‖⁅HG i, HG j⁆‖) := by
  have h := norm_exp_sub_trotter_le (Fin.cons HB (Fin.cons HE (Fin.cons HM HG)) :
    Fin (q + 3) → Matrix n n ℂ) (fun j ↦ Fin.cases hB (Fin.cases hE (Fin.cases hM hG)) j) t hN
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons,
    Fin.sum_univ_succ, sum_filter_zero_lt', sum_filter_succ_lt', ← Ring.lie_def] at h
  simpa only [add_assoc, mul_assoc] using h

/-- **The second-order formula for the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}`**
(arXiv:1804.02082, `ZweiteOrdnung` and `Secondorder`, lines 543–555), in the order
`H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}` used by the appendix (lines 1154–1182): for Hermitian
matrices the error is at most `|t|³/(12N²) Σ_k (‖[[H_k, R_k], R_k]‖ + ½ ‖[[H_k, R_k], H_k]‖)`,
`R_k` the sum of the later groups, written out group by group. -/
theorem norm_exp_sub_symmetricTrotter_lgt_le (HB HE HM : Matrix n n ℂ)
    (HG : Fin q → Matrix n n ℂ)
    (hB : HB.IsHermitian) (hE : HE.IsHermitian) (hM : HM.IsHermitian)
    (hG : ∀ i, (HG i).IsHermitian) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (HB + HE + HM + ∑ i, HG i)) -
        (exp ((-Complex.I * (t / (2 * N) : ℝ)) • HB) *
          exp ((-Complex.I * (t / (2 * N) : ℝ)) • HE) *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • HM) *
              (List.ofFn fun i ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • HG i)).prod *
          ((List.ofFn fun i ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • HG i)).reverse.prod *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • HM) *
              exp ((-Complex.I * (t / (2 * N) : ℝ)) • HE) *
                exp ((-Complex.I * (t / (2 * N) : ℝ)) • HB))) ^ N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) *
        (‖⁅⁅HB, HE + HM + ∑ i, HG i⁆, HE + HM + ∑ i, HG i⁆‖ +
          ‖⁅⁅HB, HE + HM + ∑ i, HG i⁆, HB⁆‖ / 2 +
          (‖⁅⁅HE, HM + ∑ i, HG i⁆, HM + ∑ i, HG i⁆‖ + ‖⁅⁅HE, HM + ∑ i, HG i⁆, HE⁆‖ / 2) +
          (‖⁅⁅HM, ∑ i, HG i⁆, ∑ i, HG i⁆‖ + ‖⁅⁅HM, ∑ i, HG i⁆, HM⁆‖ / 2) +
          ∑ i, (‖⁅⁅HG i, ∑ j with i < j, HG j⁆, ∑ j with i < j, HG j⁆‖ +
            ‖⁅⁅HG i, ∑ j with i < j, HG j⁆, HG i⁆‖ / 2)) := by
  have h := norm_exp_sub_symmetricTrotter_le (Fin.cons HB (Fin.cons HE (Fin.cons HM HG)) :
    Fin (q + 3) → Matrix n n ℂ) (fun j ↦ Fin.cases hB (Fin.cases hE (Fin.cases hM hG)) j) t hN
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons, List.reverse_cons,
    List.prod_append, List.prod_nil, mul_one, Fin.sum_univ_succ, sum_filter_zero_lt',
    sum_filter_succ_lt', ← Ring.lie_def] at h
  simpa only [add_assoc, mul_assoc] using h

/-- **The first-order formula when `H_M` commutes with `H_B` and `H_E`, and `H_B` with every
`H_{GM,i}`**, as in arXiv:1804.02082 (`firstordertrott`, lines 567–573): with
`‖[H_B, H_E]‖ ≤ a₁`, `Σ_i ‖[H_E, H_{GM,i}]‖ ≤ a₂`, `Σ_i ‖[H_M, H_{GM,i}]‖ ≤ a₃` and
`‖[H_{GM,i}, H_{GM,j}]‖ ≤ a₄`, the error is at most `t²/(2N) (a₁ + a₂ + a₃ + a₄ q(q - 1)/2)`.
The pairs `(H_E, H_{GM,i})` and `(H_M, H_{GM,i})` enter through the sums over `i` of their
commutators; the source writes the commutators with the whole `H_{GM}`. -/
theorem norm_exp_sub_trotter_lgt_le_of_commute (HB HE HM : Matrix n n ℂ)
    (HG : Fin q → Matrix n n ℂ)
    (hB : HB.IsHermitian) (hE : HE.IsHermitian) (hM : HM.IsHermitian)
    (hG : ∀ i, (HG i).IsHermitian) (hBM : Commute HB HM) (hEM : Commute HE HM)
    (hBG : ∀ i, Commute HB (HG i)) {a₁ a₂ a₃ a₄ : ℝ} (h₁ : ‖⁅HB, HE⁆‖ ≤ a₁)
    (h₂ : ∑ i, ‖⁅HE, HG i⁆‖ ≤ a₂) (h₃ : ∑ i, ‖⁅HM, HG i⁆‖ ≤ a₃)
    (h₄ : ∀ i j, ‖⁅HG i, HG j⁆‖ ≤ a₄) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (HB + HE + HM + ∑ i, HG i)) -
        (exp ((-Complex.I * (t / N : ℝ)) • HB) * exp ((-Complex.I * (t / N : ℝ)) • HE) *
          exp ((-Complex.I * (t / N : ℝ)) • HM) *
            (List.ofFn fun i ↦ exp ((-Complex.I * (t / N : ℝ)) • HG i)).prod) ^ N‖ ≤
      t ^ 2 / (2 * N) * (a₁ + a₂ + a₃ + a₄ * (((q : ℝ) - 1) * q / 2)) := by
  refine (norm_exp_sub_trotter_lgt_le HB HE HM HG hB hE hM hG t hN).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hBM' : ‖⁅HB, HM⁆‖ = 0 := by rw [(commute_iff_lie_eq).mp hBM, norm_zero]
  have hEM' : ‖⁅HE, HM⁆‖ = 0 := by rw [(commute_iff_lie_eq).mp hEM, norm_zero]
  have hBG' : ∑ i, ‖⁅HB, HG i⁆‖ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [(commute_iff_lie_eq).mp (hBG i), norm_zero]
  have := sum_sum_norm_lie_le HG h₄
  linarith

/-- **The second-order formula when `H_M` commutes with `H_B` and `H_E`, and `H_B` with every
`H_{GM,i}`.** With `G = Σ_i H_{GM,i}` and bounds `a₁, …, a₈` on the nested commutators
`[[H_B, H_E], H_E]`, `[[H_B, H_E], H_B]`, `[[H_B, H_E], G]`, `[[H_E, G], G]`, `[[H_E, G], H_E]`,
`[[H_E, G], H_M]`, `[[H_M, G], G]`, `[[H_M, G], H_M]`, and `‖[[H_{GM,i}, H_{GM,j}], H_{GM,l}]‖ ≤ γ`,
the error is at most `|t|³/(12N²) (a₁ + a₂/2 + a₃ + a₄ + a₅/2 + a₆ + a₇ + a₈/2 +
γ Σ_{x<q} (x² + x/2))`. The terms `a₃` and `a₆` are absent from the appendix of
arXiv:1804.02082 (lines 1157–1166). -/
theorem norm_exp_sub_symmetricTrotter_lgt_le_of_commute (HB HE HM : Matrix n n ℂ)
    (HG : Fin q → Matrix n n ℂ)
    (hB : HB.IsHermitian) (hE : HE.IsHermitian) (hM : HM.IsHermitian)
    (hG : ∀ i, (HG i).IsHermitian) (hBM : Commute HB HM) (hEM : Commute HE HM)
    (hBG : ∀ i, Commute HB (HG i)) {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ γ : ℝ}
    (h₁ : ‖⁅⁅HB, HE⁆, HE⁆‖ ≤ a₁) (h₂ : ‖⁅⁅HB, HE⁆, HB⁆‖ ≤ a₂)
    (h₃ : ‖⁅⁅HB, HE⁆, ∑ i, HG i⁆‖ ≤ a₃)
    (h₄ : ‖⁅⁅HE, ∑ i, HG i⁆, ∑ i, HG i⁆‖ ≤ a₄) (h₅ : ‖⁅⁅HE, ∑ i, HG i⁆, HE⁆‖ ≤ a₅)
    (h₆ : ‖⁅⁅HE, ∑ i, HG i⁆, HM⁆‖ ≤ a₆)
    (h₇ : ‖⁅⁅HM, ∑ i, HG i⁆, ∑ i, HG i⁆‖ ≤ a₇) (h₈ : ‖⁅⁅HM, ∑ i, HG i⁆, HM⁆‖ ≤ a₈)
    (hγ : ∀ i j l, ‖⁅⁅HG i, HG j⁆, HG l⁆‖ ≤ γ) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (HB + HE + HM + ∑ i, HG i)) -
        (exp ((-Complex.I * (t / (2 * N) : ℝ)) • HB) *
          exp ((-Complex.I * (t / (2 * N) : ℝ)) • HE) *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • HM) *
              (List.ofFn fun i ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • HG i)).prod *
          ((List.ofFn fun i ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • HG i)).reverse.prod *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • HM) *
              exp ((-Complex.I * (t / (2 * N) : ℝ)) • HE) *
                exp ((-Complex.I * (t / (2 * N) : ℝ)) • HB))) ^ N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * (a₁ + a₂ / 2 + a₃ + a₄ + a₅ / 2 + a₆ + a₇ + a₈ / 2 +
        γ * ∑ x ∈ Finset.range q, ((x : ℝ) ^ 2 + x / 2)) := by
  refine (norm_exp_sub_symmetricTrotter_lgt_le HB HE HM HG hB hE hM hG t hN).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set G := ∑ i, HG i
  have hBG' : Commute HB G := Commute.sum_right _ _ _ fun i _ ↦ hBG i
  have hMC : Commute HM ⁅HB, HE⁆ := by
    rw [Ring.lie_def]
    exact (hBM.symm.mul_right hEM.symm).sub_right (hEM.symm.mul_right hBM.symm)
  have eB : ⁅HB, HE + HM + G⁆ = ⁅HB, HE⁆ := by
    simp only [Ring.lie_def, mul_add, add_mul, hBM.eq, hBG'.eq]; abel
  have eB' : ⁅⁅HB, HE⁆, HE + HM + G⁆ = ⁅⁅HB, HE⁆, HE⁆ + ⁅⁅HB, HE⁆, G⁆ := by
    simp only [Ring.lie_def] at hMC ⊢
    simp only [mul_add, add_mul, hMC.eq]; abel
  have eE : ⁅HE, HM + G⁆ = ⁅HE, G⁆ := by
    simp only [Ring.lie_def, mul_add, add_mul, hEM.eq]; abel
  have eE' : ⁅⁅HE, G⁆, HM + G⁆ = ⁅⁅HE, G⁆, HM⁆ + ⁅⁅HE, G⁆, G⁆ := by
    simp only [Ring.lie_def, mul_add, add_mul]; abel
  rw [eB, eB', eE, eE']
  have k₁ := (norm_add_le (⁅⁅HB, HE⁆, HE⁆) (⁅⁅HB, HE⁆, G⁆)).trans (add_le_add h₁ h₃)
  have k₂ := (norm_add_le (⁅⁅HE, G⁆, HM⁆) (⁅⁅HE, G⁆, G⁆)).trans (add_le_add h₆ h₄)
  have k₃ := sum_norm_lie_lie_le HG hγ
  linarith

/-- **`firstordertrott` from the commutator bounds of the appendix, corrected.** On a lattice
in `d` dimensions with `2d` gauge–matter groups, the bounds of arXiv:1804.02082, Appendix
`App:error` (lines 1120, 1136, 1143 and 1150), with `lB, lE, lGM` for `λ_B, λ_E, λ_{GM}`, `m`
for `M`, `F` for `max_j |f(j)|`, `dU` for `d_U` and `Nl` for `𝒩_links`, give
`‖𝒰(t) - 𝒰_N(t)‖ ≤ t² d_U 𝒩_links/N (λ_B λ_E 4(d - 1) F + λ_{GM} λ_E F + M λ_{GM} +
λ_{GM}² (2d - 1)/2)`.

**Local fix (firstordertrott constant):** the source prints `λ_{GM}² (2d - 1)/4` (line 571);
the `d(2d - 1)` pairs of gauge–matter groups with the bound `λ_{GM}² (𝒩_links/d) d_U` of
line 1120 give `(2d - 1)/2`. The bounds on `[H_E, H_{GM}]` and `[H_M, H_{GM}]` are hypotheses on
the sums over the groups, which the first-order formula needs; the bound of line 1136 holds for
each group with `𝒩_links/(2d)` in place of `𝒩_links`. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`. -/
theorem norm_exp_sub_trotter_lgt_le_of_appendix {d : ℕ} (hd : 0 < d) (HB HE HM : Matrix n n ℂ)
    (HG : Fin (2 * d) → Matrix n n ℂ)
    (hB : HB.IsHermitian) (hE : HE.IsHermitian) (hM : HM.IsHermitian)
    (hG : ∀ i, (HG i).IsHermitian) (hBM : Commute HB HM) (hEM : Commute HE HM)
    (hBG : ∀ i, Commute HB (HG i)) {lB lE lGM m F dU Nl : ℝ}
    (h₁ : ‖⁅HB, HE⁆‖ ≤ lB * lE * Nl * (8 * (d - 1)) * F * dU)
    (h₂ : ∑ i, ‖⁅HE, HG i⁆‖ ≤ Nl * lGM * lE * F * 2 * dU)
    (h₃ : ∑ i, ‖⁅HM, HG i⁆‖ ≤ 2 * m * lGM * Nl * dU)
    (h₄ : ∀ i j, ‖⁅HG i, HG j⁆‖ ≤ lGM ^ 2 * (Nl / d) * dU) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (HB + HE + HM + ∑ i, HG i)) -
        (exp ((-Complex.I * (t / N : ℝ)) • HB) * exp ((-Complex.I * (t / N : ℝ)) • HE) *
          exp ((-Complex.I * (t / N : ℝ)) • HM) *
            (List.ofFn fun i ↦ exp ((-Complex.I * (t / N : ℝ)) • HG i)).prod) ^ N‖ ≤
      t ^ 2 * dU * Nl / N * (lB * lE * (4 * (d - 1)) * F + lGM * lE * F + m * lGM +
        lGM ^ 2 * ((2 * d - 1) / 2)) := by
  refine (norm_exp_sub_trotter_lgt_le_of_commute HB HE HM HG hB hE hM hG hBM hEM hBG h₁ h₂ h₃ h₄
    t hN).trans_eq ?_
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp
  ring

/-- **`secondordertrott` from the nested commutator bounds of the appendix.** With the bounds of
arXiv:1804.02082, Appendix `App:error` (lines 1158–1165 and 1171), in the notation of
`norm_exp_sub_trotter_lgt_le_of_appendix`, the second-order error is at most the right side of
`secondordertrott` (lines 579–586), with `|t|³` in place of `t³`, plus
`|t|³/(12N²) (a + b)`, where `a` and `b` bound `‖[[H_B, H_E], H_{GM}]‖` and
`‖[[H_E, H_{GM}], H_M]‖`. These two nested commutators occur in the second-order formula for the
order `H_B, H_E, H_M, H_{GM,i}` and are missing from the source; the arithmetic of
`secondordertrott` is otherwise exact. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`. -/
theorem norm_exp_sub_symmetricTrotter_lgt_le_of_appendix {d : ℕ} (hd : 0 < d)
    (HB HE HM : Matrix n n ℂ) (HG : Fin (2 * d) → Matrix n n ℂ)
    (hB : HB.IsHermitian) (hE : HE.IsHermitian) (hM : HM.IsHermitian)
    (hG : ∀ i, (HG i).IsHermitian) (hBM : Commute HB HM) (hEM : Commute HE HM)
    (hBG : ∀ i, Commute HB (HG i)) {lB lE lGM m F dU Nl a b : ℝ}
    (h₁ : ‖⁅⁅HB, HE⁆, HE⁆‖ ≤ lE ^ 2 * lB * F ^ 2 * Nl * (64 * (d - 1)) * dU)
    (h₂ : ‖⁅⁅HB, HE⁆, HB⁆‖ ≤ lE * lB ^ 2 * F * Nl * (64 * (d - 1) ^ 2) * dU ^ 2)
    (h₃ : ‖⁅⁅HB, HE⁆, ∑ i, HG i⁆‖ ≤ a)
    (h₄ : ‖⁅⁅HE, ∑ i, HG i⁆, ∑ i, HG i⁆‖ ≤
      lGM ^ 2 * lE * F * Nl * (2 * (2 * d - 1) + 1) * 4 * dU ^ 2)
    (h₅ : ‖⁅⁅HE, ∑ i, HG i⁆, HE⁆‖ ≤ lGM * lE ^ 2 * F ^ 2 * Nl * 4 * dU)
    (h₆ : ‖⁅⁅HE, ∑ i, HG i⁆, HM⁆‖ ≤ b)
    (h₇ : ‖⁅⁅HM, ∑ i, HG i⁆, ∑ i, HG i⁆‖ ≤ lGM ^ 2 * m * Nl * (8 * d) * dU)
    (h₈ : ‖⁅⁅HM, ∑ i, HG i⁆, HM⁆‖ ≤ 4 * lGM * m ^ 2 * Nl * dU)
    (hγ : ∀ i j l, ‖⁅⁅HG i, HG j⁆, HG l⁆‖ ≤ lGM ^ 3 * (Nl / d) * 2 * dU) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (HB + HE + HM + ∑ i, HG i)) -
        (exp ((-Complex.I * (t / (2 * N) : ℝ)) • HB) *
          exp ((-Complex.I * (t / (2 * N) : ℝ)) • HE) *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • HM) *
              (List.ofFn fun i ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • HG i)).prod *
          ((List.ofFn fun i ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • HG i)).reverse.prod *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • HM) *
              exp ((-Complex.I * (t / (2 * N) : ℝ)) • HE) *
                exp ((-Complex.I * (t / (2 * N) : ℝ)) • HB))) ^ N‖ ≤
      |t| ^ 3 * Nl * dU / (6 * N ^ 2) *
          (16 * lE * lB * F * (d - 1) * (2 * lE * F + lB * dU * (d - 1)) +
            lGM * lE * F * (2 * lGM * dU * (2 * (2 * d - 1) + 1) + lE * F) +
            lGM * m * (4 * d * lGM + m) + lGM ^ 3 * (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2)) +
        |t| ^ 3 / (12 * N ^ 2) * (a + b) := by
  refine (norm_exp_sub_symmetricTrotter_lgt_le_of_commute HB HE HM HG hB hE hM hG hBM hEM hBG
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hγ t hN).trans_eq ?_
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [sum_range_sq_add_half]
  push_cast
  field_simp
  ring

end Groups

end ProductFormula

namespace LGT

namespace GaugeSystem

section Commute

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- Operators localized on disjoint sets of vertices and disjoint sets of links commute. -/
theorem commute_of_mem_region_of_disjoint {Vs Vs' : Finset V} {Es Es' : Finset E}
    (hV : Disjoint Vs Vs') (hE : Disjoint Es Es') {a b : 𝒜} (ha : a ∈ S.region Vs Es)
    (hb : b ∈ S.region Vs' Es') : Commute a b :=
  S.siteAlgebras.commute_of_mem_region_of_disjoint (by
    rw [Finset.disjoint_left]
    rintro (v | e) h h'
    · simp only [Finset.inl_mem_disjSum] at h h'
      exact Finset.disjoint_left.mp hV h h'
    · simp only [Finset.inr_mem_disjSum] at h h'
      exact Finset.disjoint_left.mp hE h h') ha hb

/-- Entries of the Wilson lines of link-disjoint paths commute. -/
theorem commute_wilsonLine_apply_of_disjoint [DecidableEq E] {x y x' y' : V} {p : Λ.Path x y}
    {q : Λ.Path x' y'} (h : Disjoint p.links q.links) (i j k l : n) :
    Commute (S.wilsonLine p i j) (S.wilsonLine q k l) :=
  S.commute_of_mem_region_of_disjoint (Vs := ∅) (Vs' := ∅) (Finset.disjoint_empty_left _) h
    (S.wilsonLine_apply_mem_region p subset_rfl i j)
    (S.wilsonLine_apply_mem_region q subset_rfl k l)

/-- An operator of a link outside a path commutes with the entries of its Wilson line. -/
theorem commute_linkEmb_wilsonLine_apply [DecidableEq E] {e : E} (a : AL e) {x y : V}
    {p : Λ.Path x y} (he : e ∉ p.links) (i j : n) :
    Commute (S.linkEmb e a) (S.wilsonLine p i j) :=
  S.commute_of_mem_region_of_disjoint (Vs := ∅) (Vs' := ∅) (Finset.disjoint_empty_left _)
    (Finset.disjoint_singleton_left.mpr he)
    (S.linkEmb_mem_region (Finset.mem_singleton_self e) a)
    (S.wilsonLine_apply_mem_region p subset_rfl i j)

variable (τ : ∀ v, AM v)

theorem commute_wilsonLine_jwStringOn {x y : V} (p : Λ.Path x y) (i j : n) (s : Finset V) :
    Commute (S.wilsonLine p i j) (S.jwStringOn τ s) :=
  Finset.noncommProd_commute _ _ _ _ fun l _ ↦
    (S.commute_matterEmb_wilsonLine l (τ l) p i j).symm

variable [LinearOrder V] [Fintype V]

theorem commute_linkEmb_jwCreation (e : E) (a : AL e) (x : V) (c : n) :
    Commute (S.linkEmb e a) (S.jwCreation τ x c) :=
  (S.commute_linkEmb_jwString τ a x).mul_right (S.link_matter_commute e x a _)

theorem commute_linkEmb_jwAnnihilation (e : E) (a : AL e) (y : V) (c : n) :
    Commute (S.linkEmb e a) (S.jwAnnihilation τ y c) :=
  (S.commute_linkEmb_jwString τ a y).mul_right (S.link_matter_commute e y a _)

theorem commute_wilsonLine_jwCreation {x y : V} (p : Λ.Path x y) (i j : n) (z : V) (c : n) :
    Commute (S.wilsonLine p i j) (S.jwCreation τ z c) :=
  (S.commute_wilsonLine_jwStringOn τ p i j _).mul_right
    (S.commute_matterEmb_wilsonLine z _ p i j).symm

theorem commute_wilsonLine_jwAnnihilation {x y : V} (p : Λ.Path x y) (i j : n) (z : V)
    (c : n) : Commute (S.wilsonLine p i j) (S.jwAnnihilation τ z c) :=
  (S.commute_wilsonLine_jwStringOn τ p i j _).mul_right
    (S.commute_matterEmb_wilsonLine z _ p i j).symm

theorem commute_matterEmb_jwCreation {N : ∀ v, AM v} (hN : ∀ v, Commute (N v) (τ v)) {v x : V}
    (hx : v ≠ x) (c : n) : Commute (S.matterEmb v (N v)) (S.jwCreation τ x c) :=
  (S.commute_matterEmb_jwStringOn τ N hN v _).mul_right (S.matter_commute hx _ _)

theorem commute_matterEmb_jwAnnihilation {N : ∀ v, AM v} (hN : ∀ v, Commute (N v) (τ v))
    {v y : V} (hy : v ≠ y) (c : n) : Commute (S.matterEmb v (N v)) (S.jwAnnihilation τ y c) :=
  (S.commute_matterEmb_jwStringOn τ N hN v _).mul_right (S.matter_commute hy _ _)

/-- The fermionic hopping term as a double sum `Σ_{ab} ψ†_{x a} W(p)_{ab} ψ_{y b}`. -/
theorem fermionHopping_eq_sum {x y : V} (p : Λ.Path x y) :
    S.fermionHopping τ p = ∑ a, ∑ b,
      S.jwCreation τ x a * (S.wilsonLine p a b * S.jwAnnihilation τ y b) := by
  simp only [fermionHopping, dotProduct, mulVec, Finset.mul_sum]

/-- An operator commuting with the global multiplets at the end points of a path and with the
entries of its Wilson line commutes with the fermionic hopping term. -/
theorem commute_fermionHopping_of_forall {Z : 𝒜} {x y : V} {p : Λ.Path x y}
    (h₁ : ∀ a, Commute Z (S.jwCreation τ x a)) (h₂ : ∀ a b, Commute Z (S.wilsonLine p a b))
    (h₃ : ∀ b, Commute Z (S.jwAnnihilation τ y b)) : Commute Z (S.fermionHopping τ p) := by
  rw [fermionHopping_eq_sum]
  exact Commute.sum_right _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦
    (h₁ a).mul_right ((h₂ a b).mul_right (h₃ b))

/-- An operator of a link outside a path commutes with the fermionic hopping term along it. -/
theorem commute_linkEmb_fermionHopping [DecidableEq E] {e : E} (a : AL e) {x y : V} {p : Λ.Path x y}
    (he : e ∉ p.links) : Commute (S.linkEmb e a) (S.fermionHopping τ p) :=
  S.commute_fermionHopping_of_forall τ (S.commute_linkEmb_jwCreation τ e a x)
    (S.commute_linkEmb_wilsonLine_apply a he) (S.commute_linkEmb_jwAnnihilation τ e a y)

/-- A family of vertex operators commuting with the string elements: the operator of a vertex
other than the end points commutes with the fermionic hopping term. -/
theorem commute_matterEmb_fermionHopping {N : ∀ v, AM v} (hN : ∀ v, Commute (N v) (τ v))
    {v x y : V} (hx : v ≠ x) (hy : v ≠ y) (p : Λ.Path x y) :
    Commute (S.matterEmb v (N v)) (S.fermionHopping τ p) :=
  S.commute_fermionHopping_of_forall τ (S.commute_matterEmb_jwCreation τ hN hx)
    (S.commute_matterEmb_wilsonLine v _ p) (S.commute_matterEmb_jwAnnihilation τ hN hy)

/-- The Wilson loop of a closed path commutes with the fermionic hopping term along a path
sharing no link with it. -/
theorem commute_wilsonLoop_fermionHopping [DecidableEq E] {z : V} (l : Λ.Path z z) {x y : V}
    (p : Λ.Path x y) (h : Disjoint l.links p.links) :
    Commute (S.wilsonLoop l) (S.fermionHopping τ p) := by
  unfold wilsonLoop Matrix.trace
  exact S.commute_fermionHopping_of_forall τ
    (fun a ↦ Commute.sum_left _ _ _ fun i _ ↦ S.commute_wilsonLine_jwCreation τ l i i x a)
    (fun a b ↦ Commute.sum_left _ _ _ fun i _ ↦
      S.commute_wilsonLine_apply_of_disjoint h i i a b)
    (fun b ↦ Commute.sum_left _ _ _ fun i _ ↦ S.commute_wilsonLine_jwAnnihilation τ l i i y b)

omit [LinearOrder V] [Fintype V] in
private theorem commute_mul_mul_of_anticomm {P A W B : 𝒜} (hA : P * A = -(A * P))
    (hW : Commute P W) (hB : P * B = -(B * P)) : Commute P (A * (W * B)) := by
  calc P * (A * (W * B)) = P * A * W * B := by noncomm_ring
    _ = -(A * (P * W) * B) := by rw [hA]; noncomm_ring
    _ = -(A * W * (P * B)) := by rw [hW.eq]; noncomm_ring
    _ = A * (W * B) * P := by rw [hB]; noncomm_ring

/-- An odd operator at a vertex other than the end points of a path commutes with every term
`ψ†_{x' c} W(q)_{cd} ψ_{y' d}` of the fermionic hopping term along it. -/
private theorem commute_jw_hopTerm (hτ : ∀ v, (S.matter v).IsJWString (τ v)) {x : V}
    {X : AM x} (hX : τ x * X = -(X * τ x)) {x' y' : V} (hx : x ≠ x') (hy : x ≠ y')
    (q : Λ.Path x' y') (c d : n) :
    Commute (S.jwString τ x * S.matterEmb x X)
      (S.jwCreation τ x' c * (S.wilsonLine q c d * S.jwAnnihilation τ y' d)) := by
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hτ v).mul_self
  refine commute_mul_mul_of_anticomm
    (eq_neg_of_add_eq_zero_left (S.jw_anticomm τ hτ2 hx X _ hX ((hτ x').anticomm_ψdag c)))
    ?_ (eq_neg_of_add_eq_zero_left (S.jw_anticomm τ hτ2 hy X _ hX ((hτ y').anticomm_ψ d)))
  exact ((S.commute_wilsonLine_jwStringOn τ q c d _).mul_right
    (S.commute_matterEmb_wilsonLine x X q c d).symm).symm

/-- **Fermionic hopping terms with disjoint end points and link-disjoint paths commute.** -/
theorem commute_fermionHopping_fermionHopping [DecidableEq E]
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) {x y x' y' : V} (p : Λ.Path x y)
    (q : Λ.Path x' y')
    (hV : Disjoint ({x, y} : Finset V) {x', y'}) (hL : Disjoint p.links q.links) :
    Commute (S.fermionHopping τ p) (S.fermionHopping τ q) := by
  have hx : x ∉ ({x', y'} : Finset V) := Finset.disjoint_left.mp hV (by simp)
  have hy : y ∉ ({x', y'} : Finset V) := Finset.disjoint_left.mp hV (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
  rw [S.fermionHopping_eq_sum τ p, S.fermionHopping_eq_sum τ q]
  refine Commute.sum_left _ _ _ fun a _ ↦ Commute.sum_left _ _ _ fun b _ ↦
    Commute.sum_right _ _ _ fun c _ ↦ Commute.sum_right _ _ _ fun d _ ↦ ?_
  refine Commute.mul_left (S.commute_jw_hopTerm τ hτ ((hτ x).anticomm_ψdag a) hx.1 hx.2 q c d)
    (Commute.mul_left ?_ (S.commute_jw_hopTerm τ hτ ((hτ y).anticomm_ψ b) hy.1 hy.2 q c d))
  exact (S.commute_wilsonLine_jwCreation τ p a b x' c).mul_right
    ((S.commute_wilsonLine_apply_of_disjoint hL a b c d).mul_right
      (S.commute_wilsonLine_jwAnnihilation τ p a b y' d))

end Commute


namespace KogutSusskind

section Bonds

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  (K : S.KogutSusskind P H) [LinearOrder V] [Fintype V] (τ : ∀ v, AM v) [Fintype H]
  {L : Type*} (grp : H → L) [DecidableEq L]

/-- The hopping term of a bond `l`: the sum of the fermionic hopping terms `h` with
`grp h = l`, for instance a hop and its reverse, which together form `ψ†_x U ψ_y + H.c.`. -/
def bondTerm (l : L) : 𝒜 :=
  ∑ h with grp h = l, K.hopCoupling h • S.fermionHopping τ (K.hop h).2.2

/-- The links of the paths of the hopping terms of a bond. -/
def bondLinks [DecidableEq E] (l : L) : Finset E :=
  (Finset.univ.filter fun h ↦ grp h = l).biUnion fun h ↦ (K.hop h).2.2.links

/-- The end points of the hopping terms of a bond. -/
def bondVertices (l : L) : Finset V :=
  (Finset.univ.filter fun h ↦ grp h = l).biUnion fun h ↦ {(K.hop h).1, (K.hop h).2.1}

/-- The gauge–matter Hamiltonian `H_{GM,i}` of the class `i`: the sum of the hopping terms of
the bonds `l` with `cls l = i`. arXiv:1804.02082, line 401 and `Trott` (line 560). -/
def gaugeMatter [Fintype L] {ι : Type*} [DecidableEq ι] (cls : L → ι) (i : ι) : 𝒜 :=
  ∑ l with cls l = i, K.bondTerm τ grp l

/-- The gauge–matter Hamiltonians of the classes add up to the sum of the hopping terms. -/
theorem sum_gaugeMatter [Fintype L] {ι : Type*} [Fintype ι] [DecidableEq ι] (cls : L → ι) :
    ∑ i, K.gaugeMatter τ grp cls i = ∑ h, K.hopCoupling h • S.fermionHopping τ (K.hop h).2.2 := by
  simp only [gaugeMatter, bondTerm]
  rw [Finset.sum_fiberwise Finset.univ cls, Finset.sum_fiberwise Finset.univ grp]

variable {K τ grp}

theorem commute_bondTerm_of_forall {Z : 𝒜} {l : L}
    (h : ∀ h, grp h = l → Commute Z (S.fermionHopping τ (K.hop h).2.2)) :
    Commute Z (K.bondTerm τ grp l) :=
  Commute.sum_right _ _ _ fun h' hh ↦ (h h' (Finset.mem_filter.mp hh).2).smul_right _

omit [LinearOrder V] [Fintype V] in
theorem mem_bondLinks [DecidableEq E] {h : H} {l : L} (hl : grp h = l) {e : E}
    (he : e ∈ (K.hop h).2.2.links) : e ∈ K.bondLinks grp l :=
  Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, he⟩

omit [Fintype V] in
theorem mem_bondVertices_fst {h : H} {l : L} (hl : grp h = l) :
    (K.hop h).1 ∈ K.bondVertices grp l :=
  Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, by simp⟩

omit [Fintype V] in
theorem mem_bondVertices_snd {h : H} {l : L} (hl : grp h = l) :
    (K.hop h).2.1 ∈ K.bondVertices grp l :=
  Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, by simp⟩

/-- An operator of a link outside the paths of a bond commutes with its hopping term. -/
theorem commute_linkEmb_bondTerm [DecidableEq E] {e : E} (a : AL e) {l : L}
    (he : e ∉ K.bondLinks grp l) : Commute (S.linkEmb e a) (K.bondTerm τ grp l) :=
  commute_bondTerm_of_forall fun _ hl ↦
    S.commute_linkEmb_fermionHopping τ a fun he' ↦ he (mem_bondLinks hl he')

/-- The mass operator of a vertex other than the end points of a bond commutes with its
hopping term, when the mass operators commute with the string elements. -/
theorem commute_mass_bondTerm (hM : ∀ v, Commute (K.mass v) (τ v)) {v : V} {l : L}
    (hv : v ∉ K.bondVertices grp l) :
    Commute (S.matterEmb v (K.mass v)) (K.bondTerm τ grp l) :=
  commute_bondTerm_of_forall fun h hl ↦
    S.commute_matterEmb_fermionHopping τ hM (by rintro rfl; exact hv (mem_bondVertices_fst hl))
      (by rintro rfl; exact hv (mem_bondVertices_snd hl)) _

/-- A Wilson loop sharing no link with the paths of a bond commutes with its hopping term. -/
theorem commute_wilsonLoop_bondTerm [DecidableEq E] {z : V} (q : Λ.Path z z) {l : L}
    (hq : Disjoint q.links (K.bondLinks grp l)) :
    Commute (S.wilsonLoop q) (K.bondTerm τ grp l) :=
  commute_bondTerm_of_forall fun _ hl ↦
    S.commute_wilsonLoop_fermionHopping τ q _ (Finset.disjoint_left.mpr fun _ he he' ↦
      Finset.disjoint_left.mp hq he (mem_bondLinks hl he'))

/-- **Bonds with disjoint end points and disjoint links commute.** -/
theorem commute_bondTerm_bondTerm [DecidableEq E] (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    {l l' : L} (hV : Disjoint (K.bondVertices grp l) (K.bondVertices grp l'))
    (hL : Disjoint (K.bondLinks grp l) (K.bondLinks grp l')) :
    Commute (K.bondTerm τ grp l) (K.bondTerm τ grp l') :=
  Commute.sum_left _ _ _ fun h hh ↦ (commute_bondTerm_of_forall fun h' hl' ↦
    S.commute_fermionHopping_fermionHopping τ hτ _ _ (by
      have hl := (Finset.mem_filter.mp hh).2
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
      refine Finset.disjoint_left.mp hV (?_ : v ∈ K.bondVertices grp l) (?_ : v ∈ _)
      · rcases hv with rfl | rfl
        exacts [mem_bondVertices_fst hl, mem_bondVertices_snd hl]
      · rcases hv' with rfl | rfl
        exacts [mem_bondVertices_fst hl', mem_bondVertices_snd hl'])
      (Finset.disjoint_left.mpr fun _ he he' ↦ Finset.disjoint_left.mp hL
        (mem_bondLinks (Finset.mem_filter.mp hh).2 he) (mem_bondLinks hl' he'))).smul_left _

end Bonds


section Normed

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [NormedRing 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  {P H : Type*} {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
  [Fintype H] {L : Type*} {grp : H → L} [DecidableEq L] [Fintype L] {ι : Type*} [DecidableEq ι]
  (cls : L → ι) [DecidableEq E]

/-- **The commutator of two gauge–matter Hamiltonians**, `‖[H_{GM,i}, H_{GM,j}]‖`. If every bond
term has norm at most `η`, then `‖[H_{GM,i}, H_{GM,j}]‖ ≤ 2 η² ∑_l #{l'}`, the sum over the
bonds `l` of the class `i` of the number of bonds `l'` of the class `j` sharing an end point or
a link with `l`. arXiv:1804.02082, Appendix `App:error`, lines 1104–1122, where the source
bounds the commutator by `λ_{GM}² (𝒩_links/d) d_U`. -/
theorem norm_gaugeMatter_mul_gaugeMatter_sub_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    {η : ℝ} (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η) (i j : ι) :
    ‖K.gaugeMatter τ grp cls i * K.gaugeMatter τ grp cls j -
        K.gaugeMatter τ grp cls j * K.gaugeMatter τ grp cls i‖ ≤
      2 * η ^ 2 * ∑ l with cls l = i, ((Finset.univ.filter fun l' ↦ cls l' = j ∧
        (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
          ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l'))).card : ℝ) := by
  refine (ProductFormula.norm_sum_mul_sum_sub_le _ _ _ _ (fun l l' ↦
    ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
      ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l')) fun l _ l' _ h ↦ ?_).trans ?_
  · rw [not_or, not_not, not_not] at h
    exact commute_bondTerm_bondTerm hτ h.1 h.2
  refine (ProductFormula.sum_sum_filter_le_mul_sum_card _ _ _ _ fun l _ l' _ _ ↦
    ProductFormula.two_mul_mul_le_two_mul_mul (norm_nonneg _) (norm_nonneg _) (hη l)
      (hη l')).trans_eq ?_
  simp only [Finset.filter_filter, sq, mul_assoc]

omit [DecidableEq E] in
/-- **The commutator of the mass and gauge–matter Hamiltonians**, `‖[H_M, H_{GM,i}]‖`, in the
sharper form allowed by a shift of the mass terms. If the mass operators commute with the string
elements, `‖M_v - c_v‖ ≤ μ` for scalars `c_v` and every bond term has norm at most `η`, then
`‖[H_M, H_{GM,i}]‖ ≤ 2 η μ ∑_l #(end points of l)` over the bonds of the class `i`.
For a staggered mass `± M n_v` with `n_v` of spectrum `{0, 1}`, `c_v = ± M/2` gives `μ = M/2`,
and with two end points per bond the bound is `2 M η` per bond: the bound
`‖[H_M, H_{GM,i}]‖ ≤ 2 M λ_{GM} d_U` per link of arXiv:1804.02082, lines 1125–1138, for
`η = λ_{GM} d_U`. The naive bound `2 ‖M_v‖ ‖h‖` would give `4 M η`. -/
theorem norm_mass_mul_gaugeMatter_sub_le (hM : ∀ v, Commute (K.mass v) (τ v)) (c : V → 𝕜)
    {μ η : ℝ} (hμ : ∀ v, ‖S.matterEmb v (K.mass v) - algebraMap 𝕜 𝒜 (c v)‖ ≤ μ)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η) (i : ι) :
    ‖(∑ v, S.matterEmb v (K.mass v)) * K.gaugeMatter τ grp cls i -
        K.gaugeMatter τ grp cls i * ∑ v, S.matterEmb v (K.mass v)‖ ≤
      2 * η * μ * ∑ l with cls l = i, ((K.bondVertices grp l).card : ℝ) := by
  rw [norm_sub_rev]
  refine (ProductFormula.norm_sum_mul_sum_sub_le_of_sub _ _ _ _ (fun v ↦ algebraMap 𝕜 𝒜 (c v))
    (fun l v ↦ v ∈ K.bondVertices grp l) (fun _ _ _ _ ↦ Algebra.commute_algebraMap_right _ _)
    fun l _ v _ hv ↦ (commute_mass_bondTerm hM hv).symm).trans ?_
  refine (ProductFormula.sum_sum_filter_le_mul_sum_card _ _ _ _ fun l _ v _ _ ↦
    ProductFormula.two_mul_mul_le_two_mul_mul (norm_nonneg _) (norm_nonneg _) (hη l)
      (hμ v)).trans_eq ?_
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **The commutator of a gauge–matter and the electric Hamiltonian**,
`‖[H_{GM,i}, H_E]‖ ≤ 2 η ε ∑_l #(links of l)` over the bonds of the class `i`, if
`‖h_E(e)‖ ≤ ε` and every bond term has norm at most `η`. Summed over the classes, with one link
per bond, `ε = λ_E max_j |f(j)|` and `η = λ_{GM} d_U`, this is the bound
`‖[H_{GM}, H_E]‖ ≤ 2 𝒩_links λ_{GM} λ_E max_j |f(j)| d_U` of arXiv:1804.02082, lines 1139–1145. -/
theorem norm_gaugeMatter_mul_electric_sub_le [Fintype E] {ε η : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε) (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η) (i : ι) :
    ‖K.gaugeMatter τ grp cls i * S.electric K.electric -
        S.electric K.electric * K.gaugeMatter τ grp cls i‖ ≤
      2 * η * ε * ∑ l with cls l = i, ((K.bondLinks grp l).card : ℝ) := by
  refine (ProductFormula.norm_sum_mul_sum_sub_le _ _ _ (fun e ↦ S.linkEmb e (K.electric e))
    (fun l e ↦ e ∈ K.bondLinks grp l) fun l _ e _ he ↦
      (commute_linkEmb_bondTerm _ he).symm).trans ?_
  refine (ProductFormula.sum_sum_filter_le_mul_sum_card _ _ _ _ fun l _ e _ _ ↦
    ProductFormula.two_mul_mul_le_two_mul_mul (norm_nonneg _) (norm_nonneg _) (hη l)
      (hE e)).trans_eq ?_
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **The commutator of the magnetic and a gauge–matter Hamiltonian**,
`‖[H_B, H_{GM,i}]‖ ≤ 2 η β ∑_l #{p}`, the sum over the bonds `l` of the class `i` of the number
of plaquettes sharing a link with `l`, if every magnetic term has norm at most `β` and every bond
term norm at most `η`. The source does not list this commutator (arXiv:1804.02082,
`firstordertrott`, lines 567–573): with link operators in the group element basis the entries
of all link variables commute and so do `H_B` and `H_{GM}`; a link algebra of this library need
not have that property. -/
theorem norm_magnetic_mul_gaugeMatter_sub_le [Fintype P] {β η : ℝ}
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η) (i : ι) :
    ‖(∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) * K.gaugeMatter τ grp cls i -
        K.gaugeMatter τ grp cls i * ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤
      2 * η * β * ∑ l with cls l = i, ((Finset.univ.filter fun p ↦
        ¬Disjoint (K.plaquette p).2.links (K.bondLinks grp l)).card : ℝ) := by
  rw [norm_sub_rev]
  refine (ProductFormula.norm_sum_mul_sum_sub_le _ _ _ _
    (fun l p ↦ ¬Disjoint (K.plaquette p).2.links (K.bondLinks grp l)) fun l _ p _ hp ↦
      ((commute_wilsonLoop_bondTerm _ (not_not.mp hp)).symm.smul_right _)).trans ?_
  exact (ProductFormula.sum_sum_filter_le_mul_sum_card _ _ _ _ fun l _ p _ _ ↦
    ProductFormula.two_mul_mul_le_two_mul_mul (norm_nonneg _) (norm_nonneg _) (hη l) (hB p))

end Normed

section Matrix

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {m : Type*} [Fintype m] [DecidableEq m] {S : GaugeSystem Λ D AL AM (Matrix m m ℂ)}
  {P H : Type*} {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
  [Fintype H] [Fintype E] [Fintype P] [DecidableEq E] {L : Type*} {grp : H → L} [DecidableEq L]
  [Fintype L] {q : ℕ} (cls : L → Fin q)

/-- **The first-order Trotter error of the Kogut–Susskind Hamiltonian with fermionic matter**,
split as `H_B + H_E + H_M + Σ_i H_{GM,i}` (arXiv:1804.02082, `Trott`, line 560). For matrices,
with the bounds `‖h_E(e)‖ ≤ ε`, `‖β_p tr W(p)‖ ≤ β`, `‖M_v - c_v‖ ≤ μ` and `‖h_l‖ ≤ η` on the
local terms, string elements making the global fermions anticommute and mass operators
commuting with them, the error of `𝒰_N(t) = (e^{-iH_B t/N} e^{-iH_E t/N} e^{-iH_M t/N}
∏_i e^{-iH_{GM,i} t/N})^N` is at most `t²/(2N)` times
`2εβ #(link, plaquette) + 2ηβ #(bond, plaquette) + 2ηε #(bond, link) + 2ημ #(bond, end point)
+ 2η² Σ_{i<j} #(bonds of classes i and j that meet)`, each count over the pairs sharing a link
or a vertex. The commutators `[H_B, H_M]` and `[H_E, H_M]` vanish. This is `firstordertrott`
(lines 567–573) with the commutators of the appendix (lines 1103–1152) replaced by these local
counts; the pairs `(H_B, H_{GM,i})`, absent from the source, are counted as well. -/
theorem norm_exp_sub_trotter_fermionic_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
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
        (exp ((-Complex.I * (t / N : ℝ)) •
            ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) *
          exp ((-Complex.I * (t / N : ℝ)) • S.electric K.electric) *
          exp ((-Complex.I * (t / N : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
          (List.ofFn fun i ↦ exp ((-Complex.I * (t / N : ℝ)) • K.gaugeMatter τ grp cls i)).prod) ^
            N‖ ≤
      t ^ 2 / (2 * N) *
        (2 * ε * β * ∑ e, ((Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) +
          2 * η * β * ∑ l, ((Finset.univ.filter fun p ↦
            ¬Disjoint (K.plaquette p).2.links (K.bondLinks grp l)).card : ℝ) +
          2 * η * ε * ∑ l, ((K.bondLinks grp l).card : ℝ) +
          2 * η * μ * ∑ l, ((K.bondVertices grp l).card : ℝ) +
          2 * η ^ 2 * ∑ i, ∑ j with i < j, ∑ l with cls l = i,
            ((Finset.univ.filter fun l' ↦ cls l' = j ∧
              (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
                ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l'))).card : ℝ)) := by
  set HB := ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2
  set HM := ∑ v, S.matterEmb v (K.mass v)
  have hH : K.fermionicHamiltonian τ =
      HB + S.electric K.electric + HM + ∑ i, K.gaugeMatter τ grp cls i := by
    rw [fermionicHamiltonian_eq, K.sum_gaugeMatter τ grp cls, GaugeSystem.electric]
    abel
  rw [hH]
  refine (ProductFormula.norm_exp_sub_trotter_lgt_le _ _ _ _ hHB hHE hHM hHG t hN).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hBM : ⁅HB, HM⁆ = 0 := by
    refine commute_iff_lie_eq.mp (Commute.sum_left _ _ _ fun p _ ↦
      Commute.sum_right _ _ _ fun v _ ↦ Commute.smul_left ?_ _)
    unfold wilsonLoop Matrix.trace
    exact Commute.sum_left _ _ _ fun i _ ↦ (S.commute_matterEmb_wilsonLine v _ _ i i).symm
  have hEM : ⁅S.electric K.electric, HM⁆ = 0 :=
    commute_iff_lie_eq.mp (Commute.sum_left _ _ _ fun e _ ↦
      Commute.sum_right _ _ _ fun v _ ↦ S.link_matter_commute e v _ _)
  have k₁ : ‖⁅HB, S.electric K.electric⁆‖ ≤
      2 * ε * β * ∑ e, ((Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) := by
    rw [Ring.lie_def, norm_sub_rev]
    exact K.norm_electric_mul_magnetic_sub_le hE hB
  have k₃ : ∑ i, ‖⁅HB, K.gaugeMatter τ grp cls i⁆‖ ≤ 2 * η * β * ∑ l,
      ((Finset.univ.filter fun p ↦ ¬Disjoint (K.plaquette p).2.links (K.bondLinks grp l)).card :
        ℝ) := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, Finset.sum_fiberwise Finset.univ cls])
    rw [Ring.lie_def]
    exact norm_magnetic_mul_gaugeMatter_sub_le cls hB hη i
  have k₅ : ∑ i, ‖⁅S.electric K.electric, K.gaugeMatter τ grp cls i⁆‖ ≤
      2 * η * ε * ∑ l, ((K.bondLinks grp l).card : ℝ) := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, Finset.sum_fiberwise Finset.univ cls])
    rw [Ring.lie_def, norm_sub_rev]
    exact norm_gaugeMatter_mul_electric_sub_le cls hE hη i
  have k₆ : ∑ i, ‖⁅HM, K.gaugeMatter τ grp cls i⁆‖ ≤
      2 * η * μ * ∑ l, ((K.bondVertices grp l).card : ℝ) := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, Finset.sum_fiberwise Finset.univ cls])
    rw [Ring.lie_def]
    exact norm_mass_mul_gaugeMatter_sub_le cls hM c hμ hη i
  have k₇ : ∑ i, ∑ j with i < j, ‖⁅K.gaugeMatter τ grp cls i, K.gaugeMatter τ grp cls j⁆‖ ≤
      2 * η ^ 2 * ∑ i, ∑ j with i < j, ∑ l with cls l = i,
        ((Finset.univ.filter fun l' ↦ cls l' = j ∧
          (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
            ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l'))).card : ℝ) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [Ring.lie_def, ← Finset.mul_sum]
    exact norm_gaugeMatter_mul_gaugeMatter_sub_le cls hτ hη i j
  rw [hBM, hEM, norm_zero]
  linarith

end Matrix

end KogutSusskind

end GaugeSystem

end LGT
