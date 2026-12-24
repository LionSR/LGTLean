/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.ChargeSteps

/-!
# Trotter errors for a quadratic energy of charges

Let `H = D + ∑_a T_a` on the square-summable functions of a set of configurations, with

`D = ∑_i (a_i (q_i - b_i)² + e_i)`, `a_i ≥ 0`,

for real functions `q_i` of the configurations, the charges, bounded or not, and bounded symmetric
terms `T_a`, of norm at most `c_a`, of which only those with `a ∈ r_i` change `q_i`, by at most
`m_i`. With `χ_i = ∑_{a ∈ r_i} c_a` and `Q_i = ‖(q_i - b_i) x‖`, for every state `x` in the domain
of `D` the error of `N` steps `e^{-itD/N} e^{-itB/N}`, `B = ∑_a T_a`, is at most

`∑_i χ_i m_i a_i (2 Q_i + m_i (1 + 2 χ_i |t|) ‖x‖) t² / (2 N)`

(`ManyBody.QuadraticCharges.norm_lieStep_iterate_sub_le`), and the error of `N` symmetric steps is
of order `|t|³ / N²` with a constant of the same kind, which contains `‖(q_i - b_i)² x‖` in addition
(`ManyBody.QuadraticCharges.norm_strangStep_iterate_sub_le`). No cutoff of the charges appears, and
the constants are sums over the charges.

This is the form of the energy of every lattice gauge theory in the literature: the flux of a link
in a background field `b_i` for `U(1)`, twice the spin of a link for `SU(2)`, where
`j (j + 1) = ((2 j + 1)² - 1) / 4`, and the weights of the representation for `SU(N)`, whose
quadratic Casimir operator is a sum of squares. The terms may change the charge by any amount, as do
loops that wind several times around a link and matter of higher charge.

Bounded diagonal terms, such as the masses of fermions, can be counted among the terms `T_a`
(`ManyBody.IsDiagonalAddTerms.sum_diagonal`).

This file belongs in QICLean.

*Source.* The bounds for bounded operators are those of Childs, Su, Tran, Wiebe and Zhu,
arXiv:1912.08854, `prefactor.tex`; the source has no bound for unbounded ones.
-/

open LGT ManyBody.UnitaryFlow
open scoped lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {ω : κ → ℝ}
  {I τ : Type*} [Fintype τ] {H : Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ}

/-! ### Bounded diagonal terms -/

section Diagonal

omit [Fintype τ] in
theorem eq_of_repr_diagonalEnd_ne_zero {f : κ → ℂ} {k j : κ}
    (h : b.repr (diagonalEnd b f (b k)) j ≠ 0) : j = k := by
  classical
  rw [repr_diagonalEnd, b.repr_self, Finsupp.single_apply] at h
  by_contra hjk
  exact h (by rw [ite_eq_right (Ne.symm hjk), mul_zero])

/-- **Bounded diagonal terms among the terms**: the part `∑_j μ_j` of the diagonal energy, with
`|μ_j| ≤ C_j`, as terms of norms `C_j`. -/
theorem IsDiagonalAddTerms.sum_diagonal {J : Type*} [Fintype J] {μ : J → κ → ℝ} {C : J → ℝ}
    (h : IsDiagonalAddTerms b H (fun k ↦ ω k + ∑ j, μ j k) T c) (hC : ∀ j, 0 ≤ C j)
    (hμ : ∀ j k, |μ j k| ≤ C j) :
    IsDiagonalAddTerms b H ω (Sum.elim T fun j ↦ diagonalEnd b fun k ↦ (μ j k : ℂ))
      (Sum.elim c C) where
  apply_basis k := by
    rw [h.apply_basis, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, diagonalEnd_basis, ← Finset.sum_smul]
    push_cast
    rw [add_smul]
    abel
  nonneg := by rintro (a | j); exacts [h.nonneg a, hC j]
  bounded := by
    rintro (a | j)
    · exact h.bounded a
    · exact isL2Bounded_diagonalEnd (hC j) fun k ↦ by rw [Complex.norm_real]; exact hμ j k
  symm := by
    rintro (a | j) x y
    · exact h.symm a x y
    · classical
      refine basisInner_apply_of_basis (fun k l ↦ ?_) x y
      simp only [Sum.elim_inr, diagonalEnd_basis, map_smulₛₗ, LinearMap.smul_apply,
        basisInner_basis]
      by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl]

/-- An operator without a diagonal part is the sum of its terms. -/
theorem IsDiagonalAddTerms.eq_sum (h : IsDiagonalAddTerms b H 0 T c) : H = ∑ a, T a :=
  b.ext fun k ↦ by rw [h.apply_basis, LinearMap.sum_apply]; simp

/-- **The unitary group of a sum of bounded terms** is the only one that the sum generates. -/
theorem IsDiagonalAddTerms.eq_boundedFlow (h : IsDiagonalAddTerms b H ω T c)
    {W : UnitaryFlow ℓ²(κ, ℂ)} (hW : IsGeneratedBy b W (∑ a, T a)) :
    W = boundedFlow (extendL2 b (∑ a, T a)) (h.isSymmetric_sum _) := by
  have h1 : IsDiagonalAddTerms b (∑ a, T a) 0 T c :=
    { h with apply_basis := fun k ↦ by rw [LinearMap.sum_apply]; simp }
  rw [hW.eq_perturb h1.apply_basis' (h1.isL2Bounded_sum _) (h1.isSymmetric_sum _)]
  have h2 : diagonalFlow (0 : κ → ℝ) = trivialFlow ℓ²(κ, ℂ) := by
    refine UnitaryFlow.ext fun t x ↦ lp.ext (funext fun k ↦ ?_)
    rw [diagonalFlow_apply]
    simp [trivialFlow]
  rw [h2]
  rfl

/-- **Symmetric terms change a height by at most one**: if the terms in `s` raise the height `f` by
at most one and the others do not raise it, then they change it by at most one, and not at all. -/
theorem IsDiagonalAddTerms.isStep_of_isHeight (h : IsDiagonalAddTerms b H ω T c) {f : κ → ℕ}
    {s : Finset τ} (hf : IsHeight b T f s) :
    (∀ a ∈ s, IsStep b (fun k ↦ (f k : ℝ)) 1 (T a)) ∧
      ∀ a ∉ s, ∀ k j, b.repr (T a (b k)) j ≠ 0 → f j = f k := by
  have h1 : ∀ {a : τ} {k j : κ}, b.repr (T a (b k)) j ≠ 0 → b.repr (T a (b j)) k ≠ 0 :=
    fun {a k j} hj h0 ↦ hj (by
      rw [← basisInner_basis_left, ← h.symm, ← star_basisInner, basisInner_basis_left, h0,
        star_zero])
  refine ⟨fun a ha k j hj ↦ ?_, fun a ha k j hj ↦ le_antisymm (hf.le_of_notMem a ha k j hj)
    (hf.le_of_notMem a ha j k (h1 hj))⟩
  have h2 : (f j : ℝ) ≤ f k + 1 := by exact_mod_cast hf.le_of_mem a ha k j hj
  have h3 : (f k : ℝ) ≤ f j + 1 := by exact_mod_cast hf.le_of_mem a ha j k (h1 hj)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Diagonal

/-! ### Quadratic energies -/

/-- **A quadratic energy of charges**: `H = ∑_i (a_i (q_i - β_i)² + e_i) + ∑_a T_a` with `a_i ≥ 0`,
where the terms in `r i` change the charge `q_i` by at most `m_i > 0` and the others do not change
it. -/
structure QuadraticCharges [Fintype I] (b : Module.Basis κ ℂ M) (H : Module.End ℂ M) (ω : κ → ℝ)
    (T : τ → Module.End ℂ M) (c : τ → ℝ) (q : I → κ → ℝ) (m a β e : I → ℝ)
    (r : I → Finset τ) : Prop where
  /-- The energy is a diagonal operator plus bounded terms. -/
  add_terms : IsDiagonalAddTerms b H ω T c
  /-- The diagonal energy. -/
  energy : ∀ k, ω k = ∑ i, (a i * (q i k - β i) ^ 2 + e i)
  /-- The energies are bounded from below. -/
  nonneg : ∀ i, 0 ≤ a i
  /-- The steps of the charges are positive. -/
  pos : ∀ i, 0 < m i
  /-- The terms in `r i` change the charge `q i` by at most `m i`. -/
  step : ∀ i, ∀ t ∈ r i, IsStep b (q i) (m i) (T t)
  /-- The other terms do not change the charge `q i`. -/
  eq_of_notMem : ∀ i, ∀ t ∉ r i, ∀ k j, b.repr (T t (b k)) j ≠ 0 → q i j = q i k

namespace QuadraticCharges

variable [Fintype I] {q : I → κ → ℝ} {m a β e : I → ℝ} {r : I → Finset τ}

/-- **Bounded diagonal terms** may be added to the terms. -/
theorem sum_diagonal {J : Type*} [Fintype J] {μ : J → κ → ℝ} {C : J → ℝ}
    (hH : IsDiagonalAddTerms b H (fun k ↦ ω k + ∑ j, μ j k) T c) (hC : ∀ j, 0 ≤ C j)
    (hμ : ∀ j k, |μ j k| ≤ C j) (hω : ∀ k, ω k = ∑ i, (a i * (q i k - β i) ^ 2 + e i))
    (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, 0 < m i) (hq : ∀ i, ∀ t ∈ r i, IsStep b (q i) (m i) (T t))
    (h0 : ∀ i, ∀ t ∉ r i, ∀ k j, b.repr (T t (b k)) j ≠ 0 → q i j = q i k) :
    QuadraticCharges b H ω (Sum.elim T fun j ↦ diagonalEnd b fun k ↦ (μ j k : ℂ)) (Sum.elim c C)
      q m a β e fun i ↦ (r i).map .inl where
  add_terms := hH.sum_diagonal hC hμ
  energy := hω
  nonneg := ha
  pos := hm
  step i := by
    intro t ht
    obtain ⟨t', h1, rfl⟩ := Finset.mem_map.1 ht
    exact hq i t' h1
  eq_of_notMem i := by
    rintro (t | j) ht k l hl
    · exact h0 i t (fun h ↦ ht (Finset.mem_map_of_mem _ h)) k l hl
    · rw [eq_of_repr_diagonalEnd_ne_zero hl]

variable (hq : QuadraticCharges b H ω T c q m a β e r)
include hq

/-- The terms change the energy of a charge with the derivative `2 m_i a_i (q_i - β_i)` and the
curvature `m_i² a_i`. -/
theorem chargeSteps : ChargeSteps b T (fun i k ↦ a i * (q i k - β i) ^ 2 + e i)
    (fun i k ↦ 2 * m i * a i * (q i k - β i)) (fun i ↦ m i ^ 2 * a i) r := by
  have h := chargeSteps_quadratic (q := fun i k ↦ q i k - β i) hq.pos
    (fun i t ht k j hj ↦ by simpa using hq.step i t ht k j hj)
    (fun i t ht k j hj ↦ by rw [hq.eq_of_notMem i t ht k j hj]) a 0 e
  convert h using 1
  · funext i k; simp
  · funext i k; simp only [Pi.zero_apply]; ring
  · funext i; rw [abs_of_nonneg (hq.nonneg i)]

private theorem sq_sub_le (i : I) (k : κ) :
    a i * (q i k - β i) ^ 2 ≤ |ω k| + ∑ i, |e i| := by
  have h1 : a i * (q i k - β i) ^ 2 ≤ ∑ i, a i * (q i k - β i) ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ a i * (q i k - β i) ^ 2)
      (fun i _ ↦ mul_nonneg (hq.nonneg i) (sq_nonneg _)) (Finset.mem_univ i)
  have h2 := hq.energy k
  rw [Finset.sum_add_distrib] at h2
  have h4 := Finset.abs_sum_le_sum_abs e Finset.univ
  have h5 := neg_abs_le (∑ i, e i)
  linarith [le_abs_self (ω k)]

/-- The derivatives are bounded relative to the energy. -/
private theorem sq_deriv_le (i : I) (k : κ) : (2 * m i * a i * (q i k - β i)) ^ 2 ≤
    (∑ i, 4 * m i ^ 2 * a i) * |ω k| + (∑ i, 4 * m i ^ 2 * a i) * ∑ i, |e i| := by
  have h1 : 4 * m i ^ 2 * a i ≤ ∑ i, 4 * m i ^ 2 * a i :=
    Finset.single_le_sum (f := fun i ↦ 4 * m i ^ 2 * a i)
      (fun i _ ↦ mul_nonneg (by positivity) (hq.nonneg i)) (Finset.mem_univ i)
  have h2 := hq.sq_sub_le i k
  have h3 : 0 ≤ 4 * m i ^ 2 * a i := mul_nonneg (by positivity) (hq.nonneg i)
  have h5 := mul_nonneg (hq.nonneg i) (sq_nonneg (q i k - β i))
  have h4 : 0 ≤ |ω k| + ∑ i, |e i| :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  calc _ = 4 * m i ^ 2 * a i * (a i * (q i k - β i) ^ 2) := by ring
    _ ≤ (∑ i, 4 * m i ^ 2 * a i) * (|ω k| + ∑ i, |e i|) := mul_le_mul h1 h2 h5 (h3.trans h1)
    _ = _ := by ring

omit hq in
private theorem abs_le_of_mul_sq_le {a x y A : ℝ} (ha : 0 < a) (h : a * x ^ 2 ≤ y + A) :
    |x ^ 2| ≤ a⁻¹ * y + a⁻¹ * A ∧ |x| ≤ a⁻¹ * y + (a⁻¹ * A + 1) := by
  have h1 : x ^ 2 ≤ a⁻¹ * y + a⁻¹ * A := by
    rw [← mul_add, inv_mul_eq_div, le_div_iff₀ ha]; linarith
  refine ⟨by rwa [abs_of_nonneg (sq_nonneg x)], ?_⟩
  rw [← sq_abs] at h1
  nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]

/-- The moments of the derivatives in terms of the charge. -/
theorem moment_eq (i : I) (x : (diagonalFlow ω).generatorGraph) :
    ChargeSteps.moment b ω (fun i k ↦ 2 * m i * a i * (q i k - β i)) i x =
      2 * m i * a i * ‖graphMul b ω (fun k ↦ q i k - β i) x‖ ∧
    ChargeSteps.moment₂ b ω (fun i k ↦ 2 * m i * a i * (q i k - β i)) i x =
      (2 * m i * a i) ^ 2 * ‖graphMul b ω (fun k ↦ (q i k - β i) ^ 2) x‖ := by
  have hm := hq.pos i
  rw [ChargeSteps.moment, ChargeSteps.moment₂]
  rcases (hq.nonneg i).eq_or_lt with ha | ha
  · -- without energy both sides vanish
    have h2 : graphMul b ω (fun _ ↦ (0 : ℝ)) x = 0 := by
      ext k
      rw [graphMul_apply le_rfl le_rfl (by simp)]
      simp
    simp [← ha, h2]
  · have h1 := fun k ↦ abs_le_of_mul_sq_le ha (hq.sq_sub_le i k)
    have hA : 0 ≤ (a i)⁻¹ * ∑ i, |e i| :=
      mul_nonneg (inv_nonneg.2 ha.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have h2 := graphMul_const_mul (b := b) (inv_nonneg.2 ha.le) (by linarith) (fun k ↦ (h1 k).2)
      (2 * m i * a i) x
    have h3 := graphMul_const_mul (b := b) (inv_nonneg.2 ha.le) hA (fun k ↦ (h1 k).1)
      ((2 * m i * a i) ^ 2) x
    simp only [mul_pow] at h3 ⊢
    rw [h2, h3, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact ⟨rfl, rfl⟩

private theorem alpha_nonneg : 0 ≤ ∑ i, 4 * m i ^ 2 * a i ∧
    0 ≤ (∑ i, 4 * m i ^ 2 * a i) * ∑ i, |e i| := by
  have h : 0 ≤ ∑ i, 4 * m i ^ 2 * a i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hq.nonneg i)
  exact ⟨h, mul_nonneg h (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)⟩

variable {U W : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U H)
  (hW : IsGeneratedBy b W (∑ t, T t))
include hU hW

/-- **The first-order product formula for a quadratic energy of charges.** Let
`H = D + ∑_a T_a` with `D = ∑_i (a_i (q_i - β_i)² + e_i)`, where only the terms in `r_i` change the
charge `q_i`, by at most `m_i`, let `W` be the unitary group of `B = ∑_a T_a`, and
`χ_i = ∑_{a ∈ r_i} c_a`. For every `x` in the domain of `D`

`‖(e^{-itD/N} e^{-itB/N})^N x - e^{-itH} x‖ ≤
  ∑_i χ_i m_i a_i (2 ‖(q_i - β_i) x‖ + m_i (1 + 2 χ_i |t|) ‖x‖) t² / (2 N)`. -/
theorem norm_lieStep_iterate_sub_le (x : (diagonalFlow ω).generatorGraph) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow ω (t / N) (W (t / N) y))^[N] x.val.1 - U t x.val.1‖ ≤
      (∑ i, (∑ s ∈ r i, c s) * (m i * a i) * (2 * ‖graphMul b ω (fun k ↦ q i k - β i) x‖ +
        m i * (1 + 2 * (∑ s ∈ r i, c s) * |t|) * ‖x.val.1‖)) / 2 * (|t| ^ 2 / N) := by
  obtain ⟨hα, hA⟩ := hq.alpha_nonneg
  rw [hq.add_terms.eq_boundedFlow hW]
  refine (hq.chargeSteps.norm_lieStep_iterate_sub_le hq.add_terms hq.energy hα hA hq.sq_deriv_le hU
    x t hN).trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hq.moment_eq i x).1]
  ring

open scoped Classical in
/-- **The symmetric second-order product formula for a quadratic energy of charges.** In the
notation of `ManyBody.QuadraticCharges.norm_lieStep_iterate_sub_le`, with `Q_i = ‖(q_i - β_i) x‖`
and `R_i = ‖(q_i - β_i)² x‖`, let a term change at most `L` charges, with the sum of the `m_i² a_i`
at most `s`, and let the terms that do not commute with a given term or change a charge that it
changes have total norm at most `g`. For every `x` in the domain of `D`

`‖(e^{-itD/2N} e^{-itB/N} e^{-itD/2N})^N x - e^{-itH} x‖ ≤ (K₂ / 12 + K₁ / 24) |t|³ / N²`

with
* `K₂ = 4 g ∑_i χ_i m_i a_i (Q_i + m_i (1 + 2 χ_i |t|) ‖x‖)`,
* `K₁ = ∑_i χ_i (4 L m_i² a_i² (R_i + 2 m_i χ_i |t| Q_i + m_i² χ_i |t| (χ_i |t| + 1) ‖x‖) +
  s m_i a_i (4 Q_i + m_i (1 + 4 χ_i |t|) ‖x‖))`. -/
theorem norm_strangStep_iterate_sub_le [DecidableEq τ] {L : ℕ} {s : ℝ}
    (hL : ∀ t, (Finset.univ.filter fun i ↦ t ∈ r i).card ≤ L)
    (hs : ∀ t, ∑ i with t ∈ r i, m i ^ 2 * a i ≤ s) (hs0 : 0 ≤ s) {g : ℝ}
    (hg : ∀ t, ∑ t' with ¬Commute (T t') (T t) ∨ ∃ i, t ∈ r i ∧ t' ∈ r i, c t' ≤ g) (hg0 : 0 ≤ g)
    (x : (diagonalFlow ω).generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow ω (t / N / 2) (W (t / N) (diagonalFlow ω (t / N / 2) y)))^[N] x.val.1 -
        U t x.val.1‖ ≤
      ((4 * g * ∑ i, (∑ s ∈ r i, c s) * (m i * a i) *
          (‖graphMul b ω (fun k ↦ q i k - β i) x‖ +
            m i * (1 + 2 * (∑ s ∈ r i, c s) * |t|) * ‖x.val.1‖)) / 12 +
        (∑ i, (∑ s ∈ r i, c s) *
          (4 * L * (m i * a i) ^ 2 * (‖graphMul b ω (fun k ↦ (q i k - β i) ^ 2) x‖ +
              2 * m i * (∑ s ∈ r i, c s) * |t| * ‖graphMul b ω (fun k ↦ q i k - β i) x‖ +
              m i ^ 2 * (∑ s ∈ r i, c s) * |t| * ((∑ s ∈ r i, c s) * |t| + 1) * ‖x.val.1‖) +
            s * (m i * a i) * (4 * ‖graphMul b ω (fun k ↦ q i k - β i) x‖ +
              m i * (1 + 4 * (∑ s ∈ r i, c s) * |t|) * ‖x.val.1‖))) / 24) *
        (|t| ^ 3 / N ^ 2) := by
  obtain ⟨hα, hA⟩ := hq.alpha_nonneg
  rw [hq.add_terms.eq_boundedFlow hW]
  refine (hq.chargeSteps.norm_strangStep_iterate_sub_le hq.add_terms hq.energy hα hA
    hq.sq_deriv_le hU hL hs hs0 (fun t t' h ↦ ?_) hg hg0 x t hN).trans_eq ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not, not_exists,
      not_and] at h
    exact h
  congr 2
  · congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hq.moment_eq i x).1]
    ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hq.moment_eq i x).1, (hq.moment_eq i x).2]
    ring

end QuadraticCharges

end ManyBody

end
