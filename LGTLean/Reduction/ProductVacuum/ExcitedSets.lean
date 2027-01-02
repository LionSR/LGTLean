/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.CreationCommutator
import LGTLean.Reduction.ProductVacuum.SecondOrder

/-!
# The gap of a product vacuum with large terms that keep the set of excited sites

Consider finitely many sites, each with a vacuum state and any number of other states, and
`H = Σ_i D_i + Σ_i V_i` with terms on at most `k` sites, at most `m` of them at a site. Each `D_i`
keeps the set of excited sites and vanishes on the vacuum, and `Σ_i D_i` is at least `δ` times the
number of the excited sites. The `D_i` need not be diagonal or small, only bounded by some `M`. The
`V_i` are small, of norm at most `v` (`LGT.ProductVacuum.IsNearDiagonal`; the norms are those of
`Σ_I ‖P_I f‖₂`, `P_I f` the part of `f` with the excited sites `I`).

* `LGT.ProductVacuum.IsNearDiagonal.exists_isDressedVacuum`: **let `r ≥ 0` with `k r ≤ 1/2`,
  `98 m M k² r ≤ δ` and `12 m v ≤ δ r`. Then `H` has a simple eigenvalue `E₀` with an eigenvector
  that has the component one on the vacuum, and every other eigenvalue has a real part of at least
  `Re E₀ + δ/2`.**

For Hermitian `H` this is a unique ground state with a gap of at least `δ/2`
(`LGT.ProductVacuum.IsDressedVacuum.isGapped`). The conditions do not contain the number of sites,
of their states or of the terms. For one-site energies in place of `Σ_i D_i` see
`LGT.ProductVacuum.IsWeakPerturbationIn.exists_isDressedVacuum`.

*Proof.* As for one-site energies, look for an eigenvector `e^T |o⟩`. Since `D = Σ_i D_i` is at
least `δ |I|` on the functions with the excited sites `I`, it has an inverse there, and the equation
is `D T = -(e^{-T} H e^T |o⟩ - D T)` outside of the vacuum. In the bracket the terms from `V` are
small and those from `D` are quadratic in `T`
(`LGT.ProductVacuum.blockNorm_secondOrder_le`, `LGT.ProductVacuum.blockNorm_weigh_secondOrder_le`).
So a ball is mapped into itself, and there is a solution by Brouwer's theorem
(`LGT.ProductVacuum.IsNearDiagonal.exists_solution`). The conjugated Hamiltonian is `E₀ + D` up to
commutators that are at most `(δ/2) |I|`
(`LGT.ProductVacuum.IsNearDiagonal.conjExp_apply`,
`LGT.ProductVacuum.IsNearDiagonal.blockNorm_sum_commutator_le`).

The method is that of the theory of weak perturbations of product ground states, D. Yarotsky,
arXiv:math-ph/0412040, as in `LGTLean/Reduction/ProductVacuum/Gap.lean`; the condition on the large
terms and the constants are of this file. It mentions no gauge theory.
-/

open ManyBody
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### One term that vanishes on the vacuum -/

section Term

variable {A : Matrix (Config X) (Config X) ℂ} {s : Finset E} {M : ℝ} {T : Config X → ℂ}

theorem exp_one_le_three : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)

private theorem second_order_aux {α t w M : ℝ} (hα : 0 ≤ α) (hαt : α ≤ t) (hw : 0 ≤ w) (hwM : w ≤ M)
    (ht : t ≤ 1 / 2) : 3 * α ^ 2 * w * Real.exp (2 * α) ≤ 9 * M * t ^ 2 := by
  have h2 : Real.exp (2 * α) ≤ 3 :=
    (Real.exp_le_exp.2 (by linarith)).trans exp_one_le_three
  have h3 := hw.trans hwM
  have h4 := hα.trans hαt
  calc _ ≤ 3 * t ^ 2 * M * 3 := by gcongr
    _ = _ := by ring

private theorem weigh_second_order_aux {α a b t D F M : ℝ} (hα : 0 ≤ α) (hαa : α ≤ a) (hat : a ≤ t)
    (hbt : b ≤ t) (ht : t ≤ 1 / 2) (hD : 0 ≤ D) (hDM : D ≤ M * Real.exp 1)
    (hFM : F ≤ 2 * b * M * Real.exp 1) (hM : 0 ≤ M) :
    3 * α ^ 2 * D * Real.exp (2 * α) + (F * α + α * F) ≤ 40 * M * t * a := by
  have he : Real.exp 1 ≤ 2.7183 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2 : Real.exp (2 * α) ≤ 2.7183 := (Real.exp_le_exp.2 (by linarith)).trans he
  have h0 := Real.exp_pos 1
  have ha := hα.trans hαa
  have ht0 := ha.trans hat
  have h3 : α ^ 2 ≤ t * a := by rw [sq]; exact mul_le_mul (hαa.trans hat) hαa hα ht0
  have h4 : D ≤ M * 2.7183 := hDM.trans (by gcongr)
  have h5 : F ≤ 2 * t * M * 2.7183 := hFM.trans (by gcongr)
  have h6 : 3 * α ^ 2 * D * Real.exp (2 * α) ≤ 3 * (t * a) * (M * 2.7183) * 2.7183 := by gcongr
  have h7 : F * α ≤ 2 * t * M * 2.7183 * a := mul_le_mul h5 hαa hα (by positivity)
  have h8 : 0 ≤ t * a * M := by positivity
  nlinarith

/-- **The part of `e^{-T} A e^T |o⟩` beyond the first order**, for a term `A` with `A |o⟩ = 0`. -/
def secondOrder (A : Matrix (Config X) (Config X) ℂ) (T : Config X → ℂ) : Config X → ℂ :=
  WithLp.ofLp (conjExp (creation (.trivial o) T) (ofMatrix A) (ket o) -
    ofMatrix A (creation (.trivial o) T (ket o)))

/-- Only the part of `T` near the support occurs. -/
theorem secondOrder_near (hA : IsLocal (.trivial o) s A) (h0 : ofMatrix A (ket o) = 0) :
    secondOrder (o := o) A T = secondOrder (o := o) A (near o s T) := by
  have hT : T = near o s T + fun x ↦ if ∃ e ∈ s, x e ≠ o e then 0 else T x := by
    funext x
    simp only [near_apply, Pi.add_apply]
    split_ifs <;> simp
  have h1 : Commute (creation (.trivial o) fun x ↦ if ∃ e ∈ s, x e ≠ o e then 0 else T x)
      (ofMatrix A) := hA.commute_creation fun x hx e he ↦ by
    by_contra h
    exact hx (ite_eq_left ⟨e, he, h⟩)
  have h2 : ofMatrix A (creation (.trivial o) T (ket o)) =
      ofMatrix A (creation (.trivial o) (near o s T) (ket o)) := by
    conv_lhs => rw [hT, creation_add, add_apply, map_add]
    have h3 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o)) h1.eq
    simp only [mul_apply_eq_comp, h0, map_zero] at h3
    rw [← h3, add_zero]
  rw [secondOrder, secondOrder, h2,
    conjExp_creation_eq hA (ExchangeFactor.isCentralFun_trivial T)]

/-- **The second order is quadratic.** -/
theorem blockNorm_secondOrder_le (hA : IsLocal (.trivial o) s A) (h0 : ofMatrix A (ket o) = 0)
    (hM : blockOpNorm p o (ofMatrix A) ≤ M) (hT : blockNorm p o (near o s T) ≤ 1 / 2) :
    blockNorm p o (secondOrder (o := o) A T) ≤ 9 * M * blockNorm p o (near o s T) ^ 2 := by
  have hM0 : 0 ≤ M := (blockOpNorm_nonneg p o _).trans hM
  rw [secondOrder_near hA h0]
  set a := creation (.trivial o) (near o s T) with ha
  have ha1 : blockOpNorm p o a ≤ blockNorm p o (near o s T) := blockOpNorm_creation_le p _ _
  have ha0 := blockOpNorm_nonneg p o a
  have h1 : conjExp a (ofMatrix A) (ket o) - ofMatrix A (a (ket o)) =
      (conjExp a (ofMatrix A) - ofMatrix A - (ofMatrix A * a - a * ofMatrix A)) (ket o) := by
    simp only [sub_apply, mul_apply_eq_comp, h0, map_zero, sub_zero]
  rw [secondOrder, h1]
  refine (blockNorm_apply_vacuum_le p o _).trans ((blockOpNorm_conjExp_sub_sub_le p o _ _).trans ?_)
  exact second_order_aux ha0 ha1 (blockOpNorm_nonneg p o _) hM hT

/-- A conjugation in two steps. -/
theorem conjExp_add_eq {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] {a b : B}
    (hab : Commute a b) (V : B) : conjExp (a + b) V = conjExp a (conjExp b V) := by
  rw [conjExp, conjExp, conjExp, neg_add, exp_add_of_commute hab.neg_left.neg_right, add_comm a b,
    exp_add_of_commute hab.symm]
  simp only [mul_assoc]

/-- **The second order at a site outside of the support** has one factor that is excited there. -/
theorem blockNorm_weigh_secondOrder_le (hA : IsLocal (.trivial o) s A)
    (h0 : ofMatrix A (ket o) = 0) (hM : blockOpNorm p o (ofMatrix A) ≤ M)
    (hT : blockNorm p o (near o s T) ≤ 1 / 2) {e : E} (he : e ∉ s) :
    blockNorm p o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (secondOrder (o := o) A T)) ≤
      40 * M * blockNorm p o (near o s T) *
        blockNorm p o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o s T)) := by
  have hM0 : 0 ≤ M := (blockOpNorm_nonneg p o _).trans hM
  set w : Finset E → ℝ := fun I ↦ if e ∈ I then 1 else 0 with hw
  set a : Config X → ℂ := weigh o w (near o s T) with ha
  set b : Config X → ℂ := weigh o (fun I ↦ if e ∈ I then 0 else 1) (near o s T) with hb
  have hab : near o s T = a + b := by
    funext x
    simp only [ha, hb, hw, weigh, Pi.add_apply]
    split_ifs <;> simp
  have hb0 : ∀ x, x e ≠ o e → b x = 0 := fun x hx ↦ by
    rw [hb, weigh, ite_eq_left ((mem_excited o).mpr hx), Complex.ofReal_zero, zero_mul]
  have hbn : near o s b = b := by
    funext x
    rw [near_apply]
    split_ifs with h
    · rfl
    · rw [hb, weigh, near_apply, ite_eq_right h, mul_zero]
  have hab1 : blockNorm p o a ≤ blockNorm p o (near o s T) :=
    excNorm_weigh_le _ o (fun I ↦ by simp only [hw]; split_ifs <;> norm_num)
      (fun I ↦ by simp only [hw]; split_ifs <;> norm_num) _
  have hbb1 : blockNorm p o b ≤ blockNorm p o (near o s T) :=
    excNorm_weigh_le _ o (fun I ↦ by split_ifs <;> norm_num)
      (fun I ↦ by split_ifs <;> norm_num) _
  set D := ofMatrix A with hD
  set D' := conjExp (creation (.trivial o) b) D with hD'
  have hcent := ExchangeFactor.isCentralFun_trivial (o := o) b
  -- the vectors without an excitation at `e`
  have hz1 : ∀ x, x e ≠ o e → D' (ket o) x = 0 := fun x hx ↦ by
    have h1 := blockNorm_conjExp_creation_le o p hA hM hcent (by rw [hbn]; linarith) he
    have h2 : weigh o w (near o s b) = 0 := by
      funext y
      rw [hbn, hw, weigh]
      split_ifs with hy
      · rw [hb0 y ((mem_excited o).1 hy), mul_zero, Pi.zero_apply]
      · rw [Complex.ofReal_zero, zero_mul, Pi.zero_apply]
    rw [h2, blockNorm_zero, mul_zero] at h1
    have h3 := norm_le_zero_iff.1 ((norm_apply_le_blockNorm p o _ x).trans h1)
    rwa [weigh, ite_eq_left ((mem_excited o).2 hx), Complex.ofReal_one, one_mul] at h3
  have hz2 : ∀ x, x e ≠ o e → D (creation (.trivial o) b (ket o)) x = 0 := fun x hx ↦ by
    rw [hD, ofMatrix_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    change A x y * creation (.trivial o) b (ket o) y = 0
    rw [creation_vacuum_apply]
    by_cases h : A x y = 0
    · rw [h, zero_mul]
    · rw [hb0 y fun hy ↦ hx ((hA.excited_iff x y h e he).2 hy), mul_zero]
  have key : weigh o w (secondOrder (o := o) A T) = weigh o w (WithLp.ofLp
      ((conjExp (creation (.trivial o) a) D' - D' -
          (D' * creation (.trivial o) a - creation (.trivial o) a * D') +
        ((D' - D) * creation (.trivial o) a - creation (.trivial o) a * (D' - D))) (ket o))) := by
    rw [secondOrder_near hA h0, secondOrder, hab, creation_add,
      conjExp_add_eq (commute_creation (ExchangeFactor.isCentralFun_trivial a) b)]
    funext x
    rw [weigh, weigh]
    by_cases hx : e ∈ excited o x
    · have h1 := hz1 x ((mem_excited o).1 hx)
      have h2 := hz2 x ((mem_excited o).1 hx)
      congr 1
      simp only [sub_apply, add_apply, mul_apply_eq_comp, map_sub, map_add, PiLp.sub_apply,
        PiLp.add_apply, ← hD, ← hD', h0, map_zero, PiLp.zero_apply, h1, h2]
      ring
    · simp [hw, hx]
  rw [key]
  refine (excNorm_weigh_le _ o (fun I ↦ by simp only [hw]; split_ifs <;> norm_num)
    (fun I ↦ by simp only [hw]; split_ifs <;> norm_num) _).trans ?_
  have n1 := blockNorm_apply_vacuum_le p o (conjExp (creation (.trivial o) a) D' - D' -
    (D' * creation (.trivial o) a - creation (.trivial o) a * D'))
  have n2 := (blockNorm_apply_vacuum_le p o ((D' - D) * creation (.trivial o) a -
    creation (.trivial o) a * (D' - D))).trans ((blockOpNorm_sub_le p o _ _).trans
      (add_le_add (blockOpNorm_mul_le p o _ _) (blockOpNorm_mul_le p o _ _)))
  have n3 := blockOpNorm_conjExp_sub_sub_le p o (creation (.trivial o) a) D'
  have n4 := norm_conjExp_creation_le o p hA hM hcent (by rw [hbn]; linarith)
  have n5 := blockOpNorm_conjExp_creation_sub_le o p hA hM hcent (by rw [hbn]; linarith)
  rw [hbn] at n5
  have n6 : blockOpNorm p o (creation (.trivial o) a) ≤ blockNorm p o a :=
    blockOpNorm_creation_le p _ _
  refine (blockNorm_add_le p o _ _).trans ((add_le_add (n1.trans n3) n2).trans ?_)
  exact weigh_second_order_aux (blockOpNorm_nonneg p o _) n6 hab1 hbb1 hT
    (blockOpNorm_nonneg p o _) n4 n5 hM0

end Term

/-! ### The equation of the dressing -/

variable {ι : Type*} [Fintype ι]

variable (o) in
/-- **A Hamiltonian `Σ_i D_i + Σ_i V_i` near a product vacuum.** The terms act on at most `k`
sites, at most `m` at a site. Each `D_i` keeps the set of excited sites and vanishes on the vacuum,
and `Σ_i D_i` is at least `δ` times the number of the excited sites. The `D_i` are bounded by `M`
and the `V_i` by `v`, in the block norm `Σ_I ‖P_I f‖₂`. -/
structure IsNearDiagonal (S : ι → Finset E) (D V : ι → Matrix (Config X) (Config X) ℂ)
    (δ M v : ℝ) (k m : ℕ) : Prop where
  /-- The number of sites of a term. -/
  card_support_le : ∀ i, (S i).card ≤ k
  one_le : 1 ≤ k
  /-- The number of terms at a site. -/
  card_terms_le : ∀ e, (Finset.univ.filter fun i ↦ e ∈ S i).card ≤ m
  isLocal_D : ∀ i, IsLocal (.trivial o) (S i) (D i)
  isLocal_V : ∀ i, IsLocal (.trivial o) (S i) (V i)
  /-- The large terms keep the set of excited sites. -/
  excited_eq : ∀ i x y, D i x y ≠ 0 → excited o x = excited o y
  /-- The large terms vanish on the vacuum. -/
  vacuum : ∀ i x, D i x o = 0
  norm_D_le : ∀ i, blockOpNorm 2 o (ofMatrix (D i)) ≤ M
  norm_V_le : ∀ i, blockOpNorm 2 o (ofMatrix (V i)) ≤ v
  M_nonneg : 0 ≤ M
  v_nonneg : 0 ≤ v
  /-- The large part is at least `δ` for each excited site. -/
  le_form : ∀ (I : Finset E) (g : Config X → ℂ), (∀ x, g x ≠ 0 → excited o x = I) →
    δ * I.card * ‖WithLp.toLp 2 g‖ ^ 2 ≤
      (inner ℂ (WithLp.toLp 2 g) (WithLp.toLp 2 ((∑ i, D i) *ᵥ g))).re

namespace IsNearDiagonal

variable {S : ι → Finset E} {D V : ι → Matrix (Config X) (Config X) ℂ} {δ M v : ℝ} {k m : ℕ}

/-- The combinatorial part as for one-site energies. -/
theorem isWeakCoupling (h : IsNearDiagonal o S D V δ M v k m) :
    IsWeakCoupling o (fun e a ↦ if a = o e then 0 else 1) S 1 0 k m where
  energy_vacuum e := ite_eq_left rfl
  le_energy e a ha := (ite_eq_right ha).ge
  gap_pos := one_pos
  card_support_le := h.card_support_le
  one_le := h.one_le
  card_terms_le := h.card_terms_le
  nonneg := le_rfl
  weak := by simp

theorem sum_excited_eq (h : IsNearDiagonal o S D V δ M v k m) {x y : Config X}
    (hxy : (∑ i, D i) x y ≠ 0) : excited o x = excited o y := by
  rw [Matrix.sum_apply] at hxy
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  exact h.excited_eq i x y hi

/-- The large part acts on the blocks one by one. -/
theorem part_mulVec (h : IsNearDiagonal o S D V δ M v k m) (I : Finset E) (g : Config X → ℂ) :
    part o I ((∑ i, D i) *ᵥ g) = (∑ i, D i) *ᵥ part o I g := by
  funext x
  change (if excited o x = I then ∑ y, (∑ i, D i) x y * g y else 0) =
    ∑ y, (∑ i, D i) x y * part o I g y
  split_ifs with hx
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : (∑ i, D i) x y = 0
    · rw [hxy, zero_mul, zero_mul]
    · rw [part, ite_eq_left ((h.sum_excited_eq hxy).symm.trans hx)]
  · refine (Finset.sum_eq_zero fun y _ ↦ ?_).symm
    by_cases hxy : (∑ i, D i) x y = 0
    · rw [hxy, zero_mul]
    · rw [part, ite_eq_right fun hy ↦ hx ((h.sum_excited_eq hxy).trans hy), mul_zero]

/-- **The large part minus a number** is bounded from below on each block. -/
theorem le_norm_sub (h : IsNearDiagonal o S D V δ M v k m) (z : ℂ) {I : Finset E}
    {g : Config X → ℂ} (hg : ∀ x, g x ≠ 0 → excited o x = I) :
    (δ * I.card - z.re) * ‖WithLp.toLp 2 g‖ ≤
      ‖WithLp.toLp 2 ((∑ i, D i) *ᵥ g - z • g)‖ := by
  by_cases h0 : ‖WithLp.toLp 2 g‖ = 0
  · rw [h0, mul_zero]
    exact norm_nonneg _
  have h1 : 0 < ‖WithLp.toLp 2 g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  refine le_of_mul_le_mul_right ?_ h1
  have h2 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 g)
    (WithLp.toLp 2 ((∑ i, D i) *ᵥ g - z • g)))
  rw [WithLp.toLp_sub, WithLp.toLp_smul, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, Complex.sub_re] at h2
  have h3 : (z * ((‖WithLp.toLp 2 g‖ : ℂ) ^ 2)).re = z.re * ‖WithLp.toLp 2 g‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have h4 := h.le_form I g hg
  rw [WithLp.toLp_sub, WithLp.toLp_smul]
  have h5 : (z * ((‖WithLp.toLp 2 g‖ : ℂ) ^ 2)).re ≤ z.re * ‖WithLp.toLp 2 g‖ ^ 2 := h3.le
  change _ - (z * ((‖WithLp.toLp 2 g‖ : ℂ) ^ 2)).re ≤ _ at h2
  have h6 := mul_comm ‖WithLp.toLp 2 ((∑ i, D i) *ᵥ g) - z • WithLp.toLp 2 g‖ ‖WithLp.toLp 2 g‖
  have h7 : (δ * I.card - z.re) * ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 g‖ =
      δ * I.card * ‖WithLp.toLp 2 g‖ ^ 2 - z.re * ‖WithLp.toLp 2 g‖ ^ 2 := by ring
  rw [h6, h7]
  linarith

/-- The same for the block norm, with weights. -/
theorem blockNorm_weigh_le (h : IsNearDiagonal o S D V δ M v k m) (z : ℂ) {w β : Finset E → ℝ}
    (hw : ∀ I, 0 ≤ w I) (hβ : ∀ I, 0 ≤ β I) (hβw : ∀ I, β I ≤ w I * (δ * I.card - z.re))
    (g : Config X → ℂ) :
    blockNorm 2 o (weigh o β g) ≤ blockNorm 2 o (weigh o w ((∑ i, D i) *ᵥ g - z • g)) := by
  rw [blockNorm_weigh 2 o hβ, blockNorm_weigh 2 o hw]
  refine Finset.sum_le_sum fun I _ ↦ ?_
  have h1 := h.le_norm_sub z (I := I) (g := part o I g) fun x hx ↦ (ite_ne_right_iff.mp hx).1
  have h2 : (∑ i, D i) *ᵥ part o I g - z • part o I g =
      fun x ↦ if excited o x = I then ((∑ i, D i) *ᵥ g - z • g) x else 0 := by
    rw [← h.part_mulVec]
    funext x
    simp only [part, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [h2] at h1
  refine (mul_le_mul_of_nonneg_right (hβw I) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (hw I)

/-- A function of weight at most `r` at every site has norm at most `k r` near a term. -/
theorem blockNorm_near_le (h : IsNearDiagonal o S D V δ M v k m) {T : Config X → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hT : ∀ e, siteNorm o 2 T e ≤ r) (i : ι) :
    blockNorm 2 o (near o (S i) T) ≤ k * r := by
  refine (ProductVacuum.blockNorm_near_le o 2 _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hT e).trans ?_)
  rw [nsmul_eq_mul]
  gcongr
  exact h.card_support_le i

variable (o D V) in
/-- The terms of the equation for `T` other than the linear one. -/
def rest (T : Config X → ℂ) : Config X → ℂ :=
  ∑ i, (secondOrder (o := o) (D i) T +
    WithLp.ofLp (conjExp (creation (.trivial o) T) (ofMatrix (V i)) (ket o)))

/-- **The other terms at a site** are small, if `T` is small at every site. -/
theorem blockNorm_weigh_rest_le (h : IsNearDiagonal o S D V δ M v k m) {T : Config X → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hkr : k * r ≤ 1 / 2) (hδ : 98 * m * M * k ^ 2 * r ≤ δ)
    (hv : 12 * m * v ≤ δ * r) (hT : ∀ e, siteNorm o 2 T e ≤ r) (e : E) :
    blockNorm 2 o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (rest o D V T)) ≤ δ * r := by
  have hM := h.M_nonneg
  have hv0 := h.v_nonneg
  set w : Finset E → ℝ := fun I ↦ if e ∈ I then 1 else 0 with hw
  have hw0 : ∀ I, 0 ≤ w I := fun I ↦ by simp only [hw]; split_ifs <;> norm_num
  have hw1 : ∀ I, w I ≤ 1 := fun I ↦ by simp only [hw]; split_ifs <;> norm_num
  have hcent := ExchangeFactor.isCentralFun_trivial (o := o) T
  have h1 : ∀ i, blockNorm 2 o (weigh o w (secondOrder (o := o) (D i) T +
      WithLp.ofLp (conjExp (creation (.trivial o) T) (ofMatrix (V i)) (ket o)))) ≤
      (9 * M * (k * r) ^ 2 + 3 * v) * (if e ∈ S i then 1 else 0) +
        (40 * M * (k * r) + 6 * v) * blockNorm 2 o (weigh o w (near o (S i) T)) := fun i ↦ by
    have hn := h.blockNorm_near_le hr hT i
    have hn0 := blockNorm_nonneg 2 o (near o (S i) T)
    have hw2 := blockNorm_nonneg 2 o (weigh o w (near o (S i) T))
    have h0 : ofMatrix (D i) (ket o) = 0 := by
      ext x
      rw [ofMatrix_ket_apply, h.vacuum i x]
      rfl
    rw [weigh_add]
    refine (blockNorm_add_le 2 o _ _).trans ?_
    by_cases he : e ∈ S i
    · rw [ite_eq_left he, mul_one]
      refine le_add_of_le_of_nonneg (add_le_add ?_ ?_) (by positivity)
      · refine (excNorm_weigh_le _ o hw0 hw1 _).trans ((blockNorm_secondOrder_le (p := 2)
          (h.isLocal_D i) h0 (h.norm_D_le i) (hn.trans hkr)).trans ?_)
        gcongr
      · refine (excNorm_weigh_le _ o hw0 hw1 _).trans ((blockNorm_apply_vacuum_le 2 o _).trans
          ((norm_conjExp_creation_le o 2 (h.isLocal_V i) (h.norm_V_le i) hcent
            (hn.trans hkr)).trans ?_))
        rw [mul_comm]
        gcongr
        exact exp_one_le_three
    · rw [ite_eq_right he, mul_zero, zero_add, add_mul]
      refine add_le_add ?_ ?_
      · refine (blockNorm_weigh_secondOrder_le (p := 2) (h.isLocal_D i) h0 (h.norm_D_le i)
          (hn.trans hkr) he).trans ?_
        gcongr
      · refine (blockNorm_conjExp_creation_le o 2 (h.isLocal_V i) (h.norm_V_le i) hcent
          (hn.trans hkr) he).trans (mul_le_mul_of_nonneg_right ?_ hw2)
        have := mul_le_mul_of_nonneg_left exp_one_le_three hv0
        linarith
  have h2 : weigh o w (rest o D V T) = ∑ i, weigh o w (secondOrder (o := o) (D i) T +
      WithLp.ofLp (conjExp (creation (.trivial o) T) (ofMatrix (V i)) (ket o))) := by
    funext x
    simp only [rest, weigh, Finset.sum_apply, Finset.mul_sum]
  rw [h2]
  refine (blockNorm_sum_le 2 o _ _).trans ((Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]
  have h3 := (h.isWeakCoupling.sum_blockNorm_weigh_near_le (p := 2) T e).trans
    (mul_le_mul_of_nonneg_left (hT e) m.cast_nonneg)
  have h4 : ((Finset.univ.filter fun i ↦ e ∈ S i).card : ℝ) ≤ m := by
    exact_mod_cast h.card_terms_le e
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.one_le
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  refine (add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
    (mul_le_mul_of_nonneg_left h3 (by positivity))).trans ?_
  have h5 : 98 * m * M * k ^ 2 * r * r ≤ δ * r := mul_le_mul_of_nonneg_right hδ hr
  have h6 : (m * M * r ^ 2) * k ≤ (m * M * r ^ 2) * k ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hr2 : r ≤ 1 / 2 := (le_mul_of_one_le_left hr hk).trans hkr
  have h7 : m * v * r ≤ m * v * (1 / 2) := mul_le_mul_of_nonneg_left hr2 (by positivity)
  nlinarith

variable (o D V) in
theorem continuous_rest : Continuous (rest o D V) := by
  have hc := continuous_creation (ExchangeFactor.trivial o)
  have h1 : ∀ A : Matrix (Config X) (Config X) ℂ, Continuous fun T ↦
      conjExp (creation (.trivial o) T) (ofMatrix A) (ket o) := fun A ↦
    ((continuous_conjExp _).comp hc).clm_apply continuous_const
  have h2 : ∀ A : Matrix (Config X) (Config X) ℂ, Continuous fun T ↦
      ofMatrix A (creation (.trivial o) T (ket o)) := fun A ↦
    (ofMatrix A).continuous.comp (hc.clm_apply continuous_const)
  have h3 := PiLp.continuous_ofLp 1 fun _ : Config X ↦ ℂ
  exact continuous_finsetSum _ fun i _ ↦
    (h3.comp ((h1 (D i)).sub (h2 (D i)))).add (h3.comp (h1 (V i)))

/-- **A fixed point with small weights.** -/
theorem _root_.LGT.ProductVacuum.exists_fixedPoint_of_siteNorm_le
    {F : (Config X → ℂ) → Config X → ℂ} (hF : Continuous F) {r : ℝ} (hr : 0 ≤ r)
    (h0 : ∀ T, F T o = 0)
    (H : ∀ T, T o = 0 → (∀ e, siteNorm o p T e ≤ r) → ∀ e, siteNorm o p (F T) e ≤ r) :
    ∃ T, T o = 0 ∧ (∀ e, siteNorm o p T e ≤ r) ∧ F T = T := by
  set K : Set (Config X → ℂ) := {T | T o = 0 ∧ ∀ e, siteNorm o p T e ≤ r} with hK
  have hcont : ∀ e, Continuous fun T ↦ siteNorm o p T e := fun e ↦ by
    refine (continuous_blockNorm p o).comp (continuous_pi fun x ↦ ?_)
    exact continuous_const.mul (continuous_apply x)
  have hclosed : IsClosed K := by
    have h1 : IsClosed {T : Config X → ℂ | T o = 0} :=
      isClosed_eq (continuous_apply o) continuous_const
    have h3 : IsClosed {T : Config X → ℂ | ∀ e, siteNorm o p T e ≤ r} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun e ↦ isClosed_le (hcont e) continuous_const
    exact h1.inter h3
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : Config X → ℂ)) (r := r)).subset ?_
    rintro T ⟨h1, h3⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr]
    intro x
    by_cases hx : x = o
    · rw [hx, h1, norm_zero]
      exact hr
    · obtain ⟨e, he⟩ := Function.ne_iff.mp hx
      exact (norm_le_siteNorm o p T he).trans (h3 e)
  have hconv : Convex ℝ K := by
    rintro T ⟨h1, h3⟩ T' ⟨h1', h3'⟩ a b ha hb hab
    refine ⟨by simp [h1, h1'], fun e ↦ ?_⟩
    have h4 : a • T + b • T' = (a : ℂ) • T + (b : ℂ) • T' := by
      simp only [Complex.coe_smul]
    have h5 := add_le_add (mul_le_mul_of_nonneg_left (h3 e) ha)
      (mul_le_mul_of_nonneg_left (h3' e) hb)
    rw [← add_mul, hab, one_mul] at h5
    rw [h4, siteNorm, weigh_add, weigh_smul, weigh_smul]
    refine (blockNorm_add_le p o _ _).trans (le_trans (le_of_eq ?_) h5)
    rw [blockNorm_smul, blockNorm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    rfl
  have hne : K.Nonempty := ⟨0, rfl, fun e ↦ by
    have h1 : weigh o (fun I ↦ if e ∈ I then (I.card : ℝ) else 0) (0 : Config X → ℂ) = 0 :=
      funext fun x ↦ mul_zero _
    rwa [siteNorm, h1, blockNorm_zero]⟩
  obtain ⟨T, ⟨h1, h2⟩, hfix⟩ := brouwer_fixedPoint_compactConvex_of_finiteDimensional hne
    (Metric.isCompact_of_isClosed_isBounded hclosed hbdd) hconv hF.continuousOn
      fun T hT ↦ ⟨h0 T, H T hT.1 hT.2⟩
  exact ⟨T, h1, h2, hfix⟩

/-- The large part, with the identity on the vacuum. -/
def withVacuum (o : Config X) (D : ι → Matrix (Config X) (Config X) ℂ) :
    (Config X → ℂ) →ₗ[ℂ] Config X → ℂ :=
  (∑ i, D i).mulVecLin + LinearMap.toSpanSingleton ℂ _ (Pi.single o 1) ∘ₗ LinearMap.proj o

theorem withVacuum_apply (g : Config X → ℂ) :
    withVacuum o D g = (∑ i, D i) *ᵥ g + g o • Pi.single o 1 := rfl

/-- The large part has no component on the vacuum. -/
theorem mulVec_vacuum (h : IsNearDiagonal o S D V δ M v k m) (g : Config X → ℂ) :
    ((∑ i, D i) *ᵥ g) o = 0 := by
  change ∑ y, (∑ i, D i) o y * g y = 0
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hxy : (∑ i, D i) o y = 0
  · rw [hxy, zero_mul]
  · have h1 := h.sum_excited_eq hxy
    rw [(excited_eq_empty_iff o).2 rfl] at h1
    have h2 := (excited_eq_empty_iff o).1 h1.symm
    rw [h2, Matrix.sum_apply, Finset.sum_eq_zero fun i _ ↦ h.vacuum i o, zero_mul]

theorem injective_withVacuum (h : IsNearDiagonal o S D V δ M v k m) (hδ : 0 < δ) :
    Function.Injective (withVacuum o D) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg ↦ ?_
  rw [withVacuum_apply] at hg
  have h1 : g o = 0 := by
    have h2 := congrFun hg o
    rwa [Pi.add_apply, h.mulVec_vacuum, zero_add, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one] at h2
  rw [h1, zero_smul, add_zero] at hg
  have h3 := h.blockNorm_weigh_le 0 (w := fun _ ↦ 1) (β := fun I ↦ δ * I.card)
    (fun _ ↦ zero_le_one) (fun _ ↦ by positivity) (fun I ↦ by simp) g
  rw [hg, zero_smul, sub_zero] at h3
  have h4 : weigh o (fun _ ↦ 1) (0 : Config X → ℂ) = 0 := funext fun x ↦ mul_zero _
  rw [h4, blockNorm_zero] at h3
  funext x
  by_cases hx : x = o
  · rw [hx, h1, Pi.zero_apply]
  · have h5 := norm_le_zero_iff.1 ((norm_apply_le_blockNorm 2 o _ x).trans h3)
    rw [weigh] at h5
    have h6 : (0 : ℝ) < (excited o x).card := by exact_mod_cast one_le_card_excited o hx
    exact (mul_eq_zero.1 h5).resolve_left (Complex.ofReal_ne_zero.2 (mul_pos hδ h6).ne')

/-- **The equation for the dressing has a solution**, small at every site. -/
theorem exists_solution (h : IsNearDiagonal o S D V δ M v k m) (hδ0 : 0 < δ) {r : ℝ}
    (hr : 0 ≤ r) (hkr : k * r ≤ 1 / 2) (hδ : 98 * m * M * k ^ 2 * r ≤ δ)
    (hv : 12 * m * v ≤ δ * r) : ∃ T : Config X → ℂ, T o = 0 ∧ (∀ e, siteNorm o 2 T e ≤ r) ∧
      (∑ i, D i) *ᵥ T + rest o D V T = rest o D V T o • Pi.single o 1 := by
  set L := LinearEquiv.ofInjectiveEndo (withVacuum o D) (h.injective_withVacuum hδ0) with hL
  set R : (Config X → ℂ) → Config X → ℂ := fun T ↦ rest o D V T o • Pi.single o 1 - rest o D V T
    with hR
  have hR0 : ∀ T, R T o = 0 := fun T ↦ by
    simp [hR]
  have key : ∀ T, L.symm (R T) o = 0 ∧ (∑ i, D i) *ᵥ L.symm (R T) = R T := fun T ↦ by
    have h1 : withVacuum o D (L.symm (R T)) = R T := L.apply_symm_apply (R T)
    rw [withVacuum_apply] at h1
    have h2 := congrFun h1 o
    rw [Pi.add_apply, h.mulVec_vacuum, zero_add, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, hR0] at h2
    rw [h2, zero_smul, add_zero] at h1
    exact ⟨h2, h1⟩
  have hLc : Continuous L.symm := LinearMap.continuous_of_finiteDimensional L.symm.toLinearMap
  have hRc : Continuous R := by
    have h1 := continuous_rest o D V
    exact (((continuous_apply o).comp h1).smul continuous_const).sub h1
  obtain ⟨T, h1, h2, h3⟩ := exists_fixedPoint_of_siteNorm_le (o := o) (p := 2)
    (F := fun T ↦ L.symm (R T)) (hLc.comp hRc) hr (fun T ↦ (key T).1) fun T _ hT e ↦ by
      have h4 := h.blockNorm_weigh_le 0 (w := fun I ↦ if e ∈ I then 1 else 0)
        (β := fun I ↦ δ * if e ∈ I then (I.card : ℝ) else 0)
        (fun I ↦ by split_ifs <;> norm_num) (fun I ↦ by split_ifs <;> positivity)
        (fun I ↦ by split_ifs <;> simp) (L.symm (R T))
      rw [blockNorm_weigh_mul 2 o hδ0.le, zero_smul, sub_zero, (key T).2] at h4
      refine le_of_mul_le_mul_left (h4.trans (le_trans ?_
        (h.blockNorm_weigh_rest_le hr hkr hδ hv hT e))) hδ0
      refine blockNorm_mono 2 o fun x ↦ ?_
      rw [weigh, weigh, norm_mul, norm_mul]
      by_cases hx : e ∈ excited o x
      · have hxo : x ≠ o := fun h ↦ (mem_excited o).1 hx (congrFun h e)
        simp [hR, hxo]
      · simp [hx]
  refine ⟨T, h1, h2, ?_⟩
  have h5 := (key T).2
  rw [show L.symm (R T) = T from h3] at h5
  rw [h5, hR, sub_add_cancel]

/-! ### The conjugated Hamiltonian -/

theorem ofMatrix_D_vacuum (h : IsNearDiagonal o S D V δ M v k m) (i : ι) :
    ofMatrix (D i) (ket o) = 0 := by
  ext x
  rw [ofMatrix_ket_apply, h.vacuum i x]
  rfl

/-- The change of a large term together with the small one. -/
def change (o : Config X) (D V : ι → Matrix (Config X) (Config X) ℂ) (T : Config X → ℂ) (i : ι) :
    L1 (Config X) →L[ℂ] L1 (Config X) :=
  conjExp (creation (.trivial o) T) (ofMatrix (D i)) - ofMatrix (D i) +
    conjExp (creation (.trivial o) T) (ofMatrix (V i))

theorem conjExp_sum_eq (T : Config X → ℂ) :
    conjExp (creation (.trivial o) T) (ofMatrix (∑ i, D i + ∑ i, V i)) =
      ofMatrix (∑ i, D i) + ∑ i, change o D V T i := by
  simp only [change, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [ofMatrix_add, conjExp_add, ofMatrix_sum, ofMatrix_sum, conjExp_sum, conjExp_sum]
  abel

/-- **The vacuum is an eigenvector of the conjugated Hamiltonian.** -/
theorem conjExp_vacuum {T : Config X → ℂ}
    (hT : (∑ i, D i) *ᵥ T + rest o D V T = rest o D V T o • Pi.single o 1) :
    conjExp (creation (.trivial o) T) (ofMatrix (∑ i, D i + ∑ i, V i)) (ket o) =
      rest o D V T o • ket o := by
  have h1 : WithLp.ofLp (conjExp (creation (.trivial o) T) (ofMatrix (∑ i, D i + ∑ i, V i))
      (ket o)) = (∑ i, D i) *ᵥ T + rest o D V T := by
    have h2 : (∑ i, D i) *ᵥ T =
        ∑ i, WithLp.ofLp (ofMatrix (D i) (creation (.trivial o) T (ket o))) := by
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ funext fun x ↦ ?_
      rw [ofMatrix_apply, show WithLp.ofLp (creation (.trivial o) T (ket o)) = T from
        funext fun y ↦ creation_vacuum_apply _ T y]
    rw [ofMatrix_add, h2, rest, ← Finset.sum_add_distrib, conjExp_add, ofMatrix_sum, ofMatrix_sum,
      conjExp_sum, conjExp_sum, ← Finset.sum_add_distrib, sum_apply, WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [secondOrder, add_apply, WithLp.ofLp_add, WithLp.ofLp_sub]
    abel
  ext x
  rw [h1, hT]
  simp [ket_apply, Pi.single_apply]

/-- **The conjugated Hamiltonian** is the large part up to commutators. -/
theorem conjExp_apply (h : IsNearDiagonal o S D V δ M v k m) {T : Config X → ℂ}
    (hT : (∑ i, D i) *ᵥ T + rest o D V T = rest o D V T o • Pi.single o 1) (f : Config X → ℂ) :
    WithLp.ofLp (conjExp (creation (.trivial o) T) (ofMatrix (∑ i, D i + ∑ i, V i))
      (WithLp.toLp 1 f)) = rest o D V T o • f + (∑ i, D i) *ᵥ f +
        ∑ i, creationCommutator (.trivial o) (change o D V T i) f := by
  have hf : ∀ g : Config X → ℂ, creation (.trivial o) g (ket o) = WithLp.toLp 1 g := fun g ↦ by
    ext x
    exact creation_vacuum_apply _ g x
  set K := conjExp (creation (.trivial o) T) (ofMatrix (∑ i, D i + ∑ i, V i)) with hK
  have h1 : K (WithLp.toLp 1 f) = creation (.trivial o) f (K (ket o)) +
      (K * creation (.trivial o) f - creation (.trivial o) f * K) (ket o) := by
    rw [← hf f, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    abel
  have h2 : ofMatrix (∑ i, D i) (ket o) = 0 := by
    rw [ofMatrix_sum, sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ h.ofMatrix_D_vacuum i
  have h3 : (K * creation (.trivial o) f - creation (.trivial o) f * K) (ket o) =
      ofMatrix (∑ i, D i) (WithLp.toLp 1 f) + ∑ i, (change o D V T i * creation (.trivial o) f -
        creation (.trivial o) f * change o D V T i) (ket o) := by
    rw [hK, conjExp_sum_eq, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, add_sub_add_comm,
      ← Finset.sum_sub_distrib, add_apply, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h2,
      map_zero, sub_zero, hf f, sum_apply]
  rw [h1, h3, conjExp_vacuum hT, map_smul, hf f]
  funext x
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply]
  rw [ofMatrix_apply, ← add_assoc]
  rfl

/-- **The commutators** are small in comparison with the number of the excited sites. -/
theorem blockNorm_sum_commutator_le (h : IsNearDiagonal o S D V δ M v k m) {T : Config X → ℂ}
    {r : ℝ} (hr : 0 ≤ r) (hkr : k * r ≤ 1 / 2) (hT : ∀ e, siteNorm o 2 T e ≤ r)
    (f : Config X → ℂ) :
    blockNorm 2 o (∑ i, creationCommutator (.trivial o) (change o D V T i) f) ≤
      2 * (6 * (k * r) * M + 3 * v) * m *
        blockNorm 2 o (weigh o (fun I ↦ (I.card : ℝ)) f) := by
  have hM := h.M_nonneg
  have hv0 := h.v_nonneg
  have hcent := ExchangeFactor.isCentralFun_trivial (o := o) T
  have h1 : ∀ i, blockNorm 2 o (creationCommutator (.trivial o) (change o D V T i) f) ≤
      2 * (6 * (k * r) * M + 3 * v) * blockNorm 2 o (near o (S i) f) := fun i ↦ by
    have hn := h.blockNorm_near_le hr hT i
    have hn0 := blockNorm_nonneg 2 o (near o (S i) T)
    set f' : Config X → ℂ := fun x ↦ if ∃ e ∈ S i, x e ≠ o e then 0 else f x with hf'
    have hf : f = near o (S i) f + f' := by
      funext x
      simp only [hf', near_apply, Pi.add_apply]
      split_ifs <;> simp
    have hfar : ∀ y, f' y ≠ 0 → ∀ e ∈ S i, y e = o e := fun y hy e he ↦ by
      by_contra h
      exact hy (ite_eq_left ⟨e, he, h⟩)
    have e1 := (h.isLocal_D i).creationCommutator_eq_zero hcent hfar
    have e2 := (h.isLocal_V i).creationCommutator_eq_zero hcent hfar
    have e3 : creationCommutator (.trivial o) (ofMatrix (D i)) f' = 0 := by
      have h2 := ((h.isLocal_D i).commute_creation hfar).eq
      rw [creationCommutator, h2, sub_self]
      rfl
    have e4 : creationCommutator (.trivial o) (change o D V T i) f' = 0 := by
      rw [change, show ∀ A B : L1 (Config X) →L[ℂ] L1 (Config X), A + B = A - -B from
        fun A B ↦ (sub_neg_eq_add A B).symm, creationCommutator_sub, creationCommutator_sub, e1, e3,
        ← zero_sub (conjExp _ _), creationCommutator_sub, e2]
      simp [creationCommutator]
    have e5 : creationCommutator (.trivial o) (change o D V T i) f =
        creationCommutator (.trivial o) (change o D V T i) (near o (S i) f) := by
      conv_lhs => rw [hf]
      have h3 := creationCommutator_sum (.trivial o) (change o D V T i) Finset.univ
        fun j : Bool ↦ bif j then near o (S i) f else f'
      simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, Bool.cond_true, Bool.cond_false] at h3
      rw [h3, e4, add_zero]
    rw [e5]
    refine (blockNorm_creationCommutator_le o 2 _ _ _).trans ?_
    have b1 := blockOpNorm_conjExp_creation_sub_le o 2 (h.isLocal_D i) (h.norm_D_le i) hcent
      (hn.trans hkr)
    have b2 := norm_conjExp_creation_le o 2 (h.isLocal_V i) (h.norm_V_le i) hcent (hn.trans hkr)
    have b3 : blockOpNorm 2 o (change o D V T i) ≤ 6 * (k * r) * M + 3 * v := by
      have b4 := blockOpNorm_sub_le 2 o (conjExp (creation (.trivial o) T) (ofMatrix (D i)) -
        ofMatrix (D i)) (-conjExp (creation (.trivial o) T) (ofMatrix (V i)))
      rw [sub_neg_eq_add, show blockOpNorm 2 o (-conjExp (creation (.trivial o) T)
        (ofMatrix (V i))) = blockOpNorm 2 o (conjExp (creation (.trivial o) T) (ofMatrix (V i)))
          by rw [blockOpNorm, map_neg, norm_neg]; rfl] at b4
      refine b4.trans (add_le_add (b1.trans ?_) (b2.trans ?_))
      · calc _ ≤ 2 * (k * r) * M * 3 := by
              gcongr
              exact exp_one_le_three
          _ = _ := by ring
      · rw [mul_comm]
        gcongr
        exact exp_one_le_three
    gcongr
    exact blockNorm_nonneg 2 o _
  refine (blockNorm_sum_le 2 o _ _).trans ((Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_)
  rw [← Finset.mul_sum, mul_assoc _ (m : ℝ)]
  gcongr
  exact h.isWeakCoupling.sum_blockNorm_near_le f

/-! ### The gap -/

/-- **An eigenvector of the conjugated Hamiltonian at a low energy** is a multiple of the
vacuum. -/
theorem eq_smul_ket (h : IsNearDiagonal o S D V δ M v k m) {T : Config X → ℂ}
    (hT : (∑ i, D i) *ᵥ T + rest o D V T = rest o D V T o • Pi.single o 1)
    (hδ : 0 < δ) (hY : ∀ f, blockNorm 2 o (∑ i, creationCommutator (.trivial o)
      (change o D V T i) f) ≤ δ / 2 * blockNorm 2 o (weigh o (fun I ↦ (I.card : ℝ)) f))
    {lam : ℂ} {f : L1 (Config X)} (hf : conjExp (creation (.trivial o) T)
      (ofMatrix (∑ i, D i + ∑ i, V i)) f = lam • f) {n : ℕ}
    (hn : ∀ x, f x ≠ 0 → x ≠ o → n ≤ (excited o x).card)
    (hlam : lam.re < (rest o D V T o).re + δ / 2 * n) : f = f o • ket o := by
  set z := lam - rest o D V T o with hz
  set τ := δ / 2 * n - z.re with hτ
  have hτ0 : 0 < τ := by
    rw [hτ, hz, Complex.sub_re]
    linarith
  set w : Finset E → ℝ := fun I ↦ if I = ∅ ∨ I.card < n then 0 else 1 with hw
  have hw0 : ∀ I, 0 ≤ w I := fun I ↦ by simp only [hw]; split_ifs <;> norm_num
  have hw1 : ∀ I, w I ≤ 1 := fun I ↦ by simp only [hw]; split_ifs <;> norm_num
  have h1 := h.conjExp_apply hT (WithLp.ofLp f)
  rw [show WithLp.toLp 1 (WithLp.ofLp f) = f from rfl, hf, WithLp.ofLp_smul] at h1
  have h2 : (∑ i, D i) *ᵥ WithLp.ofLp f - z • WithLp.ofLp f =
      (-1 : ℂ) • ∑ i, creationCommutator (.trivial o) (change o D V T i) (WithLp.ofLp f) := by
    rw [hz, sub_smul, h1]
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h3 := h.blockNorm_weigh_le z (w := w) (β := fun I ↦ δ / 2 * (I.card * w I) + τ * w I) hw0
    (fun I ↦ by have := hw0 I; positivity) (fun I ↦ by
      simp only [hw]
      split_ifs with hI
      · simp
      · rw [not_or, not_lt] at hI
        have h4 : (n : ℝ) ≤ I.card := by exact_mod_cast hI.2
        rw [hτ]
        nlinarith) (WithLp.ofLp f)
  rw [h2] at h3
  have h0 := blockNorm_smul 2 o (-1)
    (∑ i, creationCommutator (.trivial o) (change o D V T i) (WithLp.ofLp f))
  rw [norm_neg, norm_one, one_mul] at h0
  have h4 := h3.trans ((excNorm_weigh_le _ o hw0 hw1 _).trans (h0.le.trans (hY (WithLp.ofLp f))))
  have h5 : weigh o (fun I ↦ (I.card : ℝ)) (WithLp.ofLp f) =
      weigh o (fun I ↦ (I.card : ℝ) * w I) (WithLp.ofLp f) := by
    funext x
    rw [weigh, weigh]
    by_cases hfx : WithLp.ofLp f x = 0
    · rw [hfx, mul_zero, mul_zero]
    · by_cases hx : x = o
      · simp [(excited_eq_empty_iff o).2 hx]
      · have h6 : w (excited o x) = 1 := ite_eq_right (not_or.2
          ⟨fun h0 ↦ hx ((excited_eq_empty_iff o).1 h0), not_lt.2 (hn x hfx hx)⟩)
        rw [h6, mul_one]
  rw [h5, ← blockNorm_weigh_add 2 o (fun I ↦ by have := hw0 I; positivity)
    (fun I ↦ mul_nonneg hτ0.le (hw0 I)), blockNorm_weigh_mul 2 o (by positivity : 0 ≤ δ / 2),
    blockNorm_weigh_mul 2 o hτ0.le, add_le_iff_nonpos_right] at h4
  have h6 := nonpos_of_mul_nonpos_right h4 hτ0
  ext x
  rw [PiLp.smul_apply, ket_apply]
  by_cases hx : x = o
  · simp [hx]
  · rw [ite_eq_right hx, smul_zero]
    by_contra hfx
    have h7 : w (excited o x) = 1 := ite_eq_right (not_or.2
      ⟨fun h0 ↦ hx ((excited_eq_empty_iff o).1 h0), not_lt.2 (hn x hfx hx)⟩)
    have h8 := norm_le_zero_iff.1 ((norm_apply_le_blockNorm 2 o _ x).trans h6)
    rw [weigh, h7, Complex.ofReal_one, one_mul] at h8
    exact hfx h8

/-- **The gap of a product vacuum with large terms that keep the excited sites.** See the module
docstring. -/
theorem exists_isDressing (h : IsNearDiagonal o S D V δ M v k m) (hδ0 : 0 < δ) {r : ℝ}
    (hr : 0 ≤ r) (hkr : k * r ≤ 1 / 2) (hδ : 98 * m * M * k ^ 2 * r ≤ δ)
    (hv : 12 * m * v ≤ δ * r) :
    ∃ T E₀, IsDressing (.trivial o) (∑ i, D i + ∑ i, V i) (δ / 2) T E₀ := by
  obtain ⟨T, hT0, hTr, hT⟩ := h.exists_solution hδ0 hr hkr hδ hv
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.one_le
  have hM := h.M_nonneg
  have hv0 := h.v_nonneg
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hr2 : r ≤ 1 / 2 := (le_mul_of_one_le_left hr hk).trans hkr
  have hY : ∀ f, blockNorm 2 o (∑ i, creationCommutator (.trivial o) (change o D V T i) f) ≤
      δ / 2 * blockNorm 2 o (weigh o (fun I ↦ (I.card : ℝ)) f) := fun f ↦ by
    refine (h.blockNorm_sum_commutator_le hr hkr hTr f).trans
      (mul_le_mul_of_nonneg_right ?_ (blockNorm_nonneg 2 o _))
    have h1 : m * M * r * k ≤ m * M * r * k ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h2 : δ * r ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hr2 hδ0.le
    nlinarith
  set C := creation (.trivial o) T with hC
  set H := ∑ i, D i + ∑ i, V i with hH
  set E₀ := rest o D V T o with hE
  have hvac := conjExp_vacuum hT
  have hKe : NormedSpace.exp C * conjExp C (ofMatrix H) = ofMatrix H * NormedSpace.exp C := by
    rw [conjExp, ← mul_assoc, ← mul_assoc, ProductFormula.exp_mul_exp_neg, one_mul]
  have hKe' : conjExp C (ofMatrix H) * NormedSpace.exp (-C) =
      NormedSpace.exp (-C) * ofMatrix H := by
    rw [conjExp, mul_assoc, ProductFormula.exp_mul_exp_neg, mul_one]
  have hcoef : ∀ f : L1 (Config X), NormedSpace.exp C f o = f o :=
    exp_creation_apply_vacuum hT0
  have hund : ∀ (lam : ℂ) (φ : Config X → ℂ), H *ᵥ φ = lam • φ →
      conjExp C (ofMatrix H) (NormedSpace.exp (-C) (WithLp.toLp 1 φ)) =
        lam • NormedSpace.exp (-C) (WithLp.toLp 1 φ) := by
    intro lam φ hφ
    have h1 : ofMatrix H (WithLp.toLp 1 φ) = lam • WithLp.toLp 1 φ := by
      ext x
      rw [ofMatrix_apply]
      exact congrFun hφ x
    rw [← mul_apply_eq_comp, hKe', mul_apply_eq_comp, h1, map_smul]
  have hredress : ∀ φ : L1 (Config X), NormedSpace.exp C (NormedSpace.exp (-C) φ) = φ := by
    intro φ
    rw [← mul_apply_eq_comp, ProductFormula.exp_mul_exp_neg, one_apply_eq_self]
  refine ⟨T, E₀, hcoef, ?_, fun φ hφ ↦ ?_, fun n lam φ hφ hHφ hne hn ↦ ?_⟩
  · have h1 : ofMatrix H (NormedSpace.exp C (ket o)) = E₀ • NormedSpace.exp C (ket o) := by
      rw [← mul_apply_eq_comp, ← hKe, mul_apply_eq_comp, hvac, map_smul]
    funext x
    rw [← ofMatrix_apply, h1]
    rfl
  · have h1 := h.eq_smul_ket hT hδ0 hY (hund E₀ φ hφ) (n := 1)
      (fun x _ hx ↦ one_le_card_excited o hx) (by rw [Nat.cast_one]; linarith)
    have h2 := hredress (WithLp.toLp 1 φ)
    have h3 : NormedSpace.exp (-C) (WithLp.toLp 1 φ) o = φ o := by
      rw [← hcoef, hredress]
    rw [h1, h3, map_smul] at h2
    exact (congrArg WithLp.ofLp h2).symm
  · by_contra! hlt
    have h1 := h.eq_smul_ket hT hδ0 hY (hund lam φ hHφ) hn hlt
    have h2 : NormedSpace.exp (-C) (WithLp.toLp 1 φ) ≠ 0 := fun h0 ↦ hφ (by
      have h4 := hredress (WithLp.toLp 1 φ)
      rw [h0, map_zero] at h4
      exact (congrArg WithLp.ofLp h4).symm)
    have h3 := hund lam φ hHφ
    rw [h1, map_smul, hvac, smul_comm, ← h1] at h3
    exact hne (smul_left_injective ℂ h2 h3).symm

/-- **The dressed vacuum**: a simple eigenvalue `E₀`, and every other eigenvalue has a real part of
at least `Re E₀ + δ / 2`. -/
theorem exists_isDressedVacuum (h : IsNearDiagonal o S D V δ M v k m) (hδ0 : 0 < δ) {r : ℝ}
    (hr : 0 ≤ r) (hkr : k * r ≤ 1 / 2) (hδ : 98 * m * M * k ^ 2 * r ≤ δ)
    (hv : 12 * m * v ≤ δ * r) :
    ∃ E₀ ψ, IsDressedVacuum o (∑ i, D i + ∑ i, V i) (δ / 2) (fun _ ↦ (0 : ℤ)) E₀ ψ := by
  obtain ⟨T, E₀, hT⟩ := h.exists_isDressing hδ0 hr hkr hδ hv
  exact ⟨E₀, _, hT.isDressedVacuum_of_charge (fun _ _ _ ↦ (add_zero _).symm)
    fun _ hx ↦ (hx rfl).elim⟩

end IsNearDiagonal

end ProductVacuum

end LGT

end
