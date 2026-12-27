/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianTwoFieldDuality
import LGTLean.Net.TwoProjections
import LGTLean.Reduction.ProductVacuum.SiteHamiltonian

/-!
# Strong fields: one ground state, for every finite abelian gauge group

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all functions of
the configurations of the links of the `L × L` torus, for a finite abelian group `G` with `q`
elements (`LGT.AbelianFields.twoFieldOperator`), `a, h ≥ 0`.

* `LGT.AbelianFields.exists_link_gap`: for one link, `a (1 - P) + h (1 - P')` has a simple lowest
  level with the gap `√((a - h)² + 4 a h / q)`.
* `LGT.AbelianFields.le_linkGap`: **this is at least `√(2/q) √(a² + h²)` for `q ≥ 2`**, with
  equality for `a = h`; so the gap does not close on the way from large `a` to large `h`.
* `LGT.AbelianFields.hasOneLevel_of_strong`: **if `160 e max(|b|, |J|) ≤ √(2/q) √(a² + h²)`, then on
  every torus there is one ground state, and all other energies are higher by at least
  `(4/5) √(2/q) √(a² + h²)`.**

The region contains the strong electric field (`a` large, `h = 0`: confinement) and the strong
second field (`h` large, `a = 0`: the Higgs region in the unitary gauge), and the quarter circle
between them. For `G = ℤ₂` this is `LGT.Z2.hasUniqueGap_of_lt`, which has a better constant.

**Limits.** `a, h ≥ 0` is needed for `q > 2`: for `a < 0` or `h < 0` the lowest level of one link
may be degenerate. The radius grows like `√q`. This may be real near `a = h`: for large `q` the
ground states of the two strong fields are nearly orthogonal, and one expects a line of first-order
transitions between them that ends at a radius of this order (not proved; section 5.5 of
`docs/conjectures/abelian_groups_topological_order.md`).

*Proof.* `P` and `P'` are projections on two unit vectors with the scalar product `q^{-1/2}`
(`LGT.exists_gap_two_rankOne`). The terms `Q_p` and `R_v` have norm at most one, act on at most
four links, and a link is in at most four of them. The theorem on perturbations of a product of
gapped one-site ground states, `LGT.ProductVacuum.exists_dressed_product`, applies, and its
constants do not depend on the size of the torus.
-/

open Finset Matrix ManyBody
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### One link -/

/-- The gap of one link. -/
def linkGap (q a h : ℝ) : ℝ := √((a - h) ^ 2 + 4 * (a * h) / q)

theorem le_linkGap {q : ℝ} (hq : 2 ≤ q) (a h : ℝ) :
    √(2 / q) * √(a ^ 2 + h ^ 2) ≤ linkGap q a h := by
  have hq0 : 0 < q := by linarith
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hq0, add_mul, div_mul_cancel₀ _ hq0.ne']
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (sq_nonneg (a - h))]

variable (G) in
/-- The operator of one link, `t - a P - h P'` with `t` the largest eigenvalue of `a P + h P'`. -/
def linkMatrix (a h : ℝ) : Matrix G G ℝ := .of fun x y ↦
  (if x = y then (a + h + linkGap (Fintype.card G) a h) / 2 else 0) -
    (a * (Fintype.card G : ℝ)⁻¹ + if x = 1 ∧ y = 1 then h else 0)

/-- **The gap of one link.** -/
theorem exists_link_gap {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hδ : 0 < linkGap (Fintype.card G) a h) : ∃ Ω : G → ℂ, star Ω ⬝ᵥ Ω = 1 ∧
      (linkMatrix G a h).map ((↑) : ℝ → ℂ) *ᵥ Ω = 0 ∧
      ((linkMatrix G a h).map ((↑) : ℝ → ℂ) - ((linkGap (Fintype.card G) a h : ℝ) : ℂ) •
        (1 - vecMulVec Ω (star Ω))).PosSemidef := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set A : G → ℝ := fun _ ↦ √a * (√q)⁻¹ with hA
  set B : G → ℝ := Pi.single 1 √h with hB
  have hAA : A ⬝ᵥ A = a := by
    simp only [hA, dotProduct, sum_const, card_univ, nsmul_eq_mul, ← hq]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt ha, ← mul_inv, Real.mul_self_sqrt hq0.le]
    field_simp
  have hBB : B ⬝ᵥ B = h := by
    rw [hB, single_dotProduct, Pi.single_eq_same, Real.mul_self_sqrt hh]
  have hAB : A ⬝ᵥ B = √a * (√q)⁻¹ * √h := by rw [hB, dotProduct_single]
  have hgap : √((a - h) ^ 2 + (2 * (√a * (√q)⁻¹ * √h)) ^ 2) = linkGap q a h := by
    rw [linkGap]
    congr 2
    rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt ha, Real.sq_sqrt hh, Real.sq_sqrt hq0.le]
    field_simp
    ring
  obtain ⟨Ω, h1, h2, C, h3⟩ := exists_gap_two_rankOne hAA hBB hAB (by rwa [hgap])
  rw [hgap] at h2 h3
  have hT : linkMatrix G a h = ((a + h + linkGap q a h) / 2) • (1 : Matrix G G ℝ) -
      (vecMulVec A A + vecMulVec B B) := by
    ext x y
    have h4 : √a * (√q)⁻¹ * (√a * (√q)⁻¹) = a * q⁻¹ := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt ha, ← mul_inv, Real.mul_self_sqrt hq0.le]
    have h5 : B x * B y = if x = 1 ∧ y = 1 then h else 0 := by
      by_cases hx : x = 1 <;> by_cases hy : y = 1 <;>
        simp [hB, hx, hy, Real.mul_self_sqrt hh]
    simp only [linkMatrix, of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, vecMulVec_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, h5]
    rw [← hq, hA, h4]
  have hstar : star (fun x ↦ (Ω x : ℂ)) = fun x ↦ (Ω x : ℂ) := funext fun x ↦ Complex.conj_ofReal _
  refine ⟨fun x ↦ (Ω x : ℂ), ?_, ?_, ?_⟩
  · rw [hstar]
    simp only [dotProduct] at h1 ⊢
    exact_mod_cast h1
  · have h4 : linkMatrix G a h *ᵥ Ω = 0 := by
      rw [hT, sub_mulVec, smul_mulVec, one_mulVec, h2, sub_self]
    funext x
    have h5 := congrFun h4 x
    simp only [mulVec, dotProduct, Pi.zero_apply] at h5 ⊢
    simp only [Matrix.map_apply]
    exact_mod_cast h5
  · have h4 : (linkMatrix G a h).map ((↑) : ℝ → ℂ) - ((linkGap q a h : ℝ) : ℂ) •
        (1 - vecMulVec (fun x ↦ (Ω x : ℂ)) (star fun x ↦ (Ω x : ℂ))) =
          (C.map ((↑) : ℝ → ℂ))ᴴ * C.map ((↑) : ℝ → ℂ) := by
      rw [← hT] at h3
      ext x y
      have h5 := congrArg ((↑) : ℝ → ℂ) (congrFun (congrFun h3 x) y)
      rw [hstar]
      simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
        Matrix.mul_apply, transpose_apply, conjTranspose_apply, Matrix.map_apply,
        Complex.star_def, Complex.conj_ofReal, Matrix.one_apply] at h5 ⊢
      push_cast at h5
      rw [← h5]
      split_ifs <;> simp
    rw [h4]
    exact posSemidef_conjTranspose_mul_self _

/-! ### The terms with four links -/

/-- The links of a plaquette. -/
def plaquetteSupport (v : ZMod L × ZMod L) : Finset (TorusLink L L) :=
  {(v, false), ((v.1 + 1, v.2), true), ((v.1, v.2 + 1), false), (v, true)}

/-- The links with an end at a vertex. -/
def starSupport (v : ZMod L × ZMod L) : Finset (TorusLink L L) :=
  {(v, false), (v, true), ((v.1 - 1, v.2), false), ((v.1, v.2 - 1), true)}

variable (L) in
/-- The links of the terms. -/
def termSupport : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L) → Finset (TorusLink L L) :=
  Sum.elim plaquetteSupport starSupport

theorem card_termSupport_le (i : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)) :
    (termSupport L i).card ≤ 4 := by
  rcases i with v | v <;> exact card_le_four

theorem card_termSupport_filter_le (e : TorusLink L L) :
    (univ.filter fun i ↦ e ∈ termSupport L i).card ≤ 4 := by
  obtain ⟨w, d⟩ := e
  have h1 : (univ.filter fun i ↦ (w, d) ∈ termSupport L i) ⊆
      ({.inl w, .inl (if d then (w.1 - 1, w.2) else (w.1, w.2 - 1)), .inr w,
        .inr (if d then (w.1, w.2 + 1) else (w.1 + 1, w.2))} :
          Finset ((ZMod L × ZMod L) ⊕ (ZMod L × ZMod L))) := fun i hi ↦ by
    have h2 := (mem_filter.1 hi).2
    rcases i with v | v <;>
      simp only [termSupport, Sum.elim_inl, Sum.elim_inr, plaquetteSupport, starSupport,
        mem_insert, mem_singleton] at h2 <;>
      cases d <;>
      simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false,
        false_or, or_false] at h2 <;>
      rcases h2 with rfl | rfl <;> simp
  exact (card_le_card h1).trans card_le_four

theorem norm_insMatrix_le (f : TorusLink L L → G) :
    ‖insMatrix (1 : TorusLink L L → Dual G) f‖ ≤ 1 := by
  have h1 : (insMatrix (1 : TorusLink L L → Dual G) f)ᴴ *
      insMatrix (1 : TorusLink L L → Dual G) f = 1 := by
    rw [conjTranspose_insMatrix, linkPhase_one, one_smul, inv_one]
    ext g g'
    rw [insMatrix_mul_apply, linkPhase_one, one_mul, insMatrix, of_apply, linkPhase_one,
      inv_mul_cancel_right, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  have h2 := CStarRing.norm_star_mul_self (x := insMatrix (1 : TorusLink L L → Dual G) f)
  rw [star_eq_conjTranspose, h1] at h2
  have h3 : ‖(1 : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ)‖ = 1 := norm_one
  rw [h3] at h2
  nlinarith [norm_nonneg (insMatrix (1 : TorusLink L L → Dual G) f)]

theorem insMatrix_mem_supported {D : Finset (TorusLink L L)} {f : TorusLink L L → G}
    (hf : ∀ e ∉ D, f e = 1) : insMatrix (1 : TorusLink L L → Dual G) f ∈
      supportedOperators (fun _ : TorusLink L L ↦ G) D := by
  refine ⟨fun σ τ ⟨e, he, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · refine ite_eq_right fun h ↦ hne ?_
    rw [h, Pi.mul_apply, hf e he, mul_one]
  · simp only [insMatrix, of_apply, linkPhase_one]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
    · funext e
      by_cases he : e ∈ D
      · rw [← h2 e he, h, Pi.mul_apply, Pi.mul_apply, h1 e he]
      · rw [← h4 e he, Pi.mul_apply, hf e he, mul_one]
    · funext e
      by_cases he : e ∈ D
      · rw [h2 e he, h, Pi.mul_apply, Pi.mul_apply, h1 e he]
      · rw [← h3 e he, Pi.mul_apply, hf e he, mul_one]

/-- The projection on trivial holonomy. -/
def flatMatrix (p : ZMod L × ZMod L) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ :=
  diagonal fun g ↦ if flux (torusPlaquettes L L) g p = 1 then 1 else 0

/-- The mean over the gauge transformations at a vertex. -/
def vertexMatrix (v : ZMod L × ZMod L) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ k : G, insMatrix (1 : TorusLink L L → Dual G)
    (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v k) 1)

theorem flatMatrix_mem (p : ZMod L × ZMod L) : flatMatrix (G := G) p ∈
    supportedOperators (fun _ : TorusLink L L ↦ G) (termSupport L (.inl p)) := by
  refine ManyBody.diagonal_mem_supportedOperators (X := fun _ : TorusLink L L ↦ G)
    (f := fun g ↦ if flux (torusPlaquettes L L) g p = 1 then 1 else 0) fun g g' h ↦ ?_
  rw [flux_eq, flux_eq, h _ (by simp [termSupport, plaquetteSupport]),
    h ((p.1 + 1, p.2), true) (by simp [termSupport, plaquetteSupport]),
    h ((p.1, p.2 + 1), false) (by simp [termSupport, plaquetteSupport]),
    h (p, true) (by simp [termSupport, plaquetteSupport])]

theorem vertexMatrix_mem (v : ZMod L × ZMod L) : vertexMatrix (G := G) v ∈
    supportedOperators (fun _ : TorusLink L L ↦ G) (termSupport L (.inr v)) := by
  refine StarSubalgebra.smul_mem _ (sum_mem fun k _ ↦ insMatrix_mem_supported fun e he ↦ ?_) _
  simp only [termSupport, Sum.elim_inr, starSupport, mem_insert, mem_singleton, not_or] at he
  obtain ⟨h1, h2, h3, h4⟩ := he
  rw [gaugeAct_single]
  simp [h1, h2, h3, h4]

theorem norm_flatMatrix_le (p : ZMod L × ZMod L) : ‖flatMatrix (G := G) p‖ ≤ 1 := by
  rw [flatMatrix, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun g ↦ ?_
  split_ifs <;> simp

theorem norm_vertexMatrix_le (v : ZMod L × ZMod L) : ‖vertexMatrix (G := G) v‖ ≤ 1 := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  rw [vertexMatrix, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hq, mul_one]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun k _ ↦
    norm_insMatrix_le _).trans_eq ?_)
  rw [card_univ, nsmul_eq_mul, mul_one]

variable (G L) in
/-- **The terms with four links**, `-b Q_p` and `-J R_v`. -/
def strongTerms (b J : ℝ) : Interaction (fun _ : TorusLink L L ↦ G) (termSupport L) where
  term i := i.elim (fun p ↦ (-b : ℂ) • flatMatrix p) fun v ↦ (-J : ℂ) • vertexMatrix v
  mem i := by
    rcases i with p | v
    exacts [StarSubalgebra.smul_mem _ (flatMatrix_mem p) _,
      StarSubalgebra.smul_mem _ (vertexMatrix_mem v) _]

theorem norm_strongTerms_le (b J : ℝ) (i : (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)) :
    ‖(strongTerms G L b J).term i‖ ≤ max |b| |J| := by
  rcases i with p | v
  · change ‖(-b : ℂ) • flatMatrix p‖ ≤ _
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg b) (norm_flatMatrix_le p)).trans (le_max_left _ _)
  · change ‖(-J : ℂ) • vertexMatrix v‖ ≤ _
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg J) (norm_vertexMatrix_le v)).trans (le_max_right _ _)

/-! ### The Hamiltonian -/

variable (G L) in
/-- The Hamiltonian up to a constant. -/
def strongMatrix (a b J h : ℝ) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ :=
  ∑ e, piKronecker (Pi.mulSingle e ((linkMatrix G a h).map ((↑) : ℝ → ℂ))) +
    (strongTerms G L b J).hamiltonian

/-- An operator at one link. -/
theorem piKronecker_single_mulVec (e : TorusLink L L) (M : Matrix G G ℂ)
    (f : (TorusLink L L → G) → ℂ) (g : TorusLink L L → G) :
    (piKronecker (Pi.mulSingle e M) *ᵥ f) g = ∑ x, M (g e) x * f (Function.update g e x) := by
  have h1 : ∀ g' : TorusLink L L → G, piKronecker (Pi.mulSingle e M) g g' =
      ∑ x, if g' = Function.update g e x then M (g e) x else 0 := fun g' ↦ by
    rw [piKronecker, of_apply, ← mul_prod_erase univ
      (fun k ↦ (Pi.mulSingle e M : TorusLink L L → Matrix G G ℂ) k (g k)
      (g' k)) (mem_univ e), Pi.mulSingle_eq_same]
    by_cases h : ∀ e' ≠ e, g' e' = g e'
    · have h2 : ∀ x, g' = Function.update g e x ↔ x = g' e := fun x ↦ by
        constructor
        · rintro rfl
          exact (Function.update_self e x g).symm
        · rintro rfl
          funext e'
          by_cases he : e' = e
          · subst he; simp
          · rw [Function.update_of_ne he, h e' he]
      have h3 : ∏ e' ∈ univ.erase e, (Pi.mulSingle e M : TorusLink L L → Matrix G G ℂ) e' (g e')
          (g' e') = 1 := prod_eq_one fun e' he' ↦ by
        have he := ne_of_mem_erase he'
        rw [Pi.mulSingle_eq_of_ne he, h e' he]
        exact Matrix.one_apply_eq _
      rw [h3, mul_one]
      simp only [h2, sum_ite_eq', mem_univ, ite_true]
    · push Not at h
      obtain ⟨e', he, hne⟩ := h
      rw [prod_eq_zero (mem_erase.2 ⟨he, mem_univ e'⟩), mul_zero, sum_eq_zero fun x _ ↦ ?_]
      · refine ite_eq_right fun h2 ↦ hne ?_
        rw [h2, Function.update_of_ne he]
      · rw [Pi.mulSingle_eq_of_ne he]
        exact Matrix.one_apply_ne (Ne.symm hne)
  simp only [mulVec, dotProduct, h1, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ by rw [sum_ite_eq' univ, ite_eq_left (mem_univ _)]

/-- **The matrix and the Hamiltonian.** -/
theorem strongMatrix_mulVec (a b J h : ℝ) (f : (TorusLink L L → G) → ℂ) :
    strongMatrix G L a b J h *ᵥ f = twoFieldOperator G L a b J h f +
      ((((linkGap (Fintype.card G) a h - a - h) * L ^ 2 - (b + J) * L ^ 2 : ℝ)) : ℂ) • f := by
  set t : ℝ := (a + h + linkGap (Fintype.card G) a h) / 2 with ht
  have hE : (Fintype.card (TorusLink L L) : ℂ) = 2 * L ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast
    ring
  have hV : (Fintype.card (ZMod L × ZMod L) : ℂ) = L ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have h1 : ∀ (e : TorusLink L L) (g : TorusLink L L → G),
      (piKronecker (Pi.mulSingle e ((linkMatrix G a h).map ((↑) : ℝ → ℂ))) *ᵥ f) g =
        t * f g - a * ((Fintype.card G : ℂ)⁻¹ * ∑ x, f (Function.update g e x)) -
          h * if g e = 1 then f g else 0 := fun e g ↦ by
    have h2 : ∀ x, ((linkMatrix G a h (g e) x : ℝ) : ℂ) * f (Function.update g e x) =
        (if g e = x then t * f (Function.update g e x) else 0) -
          a * (Fintype.card G : ℂ)⁻¹ * f (Function.update g e x) -
            if (1 : G) = x then (if g e = 1 then h * f (Function.update g e x) else 0) else 0 :=
      fun x ↦ by
        by_cases hx : x = 1 <;> by_cases h3 : g e = x <;> by_cases h4 : g e = 1 <;>
          simp [linkMatrix, hx, h3, h4, ← ht, eq_comm] <;> ring
    rw [piKronecker_single_mulVec]
    simp only [Matrix.map_apply, h2, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true,
      Function.update_eq_self, ← mul_sum]
    have h3 : (if g e = 1 then (h : ℂ) * f (Function.update g e 1) else 0) =
        h * if g e = 1 then f g else 0 := by
      split_ifs with h4
      · rw [← h4, Function.update_eq_self]
      · rw [mul_zero]
    rw [h3, mul_assoc (a : ℂ)]
  have h2 : ∀ (p : ZMod L × ZMod L) (g : TorusLink L L → G), (flatMatrix p *ᵥ f) g =
      if flux (torusPlaquettes L L) g p = 1 then f g else 0 := fun p g ↦ by
    rw [flatMatrix, mulVec_diagonal, ite_mul, one_mul, zero_mul]
  have h3 : ∀ (v : ZMod L × ZMod L) (g : TorusLink L L → G), (vertexMatrix v *ᵥ f) g =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ x, f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) g) := fun v g ↦ by
    rw [vertexMatrix, smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [insMatrix_mulVec, AbelianPotts.linkShift, gaugeAct_eq_mul _ g, mul_comm g]
    simp
  funext g
  have h4 : ((strongTerms G L b J).hamiltonian *ᵥ f) g =
      -b * ∑ p, (if flux (torusPlaquettes L L) g p = 1 then f g else 0) -
        J * ∑ v, ((Fintype.card G : ℂ)⁻¹ *
          ∑ x, f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) g)) := by
    have h5 : (strongTerms G L b J).hamiltonian =
        (∑ p, (-b : ℂ) • flatMatrix p) + ∑ v, (-J : ℂ) • vertexMatrix v :=
      Fintype.sum_sum_type _
    rw [h5, add_mulVec, sum_mulVec, sum_mulVec, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul, h2, h3, ← mul_sum]
    ring
  rw [strongMatrix, add_mulVec, sum_mulVec, Pi.add_apply, Finset.sum_apply, h4, Pi.add_apply,
    twoFieldOperator]
  simp only [h1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hE, hV, ← mul_sum,
    Pi.smul_apply, smul_eq_mul]
  rw [ht]
  push_cast
  ring

/-! ### One level -/

variable (G) in
/-- **One ground state with a gap of at least `g`** on the `L × L` torus. -/
def HasOneLevel (L : ℕ) [NeZero L] (a b J h g : ℝ) : Prop :=
  ∃ (E₀ : ℝ) (Ω : (TorusLink L L → G) → ℂ), Ω ≠ 0 ∧
    twoFieldOperator G L a b J h Ω = (E₀ : ℂ) • Ω ∧
    ∀ φ, φ ≠ 0 → ∀ μ : ℂ, twoFieldOperator G L a b J h φ = μ • φ →
      ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ {Ω} ∨ E₀ + g ≤ x)

/-- The energies are real. -/
theorem exists_real_energy {a b J h : ℝ} {φ : (TorusLink L L → G) → ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (hμ : twoFieldOperator G L a b J h φ = μ • φ) : ∃ x : ℝ, μ = x := by
  set hM := isHermitian_fieldMatrix (G := G) (L := L) a b J h
  set K : ℝ := (2 * a + b + J + 2 * h) * L ^ 2 with hK
  have h1 : (fieldMatrix G L a b J h).map ((↑) : ℝ → ℂ) *ᵥ φ = ((K : ℂ) - μ) • φ := by
    rw [twoFieldOperator_eq] at hμ
    rw [sub_smul, ← hμ, sub_sub_cancel]
  obtain ⟨i, hi⟩ : ∃ i, hM.coefficient φ i ≠ 0 := by
    by_contra! h2
    exact hφ (funext fun U ↦ by rw [hM.eq_sum_coefficient φ U]; simp [h2])
  have h2 := hM.eigenvalue_eq_of_coefficient_ne_zero h1 hi
  exact ⟨K - hM.eigenvalues i, by rw [Complex.ofReal_sub, ← h2, sub_sub_cancel]⟩

/-- **Strong fields: one ground state and a uniform gap**, on every torus. -/
theorem hasOneLevel_of_strong [Nontrivial G] {a b J h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hpos : 0 < a ^ 2 + h ^ 2)
    (hstrong : 160 * Real.exp 1 * max |b| |J| ≤ √(2 / Fintype.card G) * √(a ^ 2 + h ^ 2))
    (L : ℕ) [NeZero L] :
    HasOneLevel G L a b J h (4 / 5 * (√(2 / Fintype.card G) * √(a ^ 2 + h ^ 2))) := by
  have hq : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.one_lt_card (α := G)
  set ρ := √(2 / Fintype.card G) * √(a ^ 2 + h ^ 2) with hρ
  have hρ0 : 0 < ρ := mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hpos)
  set δ := linkGap (Fintype.card G) a h with hδ
  have hρδ : ρ ≤ δ := le_linkGap hq a h
  obtain ⟨Ω, h1, h2, h3⟩ := exists_link_gap (G := G) ha hh (hρ0.trans_le hρδ)
  set v := max |b| |J| with hv
  have hv0 : 0 ≤ v := (abs_nonneg b).trans (le_max_left _ _)
  have h4 : √2 ^ 4 = (4 : ℝ) := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]
    norm_num
  obtain ⟨E₀, ψ, h5, h6, h7, h8⟩ := ProductVacuum.exists_dressed_product
    (X := fun _ : TorusLink L L ↦ G) (Ω := fun _ ↦ Ω) (fun _ ↦ h1)
    (h := fun _ ↦ (linkMatrix G a h).map ((↑) : ℝ → ℂ)) (fun _ ↦ h2) (Δ := δ) (v := v)
    (hρ0.trans_le hρδ) (fun _ ↦ h3) (strongTerms G L b J) (k := 4) (d := 4) (by norm_num)
    card_termSupport_le card_termSupport_filter_le hv0 (norm_strongTerms_le b J)
    (by rw [h4]; push_cast; linarith) (H := strongMatrix G L a b J h) rfl
  set K : ℝ := (linkGap (Fintype.card G) a h - a - h) * L ^ 2 - (b + J) * L ^ 2 with hK
  have hψ : ψ ≠ 0 := fun h0 ↦ by
    rw [h0, dotProduct_zero] at h6
    exact zero_ne_one h6
  have hback : ∀ (φ : (TorusLink L L → G) → ℂ) (μ : ℂ), twoFieldOperator G L a b J h φ = μ • φ ↔
      strongMatrix G L a b J h *ᵥ φ = (μ + K) • φ := fun φ μ ↦ by
    rw [strongMatrix_mulVec, add_smul]
    exact (add_left_inj _).symm
  have h9 : twoFieldOperator G L a b J h ψ = (E₀ - K) • ψ := (hback ψ (E₀ - K)).2 (by
    rw [sub_add_cancel]
    exact h5)
  obtain ⟨x₀, hx₀⟩ := exists_real_energy hψ h9
  refine ⟨x₀, ψ, hψ, by rw [h9, hx₀], fun φ hφ μ hμ ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_real_energy hφ hμ
  refine ⟨x, hx, ?_⟩
  have h10 := (hback _ _).1 hμ
  by_cases h11 : μ + K = E₀
  · left
    rw [h11] at h10
    exact Submodule.mem_span_singleton.2 ⟨_, (h7 φ h10).symm⟩
  · right
    have h12 := h8 _ φ hφ h10 h11
    have h13 : E₀.re = x₀ + K := by
      have := congrArg Complex.re hx₀
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    rw [h13, hx, h4] at h12
    simp only [Complex.add_re, Complex.ofReal_re] at h12
    push_cast at h12
    linarith

end LGT.AbelianFields

end
