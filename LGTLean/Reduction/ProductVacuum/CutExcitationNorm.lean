/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.CutNorm
import LGTLean.Reduction.ProductVacuum.OperatorNorm
import QICLean.Analysis.TraceNorm.UnitDyadTesting

/-!
# The perturbation theory of a product vacuum in the trace norm across a cut

Let `A` be a set of sites. A function `f` of the configurations is a matrix with the configurations
of `A` as rows and those of the complement as columns, and `LGT.ProductVacuum.cutNorm A f` is its
trace norm, the sum of its Schmidt coefficients. This file shows that this norm has the properties
`LGT.ProductVacuum.IsExcitationNorm` on which the perturbation theory of a product vacuum rests
(`LGT.ProductVacuum.isExcitationNorm_cutSeminorm`), and bounds the terms of an interaction in the
norm `Σ_I ‖P_I f‖_1` of the blocks.

* **Functions of product form are enough.** A function is a sum `Σ_i s_i u_i ⊗ v_i` with
  `Σ_i s_i = ‖f‖_1` and vectors `u_i`, `v_i` of norm at most one. So a linear map is bounded by `C`
  if it is so on products (`LGT.ProductVacuum.seminorm_map_le_mul_cutNorm`).
* **The energy denominator.** If the energy is `α(x_A) + β(x_{A^c})` with `α ≥ α₀` and `β ≥ β₀` on
  the support of `f`, then `f / (α + β)` has norm at most `‖f‖_1 / (α₀ + β₀)`.
* **Fermions.** For the exchange factor of fermions in an order in which `A` comes first, the
  creation operator of an *even* function is, across the cut, a creation operator for an exchange
  factor that is a product of one for `A` and one for the complement: in the sign
  `(-1)^{p(x_{A^c}) p(y_A)}` the parity `p(x_{A^c})` is `p(x_A)`
  (`LGT.ProductVacuum.ExchangeFactor.FactorsAlong`). So the trace norm has the same properties for
  it (`LGT.ProductVacuum.isExcitationNorm_cutSeminorm_of_factorsAlong`).
* **Terms.** If `V = Σ_i a_i ⊗ b_i` acts on at most `k` sites, `Σ_i ‖a_i u‖² ≤ a² ‖u‖²` and
  `Σ_i ‖b_i v‖² ≤ b² ‖v‖²`, then `V` has norm at most `2^{k/2} a b`
  (`LGT.ProductVacuum.excNorm_cut_mulVec_le`). The number of states of a site does not enter, and
  neither does the number of the products.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody Matrix
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {A : Finset E}

/-! ### Functions of product form -/

/-- A sum over the configurations of a product of functions on the two sides of the cut. -/
theorem sum_cut_mul (G : RegionConfig X A → ℂ) (H : ComplConfig X A → ℂ) :
    ∑ x : Config X, G (fun e ↦ x e) * H (fun e ↦ x e) = (∑ a, G a) * ∑ b, H b := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (cutEquiv X A).sum_comp]
  rfl

private theorem ite_and_mul {P Q : Prop} [Decidable P] [Decidable Q] (a b a' b' s t : ℂ) :
    (if P ∧ Q then a * b * (a' * b') * (s * t) else 0) =
      (if P then a * a' * s else 0) * if Q then b * b' * t else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  ring

/-- The function `g(x_A) h(x_{A^c})`. -/
def cutProduct (g : RegionConfig X A → ℂ) (h : ComplConfig X A → ℂ) (x : Config X) : ℂ :=
  g (fun e ↦ x e) * h fun e ↦ x e

theorem cutNorm_cutProduct_le (g : RegionConfig X A → ℂ) (h : ComplConfig X A → ℂ) :
    cutNorm A (WithLp.toLp 1 (cutProduct g h)) ≤ ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 h‖ := by
  have h1 : cutMatrix A (WithLp.toLp 1 (cutProduct g h)) =
      euclideanOuterProduct (WithLp.toLp 2 g) (WithLp.toLp 2 (star h)) := by
    ext a b
    obtain ⟨z, hz⟩ := (cutEquiv X A).surjective (a, b)
    obtain ⟨rfl, rfl⟩ : (fun e : {e // e ∈ A} ↦ z e) = a ∧ (fun e : {e // e ∉ A} ↦ z e) = b :=
      Prod.ext_iff.1 hz
    rw [cutMatrix_apply_restrict]
    simp [cutProduct, euclideanOuterProduct, vecMulVec_apply]
  have h2 : ‖WithLp.toLp 2 (star h)‖ = ‖WithLp.toLp 2 h‖ := by
    simp [EuclideanSpace.norm_eq]
  rw [cutNorm, h1, ← h2]
  exact traceNorm_euclideanOuterProduct_le _ _

/-- **A function is a sum of products** whose norms sum to the trace norm. -/
theorem exists_eq_sum_cutProduct (f : L1 (Config X)) :
    ∃ (r : ℕ) (s : Fin r → ℝ) (u : Fin r → RegionConfig X A → ℂ) (v : Fin r → ComplConfig X A → ℂ),
      (∀ i, 0 ≤ s i) ∧ (∀ i, s i ≠ 0 → ‖WithLp.toLp 2 (u i)‖ = 1) ∧
        (∀ i, ‖WithLp.toLp 2 (v i)‖ = 1) ∧ ∑ i, s i = cutNorm A f ∧
          f = ∑ i, (s i : ℂ) • WithLp.toLp 1 (cutProduct (u i) (v i)) := by
  obtain ⟨s, u, v, hs, hu, hv, hsum, hf⟩ := exists_weighted_unit_dyads (cutMatrix A f)
  refine ⟨_, s, fun i ↦ WithLp.ofLp (u i), fun i ↦ star (WithLp.ofLp (v i)), hs, hu, fun i ↦ ?_,
    hsum, ?_⟩
  · rw [← hv i]
    simp [EuclideanSpace.norm_eq]
  · ext x
    rw [← cutMatrix_apply_restrict (A := A) f x, hf]
    simp [Matrix.sum_apply, cutProduct, euclideanOuterProduct, vecMulVec_apply]

/-- **Bounds on products are bounds in the trace norm**: a linear map that maps the products `g ⊗ h`
to vectors of size at most `C ‖g‖ ‖h‖` maps `f` to a vector of size at most `C ‖f‖_1`. -/
theorem seminorm_map_le_mul_cutNorm {V : Type*} [AddCommGroup V] [Module ℂ V] (N : Seminorm ℂ V)
    (L : L1 (Config X) →ₗ[ℂ] V) {C : ℝ}
    (h : ∀ (g : RegionConfig X A → ℂ) (h : ComplConfig X A → ℂ),
      N (L (WithLp.toLp 1 (cutProduct g h))) ≤ C * (‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 h‖))
    (f : L1 (Config X)) : N (L f) ≤ C * cutNorm A f := by
  obtain ⟨r, s, u, v, hs, hu, hv, hsum, hf⟩ := exists_eq_sum_cutProduct (A := A) f
  rw [← hsum]
  conv_lhs => rw [hf]
  rw [map_sum, Finset.mul_sum]
  refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [map_smul, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (hs i), mul_comm C]
  by_cases h0 : s i = 0
  · simp [h0]
  · refine mul_le_mul_of_nonneg_left ((h _ _).trans_eq ?_) (hs i)
    rw [hu i h0, hv i, one_mul, mul_one]

/-! ### Excited sites and products -/

variable (A) in
omit [∀ e, Fintype (X e)] in
/-- The excited sites on the two sides of a cut. -/
theorem excited_eq_iff (x : Config X) (I : Finset E) : excited o x = I ↔
    excited (fun e : {e // e ∈ A} ↦ o e) (fun e ↦ x e) = I.subtype (· ∈ A) ∧
      excited (fun e : {e // e ∉ A} ↦ o e) (fun e ↦ x e) = I.subtype (· ∉ A) := by
  simp only [Finset.ext_iff, mem_excited, Finset.mem_subtype, Subtype.forall, ← forall_and]
  refine forall_congr' fun e ↦ ?_
  by_cases he : e ∈ A <;> simp [he]

omit [∀ e, Fintype (X e)] in
/-- The blocks of a product are products of blocks. -/
theorem part_cutProduct (I : Finset E) (g : RegionConfig X A → ℂ) (h : ComplConfig X A → ℂ) :
    part o I (cutProduct g h) = cutProduct (part (fun e ↦ o e) (I.subtype (· ∈ A)) g)
      (part (fun e ↦ o e) (I.subtype (· ∉ A)) h) := by
  funext x
  simp only [part, cutProduct, excited_eq_iff A x I]
  split_ifs <;> simp_all

theorem norm_toLp_part_le {E' : Type*} [Fintype E'] [DecidableEq E'] {X' : E' → Type*}
    [∀ e, Fintype (X' e)] [∀ e, DecidableEq (X' e)] (o' : Config X') (I : Finset E')
    (g : Config X' → ℂ) : ‖WithLp.toLp 2 (part o' I g)‖ ≤ ‖WithLp.toLp 2 g‖ :=
  norm_toLp_mono fun x ↦ by
    rw [part]
    split_ifs
    · exact le_rfl
    · simp

/-! ### Exchange factors across a cut -/

variable {σA : ExchangeFactor fun e : {e // e ∈ A} ↦ o e}
  {σB : ExchangeFactor fun e : {e // e ∉ A} ↦ o e}

omit [∀ e, Fintype (X e)] [Fintype E] [DecidableEq E] [∀ e, DecidableEq (X e)] in
/-- The two sides of a configuration without common excited sites. -/
theorem Apart.restrict {x y : Config X} (h : Apart o x y) (P : E → Prop) :
    Apart (fun e : {e // P e} ↦ o e) (fun e ↦ x e) (fun e ↦ y e) := fun e ↦ h e

/-- **The product of exchange factors** for a set of sites and its complement. -/
def ExchangeFactor.prod (σA : ExchangeFactor fun e : {e // e ∈ A} ↦ o e)
    (σB : ExchangeFactor fun e : {e // e ∉ A} ↦ o e) : ExchangeFactor o where
  factor x y := σA.factor (fun e ↦ x e) (fun e ↦ y e) * σB.factor (fun e ↦ x e) (fun e ↦ y e)
  norm_factor x y := by rw [norm_mul, σA.norm_factor, σB.norm_factor, one_mul]
  factor_vacuum x := by rw [σA.factor_vacuum, σB.factor_vacuum, one_mul]
  cocycle x y z hxy hxz hyz := by
    have h1 := σA.cocycle _ _ _ (hxy.restrict (· ∈ A)) (hxz.restrict (· ∈ A))
      (hyz.restrict (· ∈ A))
    have h2 := σB.cocycle _ _ _ (hxy.restrict (· ∉ A)) (hxz.restrict (· ∉ A))
      (hyz.restrict (· ∉ A))
    exact (mul_mul_mul_comm _ _ _ _).trans
      ((congrArg₂ (· * ·) h1 h2).trans (mul_mul_mul_comm _ _ _ _))

variable (A) in
/-- **An exchange factor that factorizes along a cut** on the central configurations: for these it
is the product of exchange factors for the two sides. Fermions have this property if the sites of
`A` come first in their order. -/
def ExchangeFactor.FactorsAlong (σ : ExchangeFactor o)
    (σA : ExchangeFactor fun e : {e // e ∈ A} ↦ o e)
    (σB : ExchangeFactor fun e : {e // e ∉ A} ↦ o e) : Prop :=
  ∀ x, σ.IsCentral x → ∀ y, Apart o x y → σ.factor x y = (σA.prod σB).factor x y

omit [Fintype E] [∀ e, Fintype (X e)] in
variable (o A) in
theorem factorsAlong_trivial :
    (ExchangeFactor.trivial o).FactorsAlong A (.trivial _) (.trivial _) :=
  fun _ _ _ _ ↦ (one_mul 1).symm

/-- The creation operators of central functions see the factors on the two sides only. -/
theorem ExchangeFactor.FactorsAlong.creation_eq {σ : ExchangeFactor o}
    (hσ : σ.FactorsAlong A σA σB) {T : Config X → ℂ} (hT : σ.IsCentralFun T) :
    creation σ T = creation (σA.prod σB) T := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : T x = 0
  · rw [hx, zero_smul, zero_smul]
  · congr 1
    refine ext_ket fun y ↦ ?_
    rw [create_ket, create_ket]
    split_ifs with hxy
    · rw [hσ x (hT x hx) y hxy]
    · rfl

/-- **Creation of products**: `a†(g ⊗ h) (g' ⊗ h') = (a†(g) g') ⊗ (a†(h) h')`. -/
theorem creation_cutProduct (g g' : RegionConfig X A → ℂ) (h h' : ComplConfig X A → ℂ) :
    creation (σA.prod σB) (cutProduct g h) (WithLp.toLp 1 (cutProduct g' h')) =
      WithLp.toLp 1 (cutProduct
        (WithLp.ofLp (creation σA g (WithLp.toLp 1 g')))
        (WithLp.ofLp (creation σB h (WithLp.toLp 1 h')))) := by
  ext z
  have hiff : ∀ x y : Config X, (Apart o x y ∧ join o x y = z) ↔
      (Apart (fun e : {e // e ∈ A} ↦ o e) (fun e ↦ x e) (fun e ↦ y e) ∧
        join (fun e : {e // e ∈ A} ↦ o e) (fun e ↦ x e) (fun e ↦ y e) =
          fun e : {e // e ∈ A} ↦ z e) ∧
      (Apart (fun e : {e // e ∉ A} ↦ o e) (fun e ↦ x e) (fun e ↦ y e) ∧
        join (fun e : {e // e ∉ A} ↦ o e) (fun e ↦ x e) (fun e ↦ y e) =
          fun e : {e // e ∉ A} ↦ z e) := by
    intro x y
    simp only [Apart, funext_iff, join, Subtype.forall, ← forall_and]
    refine forall_congr' fun e ↦ ?_
    by_cases he : e ∈ A <;> simp [he]
  change creation (σA.prod σB) (cutProduct g h) (WithLp.toLp 1 (cutProduct g' h')) z = _ * _
  rw [creation_apply, creation_apply, creation_apply]
  have h1 : ∀ x y : Config X, (if Apart o x y ∧ join o x y = z then
      cutProduct g h x * (WithLp.toLp 1 (cutProduct g' h')) y *
        (σA.prod σB).factor x y else 0) =
      if (Apart (fun e : {e // e ∈ A} ↦ o e) (fun e ↦ x e) (fun e ↦ y e) ∧
        join (fun e : {e // e ∈ A} ↦ o e) (fun e ↦ x e) (fun e ↦ y e) =
          fun e : {e // e ∈ A} ↦ z e) ∧
      (Apart (fun e : {e // e ∉ A} ↦ o e) (fun e ↦ x e) (fun e ↦ y e) ∧
        join (fun e : {e // e ∉ A} ↦ o e) (fun e ↦ x e) (fun e ↦ y e) =
          fun e : {e // e ∉ A} ↦ z e) then cutProduct g h x * cutProduct g' h' y *
            (σA.factor (fun e ↦ x e) (fun e ↦ y e) * σB.factor (fun e ↦ x e) (fun e ↦ y e))
          else 0 :=
    fun x y ↦ if_congr (hiff x y) rfl rfl
  simp only [h1]
  rw [← sum_cut_mul (A := A)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← sum_cut_mul (A := A)]
  exact Finset.sum_congr rfl fun y _ ↦ ite_and_mul _ _ _ _ _ _

/-! ### The energy denominator -/

/-- Multiplication by a product of two bounded functions, one on each side of the cut. -/
theorem cutNorm_mul_le {p : RegionConfig X A → ℂ} {q : ComplConfig X A → ℂ} {P Q : ℝ}
    (hp : ∀ a, ‖p a‖ ≤ P) (hq : ∀ b, ‖q b‖ ≤ Q) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (f : Config X → ℂ) :
    cutNorm A (WithLp.toLp 1 fun x ↦ cutProduct p q x * f x) ≤
      P * Q * cutNorm A (WithLp.toLp 1 f) := by
  let L : L1 (Config X) →ₗ[ℂ] L1 (Config X) :=
    { toFun f := WithLp.toLp 1 fun x ↦ cutProduct p q x * f x
      map_add' f g := by ext x; simp [mul_add]
      map_smul' c f := by ext x; simp [mul_left_comm] }
  have key : ∀ {κ : Type _} [Fintype κ] {r g : κ → ℂ} {R : ℝ}, 0 ≤ R → (∀ a, ‖r a‖ ≤ R) →
      ‖WithLp.toLp 2 (r * g)‖ ≤ R * ‖WithLp.toLp 2 g‖ := fun {κ _ r g R} hR hr ↦ by
    have h1 : ‖WithLp.toLp 2 ((R : ℂ) • g)‖ = R * ‖WithLp.toLp 2 g‖ := by
      rw [WithLp.toLp_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hR]
    rw [← h1]
    refine norm_toLp_mono fun a ↦ ?_
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR]
    exact mul_le_mul_of_nonneg_right (hr a) (norm_nonneg _)
  refine seminorm_map_le_mul_cutNorm (cutSeminorm X A) L (fun g h ↦ ?_) (WithLp.toLp 1 f)
  have h1 : L (WithLp.toLp 1 (cutProduct g h)) = WithLp.toLp 1 (cutProduct (p * g) (q * h)) := by
    ext x
    change cutProduct p q x * cutProduct g h x = _
    simp only [cutProduct, Pi.mul_apply]
    ring
  rw [h1]
  refine (cutNorm_cutProduct_le _ _).trans ?_
  refine (mul_le_mul (key hP hp) (key hQ hq) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

/-- **The energy denominator in the trace norm.** Let `f` be supported on the configurations with
`x_A ∈ U` and `x_{A^c} ∈ W`, and let `α ≥ α₀ ≥ 0` on `U` and `β ≥ β₀ ≥ 0` on `W`, `α₀ + β₀ > 0`.
Then the trace norm of `f / (α + β)` is at most that of `f` divided by `α₀ + β₀`.

*Proof.* For large `K` the function `g = f / (α + β)` satisfies
`g = (K-α)/(K+α) g (K-β)/(K+β) + 2K f / ((K+α)(K+β))`. -/
theorem cutNorm_div_add_le {f : Config X → ℂ} {U : Set (RegionConfig X A)}
    {W : Set (ComplConfig X A)} (hf : ∀ x, f x ≠ 0 → (fun e : {e // e ∈ A} ↦ x e) ∈ U ∧
      (fun e : {e // e ∉ A} ↦ x e) ∈ W) {α : RegionConfig X A → ℝ} {β : ComplConfig X A → ℝ}
    {α₀ β₀ : ℝ} (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀) (hα : ∀ a ∈ U, α₀ ≤ α a) (hβ : ∀ b ∈ W, β₀ ≤ β b)
    (h0 : 0 < α₀ + β₀) :
    cutNorm A (WithLp.toLp 1 fun x ↦ f x /
      ((α (fun e ↦ x e) + β (fun e ↦ x e) : ℝ) : ℂ)) ≤
        (α₀ + β₀)⁻¹ * cutNorm A (WithLp.toLp 1 f) := by
  classical
  set g : Config X → ℂ := fun x ↦ f x / ((α (fun e ↦ x e) + β (fun e ↦ x e) : ℝ) : ℂ) with hg
  set K : ℝ := 1 + α₀ + β₀ + ∑ a, |α a| + ∑ b, |β b| with hK
  have hsα : 0 ≤ ∑ a, |α a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsβ : 0 ≤ ∑ b, |β b| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hKpos : 0 < K := by linarith
  have hαK : ∀ a, α a ≤ K := fun a ↦ by
    have := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun a ↦ |α a|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))
    linarith
  have hβK : ∀ b, β b ≤ K := fun b ↦ by
    have := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun b ↦ |β b|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b))
    linarith
  -- bounds of the two factors
  have hquot : ∀ {γ γ₀ : ℝ}, 0 ≤ γ₀ → γ₀ ≤ γ → γ ≤ K →
      ‖(((K - γ) / (K + γ) : ℝ) : ℂ)‖ ≤ (K - γ₀) / (K + γ₀) ∧
        ‖(((K + γ)⁻¹ : ℝ) : ℂ)‖ ≤ (K + γ₀)⁻¹ := fun {γ γ₀} h1 h2 h3 ↦ by
    have h4 : 0 < K + γ₀ := by linarith
    have h5 : 0 < K + γ := by linarith
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) h5.le),
      Real.norm_of_nonneg (inv_pos.2 h5).le]
    refine ⟨?_, by gcongr⟩
    rw [div_le_div_iff₀ h5 h4]
    nlinarith
  have hα₀K : α₀ ≤ K := by linarith
  have hβ₀K : β₀ ≤ K := by linarith
  have hP : 0 ≤ (K - α₀) / (K + α₀) := div_nonneg (by linarith) (by linarith)
  have hQ : 0 ≤ (K - β₀) / (K + β₀) := div_nonneg (by linarith) (by linarith)
  set p : RegionConfig X A → ℂ := fun a ↦ if a ∈ U then (((K - α a) / (K + α a) : ℝ) : ℂ) else 0
  set q : ComplConfig X A → ℂ := fun b ↦ if b ∈ W then (((K - β b) / (K + β b) : ℝ) : ℂ) else 0
  set r : RegionConfig X A → ℂ := fun a ↦ if a ∈ U then (((K + α a)⁻¹ : ℝ) : ℂ) else 0
  set t : ComplConfig X A → ℂ := fun b ↦ if b ∈ W then (((K + β b)⁻¹ : ℝ) : ℂ) else 0
  have hp : ∀ a, ‖p a‖ ≤ (K - α₀) / (K + α₀) := fun a ↦ by
    simp only [p]
    split_ifs with h
    exacts [(hquot hα₀ (hα a h) (hαK a)).1, by rwa [norm_zero]]
  have hq : ∀ b, ‖q b‖ ≤ (K - β₀) / (K + β₀) := fun b ↦ by
    simp only [q]
    split_ifs with h
    exacts [(hquot hβ₀ (hβ b h) (hβK b)).1, by rwa [norm_zero]]
  have hr : ∀ a, ‖r a‖ ≤ (K + α₀)⁻¹ := fun a ↦ by
    simp only [r]
    split_ifs with h
    exacts [(hquot hα₀ (hα a h) (hαK a)).2, by rw [norm_zero]; positivity]
  have ht : ∀ b, ‖t b‖ ≤ (K + β₀)⁻¹ := fun b ↦ by
    simp only [t]
    split_ifs with h
    exacts [(hquot hβ₀ (hβ b h) (hβK b)).2, by rw [norm_zero]; positivity]
  have hid : WithLp.toLp 1 g = (WithLp.toLp 1 (fun x ↦ cutProduct p q x * g x) : L1 (Config X)) +
      ((2 * K : ℝ) : ℂ) • WithLp.toLp 1 fun x ↦ cutProduct r t x * f x := by
    ext x
    change g x = cutProduct p q x * g x + ((2 * K : ℝ) : ℂ) * (cutProduct r t x * f x)
    by_cases hx : f x = 0
    · simp [hg, hx]
    obtain ⟨h1, h2⟩ := hf x hx
    have h3 := hα _ h1
    have h4 := hβ _ h2
    have h5 : ((K + α (fun e ↦ x e) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have h6 : ((K + β (fun e ↦ x e) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have h7 : ((α (fun e ↦ x e) + β (fun e ↦ x e) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by linarith)
    simp only [cutProduct, p, q, r, t, hg, ite_eq_left h1, ite_eq_left h2]
    push_cast at h5 h6 h7 ⊢
    field_simp
    ring
  have h1 : cutNorm A (WithLp.toLp 1 g) ≤
      (K - α₀) / (K + α₀) * ((K - β₀) / (K + β₀)) * cutNorm A (WithLp.toLp 1 g) +
        2 * K * ((K + α₀)⁻¹ * (K + β₀)⁻¹ * cutNorm A (WithLp.toLp 1 f)) := by
    conv_lhs => rw [hid]
    refine (cutNorm_add_le _ _).trans (add_le_add (cutNorm_mul_le hp hq hP hQ g) ?_)
    rw [cutNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact cutNorm_mul_le hr ht (by positivity) (by positivity) f
  set n := cutNorm A (WithLp.toLp 1 g)
  set m := cutNorm A (WithLp.toLp 1 f)
  have h2 : 0 < K + α₀ := by linarith
  have h3 : 0 < K + β₀ := by linarith
  have h4 : (K + α₀) * (K + β₀) * n ≤ (K - α₀) * (K - β₀) * n + 2 * K * m := by
    calc _ ≤ (K + α₀) * (K + β₀) * ((K - α₀) / (K + α₀) * ((K - β₀) / (K + β₀)) * n +
          2 * K * ((K + α₀)⁻¹ * (K + β₀)⁻¹ * m)) := by gcongr
      _ = _ := by field_simp
  rw [inv_mul_eq_div, le_div_iff₀ h0]
  refine le_of_mul_le_mul_left (a := 2 * K) ?_ (by positivity)
  linarith

/-! ### The trace norm as a norm of excitations -/

variable (o A) in
/-- The vacuum is a product. -/
theorem ket_eq_cutProduct : ket o = WithLp.toLp 1 (cutProduct (A := A)
    (WithLp.ofLp (ket fun e : {e // e ∈ A} ↦ o e))
    (WithLp.ofLp (ket fun e : {e // e ∉ A} ↦ o e))) := by
  ext x
  change ket o x = _ * _
  rw [ket_apply, ket_apply, ket_apply]
  have h2 : x = o ↔ (fun e : {e // e ∈ A} ↦ x e) = (fun e : {e // e ∈ A} ↦ o e) ∧
      (fun e : {e // e ∉ A} ↦ x e) = fun e : {e // e ∉ A} ↦ o e := by
    simp only [funext_iff, Subtype.forall, ← forall_and]
    refine forall_congr' fun e ↦ ?_
    by_cases he : e ∈ A <;> simp [he]
  by_cases h3 : (fun e : {e // e ∈ A} ↦ x e) = (fun e : {e // e ∈ A} ↦ o e) <;>
    by_cases h4 : (fun e : {e // e ∉ A} ↦ x e) = (fun e : {e // e ∉ A} ↦ o e) <;>
      simp [h2, h3, h4]

/-- The creation operator as a linear function of the excitations with the set `I` of excited
sites. -/
private def creationPart (σ : ExchangeFactor o) (I : Finset E) (f : L1 (Config X)) :
    L1 (Config X) →ₗ[ℂ] L1 (Config X) where
  toFun T := creation σ (part o I (WithLp.ofLp T)) f
  map_add' T T' := by rw [WithLp.ofLp_add, part_add, creation_add, add_apply]
  map_smul' c T := by
    rw [WithLp.ofLp_smul, part_smul]
    simp [creation, Finset.smul_sum, smul_smul, sum_apply]

/-- **The trace norm across a cut has the properties on which the perturbation theory of a product
vacuum rests**, for every exchange factor that factorizes along the cut. -/
theorem isExcitationNorm_cutSeminorm_of_factorsAlong {σ : ExchangeFactor o}
    (hσ : σ.FactorsAlong A σA σB) : IsExcitationNorm σ (cutSeminorm X A) where
  apply_le f x := by
    have h := seminorm_map_le_mul_cutNorm (A := A) (C := 1) (normSeminorm ℂ ℂ)
      (PiLp.proj 1 (fun _ : Config X ↦ ℂ) x).toLinearMap (fun g h ↦ ?_) f
    · rwa [one_mul] at h
    · change ‖g (fun e ↦ x e) * h fun e ↦ x e‖ ≤ _
      rw [one_mul, norm_mul]
      exact mul_le_mul (PiLp.norm_apply_le (WithLp.toLp 2 g) _)
        (PiLp.norm_apply_le (WithLp.toLp 2 h) _) (norm_nonneg _) (norm_nonneg _)
  ket_le := by
    rw [ket_eq_cutProduct o A]
    refine (cutNorm_cutProduct_le _ _).trans (le_of_eq ?_)
    have h2 := (PiLp.norm_single (p := 2) (β := fun _ : RegionConfig X A ↦ ℂ)
      (fun e ↦ o e) 1).trans norm_one
    have h3 := (PiLp.norm_single (p := 2) (β := fun _ : ComplConfig X A ↦ ℂ)
      (fun e ↦ o e) 1).trans norm_one
    exact (congrArg₂ (· * ·) h2 h3).trans (one_mul 1)
  creation_le I T f hTc hT := by
    rw [hσ.creation_eq hTc]
    have h1 : ∀ (g : RegionConfig X A → ℂ) (h : ComplConfig X A → ℂ) (f : L1 (Config X)),
        cutSeminorm X A (creation (σA.prod σB) (part o I (cutProduct g h)) f) ≤
          ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 h‖ * cutNorm A f := fun g h f ↦ by
      refine seminorm_map_le_mul_cutNorm (cutSeminorm X A)
        (creation (σA.prod σB) (part o I (cutProduct g h))).toLinearMap (fun g' h' ↦ ?_) f
      change cutNorm A (creation (σA.prod σB) (part o I (cutProduct g h))
        (WithLp.toLp 1 (cutProduct g' h'))) ≤ _
      rw [part_cutProduct, creation_cutProduct]
      refine (cutNorm_cutProduct_le _ _).trans ?_
      have h2 := (norm_toLp_creation_le 2 σA
        (T := part (fun e ↦ o e) (I.subtype (· ∈ A)) g) (fun x hx ↦ (ite_ne_right_iff.mp hx).1)
        (WithLp.toLp 1 g')).trans
        (mul_le_mul_of_nonneg_right (norm_toLp_part_le _ _ g) (norm_nonneg _))
      have h3 := (norm_toLp_creation_le 2 σB
        (T := part (fun e ↦ o e) (I.subtype (· ∉ A)) h) (fun x hx ↦ (ite_ne_right_iff.mp hx).1)
        (WithLp.toLp 1 h')).trans
        (mul_le_mul_of_nonneg_right (norm_toLp_part_le _ _ h) (norm_nonneg _))
      refine (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    have h2 := seminorm_map_le_mul_cutNorm (cutSeminorm X A) (creationPart (σA.prod σB) I f)
      (C := cutNorm A f) (fun g h ↦ (h1 g h f).trans_eq (mul_comm _ _)) (WithLp.toLp 1 T)
    have h3 : part o I T = T := by rw [part_eq o hT, ite_eq_left rfl]
    change cutNorm A (creation (σA.prod σB) (part o I T) f) ≤ _ at h2
    rw [h3] at h2
    exact h2.trans_eq (mul_comm _ _)
  energy_le ε Δ hΔ h0 hε I f hI hf := by
    have hsplit : ∀ x : Config X, ∑ e, ε e (x e) =
        ∑ e : {e // e ∈ A}, ε e (x e) + ∑ e : {e // e ∉ A}, ε e (x e) := fun x ↦ by
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ A) fun e ↦ ε e (x e)]
      congr!
    have hcard : (I.card : ℝ) = (I.subtype (· ∈ A)).card + (I.subtype (· ∉ A)).card := by
      rw [Finset.card_subtype, Finset.card_subtype]
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := I) (· ∈ A)).symm
    simp only [hsplit]
    have h1 := cutNorm_div_add_le (A := A) (f := f)
      (U := {a | excited (fun e : {e // e ∈ A} ↦ o e) a = I.subtype (· ∈ A)})
      (W := {b | excited (fun e : {e // e ∉ A} ↦ o e) b = I.subtype (· ∉ A)})
      (fun x hx ↦ (excited_eq_iff A x I).1 (hf x hx))
      (α := fun a ↦ ∑ e : {e // e ∈ A}, ε e (a e)) (β := fun b ↦ ∑ e : {e // e ∉ A}, ε e (b e))
      (α₀ := Δ * (I.subtype (· ∈ A)).card) (β₀ := Δ * (I.subtype (· ∉ A)).card)
      (by positivity) (by positivity)
      (fun a ha ↦ by
        rw [← show _ = _ from ha]
        exact mul_card_excited_le (o := fun e : {e // e ∈ A} ↦ o e)
          (ε := fun e : {e // e ∈ A} ↦ ε e) (fun e ↦ h0 e) (fun e ↦ hε e) a)
      (fun b hb ↦ by
        rw [← show _ = _ from hb]
        exact mul_card_excited_le (o := fun e : {e // e ∉ A} ↦ o e)
          (ε := fun e : {e // e ∉ A} ↦ ε e) (fun e ↦ h0 e) (fun e ↦ hε e) b)
      (by
        rw [← mul_add, ← hcard]
        exact mul_pos hΔ (by exact_mod_cast hI.card_pos))
    rw [← mul_add, ← hcard] at h1
    exact h1

/-- **The trace norm across a cut has the properties on which the perturbation theory of a product
vacuum rests.** -/
theorem isExcitationNorm_cutSeminorm (A : Finset E) :
    IsExcitationNorm (.trivial o) (cutSeminorm X A) :=
  isExcitationNorm_cutSeminorm_of_factorsAlong (factorsAlong_trivial o A)

/-! ### Terms of an interaction -/

/-- The norm of a product in the blocks. -/
theorem excNorm_cutProduct_le (g : RegionConfig X A → ℂ) (h : ComplConfig X A → ℂ) :
    excNorm (cutSeminorm X A) o (cutProduct g h) ≤
      blockNorm 2 (fun e : {e // e ∈ A} ↦ o e) g * blockNorm 2 (fun e : {e // e ∉ A} ↦ o e) h := by
  let φ : Finset E → Finset {e // e ∈ A} × Finset {e // e ∉ A} := fun I ↦
    (I.subtype (· ∈ A), I.subtype (· ∉ A))
  have hφ : Function.Injective φ := fun I J hIJ ↦ by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hIJ
    ext e
    by_cases he : e ∈ A
    · simpa [φ] using Finset.ext_iff.1 h1 ⟨e, he⟩
    · simpa [φ] using Finset.ext_iff.1 h2 ⟨e, he⟩
  let F : Finset {e // e ∈ A} × Finset {e // e ∉ A} → ℝ := fun q ↦
    ‖WithLp.toLp 2 (part (fun e : {e // e ∈ A} ↦ o e) q.1 g)‖ *
      ‖WithLp.toLp 2 (part (fun e : {e // e ∉ A} ↦ o e) q.2 h)‖
  calc _ ≤ ∑ I, F (φ I) := Finset.sum_le_sum fun I _ ↦ by
        rw [part_cutProduct]
        exact cutNorm_cutProduct_le _ _
    _ = ∑ q ∈ Finset.univ.map ⟨φ, hφ⟩, F q := (Finset.sum_map _ ⟨φ, hφ⟩ F).symm
    _ ≤ ∑ q, F q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ by positivity
    _ = _ := by
        rw [Fintype.sum_prod_type, blockNorm_eq_sum, blockNorm_eq_sum, Finset.sum_mul_sum]
        rfl

/-- **A term of an interaction in the trace norm of the blocks.** Let `V = Σ_i a_i ⊗ b_i`, with
matrices `a_i` on `A` and `b_i` on its complement that change the set of excited sites within the
set `s` of at most `k` sites only. If `Σ_i ‖a_i g‖² ≤ (a ‖g‖)²` and `Σ_i ‖b_i h‖² ≤ (b ‖h‖)²`, then
`V` has norm at most `2^{k/2} a b` in the norm `Σ_I ‖P_I f‖_1`. -/
theorem excNorm_cut_mulVec_le {V : Matrix (Config X) (Config X) ℂ} {κ : Type*} [Fintype κ]
    {a : κ → Matrix (RegionConfig X A) (RegionConfig X A) ℂ}
    {b : κ → Matrix (ComplConfig X A) (ComplConfig X A) ℂ}
    (hV : ∀ x y : Config X, V x y =
      ∑ i, a i (fun e ↦ x e) (fun e ↦ y e) * b i (fun e ↦ x e) (fun e ↦ y e))
    {s : Finset E} (ha : ∀ i x y, a i x y ≠ 0 → ∀ e : {e // e ∈ A}, e.val ∉ s →
      (x e = o e ↔ y e = o e))
    (hb : ∀ i x y, b i x y ≠ 0 → ∀ e : {e // e ∉ A}, e.val ∉ s → (x e = o e ↔ y e = o e))
    {k : ℕ} (hk : s.card ≤ k) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hα' : ∀ g, ∑ i, ‖WithLp.toLp 2 (a i *ᵥ g)‖ ^ 2 ≤ (α * ‖WithLp.toLp 2 g‖) ^ 2)
    (hβ' : ∀ h, ∑ i, ‖WithLp.toLp 2 (b i *ᵥ h)‖ ^ 2 ≤ (β * ‖WithLp.toLp 2 h‖) ^ 2)
    (f : Config X → ℂ) :
    excNorm (cutSeminorm X A) o (V *ᵥ f) ≤
      √2 ^ k * (α * β) * excNorm (cutSeminorm X A) o f := by
  have hcard : (s.subtype (· ∈ A)).card + (s.subtype (· ∉ A)).card ≤ k := by
    rw [Finset.card_subtype, Finset.card_subtype, Finset.card_filter_add_card_filter_not]
    exact hk
  have hmul : ∀ (g : RegionConfig X A → ℂ) (h : ComplConfig X A → ℂ),
      V *ᵥ cutProduct g h = ∑ i, cutProduct (a i *ᵥ g) (b i *ᵥ h) := fun g h ↦ by
    funext x
    simp only [Matrix.mulVec, dotProduct, hV, Finset.sum_apply, cutProduct]
    simp only [← sum_cut_mul (A := A), Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  -- one block of a product
  have key : ∀ (I : Finset E) (g : RegionConfig X A → ℂ) (h : ComplConfig X A → ℂ),
      excNorm (cutSeminorm X A) o (V *ᵥ part o I (cutProduct g h)) ≤
        √2 ^ k * (α * β) * (‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 h‖) := fun I g h ↦ by
    rw [part_cutProduct, hmul]
    set g' := part (fun e : {e // e ∈ A} ↦ o e) (I.subtype (· ∈ A)) g with hg'
    set h' := part (fun e : {e // e ∉ A} ↦ o e) (I.subtype (· ∉ A)) h with hh'
    refine (excNorm_sum_le _ o _ _).trans ?_
    have h1 : ∀ i, excNorm (cutSeminorm X A) o (cutProduct (a i *ᵥ g') (b i *ᵥ h')) ≤
        √2 ^ k * (‖WithLp.toLp 2 (a i *ᵥ g')‖ * ‖WithLp.toLp 2 (b i *ᵥ h')‖) := fun i ↦ by
      have h2 := blockNorm_two_mulVec_le_norm (fun e : {e // e ∈ A} ↦ o e)
        (s := s.subtype (· ∈ A)) (fun x y hxy e he ↦ ha i x y hxy e (by simpa using he)) le_rfl
        (I := I.subtype (· ∈ A)) (g := g') fun x hx ↦ (ite_ne_right_iff.mp hx).1
      have h3 := blockNorm_two_mulVec_le_norm (fun e : {e // e ∉ A} ↦ o e)
        (s := s.subtype (· ∉ A)) (fun x y hxy e he ↦ hb i x y hxy e (by simpa using he)) le_rfl
        (I := I.subtype (· ∉ A)) (g := h') fun x hx ↦ (ite_ne_right_iff.mp hx).1
      refine (excNorm_cutProduct_le _ _).trans ((mul_le_mul h2 h3 (blockNorm_nonneg _ _ _)
        (by positivity)).trans ?_)
      rw [mul_mul_mul_comm, ← pow_add]
      gcongr
      exact Real.one_le_sqrt.2 one_le_two
    refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    gcongr
    have h4 : ∑ i, ‖WithLp.toLp 2 (a i *ᵥ g')‖ * ‖WithLp.toLp 2 (b i *ᵥ h')‖ ≤
        α * ‖WithLp.toLp 2 g'‖ * (β * ‖WithLp.toLp 2 h'‖) := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      gcongr
      · exact Real.sqrt_le_iff.2 ⟨by positivity, hα' g'⟩
      · exact Real.sqrt_le_iff.2 ⟨by positivity, hβ' h'⟩
    refine h4.trans ?_
    rw [mul_mul_mul_comm]
    gcongr
    · exact norm_toLp_part_le _ _ g
    · exact norm_toLp_part_le _ _ h
  -- one block
  have key' : ∀ I : Finset E, excNorm (cutSeminorm X A) o (V *ᵥ part o I f) ≤
      √2 ^ k * (α * β) * cutNorm A (WithLp.toLp 1 (part o I f)) := fun I ↦ by
    let L : L1 (Config X) →ₗ[ℂ] L1 (Config X) :=
      { toFun f := WithLp.toLp 1 (V *ᵥ part o I (WithLp.ofLp f))
        map_add' f g := by
          rw [WithLp.ofLp_add, part_add, Matrix.mulVec_add, WithLp.toLp_add]
        map_smul' c f := by
          rw [WithLp.ofLp_smul, part_smul, Matrix.mulVec_smul, WithLp.toLp_smul]
          rfl }
    have h1 := seminorm_map_le_mul_cutNorm (excSeminorm (cutSeminorm X A) o) L
      (fun g h ↦ key I g h) (WithLp.toLp 1 (part o I f))
    have h2 : part o I (part o I f) = part o I f := by
      rw [part_eq o (f := part o I f) fun x hx ↦ (ite_ne_right_iff.mp hx).1, ite_eq_left rfl]
    change excNorm (cutSeminorm X A) o (V *ᵥ part o I (part o I f)) ≤ _ at h1
    rwa [h2] at h1
  calc _ = excNorm (cutSeminorm X A) o (∑ I, V *ᵥ part o I f) := by
        rw [← Matrix.mulVec_sum, sum_part]
    _ ≤ ∑ I, excNorm (cutSeminorm X A) o (V *ᵥ part o I f) := excNorm_sum_le _ o _ _
    _ ≤ ∑ I, √2 ^ k * (α * β) * cutNorm A (WithLp.toLp 1 (part o I f)) :=
        Finset.sum_le_sum fun I _ ↦ key' I
    _ = _ := by rw [← Finset.mul_sum]; rfl

open scoped Matrix.Norms.L2Operator in
/-- **A term on one side of the cut**: a matrix that is supported on a set `s` of at most `k` sites
on one side of the cut, of operator norm at most `v`, has norm at most `2^{k/2} v` in the norm
`Σ_I ‖P_I f‖_1`. -/
theorem excNorm_cut_mulVec_le_of_subset {V : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hV : V ∈ supportedOperators X s) (hs : s ⊆ A ∨ s ⊆ Aᶜ) {k : ℕ} (hk : s.card ≤ k) {v : ℝ}
    (hv : ‖V‖ ≤ v) (f : Config X → ℂ) :
    excNorm (cutSeminorm X A) o (V *ᵥ f) ≤ √2 ^ k * v * excNorm (cutSeminorm X A) o f := by
  classical
  have hv0 : 0 ≤ v := (norm_nonneg V).trans hv
  obtain ⟨hV1, hV2⟩ := mem_supportedOperators_iff.1 hV
  have hglue : ∀ (a : RegionConfig X A) (b : ComplConfig X A) (e : E),
      (cutEquiv X A).symm (a, b) e = if h : e ∈ A then a ⟨e, h⟩ else b ⟨e, h⟩ := fun _ _ _ ↦ rfl
  rcases hs with hs | hs
  · let j : RegionConfig X A → Config X := fun x ↦ (cutEquiv X A).symm (x, fun e ↦ o e)
    have hj : Function.Injective j := (cutEquiv X A).symm.injective.comp (Prod.mk_left_injective _)
    have hK : ‖V.submatrix j j‖ ≤ v := (l2_opNorm_submatrix_le_of_injective _ hj hj).trans hv
    have h := excNorm_cut_mulVec_le (o := o) (V := V) (κ := Unit) (a := fun _ ↦ V.submatrix j j)
      (b := fun _ ↦ 1) (fun x y ↦ ?_) (s := s) (fun _ x y hxy e he ↦ ?_) (fun _ x y hxy e he ↦ ?_)
      hk hv0 zero_le_one (fun g ↦ ?_) (fun h ↦ by simp) f
    · rwa [mul_one] at h
    · rw [Fintype.sum_unique, submatrix_apply, Matrix.one_apply]
      split_ifs with hxy
      · rw [mul_one]
        have hside : ∀ e, e ∉ A → x e = y e := fun e he ↦ congrFun hxy ⟨e, he⟩
        by_cases hall : ∀ e ∉ s, x e = y e
        · refine hV2 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_) hall fun e he ↦ ?_
          · simp [j, hglue, hs he]
          · simp [j, hglue, hs he]
          · by_cases heA : e ∈ A <;> simp [j, hglue, heA, hall e he]
        · push Not at hall
          obtain ⟨e, he, hne⟩ := hall
          have heA : e ∈ A := by_contra fun h ↦ hne (hside e h)
          rw [hV1 x y ⟨e, he, hne⟩, hV1 _ _ ⟨e, he, by simpa [j, hglue, heA] using hne⟩]
      · rw [mul_zero]
        obtain ⟨e, he⟩ := Function.ne_iff.1 hxy
        exact hV1 x y ⟨e, fun h ↦ e.property (hs h), he⟩
    · have h1 : j x e = j y e := by
        by_contra hne
        exact hxy (hV1 _ _ ⟨e, he, hne⟩)
      have h2 : x e = y e := by simpa [j, hglue] using h1
      rw [h2]
    · rw [Matrix.one_apply] at hxy
      rw [(ite_ne_right_iff.1 hxy).1]
    · rw [Fintype.sum_unique]
      exact pow_le_pow_left₀ (norm_nonneg _) (((V.submatrix j j).l2_opNorm_mulVec
        (WithLp.toLp 2 g)).trans (by gcongr)) 2
  · let j : ComplConfig X A → Config X := fun x ↦ (cutEquiv X A).symm (fun e ↦ o e, x)
    have hj : Function.Injective j := (cutEquiv X A).symm.injective.comp (Prod.mk_right_injective _)
    have hK : ‖V.submatrix j j‖ ≤ v := (l2_opNorm_submatrix_le_of_injective _ hj hj).trans hv
    have h := excNorm_cut_mulVec_le (o := o) (V := V) (κ := Unit) (a := fun _ ↦ 1)
      (b := fun _ ↦ V.submatrix j j) (fun x y ↦ ?_) (s := s) (fun _ x y hxy e he ↦ ?_)
      (fun _ x y hxy e he ↦ ?_)
      hk zero_le_one hv0 (fun h ↦ by simp) (fun g ↦ ?_) f
    · rwa [one_mul] at h
    · rw [Fintype.sum_unique, submatrix_apply, Matrix.one_apply]
      split_ifs with hxy
      · rw [one_mul]
        have hside : ∀ e, e ∈ A → x e = y e := fun e he ↦ congrFun hxy ⟨e, he⟩
        by_cases hall : ∀ e ∉ s, x e = y e
        · refine hV2 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_) hall fun e he ↦ ?_
          · simp [j, hglue, Finset.mem_compl.1 (hs he)]
          · simp [j, hglue, Finset.mem_compl.1 (hs he)]
          · by_cases heA : e ∈ A <;> simp [j, hglue, heA, hall e he]
        · push Not at hall
          obtain ⟨e, he, hne⟩ := hall
          have heA : e ∉ A := fun h ↦ hne (hside e h)
          rw [hV1 x y ⟨e, he, hne⟩, hV1 _ _ ⟨e, he, by simpa [j, hglue, heA] using hne⟩]
      · rw [zero_mul]
        obtain ⟨e, he⟩ := Function.ne_iff.1 hxy
        exact hV1 x y ⟨e, fun h ↦ Finset.mem_compl.1 (hs h) e.property, he⟩
    · rw [Matrix.one_apply] at hxy
      rw [(ite_ne_right_iff.1 hxy).1]
    · have h1 : j x e = j y e := by
        by_contra hne
        exact hxy (hV1 _ _ ⟨e, he, hne⟩)
      have h2 : x e = y e := by simpa [j, hglue, e.property] using h1
      rw [h2]
    · rw [Fintype.sum_unique]
      exact pow_le_pow_left₀ (norm_nonneg _) (((V.submatrix j j).l2_opNorm_mulVec
        (WithLp.toLp 2 g)).trans (by gcongr)) 2

end ProductVacuum

end LGT

end
