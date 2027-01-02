/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Gap
import QICLean.Algebra.Kronecker.PiKronecker

/-!
# Symmetries of a weakly perturbed product vacuum

Let `H = Σ_e ε_e + Σ_p V_p` be a weak perturbation of a product vacuum
(`LGT.ProductVacuum.IsWeakPerturbationIn`), and let `S = e^T` be the operator that dresses its
vacuum, `S |o⟩ = ψ`. Let `W = ⊗_e w_e` be a product matrix that fixes the vacuum state of every site
and maps the excited states of a site to excited states. Then `W` is an endomorphism of the algebra
of excitations, `W a†(T) = a†(W T) W`, so if `W` commutes with `H` the cluster equation can be
solved among the functions `T` fixed by `W`, and then `W` commutes with `S`.

So `S` can be chosen to commute with an arbitrary, in particular a nonabelian, group of such
symmetries. If an eigenvector `φ` of `H` belongs to a sector of the symmetry, `S⁻¹ φ` belongs to
the same sector, and the energy of `φ` is at least that of the vacuum plus `δ` times the least
number of excited sites of the states of the sector. Here `φ` may as well be a component of a
vector of a larger space `M ⊗ ℂ^Ω`, on which the symmetry acts by `Q ⊗ W` and `H` acts on the second
factor: `1 ⊗ S⁻¹` commutes with `Q ⊗ W`. For a gauge theory `W` is the action of a gauge
transformation on the links and `Q` its action on the matter.

For excitations with an exchange factor `σ`, such as fermions, `W` is an endomorphism of the algebra
of excitations if the matrices `w_e` do not change the factor
(`LGT.ProductVacuum.ExchangeFactor.IsPreservedBy`). For fermions this is so if they preserve the
parity at every site.

This file mentions no gauge theory; it belongs in QICLean. The method is that of
`LGTLean/Reduction/ProductVacuum/Gap.lean`.

## Main definitions

* `LGT.ProductVacuum.FixesVacuum` — one-site matrices that fix the vacuum states and preserve the
  excited states.
* `LGT.ProductVacuum.ExchangeFactor.IsPreservedBy` — one-site matrices that preserve the exchange
  factor.
* `LGT.ProductVacuum.IsSymmetricDressing` — a dressing of the vacuum by a matrix that commutes with
  a set of symmetries.

## Main results

* `LGT.ProductVacuum.ofMatrix_piKronecker_mul_creation` — product matrices are endomorphisms of
  the algebra of excitations.
* `LGT.ProductVacuum.IsWeakPerturbationIn.exists_isSymmetricDressing` — a weak perturbation of a
  product vacuum has a dressing that commutes with its product symmetries.
* `LGT.ProductVacuum.HasClusterDressing.enclosure` — every
  eigenvalue relative to the dressed vacuum lies within `2 e v d` per occupied site of the
  diagonal energy of one configuration in the undressed eigenvector.
-/

open ManyBody
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

section Matrix

variable {Ω : Type*} [Fintype Ω]

theorem ofMatrix_mul (A B : Matrix Ω Ω ℂ) : ofMatrix (A * B) = ofMatrix A * ofMatrix B := by
  ext1 f
  ext x
  rw [mul_apply_eq_comp, ofMatrix_apply, ofMatrix_apply, ← Matrix.mulVec_mulVec]
  congr 2
  funext y
  exact (ofMatrix_apply B f y).symm

variable [DecidableEq Ω]

/-- The matrix of an operator. -/
def toMatrix (A : L1 Ω →L[ℂ] L1 Ω) : Matrix Ω Ω ℂ :=
  Matrix.of fun x y ↦ A (ket y) x

@[simp]
theorem ofMatrix_toMatrix (A : L1 Ω →L[ℂ] L1 Ω) : ofMatrix (toMatrix A) = A :=
  ext_ket fun y ↦ by
    ext x
    rw [ofMatrix_ket_apply]
    rfl

omit [DecidableEq Ω] in
theorem ofMatrix_injective : Function.Injective (ofMatrix (Ω := Ω)) := fun A B h ↦ by
  classical
  ext x y
  rw [← ofMatrix_ket_apply A, h, ofMatrix_ket_apply]

theorem toMatrix_mulVec (A : L1 Ω →L[ℂ] L1 Ω) (φ : Ω → ℂ) :
    toMatrix A *ᵥ φ = WithLp.ofLp (A (WithLp.toLp 1 φ)) := by
  funext x
  have h := ofMatrix_apply (toMatrix A) (WithLp.toLp 1 φ) x
  rw [ofMatrix_toMatrix] at h
  exact h.symm

theorem toMatrix_mul_toMatrix {A B : L1 Ω →L[ℂ] L1 Ω} (h : A * B = 1) :
    toMatrix A * toMatrix B = 1 := by
  apply ofMatrix_injective
  rw [ofMatrix_mul, ofMatrix_toMatrix, ofMatrix_toMatrix, h]
  refine ext_ket fun y ↦ ?_
  ext x
  rw [ofMatrix_ket_apply, one_apply_eq_self, ket_apply, Matrix.one_apply]

theorem commute_toMatrix {A : L1 Ω →L[ℂ] L1 Ω} {W : Matrix Ω Ω ℂ} (h : Commute (ofMatrix W) A) :
    Commute W (toMatrix A) := by
  apply ofMatrix_injective
  rw [ofMatrix_mul, ofMatrix_mul, ofMatrix_toMatrix]
  exact h

end Matrix

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (o : Config X)

/-! ### Product matrices and the algebra of excitations -/

/-- One-site matrices `w_e` with `w_e |o_e⟩ = |o_e⟩` and `⟨o_e| w_e = ⟨o_e|`: the vacuum state of
every site is fixed and excited states are mapped to excited states. -/
structure FixesVacuum (w : ∀ e, Matrix (X e) (X e) ℂ) : Prop where
  /-- The vacuum state is fixed. -/
  apply_right : ∀ e a, w e a (o e) = if a = o e then 1 else 0
  /-- Excited states have no component on the vacuum state. -/
  apply_left : ∀ e a, w e (o e) a = if a = o e then 1 else 0

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
variable {o} in
/-- **One-site matrices that preserve the exchange factor**: the factor is the same for any
configurations between which their product has a matrix element. -/
def ExchangeFactor.IsPreservedBy (σ : ExchangeFactor o) (w : ∀ e, Matrix (X e) (X e) ℂ) : Prop :=
  ∀ x x' y y' : Config X, (∀ e, w e (x' e) (x e) ≠ 0) → (∀ e, w e (y' e) (y e) ≠ 0) →
    σ.factor x' y' = σ.factor x y

variable {o} {w : ∀ e, Matrix (X e) (X e) ℂ}

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem ExchangeFactor.isPreservedBy_trivial : (ExchangeFactor.trivial o).IsPreservedBy w :=
  fun _ _ _ _ _ _ ↦ rfl

omit [DecidableEq E] in
private theorem prod_ite_zero' {p : E → Prop} [∀ e, Decidable (p e)] [Decidable (∀ e, p e)]
    (f : E → ℂ) : (∏ e, if p e then f e else 0) = if ∀ e, p e then ∏ e, f e else 0 := by
  split_ifs with h
  · exact Finset.prod_congr rfl fun e _ ↦ ite_eq_left (h e)
  · obtain ⟨e, he⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

omit [Fintype E] [DecidableEq E] in
/-- The join of two states of one site, summed against a matrix that fixes the vacuum. -/
private theorem sum_sum_site (hw : FixesVacuum o w) (e : E) (a b c : X e) :
    ∑ a', ∑ b', w e a' a * w e b' b *
        (if (a' = o e ∨ b' = o e) ∧ (if a' = o e then b' else a') = c then 1 else 0) =
      if a = o e ∨ b = o e then w e c (if a = o e then b else a) else 0 := by
  by_cases ha : a = o e
  · subst ha
    rw [Finset.sum_eq_single (o e)]
    · simp [hw.apply_right]
    · intro a' _ h
      simp [hw.apply_right, h]
    · simp
  have hoa : w e (o e) a = 0 := by rw [hw.apply_left, ite_eq_right ha]
  by_cases hb : b = o e
  · subst hb
    simp only [or_true, ite_true, ite_eq_right ha]
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single (o e)]
      · by_cases hc : c = o e
        · simp [hc, hw.apply_right]
        · simp [hc, hw.apply_right]
      · intro b' _ h
        simp [hw.apply_right, h]
      · simp
    · intro a' _ h
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      by_cases hb' : b' = o e
      · subst hb'
        by_cases ha' : a' = o e
        · simp [ha', hoa]
        · simp [ha', h]
      · simp [hw.apply_right, hb']
    · simp
  · have hob : w e (o e) b = 0 := by rw [hw.apply_left, ite_eq_right hb]
    rw [ite_eq_right (not_or.mpr ⟨ha, hb⟩)]
    refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
    by_cases ha' : a' = o e
    · simp [ha', hoa]
    · by_cases hb' : b' = o e
      · simp [hb', hob]
      · simp [ha', hb']

/-- The join of two configurations, summed against a product matrix that fixes the vacuum. -/
private theorem sum_sum_config (hw : FixesVacuum o w) (x y z : Config X) :
    ∑ x', ∑ y', Matrix.piKronecker w x' x * Matrix.piKronecker w y' y *
        (if Apart o x' y' ∧ join o x' y' = z then 1 else 0) =
      if Apart o x y then Matrix.piKronecker w z (join o x y) else 0 := by
  have h1 : ∀ x' y' : Config X, Matrix.piKronecker w x' x * Matrix.piKronecker w y' y *
      (if Apart o x' y' ∧ join o x' y' = z then (1 : ℂ) else 0) =
      ∏ e, w e (x' e) (x e) * w e (y' e) (y e) *
        (if (x' e = o e ∨ y' e = o e) ∧ (if x' e = o e then y' e else x' e) = z e then 1
          else 0) := by
    intro x' y'
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Matrix.piKronecker_apply,
      Matrix.piKronecker_apply, prod_ite_zero', Finset.prod_const_one]
    congr 1
    refine if_congr ?_ rfl rfl
    simp only [forall_and, funext_iff]
    rfl
  simp only [h1]
  have h2 : ∀ f : ∀ e, X e → X e → ℂ, ∑ x' : Config X, ∑ y' : Config X, ∏ e, f e (x' e) (y' e) =
      ∏ e, ∑ a, ∑ b, f e a b := by
    intro f
    rw [Finset.prod_univ_sum]
    simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h2 fun e a b ↦ w e a (x e) * w e b (y e) *
    (if (a = o e ∨ b = o e) ∧ (if a = o e then b else a) = z e then 1 else 0)]
  simp only [sum_sum_site hw]
  rw [prod_ite_zero', Matrix.piKronecker_apply]
  rfl

variable {σ : ExchangeFactor o}

/-- **A product matrix that fixes the vacuum and preserves the exchange factor is an endomorphism
of the algebra of excitations**: `W a†(T) = a†(W T) W`. -/
theorem ofMatrix_piKronecker_mul_creation (hw : FixesVacuum o w) (hσ : σ.IsPreservedBy w)
    (T : Config X → ℂ) :
    ofMatrix (Matrix.piKronecker w) * creation σ T =
      creation σ (Matrix.piKronecker w *ᵥ T) * ofMatrix (Matrix.piKronecker w) := by
  refine ext_ket fun y ↦ ?_
  ext z
  set W := Matrix.piKronecker w with hW
  have hne : ∀ {x x' : Config X}, W x' x ≠ 0 → ∀ e, w e (x' e) (x e) ≠ 0 := fun {x x'} h e ↦ by
    rw [hW, Matrix.piKronecker_apply] at h
    exact Finset.prod_ne_zero_iff.1 h e (Finset.mem_univ e)
  have hl : (ofMatrix W * creation σ T) (ket y) z =
      ∑ x, T x * σ.factor x y * if Apart o x y then W z (join o x y) else 0 := by
    rw [mul_apply_eq_comp, creation_ket, map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
      create_ket]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs
    · rw [map_smul, PiLp.smul_apply, ofMatrix_ket_apply, smul_eq_mul, mul_assoc]
    · simp
  have hr : (creation σ (W *ᵥ T) * ofMatrix W) (ket y) z =
      ∑ y', ∑ x', W y' y * ((W *ᵥ T) x' *
        (σ.factor x' y' * if Apart o x' y' ∧ join o x' y' = z then 1 else 0)) := by
    rw [mul_apply_eq_comp, apply_eq_sum (creation σ (W *ᵥ T))]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      ofMatrix_ket_apply, creation_ket, Finset.mul_sum, create_ket]
    refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    congr 2
    by_cases h : Apart o x' y'
    · rw [ite_eq_left h, PiLp.smul_apply, smul_eq_mul, ket_apply]
      congr 1
      exact if_congr ⟨fun h' ↦ ⟨h, h'.symm⟩, fun h' ↦ h'.2.symm⟩ rfl rfl
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.1, PiLp.zero_apply, mul_zero]
  rw [hl, hr, Finset.sum_congr rfl fun x _ ↦
    congrArg (T x * σ.factor x y * ·) (sum_sum_config hw x y z).symm, Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← hW]
  by_cases hx : W x' x = 0
  · rw [hx]
    ring
  by_cases hy : W y' y = 0
  · rw [hy]
    ring
  rw [hσ x x' y y' (hne hx) (hne hy)]
  ring

/-- A product matrix that fixes the vacuum fixes the vacuum configuration. -/
theorem FixesVacuum.piKronecker_mulVec_vacuum (hw : FixesVacuum o w) :
    Matrix.piKronecker w *ᵥ Pi.single o 1 = Pi.single o 1 := by
  funext x
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.piKronecker_apply, Pi.single_apply]
  simp only [hw.apply_right, prod_ite_zero', funext_iff, Finset.prod_const_one]

/-- A product matrix that fixes the vacuum fixes the vacuum vector of the `ℓ¹` space. -/
theorem ofMatrix_piKronecker_vacuum (hw : FixesVacuum o w) :
    ofMatrix (Matrix.piKronecker w) (ket o) = ket o := by
  ext x
  rw [ofMatrix_ket_apply, Matrix.piKronecker_apply, ket_apply]
  simp only [hw.apply_right]
  rw [prod_ite_zero', Finset.prod_const_one]
  exact if_congr funext_iff.symm rfl rfl

theorem commute_ofMatrix_piKronecker_creation (hw : FixesVacuum o w) (hσ : σ.IsPreservedBy w)
    {T : Config X → ℂ} (hT : Matrix.piKronecker w *ᵥ T = T) :
    Commute (ofMatrix (Matrix.piKronecker w)) (creation σ T) := by
  have h := ofMatrix_piKronecker_mul_creation hw hσ T
  rwa [hT] at h

/-! ### Symmetric dressings -/

variable (o) in
/-- **A symmetric dressing** of the vacuum of a matrix `H` by an invertible matrix `S` that
commutes with the matrices of a set `𝒲`: the state `ψ = S |o⟩` has component one on the vacuum and
is an eigenvector of `H` with a simple eigenvalue `E₀`; and an eigenvector `φ` with another
eigenvalue `λ` satisfies `Re λ ≥ Re E₀ + δ n` as soon as the configurations of `S⁻¹ φ`, other than
the vacuum, have at least `n` excited sites. -/
structure IsSymmetricDressing (H : Matrix (Config X) (Config X) ℂ) (δ : ℝ)
    (𝒲 : Set (Matrix (Config X) (Config X) ℂ)) (S : (Matrix (Config X) (Config X) ℂ)ˣ) (E₀ : ℂ) :
    Prop where
  /-- The dressing commutes with the symmetries. -/
  commute : ∀ W ∈ 𝒲, Commute W (S : Matrix (Config X) (Config X) ℂ)
  /-- The component of the dressed vacuum on the vacuum is one. -/
  apply_vacuum : (S.val *ᵥ Pi.single o 1) o = 1
  /-- The dressed vacuum is an eigenvector. -/
  mulVec_eq : H *ᵥ (S.val *ᵥ Pi.single o 1) = E₀ • S.val *ᵥ Pi.single o 1
  /-- Its eigenvalue is simple. -/
  eq_smul : ∀ φ : Config X → ℂ, H *ᵥ φ = E₀ • φ → φ = φ o • S.val *ᵥ Pi.single o 1
  /-- The other eigenvalues, by the excitations of the undressed eigenvector. -/
  gap : ∀ (n : ℕ) (lam : ℂ) (φ : Config X → ℂ), φ ≠ 0 → H *ᵥ φ = lam • φ → lam ≠ E₀ →
    (∀ x, (S⁻¹.val *ᵥ φ) x ≠ 0 → x ≠ o → n ≤ (excited o x).card) → E₀.re + δ * n ≤ lam.re

namespace IsSymmetricDressing

variable {H : Matrix (Config X) (Config X) ℂ} {δ : ℝ} {𝒲 : Set (Matrix (Config X) (Config X) ℂ)}
  {S : (Matrix (Config X) (Config X) ℂ)ˣ} {E₀ : ℂ}

/-- The inverse of the dressing commutes with the symmetries. -/
theorem commute_inv (h : IsSymmetricDressing o H δ 𝒲 S E₀) {W : Matrix (Config X) (Config X) ℂ}
    (hW : W ∈ 𝒲) : Commute W S⁻¹.val :=
  (h.commute W hW).units_inv_right

/-- **The dressed vacuum is invariant** under the symmetries that fix the vacuum. -/
theorem mulVec_dressed (h : IsSymmetricDressing o H δ 𝒲 S E₀)
    {W : Matrix (Config X) (Config X) ℂ} (hW : W ∈ 𝒲)
    (hWo : W *ᵥ Pi.single o 1 = Pi.single o 1) :
    W *ᵥ (S.val *ᵥ Pi.single o 1) = S.val *ᵥ Pi.single o 1 := by
  rw [Matrix.mulVec_mulVec, (h.commute W hW).eq, ← Matrix.mulVec_mulVec, hWo]

/-- **The energies of a sector without the vacuum**: if every configuration of `S⁻¹ φ` has at least
`n ≥ 1` excited sites, the eigenvalue of `φ` is at least `δ n` above that of the vacuum. -/
theorem le_of_forall_le (h : IsSymmetricDressing o H δ 𝒲 S E₀) {n : ℕ} (hn : 1 ≤ n) {lam : ℂ}
    {φ : Config X → ℂ} (hφ : φ ≠ 0) (hlam : H *ᵥ φ = lam • φ)
    (hx : ∀ x, (S⁻¹.val *ᵥ φ) x ≠ 0 → n ≤ (excited o x).card) : E₀.re + δ * n ≤ lam.re := by
  refine h.gap n lam φ hφ hlam ?_ fun x h1 _ ↦ hx x h1
  rintro rfl
  have h1 : S⁻¹.val *ᵥ φ = φ o • Pi.single o 1 := by
    conv_lhs => rw [h.eq_smul φ hlam]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, S.inv_mul, Matrix.one_mulVec]
  have h2 : φ o = 0 := by
    by_contra h0
    have := hx o (by rw [h1]; simpa using h0)
    rw [(excited_eq_empty_iff o).mpr rfl, Finset.card_empty] at this
    omega
  exact hφ (by rw [h.eq_smul φ hlam, h2, zero_smul])

end IsSymmetricDressing

variable {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {A : ι → Matrix (Config X) (Config X) ℂ} {Δ v : ℝ}
  {k d : ℕ}

/-- **The cluster equation preserves the functions fixed by a symmetry.** -/
theorem mulVec_clusterStep (hw : FixesVacuum o w) (hσ : σ.IsPreservedBy w)
    (hε : ∀ e a b, w e a b ≠ 0 → ε e a = ε e b)
    (hΦ : Commute (Matrix.piKronecker w) (∑ i, A i)) {T : Config X → ℂ}
    (hT : Matrix.piKronecker w *ᵥ T = T) :
    Matrix.piKronecker w *ᵥ clusterStep ε σ A T = clusterStep ε σ A T := by
  set W := Matrix.piKronecker w with hW
  have hcomm : Commute (conjExp (creation σ T) (ofMatrix (∑ i, A i))) (ofMatrix W) :=
    commute_conjExp (commute_ofMatrix_piKronecker_creation hw hσ hT).symm (by
      have := congrArg ofMatrix hΦ.eq
      rw [ofMatrix_mul, ofMatrix_mul] at this
      exact this.symm)
  have h1 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o)) hcomm.eq
  simp only [mul_apply_eq_comp, hW, ofMatrix_piKronecker_vacuum hw] at h1
  rw [← hW] at h1
  have hE : ∀ x y, W x y ≠ 0 → energy ε x = energy ε y := fun x y hxy ↦
    Finset.sum_congr rfl fun e _ ↦ hε e _ _ fun h0 ↦ hxy (by
      rw [hW, Matrix.piKronecker_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ e) h0)
  funext x
  have h2 := congrArg (fun f : L1 (Config X) ↦ f x) h1
  simp only [ofMatrix_apply] at h2
  rw [clusterStep, h2, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : W x y = 0
  · simp [hxy]
  · rw [clusterStep, hE x y hxy]
    ring

/-- **A dressing by a function fixed by product symmetries is symmetric.** -/
theorem IsDressing.exists_isSymmetricDressing_and_inv {H : Matrix (Config X) (Config X) ℂ} {δ : ℝ}
    {T : Config X → ℂ} {E₀ : ℂ} (hT : IsDressing (.trivial o) H δ T E₀)
    (𝒲 : Set (∀ e, Matrix (X e) (X e) ℂ)) (h𝒲 : ∀ w ∈ 𝒲, FixesVacuum o w)
    (hTL : ∀ w ∈ 𝒲, Matrix.piKronecker w *ᵥ T = T) :
    ∃ S, IsSymmetricDressing o H δ (Matrix.piKronecker '' 𝒲) S E₀ ∧
      S⁻¹.val = toMatrix (NormedSpace.exp (-creation (.trivial o) T)) := by
  set C := creation (.trivial o) T
  let S : (Matrix (Config X) (Config X) ℂ)ˣ :=
    ⟨toMatrix (NormedSpace.exp C), toMatrix (NormedSpace.exp (-C)),
      toMatrix_mul_toMatrix (ProductFormula.exp_mul_exp_neg C),
        toMatrix_mul_toMatrix (ProductFormula.exp_neg_mul_exp C)⟩
  have hψ : S.val *ᵥ Pi.single o 1 = WithLp.ofLp (NormedSpace.exp C (ket o)) :=
    toMatrix_mulVec _ _
  refine ⟨S, ⟨?_, ?_, ?_, ?_, fun n lam φ hφ hlam hne hx ↦
    hT.gap n lam φ hφ hlam hne fun x hxs ↦ hx x ?_⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact commute_toMatrix (commute_ofMatrix_piKronecker_creation (h𝒲 w hw)
      ExchangeFactor.isPreservedBy_trivial (hTL w hw)).exp_right
  · rw [hψ, hT.apply_vacuum, ket_apply, ite_eq_left rfl]
  · rw [hψ, hT.mulVec_eq]
  · rw [hψ]
    exact hT.eq_smul
  · change (toMatrix _ *ᵥ φ) x ≠ 0
    rw [toMatrix_mulVec]
    exact hxs

/-- **A dressing by a function fixed by product symmetries is symmetric.** -/
theorem IsDressing.exists_isSymmetricDressing {H : Matrix (Config X) (Config X) ℂ} {δ : ℝ}
    {T : Config X → ℂ} {E₀ : ℂ} (hT : IsDressing (.trivial o) H δ T E₀)
    (𝒲 : Set (∀ e, Matrix (X e) (X e) ℂ)) (h𝒲 : ∀ w ∈ 𝒲, FixesVacuum o w)
    (hTL : ∀ w ∈ 𝒲, Matrix.piKronecker w *ᵥ T = T) :
    ∃ S, IsSymmetricDressing o H δ (Matrix.piKronecker '' 𝒲) S E₀ := by
  obtain ⟨S, hS, _⟩ := hT.exists_isSymmetricDressing_and_inv 𝒲 h𝒲 hTL
  exact ⟨S, hS⟩

/-! ### Locating the spectrum above a symmetric vacuum -/

/-- Every eigenvalue is close to the energy of some configuration in the undressed
eigenvector. The radius is proportional to the number of excited sites in that particular
configuration. The two quantities must be read off *the same* configuration. -/
def HasSpectralEnclosure (o : Config X) (H : Matrix (Config X) (Config X) ℂ)
    (ε : ∀ e, X e → ℝ) (r : ℝ) (U : (Matrix (Config X) (Config X) ℂ)ˣ) (E₀ : ℂ) : Prop :=
  ∀ ⦃lam : ℂ⦄ ⦃φ : Config X → ℂ⦄, φ ≠ 0 → H *ᵥ φ = lam • φ →
    ∃ x, (U⁻¹.val *ᵥ φ) x ≠ 0 ∧ ‖lam - (E₀ + energy ε x)‖ ≤ r * (excited o x).card

/-- A diagonal residual cannot be larger than its allowance at *every* nonzero
coefficient. This also works for the block sup norm, where strict monotonicity fails. -/
theorem exists_norm_le_of_blockNorm_le_weigh {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f D : Config X → ℂ} {w : Finset E → ℝ} (hf : f ≠ 0) (hw : ∀ I, 0 ≤ w I)
    (h : blockNorm p o (fun x ↦ D x * f x) ≤ blockNorm p o (weigh o w f)) :
    ∃ x, f x ≠ 0 ∧ ‖D x‖ ≤ w (excited o x) := by
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hf
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image {x | f x ≠ 0}
    (fun x ↦ ‖D x‖ - w (excited o x)) (Set.toFinite _) ⟨y, hy⟩
  refine ⟨z, hz, ?_⟩
  by_contra! hlt
  let τ := ‖D z‖ - w (excited o z)
  have ht : 0 < τ := sub_pos.mpr hlt
  have hsum : blockNorm p o (weigh o w f) + blockNorm p o (weigh o (fun _ ↦ τ) f) ≤
      blockNorm p o (weigh o w f) := by
    rw [blockNorm_weigh_add p o hw (fun _ ↦ ht.le)]
    refine (blockNorm_mono p o fun x ↦ ?_).trans h
    rw [weigh, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (add_nonneg (hw _) ht.le)]
    by_cases hx : f x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_right (by rw [add_comm]; exact le_sub_iff_add_le.mp (hmin x hx))
      (norm_nonneg _)
  have hn : ‖weigh o (fun _ ↦ τ) f y‖ ≤ 0 :=
    (norm_apply_le_blockNorm p o _ y).trans (by linarith only [hsum])
  rw [weigh, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hn
  exact (mul_pos ht (norm_pos_iff.mpr (show f y ≠ 0 from hy))).not_ge hn

/-- Pull one eigenvector back through the dressing, keeping the operator equation. -/
theorem conjugated_eigenvector {C : L1 (Config X) →L[ℂ] L1 (Config X)}
    {H : Matrix (Config X) (Config X) ℂ} {U : (Matrix (Config X) (Config X) ℂ)ˣ}
    (hU : U⁻¹.val = toMatrix (NormedSpace.exp (-C)))
    {lam : ℂ} {φ : Config X → ℂ} (hφ : φ ≠ 0) (hlam : H *ᵥ φ = lam • φ) :
    let f := U⁻¹.val *ᵥ φ
    f ≠ 0 ∧ conjExp C (ofMatrix H) (WithLp.toLp 1 f) = lam • WithLp.toLp 1 f := by
  intro f
  have hf : f ≠ 0 := fun h0 ↦ hφ (by
    have eq := congrArg (U.val *ᵥ ·) h0
    rwa [show f = U⁻¹.val *ᵥ φ from rfl, Matrix.mulVec_mulVec, U.mul_inv,
      Matrix.one_mulVec, Matrix.mulVec_zero] at eq)
  have hvec : ofMatrix H (WithLp.toLp 1 φ) = lam • WithLp.toLp 1 φ := by
    ext x
    rw [ofMatrix_apply]
    exact congrFun hlam x
  have hconj : conjExp C (ofMatrix H) (WithLp.toLp 1 f) = lam • WithLp.toLp 1 f := by
    have huf : WithLp.toLp 1 f = NormedSpace.exp (-C) (WithLp.toLp 1 φ) := by
      rw [show f = U⁻¹.val *ᵥ φ from rfl, hU, toMatrix_mulVec]
    rw [huf, ← mul_apply_eq_comp, conjExp, mul_assoc, ProductFormula.exp_mul_exp_neg, mul_one,
      mul_apply_eq_comp, hvec, map_smul]
  exact ⟨hf, hconj⟩

/-- Retain the entire diagonal energy in the estimate of the conjugated Hamiltonian.
No lower bound on the excitation energy is substituted for the energy itself. -/
theorem IsWeakPerturbationIn.enclosure_of_cluster {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsWeakPerturbationIn σ p ε S A Δ v k d) {T : Config X → ℂ}
    (hTc : σ.IsCentralFun T) (hT : ∀ e, siteNorm o p T e ≤ 1 / (2 * k))
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x))
    {U : (Matrix (Config X) (Config X) ℂ)ˣ}
    (hU : U⁻¹.val = toMatrix (NormedSpace.exp (-creation σ T))) :
    HasSpectralEnclosure o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      ε (2 * Real.exp 1 * v * d) U (conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) o) := by
  intro lam φ hφ hlam
  let C := creation σ T
  let H := Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i
  let E₀ := conjExp C (ofMatrix (∑ i, A i)) (ket o) o
  let f := U⁻¹.val *ᵥ φ
  obtain ⟨hf, hconj⟩ := conjugated_eigenvector hU hφ hlam
  have hv := h.nonneg
  have hr : 0 ≤ 2 * Real.exp 1 * v * d := by positivity
  refine exists_norm_le_of_blockNorm_le_weigh (p := p) (o := o)
    (D := fun x ↦ lam - (E₀ + energy ε x)) (w := fun I ↦ 2 * Real.exp 1 * v * d * I.card)
    hf (fun _ ↦ by positivity) ?_
  have hres := h.blockNorm_conjExp_sub_le hTc hT heq f
  rw [blockNorm_weigh_mul p o hr]
  have hH : ofMatrix H = diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix (∑ i, A i) := by
    unfold H
    rw [ofMatrix_add, ofMatrix_diagonal]
  rw [← hH, hconj] at hres
  refine le_trans (le_of_eq (congrArg (blockNorm p o) ?_)) hres
  funext x
  exact sub_mul _ _ _

/-- The cluster solution for this particular dressing. Keeping it available
allows refinements that use the action of individual terms on excited sites. -/
def HasClusterDressing (o : Config X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ε : ∀ e, X e → ℝ)
    (S : ι → Finset E) (A : ι → Matrix (Config X) (Config X) ℂ) (Δ v : ℝ) (k d : ℕ)
    (U : (Matrix (Config X) (Config X) ℂ)ˣ) (E₀ : ℂ) : Prop :=
  IsWeakPerturbationIn (.trivial o) p ε S A Δ v k d ∧
  ∃ T : Config X → ℂ, T o = 0 ∧ (∀ e, siteNorm o p T e ≤ 1 / (2 * k)) ∧
    (∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation (.trivial o) T) (ofMatrix (∑ i, A i)) (ket o) x)) ∧
    U⁻¹.val = toMatrix (NormedSpace.exp (-creation (.trivial o) T)) ∧
    E₀ = conjExp (creation (.trivial o) T) (ofMatrix (∑ i, A i)) (ket o) o

/-- The cluster solution gives the occupied-site enclosure without any
selection rule on the terms. -/
theorem HasClusterDressing.enclosure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : (Matrix (Config X) (Config X) ℂ)ˣ} {E₀ : ℂ}
    (h : HasClusterDressing o p ε S A Δ v k d U E₀) :
    HasSpectralEnclosure o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      ε (2 * Real.exp 1 * v * d) U E₀ := by
  obtain ⟨h, T, _, hT, heq, hinv, rfl⟩ := h
  exact h.enclosure_of_cluster (ExchangeFactor.isCentralFun_trivial T) hT heq hinv

/-- Choose a symmetric dressing while retaining a solution of the cluster equation. -/
theorem IsWeakPerturbationIn.exists_isSymmetricDressing_and_cluster {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsWeakPerturbationIn (.trivial o) p ε S A Δ v k d)
    (𝒲 : Set (∀ e, Matrix (X e) (X e) ℂ)) (h𝒲 : ∀ w ∈ 𝒲, FixesVacuum o w)
    (hε : ∀ w ∈ 𝒲, ∀ e a b, w e a b ≠ 0 → ε e a = ε e b)
    (hΦ : ∀ w ∈ 𝒲, Commute (Matrix.piKronecker w) (∑ i, A i)) :
    ∃ U E₀, IsSymmetricDressing o
      (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (Δ - 2 * Real.exp 1 * v * d) (Matrix.piKronecker '' 𝒲) U E₀ ∧
      HasClusterDressing o p ε S A Δ v k d U E₀ := by
  obtain ⟨T, hTL, hT0, hT, heq⟩ := h.exists_cluster_solution_mem
    { carrier := {T | ∀ w ∈ 𝒲, Matrix.piKronecker w *ᵥ T = T}
      add_mem' := fun h1 h2 w hw ↦ by rw [Matrix.mulVec_add, h1 w hw, h2 w hw]
      zero_mem' := fun _ _ ↦ Matrix.mulVec_zero _
      smul_mem' := fun c T h1 w hw ↦ by rw [Matrix.mulVec_smul, h1 w hw] }
    (fun T _ ↦ ExchangeFactor.isCentralFun_trivial T)
    fun T hT w hw ↦ mulVec_clusterStep (h𝒲 w hw)
      ExchangeFactor.isPreservedBy_trivial (hε w hw) (hΦ w hw) (hT w hw)
  have hc := ExchangeFactor.isCentralFun_trivial (o := o) T
  have hd := h.isDressing_of_cluster hc hT0 hT heq
  obtain ⟨U, hu, hinv⟩ := hd.exists_isSymmetricDressing_and_inv 𝒲 h𝒲 hTL
  exact ⟨U, _, hu, h, T, hT0, hT, heq, hinv, rfl⟩

/-- **The symmetric dressing of a weakly perturbed product vacuum.** Let `H = Σ_e ε_e + Σ_p V_p` be
a weak perturbation, `2 e v d (k + 1) ≤ Δ`, and let `𝒲` be a set of product matrices `⊗_e w_e` that
fix the vacuum, commute with the energies `ε_e` and with `Σ_p V_p`. There is a dressing of the
vacuum that commutes with all of them, with `δ = Δ - 2 e v d`. The bounds are uniform in the number
of sites, of states of a site, and of terms, and no commutation among the symmetries is assumed. -/
theorem IsWeakPerturbationIn.exists_isSymmetricDressing {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : IsWeakPerturbationIn (.trivial o) p ε S A Δ v k d)
    (𝒲 : Set (∀ e, Matrix (X e) (X e) ℂ)) (h𝒲 : ∀ w ∈ 𝒲, FixesVacuum o w)
    (hε : ∀ w ∈ 𝒲, ∀ e a b, w e a b ≠ 0 → ε e a = ε e b)
    (hΦ : ∀ w ∈ 𝒲, Commute (Matrix.piKronecker w) (∑ i, A i)) :
    ∃ S E₀, IsSymmetricDressing o
      (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (Δ - 2 * Real.exp 1 * v * d) (Matrix.piKronecker '' 𝒲) S E₀ := by
  obtain ⟨S, E₀, hS, _⟩ := h.exists_isSymmetricDressing_and_cluster 𝒲 h𝒲 hε hΦ
  exact ⟨S, E₀, hS⟩

/-- **The symmetric dressing for bounded column sums**: the case `p = 1` of
`LGT.ProductVacuum.IsWeakPerturbationIn.exists_isSymmetricDressing`. -/
theorem IsWeakPerturbation.exists_isSymmetricDressing (h : IsWeakPerturbation o ε Φ Δ v k d)
    (𝒲 : Set (∀ e, Matrix (X e) (X e) ℂ)) (h𝒲 : ∀ w ∈ 𝒲, FixesVacuum o w)
    (hε : ∀ w ∈ 𝒲, ∀ e a b, w e a b ≠ 0 → ε e a = ε e b)
    (hΦ : ∀ w ∈ 𝒲, Commute (Matrix.piKronecker w) Φ.hamiltonian) :
    ∃ S E₀, IsSymmetricDressing o
      (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian)
      (Δ - 2 * Real.exp 1 * v * d) (Matrix.piKronecker '' 𝒲) S E₀ :=
  h.isWeakPerturbationIn.exists_isSymmetricDressing 𝒲 h𝒲 hε hΦ

end ProductVacuum

end LGT

end
