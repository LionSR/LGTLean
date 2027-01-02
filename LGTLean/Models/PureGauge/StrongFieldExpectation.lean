/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.LargeGroupEnergy
import LGTLean.Models.PureGauge.StrongFields
import LGTLean.Reduction.ProductVacuum.SiteExpectation

/-!
# Strong fields: local expectations depend smoothly on the fields, for every finite gauge group

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all wave functions
of the links of a finite graph, for a finite group `G` with `q` elements, abelian or not, as in
`LGTLean/Models/PureGauge/StrongFields.lean`. Let `δ(a, h) = √((a - h)² + 4 a h / q)`, let the
plaquettes and the stars of the vertices have at most `k ≥ 1` links, and let every link be in at
most `D - 4` plaquettes.

* `LGT.GroupElement.norm_expectation_sub_le`: **let `v > 0` with `2 e √2^k (k + 1) D v ≤ δ(a, h)`
  and `max(|b|, |J|) ≤ v/2`, and let `O` be an operator on `n` links. The expectations of `O` in the
  lowest states at `(a, b, J, h)` and at any other couplings `(a', b', J', h')` differ by at most
  `8 · 2^{n/2} e^{n/k} ‖O‖ η / v`, where `η` is the largest change of a coupling.** The bound
  depends neither on the size of the graph nor on the group.

*Proof.* The terms of `H` are projections. The change of the fields is a sum of terms with one link,
so `H` at the other couplings is `Σ_e T_e` at `(a, h)` plus local terms whose couplings are
`-b'`, `-J'`, `a - a'` and `h - h'`, up to a constant. The general theorem is
`LGT.ProductVacuum.IsSiteBasis.norm_ground_sub_le`.
-/

open Finset Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace LGT

namespace GroupElement

open ProductVacuum StrongFields

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {V E P : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-- **The mean of a matrix in a state**, `⟨f, O f⟩ / ⟨f, f⟩`. -/
def stateMean {n : Type*} [Fintype n] (f : EuclideanSpace ℂ n) (O : Matrix n n ℂ) : ℂ :=
  star f.ofLp ⬝ᵥ (O *ᵥ f.ofLp) / ((‖f‖ ^ 2 : ℝ) : ℂ)

/-- The mean does not depend on the norm of the state. -/
theorem stateMean_eq {n : Type*} [Fintype n] {f : EuclideanSpace ℂ n} (hf : f ≠ 0)
    (O : Matrix n n ℂ) : stateMean f O = star (((‖f‖ : ℂ)⁻¹ • f).ofLp) ⬝ᵥ
      (O *ᵥ ((‖f‖ : ℂ)⁻¹ • f).ofLp) := by
  have hn : (‖f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hf)
  rw [stateMean, WithLp.ofLp_smul, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  push_cast
  field_simp

/-- The mean of a diagonal projection. -/
theorem stateMean_diagonal {n : Type*} [Fintype n] [DecidableEq n] (P : n → Prop)
    [DecidablePred P] (f : EuclideanSpace ℂ n) :
    stateMean f (diagonal fun x ↦ if P x then (1 : ℂ) else 0) =
      ((‖WithLp.toLp 2 fun x ↦ if P x then f x else 0‖ ^ 2 / ‖f‖ ^ 2 : ℝ) : ℂ) := by
  rw [stateMean, Complex.ofReal_div]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs
  · rw [one_mul, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  · simp

namespace StrongFields

/-! ### The terms -/

/-- The links of the terms, those with one link included. -/
def fieldLinks : (P ⊕ V) ⊕ (E ⊕ E) → Finset E :=
  Sum.elim (termLinks Λ plaq) (Sum.elim (fun e ↦ {e}) fun e ↦ {e})

variable (G) in
/-- The mean over the values of a link. -/
def linkMeanMatrix : Matrix G G ℂ := .of fun _ _ ↦ (Fintype.card G : ℂ)⁻¹

variable (G) in
/-- The projection on the value one. -/
def unitMatrix : Matrix G G ℂ := diagonal fun x ↦ if x = 1 then 1 else 0

theorem norm_linkMeanMatrix_le : ‖linkMeanMatrix G‖ ≤ 1 := by
  have h1 : linkMeanMatrix G = vecMulVec (fun _ ↦ (1 : ℂ)) (fun _ ↦ (Fintype.card G : ℂ)⁻¹) := by
    ext x y
    simp [linkMeanMatrix, vecMulVec_apply]
  have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h2 : (linkMeanMatrix G)ᴴ * linkMeanMatrix G = linkMeanMatrix G := by
    ext x y
    simp [linkMeanMatrix, Matrix.mul_apply, hq]
  have h3 := CStarRing.norm_star_mul_self (x := linkMeanMatrix G)
  rw [star_eq_conjTranspose, h2] at h3
  nlinarith [norm_nonneg (linkMeanMatrix G)]

theorem norm_unitMatrix_le : ‖unitMatrix G‖ ≤ 1 := by
  rw [unitMatrix, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x ↦ ?_
  split_ifs <;> simp

variable (G) in
/-- **The terms of the Hamiltonian**: the projections `Q_p`, `R_v`, `P_e` and `P'_e`. -/
def fieldTerms : Interaction (fun _ : E ↦ G) (fieldLinks Λ plaq) where
  term := Sum.elim (Sum.elim (flatMatrix Λ plaq) (vertexMatrix Λ))
    (Sum.elim (fun e ↦ placeAt (X := fun _ : E ↦ G) e (linkMeanMatrix G))
      fun e ↦ placeAt (X := fun _ : E ↦ G) e (unitMatrix G))
  mem i := by
    rcases i with (p | v) | (e | e)
    exacts [flatMatrix_mem Λ plaq p, vertexMatrix_mem Λ plaq v,
      placeAt_mem_supportedOperators (X := fun _ : E ↦ G) _ _,
      placeAt_mem_supportedOperators (X := fun _ : E ↦ G) _ _]

/-- The couplings of the terms for a change `(α, β)` of the fields. -/
def fieldCouplings (b J α β : ℝ) : (P ⊕ V) ⊕ (E ⊕ E) → ℂ :=
  Sum.elim (Sum.elim (fun _ ↦ ((-b : ℝ) : ℂ)) fun _ ↦ ((-J : ℝ) : ℂ))
    (Sum.elim (fun _ ↦ ((-α : ℝ) : ℂ)) fun _ ↦ ((-β : ℝ) : ℂ))

omit [DecidableEq V] [DecidableEq E] in
theorem norm_fieldCouplings_sub_le {b J α β b' J' α' β' η : ℝ} (hb : |b' - b| ≤ η)
    (hJ : |J' - J| ≤ η) (hα : |α' - α| ≤ η) (hβ : |β' - β| ≤ η) :
    ‖(fieldCouplings b' J' α' β' : (P ⊕ V) ⊕ (E ⊕ E) → ℂ) - fieldCouplings b J α β‖ ≤ η := by
  have hη := (abs_nonneg _).trans hb
  have key : ∀ x y : ℝ, |x - y| ≤ η → ‖((-x : ℝ) : ℂ) - ((-y : ℝ) : ℂ)‖ ≤ η := fun x y h ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, neg_sub_neg, abs_sub_comm]
    exact h
  refine (pi_norm_le_iff_of_nonneg hη).2 fun i ↦ ?_
  rcases i with (p | v) | (e | e)
  exacts [key _ _ hb, key _ _ hJ, key _ _ hα, key _ _ hβ]

omit [DecidableEq V] [DecidableEq E] in
theorem norm_fieldCouplings_le {b J η : ℝ} (hb : |b| ≤ η) (hJ : |J| ≤ η) :
    ‖(fieldCouplings b J 0 0 : (P ⊕ V) ⊕ (E ⊕ E) → ℂ)‖ ≤ η := by
  have h1 : (fieldCouplings 0 0 0 0 : (P ⊕ V) ⊕ (E ⊕ E) → ℂ) = 0 := by
    funext i
    rcases i with (p | v) | (e | e) <;> simp [fieldCouplings]
  have h2 := norm_fieldCouplings_sub_le (P := P) (V := V) (E := E) (b := 0) (J := 0) (α := 0)
    (β := 0) (b' := b) (J' := J) (α' := 0) (β' := 0) (η := η) (by rwa [sub_zero])
    (by rwa [sub_zero]) (by simpa using (abs_nonneg b).trans hb)
    (by simpa using (abs_nonneg b).trans hb)
  rwa [h1, sub_zero] at h2

/-- **The terms are bounded and local.** -/
theorem isWeakUpTo_fieldTerms {k D : ℕ} (hk : 1 ≤ k) (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hstar : ∀ v, (starLinks Λ v).card ≤ k)
    (hD : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card + 4 ≤ D) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hv : 0 < v) (hweak : 2 * Real.exp 1 * (√2 ^ k * v) * D * (k + 1) ≤ Δ) :
    IsWeakUpTo (fieldTerms G Λ plaq) Δ v k D where
  gap_pos := hΔ
  pos := hv
  one_le := hk
  card_support_le i := by
    rcases i with (p | v) | (e | e)
    exacts [hplaq p, hstar v, (card_singleton e).trans_le hk, (card_singleton e).trans_le hk]
  card_terms_le e := by
    have h1 : (univ.filter fun i ↦ e ∈ fieldLinks Λ plaq i) ⊆
        (univ.filter fun i ↦ e ∈ termLinks Λ plaq i).disjSum
          (({e} : Finset E).disjSum {e}) := fun i hi ↦ by
      have h2 := (mem_filter.1 hi).2
      rcases i with i | (e' | e')
      · exact inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ i, h2⟩)
      · exact inr_mem_disjSum.2 (inl_mem_disjSum.2 (by
          simpa [fieldLinks, eq_comm] using h2))
      · exact inr_mem_disjSum.2 (inr_mem_disjSum.2 (by
          simpa [fieldLinks, eq_comm] using h2))
    refine (card_le_card h1).trans ?_
    have h3 := card_termLinks_filter_le Λ plaq (D := D - 2)
      (fun e ↦ by have := hD e; omega) e
    have h4 := hD e
    rw [card_disjSum, card_disjSum, card_singleton]
    omega
  norm_le i := by
    have h1 : ∀ (e : E) (M : Matrix G G ℂ), ‖M‖ ≤ 1 →
        ‖placeAt (X := fun _ : E ↦ G) e M‖ ≤ 1 := fun e M hM ↦
      (norm_placeAt_le (X := fun _ : E ↦ G) e M).trans hM
    rcases i with (p | v) | (e | e)
    exacts [norm_flatMatrix_le Λ plaq p, norm_vertexMatrix_le Λ v, h1 e _ norm_linkMeanMatrix_le,
      h1 e _ norm_unitMatrix_le]
  weak := hweak

/-! ### The Hamiltonian -/

variable (G) in
/-- The matrix of one link. -/
abbrev siteLink (a h : ℝ) : Matrix G G ℂ := (linkMatrix G a h).map ((↑) : ℝ → ℂ)

/-- The Hamiltonian at `(a', b, J, h')` with the one-link matrices at `(a, h)`. -/
theorem exists_couplingMatrix_mulVec (a h a' b J h' : ℝ) : ∃ r : ℝ, ∀ f : (E → G) → ℂ,
    couplingMatrix (fun _ ↦ siteLink G a h) (fieldTerms G Λ plaq)
        (fieldCouplings b J (a' - a) (h' - h)) *ᵥ f =
      (twoFieldHamiltonian Λ plaq a' b J h' (WithLp.toLp 2 f)).ofLp + (r : ℂ) • f := by
  set t : ℝ := (a + h + linkGap (Fintype.card G) a h) / 2 -
    (a' + h' + linkGap (Fintype.card G) a' h') / 2 with ht
  have h1 : siteLink G a h = siteLink G a' h' + ((a' - a : ℝ) : ℂ) • linkMeanMatrix G +
      ((h' - h : ℝ) : ℂ) • unitMatrix G + (t : ℂ) • 1 := by
    ext x y
    simp only [siteLink, linkMatrix, Matrix.map_apply, of_apply, Matrix.add_apply,
      Matrix.smul_apply, linkMeanMatrix, unitMatrix, diagonal_apply, Matrix.one_apply,
      smul_eq_mul, ht]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x = 1 <;> simp [hx] <;> ring
    · have h2 : ¬(x = 1 ∧ y = 1) := fun h ↦ hxy (h.1.trans h.2.symm)
      simp [hxy, h2]
      ring
  have h2 : ∀ (e : E) (M : Matrix G G ℂ), piKronecker (Pi.mulSingle e M) =
      placeAt (X := fun _ : E ↦ G) e M := fun e M ↦
    (placeAt_eq_piKronecker (X := fun _ : E ↦ G) e M).symm
  have h3 : couplingMatrix (fun _ ↦ siteLink G a h) (fieldTerms G Λ plaq)
      (fieldCouplings b J (a' - a) (h' - h)) =
        strongMatrix G Λ plaq a' b J h' + ((t * Fintype.card E : ℝ) : ℂ) • 1 := by
    rw [couplingMatrix, strongMatrix, hamiltonian_strongTerms]
    simp only [h2, h1, placeAt_add, placeAt_smul, placeAt_one, sum_add_distrib,
      Interaction.hamiltonian, coupled_term, Fintype.sum_sum_type, fieldTerms, fieldCouplings,
      Sum.elim_inl, Sum.elim_inr, sum_const, card_univ]
    simp only [← smul_sum, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    push_cast
    module
  refine ⟨t * Fintype.card E + ((linkGap (Fintype.card G) a' h' - a' - h') / 2 * Fintype.card E -
    b * Fintype.card P - J * Fintype.card V), fun f ↦ ?_⟩
  rw [h3, add_mulVec, strongMatrix_mulVec, smul_mulVec, one_mulVec, Complex.ofReal_add, add_smul]
  module

theorem isHermitian_of_mulVec {n : Type*} [Fintype n]
    {T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n} (hT : T.IsSymmetric) {M : Matrix n n ℂ}
    {r : ℝ} (h : ∀ f : n → ℂ, M *ᵥ f = (T (WithLp.toLp 2 f)).ofLp + (r : ℂ) • f) :
    M.IsHermitian := by
  classical
  refine Matrix.isSymmetric_toEuclideanLin_iff.1 fun x y ↦ ?_
  have h1 : ∀ x : EuclideanSpace ℂ n, toEuclideanLin M x = T x + (r : ℂ) • x := fun x ↦ by
    refine WithLp.ofLp_injective 2 ?_
    change M *ᵥ x.ofLp = _
    rw [h]
    rfl
  rw [h1, h1, inner_add_left, inner_add_right, hT x y, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

/-- A lowest state is one of a matrix that differs by a constant. -/
theorem isLowestVector_of_mulVec {n : Type*} [Fintype n]
    {T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n} {f : EuclideanSpace ℂ n} (hf : f ≠ 0)
    {x : ℝ} (hx : T f = (x : ℂ) • f) (hmin : ∀ φ, x * ‖φ‖ ^ 2 ≤ RCLike.re ⟪φ, T φ⟫_ℂ)
    {M : Matrix n n ℂ} {r : ℝ}
    (h : ∀ f : n → ℂ, M *ᵥ f = (T (WithLp.toLp 2 f)).ofLp + (r : ℂ) • f) :
    IsLowestVector M ((‖f‖ : ℂ)⁻¹ • f).ofLp := by
  refine ⟨?_, x + r, ?_, fun φ ↦ ?_⟩
  · rw [WithLp.toLp_ofLp]
    exact norm_smul_inv_norm (𝕜 := ℂ) hf
  · rw [h, WithLp.toLp_ofLp, map_smul, hx, smul_comm, Complex.ofReal_add, add_smul]
    rfl
  · have h4 := hmin (WithLp.toLp 2 φ)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h4
    rw [h, dotProduct_add, dotProduct_smul, star_dotProduct_self_eq, Complex.add_re, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    have h5 : (WithLp.toLp 2 φ).ofLp = φ := rfl
    rw [h5] at h4
    have h6 : ∀ z : ℂ, RCLike.re z = z.re := fun _ ↦ rfl
    rw [h6] at h4
    linarith

end StrongFields

/-- **Strong fields: the expectation of a local operator in the lowest state is Lipschitz continuous
in all couplings**, with a constant that depends neither on the size of the graph nor on the group.
See the module docstring. -/
theorem norm_expectation_sub_le {k D : ℕ} (hk : 1 ≤ k) (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hstar : ∀ v, (starLinks Λ v).card ≤ k)
    (hD : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card + 4 ≤ D) {a b J h v : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hpos : 0 < linkGap (Fintype.card G) a h) (hv : 0 < v)
    (hweak : 2 * Real.exp 1 * (√2 ^ k * v) * D * (k + 1) ≤ linkGap (Fintype.card G) a h)
    (hb : |b| ≤ v / 2) (hJ : |J| ≤ v / 2) {a' b' J' h' η : ℝ} (ha' : |a' - a| ≤ η)
    (hb' : |b' - b| ≤ η) (hJ' : |J' - J| ≤ η) (hh' : |h' - h| ≤ η)
    {E₀ E₀' : ℝ} {f f' : EuclideanSpace ℂ (E → G)} (hf : IsLowestTwoField Λ plaq a b J h E₀ f)
    (hf' : IsLowestTwoField Λ plaq a' b' J' h' E₀' f')
    {O : Matrix (E → G) (E → G) ℂ} {s : Finset E}
    (hO : O ∈ supportedOperators (fun _ : E ↦ G) s) :
    ‖stateMean f' O - stateMean f O‖ ≤
      8 * localBound k s.card ‖O‖ * (η / v) := by
  obtain ⟨Ω, h1, h2, h3⟩ := exists_link_gap (G := G) ha hh hpos
  obtain ⟨U, o, ε, hbasis⟩ := exists_isSiteBasis (X := fun _ : E ↦ G)
    (h := fun _ ↦ siteLink G a h) (fun _ ↦ h1) (fun _ ↦ h2) hpos fun _ ↦ h3
  have hΦ := isWeakUpTo_fieldTerms (G := G) Λ plaq hk hplaq hstar hD hpos hv hweak
  obtain ⟨r, hr⟩ := exists_couplingMatrix_mulVec (G := G) Λ plaq a h a b J h
  obtain ⟨r', hr'⟩ := exists_couplingMatrix_mulVec (G := G) Λ plaq a h a' b' J' h'
  rw [sub_self, sub_self] at hr
  have hη := (abs_nonneg _).trans ha'
  rw [stateMean_eq hf.ne_zero, stateMean_eq hf'.ne_zero]
  refine (hbasis.norm_ground_sub_le hΦ (norm_fieldCouplings_le hb hJ)
    (isHermitian_of_mulVec (isSymmetric_twoFieldHamiltonian Λ plaq a b J h) hr)
    (isHermitian_of_mulVec (isSymmetric_twoFieldHamiltonian Λ plaq a' b' J' h') hr')
    (isLowestVector_of_mulVec hf.ne_zero hf.energy hf.lowest hr)
    (isLowestVector_of_mulVec hf'.ne_zero hf'.energy hf'.lowest hr') hO).trans ?_
  have h4 : 0 ≤ localBound k s.card ‖O‖ := (norm_nonneg O).trans (le_localBound k _ (norm_nonneg O))
  gcongr
  exact norm_fieldCouplings_sub_le hb' hJ' (by rwa [sub_zero]) (by rwa [sub_zero])

end GroupElement

end LGT

end
