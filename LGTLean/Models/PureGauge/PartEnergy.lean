/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.LargeGroupEnergy
import LGTLean.Models.PureGauge.StrongFieldLimit
import LGTLean.Net.SpectralFlow.Bands

/-!
# The lowest energy in a part of an infinite lattice

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` is a sum of terms
`w_i (1 - T_i)` with projections `T_i`. Let `S`, `T`, `F` be vertices, plaquettes and links of a
part of an infinite lattice (`LGT.GroupElement.FinitePatch.Embeds`), and let `e` be the lowest
eigenvalue of the sum of the terms in the part (`LGT.GroupElement.partEnergy`), which does not
depend on the finite lattice. For `a, b, J, h ≥ 0`, in every finite lattice in which the part
embeds,

* `LGT.GroupElement.FinitePatch.Embeds.partEnergy_le`: **the mean energy of the terms of the part is
  at least `e` in every state**;
* `LGT.GroupElement.FinitePatch.Embeds.exists_partEnergy_eq`: **there is a state in which it is
  equal to `e`.**

These are the two sides of the comparison of a large lattice with cubes in
`LGTLean/Examples/LargeGroupEnergyDensity.lean`.
-/

open Finset Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace LGT.GroupElement

open StrongFields

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-! ### The terms as projections -/

section Terms

variable {V E P : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-- The couplings of the four kinds of terms. -/
def termWeight {P V E E' : Type*} (a b J h : ℝ) : (P ⊕ V) ⊕ (E ⊕ E') → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ b) fun _ ↦ J) (Sum.elim (fun _ ↦ a) fun _ ↦ h)

theorem termWeight_nonneg {P V E E' : Type*} {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (i : (P ⊕ V) ⊕ (E ⊕ E')) : 0 ≤ termWeight a b J h i := by
  rcases i with (_ | _) | (_ | _)
  exacts [hb, hJ, ha, hh]

theorem termWeight_le {P V E E' : Type*} {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (i : (P ⊕ V) ⊕ (E ⊕ E')) : termWeight a b J h i ≤ a + b + J + h := by
  rcases i with (_ | _) | (_ | _) <;> simp only [termWeight, Sum.elim_inl, Sum.elim_inr] <;>
    linarith

/-- The projections `Q_p`, `R_v`, `P_e` and `P'_e`. -/
def termProjection : (P ⊕ V) ⊕ (E ⊕ E) →
    EuclideanSpace ℂ (E → G) →ₗ[ℂ] EuclideanSpace ℂ (E → G) :=
  Sum.elim (Sum.elim (fun p ↦ flatPart Λ (plaq p).2) (vertexAverage Λ))
    (Sum.elim linkAverage unitPart)

/-- The mean of `1 - T_i`, times the square of the norm. -/
def excitation (f : EuclideanSpace ℂ (E → G)) (i : (P ⊕ V) ⊕ (E ⊕ E)) : ℝ :=
  ‖f‖ ^ 2 - ‖termProjection Λ plaq i f‖ ^ 2

omit [Fintype P] in
theorem isSymmetric_termProjection (i : (P ⊕ V) ⊕ (E ⊕ E)) :
    (termProjection (G := G) Λ plaq i).IsSymmetric := by
  rcases i with (p | v) | (e | e)
  exacts [isSymmetric_flatPart Λ _, isSymmetric_vertexAverage Λ v, isSymmetric_linkAverage e,
    isSymmetric_unitPart e]

omit [Fintype P] in
theorem termProjection_sq (i : (P ⊕ V) ⊕ (E ⊕ E)) (f : EuclideanSpace ℂ (E → G)) :
    termProjection Λ plaq i (termProjection Λ plaq i f) = termProjection Λ plaq i f := by
  rcases i with (p | v) | (e | e)
  exacts [flatPart_flatPart Λ _ f, vertexAverage_vertexAverage Λ v f, linkAverage_linkAverage e f,
    unitPart_unitPart e f]

omit [Fintype P] in
theorem excitation_nonneg (f : EuclideanSpace ℂ (E → G)) (i : (P ⊕ V) ⊕ (E ⊕ E)) :
    0 ≤ excitation Λ plaq f i :=
  sub_nonneg.2 (norm_sq_projection_le (isSymmetric_termProjection Λ plaq i)
    (termProjection_sq Λ plaq i) f)

omit [Fintype V] [Fintype P] in
theorem excitation_le (f : EuclideanSpace ℂ (E → G)) (i : (P ⊕ V) ⊕ (E ⊕ E)) :
    excitation Λ plaq f i ≤ ‖f‖ ^ 2 := sub_le_self _ (sq_nonneg _)

/-- **The energy is the sum of the excitations with their couplings.** -/
theorem re_inner_eq_sum (a b J h : ℝ) (f : EuclideanSpace ℂ (E → G)) :
    RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ =
      ∑ i, termWeight a b J h i * excitation Λ plaq f i := by
  rw [inner_twoFieldHamiltonian, show ∀ x : ℝ, RCLike.re (x : ℂ) = x from Complex.ofReal_re]
  simp only [Fintype.sum_sum_type, termWeight, excitation, termProjection, Sum.elim_inl,
    Sum.elim_inr, ← mul_sum, fluxForm, vortexForm, chargeForm, fieldForm]
  ring

omit [Fintype P] in
theorem fieldTerms_mulVec (i : (P ⊕ V) ⊕ (E ⊕ E)) (f : EuclideanSpace ℂ (E → G)) :
    (fieldTerms G Λ plaq).term i *ᵥ f.ofLp = (termProjection Λ plaq i f).ofLp := by
  funext g
  rcases i with (p | v) | (e | e)
  · change (flatMatrix Λ plaq p *ᵥ f.ofLp) g = flatPart Λ (plaq p).2 f g
    rw [flatMatrix, mulVec_diagonal, flatPart_apply, ite_mul, one_mul, zero_mul]
  · change (vertexMatrix Λ v *ᵥ f.ofLp) g = vertexAverage Λ v f g
    rw [vertexMatrix, smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      vertexAverage_apply]
    congr 1
    exact sum_congr rfl fun k _ ↦ by rw [StrongFields.permMatrix_mulVec, linkPerm_apply]
  · change (placeAt (X := fun _ : E ↦ G) e (linkMeanMatrix G) *ᵥ f.ofLp) g = linkAverage e f g
    rw [placeAt_mulVec_apply (X := fun _ : E ↦ G), linkAverage_apply, mul_sum]
    rfl
  · change (placeAt (X := fun _ : E ↦ G) e (unitMatrix G) *ᵥ f.ofLp) g = unitPart e f g
    rw [placeAt_mulVec_apply (X := fun _ : E ↦ G), unitPart_apply, sum_eq_single (g e)]
    · rw [unitMatrix, diagonal_apply_eq, Function.update_eq_self, ite_mul, one_mul, zero_mul]
    · intro x _ hx
      rw [unitMatrix, diagonal_apply_ne _ (Ne.symm hx), zero_mul]
    · exact fun h ↦ absurd (mem_univ _) h

omit [Fintype P] in
/-- The mean of the matrix `1 - T_i`. -/
theorem re_dotProduct_one_sub (i : (P ⊕ V) ⊕ (E ⊕ E)) (f : EuclideanSpace ℂ (E → G)) :
    (star f.ofLp ⬝ᵥ ((1 - (fieldTerms G Λ plaq).term i) *ᵥ f.ofLp)).re =
      excitation Λ plaq f i := by
  have h1 : ∀ x y : EuclideanSpace ℂ (E → G), star x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℂ := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [sub_mulVec, one_mulVec, fieldTerms_mulVec, dotProduct_sub, h1, h1,
    inner_projection_self (isSymmetric_termProjection Λ plaq i) (termProjection_sq Λ plaq i),
    inner_self_eq_norm_sq_to_K, Complex.sub_re]
  have h2 : ((‖f‖ : ℂ) ^ 2) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  exact congrArg₂ (· - ·) ((congrArg Complex.re h2).trans (Complex.ofReal_re _))
    (Complex.ofReal_re _)

end Terms

/-! ### The energy of a part -/

variable {𝕍 𝔼 ℙ : Type} [DecidableEq 𝕍] [DecidableEq 𝔼] (Λ₀ : Lattice 𝕍 𝔼)
  (sq : ℙ → List (𝔼 × Bool))

variable (G) in
/-- The sum of the terms in a part of the infinite lattice. -/
def partMatrix (S : Finset 𝕍) (T : Finset ℙ) (F : Finset 𝔼) (a b J h : ℝ) :
    Matrix (↥F → G) (↥F → G) ℂ :=
  ∑ j, (termWeight a b J h j : ℂ) • (1 - (partTerms G Λ₀ sq S T F).term j)

omit [Fintype G] [DecidableEq G] [DecidableEq 𝔼] in
theorem inv_linkPerm (x : 𝕍) (c : G) (e : 𝔼) :
    (linkPerm Λ₀ x c e)⁻¹ = linkPerm Λ₀ x c⁻¹ e := by
  ext g
  have h1 : ∀ y, (Pi.mulSingle x c⁻¹ : 𝕍 → G) y = ((Pi.mulSingle x c : 𝕍 → G) y)⁻¹ := fun y ↦ by
    rw [Pi.mulSingle_inv, Pi.inv_apply]
  simp [linkPerm, h1, Equiv.Perm.inv_def, mul_assoc]

theorem isHermitian_partTerms (S : Finset 𝕍) (T : Finset ℙ) (F : Finset 𝔼)
    (j : (↥T ⊕ ↥S) ⊕ (↥F ⊕ ↥F)) : ((partTerms G Λ₀ sq S T F).term j).IsHermitian := by
  rcases j with (p | x) | (e | e)
  · refine isHermitian_diagonal_of_self_adjoint _ (funext fun y ↦ ?_)
    rw [Pi.star_apply]
    split_ifs <;> simp
  · change ((Fintype.card G : ℂ)⁻¹ • ∑ c : G,
      permMatrix fun e : ↥F ↦ linkPerm Λ₀ x.val c e.val)ᴴ = (Fintype.card G : ℂ)⁻¹ • ∑ c : G,
        permMatrix fun e : ↥F ↦ linkPerm Λ₀ x.val c e.val
    rw [conjTranspose_smul, conjTranspose_sum, star_inv₀, star_natCast,
      ← Equiv.sum_comp (Equiv.inv G)]
    congr 1
    refine sum_congr rfl fun c _ ↦ ?_
    rw [StrongFields.conjTranspose_permMatrix]
    simp only [inv_linkPerm, Equiv.inv_apply, inv_inv]
  · refine isHermitian_placeAt (X := fun _ : ↥F ↦ G) ?_
    ext x y
    simp [linkMeanMatrix]
  · refine isHermitian_placeAt (X := fun _ : ↥F ↦ G)
      (isHermitian_diagonal_of_self_adjoint _ (funext fun y ↦ ?_))
    rw [Pi.star_apply]
    split_ifs <;> simp

theorem isHermitian_partMatrix (S : Finset 𝕍) (T : Finset ℙ) (F : Finset 𝔼) (a b J h : ℝ) :
    (partMatrix G Λ₀ sq S T F a b J h).IsHermitian := by
  rw [IsHermitian, partMatrix, conjTranspose_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
    (isHermitian_partTerms Λ₀ sq S T F j).eq, Complex.star_def, Complex.conj_ofReal]

variable (G) in
/-- **The lowest eigenvalue of the sum of the terms in a part.** -/
def partEnergy (S : Finset 𝕍) (T : Finset ℙ) (F : Finset 𝔼) (a b J h : ℝ) : ℝ :=
  (IsGappedVacua.exists_lowest (isHermitian_partMatrix (G := G) Λ₀ sq S T F a b J h)).choose

namespace FinitePatch

variable {Λ₀ sq} {Q : FinitePatch Λ₀ sq} {S : Finset 𝕍} {T : Finset ℙ} {F : Finset 𝔼}

theorem Embeds.placeAlong_partMatrix (hQ : Q.Embeds S T F) (a b J h : ℝ) :
    placeAlong (X := fun _ : Q.E ↦ G) (Q.linkEmb hQ.link_inj) (partMatrix G Λ₀ sq S T F a b J h) =
      ∑ j, (termWeight a b J h j : ℂ) • (1 - (fieldTerms G Q.Λ Q.plaq).term (hQ.index j)) := by
  rw [partMatrix, placeAlong_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [placeAlong_smul, placeAlong_sub, placeAlong_one, hQ.isPart.term]

theorem Embeds.re_dotProduct_partMatrix (hQ : Q.Embeds S T F) (a b J h : ℝ)
    (f : EuclideanSpace ℂ (Q.E → G)) :
    (star f.ofLp ⬝ᵥ (placeAlong (X := fun _ : Q.E ↦ G) (Q.linkEmb hQ.link_inj)
      (partMatrix G Λ₀ sq S T F a b J h) *ᵥ f.ofLp)).re =
        ∑ j, termWeight a b J h j * excitation Q.Λ Q.plaq f (hQ.index j) := by
  rw [hQ.placeAlong_partMatrix, sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, re_dotProduct_one_sub]

/-- **The mean energy of the terms of a part is at least its lowest eigenvalue.** -/
theorem Embeds.partEnergy_le (hQ : Q.Embeds S T F) (a b J h : ℝ)
    (f : EuclideanSpace ℂ (Q.E → G)) : partEnergy G Λ₀ sq S T F a b J h * ‖f‖ ^ 2 ≤
      ∑ j, termWeight a b J h j * excitation Q.Λ Q.plaq f (hQ.index j) := by
  have hspec := (IsGappedVacua.exists_lowest
    (isHermitian_partMatrix (G := G) Λ₀ sq S T F a b J h)).choose_spec.1
  have hH : (partMatrix G Λ₀ sq S T F a b J h -
      (partEnergy G Λ₀ sq S T F a b J h : ℂ) • 1).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      (isHermitian_partMatrix Λ₀ sq S T F a b J h).eq, Complex.star_def, Complex.conj_ofReal]
  have hpos : (partMatrix G Λ₀ sq S T F a b J h -
      (partEnergy G Λ₀ sq S T F a b J h : ℂ) • 1).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg hH fun x ↦ Complex.le_def.2 ⟨?_, ?_⟩
    · have h1 := hspec (WithLp.toLp 2 x)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      have h2 : (toEuclideanLin (partMatrix G Λ₀ sq S T F a b J h) (WithLp.toLp 2 x)).ofLp =
        partMatrix G Λ₀ sq S T F a b J h *ᵥ x := rfl
      rw [h2] at h1
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul, Complex.re_ofReal_mul, ProductVacuum.star_dotProduct_self_eq,
        Complex.ofReal_re, Complex.zero_re]
      exact sub_nonneg.2 h1
    · exact (hH.im_star_dotProduct_mulVec_self x).symm
  have h1 := posSemidef_placeAlong (X := fun _ : Q.E ↦ G) (Q.linkEmb hQ.link_inj) hpos
  have h2 := (Complex.le_def.1 (h1.dotProduct_mulVec_nonneg f.ofLp)).1
  rw [placeAlong_sub, placeAlong_smul, placeAlong_one, sub_mulVec, dotProduct_sub, Complex.sub_re,
    hQ.re_dotProduct_partMatrix, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul, ProductVacuum.star_dotProduct_self_eq, Complex.ofReal_re,
    Complex.zero_re] at h2
  have h3 : ‖WithLp.toLp 2 f.ofLp‖ = ‖f‖ := rfl
  rw [h3] at h2
  linarith

/-- **There is a state in which it is equal to the lowest eigenvalue.** -/
theorem Embeds.exists_partEnergy_eq (hQ : Q.Embeds S T F) (a b J h : ℝ) :
    ∃ f : EuclideanSpace ℂ (Q.E → G), f ≠ 0 ∧
      ∑ j, termWeight a b J h j * excitation Q.Λ Q.plaq f (hQ.index j) =
        partEnergy G Λ₀ sq S T F a b J h * ‖f‖ ^ 2 := by
  obtain ⟨χ, hχ1, hχ⟩ := (IsGappedVacua.exists_lowest
    (isHermitian_partMatrix (G := G) Λ₀ sq S T F a b J h)).choose_spec.2
  set ε := partEnergy G Λ₀ sq S T F a b J h with hε
  set M := partMatrix G Λ₀ sq S T F a b J h with hM
  have hχ' : M *ᵥ χ.ofLp = (ε : ℂ) • χ.ofLp := congrArg WithLp.ofLp hχ
  set N := vecMulVec χ.ofLp (star χ.ofLp) with hN
  have hMN : M * N = (ε : ℂ) • N := by rw [hN, mul_vecMulVec, hχ', smul_vecMulVec]
  have hN0 : N ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (· *ᵥ χ.ofLp) h0
    simp only [hN, vecMulVec_mulVec, zero_mulVec, ProductVacuum.star_dotProduct_self_eq] at h1
    have h2 : ‖WithLp.toLp 2 χ.ofLp‖ = 1 := hχ1
    rw [h2] at h1
    have h3 : χ.ofLp = 0 := by simpa using h1
    have h4 : χ = 0 := WithLp.ofLp_injective 2 h3
    rw [h4, norm_zero] at hχ1
    exact zero_ne_one hχ1
  have hP0 : placeAlong (X := fun _ : Q.E ↦ G) (Q.linkEmb hQ.link_inj) N ≠ 0 := fun h0 ↦
    hN0 (placeAlong_injective (X := fun _ : Q.E ↦ G) (Q.linkEmb hQ.link_inj)
      (h0.trans (placeAlong_zero (X := fun _ : Q.E ↦ G) _).symm))
  obtain ⟨v, hv⟩ : ∃ v, placeAlong (X := fun _ : Q.E ↦ G) (Q.linkEmb hQ.link_inj) N *ᵥ v ≠ 0 := by
    by_contra! h0
    exact hP0 (Matrix.ext_of_mulVec_single fun g ↦ by rw [h0, zero_mulVec])
  refine ⟨WithLp.toLp 2 (placeAlong (X := fun _ : Q.E ↦ G) (Q.linkEmb hQ.link_inj) N *ᵥ v),
    fun h0 ↦ hv (congrArg WithLp.ofLp h0), ?_⟩
  rw [← hQ.re_dotProduct_partMatrix, ← hM]
  simp only [mulVec_mulVec]
  rw [← placeAlong_mul (X := fun _ : Q.E ↦ G), hMN, placeAlong_smul, smul_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul, ProductVacuum.star_dotProduct_self_eq, Complex.ofReal_re]

end FinitePatch

end LGT.GroupElement

end
