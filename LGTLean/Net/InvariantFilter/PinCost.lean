/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.Pins

/-!
# The cost of a symmetry on a region

The entropy estimates with invariant filters contain the cost of the symmetry on a region `X`, the
sum `∑ λ_i d_i log d_i` for a resolution of the identity by invariant projections `p_i` of rank
`d_i` on eigenspaces of the state `ρ` of `X` (`Entropy.HasInvariantPins`). This file bounds it.

Let `q_j` be projections on `X` with sum `1` and with ranks `r_j`. **If the `q_j` are invariant, the
cost is at most `∑ ⟨q_j⟩ log r_j`** (`Entropy.hasInvariantPins_of_projections`). It is enough that
`Q q_j Q` is invariant for some Hermitian `Q` with `Q ρ = ρ`. For a gauge theory `Q` is the
projection on the vectors that are invariant under the gauge transformations in the interior of `X`,
and `q_j` fixes the states of the links in the interior and the representation on the links at the
boundary. So the cost is of the order of the boundary.

*Proof.* Let the `p_i` be minimal, so that `p_i K p_i` is a multiple of `p_i` for every invariant
`K`. If `λ_i ≠ 0`, then `Q p_i = p_i`, and `p_i q_j p_i = c p_i`. If `c ≠ 0`, then the rank `d_i` of
`p_i` is at most the rank `r_j` of `q_j`. Hence
`λ_i d_i log d_i = ∑_j tr (ρ p_i q_j p_i) log d_i ≤ ∑_j tr (ρ p_i q_j p_i) log r_j`, and the sum
over `i` is `∑_j tr (ρ q_j) log r_j`. The representations of the symmetry do not occur.

The statements mention no gauge theory and belong in QICLean.
-/

open Complex Matrix ManyBody
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace Entropy

section Projection

variable {m : Type*} [Fintype m] [DecidableEq m] {p q : Matrix m m ℂ}

omit [DecidableEq m] in
/-- The trace of a projection is its rank. -/
theorem trace_eq_rank_of_projection (hp : p.IsHermitian) (hp2 : p * p = p) :
    p.trace = p.rank := by
  classical
  set U : Matrix m m ℂ := ↑hp.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have h01 : ∀ x, hp.eigenvalues x = 0 ∨ hp.eigenvalues x = 1 := fun x ↦ by
    have h1 := hp.mulVec_eigenvectorBasis x
    have h2 : p *ᵥ (p *ᵥ ⇑(hp.eigenvectorBasis x)) = p *ᵥ ⇑(hp.eigenvectorBasis x) := by
      rw [mulVec_mulVec, hp2]
    rw [h1, mulVec_smul, h1, smul_smul] at h2
    have h3 : (⇑(hp.eigenvectorBasis x) : m → ℂ) ≠ 0 := fun h ↦
      hp.eigenvectorBasis.orthonormal.ne_zero x ((WithLp.ofLp_eq_zero 2).1 h)
    have h4 := smul_left_injective ℝ h3 h2
    rcases mul_eq_zero.1 (show hp.eigenvalues x * (hp.eigenvalues x - 1) = 0 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [hp.trace_eq_sum_eigenvalues, hp.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases h01 x with h | h <;> simp [h]

omit [DecidableEq m] in
/-- A projection of rank zero vanishes. -/
theorem eq_zero_of_rank_eq_zero (hp : p.IsHermitian) (hp2 : p * p = p) (h : p.rank = 0) :
    p = 0 := by
  refine trace_conjTranspose_mul_self_eq_zero_iff.1 ?_
  rw [hp.eq, hp2, trace_eq_rank_of_projection hp hp2, h, Nat.cast_zero]

omit [DecidableEq m] in
/-- If `p q p` is a nonzero multiple of the projection `p`, the rank of `p` is at most that of
`q`. -/
theorem rank_le_of_mul_mul_eq_smul {c : ℂ} (hc : c ≠ 0) (h : p * q * p = c • p) :
    p.rank ≤ q.rank := by
  have h1 : p = c⁻¹ • p * q * p := by
    rw [Matrix.smul_mul, Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  conv_lhs => rw [h1]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- The spectral projections of `U diag(a) U*` sum to `1`. -/
theorem sum_cfc_indicator_eq_one {A U : Matrix m m ℂ} (hU : Uᴴ * U = 1) {a : m → ℝ}
    (hA : A = U * diagonal (fun x ↦ (a x : ℂ)) * Uᴴ) :
    ∑ t ∈ Finset.univ.image a, cfc (fun s ↦ if s = t then (1 : ℝ) else 0) A = 1 := by
  rw [hA]
  simp only [cfc_conj_diagonal hU]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h1 : ∑ t ∈ Finset.univ.image a,
      diagonal (fun x ↦ (((if a x = t then 1 else 0 : ℝ)) : ℂ)) = 1 := by
    ext x y
    rw [Matrix.sum_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [diagonal_apply_eq, Matrix.one_apply_eq, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem a (Finset.mem_univ x))]
    · simp [diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
  rw [h1, Matrix.mul_one, mul_eq_one_comm.1 hU]

end Projection

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}
  {G : OnsiteSymmetry fun v ↦ Fin (n v)} {X : Finset V}

/-- A projection of the algebra `𝒜_X` is **minimal** if `p K p` is a multiple of `p` for every
invariant `K`. -/
def IsMinimalProjection (G : OnsiteSymmetry fun v ↦ Fin (n v)) (X : Finset V)
    (p : Matrix (RegionConfig (fun v ↦ Fin (n v)) X) (RegionConfig (fun v ↦ Fin (n v)) X) ℂ) :
    Prop :=
  ∀ K, G.IsInvariant X K → ∃ c : ℂ, p * K * p = c • p

/-- **A projection that is not minimal can be divided.** -/
theorem exists_subprojection {e : Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ} (he : e.IsHermitian) (he2 : e * e = e)
    (heG : G.IsInvariant X e) (hmin : ¬IsMinimalProjection G X e) :
    ∃ f, f.IsHermitian ∧ f * f = f ∧ G.IsInvariant X f ∧ e * f = f ∧ f ≠ 0 ∧ f ≠ e := by
  classical
  -- a Hermitian element of `e 𝒜 e` that is not a multiple of `e`
  obtain ⟨A, hA, hAG, hAe, hAc⟩ : ∃ A : Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ, A.IsHermitian ∧ G.IsInvariant X A ∧ Commute A e ∧
        ∀ t : ℝ, A * e ≠ (t : ℂ) • e := by
    by_contra hcon
    push Not at hcon
    refine hmin fun K hK ↦ ?_
    have hB : ∀ B : Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
        (RegionConfig (fun v ↦ Fin (n v)) X) ℂ, B.IsHermitian → G.IsInvariant X B →
        ∃ t : ℝ, e * B * e = (t : ℂ) • e := fun B hBh hBG ↦ by
      have h1 : e * (e * B * e) = e * B * e := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he2]
      have h2 : e * B * e * e = e * B * e := by rw [Matrix.mul_assoc, he2]
      obtain ⟨t, ht⟩ := hcon (e * B * e)
        (by rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, he.eq, hBh.eq,
          Matrix.mul_assoc])
        ((heG.mul hBG).mul heG) (h2.trans h1.symm)
      exact ⟨t, by rw [← ht, h2]⟩
    obtain ⟨t, ht⟩ := hB (K + Kᴴ) (by rw [IsHermitian]; simp [add_comm])
      (hK.add hK.conjTranspose)
    obtain ⟨t', ht'⟩ := hB (Complex.I • (K - Kᴴ)) (by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      simp only [Complex.star_def, Complex.conj_I, smul_sub, neg_smul]
      abel) ((hK.sub hK.conjTranspose).smul _)
    refine ⟨((t : ℂ) - Complex.I * t') / 2, ?_⟩
    have h1 : K = (1 / 2 : ℂ) • (K + Kᴴ) - (Complex.I / 2) • (Complex.I • (K - Kᴴ)) := by
      rw [smul_smul, show Complex.I / 2 * Complex.I = -(1 / 2) by
        rw [div_mul_eq_mul_div, Complex.I_mul_I]; ring]
      module
    conv_lhs => rw [h1]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ht, Matrix.mul_smul,
      Matrix.smul_mul, ht']
    module
  -- a spectral projection of `A` on the range of `e`
  set U : Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ := ↑hA.eigenvectorUnitary
  set a := hA.eigenvalues
  have hU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hAeq : A = U * diagonal (fun x ↦ (a x : ℂ)) * Uᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [U, a, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  let g : ℝ → ℝ → ℝ := fun t s ↦ if s = t then 1 else 0
  have hsum : ∑ t ∈ Finset.univ.image a, cfc (g t) A = 1 :=
    sum_cfc_indicator_eq_one hU hAeq
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hAc 0 (by simp)
  obtain ⟨t, -, ht⟩ : ∃ t ∈ Finset.univ.image a, cfc (g t) A * e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine he0 ?_
    rw [← Matrix.one_mul e, ← hsum, Finset.sum_mul]
    exact Finset.sum_eq_zero hcon
  have hcomm : Commute (cfc (g t) A) e := (hAe.cfc_real (g t))
  have hgh : (cfc (g t) A).IsHermitian := cfc_predicate _ _
  have hg2 : cfc (g t) A * cfc (g t) A = cfc (g t) A := by
    rw [hAeq, cfc_conj_diagonal hU, conj_diagonal_mul_conj_diagonal hU]
    congr 3
    funext x
    by_cases h : a x = t <;> simp [g, h]
  have hAg : A * cfc (g t) A = (t : ℂ) • cfc (g t) A := by
    rw [hAeq, cfc_conj_diagonal hU, conj_diagonal_mul_conj_diagonal hU, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← diagonal_smul]
    congr 3
    funext x
    by_cases h : a x = t <;> simp [g, h]
  refine ⟨cfc (g t) A * e, ?_, ?_, (hAG.cfc hA _).mul heG, ?_, ht, fun h ↦ hAc t ?_⟩
  · rw [IsHermitian, conjTranspose_mul, he.eq, hgh.eq, hcomm.eq]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc e, ← hcomm.eq, Matrix.mul_assoc, he2,
      ← Matrix.mul_assoc, hg2]
  · rw [← Matrix.mul_assoc, ← hcomm.eq, Matrix.mul_assoc, he2]
  · conv_lhs => rw [← h]
    rw [← Matrix.mul_assoc, hAg, Matrix.smul_mul, h]

/-- **Every invariant projection is a sum of minimal invariant projections.** -/
theorem exists_minimal_projections : ∀ (r : ℕ) {e : Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ}, e.rank ≤ r → e.IsHermitian → e * e = e →
    G.IsInvariant X e → ∃ (k : ℕ) (p : Fin k → Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ),
      (∀ i, (p i).IsHermitian ∧ p i * p i = p i ∧ G.IsInvariant X (p i) ∧
        IsMinimalProjection G X (p i) ∧ e * p i = p i) ∧ ∑ i, p i = e
  | r, e, hr, he, he2, heG => by
    by_cases hmin : IsMinimalProjection G X e
    · exact ⟨1, fun _ ↦ e, fun _ ↦ ⟨he, he2, heG, hmin, he2⟩, by simp⟩
    obtain ⟨f, hf, hf2, hfG, hef, hf0, hfe⟩ := exists_subprojection he he2 heG hmin
    have hfe' : f * e = f := by
      have := congrArg conjTranspose hef
      rwa [conjTranspose_mul, he.eq, hf.eq] at this
    -- the complement of `f` in `e`
    have hg : (e - f).IsHermitian := he.sub hf
    have hg2 : (e - f) * (e - f) = e - f := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, he2, hef, hfe', hf2]
      abel
    have hpos : ∀ {q : Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
        (RegionConfig (fun v ↦ Fin (n v)) X) ℂ}, q.IsHermitian → q * q = q → q ≠ 0 →
        0 < q.rank := fun h1 h2 hq ↦
      Nat.pos_of_ne_zero fun h ↦ hq (eq_zero_of_rank_eq_zero h1 h2 h)
    have hrank : f.rank + (e - f).rank = e.rank := by
      have h1 := trace_eq_rank_of_projection hf hf2
      have h2 := trace_eq_rank_of_projection hg hg2
      have h3 := trace_eq_rank_of_projection he he2
      rw [trace_sub, h1, h3] at h2
      have h4 : ((f.rank + (e - f).rank : ℕ) : ℂ) = e.rank := by
        push_cast
        rw [← h2]
        ring
      exact_mod_cast h4
    have h1 := hpos hf hf2 hf0
    have h2 := hpos hg hg2 (sub_ne_zero.2 hfe.symm)
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨k, p, hp, hps⟩ := exists_minimal_projections r (by omega) hf hf2 hfG
    obtain ⟨k', p', hp', hps'⟩ := exists_minimal_projections r (by omega) hg hg2 (heG.sub hfG)
    refine ⟨k + k', Fin.append p p', fun i ↦ ?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
      · rw [Fin.append_left]
        obtain ⟨a1, a2, a3, a4, a5⟩ := hp i
        exact ⟨a1, a2, a3, a4, by rw [← a5, ← Matrix.mul_assoc, hef]⟩
      · rw [Fin.append_right]
        obtain ⟨a1, a2, a3, a4, a5⟩ := hp' i
        exact ⟨a1, a2, a3, a4, by
          rw [← a5, ← Matrix.mul_assoc, Matrix.mul_sub, he2, hef]⟩
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hps, hps']
      abel

/-- **The cost of a symmetry.** Let `Ω` be an invariant vector, `Q` a Hermitian matrix on `X` with
`Q ρ = ρ` for the state `ρ` of `Ω` on `X`, and `q_j` projections on `X` with sum `1` such that
the `Q q_j Q` are invariant. Then there are invariant pins on `X` of cost at most
`∑ tr (ρ q_j) log (rank q_j)`. -/
theorem hasInvariantPins_of_projections {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩG : G.IsInvariantVector Ω) {Q : Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ} (hQ : Q.IsHermitian)
    (hQρ : Q * regionState Ω X = regionState Ω X) {J : Type*} [Fintype J]
    {q : J → Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ} (hq : ∀ j, (q j).IsHermitian)
    (hq2 : ∀ j, q j * q j = q j) (hq1 : ∑ j, q j = 1) (hqG : ∀ j, G.IsInvariant X (Q * q j * Q)) :
    HasInvariantPins G Ω X (∑ j, ((regionState Ω X * q j).trace).re * Real.log (q j).rank) := by
  classical
  set ρ := regionState Ω X with hρdef
  have hρ : ρ.IsHermitian := regionState_isHermitian X Ω
  have hρ0 : ρ.PosSemidef := regionState_posSemidef X Ω
  have hρG : G.IsInvariant X ρ := hΩG.regionState X
  -- the spectral projections of the state
  set U : Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ := ↑hρ.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  obtain ⟨a, hρeq⟩ : ∃ a : RegionConfig (fun v ↦ Fin (n v)) X → ℝ,
      ρ = U * diagonal (fun x ↦ (a x : ℂ)) * Uᴴ := by
    refine ⟨hρ.eigenvalues, ?_⟩
    conv_lhs => rw [hρ.spectral_theorem]
    simp [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  let g : ℝ → ℝ → ℝ := fun t s ↦ if s = t then 1 else 0
  let T : Finset ℝ := Finset.univ.image a
  have hsum : ∑ t ∈ T, cfc (g t) ρ = 1 := sum_cfc_indicator_eq_one hU hρeq
  have hg2 : ∀ t, cfc (g t) ρ * cfc (g t) ρ = cfc (g t) ρ := fun t ↦ by
    rw [hρeq, cfc_conj_diagonal hU, conj_diagonal_mul_conj_diagonal hU]
    congr 3
    funext x
    by_cases h : a x = t <;> simp [g, h]
  have hρg : ∀ t, ρ * cfc (g t) ρ = (t : ℂ) • cfc (g t) ρ := fun t ↦ by
    rw [hρeq, cfc_conj_diagonal hU, conj_diagonal_mul_conj_diagonal hU, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← diagonal_smul]
    congr 3
    funext x
    by_cases h : a x = t <;> simp [g, h]
  choose k p hp hps using fun t : T ↦ exists_minimal_projections (G := G) (X := X) _ le_rfl
    (cfc_predicate (g t) ρ : (cfc (g t) ρ).IsHermitian) (hg2 t) (hρG.cfc hρ _)
  let e := (Fintype.equivFin (Σ t : T, Fin (k t))).symm
  -- the pins
  have hpin : IsInvariantPins G Ω X (fun i ↦ p (e i).1 (e i).2) (fun i ↦ (e i).1.val)
      (fun i ↦ (p (e i).1 (e i).2).rank) := by
    refine ⟨fun i ↦ (hp _ _).1, fun i ↦ (hp _ _).2.1, fun i ↦ (hp _ _).2.2.1, ?_, fun i ↦ ?_,
      fun i ↦ trace_eq_rank_of_projection (hp _ _).1 (hp _ _).2.1⟩
    · rw [e.sum_comp fun x : Σ t : T, Fin (k t) ↦ p x.1 x.2, Fintype.sum_sigma]
      simp only [hps]
      rw [Finset.sum_coe_sort T fun t ↦ cfc (g t) ρ, hsum]
    · rw [← (hp _ _).2.2.2.2, ← Matrix.mul_assoc, hρg, Matrix.smul_mul]
  refine ⟨_, _, _, _, hpin, ?_⟩
  set P : Fin _ → Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
    (RegionConfig (fun v ↦ Fin (n v)) X) ℂ := fun i ↦ p (e i).1 (e i).2 with hP
  set lam : Fin _ → ℝ := fun i ↦ (e i).1.val with hlam
  have hmin : ∀ i, IsMinimalProjection G X (P i) := fun i ↦ (hp _ _).2.2.2.1
  have hPρ : ∀ i, P i * ρ = (lam i : ℂ) • P i := fun i ↦ by
    have := congrArg conjTranspose (hpin.regionState_mul i)
    rwa [conjTranspose_mul, conjTranspose_smul, (hpin.isHermitian i).eq, hρ.eq, Complex.star_def,
      Complex.conj_ofReal] at this
  -- one pin and one projection
  have hterm : ∀ i j, 0 ≤ ((ρ * (P i * q j * P i)).trace).re ∧
      ((ρ * (P i * q j * P i)).trace).re * Real.log (P i).rank ≤
        ((ρ * (P i * q j * P i)).trace).re * Real.log (q j).rank := fun i j ↦ by
    have h0 : 0 ≤ ((ρ * (P i * q j * P i)).trace).re := by
      have h1 : (P i * q j * P i) = (q j * P i)ᴴ * (q j * P i) := by
        rw [conjTranspose_mul, (hpin.isHermitian i).eq, (hq j).eq,
          ← Matrix.mul_assoc (P i * q j), Matrix.mul_assoc (P i) (q j) (q j), hq2]
      have h2 : (ρ * (P i * q j * P i)).trace = ((q j * P i) * ρ * (q j * P i)ᴴ).trace := by
        rw [h1, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
      rw [h2]
      exact (Complex.le_def.1 (hρ0.mul_mul_conjTranspose_same _).trace_nonneg).1
    refine ⟨h0, ?_⟩
    rcases h0.eq_or_lt with h1 | h1
    · rw [← h1, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ h0
    -- `λ ≠ 0`, hence `Q p = p`
    have hl : lam i ≠ 0 := fun hl ↦ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpin.regionState_mul i, hl] at h1
      simp at h1
    have hQP : Q * P i = P i := by
      have h2 : (lam i : ℂ) • (Q * P i) = (lam i : ℂ) • P i := by
        rw [← Matrix.mul_smul, ← hpin.regionState_mul i, ← Matrix.mul_assoc, hQρ]
      exact smul_right_injective _ (by exact_mod_cast hl) h2
    have hPQ : P i * Q = P i := by
      have := congrArg conjTranspose hQP
      rwa [conjTranspose_mul, (hpin.isHermitian i).eq, hQ.eq] at this
    obtain ⟨c, hc⟩ := hmin i _ (hqG j)
    have h3 : P i * q j * P i = c • P i := by
      rw [← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.mul_assoc _ Q, hQP]
    have hc0 : c ≠ 0 := fun h ↦ by
      rw [h3, h] at h1
      simp at h1
    have h4 := rank_le_of_mul_mul_eq_smul hc0 h3
    have h5 : 0 < (P i).rank := Nat.pos_of_ne_zero fun h ↦ by
      rw [h3, eq_zero_of_rank_eq_zero (hpin.isHermitian i) (hpin.mul_self i) h] at h1
      simp at h1
    exact Real.log_le_log (by exact_mod_cast h5) (by exact_mod_cast h4)
  -- the two sums
  have h1 : ∀ i, ∑ j, ((ρ * (P i * q j * P i)).trace).re = lam i * (P i).rank := fun i ↦ by
    rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hq1,
      Matrix.mul_one, hpin.mul_self, hpin.regionState_mul, trace_smul, hpin.trace_eq, smul_eq_mul]
    norm_cast
  have h2 : ∀ j, ∑ i, ((ρ * (P i * q j * P i)).trace).re = ((ρ * q j).trace).re := fun j ↦ by
    have h3 : ∀ i, (ρ * (P i * q j * P i)).trace = (ρ * P i * q j).trace := fun i ↦ by
      rw [show ρ * (P i * q j * P i) = (ρ * P i * q j) * P i by simp only [Matrix.mul_assoc],
        trace_mul_comm, hpin.regionState_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
        hpin.mul_self]
    simp only [h3]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hpin.sum_eq_one,
      Matrix.mul_one]
  calc ∑ i, lam i * (P i).rank * Real.log (P i).rank
      = ∑ i, ∑ j, ((ρ * (P i * q j * P i)).trace).re * Real.log (P i).rank := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, h1]
    _ ≤ ∑ i, ∑ j, ((ρ * (P i * q j * P i)).trace).re * Real.log (q j).rank :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hterm i j).2
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, h2]

end Entropy

end
