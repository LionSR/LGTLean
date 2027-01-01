/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GluedHalves
import LGTLean.Realization.MirrorLink
import LGTLean.Realization.SplitLink

/-!
# A link through a plane of reflection, with an energy cutoff

Let `b` be an orthonormal basis of the states of a link of a compact matrix group with
`E² b_k = ε_k b_k`. A link through a plane of reflection is split at its midpoint, and the second
half is the mirror image of the first (`LGT.RepFunctions.cutLink`). In the basis `b` and with the
restriction to the finitely many states with `ε_k ≤ r` this is a matrix `w`
(`LGT.RepFunctions.cutMatrix`).

* `w` is an isometry (`cutMatrix_conjTranspose_mul_self`). There is no error of the cutoff, since a
  link and both its halves have the same energy.
* The restricted link variables `P U_{a b} P` are split by `P U_{a c} P`
  (`isSplitBy_linkU`): `(Σ_c P U_{a c} P ⊗ (P U_{b c} P)‾) w = w P U_{a b} P`. The matrices of the
  reversed link variables are split in the same way (`isSplitBy_linkUrev`).
* The electric energy acts on either half (`casimir_cutMatrix_left`, `casimir_cutMatrix_right`),
  and so do the gauge transformations at the two ends.
* `w w* = Σ_i Q_i ⊗ Q̄_i` with finitely many matrices `Q_i`
  (`exists_cutMatrix_mul_conjTranspose`): it is the average of `R_h ⊗ R̄_h` over the gauge
  transformations `h` at the midpoint, with the right translations `R_h`.

These are the hypotheses on the cut sites in `LGTLean/Net/GluedHalves.lean`.
-/

open Matrix MeasureTheory ManyBody
open scoped Kronecker TensorProduct

noncomputable section

namespace LGT

/-! ### Restricted matrices -/

section Box

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M) (p : κ → Prop)

/-- The matrix of an operator in the basis `b`, restricted to the basis vectors with `p`. -/
def boxMatrix (A : Module.End ℂ M) : Matrix {k // p k} {k // p k} ℂ :=
  Matrix.of fun k l ↦ b.repr (A (b l)) k

variable {b p}

theorem boxMatrix_apply (A : Module.End ℂ M) (k l : {k // p k}) :
    boxMatrix b p A k l = b.repr (A (b l)) k := rfl

theorem boxMatrix_one [DecidableEq κ] : boxMatrix b p (1 : Module.End ℂ M) = 1 := by
  ext k l
  rw [boxMatrix_apply, one_apply_eq_self, b.repr_self, Finsupp.single_apply, Matrix.one_apply]
  simp [Subtype.ext_iff, eq_comm]

theorem boxMatrix_conjEnd (A : Module.End ℂ M) :
    boxMatrix b p (conjEnd b A) = conjMatrix (boxMatrix b p A) := by
  ext k l
  rw [boxMatrix_apply, repr_conjEnd]
  rfl

variable [Fintype {k // p k}]

/-- A vector in the span of the basis vectors with `p`. -/
theorem eq_sum_of_repr_eq_zero {x : M} (h : ∀ k, ¬ p k → b.repr x k = 0) :
    x = ∑ k : {k // p k}, b.repr x k • b k := by
  classical
  refine b.repr.injective (Finsupp.ext fun l ↦ ?_)
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hl : p l
  · rw [Finset.sum_eq_single (⟨l, hl⟩ : {k // p k}) (fun k _ hk ↦ ite_eq_right fun h1 ↦
      hk (Subtype.ext h1.symm)) (fun h1 ↦ absurd (Finset.mem_univ _) h1), ite_eq_left rfl]
  · rw [h l hl]
    refine (Finset.sum_eq_zero fun k _ ↦ ite_eq_right ?_).symm
    rintro rfl
    exact hl k.property

/-- A vector of the two halves in the span of the products of the basis vectors with `p`. -/
theorem tensor_eq_sum_of_repr_eq_zero {t : M ⊗[ℂ] M}
    (h : ∀ k k', ¬ (p k ∧ p k') → (b.tensorProduct b).repr t (k, k') = 0) :
    t = ∑ q : {k // p k} × {k // p k},
      (b.tensorProduct b).repr t (q.1, q.2) • (b q.1 ⊗ₜ[ℂ] b q.2) := by
  classical
  refine (b.tensorProduct b).repr.injective (Finsupp.ext fun ⟨l₁, l₂⟩ ↦ ?_)
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.tensorProduct_repr_tmul_apply, b.repr_self,
    Finsupp.single_apply, smul_eq_mul]
  by_cases hl : p l₁ ∧ p l₂
  · rw [Finset.sum_eq_single (⟨l₁, hl.1⟩, ⟨l₂, hl.2⟩)]
    · simp
    · intro q _ hq
      by_cases h1 : (q.1 : κ) = l₁
      · have h2 : (q.2 : κ) ≠ l₂ := fun h2 ↦ hq (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
        simp [Ne.symm h2]
      · simp [Ne.symm h1]
    · exact fun h1 ↦ absurd (Finset.mem_univ _) h1
  · rw [h _ _ hl]
    refine (Finset.sum_eq_zero fun q _ ↦ ?_).symm
    by_cases h1 : (q.1 : κ) = l₁
    · have h2 : (q.2 : κ) ≠ l₂ := fun h2 ↦ hl ⟨h1 ▸ q.1.property, h2 ▸ q.2.property⟩
      simp [Ne.symm h2]
    · simp [Ne.symm h1]

/-- The entries of a product operator on such a vector. -/
theorem repr_map_of_repr_eq_zero {t : M ⊗[ℂ] M}
    (h : ∀ k k', ¬ (p k ∧ p k') → (b.tensorProduct b).repr t (k, k') = 0) (A B : Module.End ℂ M)
    (q : {k // p k} × {k // p k}) :
    (b.tensorProduct b).repr (TensorProduct.map A B t) (q.1, q.2) =
      ∑ q', (boxMatrix b p A ⊗ₖ boxMatrix b p B) q q' *
        (b.tensorProduct b).repr t (q'.1, q'.2) := by
  conv_lhs => rw [tensor_eq_sum_of_repr_eq_zero h]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, TensorProduct.map_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, kroneckerMap_apply, boxMatrix_apply,
    boxMatrix_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The coefficients of the image of a combination of the products of basis vectors. -/
theorem repr_map_sum_tmul (c : {k // p k} × {k // p k} → ℂ) (A B : Module.End ℂ M) (k k' : κ) :
    (b.tensorProduct b).repr (TensorProduct.map A B (∑ q, c q • (b q.1 ⊗ₜ[ℂ] b q.2))) (k, k') =
      ∑ q, c q * (b.repr (A (b q.1)) k * b.repr (B (b q.2)) k') := by
  have h := map_sum (Finsupp.lapply (k, k') ∘ₗ (b.tensorProduct b).repr.toLinearMap ∘ₗ
    TensorProduct.map A B) (fun q : {k // p k} × {k // p k} ↦ c q • (b q.1 ⊗ₜ[ℂ] b q.2)) Finset.univ
  refine h.trans (Finset.sum_congr rfl fun q _ ↦ ?_)
  change (b.tensorProduct b).repr (TensorProduct.map A B (c q • (b q.1 ⊗ₜ[ℂ] b q.2))) (k, k') = _
  rw [map_smul, map_smul, Finsupp.smul_apply, TensorProduct.map_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, smul_eq_mul]
  ring

end Box

namespace RepFunctions

/-! ### The states of a cut link -/

section CutLink

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} (b : Module.Basis κ ℂ (Space D)) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)

/-- **A cut link**: the link is split at its midpoint, and the second half is the mirror image of
the first. -/
def cutLink : Space D →ₗ[ℂ] Space D ⊗[ℂ] Space D :=
  (mirrorLink b hU (inversion D)).lTensor (Space D) ∘ₗ (splitLink D).toLinearMap

theorem cutLink_apply (f : Space D) :
    cutLink b hU f = (mirrorLink b hU (inversion D)).lTensor (Space D) (splitLink D f) := rfl

variable {b hU}

theorem lTensor_mirrorLink_map {A B B' : Module.End ℂ (Space D)}
    (hB : IsMirror hU (inversion D) B B') (t : Space D ⊗[ℂ] Space D) :
    (mirrorLink b hU (inversion D)).lTensor (Space D) (TensorProduct.map A B' t) =
      TensorProduct.map A (conjEnd b B)
        ((mirrorLink b hU (inversion D)).lTensor (Space D) t) := by
  induction t with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f f' =>
    rw [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.map_tmul, hB.mirrorLink]

/-- The link variable is a product of those of the two halves. -/
theorem cutLink_linkU (a c : n) (f : Space D) :
    cutLink b hU (linkU D a c f) =
      ∑ i, TensorProduct.map (linkU D a i) (conjEnd b (linkU D c i)) (cutLink b hU f) := by
  have h : splitLink D (linkU D a c f) =
      ∑ i, TensorProduct.map (linkU D a i) (linkU D i c) (splitLink D f) := by
    change splitLink D (coeff D a c * f) = _
    rw [map_mul, splitLink_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    generalize splitLink D f = t
    induction t with
    | add s t hs ht => rw [mul_add, map_add, hs, ht]
    | tmul f f' => exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
  rw [cutLink_apply, h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ lTensor_mirrorLink_map (isMirror_linkU_inversion i c) _

/-- The reversed link variable is a product of those of the two halves. -/
theorem cutLink_linkUrev (a c : n) (f : Space D) :
    cutLink b hU (linkUrev D c a f) =
      ∑ i, TensorProduct.map (linkUrev D i a) (conjEnd b (linkUrev D i c)) (cutLink b hU f) := by
  have h : splitLink D (linkUrev D c a f) =
      ∑ i, TensorProduct.map (linkUrev D i a) (linkUrev D c i) (splitLink D f) := by
    change splitLink D (coeffInv D c a * f) = _
    rw [map_mul, splitLink_coeffInv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    generalize splitLink D f = t
    induction t with
    | add s t hs ht => rw [mul_add, map_add, hs, ht]
    | tmul f f' => exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
  rw [cutLink_apply, h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ lTensor_mirrorLink_map (isMirror_linkUrev_inversion c i) _

theorem cutLink_leftHom (g : G) (f : Space D) :
    cutLink b hU (leftHom D g f) = TensorProduct.map (leftHom D g) 1 (cutLink b hU f) := by
  rw [cutLink_apply, splitLink_leftHom, cutLink_apply]
  generalize splitLink D f = t
  induction t with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f f' => rfl

theorem cutLink_rightHom (g : G) (f : Space D) :
    cutLink b hU (rightHom D g f) =
      TensorProduct.map 1 (conjEnd b (leftHom D g)) (cutLink b hU f) := by
  rw [cutLink_apply, splitLink_rightHom, cutLink_apply]
  exact lTensor_mirrorLink_map (isMirror_rightHom_inversion g) _

/-- The states of the link are invariant at the midpoint. -/
theorem cutLink_midpoint (h : G) (f : Space D) :
    TensorProduct.map (rightHom D h) (conjEnd b (rightHom D h)) (cutLink b hU f) =
      cutLink b hU f := by
  rw [cutLink_apply, ← lTensor_mirrorLink_map (isMirror_leftHom_inversion h)]
  exact congrArg _ (mem_range_splitLink.1 ⟨f, rfl⟩ h)

/-- **The states of the link are all states that are invariant at the midpoint.** -/
theorem exists_cutLink_eq {t : Space D ⊗[ℂ] Space D}
    (h : ∀ g, TensorProduct.map (rightHom D g) (conjEnd b (rightHom D g)) t = t) :
    ∃ f, cutLink b hU f = t := by
  -- the inverse of the mirror image
  let m := mirrorLink b hU (inversion D)
  have hc : ∀ f, conj hU (conj hU f) = f := fun f ↦ ext fun g ↦ by simp
  have hi : ∀ f, inversion D (conj hU f) = conj hU (inversion D f) := fun f ↦ ext fun g ↦ by simp
  let m' : Module.End ℂ (Space D) :=
    { toFun := fun f ↦ inversion D (conj hU (conjVec b f))
      map_add' := fun f f' ↦ by rw [map_add, conj_add, map_add]
      map_smul' := fun c f ↦ by rw [map_smulₛₗ, conj_smul, map_smul]; simp }
  have h1 : m * m' = 1 := LinearMap.ext fun f ↦ by
    change conjVec b (conj hU (inversion D (inversion D (conj hU (conjVec b f))))) = f
    rw [inversion_inversion, hc, conjVec_conjVec]
  have h2 : m' * m = 1 := LinearMap.ext fun f ↦ by
    change inversion D (conj hU (conjVec b (conjVec b (conj hU (inversion D f))))) = f
    rw [conjVec_conjVec, hc, inversion_inversion]
  have h3 : ∀ t, m.lTensor (Space D) (m'.lTensor (Space D) t) = t := fun t ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    change (m * m').lTensor (Space D) t = t
    rw [h1]
    exact LinearMap.congr_fun (LinearMap.lTensor_id _ _) t
  have h4 : ∀ t, m'.lTensor (Space D) (m.lTensor (Space D) t) = t := fun t ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    change (m' * m).lTensor (Space D) t = t
    rw [h2]
    exact LinearMap.congr_fun (LinearMap.lTensor_id _ _) t
  obtain ⟨f, hf⟩ := (mem_range_splitLink (t := m'.lTensor (Space D) t)).2 fun g ↦ by
    have h5 := lTensor_mirrorLink_map (b := b) (isMirror_leftHom_inversion (hU := hU) g)
      (A := rightHom D g) (m'.lTensor (Space D) t)
    change m.lTensor (Space D) (midpointHom D g (m'.lTensor (Space D) t)) = TensorProduct.map _ _
      (m.lTensor (Space D) (m'.lTensor (Space D) t)) at h5
    rw [h3, h] at h5
    rw [← h4 (midpointHom D g _), h5]
  exact ⟨f, by rw [cutLink_apply, hf]; exact h3 t⟩

/-! ### The electric energy -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

theorem cutLink_casimir_left (hT : IsColourBasis T) (f : Space D) :
    cutLink b hU (casimir T f) = TensorProduct.map (casimir T) 1 (cutLink b hU f) := by
  rw [cutLink_apply, (splitLink_casimir hT f).1, cutLink_apply]
  generalize splitLink D f = t
  induction t with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f f' => rfl

theorem cutLink_casimir_right (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (f : Space D) :
    cutLink b hU (casimir T f) =
      TensorProduct.map 1 (conjEnd b (casimir T)) (cutLink b hU f) := by
  rw [cutLink_apply, (splitLink_casimir hT f).2, cutLink_apply]
  exact lTensor_mirrorLink_map (isMirror_casimir_inversion hT hTh) _

/-- **A link and its two halves have the same energy.** -/
theorem repr_cutLink_eq_zero (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    {ev : κ → ℝ} (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {k k' l : κ}
    (h : ¬ (ev k = ev l ∧ ev k' = ev l)) :
    (b.tensorProduct b).repr (cutLink b hU (b l)) (k, k') = 0 := by
  have hd : ∀ A : Module.End ℂ (Space D), (∀ k, A (b k) = (ev k : ℂ) • b k) → ∀ t,
      (b.tensorProduct b).repr (TensorProduct.map A 1 t) (k, k') =
          ev k * (b.tensorProduct b).repr t (k, k') ∧
        (b.tensorProduct b).repr (TensorProduct.map 1 A t) (k, k') =
          ev k' * (b.tensorProduct b).repr t (k, k') := fun A hA t ↦ by
    classical
    have h1 : ∀ f k, b.repr (A f) k = ev k * b.repr f k := fun f k ↦ by
      have h2 : Finsupp.lapply k ∘ₗ b.repr.toLinearMap ∘ₗ A =
          (ev k : ℂ) • (Finsupp.lapply k ∘ₗ b.repr.toLinearMap) := b.ext fun j ↦ by
        change b.repr (A (b j)) k = (ev k : ℂ) * b.repr (b j) k
        rw [hA, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
        split_ifs with hj
        · rw [hj]
        · rw [mul_zero, mul_zero]
      exact LinearMap.congr_fun h2 f
    induction t with
    | add s t hs ht =>
      simp only [map_add, Finsupp.add_apply, hs.1, hs.2, ht.1, ht.2, mul_add, and_self]
    | tmul f f' =>
      simp only [TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply, h1,
        one_apply_eq_self, smul_eq_mul]
      constructor <;> ring
  have h1 := cutLink_casimir_left (b := b) (hU := hU) hT (b l)
  have h2 := cutLink_casimir_right (b := b) (hU := hU) hT hTh (b l)
  have hA : ∀ k, conjEnd b (casimir T) (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [conjEnd_apply, conjVec_basis, hev, map_smulₛₗ, conjVec_basis]
    simp
  rw [hev, map_smul] at h1 h2
  have h3 := DFunLike.congr_fun (congrArg (b.tensorProduct b).repr h1) (k, k')
  have h4 := DFunLike.congr_fun (congrArg (b.tensorProduct b).repr h2) (k, k')
  rw [(hd _ hev _).1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h3
  rw [(hd _ hA _).2, map_smul, Finsupp.smul_apply, smul_eq_mul] at h4
  by_contra h0
  exact h ⟨Complex.ofReal_injective (mul_right_cancel₀ h0 h3.symm),
    Complex.ofReal_injective (mul_right_cancel₀ h0 h4.symm)⟩

/-! ### The matrix of the splitting -/

variable (b hU) in
/-- **The splitting of a cut link** as a matrix, on the states with an electric energy of at most
`r`. -/
def cutMatrix (ev : κ → ℝ) (r : ℝ) :
    Matrix ({k // ev k ≤ r} × {k // ev k ≤ r}) {k // ev k ≤ r} ℂ :=
  Matrix.of fun q l ↦ (b.tensorProduct b).repr (cutLink b hU (b l)) (q.1, q.2)

variable {ev : κ → ℝ} {r : ℝ} [Fintype {k // ev k ≤ r}]

theorem repr_cutLink (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (f : Space D)
    (q : {k // ev k ≤ r} × {k // ev k ≤ r}) :
    (b.tensorProduct b).repr (cutLink b hU f) (q.1, q.2) =
      ∑ j, cutMatrix b hU ev r q j * b.repr f j := by
  classical
  have h : Finsupp.lapply ((q.1 : κ), (q.2 : κ)) ∘ₗ (b.tensorProduct b).repr.toLinearMap ∘ₗ
      cutLink b hU = ∑ j : {k // ev k ≤ r}, cutMatrix b hU ev r q j •
        (Finsupp.lapply (j : κ) ∘ₗ b.repr.toLinearMap) := b.ext fun l ↦ by
    rw [LinearMap.sum_apply]
    change (b.tensorProduct b).repr (cutLink b hU (b l)) (q.1, q.2) =
      ∑ j : {k // ev k ≤ r}, cutMatrix b hU ev r q j * b.repr (b l) j
    simp only [b.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hl : ev l ≤ r
    · rw [Finset.sum_eq_single (⟨l, hl⟩ : {k // ev k ≤ r})
        (fun k _ hk ↦ ite_eq_right fun h1 ↦ hk (Subtype.ext h1))
        (fun h1 ↦ absurd (Finset.mem_univ _) h1), ite_eq_left rfl]
      rfl
    · rw [repr_cutLink_eq_zero hT hTh hev fun h1 ↦ hl (h1.1 ▸ q.1.property)]
      refine (Finset.sum_eq_zero fun k _ ↦ ite_eq_right ?_).symm
      rintro rfl
      exact hl k.property
  have h1 := LinearMap.congr_fun h f
  rw [LinearMap.sum_apply] at h1
  exact h1

omit [Fintype {k // ev k ≤ r}] in
theorem repr_cutLink_basis_eq_zero (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (l : {k // ev k ≤ r}) (k k' : κ)
    (h : ¬ (ev k ≤ r ∧ ev k' ≤ r)) :
    (b.tensorProduct b).repr (cutLink b hU (b l)) (k, k') = 0 :=
  repr_cutLink_eq_zero hT hTh hev fun h1 ↦ h ⟨h1.1 ▸ l.property, h1.2 ▸ l.property⟩

/-- **Operators of the link and of its halves**, restricted to the cutoff. The restriction is
exact. -/
theorem sum_mul_cutMatrix (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {ν : Type*} [Fintype ν]
    {A B : ν → Module.End ℂ (Space D)} {Z : Module.End ℂ (Space D)}
    (h : ∀ f, cutLink b hU (Z f) = ∑ i, TensorProduct.map (A i) (B i) (cutLink b hU f)) :
    (∑ i, boxMatrix b (ev · ≤ r) (A i) ⊗ₖ boxMatrix b (ev · ≤ r) (B i)) * cutMatrix b hU ev r =
      cutMatrix b hU ev r * boxMatrix b (ev · ≤ r) Z := by
  ext q l
  have h1 := repr_cutLink (hU := hU) hT hTh hev (Z (b l)) q
  have h2 := map_sum (Finsupp.lapply ((q.1 : κ), (q.2 : κ)) ∘ₗ
    (b.tensorProduct b).repr.toLinearMap)
    (fun i ↦ TensorProduct.map (A i) (B i) (cutLink b hU (b l))) Finset.univ
  rw [h] at h1
  rw [Matrix.sum_mul, Matrix.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (h2.symm.trans h1)
  exact (repr_map_of_repr_eq_zero (repr_cutLink_basis_eq_zero hT hTh hev l) (A i) (B i) q).symm

/-- **The restricted link variables are split.** -/
theorem isSplitBy_linkU (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) :
    IsSplitBy (cutMatrix b hU ev r) (fun a c ↦ boxMatrix b (ev · ≤ r) (linkU D a c))
      fun a i ↦ boxMatrix b (ev · ≤ r) (linkU D a i) := fun a c ↦ by
  simp only [← boxMatrix_conjEnd]
  exact sum_mul_cutMatrix hT hTh hev (cutLink_linkU a c)

/-- **The restricted reversed link variables are split.** -/
theorem isSplitBy_linkUrev (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) :
    IsSplitBy (cutMatrix b hU ev r) (fun a c ↦ boxMatrix b (ev · ≤ r) (linkUrev D c a))
      fun a i ↦ boxMatrix b (ev · ≤ r) (linkUrev D i a) := fun a c ↦ by
  simp only [← boxMatrix_conjEnd]
  exact sum_mul_cutMatrix hT hTh hev (cutLink_linkUrev a c)

variable [DecidableEq κ]

theorem left_mul_cutMatrix (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {A Z : Module.End ℂ (Space D)}
    (h : ∀ f, cutLink b hU (Z f) = TensorProduct.map A 1 (cutLink b hU f)) :
    (boxMatrix b (ev · ≤ r) A ⊗ₖ (1 : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ)) *
      cutMatrix b hU ev r = cutMatrix b hU ev r * boxMatrix b (ev · ≤ r) Z := by
  have h1 := sum_mul_cutMatrix (r := r) hT hTh hev (ν := Unit) (A := fun _ ↦ A) (B := fun _ ↦ 1)
    (Z := Z) (hU := hU) fun f ↦ by rw [h]; simp
  simpa [boxMatrix_one] using h1

theorem right_mul_cutMatrix (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {A Z : Module.End ℂ (Space D)}
    (h : ∀ f, cutLink b hU (Z f) = TensorProduct.map 1 (conjEnd b A) (cutLink b hU f)) :
    ((1 : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ) ⊗ₖ conjMatrix (boxMatrix b (ev · ≤ r) A)) *
      cutMatrix b hU ev r = cutMatrix b hU ev r * boxMatrix b (ev · ≤ r) Z := by
  have h1 := sum_mul_cutMatrix (r := r) hT hTh hev (ν := Unit) (A := fun _ ↦ 1)
    (B := fun _ ↦ conjEnd b A) (Z := Z) (hU := hU) fun f ↦ by rw [h]; simp
  simpa [boxMatrix_one, boxMatrix_conjEnd] using h1

/-- **The electric energy acts on the first half.** -/
theorem casimir_cutMatrix_left (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) :
    (boxMatrix b (ev · ≤ r) (casimir T) ⊗ₖ (1 : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ)) *
      cutMatrix b hU ev r = cutMatrix b hU ev r * boxMatrix b (ev · ≤ r) (casimir T) :=
  left_mul_cutMatrix hT hTh hev (cutLink_casimir_left hT)

/-- **The electric energy acts on the second half.** -/
theorem casimir_cutMatrix_right (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) :
    ((1 : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ) ⊗ₖ
      conjMatrix (boxMatrix b (ev · ≤ r) (casimir T))) *
      cutMatrix b hU ev r = cutMatrix b hU ev r * boxMatrix b (ev · ≤ r) (casimir T) :=
  right_mul_cutMatrix hT hTh hev (cutLink_casimir_right hT hTh)

/-- The gauge transformations at the source act on the first half. -/
theorem leftHom_cutMatrix (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (g : G) :
    (boxMatrix b (ev · ≤ r) (leftHom D g) ⊗ₖ (1 : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ)) *
      cutMatrix b hU ev r = cutMatrix b hU ev r * boxMatrix b (ev · ≤ r) (leftHom D g) :=
  left_mul_cutMatrix hT hTh hev (cutLink_leftHom g)

/-- The gauge transformations at the target act on the second half, as the mirror images of those
at the source. -/
theorem rightHom_cutMatrix (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (g : G) :
    ((1 : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ) ⊗ₖ
      conjMatrix (boxMatrix b (ev · ≤ r) (leftHom D g))) *
      cutMatrix b hU ev r = cutMatrix b hU ev r * boxMatrix b (ev · ≤ r) (rightHom D g) :=
  right_mul_cutMatrix hT hTh hev (cutLink_rightHom g)

end CutLink

/-! ### The isometry and its range -/

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {κ : Type*} [DecidableEq κ] {b : Module.Basis κ ℂ (Space D)} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : ι → lieAlgebra D} {ev : κ → ℝ} {r : ℝ} [Fintype {k // ev k ≤ r}]

omit [DecidableEq κ] in
theorem basisInner_cutLink (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (f f' : Space D) :
    basisInner (b.tensorProduct b) (cutLink b hU f) (cutLink b hU f') = basisInner b f f' := by
  have h : ∀ s t : Space D ⊗[ℂ] Space D,
      basisInner (b.tensorProduct b) ((mirrorLink b hU (inversion D)).lTensor (Space D) s)
        ((mirrorLink b hU (inversion D)).lTensor (Space D) t) =
          basisInner (b.tensorProduct b) s t := fun s t ↦ by
    induction s with
    | add s s' hs hs' => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        hs, hs']
    | tmul f f' =>
      induction t with
      | add t t' ht ht' => rw [map_add, map_add, map_add, ht, ht']
      | tmul h h' =>
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, basisInner_tensorProduct_tmul,
          basisInner_tensorProduct_tmul, basisInner_mirrorLink_inversion hb]
  rw [cutLink_apply, cutLink_apply, h, basisInner_splitLink hb]

include hD in
/-- **The splitting of a cut link is an isometry** on the states below the cutoff. -/
theorem cutMatrix_conjTranspose_mul_self (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') :
    (cutMatrix b hU ev r)ᴴ * cutMatrix b hU ev r = 1 := by
  ext l l'
  have h1 := basisInner_cutLink hb (b l) (b l')
  conv_lhs at h1 =>
    rw [tensor_eq_sum_of_repr_eq_zero (repr_cutLink_basis_eq_zero (hU := hU) hT hTh hev l)]
  rw [map_sum, LinearMap.sum_apply] at h1
  rw [Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ ?_) (h1.trans ?_)
  · rw [map_smulₛₗ, LinearMap.smul_apply, ← Module.Basis.tensorProduct_apply,
      basisInner_basis_left]
    rfl
  · rw [basisInner_basis_left, b.repr_self, Finsupp.single_apply, Matrix.one_apply]
    simp [Subtype.ext_iff, eq_comm]

omit [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [μ.IsMulRightInvariant]
  [DecidableEq κ] [DecidableEq ι] [Fintype {k // ev k ≤ r}] in
/-- An operator that commutes with the electric energy preserves the levels. -/
theorem repr_eq_zero_of_commute (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    {A : Module.End ℂ (Space D)} (hA : Commute (casimir T) A) {k l : κ} (h : ev k ≠ ev l) :
    b.repr (A (b l)) k = 0 := by
  classical
  have h1 : ∀ f k, b.repr (casimir T f) k = ev k * b.repr f k := fun f k ↦ by
    have h2 : Finsupp.lapply k ∘ₗ b.repr.toLinearMap ∘ₗ casimir T =
        (ev k : ℂ) • (Finsupp.lapply k ∘ₗ b.repr.toLinearMap) := b.ext fun j ↦ by
      change b.repr (casimir T (b j)) k = (ev k : ℂ) * b.repr (b j) k
      rw [hev, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
      split_ifs with hj
      · rw [hj]
      · rw [mul_zero, mul_zero]
    exact LinearMap.congr_fun h2 f
  have h3 := h1 (A (b l)) k
  rw [← mul_apply_eq_comp, hA.eq, mul_apply_eq_comp, hev, map_smul, map_smul, Finsupp.smul_apply,
    smul_eq_mul] at h3
  by_contra h0
  exact h (Complex.ofReal_injective (mul_right_cancel₀ h0 h3)).symm

omit [DecidableEq κ] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [DecidableEq ι] in
/-- The restrictions of the right translations are multiplicative. -/
theorem boxMatrix_rightHom_mul (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (g h : G) :
    boxMatrix b (ev · ≤ r) (rightHom D g) * boxMatrix b (ev · ≤ r) (rightHom D h) =
      boxMatrix b (ev · ≤ r) (rightHom D (g * h)) := by
  ext k l
  have h1 := eq_sum_of_repr_eq_zero (b := b) (p := (ev · ≤ r)) (x := rightHom D h (b l))
    fun k hk ↦ repr_eq_zero_of_commute hev (commute_casimir_rightHom T h) fun h1 ↦
      hk (h1 ▸ l.property)
  rw [boxMatrix_apply, map_mul, mul_apply_eq_comp, h1, map_sum]
  have h2 := map_sum (Finsupp.lapply (k : κ) ∘ₗ b.repr.toLinearMap)
    (fun j : {k // ev k ≤ r} ↦ rightHom D g (b.repr (rightHom D h (b l)) j • b j)) Finset.univ
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h2.symm
  change _ = b.repr (rightHom D g (b.repr (rightHom D h (b l)) j • b j)) k
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

omit [DecidableEq κ] [Fintype {k // ev k ≤ r}] [μ.IsMulLeftInvariant] in
include hD in
theorem boxMatrix_rightHom_conjTranspose
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (g : G) :
    (boxMatrix b (ev · ≤ r) (rightHom D g))ᴴ = boxMatrix b (ev · ≤ r) (rightHom D g⁻¹) := by
  ext k l
  rw [conjTranspose_apply, boxMatrix_apply, boxMatrix_apply, ← basisInner_basis_right,
    ← basisInner_basis_left, ← hb, ← hb, ← haarInner_rightHom μ hD hU g (b k), ← mul_apply_eq_comp,
    ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

omit [DecidableEq κ] in
include hD in
/-- **The projection onto the states of the link** in the states of its halves is a sum of products
of matrices with their mirror images. -/
theorem exists_cutMatrix_mul_conjTranspose (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') :
    ∃ (F : Finset κ) (Q : F → Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ),
      cutMatrix b hU ev r * (cutMatrix b hU ev r)ᴴ = ∑ i, Q i ⊗ₖ conjMatrix (Q i) := by
  classical
  set w := cutMatrix b hU ev r with hw
  set ρ := fun g ↦ boxMatrix b (ev · ≤ r) (rightHom D g) with hρ
  -- the matrix elements of the right translations are representative functions
  have hR : ∃ R : {k // ev k ≤ r} → {k // ev k ≤ r} → Space D,
      ∀ g k l, ρ g k l = (R k l).val g := by
    have h1 : ∀ k l : {k // ev k ≤ r}, ∃ f : Space D, ∀ g, ρ g k l = f.val g := fun k l ↦ by
      obtain ⟨ι', _, u, v, huv⟩ := exists_apply_mul_eq (b l)
      refine ⟨∑ i, b.repr (u i) k • v i, fun g ↦ ?_⟩
      have h2 : rightHom D g (b l) = ∑ i, (v i).val g • u i := ext fun x ↦ by
        rw [sum_smul_apply, rightHom_apply, rightTranslate_apply, huv]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have h3 := map_sum (Finsupp.lapply (k : κ) ∘ₗ b.repr.toLinearMap)
        (fun i ↦ (v i).val g • u i) Finset.univ
      rw [← h2] at h3
      rw [sum_smul_apply]
      refine h3.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      change b.repr ((v i).val g • u i) k = _
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    choose R hR using h1
    exact ⟨R, fun g k l ↦ hR k l g⟩
  obtain ⟨R, hR⟩ := hR
  let X : {k // ev k ≤ r} × {k // ev k ≤ r} → {k // ev k ≤ r} × {k // ev k ≤ r} → Space D :=
    fun q q' ↦ conj hU (R q.2 q'.2) * R q.1 q'.1
  have hX : ∀ g q q', (X q q').val g = (ρ g ⊗ₖ conjMatrix (ρ g)) q q' := fun g q q' ↦ by
    rw [kroneckerMap_apply, conjMatrix_apply, hR, hR, mul_apply, conj_apply, mul_comm]
  -- the average over the transformations at the midpoint
  let F : Finset κ := Finset.univ.biUnion fun x : {k // ev k ≤ r} × {k // ev k ≤ r} ↦
    (b.repr (R x.1 x.2)).support
  let Q : F → Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ := fun i ↦
    Matrix.of fun k l ↦ b.repr (R k l) i
  have hP : ∀ q q', (∑ i, Q i ⊗ₖ conjMatrix (Q i)) q q' = integral μ hD (X q q') := fun q q' ↦ by
    have h1 : integral μ hD (X q q') = basisInner b (R q.2 q'.2) (R q.1 q'.1) := by
      rw [← hb]; rfl
    rw [h1, basisInner_eq_sum b (s := F) (Finset.subset_biUnion_of_mem
      (fun x : {k // ev k ≤ r} × {k // ev k ≤ r} ↦ (b.repr (R x.1 x.2)).support)
      (Finset.mem_univ (q.2, q'.2))), Matrix.sum_apply, ← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨F, Q, ?_⟩
  set P := ∑ i, Q i ⊗ₖ conjMatrix (Q i) with hPdef
  -- the states of the link are invariant
  have h1 : ∀ g, (ρ g ⊗ₖ conjMatrix (ρ g)) * w = w := fun g ↦ by
    have h2 := sum_mul_cutMatrix (hU := hU) (r := r) hT hTh hev (ν := Unit)
      (A := fun _ ↦ rightHom D g) (B := fun _ ↦ conjEnd b (rightHom D g)) (Z := 1) fun f ↦ by
        rw [one_apply_eq_self, Fintype.sum_unique, cutLink_midpoint]
    simpa [boxMatrix_one, boxMatrix_conjEnd] using h2
  have h2 : ∀ g, wᴴ * (ρ g ⊗ₖ conjMatrix (ρ g)) = wᴴ := fun g ↦ by
    have h3 := congrArg conjTranspose (h1 g⁻¹)
    have h4 : (ρ g⁻¹)ᴴ = ρ g := by
      rw [hρ, boxMatrix_rightHom_conjTranspose hb, inv_inv]
    have h5 : (conjMatrix (ρ g⁻¹))ᴴ = conjMatrix (ρ g) := by
      rw [← h4]; rfl
    rwa [conjTranspose_mul, conjTranspose_kronecker, h4, h5] at h3
  have h3 : wᴴ * P = wᴴ := by
    ext l q'
    have h4 : ∑ q, star (w q l) • X q q' = algebraMap ℂ (Space D) (star (w q' l)) :=
      ext fun g ↦ by
        rw [sum_smul_apply]
        have h5 := congrFun (congrFun (h2 g) l) q'
        rw [Matrix.mul_apply] at h5
        simp only [hX]
        exact h5
    have h5 := congrArg (integral μ hD) h4
    have h6 : integral μ hD (algebraMap ℂ (Space D) (star (w q' l))) = star (w q' l) := by
      rw [integral_apply]
      change ∫ _, star (w q' l) ∂μ = _
      simp
    rw [h6, map_sum] at h5
    rw [Matrix.mul_apply, conjTranspose_apply, ← h5]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, hP, smul_eq_mul, conjTranspose_apply]
  -- the average is invariant
  have h4 : ∀ g, (ρ g ⊗ₖ conjMatrix (ρ g)) * P = P := fun g ↦ by
    ext q q'
    have h5 : ∑ q₁, (ρ g ⊗ₖ conjMatrix (ρ g)) q q₁ • X q₁ q' = leftHom D g⁻¹ (X q q') :=
      ext fun h ↦ by
        rw [sum_smul_apply, leftHom_apply, leftTranslate_apply, inv_inv]
        simp only [hX]
        rw [← Matrix.mul_apply, ← mul_kronecker_mul, ← conjMatrix_mul]
        simp only [hρ, boxMatrix_rightHom_mul hev]
    have h6 := congrArg (integral μ hD) h5
    rw [integral_leftHom, map_sum] at h6
    rw [Matrix.mul_apply, hP q q', ← h6]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [map_smul, hP, smul_eq_mul]
  -- so its columns are states of the link
  have h5 : ∃ Y, P = w * Y := by
    have h6 : ∀ q', ∃ y : {k // ev k ≤ r} → ℂ, ∀ q, P q q' = ∑ j, w q j * y j := fun q' ↦ by
      let t : Space D ⊗[ℂ] Space D := ∑ q : {k // ev k ≤ r} × {k // ev k ≤ r},
        P q q' • (b q.1 ⊗ₜ[ℂ] b q.2)
      have ht : ∀ q : {k // ev k ≤ r} × {k // ev k ≤ r},
          (b.tensorProduct b).repr t (q.1, q.2) = P q q' := fun q ↦ by
        have h7 := repr_map_sum_tmul (b := b) (p := (ev · ≤ r)) (fun q ↦ P q q') 1 1 q.1 q.2
        rw [TensorProduct.map_one, one_apply_eq_self] at h7
        rw [h7, Finset.sum_eq_single q]
        · simp
        · intro q₁ _ hq
          simp only [one_apply_eq_self, b.repr_self, Finsupp.single_apply]
          by_cases h8 : (q₁.1 : κ) = q.1
          · have h9 : (q₁.2 : κ) ≠ q.2 := fun h9 ↦ hq (Prod.ext (Subtype.ext h8) (Subtype.ext h9))
            simp [Ne.symm h9]
          · simp [Ne.symm h8]
        · exact fun h8 ↦ absurd (Finset.mem_univ _) h8
      have hm : ∀ A B : Module.End ℂ (Space D), (∀ k l, ev k ≠ ev l → b.repr (A (b l)) k = 0) →
          (∀ k l, ev k ≠ ev l → b.repr (B (b l)) k = 0) → ∀ k k', ¬ (ev k ≤ r ∧ ev k' ≤ r) →
          (b.tensorProduct b).repr (TensorProduct.map A B t) (k, k') = 0 := by
        intro A B hA hB k k' h
        rw [repr_map_sum_tmul]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases hk : ev k ≤ r
        · rw [hB k' q.2 fun h7 ↦ h ⟨hk, h7 ▸ q.2.property⟩, mul_zero, mul_zero]
        · rw [hA k q.1 fun h7 ↦ hk (h7 ▸ q.1.property), zero_mul, mul_zero]
      have ht0 : ∀ k k', ¬ (ev k ≤ r ∧ ev k' ≤ r) →
          (b.tensorProduct b).repr t (k, k') = 0 := fun k k' h ↦ by
        have h7 : ∀ k l, ev k ≠ ev l → b.repr ((1 : Module.End ℂ (Space D)) (b l)) k = 0 :=
          fun k l hkl ↦ by
            rw [one_apply_eq_self, b.repr_self, Finsupp.single_apply, ite_eq_right]
            rintro rfl
            exact hkl rfl
        have h8 := hm 1 1 h7 h7 k k' h
        rwa [TensorProduct.map_one, one_apply_eq_self] at h8
      obtain ⟨f, hf⟩ := exists_cutLink_eq (b := b) (hU := hU) (t := t) fun g ↦ by
        refine (b.tensorProduct b).repr.injective (Finsupp.ext fun ⟨k, k'⟩ ↦ ?_)
        by_cases hk : ev k ≤ r ∧ ev k' ≤ r
        · have h7 := repr_map_of_repr_eq_zero ht0 (rightHom D g) (conjEnd b (rightHom D g))
            (⟨k, hk.1⟩, ⟨k', hk.2⟩)
          refine h7.trans ?_
          have h8 := congrFun (congrFun (h4 g) (⟨k, hk.1⟩, ⟨k', hk.2⟩)) q'
          rw [Matrix.mul_apply] at h8
          rw [ht (⟨k, hk.1⟩, ⟨k', hk.2⟩), ← h8]
          exact Finset.sum_congr rfl fun q _ ↦ by rw [ht, boxMatrix_conjEnd]
        · rw [ht0 k k' hk]
          have h7 : ∀ k l, ev k ≠ ev l → b.repr (rightHom D g (b l)) k = 0 := fun k l hkl ↦
            repr_eq_zero_of_commute hev (commute_casimir_rightHom T g) hkl
          refine hm _ _ h7 (fun k l hkl ↦ ?_) k k' hk
          rw [repr_conjEnd, h7 k l hkl, star_zero]
      refine ⟨fun j ↦ b.repr f j, fun q ↦ ?_⟩
      rw [← ht, ← hf, repr_cutLink hT hTh hev]
    choose y hy using h6
    exact ⟨Matrix.of fun j q' ↦ y q' j, Matrix.ext fun q q' ↦ hy q' q⟩
  obtain ⟨Y, hY⟩ := h5
  have h6 : wᴴ * w = 1 := cutMatrix_conjTranspose_mul_self hT hTh hev hb
  calc w * wᴴ = w * (wᴴ * P) := by rw [h3]
    _ = P := by rw [hY, ← Matrix.mul_assoc wᴴ, h6, Matrix.one_mul]

end Haar

end RepFunctions

end LGT

end
