/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SymmetrySectors
import LGTLean.Net.ThermalEntropy

/-!
# States of two parts as operators from one part to the other

A vector `Φ` of `ℓ²(Y × X)` is the kernel of an operator from `ℓ²(Y)` to `ℓ²(X)`,
`v ↦ ∑_y v(y) Φ(y, ·)`. Here it is an operator `C_Φ` of the one space `ℓ²(X ⊕ Y)`
(`LGT.kernelOp`), which vanishes on `ℓ²(X)`. For a product `Φ = b̄ ⊗ a` it is `|a⟩⟨b|`. If unitary
operators `U` and `V` act on the two parts, `(V ⊗ U) Φ = Φ` holds if and only if `C_Φ` commutes
with `U ⊕ V̄`. So **the sectors of the two parts match**: they are the sectors of one symmetry on
`ℓ²(X ⊕ Y)`, and `C_Φ` is of the form `⨁_k 1 ⊗ S_k`.

For the mixed state `∑_κ p_κ |ψ_κ⟩⟨ψ_κ|` with operators `C_κ` the marginals on the two parts are,
up to a complex conjugation on `Y`, the operators `∑_κ p_κ C_κ C_κ†` and `∑_κ p_κ C_κ† C_κ`, the
density operators of the families `LGT.rangeFamily` of `C` and of `C†`. If all `C_κ` commute with
the symmetry, so do these operators (`LGT.commute_densityOperator_rangeFamily`), and **every sector
has the same weight in both** (`LGT.sectorWeight_rangeFamily_adjoint`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

/-! ### The operator of a kernel -/

section Kernel

variable {X Y Z : Type*} (e : Z ≃ Y × X)

/-- The functions on the first part. -/
abbrev inlL2 : ℓ²(X, ℂ) →ₗᵢ[ℂ] ℓ²(X ⊕ Y, ℂ) := embedL2 Function.Embedding.inl

/-- The functions on the second part. -/
abbrev inrL2 : ℓ²(Y, ℂ) →ₗᵢ[ℂ] ℓ²(X ⊕ Y, ℂ) := embedL2 Function.Embedding.inr

/-- The restriction to the first part. -/
def fstL2 : ℓ²(X ⊕ Y, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  ContinuousLinearMap.adjoint (inlL2 (X := X) (Y := Y)).toContinuousLinearMap

/-- The restriction to the second part. -/
def sndL2 : ℓ²(X ⊕ Y, ℂ) →L[ℂ] ℓ²(Y, ℂ) :=
  ContinuousLinearMap.adjoint (inrL2 (X := X) (Y := Y)).toContinuousLinearMap

@[simp]
theorem fstL2_apply (f : ℓ²(X ⊕ Y, ℂ)) (x : X) : fstL2 f x = f (.inl x) :=
  inner_embedL2_ketL2 _ x f

@[simp]
theorem sndL2_apply (f : ℓ²(X ⊕ Y, ℂ)) (y : Y) : sndL2 f y = f (.inr y) :=
  inner_embedL2_ketL2 _ y f

@[simp]
theorem inlL2_apply_inl (f : ℓ²(X, ℂ)) (x : X) : inlL2 (Y := Y) f (.inl x) = f x :=
  embedL2_apply_map _ f x

@[simp]
theorem inlL2_apply_inr (f : ℓ²(X, ℂ)) (y : Y) : inlL2 (Y := Y) f (.inr y) = 0 :=
  embedL2_apply_of_notMem _ f fun _ ↦ Sum.inl_ne_inr

@[simp]
theorem inrL2_apply_inr (f : ℓ²(Y, ℂ)) (y : Y) : inrL2 (X := X) f (.inr y) = f y :=
  embedL2_apply_map _ f y

@[simp]
theorem inrL2_apply_inl (f : ℓ²(Y, ℂ)) (x : X) : inrL2 (X := X) f (.inl x) = 0 :=
  embedL2_apply_of_notMem _ f fun _ ↦ Sum.inr_ne_inl

/-- The operator from `ℓ²(Y)` to `ℓ²(X)` with the kernel `Φ`. -/
def kernelMap (Φ : ℓ²(Z, ℂ)) : ℓ²(Y, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun x ↦ ⟪star (sliceL2 (e.trans (Equiv.prodComm Y X)) x Φ), v⟫_ℂ,
        memℓp_two_of_summable (by
          refine ((hasSum_norm_sliceL2_sq (e.trans (Equiv.prodComm Y X)) Φ).summable.mul_right
            (‖v‖ ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun x ↦ ?_
          rw [← mul_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans_eq ?_) 2
          rw [norm_star])⟩
      map_add' := fun v w ↦ by
        ext x
        exact inner_add_right (𝕜 := ℂ) (star (sliceL2 (e.trans (Equiv.prodComm Y X)) x Φ)) v w
      map_smul' := fun c v ↦ by
        ext x
        exact inner_smul_right (star (sliceL2 (e.trans (Equiv.prodComm Y X)) x Φ)) v c } ‖Φ‖ fun v ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    have h1 := (hasSum_norm_sliceL2_sq (e.trans (Equiv.prodComm Y X)) Φ).mul_right (‖v‖ ^ 2)
    refine hasSum_le (fun x ↦ ?_) (LGT.FluxTail.hasSum_norm_sq _) h1
    rw [← mul_pow]
    change ‖⟪star (sliceL2 (e.trans (Equiv.prodComm Y X)) x Φ), v⟫_ℂ‖ ^ 2 ≤ _
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans_eq ?_) 2
    rw [norm_star]

theorem kernelMap_apply (Φ : ℓ²(Z, ℂ)) (v : ℓ²(Y, ℂ)) (x : X) :
    kernelMap e Φ v x = ⟪star (sliceL2 (e.trans (Equiv.prodComm Y X)) x Φ), v⟫_ℂ := rfl

/-- **The operator of `ℓ²(X ⊕ Y)` with the kernel `Φ`**, from the second part to the first. -/
def kernelOp (Φ : ℓ²(Z, ℂ)) : ℓ²(X ⊕ Y, ℂ) →L[ℂ] ℓ²(X ⊕ Y, ℂ) :=
  inlL2.toContinuousLinearMap ∘L kernelMap e Φ ∘L sndL2

theorem kernelOp_apply_inl (Φ : ℓ²(Z, ℂ)) (f : ℓ²(X ⊕ Y, ℂ)) (x : X) : kernelOp e Φ f (.inl x) =
    ⟪star (sliceL2 (e.trans (Equiv.prodComm Y X)) x Φ), sndL2 f⟫_ℂ :=
  inlL2_apply_inl _ x

theorem kernelOp_apply_inr (Φ : ℓ²(Z, ℂ)) (f : ℓ²(X ⊕ Y, ℂ)) (y : Y) :
    kernelOp e Φ f (.inr y) = 0 := inlL2_apply_inr _ y

theorem sndL2_ketL2_inr (y : Y) : sndL2 (X := X) (ketL2 (.inr y)) = ketL2 y := by
  classical
  ext y'
  rw [sndL2_apply, ketL2_apply, ketL2_apply]
  simp

theorem sndL2_ketL2_inl (x : X) : sndL2 (Y := Y) (ketL2 (.inl x)) = 0 := by
  classical
  ext y'
  rw [sndL2_apply, ketL2_apply]
  simp

/-- The matrix elements of `C_Φ`. -/
theorem kernelOp_ketL2 (Φ : ℓ²(Z, ℂ)) (y : Y) :
    kernelOp e Φ (ketL2 (.inr y)) = inlL2 (sliceL2 e y Φ) := by
  ext (x | y')
  · rw [kernelOp_apply_inl, sndL2_ketL2_inr, inlL2_apply_inl, ← inner_conj_symm, inner_ketL2,
      sliceL2_apply]
    change star (star (sliceL2 _ x Φ y)) = _
    rw [star_star, sliceL2_apply]
    simp
  · rw [kernelOp_apply_inr, inlL2_apply_inr]

theorem kernelOp_ketL2_inl (Φ : ℓ²(Z, ℂ)) (x : X) : kernelOp e Φ (ketL2 (.inl x)) = 0 := by
  rw [kernelOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sndL2_ketL2_inl,
    map_zero, map_zero]

/-- The matrix elements of `C_Φ†`. -/
theorem adjoint_kernelOp_ketL2 (Φ : ℓ²(Z, ℂ)) (x : X) :
    ContinuousLinearMap.adjoint (kernelOp e Φ) (ketL2 (.inl x)) =
      inrL2 (star (sliceL2 (e.trans (Equiv.prodComm Y X)) x Φ)) := by
  ext (x' | y)
  · rw [← inner_ketL2, ContinuousLinearMap.adjoint_inner_right, kernelOp_ketL2_inl,
      inner_zero_left, inrL2_apply_inl]
  · rw [← inner_ketL2, ContinuousLinearMap.adjoint_inner_right, kernelOp_ketL2, inrL2_apply_inr,
      ← inner_conj_symm, inner_ketL2, inlL2_apply_inl, sliceL2_apply]
    change _ = star (sliceL2 _ x Φ y)
    rw [sliceL2_apply]
    simp

theorem adjoint_kernelOp_ketL2_inr (Φ : ℓ²(Z, ℂ)) (y : Y) :
    ContinuousLinearMap.adjoint (kernelOp e Φ) (ketL2 (.inr y)) = 0 := by
  ext z
  rw [← inner_ketL2, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_ketL2]
  rw [kernelOp_apply_inr, map_zero]
  rfl

theorem kernelOp_add (Φ Φ' : ℓ²(Z, ℂ)) : kernelOp e (Φ + Φ') = kernelOp e Φ + kernelOp e Φ' := by
  refine ext_ketL2 fun z ↦ ?_
  rcases z with x | y
  · rw [add_apply, kernelOp_ketL2_inl, kernelOp_ketL2_inl, kernelOp_ketL2_inl, add_zero]
  · rw [add_apply, kernelOp_ketL2, kernelOp_ketL2, kernelOp_ketL2, map_add, map_add]

theorem kernelOp_smul (c : ℂ) (Φ : ℓ²(Z, ℂ)) : kernelOp e (c • Φ) = c • kernelOp e Φ := by
  refine ext_ketL2 fun z ↦ ?_
  rcases z with x | y
  · rw [smul_apply, kernelOp_ketL2_inl, kernelOp_ketL2_inl, smul_zero]
  · rw [smul_apply, kernelOp_ketL2, kernelOp_ketL2, map_smul, map_smul]

theorem kernelOp_sum {ι : Type*} (s : Finset ι) (Φ : ι → ℓ²(Z, ℂ)) :
    kernelOp e (∑ i ∈ s, Φ i) = ∑ i ∈ s, kernelOp e (Φ i) :=
  map_sum (⟨⟨kernelOp e, by
    refine ext_ketL2 fun z ↦ ?_
    rcases z with x | y
    · rw [kernelOp_ketL2_inl]; rfl
    · rw [kernelOp_ketL2, map_zero, map_zero]; rfl⟩, kernelOp_add e⟩ : ℓ²(Z, ℂ) →+ _) Φ s

/-- **The operator of a product** `b̄ ⊗ a` is `|a⟩⟨b|`. -/
theorem kernelOp_tensorL2 (b : ℓ²(Y, ℂ)) (a : ℓ²(X, ℂ)) (f : ℓ²(X ⊕ Y, ℂ)) :
    kernelOp e (tensorL2 e (star b) a) f = ⟪inrL2 b, f⟫_ℂ • inlL2 a := by
  have h1 : ⟪inrL2 b, f⟫_ℂ = ⟪b, sndL2 f⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right (inrL2 (X := X)).toContinuousLinearMap b f).symm
  ext (x | y)
  · rw [kernelOp_apply_inl, sliceL2_tensorL2_swap, star_smul, star_star, inner_smul_left, h1,
      lp.coeFn_smul, Pi.smul_apply, inlL2_apply_inl, smul_eq_mul, mul_comm]
    congr 1
    exact star_star _
  · rw [kernelOp_apply_inr, lp.coeFn_smul, Pi.smul_apply, inlL2_apply_inr, smul_zero]

end Kernel

/-! ### Hilbert–Schmidt norms -/

section HilbertSchmidt

/-- The square of the Hilbert–Schmidt norm, in `[0, ∞]`. -/
def hsSq {A 𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] (T : ℓ²(A, ℂ) →L[ℂ] 𝓗) :
    ℝ≥0∞ := ∑' a, ENNReal.ofReal (‖T (ketL2 a)‖ ^ 2)

theorem ofReal_norm_sq {I : Type*} (f : ℓ²(I, ℂ)) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∑' i, ENNReal.ofReal (‖f i‖ ^ 2) := by
  rw [← (LGT.FluxTail.hasSum_norm_sq f).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (LGT.FluxTail.summable_norm_sq f)]

/-- **An operator and its adjoint have the same Hilbert–Schmidt norm.** -/
theorem hsSq_adjoint {A B : Type*} (T : ℓ²(A, ℂ) →L[ℂ] ℓ²(B, ℂ)) :
    hsSq (ContinuousLinearMap.adjoint T) = hsSq T := by
  simp only [hsSq, ofReal_norm_sq]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
  rw [← inner_ketL2, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_ketL2,
    Complex.norm_conj]

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- The density operator of the images of the basis vectors is `T T†`. -/
theorem densityOperator_ketL2 {A : Type*} (T : ℓ²(A, ℂ) →L[ℂ] 𝓗)
    (hT : Summable fun a ↦ ‖T (ketL2 a)‖ ^ 2) :
    densityOperator (fun a ↦ T (ketL2 a)) = T ∘L ContinuousLinearMap.adjoint T := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  have h1 := hasSum_densityOperator_inner hT y x
  refine h1.unique ?_
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
  refine (lp.hasSum_inner (𝕜 := ℂ) _ _).congr_fun fun a ↦ ?_
  rw [RCLike.inner_apply, ← inner_ketL2 a (ContinuousLinearMap.adjoint T x),
    ← inner_ketL2 a (ContinuousLinearMap.adjoint T y), ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, inner_conj_symm, mul_comm]

end HilbertSchmidt

/-! ### Mixtures of operators and their sectors -/

section Mixture

variable {A η : Type*} {C : η → ℓ²(A, ℂ) →L[ℂ] ℓ²(A, ℂ)} {p : η → ℝ}

variable (C p) in
/-- The vectors `√p_κ C_κ |a⟩`, with the density operator `∑_κ p_κ C_κ C_κ†`. -/
def rangeFamily (q : A × η) : ℓ²(A, ℂ) := ((√(p q.2) : ℝ) : ℂ) • C q.2 (ketL2 q.1)

theorem norm_sq_rangeFamily (hp : ∀ κ, 0 ≤ p κ) (q : A × η) :
    ‖rangeFamily C p q‖ ^ 2 = p q.2 * ‖C q.2 (ketL2 q.1)‖ ^ 2 := by
  rw [rangeFamily, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hp _)]

theorem commute_densityOperator_ketL2 {T g : ℓ²(A, ℂ) →L[ℂ] ℓ²(A, ℂ)}
    (hT : Summable fun a ↦ ‖T (ketL2 a)‖ ^ 2) (hg : Commute g T)
    (hg' : Commute g (ContinuousLinearMap.adjoint T)) :
    Commute g (densityOperator fun a ↦ T (ketL2 a)) := by
  rw [densityOperator_ketL2 T hT]
  exact hg.mul_right hg'

/-- A density operator commutes with what the density operators of its parts commute with. -/
theorem commute_densityOperator_prod {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    [CompleteSpace 𝓗] {χ : A × η → 𝓗} (hχ : Summable fun q ↦ ‖χ q‖ ^ 2) {g : 𝓗 →L[ℂ] 𝓗}
    (h : ∀ κ, Commute g (densityOperator fun a ↦ χ (a, κ))) : Commute g (densityOperator χ) := by
  have h1 : HasSum (fun q : η × A ↦ InnerProductSpace.rankOne ℂ (χ (q.2, q.1)) (χ (q.2, q.1)))
      (densityOperator χ) := (Equiv.prodComm η A).hasSum_iff.2 (hasSum_densityOperator hχ)
  have hs : ∀ κ, Summable fun a ↦ ‖χ (a, κ)‖ ^ 2 := fun κ ↦
    hχ.comp_injective (Prod.mk_left_injective κ)
  have h2 := h1.prod_fiberwise fun κ ↦ hasSum_densityOperator (hs κ)
  rw [← h2.tsum_eq]
  exact Commute.tsum_right g h

/-- **The density operator of a mixture commutes with every operator that commutes with all `C_κ`
and `C_κ†`.** -/
theorem commute_densityOperator_rangeFamily
    (hC : Summable fun q ↦ ‖rangeFamily C p q‖ ^ 2) {g : ℓ²(A, ℂ) →L[ℂ] ℓ²(A, ℂ)}
    (hg : ∀ κ, Commute g (C κ)) (hg' : ∀ κ, Commute g (ContinuousLinearMap.adjoint (C κ))) :
    Commute g (densityOperator (rangeFamily C p)) := by
  refine commute_densityOperator_prod hC fun κ ↦ ?_
  set c : ℂ := ((√(p κ) : ℝ) : ℂ) with hc
  set T : ℓ²(A, ℂ) →L[ℂ] ℓ²(A, ℂ) := c • C κ with hT
  have h1 : (fun a ↦ rangeFamily C p (a, κ)) = fun a ↦ T (ketL2 a) := rfl
  have h2 : Summable fun a ↦ ‖T (ketL2 a)‖ ^ 2 := by
    have h3 : Summable fun a ↦ ‖rangeFamily C p (a, κ)‖ ^ 2 :=
      hC.comp_injective (Prod.mk_left_injective κ)
    exact h3
  have h4 : ContinuousLinearMap.adjoint T = c • ContinuousLinearMap.adjoint (C κ) := by
    rw [hT, map_smulₛₗ, hc, Complex.conj_ofReal]
  rw [h1]
  refine commute_densityOperator_ketL2 h2 ((hg κ).smul_right c) ?_
  rw [h4]
  exact (hg' κ).smul_right c

variable {K : Type*} {d : K → ℕ} {M : K → Type*}
  {J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] ℓ²(A, ℂ)}

/-- The adjoint of an operator `⨁_k 1 ⊗ S_k`. -/
theorem IsSectorSum.adjoint_apply (hJ : IsSectorSum J) {T : ℓ²(A, ℂ) →L[ℂ] ℓ²(A, ℂ)}
    {S : ∀ k, ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ)} (hS : ∀ k α x, T (J ⟨k, α⟩ x) = J ⟨k, α⟩ (S k x))
    (k : K) (α : Fin (d k)) (x : ℓ²(M k, ℂ)) :
    ContinuousLinearMap.adjoint T (J ⟨k, α⟩ x) =
      J ⟨k, α⟩ (ContinuousLinearMap.adjoint (S k) x) := by
  refine hJ.ext_sectorPart fun ⟨k', β⟩ ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [inner_sectorPart_mk, inner_sectorPart_mk, ContinuousLinearMap.adjoint_inner_right, hS]
  by_cases h : (⟨k', β⟩ : Σ k, Fin (d k)) = ⟨k, α⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    rw [LinearIsometry.inner_map_map, LinearIsometry.inner_map_map,
      ContinuousLinearMap.adjoint_inner_right]
  · rw [hJ.inner_eq_zero _ _ h, hJ.inner_eq_zero _ _ h]

/-- **A sector has the same weight in the mixtures of `C_κ C_κ†` and of `C_κ† C_κ`**, if all `C_κ`
are of the form `⨁_k 1 ⊗ S_k`. -/
theorem sectorWeight_rangeFamily_adjoint (hJ : IsSectorSum J) (hp : ∀ κ, 0 ≤ p κ)
    (hC : ∀ κ, IsSectorial J (C κ)) {t t' : ℝ}
    (h : HasSum (fun q ↦ ‖rangeFamily C p q‖ ^ 2) t)
    (h' : HasSum (fun q ↦ ‖rangeFamily (fun κ ↦ ContinuousLinearMap.adjoint (C κ)) p q‖ ^ 2) t')
    (k : K) :
    sectorWeight J (rangeFamily (fun κ ↦ ContinuousLinearMap.adjoint (C κ)) p) k =
      sectorWeight J (rangeFamily C p) k := by
  choose S hS using hC
  have key : ∀ {C : η → ℓ²(A, ℂ) →L[ℂ] ℓ²(A, ℂ)} {t : ℝ},
      HasSum (fun q ↦ ‖rangeFamily C p q‖ ^ 2) t →
      ENNReal.ofReal (sectorWeight J (rangeFamily C p) k) =
        ∑' α : Fin (d k), ∑' κ, ENNReal.ofReal (p κ) *
          hsSq (sectorPart J ⟨k, α⟩ ∘L C κ) := fun {C t} h ↦ by
    have h1 := hJ.hasSum_sectorWeight h k
    rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h1.summable, tsum_prod']
    refine tsum_congr fun α ↦ ?_
    rw [tsum_prod', tsum_comm]
    refine tsum_congr fun κ ↦ ?_
    rw [hsSq, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a ↦ ?_
    rw [← ENNReal.ofReal_mul (hp κ)]
    congr 1
    change ‖sectorPart J ⟨k, α⟩ (((√(p κ) : ℝ) : ℂ) • C κ (ketL2 a))‖ ^ 2 = _
    rw [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hp _)]
    rfl
  have hiso : ∀ (α : Fin (d k)) (R : ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ)) (T : ℓ²(A, ℂ) →L[ℂ] ℓ²(A, ℂ)),
      (∀ x, ContinuousLinearMap.adjoint T (J ⟨k, α⟩ x) = J ⟨k, α⟩ (R x)) →
      hsSq (sectorPart J ⟨k, α⟩ ∘L T) = hsSq R := fun α R T hR ↦ by
    rw [← hsSq_adjoint, ContinuousLinearMap.adjoint_comp, sectorPart,
      ContinuousLinearMap.adjoint_adjoint]
    refine tsum_congr fun m ↦ ?_
    change ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (J ⟨k, α⟩ (ketL2 m))‖ ^ 2) = _
    rw [hR, LinearIsometry.norm_map]
  have h1 : ENNReal.ofReal (sectorWeight J (rangeFamily (fun κ ↦
      ContinuousLinearMap.adjoint (C κ)) p) k) =
        ENNReal.ofReal (sectorWeight J (rangeFamily C p) k) := by
    rw [key h, key h']
    refine tsum_congr fun α ↦ tsum_congr fun κ ↦ ?_
    rw [hiso α (S κ k) _ fun x ↦ by rw [ContinuousLinearMap.adjoint_adjoint, hS],
      hiso α (ContinuousLinearMap.adjoint (S κ k)) _ (hJ.adjoint_apply (hS κ) k α), hsSq_adjoint]
  exact (ENNReal.ofReal_eq_ofReal_iff (sectorWeight_nonneg k) (sectorWeight_nonneg k)).1 h1

end Mixture

end LGT

end
