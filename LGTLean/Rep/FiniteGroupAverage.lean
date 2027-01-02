/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Averages over a group as finite sums

Let `ρ` be a representation of a group `𝒢` by unitary matrices of dimension `N`. The projection to
the invariant vectors is a finite sum `∑_j w_j ρ(g_j)` with `∑_j w_j = 1`
(`LGT.GroupAverage.IsAveraging`).

* `LGT.GroupAverage.isAveraging_of_fintype` — for a finite group, the sum over all its elements.
* `LGT.GroupAverage.exists_isAveraging` — for **any group**, without a topology or a measure, with
  `N² + 1` elements. The element of least Hilbert–Schmidt norm in the closed convex hull of the
  operators `ρ(g)` is invariant, and it lies in the span of these operators.
* `LGT.GroupAverage.IsAveraging.pi` — the averages at the vertices of a lattice give the average
  over the gauge group `U → 𝒢`, with weights that are products over the vertices.
* `LGT.GroupAverage.IsAveraging.isStarProjection` — the average is an orthogonal projection.

Averages of functions on a compact group, tested on linear functionals, are in
`LGTLean/Rep/GroupAverage.lean`.

This file mentions no gauge theory and moves to QICLean.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT

namespace GroupAverage

variable {𝒢 n : Type*} [Group 𝒢] [Fintype n] [DecidableEq n]

/-- **A finite average over a group in a representation**: weights `w j` with the sum one at group
elements `g j` such that `∑_j w_j ρ(g_j)` is invariant under the group. -/
structure IsAveraging {J : Type*} [Fintype J] (ρ : 𝒢 →* Matrix n n ℂ) (w : J → ℂ) (g : J → 𝒢) :
    Prop where
  sum_eq_one : ∑ j, w j = 1
  mul_sum (γ : 𝒢) : ρ γ * ∑ j, w j • ρ (g j) = ∑ j, w j • ρ (g j)

/-- The average of a finite group. -/
theorem isAveraging_of_fintype [Fintype 𝒢] (ρ : 𝒢 →* Matrix n n ℂ) :
    IsAveraging ρ (fun _ ↦ (Fintype.card 𝒢 : ℂ)⁻¹) id where
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  mul_sum γ := by
    rw [← Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
    refine congrArg _ ?_
    simp only [id, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun _ ↦ rfl

/-! ### Existence -/

section Existence

/-- The entries of a matrix as a vector, for the Hilbert–Schmidt inner product. -/
def vec : Matrix n n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (n × n) :=
  (LinearEquiv.curry ℂ ℂ n n).symm.trans (WithLp.linearEquiv 2 ℂ (n × n → ℂ)).symm

omit [Fintype n] [DecidableEq n] in
theorem vec_apply (A : Matrix n n ℂ) (i : n × n) : vec A i = A i.1 i.2 := rfl

omit [DecidableEq n] in
theorem norm_sq_vec (A : Matrix n n ℂ) : ‖vec A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, Matrix.trace,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vec_apply, conjTranspose_apply, ← Complex.normSq_eq_norm_sq, RCLike.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem norm_vec_mul {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (A : Matrix n n ℂ) :
    ‖vec (U * A)‖ = ‖vec A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_vec, norm_sq_vec, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU,
    Matrix.one_mul]

/-- **The mean of a unitary representation**: the element of least Hilbert–Schmidt norm in the
closed convex hull of the operators of the group is invariant. -/
theorem exists_mem_closure_convexHull {ρ : 𝒢 →* Matrix n n ℂ} (hρ : ∀ γ, (ρ γ)ᴴ * ρ γ = 1) :
    ∃ A : Matrix n n ℂ, vec A ∈ closure (convexHull ℝ (Set.range fun γ ↦ vec (ρ γ))) ∧
      ∀ γ, ρ γ * A = A := by
  set K := closure (convexHull ℝ (Set.range fun γ ↦ vec (ρ γ))) with hK
  have hconv : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hne : K.Nonempty := ⟨vec (ρ 1), subset_closure (subset_convexHull ℝ _ ⟨1, rfl⟩)⟩
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne isClosed_closure.isComplete
    hconv 0
  have hle (x) (hx : x ∈ K) : ‖p‖ ≤ ‖x‖ := by
    have h1 : ‖p‖ = ⨅ w : K, ‖(0 : EuclideanSpace ℂ (n × n)) - w‖ := by rw [← hmin, zero_sub,
      norm_neg]
    rw [h1]
    refine (ciInf_le ⟨0, ?_⟩ ⟨x, hx⟩).trans_eq (by rw [zero_sub, norm_neg])
    rintro _ ⟨w, rfl⟩
    exact norm_nonneg _
  -- the minimum is unique
  have huniq (x) (hx : x ∈ K) (h : ‖x‖ = ‖p‖) : x = p := by
    have h1 := hle _ (hconv hx hp (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
    have h2 : ‖x + p‖ = 2 * ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • p‖ := by
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    have h3 := parallelogram_law_with_norm ℝ x p
    have h4 : ‖x - p‖ * ‖x - p‖ ≤ 0 := by nlinarith [norm_nonneg p]
    have h5 : ‖x - p‖ = 0 := by nlinarith [norm_nonneg (x - p)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  refine ⟨vec.symm p, by rwa [LinearEquiv.apply_symm_apply], fun γ ↦ ?_⟩
  -- the group maps the convex set to itself
  let T : EuclideanSpace ℂ (n × n) →ₗ[ℂ] EuclideanSpace ℂ (n × n) :=
    vec.toLinearMap ∘ₗ LinearMap.mulLeft ℂ (ρ γ) ∘ₗ vec.symm.toLinearMap
  have hT (x) : T x = vec (ρ γ * vec.symm x) := rfl
  have h1 : T '' convexHull ℝ (Set.range fun γ ↦ vec (ρ γ)) ⊆
      convexHull ℝ (Set.range fun γ ↦ vec (ρ γ)) := by
    have h2 : T '' convexHull ℝ (Set.range fun γ ↦ vec (ρ γ)) =
        convexHull ℝ (T '' Set.range fun γ ↦ vec (ρ γ)) :=
      (T.restrictScalars ℝ).image_convexHull _
    rw [h2]
    refine convexHull_mono ?_
    rintro _ ⟨_, ⟨γ', rfl⟩, rfl⟩
    exact ⟨γ * γ', by rw [hT, LinearEquiv.symm_apply_apply, ← map_mul ρ]⟩
  have h3 : T p ∈ K :=
    closure_mono h1
      (image_closure_subset_closure_image T.continuous_of_finiteDimensional ⟨p, hp, rfl⟩)
  have h4 := huniq _ h3 (by
    rw [hT, norm_vec_mul (hρ γ), LinearEquiv.apply_symm_apply])
  rw [hT] at h4
  exact vec.injective (h4.trans (LinearEquiv.apply_symm_apply _ _).symm)

/-- **The mean of a unitary representation of dimension `N` of any group is a finite sum** with
`N² + 1` group elements. -/
theorem exists_isAveraging {ρ : 𝒢 →* Matrix n n ℂ} (hρ : ∀ γ, (ρ γ)ᴴ * ρ γ = 1) {m : ℕ}
    (hm : Fintype.card n ^ 2 + 1 ≤ m) :
    ∃ (w : Fin m → ℂ) (g : Fin m → 𝒢), IsAveraging ρ w g := by
  classical
  obtain ⟨A, hA, hinv⟩ := exists_mem_closure_convexHull hρ
  -- the mean, with the sum of the weights as an additional component
  set S : Set (EuclideanSpace ℂ (n × n) × ℂ) := Set.range fun γ ↦ (vec (ρ γ), (1 : ℂ)) with hS
  have h1 : (vec A, (1 : ℂ)) ∈ Submodule.span ℂ S := by
    let W : Set (EuclideanSpace ℂ (n × n)) := {x | (x, (1 : ℂ)) ∈ Submodule.span ℂ S}
    have h2 : IsClosed W :=
      (Submodule.isClosed_of_finiteDimensional (Submodule.span ℂ S)).preimage (by fun_prop)
    have h3 : Convex ℝ W := fun x hx y hy a b _ _ hab ↦ by
      have h4 : ((a • x + b • y, (1 : ℂ)) : EuclideanSpace ℂ (n × n) × ℂ) =
          (a : ℂ) • (x, (1 : ℂ)) + (b : ℂ) • (y, (1 : ℂ)) := by
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one]
          exact_mod_cast hab.symm
      change ((a • x + b • y, (1 : ℂ)) : EuclideanSpace ℂ (n × n) × ℂ) ∈ Submodule.span ℂ S
      rw [h4]
      exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)
    refine closure_minimal (convexHull_min ?_ h3) h2 hA
    rintro _ ⟨γ, rfl⟩
    exact Submodule.subset_span ⟨γ, rfl⟩
  -- finitely many group elements
  obtain ⟨f, hf, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  rw [← hspan] at h1
  obtain ⟨w₀, hw₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
  choose g₀ hg₀ using hf
  have hr : Module.finrank ℂ (Submodule.span ℂ S) ≤ m := by
    refine (Submodule.finrank_le _).trans (le_trans (le_of_eq ?_) hm)
    rw [Module.finrank_prod, finrank_euclideanSpace, Module.finrank_self, Fintype.card_prod, sq]
  let ι := Fin.castLE hr
  have hι : Function.Injective ι := Fin.castLE_injective hr
  let w : Fin m → ℂ := Function.extend ι w₀ 0
  let g : Fin m → 𝒢 := Function.extend ι g₀ 1
  have h5 : ∑ j, w j • ρ (g j) = ∑ i, w₀ i • ρ (g₀ i) := by
    refine (Fintype.sum_of_injective ι hι _ _ (fun j hj ↦ ?_) fun i ↦ ?_).symm
    · rw [show w j = 0 from Function.extend_apply' _ _ _ hj, zero_smul]
    · rw [show w (ι i) = w₀ i from hι.extend_apply _ _ _,
        show g (ι i) = g₀ i from hι.extend_apply _ _ _]
  have h6 : ∑ i, w₀ i • (vec (ρ (g₀ i)), (1 : ℂ)) = (vec A, 1) := by
    rw [← hw₀]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (hg₀ i)
  have h7 : ∑ j, w j • ρ (g j) = A := by
    rw [h5]
    refine vec.injective ?_
    rw [map_sum]
    have := congrArg Prod.fst h6
    rw [Prod.fst_sum] at this
    simpa only [map_smul, Prod.smul_fst] using this
  refine ⟨w, g, ?_, fun γ ↦ by rw [h7, hinv]⟩
  have h8 : ∑ j, w j = ∑ i, w₀ i := (Fintype.sum_of_injective ι hι _ _
    (fun j hj ↦ Function.extend_apply' w₀ (0 : Fin m → ℂ) j hj)
      fun i ↦ (hι.extend_apply _ _ _).symm).symm
  have h9 := congrArg Prod.snd h6
  rw [Prod.snd_sum] at h9
  simp only [Prod.smul_snd, smul_eq_mul, mul_one] at h9
  rw [h8, h9]

end Existence

/-! ### The average is the projection on the invariant vectors -/

namespace IsAveraging

variable {J : Type*} [Fintype J] {ρ : 𝒢 →* Matrix n n ℂ} {w : J → ℂ} {g : J → 𝒢}

/-- The averages at the vertices of a lattice give the average over the gauge group. -/
theorem pi {U : Type*} [Fintype U] [DecidableEq U] {Θ : (U → 𝒢) →* Matrix n n ℂ} {w : U → J → ℂ}
    {g : U → J → 𝒢}
    (h : ∀ v, IsAveraging (Θ.comp (MonoidHom.mulSingle (fun _ ↦ 𝒢) v)) (w v) (g v)) :
    IsAveraging Θ (fun a : U → J ↦ ∏ v, w v (a v)) (fun a v ↦ g v (a v)) := by
  classical
  refine ⟨?_, fun γ ↦ ?_⟩
  · have h1 := Finset.prod_univ_sum (fun _ : U ↦ (Finset.univ : Finset J)) w
    rw [Fintype.piFinset_univ] at h1
    rw [← h1]
    exact Finset.prod_eq_one fun v _ ↦ (h v).sum_eq_one
  set T := ∑ a : U → J, (∏ v, w v (a v)) • Θ fun v ↦ g v (a v) with hT
  -- it is enough to consider the gauge transformations at one vertex
  let H : Submonoid (U → 𝒢) :=
    { carrier := {γ | Θ γ * T = T}
      one_mem' := by
        change Θ 1 * T = T
        rw [map_one, Matrix.one_mul]
      mul_mem' := fun {x y} hx hy ↦ by
        change Θ (x * y) * T = T
        rw [map_mul, Matrix.mul_assoc, show Θ y * T = T from hy, show Θ x * T = T from hx] }
  refine Submonoid.pi_mem_of_mulSingle_mem (H := H) γ fun v ↦ ?_
  change Θ (Pi.mulSingle v (γ v)) * T = T
  -- the sum over the group element at the vertex `v`
  let e := Equiv.funSplitAt v J
  have h2 (F : (U → J) → Matrix n n ℂ) : ∑ a, F a = ∑ b, ∑ j, F (e.symm (j, b)) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  let k (b : {u // u ≠ v} → J) : U → 𝒢 := fun u ↦ if h : u = v then 1 else g u (b ⟨u, h⟩)
  have h3 (j : J) (b : {u // u ≠ v} → J) :
      (fun u ↦ g u (e.symm (j, b) u)) = Pi.mulSingle v (g v j) * k b := by
    funext u
    by_cases hu : u = v
    · subst hu
      simp [e, k]
    · simp [e, k, hu]
  have h4 (j : J) (b : {u // u ≠ v} → J) :
      ∏ u, w u (e.symm (j, b) u) = w v j * ∏ u : {u // u ≠ v}, w u (b u) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ v]
    refine congrArg₂ _ (by simp [e]) (Finset.prod_congr rfl fun u _ ↦ ?_)
    simp [e, u.property]
  have h5 := (h v).mul_sum (γ v)
  simp only [MonoidHom.comp_apply, MonoidHom.mulSingle_apply] at h5
  have h6 : T = ∑ b : {u // u ≠ v} → J, (∏ u : {u // u ≠ v}, w u (b u)) •
      ((∑ j, w v j • Θ (Pi.mulSingle v (g v j))) * Θ (k b)) := by
    rw [hT, h2]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h3, h4, map_mul, smul_mul_assoc, smul_smul, mul_comm]
  rw [h6, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_smul_comm, ← Matrix.mul_assoc, h5]

/-- The average fixes the invariant vectors. -/
theorem sum_mulVec (h : IsAveraging ρ w g) {u : n → ℂ} (hu : ∀ γ, ρ γ *ᵥ u = u) :
    (∑ j, w j • ρ (g j)) *ᵥ u = u := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, hu]
  rw [← Finset.sum_smul, h.sum_eq_one, one_smul]

/-- The average of a vector is invariant. -/
theorem mulVec_sum (h : IsAveraging ρ w g) (γ : 𝒢) (u : n → ℂ) :
    ρ γ *ᵥ ((∑ j, w j • ρ (g j)) *ᵥ u) = (∑ j, w j • ρ (g j)) *ᵥ u := by
  rw [mulVec_mulVec, h.mul_sum]

/-- **The average of a unitary representation is an orthogonal projection.** -/
theorem isStarProjection (h : IsAveraging ρ w g) (hρ : ∀ γ, (ρ γ)ᴴ * ρ γ = 1) :
    IsStarProjection (∑ j, w j • ρ (g j)) := by
  set P := ∑ j, w j • ρ (g j) with hP
  have h1 (γ : 𝒢) : (ρ γ)ᴴ * P = P := by
    calc (ρ γ)ᴴ * P = (ρ γ)ᴴ * (ρ γ * P) := by rw [h.mul_sum]
      _ = P := by rw [← Matrix.mul_assoc, hρ, Matrix.one_mul]
  have h2 : Pᴴ * P = P := by
    calc Pᴴ * P = ∑ j, star (w j) • P := by
          conv_lhs => rw [hP, conjTranspose_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [conjTranspose_smul, smul_mul_assoc, ← hP, h1]
      _ = P := by rw [← Finset.sum_smul, ← star_sum, h.sum_eq_one, star_one, one_smul]
  have h3 : Pᴴ = P := by
    calc Pᴴ = (Pᴴ * P)ᴴ := by rw [h2]
      _ = Pᴴ * P := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = P := h2
  exact ⟨show P * P = P from (congrArg (· * P) h3).symm.trans h2, h3⟩

end IsAveraging

end GroupAverage

end LGT
