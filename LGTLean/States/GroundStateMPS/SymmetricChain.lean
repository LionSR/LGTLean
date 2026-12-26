/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GroundStateMPS.Chain
import LGTLean.States.GroundStateMPS.InvariantProjection

/-!
# Gauge-invariant matrix product states for chains of sites and links

Let `Ω` be a function on configurations of the sites and links of an open chain that is invariant
under a group of gauge transformations: operators `T_{v,g}` on `ℓ²` that act on the site `v` and on
the two links that end there, and commute for different `v`. Let `Ψ` be a matrix product state with
values of the link variables in a finite set that the gauge transformations preserve, and let
`‖Ψ - Ω‖ ≤ δ < 1`. The projection of `Ψ` onto the gauge-invariant vectors, normalized, is a
gauge-invariant matrix product state at a distance of at most `2δ` from `Ω`, with `q²` times the
bond dimension, `q` the local dimension
(`LGT.GroundStateMPS.exists_isOpenMPS_of_invariant`).

In contrast to `LGT.GroundStateMPS.LinkLaw`, the gauge transformations need not be diagonal in the
basis: this is the form of Gauss' law for a non-abelian group in the representation basis of the
links. The group may be arbitrary, for instance `SU(2)` itself, as no average over it is taken.

The statement is the library's own.

## Main definitions

* `LGT.GroundStateMPS.IsVertexOperator` — an operator that acts on a site and its two links.

## Main results

* `LGT.GroundStateMPS.exists_isOpenMPS_of_invariant` — **gauge-invariant matrix product states from
  matrix product states close to a gauge-invariant state**.
-/

open Matrix ManyBody TNLean.MPS.AreaLaw
open scoped Matrix.Norms.L2Operator lp InnerProductSpace Kronecker

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail

/-! ### Operators that preserve a box -/

section Box

variable {X I : Type*} [Fintype I] [DecidableEq I] {e : I ↪ X} {T S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem toEuclideanLin_boxMatrix_zero (φ : EuclideanSpace ℂ I) :
    toEuclideanLin (boxMatrix e 0 T) φ = boxRestr e (T (boxIncl e φ)) := by
  ext i
  rw [toEuclideanLin_boxMatrix, boxRestr_apply]
  simp

omit [DecidableEq I] in
theorem boxIncl_boxRestr_of_eq_zero {χ : ℓ²(X, ℂ)} (hχ : ∀ x ∉ Set.range e, χ x = 0) :
    boxIncl e (boxRestr e χ) = χ := by
  refine lp.ext <| funext fun x ↦ ?_
  by_cases hx : x ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hx
    rw [boxIncl_apply_self, boxRestr_apply]
  · rw [boxIncl_apply_of_notMem e _ hx, hχ x hx]

/-- The matrix of a product on a box that the second factor preserves. -/
theorem boxMatrix_mul (hS : ∀ χ : ℓ²(X, ℂ), (∀ x ∉ Set.range e, χ x = 0) →
    ∀ x ∉ Set.range e, S χ x = 0) :
    boxMatrix e 0 T * boxMatrix e 0 S = boxMatrix e 0 (T * S) := by
  refine toEuclideanLin.injective (LinearMap.ext fun φ ↦ ?_)
  rw [toEuclideanLin_mul_apply, toEuclideanLin_boxMatrix_zero, toEuclideanLin_boxMatrix_zero,
    toEuclideanLin_boxMatrix_zero, boxIncl_boxRestr_of_eq_zero (hS _ fun x hx ↦
      boxIncl_apply_of_notMem e φ hx)]
  rfl

theorem conjTranspose_boxMatrix_zero :
    (boxMatrix e 0 T)ᴴ = boxMatrix e 0 (ContinuousLinearMap.adjoint T) := by
  ext i j
  have h : ∀ (S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (i j : I), boxMatrix e 0 S i j =
      ⟪boxIncl e (EuclideanSpace.single i 1), S (boxIncl e (EuclideanSpace.single j 1))⟫_ℂ :=
    fun S i j ↦ by
      rw [← apply_boxIncl_single, boxMatrix, Matrix.add_apply, of_apply]
      simp [diagonal_apply]
  rw [conjTranspose_apply, h, h, Complex.star_def, inner_conj_symm,
    ContinuousLinearMap.adjoint_inner_right]

/-- The parts of a function on a box and off it are orthogonal. -/
theorem norm_sq_cut_add_norm_sq_cut_compl (B : Set X) (χ : ℓ²(X, ℂ)) :
    ‖cut B χ‖ ^ 2 + ‖cut Bᶜ χ‖ ^ 2 = ‖χ‖ ^ 2 := by
  have h1 : ⟪cut B χ, cut Bᶜ χ⟫_ℂ = 0 := by
    rw [lp.inner_eq_tsum]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    by_cases hx : x ∈ B
    · rw [cut_apply_of_notMem (B := Bᶜ) (by simpa using hx), inner_zero_right]
    · rw [cut_apply_of_notMem hx, inner_zero_left]
  have h2 := norm_add_sq (𝕜 := ℂ) (cut B χ) (cut Bᶜ χ)
  rw [h1, ← sub_cut_apply, add_sub_cancel] at h2
  rw [h2, ← sub_cut_apply]
  simp

/-- **The projection onto the vectors fixed by operators that preserve a box does not increase the
distance to a fixed vector.** Let a self-adjoint family of operators preserve the functions on the
box, let it fix `Ω`, and let `Ψ` be a function on the box. The orthogonal projection of `Ψ` to the
fixed functions on the box is fixed, and it is not farther from `Ω` than `Ψ`. -/
theorem norm_boxIncl_starProjection_sub_le {ι : Type*} {T : ι → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hT : ∀ k, ∀ χ : ℓ²(X, ℂ), (∀ x ∉ Set.range e, χ x = 0) → ∀ x ∉ Set.range e, T k χ x = 0)
    (hs : ∀ k, ∃ k', ContinuousLinearMap.adjoint (T k) = T k') {Ω Ψ : ℓ²(X, ℂ)}
    (hΩ : ∀ k, T k Ω = Ω) (hΨ : ∀ x ∉ Set.range e, Ψ x = 0) :
    ‖boxIncl e ((fixedVectors (Set.range fun k ↦ boxMatrix e 0 (T k))).starProjection
        (boxRestr e Ψ)) - Ω‖ ≤ ‖Ψ - Ω‖ ∧
      ∀ k, T k (boxIncl e ((fixedVectors (Set.range fun k ↦ boxMatrix e 0 (T k))).starProjection
        (boxRestr e Ψ))) = boxIncl e ((fixedVectors (Set.range fun k ↦
          boxMatrix e 0 (T k))).starProjection (boxRestr e Ψ)) := by
  classical
  set F := fixedVectors (Set.range fun k ↦ boxMatrix e 0 (T k)) with hF
  -- the operators preserve the functions off the box
  have hTc : ∀ k, ∀ χ : ℓ²(X, ℂ), boxRestr e χ = 0 → boxRestr e (T k χ) = 0 := fun k χ hχ ↦ by
    obtain ⟨k', hk'⟩ := hs k
    refine ext_inner_left ℂ fun v ↦ ?_
    rw [inner_zero_right, ← inner_boxIncl, ← ContinuousLinearMap.adjoint_inner_left, hk',
      ← boxIncl_boxRestr_of_eq_zero (hT k' _ fun x hx ↦ boxIncl_apply_of_notMem e v hx),
      inner_boxIncl, hχ, inner_zero_right]
  have hΩF : boxRestr e Ω ∈ F := by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [toEuclideanLin_boxMatrix_zero]
    have h1 := hTc k (Ω - boxIncl e (boxRestr e Ω)) (by
      ext i
      simp)
    rw [map_sub, hΩ k] at h1
    ext i
    have h2 := congrArg (fun u : EuclideanSpace ℂ I ↦ u i) h1
    simp only [boxRestr_apply, lp.coeFn_sub, Pi.sub_apply, PiLp.zero_apply] at h2
    rw [boxRestr_apply, boxRestr_apply]
    exact (sub_eq_zero.1 h2).symm
  constructor
  · set φ := F.starProjection (boxRestr e Ψ) with hφ
    have h1 : ‖φ - boxRestr e Ω‖ ≤ ‖boxRestr e (Ψ - Ω)‖ := by
      have h2 : φ - boxRestr e Ω = F.starProjection (boxRestr e (Ψ - Ω)) := by
        rw [show boxRestr e (Ψ - Ω) = boxRestr e Ψ - boxRestr e Ω from rfl, map_sub,
          Submodule.starProjection_eq_self_iff.2 hΩF]
      rw [h2]
      exact (ContinuousLinearMap.le_of_opNorm_le _ (Submodule.starProjection_norm_le _) _).trans_eq
        (one_mul _)
    have h3 : cut (Set.range e) (boxIncl e φ - Ω) = boxIncl e (φ - boxRestr e Ω) := by
      rw [← boxIncl_boxRestr]
      congr 1
      ext i
      simp
    have h4 : cut (Set.range e)ᶜ (boxIncl e φ - Ω) = cut (Set.range e)ᶜ (Ψ - Ω) := by
      refine lp.ext <| funext fun x ↦ ?_
      by_cases hx : x ∈ Set.range e
      · rw [cut_apply_of_notMem (by simpa using hx), cut_apply_of_notMem (by simpa using hx)]
      · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply,
          Pi.sub_apply, boxIncl_apply_of_notMem e _ hx, hΨ x hx]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← norm_sq_cut_add_norm_sq_cut_compl (Set.range e),
      ← norm_sq_cut_add_norm_sq_cut_compl (Set.range e) (Ψ - Ω), h3, h4,
      ← boxIncl_boxRestr (e := e) (Ψ - Ω), LinearIsometry.norm_map, LinearIsometry.norm_map]
    gcongr
  · intro k
    have h1 : F.starProjection (boxRestr e Ψ) ∈ F := Submodule.starProjection_apply_mem _ _
    have h2 := h1 _ ⟨k, rfl⟩
    dsimp only at h2
    rw [toEuclideanLin_boxMatrix_zero] at h2
    conv_rhs => rw [← h2]
    exact (boxIncl_boxRestr_of_eq_zero (hT k _ fun x hx ↦ boxIncl_apply_of_notMem e _ hx)).symm

end Box

/-! ### Operators on the sites and links as operators on the chain -/

section Lift

variable {q : ℕ} {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (σ : Fin q ≃ A × B) (L : ℕ)

/-- An operator on the configurations of the sites and links as an operator on the chain. It does
not act on the unused digit of the last site. -/
def chainLift (M : Matrix ((Fin (L + 1) → A) × (Fin L → B)) ((Fin (L + 1) → A) × (Fin L → B)) ℂ) :
    Matrix (Fin (L + 1) → Fin q) (Fin (L + 1) → Fin q) ℂ :=
  (M ⊗ₖ (1 : Matrix B B ℂ)).submatrix (chainCode σ L) (chainCode σ L)

omit [DecidableEq A] [DecidableEq B] in
/-- A function on the configurations of the sites and links as a function on the chain. It does not
depend on the unused digit of the last site. -/
def chainVec (φ : EuclideanSpace ℂ ((Fin (L + 1) → A) × (Fin L → B))) :
    EuclideanSpace ℂ (Fin (L + 1) → Fin q) :=
  WithLp.toLp 2 fun c ↦ φ (chainCode σ L c).1

variable {σ L}
  {M N : Matrix ((Fin (L + 1) → A) × (Fin L → B)) ((Fin (L + 1) → A) × (Fin L → B)) ℂ}

omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem chainLift_apply (c c' : Fin (L + 1) → Fin q) : chainLift σ L M c c' =
    M (chainCode σ L c).1 (chainCode σ L c').1 *
      if (chainCode σ L c).2 = (chainCode σ L c').2 then 1 else 0 := by
  rw [chainLift, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]

omit [DecidableEq A] in
theorem chainLift_mul : chainLift σ L M * chainLift σ L N = chainLift σ L (M * N) := by
  rw [chainLift, chainLift, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul, chainLift]

omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem conjTranspose_chainLift : (chainLift σ L M)ᴴ = chainLift σ L Mᴴ := by
  rw [chainLift, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, chainLift]

/-- The operators on the chain, on functions that depend on the unused digit. -/
theorem toEuclideanLin_chainLift (w : EuclideanSpace ℂ (Fin (L + 1) → Fin q)) (b : B)
    (i : (Fin (L + 1) → A) × (Fin L → B)) :
    toEuclideanLin (chainLift σ L M) w ((chainCode σ L).symm (i, b)) =
      toEuclideanLin M (WithLp.toLp 2 fun j ↦ w ((chainCode σ L).symm (j, b))) i := by
  simp only [toLpLin_apply, mulVec, dotProduct]
  rw [← (chainCode σ L).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · rw [chainLift_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp
  · intro b' _ hb'
    rw [chainLift_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [hb'.symm]
  · exact fun h ↦ absurd (Finset.mem_univ b) h

/-- **The projection onto the fixed vectors on the chain** is that on the sites and links. -/
theorem starProjection_chainVec
    (𝒰 : Set (Matrix ((Fin (L + 1) → A) × (Fin L → B)) ((Fin (L + 1) → A) × (Fin L → B)) ℂ))
    (φ : EuclideanSpace ℂ ((Fin (L + 1) → A) × (Fin L → B))) :
    (fixedVectors (chainLift σ L '' 𝒰)).starProjection (chainVec σ L φ) =
      chainVec σ L ((fixedVectors 𝒰).starProjection φ) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rintro _ ⟨M, hM, rfl⟩
    ext c
    obtain ⟨⟨i, b⟩, rfl⟩ := (chainCode σ L).symm.surjective c
    rw [toEuclideanLin_chainLift]
    have h1 : (WithLp.toLp 2 fun j ↦ chainVec σ L ((fixedVectors 𝒰).starProjection φ)
        ((chainCode σ L).symm (j, b))) = (fixedVectors 𝒰).starProjection φ := by
      ext j
      simp [chainVec]
    rw [h1, (Submodule.starProjection_apply_mem (fixedVectors 𝒰) φ) M hM]
    simp [chainVec]
  · have h1 : ∀ b, (WithLp.toLp 2 fun j ↦ w ((chainCode σ L).symm (j, b)) :
        EuclideanSpace ℂ ((Fin (L + 1) → A) × (Fin L → B))) ∈ fixedVectors 𝒰 := fun b M hM ↦ by
      ext i
      rw [← toEuclideanLin_chainLift, hw _ ⟨M, hM, rfl⟩]
    rw [PiLp.inner_apply, ← (chainCode σ L).symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have h2 := Submodule.starProjection_inner_eq_zero φ _ (h1 b)
    rw [PiLp.inner_apply] at h2
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h2
    simp [chainVec]

end Lift

/-! ### Operators at a vertex -/

section Vertex

variable {L : ℕ} {A B X : Type*}

/-- Two configurations agree on the sites other than `v` and on the links that do not end at `v`. -/
def AgreeAwayFrom (v : Fin (L + 1)) (i j : (Fin (L + 1) → A) × (Fin L → B)) : Prop :=
  (∀ w, w ≠ v → i.1 w = j.1 w) ∧ ∀ l : Fin L, l.castSucc ≠ v → l.succ ≠ v → i.2 l = j.2 l

/-- Two configurations agree on the site `v` and on the links that end at `v`. -/
def AgreeAt (v : Fin (L + 1)) (i j : (Fin (L + 1) → A) × (Fin L → B)) : Prop :=
  i.1 v = j.1 v ∧ ∀ l : Fin L, l.castSucc = v ∨ l.succ = v → i.2 l = j.2 l

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **An operator at a vertex** of the chain, for a finite box of configurations: it preserves the
functions on the box, it acts on the site `v` and on the links that end at `v`, and its action does
not depend on the other variables. -/
structure IsVertexOperator (e : ((Fin (L + 1) → A) × (Fin L → B)) ↪ X) (v : Fin (L + 1))
    (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Prop where
  eq_zero_of_notMem : ∀ χ : ℓ²(X, ℂ), (∀ x ∉ Set.range e, χ x = 0) →
    ∀ x ∉ Set.range e, T χ x = 0
  eq_zero : ∀ i j, ¬AgreeAwayFrom v i j → boxMatrix e 0 T i j = 0
  congr : ∀ i j i' j', AgreeAwayFrom v i j → AgreeAwayFrom v i' j' → AgreeAt v i i' →
    AgreeAt v j j' → boxMatrix e 0 T i j = boxMatrix e 0 T i' j'

variable {q : ℕ} {σ : Fin q ≃ A × B} {e : ((Fin (L + 1) → A) × (Fin L → B)) ↪ X}

/-- An operator at the vertex `v` acts on the sites `v - 1` and `v` of the chain. -/
theorem IsVertexOperator.isSupportedOn {v : Fin (L + 1)} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : IsVertexOperator e v T) :
    IsSupportedOn (X := fun _ ↦ Fin q) (chainLift σ L (boxMatrix e 0 T))
      (interval (L + 1) (v - 1) (v + 1)) := by
  have hv : ∀ w, w ∉ interval (L + 1) (v - 1) (v + 1) ↔ w ≠ v ∧ w.val + 1 ≠ v.val := fun w ↦ by
    rw [mem_interval, Ne, Fin.ext_iff]
    omega
  have hl : ∀ l : Fin L, l.castSucc ∈ interval (L + 1) (v - 1) (v + 1) ↔
      (l.castSucc = v ∨ l.succ = v) := fun l ↦ by
    rw [mem_interval, Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have hvm : v ∈ interval (L + 1) (v - 1) (v + 1) := by
    rw [mem_interval]
    omega
  -- agreement off the two sites gives agreement of the variables away from `v`
  have h1 : ∀ c c' : Fin (L + 1) → Fin q, (∀ w ∉ interval (L + 1) (v - 1) (v + 1), c w = c' w) →
      ∀ l : Fin L, l.castSucc ≠ v → l.succ ≠ v →
        (chainCode σ L c).1.2 l = (chainCode σ L c').1.2 l := fun c c' hcc l h1 h2 ↦ by
    simp only [chainCode_apply]
    rw [hcc l.castSucc (mt (hl l).1 (not_or.2 ⟨h1, h2⟩))]
  constructor
  · rintro c c' ⟨w, hw, hcc⟩
    rw [chainLift_apply]
    by_cases h2 : (chainCode σ L c).2 = (chainCode σ L c').2
    · rw [h.eq_zero, zero_mul]
      rintro ⟨h3, h4⟩
      refine hcc (σ.injective (Prod.ext (h3 w ((hv w).1 hw).1) ?_))
      induction w using Fin.lastCases with
      | last => exact h2
      | cast l =>
        have h5 := not_or.1 (mt (hl l).2 hw)
        exact h4 l h5.1 h5.2
    · rw [ite_eq_right h2, mul_zero]
  · intro c c' d d' hc hc' hcc hdd
    rw [chainLift_apply, chainLift_apply]
    have hlast : (chainCode σ L c).2 = (chainCode σ L c').2 ↔
        (chainCode σ L d).2 = (chainCode σ L d').2 := by
      simp only [chainCode_apply]
      by_cases h2 : Fin.last L ∈ interval (L + 1) (v - 1) (v + 1)
      · rw [hc _ h2, hc' _ h2]
      · rw [hcc _ h2, hdd _ h2]
        exact iff_of_true rfl rfl
    have hag : AgreeAwayFrom v (chainCode σ L c).1 (chainCode σ L c').1 ↔
        AgreeAwayFrom v (chainCode σ L d).1 (chainCode σ L d').1 := by
      refine and_congr (forall_congr' fun w ↦ imp_congr_right fun hw ↦ ?_)
        (iff_of_true (h1 c c' hcc) (h1 d d' hdd))
      simp only [chainCode_apply]
      by_cases h2 : w ∈ interval (L + 1) (v - 1) (v + 1)
      · rw [hc _ h2, hc' _ h2]
      · rw [hcc _ h2, hdd _ h2]
        exact iff_of_true rfl rfl
    have hat : ∀ a a' : Fin (L + 1) → Fin q,
        (∀ w ∈ interval (L + 1) (v - 1) (v + 1), a w = a' w) →
          AgreeAt v (chainCode σ L a).1 (chainCode σ L a').1 := fun a a' haa ↦ by
      simp only [AgreeAt, chainCode_apply]
      exact ⟨by rw [haa v hvm], fun l hl' ↦ by rw [haa _ ((hl l).2 hl')]⟩
    simp only [hlast]
    congr 1
    by_cases h2 : AgreeAwayFrom v (chainCode σ L c).1 (chainCode σ L c').1
    · exact h.congr _ _ _ _ h2 (hag.1 h2) (hat c d hc) (hat c' d' hc')
    · rw [h.eq_zero _ _ h2, h.eq_zero _ _ (mt hag.2 h2)]

/-- **Gauge-invariant matrix product states.** On the configurations of the sites and links of an
open chain let `T_{v,g}` be bounded operators on `ℓ²` that act on the site `v` and on the links that
end there and preserve a finite box of configurations; let the adjoint of `T_{v,g}` be one of the
`T_{v,g'}`, and let `T_{v,g}` and `T_{w,h}` commute for `v ≠ w`. Let `Ω` be normalized and
invariant, `T_{v,g} Ω = Ω`, and let `Ψ` be a matrix product state of bond dimension `D` on the box
with `‖Ψ - Ω‖ ≤ δ < 1`. There is a normalized invariant matrix product state `Ψ'` on the box of bond
dimension `q² D`, with `‖Ψ' - Ω‖ ≤ 2δ`. -/
theorem exists_isOpenMPS_of_invariant (hq : 1 ≤ q) {Γ : Type*}
    {T : Fin (L + 1) → Γ → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hT : ∀ v g, IsVertexOperator e v (T v g))
    (hs : ∀ v g, ∃ g', ContinuousLinearMap.adjoint (T v g) = T v g')
    (hc : ∀ v w, v ≠ w → ∀ g h, Commute (T v g) (T w h)) {Ω Ψ : ℓ²(X, ℂ)} (hΩ : ‖Ω‖ = 1)
    (hinv : ∀ v g, T v g Ω = Ω) (hΨ0 : ∀ x ∉ Set.range e, Ψ x = 0) {δ : ℝ} (hδ : δ < 1)
    (hd : ‖Ψ - Ω‖ ≤ δ) {D : ℕ}
    (hΨ : IsOpenMPS (L + 1) q D fun c ↦ Ψ (e (chainCode σ L c).1)) :
    ∃ Ψ', ‖Ψ'‖ = 1 ∧ ‖Ψ' - Ω‖ ≤ 2 * δ ∧ (∀ x ∉ Set.range e, Ψ' x = 0) ∧
      (∀ v g, T v g Ψ' = Ψ') ∧
      IsOpenMPS (L + 1) q (q ^ 2 * D) fun c ↦ Ψ' (e (chainCode σ L c).1) := by
  set 𝒰 := Set.range fun p : Fin (L + 1) × Γ ↦ boxMatrix e 0 (T p.1 p.2) with h𝒰
  obtain ⟨h1, h2⟩ := norm_boxIncl_starProjection_sub_le (e := e)
    (T := fun p : Fin (L + 1) × Γ ↦ T p.1 p.2) (fun p ↦ (hT p.1 p.2).eq_zero_of_notMem)
    (fun p ↦ (hs p.1 p.2).imp' (fun g' ↦ (p.1, g')) fun g' hg' ↦ hg')
    (fun p ↦ hinv p.1 p.2) hΨ0
  set φ := (fixedVectors 𝒰).starProjection (boxRestr e Ψ) with hφ
  have hMPS : IsOpenMPS (L + 1) q (q ^ 2 * D) fun c ↦ boxIncl e φ (e (chainCode σ L c).1) := by
    have h3 := isOpenMPS_starProjection_fixedVectors (ψ := chainVec σ L (boxRestr e Ψ)) hq
      (U := fun v g ↦ chainLift σ L (boxMatrix e 0 (T v g))) (fun v g ↦ (hT v g).isSupportedOn)
      (fun v g ↦ (hs v g).imp fun g' hg' ↦ by
        rw [conjTranspose_chainLift, conjTranspose_boxMatrix_zero, hg'])
      (fun v w hvw g h ↦ by
        rw [commute_iff_eq, chainLift_mul, chainLift_mul,
          boxMatrix_mul (hT w h).eq_zero_of_notMem, boxMatrix_mul (hT v g).eq_zero_of_notMem,
          (hc v w hvw g h).eq]) hΨ
    have h4 : (Set.range fun p : Fin (L + 1) × Γ ↦ chainLift σ L (boxMatrix e 0 (T p.1 p.2))) =
        chainLift σ L '' 𝒰 := by
      rw [h𝒰, ← Set.range_comp]
      rfl
    rw [h4, starProjection_chainVec, ← hφ] at h3
    simpa only [boxIncl_apply_self, chainVec] using h3
  set Ψ₁ := boxIncl e φ with hΨ₁
  have h3 : ‖Ψ₁ - Ω‖ ≤ δ := h1.trans hd
  have h4 : |‖Ψ₁‖ - 1| ≤ δ := by
    rw [← hΩ]
    exact (abs_norm_sub_norm_le _ _).trans h3
  have h5 : 0 < ‖Ψ₁‖ := by linarith [(abs_le.1 h4).1]
  refine ⟨((‖Ψ₁‖⁻¹ : ℝ) : ℂ) • Ψ₁, ?_, ?_, fun x hx ↦ ?_, fun v g ↦ ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ h5.ne']
  · have h6 : ‖((‖Ψ₁‖⁻¹ : ℝ) : ℂ) • Ψ₁ - Ψ₁‖ ≤ δ := by
      have h7 : ((‖Ψ₁‖⁻¹ : ℝ) : ℂ) • Ψ₁ - Ψ₁ = ((‖Ψ₁‖⁻¹ - 1 : ℝ) : ℂ) • Ψ₁ := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [h7, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos h5, ← abs_mul,
        abs_of_pos h5, sub_mul, inv_mul_cancel₀ h5.ne', one_mul, abs_sub_comm]
      exact h4
    calc _ = ‖(((‖Ψ₁‖⁻¹ : ℝ) : ℂ) • Ψ₁ - Ψ₁) + (Ψ₁ - Ω)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  · rw [lp.coeFn_smul, Pi.smul_apply, hΨ₁, boxIncl_apply_of_notMem e _ hx, smul_zero]
  · rw [map_smul, h2 (v, g)]
  · exact hMPS.smul _

end Vertex

end GroundStateMPS

end LGT
