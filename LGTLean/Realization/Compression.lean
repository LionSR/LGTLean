/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FinsuppOperator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Compressions of operators on finitely supported functions to `ℓ²` of a finite set

An operator `Y` on the finitely supported functions `X →₀ ℂ` on a set `X` of basis labels has the
matrix elements `⟨c'| Y |c⟩ = (Y |c⟩)(c')`. Restricting `c` and `c'` to a finite set `s` gives the
compression of `Y` to `ℓ²(s)`. This is how the operators of an untruncated theory, where hops and
electric energies are unbounded, are read on a sector of finite dimension.

The norm of the compression is computed for *weighted shifts*, `Y |c⟩ = w(c) |σ c⟩` with `σ`
injective where `w ≠ 0`: it is at most the largest `|w(c)|` on the support of the vector.

The file states no gauge theory; it belongs in QICLean, together with `LGT.diagEnd`.

## Main definitions

* `LGT.Compression.embed`, `LGT.Compression.compress` — the embedding of `ℓ²(s)` and the
  compression.
* `LGT.Compression.Preserves` — `Y` maps functions supported on `s` to such functions.

## Main results

* `LGT.Compression.embed_compress`, `LGT.Compression.compress_mul`,
  `LGT.Compression.compress_mul_of_forall`, `LGT.Compression.inner_compress` — intertwining,
  products and adjoints.
* `LGT.Compression.norm_compress_le_of_single` — the norm of a weighted shift.
* `LGT.Compression.inner_compress_of_single` — the adjoint of a weighted shift.
* `LGT.Compression.norm_compress_diagEnd_le`, `LGT.Compression.isSymmetric_compress_diagEnd` —
  diagonal operators.
-/

namespace LGT

namespace Compression

open scoped InnerProductSpace

variable {X : Type*} [DecidableEq X] (s : Finset X)

/-- The isometric embedding of `ℓ²(s)` into the finitely supported functions on `X`. -/
noncomputable def embed : EuclideanSpace ℂ s →ₗ[ℂ] (X →₀ ℂ) :=
  ∑ c : s, (Finsupp.lsingle (c : X)) ∘ₗ (EuclideanSpace.projₗ c)

/-- The value of the embedding at a configuration. -/
theorem embed_apply (x : EuclideanSpace ℂ s) (m : X) :
    embed s x m = ∑ c : s, if (c : X) = m then x c else 0 := by
  simp [embed, Finsupp.single_apply, eq_comm]

omit [DecidableEq X] in
/-- On `s`, the embedding returns the coordinates. -/
theorem embed_apply_coe (x : EuclideanSpace ℂ s) (c : s) : embed s x c = x c := by
  classical
  rw [embed_apply]
  simp_rw [Subtype.coe_inj]
  simp

omit [DecidableEq X] in
/-- Off `s`, the embedding vanishes. -/
theorem embed_apply_of_notMem (x : EuclideanSpace ℂ s) {m : X} (hm : m ∉ s) : embed s x m = 0 := by
  classical
  rw [embed_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ c.property) hm

omit [DecidableEq X] in
/-- The embedding is injective. -/
theorem embed_injective : Function.Injective (embed s) := by
  classical
  intro x y h
  ext c
  rw [← embed_apply_coe, ← embed_apply_coe, h]

/-- The embedding maps basis vectors to basis vectors. -/
theorem embed_single (c : s) (a : ℂ) :
    embed s (EuclideanSpace.single c a) = Finsupp.single (c : X) a := by
  simp [embed, PiLp.single_apply, apply_ite (Finsupp.single _)]

/-- `Y` maps the functions supported on `s` to functions supported on `s`. -/
def Preserves (Y : Module.End ℂ (X →₀ ℂ)) : Prop :=
  ∀ c ∈ s, ∀ m ∉ s, Y (Finsupp.single c 1) m = 0

/-- **The compression of an operator on `X →₀ ℂ` to `ℓ²(s)`**: the operator with the matrix
elements `⟨c'| Y |c⟩ = (Y |c⟩)(c')` for `c, c' ∈ s`. -/
noncomputable def compress (Y : Module.End ℂ (X →₀ ℂ)) : Module.End ℂ (EuclideanSpace ℂ s) :=
  Matrix.toEuclideanLin (Matrix.of fun c' c : s ↦ Y (Finsupp.single (c : X) 1) c')

variable {s}

/-- The coordinates of a compressed operator applied to a vector. -/
theorem compress_apply (Y : Module.End ℂ (X →₀ ℂ)) (x : EuclideanSpace ℂ s) (c' : s) :
    compress s Y x c' = ∑ c : s, Y (Finsupp.single (c : X) 1) c' * x c := by
  simp [compress, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

omit [DecidableEq X] in
/-- An operator applied to an embedded vector, expanded in the basis. -/
theorem apply_embed (Y : Module.End ℂ (X →₀ ℂ)) (x : EuclideanSpace ℂ s) :
    Y (embed s x) = ∑ c : s, x c • Y (Finsupp.single (c : X) 1) := by
  simp only [embed, LinearMap.sum_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← map_smul, Finsupp.smul_single_one]
  rfl

/-- **The compression intertwines the embedding** for an operator preserving `s`. -/
theorem embed_compress {Y : Module.End ℂ (X →₀ ℂ)} (hY : Preserves s Y)
    (x : EuclideanSpace ℂ s) : embed s (compress s Y x) = Y (embed s x) := by
  ext m
  rw [apply_embed, _root_.sum_apply]
  by_cases hm : m ∈ s
  · rw [show m = ((⟨m, hm⟩ : s) : X) from rfl, embed_apply_coe, compress_apply]
    simp [mul_comm]
  · rw [embed_apply_of_notMem s _ hm]
    refine (Finset.sum_eq_zero fun c _ ↦ ?_).symm
    rw [_root_.smul_apply, hY c c.property m hm, smul_zero]

omit [DecidableEq X] in
/-- The product of two operators preserving `s` preserves `s`. -/
theorem Preserves.mul {Y Z : Module.End ℂ (X →₀ ℂ)} (hY : Preserves s Y) (hZ : Preserves s Z) :
    Preserves s (Y * Z) := by
  classical
  intro c hc m hm
  rw [mul_apply_eq_comp, ← embed_single s ⟨c, hc⟩, ← embed_compress hZ,
    ← embed_compress hY, embed_apply_of_notMem s _ hm]

/-- The compression is multiplicative on operators preserving `s`. -/
theorem compress_mul {Y Z : Module.End ℂ (X →₀ ℂ)} (hY : Preserves s Y) (hZ : Preserves s Z) :
    compress s (Y * Z) = compress s Y * compress s Z := by
  ext1 x
  apply embed_injective s
  rw [embed_compress (hY.mul hZ), mul_apply_eq_comp, mul_apply_eq_comp,
    embed_compress hY, embed_compress hZ]

/-- **Adjoint compressions**: if `⟨c'| Z |c⟩ = conj ⟨c| Y |c'⟩` on `s`, then the compressions
of `Y` and `Z` are adjoint. -/
theorem inner_compress {Y Z : Module.End ℂ (X →₀ ℂ)}
    (h : ∀ c c' : s, Z (Finsupp.single (c : X) 1) c' =
      starRingEnd ℂ (Y (Finsupp.single (c' : X) 1) c))
    (x y : EuclideanSpace ℂ s) : ⟪compress s Y x, y⟫_ℂ = ⟪x, compress s Z y⟫_ℂ := by
  simp only [PiLp.inner_apply, compress_apply, h, RCLike.inner_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  ring

/-- The compression of a diagonal operator is diagonal. -/
theorem compress_diagEnd_apply (f : X → ℂ) (x : EuclideanSpace ℂ s) (c : s) :
    compress s (diagEnd f) x c = f c * x c := by
  rw [compress_apply]
  simp only [diagEnd_single, mul_one, Finsupp.single_apply, Subtype.coe_inj, ite_mul, zero_mul]
  simp

omit [DecidableEq X] in
/-- A diagonal operator preserves every set of configurations. -/
theorem preserves_diagEnd (f : X → ℂ) : Preserves s (diagEnd f) := by
  classical
  intro c hc m hm
  rw [diagEnd_single, Finsupp.single_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hc) hm

/-- The compression of a diagonal operator with real entries on `s` is symmetric. -/
theorem isSymmetric_compress_diagEnd {f : X → ℂ} (hf : ∀ c ∈ s, starRingEnd ℂ (f c) = f c) :
    (compress s (diagEnd f)).IsSymmetric := by
  intro x y
  refine inner_compress (fun c c' ↦ ?_) x y
  simp only [diagEnd_single, mul_one, Finsupp.single_apply, Subtype.coe_inj]
  by_cases h : c = c'
  · subst h
    simp [hf c c.property]
  · simp [h, Ne.symm h]

/-- The compression is additive in the operator. -/
theorem compress_sub (Y Z : Module.End ℂ (X →₀ ℂ)) :
    compress s (Y - Z) = compress s Y - compress s Z := by
  ext x c'
  simp [compress_apply, sub_mul, Finset.sum_sub_distrib]

/-- The compression commutes with scalars. -/
theorem compress_smul (a : ℂ) (Y : Module.End ℂ (X →₀ ℂ)) :
    compress s (a • Y) = a • compress s Y := by
  ext x c'
  simp [compress_apply, Finset.mul_sum, mul_assoc]

/-- **The compression of a product**, when what `Z` moves out of `s` is not moved back by `Y`. -/
theorem compress_mul_of_forall {Y Z : Module.End ℂ (X →₀ ℂ)}
    (h : ∀ c ∈ s, ∀ m ∉ s, Z (Finsupp.single c 1) m ≠ 0 →
      ∀ c' ∈ s, Y (Finsupp.single m 1) c' = 0) :
    compress s (Y * Z) = compress s Y * compress s Z := by
  ext x c'
  rw [mul_apply_eq_comp, compress_apply, compress_apply]
  simp only [compress_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlin : ∀ f : X →₀ ℂ, Y f c' = f.sum fun m z ↦ z * Y (Finsupp.single m 1) c' := fun f ↦ by
    conv_lhs => rw [← Finsupp.sum_single f]
    rw [Finsupp.sum, map_sum, _root_.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finsupp.smul_single_one, map_smul, _root_.smul_apply, smul_eq_mul]
  rw [mul_apply_eq_comp, hlin, Finsupp.sum, Finset.sum_mul]
  set f := Z (Finsupp.single (c : X) 1)
  have h1 : ∑ m ∈ f.support, f m * Y (Finsupp.single m 1) c' * x c =
      ∑ m ∈ s, f m * Y (Finsupp.single m 1) c' * x c := by
    refine (Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ ?_).trans
      (Finset.sum_subset (Finset.subset_union_right (s₁ := f.support)) fun m _ hm ↦ ?_).symm
    · rw [Finsupp.notMem_support_iff.mp hm, zero_mul, zero_mul]
    · by_cases hf : f m = 0
      · rw [hf, zero_mul, zero_mul]
      · rw [h c c.property m hm hf c' c'.property, mul_zero, zero_mul]
  rw [h1, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- The square of the norm of a sum with at most one nonzero term is the sum of the squares of
the norms. -/
theorem norm_sum_sq_of_subsingleton {ι : Type*} (t : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ t, ∀ j ∈ t, f i ≠ 0 → f j ≠ 0 → i = j) :
    ‖∑ i ∈ t, f i‖ ^ 2 = ∑ i ∈ t, ‖f i‖ ^ 2 := by
  by_cases h : ∃ i ∈ t, f i ≠ 0
  · obtain ⟨i, hi, hfi⟩ := h
    have hz : ∀ j ∈ t, j ≠ i → f j = 0 := fun j hj hji ↦
      by_contra fun hfj ↦ hji (hf j hj i hi hfj hfi)
    rw [Finset.sum_eq_single_of_mem i hi hz,
      Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ by simp [hz j hj hji]]
  · push Not at h
    rw [Finset.sum_eq_zero h, Finset.sum_eq_zero fun i hi ↦ by simp [h i hi]]
    simp

variable {Y : Module.End ℂ (X →₀ ℂ)} {σ : X → X} {w : X → ℂ}

/-- **The compression of a weighted shift** `Y |c⟩ = w c |σ c⟩` on `s`. -/
theorem compress_apply_of_single
    (hY : ∀ c ∈ s, Y (Finsupp.single c 1) = Finsupp.single (σ c) (w c))
    (x : EuclideanSpace ℂ s) (c' : s) :
    compress s Y x c' = ∑ c : s, if σ c = c' then w c * x c else 0 := by
  rw [compress_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hY c c.property, Finsupp.single_apply]
  split_ifs <;> simp_all [eq_comm]

/-- **A weighted shift moves the support of a vector along `σ`**: if `P (σ c)` holds whenever
`x c ≠ 0` and `w c ≠ 0`, the compression of `Y` applied to `x` vanishes off `P`. -/
theorem compress_apply_eq_zero_of_single
    (hY : ∀ c ∈ s, Y (Finsupp.single c 1) = Finsupp.single (σ c) (w c)) {P : X → Prop}
    {x : EuclideanSpace ℂ s} (hx : ∀ c : s, x c ≠ 0 → w c ≠ 0 → P (σ c)) {c' : s}
    (hc' : ¬ P c') : compress s Y x c' = 0 := by
  rw [compress_apply_of_single hY]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  split_ifs with h
  · by_contra hne
    exact hc' (h ▸ hx c (right_ne_zero_of_mul hne) (left_ne_zero_of_mul hne))
  · rfl

/-- **The norm of a weighted shift**: if `σ` is injective where the weight does not vanish and
`‖w c‖ ≤ r` wherever `x c ≠ 0`, the compression of `Y` applied to `x` has norm at most
`r ‖x‖`. -/
theorem norm_compress_le_of_single
    (hY : ∀ c ∈ s, Y (Finsupp.single c 1) = Finsupp.single (σ c) (w c))
    (hσ : ∀ c ∈ s, ∀ c' ∈ s, w c ≠ 0 → w c' ≠ 0 → σ c = σ c' → c = c')
    {x : EuclideanSpace ℂ s} {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ c : s, x c ≠ 0 → ‖w c‖ ≤ r) :
    ‖compress s Y x‖ ≤ r * ‖x‖ := by
  have hsq : ‖compress s Y x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp_rw [compress_apply_of_single hY]
    calc ∑ c' : s, ‖∑ c : s, (if σ c = c' then w c * x c else 0)‖ ^ 2
        = ∑ c' : s, ∑ c : s, ‖if σ c = (c' : X) then w c * x c else 0‖ ^ 2 := by
          refine Finset.sum_congr rfl fun c' _ ↦ norm_sum_sq_of_subsingleton _ _ ?_
          intro c _ d _ hc hd
          rw [ne_eq, ite_eq_right_iff, not_forall] at hc hd
          obtain ⟨hcσ, hc⟩ := hc
          obtain ⟨hdσ, hd⟩ := hd
          exact Subtype.ext (hσ c c.property d d.property (left_ne_zero_of_mul hc)
            (left_ne_zero_of_mul hd) (hcσ.trans hdσ.symm))
      _ = ∑ c : s, ∑ c' : s, ‖if σ c = (c' : X) then w c * x c else 0‖ ^ 2 :=
          Finset.sum_comm
      _ ≤ ∑ c : s, r ^ 2 * ‖x c‖ ^ 2 := Finset.sum_le_sum fun c _ ↦ ?_
    have h1 : ∀ c' : s, ‖if σ c = (c' : X) then w c * x c else 0‖ ^ 2 =
        if σ c = (c' : X) then ‖w c * x c‖ ^ 2 else 0 := fun c' ↦ by
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_coe_sort s (fun y ↦ if σ c = y then ‖w c * x c‖ ^ 2 else 0),
      Finset.sum_ite_eq]
    by_cases hxc : x c = 0
    · simp [hxc]
    have hw := hr c hxc
    calc (if σ c ∈ s then ‖w c * x c‖ ^ 2 else 0) ≤ ‖w c * x c‖ ^ 2 := by
          split_ifs
          · exact le_rfl
          · positivity
      _ ≤ r ^ 2 * ‖x c‖ ^ 2 := by
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2)
            (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **The adjoint of a weighted shift**: if `Y |c⟩ = w(c) |σ c⟩` and `Z |c⟩ = z(c) |τ c⟩` on `s`,
and `τ (σ c) = c`, `z (σ c) = conj (w c)` where `w c ≠ 0`, and conversely, then the compressions of
`Y` and `Z` are adjoint. -/
theorem inner_compress_of_single {Z : Module.End ℂ (X →₀ ℂ)} {τ : X → X} {z : X → ℂ}
    (hY : ∀ c, Y (Finsupp.single c 1) = Finsupp.single (σ c) (w c))
    (hZ : ∀ c, Z (Finsupp.single c 1) = Finsupp.single (τ c) (z c))
    (hσ : ∀ c, w c ≠ 0 → τ (σ c) = c ∧ z (σ c) = starRingEnd ℂ (w c))
    (hτ : ∀ c, z c ≠ 0 → σ (τ c) = c ∧ w (τ c) = starRingEnd ℂ (z c)) (x y : EuclideanSpace ℂ s) :
    ⟪compress s Y x, y⟫_ℂ = ⟪x, compress s Z y⟫_ℂ := by
  refine inner_compress (fun c c' ↦ ?_) x y
  rw [hY, hZ, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hz : z c = 0
  · by_cases hw : w c' = 0
    · simp [hz, hw]
    · have hne : σ c' ≠ c := fun h ↦ hw <| by
        simpa [h, hz] using (hσ c' hw).2.symm
      simp [hz, hne.symm]
  · obtain ⟨h1, h2⟩ := hτ c hz
    by_cases h : τ c = c'
    · rw [ite_eq_left h.symm, ← h, h1, h2]
      simp
    · rw [ite_eq_right (Ne.symm h)]
      by_cases h' : σ c' = c
      · rw [ite_eq_left h'.symm]
        by_cases hw : w c' = 0
        · simp [hw]
        · exact absurd (h' ▸ (hσ c' hw).1) h
      · simp [Ne.symm h']

/-- **A diagonal operator with entries bounded by `η` on `s`** has norm at most `η` on `ℓ²(s)`. -/
theorem norm_compress_diagEnd_le {f : X → ℂ} {η : ℝ} (hη : 0 ≤ η) (hf : ∀ c ∈ s, ‖f c‖ ≤ η)
    (x : EuclideanSpace ℂ s) : ‖compress s (diagEnd f) x‖ ≤ η * ‖x‖ :=
  norm_compress_le_of_single (σ := id) (fun c _ ↦ by rw [diagEnd_single, mul_one, id])
    (fun _ _ _ _ _ _ h ↦ h) hη fun c _ ↦ hf c c.property

/-- Compressions of diagonal operators commute. -/
theorem compress_diagEnd_comm (f g : X → ℂ) (x : EuclideanSpace ℂ s) :
    compress s (diagEnd f) (compress s (diagEnd g) x) =
      compress s (diagEnd g) (compress s (diagEnd f) x) := by
  ext c
  simp only [compress_diagEnd_apply]
  ring

end Compression

end LGT
