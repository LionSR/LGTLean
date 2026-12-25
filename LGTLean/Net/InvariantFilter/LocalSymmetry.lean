/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantConstraints
import LGTLean.Net.InvariantFilter.PinCost

/-!
# Local on-site symmetries

A gauge symmetry consists of commuting symmetries, one at every vertex, each of which acts on the
sites near the vertex. This file defines such a **local on-site symmetry**
(`ManyBody.LocalSymmetry`): a family of sets of unitary matrices with finite supports, that commute
for different members and preserve the operators on every region.

* The projection `P_w` onto the vectors that are invariant under the member `w` is supported on the
  sites of `w` (`ManyBody.LocalSymmetry.proj_mem_supportedOperators`), and there is a projection `P`
  onto the invariant vectors with `1 - P ≤ ∑ (1 - P_w)`
  (`ManyBody.LocalSymmetry.exists_projection`). So the constraints of the area law, made from a gap
  on the invariant vectors, are completed by the strictly local constraints `1 - P_w`.
* **The cost of the symmetry on a region `X` is that of its boundary**
  (`ManyBody.LocalSymmetry.hasInvariantPins_of_class`). Let the members whose sites are not all in
  `X` map a configuration to configurations of the same class, for a function `c` on the
  configurations of `X`. The cost is at most the mean of the logarithm of the number of
  configurations in a class. The members inside of `X` leave the state on `X` invariant and do not
  contribute.

The statements mention no gauge theory and belong in QICLean.
-/

open Complex Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

/-! ### The projection onto the fixed vectors -/

section Fixed

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The vectors that are fixed by all matrices in `s`. -/
def fixedVectors (s : Set (Matrix m m ℂ)) : Submodule ℂ (EuclideanSpace ℂ m) where
  carrier := {ψ | ∀ u ∈ s, toEuclideanLin u ψ = ψ}
  zero_mem' := fun u _ ↦ map_zero _
  add_mem' h h' := fun u hu ↦ by rw [map_add, h u hu, h' u hu]
  smul_mem' c ψ h := fun u hu ↦ by rw [map_smul, h u hu]

/-- The matrix of the orthogonal projection onto the vectors that are fixed by `s`. -/
def fixedProjection (s : Set (Matrix m m ℂ)) : Matrix m m ℂ :=
  (toEuclideanCLM (n := m) (𝕜 := ℂ)).symm (fixedVectors s).starProjection

variable {s : Set (Matrix m m ℂ)}

theorem toEuclideanLin_fixedProjection (ψ : EuclideanSpace ℂ m) :
    toEuclideanLin (fixedProjection s) ψ = (fixedVectors s).starProjection ψ := by
  have h : toEuclideanCLM (n := m) (𝕜 := ℂ) (fixedProjection s) =
      (fixedVectors s).starProjection := StarAlgEquiv.apply_symm_apply _ _
  rw [← h]
  rfl

theorem isStarProjection_fixedProjection : IsStarProjection (fixedProjection s) :=
  isStarProjection_starProjection.map (toEuclideanCLM (n := m) (𝕜 := ℂ)).symm

theorem isHermitian_fixedProjection : (fixedProjection s).IsHermitian :=
  isStarProjection_fixedProjection.isSelfAdjoint

theorem fixedProjection_mul_self : fixedProjection s * fixedProjection s = fixedProjection s :=
  isStarProjection_fixedProjection.isIdempotentElem

theorem fixedProjection_apply_of_mem {ψ : EuclideanSpace ℂ m} (h : ψ ∈ fixedVectors s) :
    toEuclideanLin (fixedProjection s) ψ = ψ := by
  rw [toEuclideanLin_fixedProjection, Submodule.starProjection_eq_self_iff.2 h]

theorem fixedProjection_apply_mem (ψ : EuclideanSpace ℂ m) :
    toEuclideanLin (fixedProjection s) ψ ∈ fixedVectors s := by
  rw [toEuclideanLin_fixedProjection]
  exact Submodule.starProjection_apply_mem _ _

theorem mul_fixedProjection {u : Matrix m m ℂ} (hu : u ∈ s) :
    u * fixedProjection s = fixedProjection s := by
  refine toEuclideanLin.injective (LinearMap.ext fun ψ ↦ ?_)
  rw [toEuclideanLin_mul_apply]
  exact fixedProjection_apply_mem ψ u hu

/-- What commutes with `s`, a set closed under the adjoint, commutes with the projection. -/
theorem commute_fixedProjection (hs : ∀ u ∈ s, uᴴ ∈ s) {A : Matrix m m ℂ}
    (hA : ∀ u ∈ s, Commute A u) : Commute A (fixedProjection s) := by
  have key : ∀ B : Matrix m m ℂ, (∀ u ∈ s, Commute B u) →
      fixedProjection s * (B * fixedProjection s) = B * fixedProjection s := fun B hB ↦ by
    refine toEuclideanLin.injective (LinearMap.ext fun ψ ↦ ?_)
    rw [toEuclideanLin_mul_apply]
    refine fixedProjection_apply_of_mem fun u hu ↦ ?_
    rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← (hB u hu).eq, Matrix.mul_assoc,
      mul_fixedProjection hu]
  have h1 := key A hA
  have h2 := key Aᴴ fun u hu ↦ by
    have := congrArg conjTranspose (hA _ (hs u hu)).eq
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact this.symm
  have h3 := congrArg conjTranspose h2
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, isHermitian_fixedProjection.eq] at h3
  change A * fixedProjection s = fixedProjection s * A
  rw [← h1, ← h3, Matrix.mul_assoc]

end Fixed

/-! ### Local symmetries -/

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- **A local on-site symmetry**: for every `w` in a finite set a set of unitary matrices on the
sites `region w`, closed under the adjoint. Matrices of different members commute, and every matrix
is a product of a matrix on `D` and a unitary matrix on the complement, for every region `D`. -/
structure LocalSymmetry (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (W : Type*) where
  /-- The unitary matrices of a member. -/
  carrier : W → Set (Matrix (Config X) (Config X) ℂ)
  /-- The sites of a member. -/
  region : W → Finset V
  conjTranspose_mul_self : ∀ w, ∀ u ∈ carrier w, uᴴ * u = 1
  conjTranspose_mem : ∀ w, ∀ u ∈ carrier w, uᴴ ∈ carrier w
  mem : ∀ w, ∀ u ∈ carrier w, u ∈ supportedOperators X (region w)
  exists_factor : ∀ w, ∀ u ∈ carrier w, ∀ D : Finset V, ∃ a ∈ supportedOperators X D,
    ∃ b ∈ supportedOperators X Dᶜ, u = a * b ∧ b * bᴴ = 1
  commute : ∀ w w', w ≠ w' → ∀ u ∈ carrier w, ∀ u' ∈ carrier w', Commute u u'

namespace LocalSymmetry

variable {W : Type*} (L : LocalSymmetry X W)

/-- The on-site symmetry of all members. -/
def toOnsite : OnsiteSymmetry X where
  carrier := ⋃ w, L.carrier w
  conjTranspose_mul_self u hu := by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hu
    exact L.conjTranspose_mul_self w u hw
  conjTranspose_mem u hu := by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hu
    exact Set.mem_iUnion.2 ⟨w, L.conjTranspose_mem w u hw⟩
  conj_mem u hu D A hA := by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hu
    obtain ⟨a, ha, b, hb, rfl, hbb⟩ := L.exists_factor w u hw D
    have h1 : Commute b A :=
      (commute_of_mem_supportedOperators_of_disjoint hA hb disjoint_compl_right).symm
    rw [conjTranspose_mul, show a * b * A * (bᴴ * aᴴ) = a * (b * A) * bᴴ * aᴴ by
      simp only [Matrix.mul_assoc], h1.eq, show a * (A * b) * bᴴ * aᴴ = a * A * (b * bᴴ) * aᴴ by
      simp only [Matrix.mul_assoc], hbb, Matrix.mul_one]
    exact mul_mem (mul_mem ha hA) (star_mem ha)

/-- The local symmetry without members. -/
def empty (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] :
    LocalSymmetry X PEmpty where
  carrier w := w.elim
  region w := w.elim
  conjTranspose_mul_self w := w.elim
  conjTranspose_mem w := w.elim
  mem w := w.elim
  exists_factor w := w.elim
  commute w := w.elim

/-- The projection onto the vectors that are invariant under the member `w`. -/
def proj (w : W) : Matrix (Config X) (Config X) ℂ := fixedProjection (L.carrier w)

theorem proj_mem_supportedOperators (w : W) : L.proj w ∈ supportedOperators X (L.region w) :=
  mem_supportedOperators_iff_forall_commute.2 fun _ hB ↦
    (commute_fixedProjection (L.conjTranspose_mem w) fun u hu ↦
      (commute_of_mem_supportedOperators_of_disjoint (L.mem w u hu) hB
        disjoint_compl_right).symm).symm

theorem commute_proj (w w' : W) : Commute (L.proj w) (L.proj w') := by
  by_cases h : w = w'
  · subst h
    exact Commute.refl _
  · exact commute_fixedProjection (L.conjTranspose_mem w') fun u' hu' ↦
      (commute_fixedProjection (L.conjTranspose_mem w) fun u hu ↦
        L.commute w' w (Ne.symm h) u' hu' u hu).symm

variable {L} in
theorem proj_apply {ψ : EuclideanSpace ℂ (Config X)} (hψ : L.toOnsite.IsInvariantVector ψ) (w : W) :
    toEuclideanLin (L.proj w) ψ = ψ :=
  fixedProjection_apply_of_mem fun u hu ↦ hψ u (Set.mem_iUnion.2 ⟨w, hu⟩)

theorem one_sub_proj_nonneg (w : W) : 0 ≤ 1 - L.proj w :=
  isStarProjection_fixedProjection.one_sub.nonneg

theorem one_sub_proj_le_one (w : W) : 1 - L.proj w ≤ 1 :=
  sub_le_self _ isStarProjection_fixedProjection.nonneg

/-- **The projection onto the invariant vectors**, with `1 - P ≤ ∑ (1 - P_w)`. -/
theorem exists_projection [Fintype W] :
    ∃ P : Matrix (Config X) (Config X) ℂ, P.IsHermitian ∧ P * P = P ∧
      (∀ A, (∀ w, ∀ u ∈ L.carrier w, Commute A u) → Commute A P) ∧
      (∀ ψ, L.toOnsite.IsInvariantVector ψ → toEuclideanLin P ψ = ψ) ∧
      (∀ ψ, L.toOnsite.IsInvariantVector (toEuclideanLin P ψ)) ∧ 1 - P ≤ ∑ w, (1 - L.proj w) := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := SpectralFilter.exists_projection_of_commute Finset.univ
    (Pv := L.proj) (fun w ↦ isHermitian_fixedProjection) (fun w ↦ fixedProjection_mul_self)
    L.commute_proj
  refine ⟨P, h1, h2, fun A hA ↦ h3 A fun w _ ↦
    commute_fixedProjection (L.conjTranspose_mem w) (hA w), fun ψ hψ ↦ ?_, fun ψ u hu ↦ ?_, h6⟩
  · apply WithLp.ofLp_injective 2
    exact h4 _ fun w _ ↦ congrArg WithLp.ofLp (proj_apply hψ w)
  · obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hu
    rw [← toEuclideanLin_mul_apply, ← h5 w (Finset.mem_univ w), ← Matrix.mul_assoc, proj,
      mul_fixedProjection hw]

end LocalSymmetry

end ManyBody

namespace Entropy

open ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} {W : Type*}

/-- **The cost of a local symmetry on a region, from the classes of the configurations at the
boundary.** Let `Ω` be invariant under the local symmetry `L`, let `X` be a region, and `c` a
function on the configurations of `X`. Let every member with sites outside of `X` have matrix
elements between configurations of the same class only. Then the cost of the symmetry on `X` is at
most the mean, in the state `Ω`, of the logarithm of the number of configurations of `X` in the
class. -/
theorem hasInvariantPins_of_class (L : LocalSymmetry (fun v ↦ Fin (n v)) W)
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩG : L.toOnsite.IsInvariantVector Ω)
    (X : Finset V) {γ : Type*} [DecidableEq γ] (c : RegionConfig (fun v ↦ Fin (n v)) X → γ)
    (hc : ∀ w, ¬L.region w ⊆ X → ∀ u ∈ L.carrier w, ∀ σ τ : ∀ v, Fin (n v),
      c (fun v ↦ σ v) ≠ c (fun v ↦ τ v) → u σ τ = 0) :
    HasInvariantPins L.toOnsite Ω X (∑ σ, ‖Ω σ‖ ^ 2 *
      Real.log (Finset.univ.filter fun y ↦ c y = c fun v ↦ σ v).card) := by
  classical
  -- the members inside of `X`
  set s : Set (Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ) :=
    {u | ∃ w, L.region w ⊆ X ∧ u ∈ L.carrier w} with hs
  have hsstar : ∀ u ∈ s, uᴴ ∈ s := fun u ⟨w, hw, hu⟩ ↦ ⟨w, hw, L.conjTranspose_mem w u hu⟩
  have hsX : fixedProjection s ∈ supportedOperators (fun v ↦ Fin (n v)) X :=
    mem_supportedOperators_iff_forall_commute.2 fun B hB ↦
      (commute_fixedProjection hsstar fun u ⟨w, hw, hu⟩ ↦
        (commute_of_mem_supportedOperators_of_disjoint (supportedOperators_mono hw (L.mem w u hu))
          hB disjoint_compl_right).symm).symm
  obtain ⟨Q, hQ⟩ := exists_eq_place_of_mem_supportedOperators hsX
  rcases isEmpty_or_nonempty (∀ v, Fin (n v)) with h0 | ⟨⟨σ₀⟩⟩
  · -- there is no configuration
    have h1 := hasInvariantPins_of_projections (G := L.toOnsite) (X := X) hΩG (Q := 1)
      isHermitian_one (Matrix.one_mul _) (J := Unit) (q := fun _ ↦ 1) (fun _ ↦ isHermitian_one)
      (fun _ ↦ Matrix.one_mul 1) (by simp) fun _ _ _ ↦ Subsingleton.elim _ _
    refine h1.mono (le_of_eq ?_)
    have h2 : Ω = 0 := Subsingleton.elim _ _
    simp [trace_regionState, h2]
  have : ∀ v, Nonempty (Fin (n v)) := fun v ↦ ⟨σ₀ v⟩
  have hQh : Q.IsHermitian := place_injective (X := fun v ↦ Fin (n v)) X (by
    rw [place_conjTranspose, ← hQ, isHermitian_fixedProjection.eq])
  have hΩs : toEuclideanLin (fixedProjection s) Ω = Ω :=
    fixedProjection_apply_of_mem fun u ⟨w, _, hu⟩ ↦ hΩG u (Set.mem_iUnion.2 ⟨w, hu⟩)
  have hQρ : Q * regionState Ω X = regionState Ω X := by
    refine eq_of_forall_trace_mul_eq fun A ↦ ?_
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ← inner_place, ← inner_place,
      place_mul, ← hQ, toEuclideanLin_mul_apply, hΩs]
  set C := Finset.univ.image c
  let q : C → Matrix (RegionConfig (fun v ↦ Fin (n v)) X) (RegionConfig (fun v ↦ Fin (n v)) X) ℂ :=
    fun j ↦ diagonal fun y ↦ if c y = j then 1 else 0
  have hsum : ∀ f : RegionConfig (fun v ↦ Fin (n v)) X → C → ℂ,
      ∀ y, ∑ j : C, (if c y = j then f y j else 0) =
        f y ⟨c y, Finset.mem_image_of_mem c (Finset.mem_univ y)⟩ := fun f y ↦ by
    rw [Finset.sum_eq_single (⟨c y, Finset.mem_image_of_mem c (Finset.mem_univ y)⟩ : C)]
    · simp
    · intro j _ hj
      rw [ite_eq_right fun h ↦ hj (Subtype.ext h.symm)]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hrank : ∀ j : C, (q j).rank = (Finset.univ.filter fun y ↦ c y = j).card := fun j ↦ by
    rw [rank_diagonal, Fintype.card_subtype]
    congr 1
    ext y
    by_cases h : c y = j <;> simp [h]
  have hpin := hasInvariantPins_of_projections (G := L.toOnsite) (X := X) hΩG hQh hQρ (q := q)
    (fun j ↦ isHermitian_diagonal_of_self_adjoint _ (by
      ext y; by_cases h : c y = j <;> simp [h]))
    (fun j ↦ by
      rw [diagonal_mul_diagonal]
      congr 1
      funext y
      by_cases h : c y = j <;> simp [h])
    (by
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab
        simp only [q, diagonal_apply_eq, Matrix.one_apply_eq]
        exact hsum (fun _ _ ↦ 1) a
      · simp [q, diagonal_apply_ne _ hab, Matrix.one_apply_ne hab])
    (fun j u hu ↦ by
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hu
      rw [place_mul, place_mul, ← hQ]
      by_cases hwX : L.region w ⊆ X
      · -- the members inside of `X`
        have hus : u ∈ s := ⟨w, hwX, hw⟩
        have h1 : u * fixedProjection s = fixedProjection s := mul_fixedProjection hus
        have h2 : fixedProjection s * u = fixedProjection s := by
          have := congrArg conjTranspose (mul_fixedProjection (hsstar u hus))
          rwa [conjTranspose_mul, conjTranspose_conjTranspose,
            isHermitian_fixedProjection.eq] at this
        change u * _ = _ * u
        rw [Matrix.mul_assoc _ _ u, h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]
      · -- the members at the boundary
        have h1 : Commute u (fixedProjection s) := commute_fixedProjection hsstar
          fun u' ⟨w', hw', hu'⟩ ↦ L.commute w w' (fun h ↦ hwX (h ▸ hw')) u hw u' hu'
        have h2 : Commute u (place X (q j)) := by
          have h3 : place X (q j) = diagonal fun σ : ∀ v, Fin (n v) ↦
              if c (fun v ↦ σ v) = j then (1 : ℂ) else 0 := by
            refine Matrix.ext_of_mulVec_single fun σ ↦ ?_
            funext τ
            rw [place_diagonal_mulVec, mulVec_diagonal]
          rw [h3]
          ext σ τ
          rw [mul_diagonal, diagonal_mul]
          by_cases h4 : c (fun v ↦ σ v) = c fun v ↦ τ v
          · rw [h4, mul_comm]
          · rw [hc w hwX u hw σ τ h4, zero_mul, mul_zero]
        exact (h1.mul_right h2).mul_right h1)
  refine hpin.mono (le_of_eq ?_)
  -- the mean of the logarithm
  have h1 : ∀ j : C, ((regionState Ω X * q j).trace).re =
      ∑ σ, ‖Ω σ‖ ^ 2 * if c (fun v ↦ σ v) = j then 1 else 0 := fun j ↦ by
    rw [← inner_place, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change ((place X (q j) *ᵥ WithLp.ofLp Ω) σ * star (Ω σ)).re = _
    rw [place_diagonal_mulVec]
    by_cases h : c (fun v ↦ σ v) = j
    · rw [ite_eq_left h, ite_eq_left h, one_mul, mul_one, Complex.star_def, Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · rw [ite_eq_right h, ite_eq_right h]
      simp
  simp only [h1, hrank, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_eq_single (⟨c fun v ↦ σ v, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩ : C)]
  · simp
  · intro j _ hj
    rw [ite_eq_right fun h ↦ hj (Subtype.ext h.symm), mul_zero, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

end Entropy

end
