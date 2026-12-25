/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.InvariantProjection
import LGTLean.States.PEPS.PlanarApproximation
import LGTLean.States.PEPS.SubvolumeGauge

/-!
# Gauge-invariant projected entangled pair states near a gauge-invariant state

Let `Ω` be a normalized state on the links of the `L × L` square lattice, invariant under operators
`Θ x g` on the links at the vertex `x`, such as the gauge transformations at `x`. Let these
commute for different vertices, be closed under the adjoint, and commute with the cutoff of the
links to a finite set `s` of states. If a projected entangled pair state with bond dimensions at
most `b`, on the states in `s`, is within `ε < 1` of `Ω`, then **a projected entangled pair state
that is invariant under all `Θ x g`, with bond dimensions at most `|s|⁴ b`, is within `2 ε` of
`Ω`** (`LGT.PlanarLinks.HasNearbyPEPS.exists_invariant`).

*Proof.* The projection onto the invariant vectors is the product of the projections for the single
vertices. The links at a vertex `x` belong to `x` and to the vertices on the left and below, so
that the projection for `x` multiplies the bond dimensions of the two edges from `x` to these
vertices by the square of the number `|s|²` of states at a vertex
(`LGT.PEPS.exists_invariant_tensor`). An edge is used for one vertex `x` only. The projection does
not increase the distance from `Ω`, and normalizing at most doubles it.

The number `|s|⁴` is not optimal: the operators act on one of the two links of a neighbor only, so
that `|s|²` would do.
-/

open ManyBody Matrix LGT.FluxTail LGT.LocalCutoff LGT.PEPS TNLean.PEPS TNLean.PEPS.Approximation
open scoped lp InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-! ### Operators that commute with a cutoff -/

section Compression

variable {X I : Type*} {e : I ↪ X}

theorem boxRestr_apply_boxIncl [Fintype I] (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    (v : EuclideanSpace ℂ I) :
    WithLp.ofLp (boxRestr e (O (boxIncl e v))) = compressMatrix e O *ᵥ WithLp.ofLp v := by
  classical
  funext i
  have h1 := toEuclideanLin_boxMatrix (e := e) (d := fun _ ↦ 0) (T := O) v i
  rw [boxMatrix_eq_add_compressMatrix] at h1
  simp only [Complex.ofReal_zero, zero_mul, zero_add, diagonal_zero] at h1
  exact h1.symm

/-- An operator that commutes with the cutoff acts on the box through its matrix. -/
theorem apply_boxIncl_of_cut [Fintype I] {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hO : ∀ ψ, cut (Set.range e) (O ψ) = O (cut (Set.range e) ψ)) (v : EuclideanSpace ℂ I) :
    O (boxIncl e v) = boxIncl e (WithLp.toLp 2 (compressMatrix e O *ᵥ WithLp.ofLp v)) := by
  have h1 : cut (Set.range e) (boxIncl e v) = boxIncl e v := by
    rw [← boxIncl_boxRestr]
    congr 1
    ext i
    simp
  have h2 := hO (boxIncl e v)
  rw [h1, ← boxIncl_boxRestr] at h2
  rw [← h2, ← boxRestr_apply_boxIncl]

theorem conjTranspose_compressMatrix (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    (compressMatrix e O)ᴴ = compressMatrix e (ContinuousLinearMap.adjoint O) := by
  classical
  ext i j
  rw [conjTranspose_apply, compressMatrix_apply, compressMatrix_apply, ← inner_ketL2,
    ← inner_ketL2, ContinuousLinearMap.adjoint_inner_right, Complex.star_def, inner_conj_symm]

/-- The compressions of two commuting operators that commute with the cutoff commute. -/
theorem commute_compressMatrix [Fintype I] {O O' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hO : ∀ ψ, cut (Set.range e) (O ψ) = O (cut (Set.range e) ψ))
    (hO' : ∀ ψ, cut (Set.range e) (O' ψ) = O' (cut (Set.range e) ψ)) (h : Commute O O') :
    Commute (compressMatrix e O) (compressMatrix e O') := by
  classical
  refine ext_of_mulVec_single fun i ↦ ?_
  have h1 (v : EuclideanSpace ℂ I) :
      WithLp.toLp 2 ((compressMatrix e O * compressMatrix e O') *ᵥ WithLp.ofLp v) =
        WithLp.toLp 2 ((compressMatrix e O' * compressMatrix e O) *ᵥ WithLp.ofLp v) := by
    refine (boxIncl e).injective ?_
    have h2 := congrArg (fun F : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ F (boxIncl e v)) h.eq
    simp only [mul_apply_eq_comp] at h2
    rw [apply_boxIncl_of_cut hO', apply_boxIncl_of_cut hO, apply_boxIncl_of_cut hO,
      apply_boxIncl_of_cut hO'] at h2
    simpa only [mulVec_mulVec] using h2
  exact congrArg WithLp.ofLp (h1 (WithLp.toLp 2 (Pi.single i 1)))

/-- **The distance from a state is that from its part on the box and the weight outside.** -/
theorem norm_sub_boxIncl_sq [Fintype I] (Ω : ℓ²(X, ℂ)) (v : EuclideanSpace ℂ I) :
    ‖Ω - boxIncl e v‖ ^ 2 =
      ‖Ω - boxIncl e (boxRestr e Ω)‖ ^ 2 + ‖boxRestr e Ω - v‖ ^ 2 := by
  have h1 : Ω - boxIncl e v = (Ω - boxIncl e (boxRestr e Ω)) + boxIncl e (boxRestr e Ω - v) := by
    rw [map_sub]
    abel
  have h2 : boxRestr e (Ω - boxIncl e (boxRestr e Ω)) = 0 := by
    ext i
    change (Ω - boxIncl e (boxRestr e Ω)) (e i) = 0
    rw [lp.coeFn_sub, Pi.sub_apply, boxIncl_apply_self, boxRestr_apply, sub_self]
  have h3 : ⟪Ω - boxIncl e (boxRestr e Ω), boxIncl e (boxRestr e Ω - v)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_boxIncl, h2, inner_zero_right, map_zero]
  rw [h1, ← (boxIncl e).norm_map (boxRestr e Ω - v), sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ h3

end Compression

/-! ### The links at a vertex -/

namespace PlanarLinks

variable {L : ℕ}

/-- The vertex of the tensor network at which the gauge transformation at `x` is applied. -/
def hub (hL : 0 < L) (x : Fin (L + 1) × Fin (L + 1)) : SquareLatticeVertex L L :=
  (⟨min x.1 (L - 1), by omega⟩, ⟨min x.2 (L - 1), by omega⟩)

/-- The other vertices that carry a link at `x`. -/
def wings (hL : 0 < L) (x : Fin (L + 1) × Fin (L + 1)) : Finset (SquareLatticeVertex L L) :=
  Finset.univ.filter fun u ↦ u ≠ hub hL x ∧ rectangleSiteEquiv L L u ∈ vertices (vertexStar x)

theorem adj_hub_of_mem_wings (hL : 0 < L) {x : Fin (L + 1) × Fin (L + 1)}
    {u : SquareLatticeVertex L L} (hu : u ∈ wings hL x) :
    (squareLatticeGraph L L).Adj (hub hL x) u := by
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hu
  rw [mem_vertices_star] at h2
  have h3 := u.1.isLt
  have h4 := u.2.isLt
  have h5 : ¬((u.1 : ℕ) = min (x.1 : ℕ) (L - 1) ∧ (u.2 : ℕ) = min (x.2 : ℕ) (L - 1)) := fun h ↦
    h1 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  rw [squareLatticeGraph_adj]
  unfold squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor
  simp only [hub, Fin.ext_iff]
  omega

/-- A vertex with wings is the point `x` itself, and a wing has a smaller sum of coordinates. -/
theorem coord_of_mem_wings (hL : 0 < L) {x : Fin (L + 1) × Fin (L + 1)}
    {u : SquareLatticeVertex L L} (hu : u ∈ wings hL x) :
    ((hub hL x).1 : ℕ) = x.1 ∧ ((hub hL x).2 : ℕ) = x.2 ∧
      (u.1 : ℕ) + u.2 + 1 = (x.1 : ℕ) + x.2 := by
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hu
  rw [mem_vertices_star] at h2
  have h3 := u.1.isLt
  have h4 := u.2.isLt
  have h5 : ¬((u.1 : ℕ) = min (x.1 : ℕ) (L - 1) ∧ (u.2 : ℕ) = min (x.2 : ℕ) (L - 1)) := fun h ↦
    h1 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  simp only [hub]
  omega

theorem mem_insert_hub_wings (hL : 0 < L) {x : Fin (L + 1) × Fin (L + 1)}
    {u : SquareLatticeVertex L L} (hu : rectangleSiteEquiv L L u ∈ vertices (vertexStar x)) :
    u ∈ insert (hub hL x) (wings hL x) := by
  by_cases h : u = hub hL x
  · exact Finset.mem_insert.2 (Or.inl h)
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hu⟩)

/-- **An edge is used for one vertex `x` only.** -/
theorem eq_of_isSpoke (hL : 0 < L) {x y : Fin (L + 1) × Fin (L + 1)}
    {e : Edge (squareLatticeGraph L L)} (hx : IsSpoke (hub hL x) (wings hL x) e)
    (hy : IsSpoke (hub hL y) (wings hL y) e) : x = y := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  · obtain ⟨a1, a2, a3⟩ := coord_of_mem_wings hL h2
    obtain ⟨b1, b2, b3⟩ := coord_of_mem_wings hL h4
    rw [← h1] at a1 a2
    rw [← h3] at b1 b2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem prod_spokeDim_le (hL : 0 < L) {d : ℕ} (hd : 0 < d) (e : Edge (squareLatticeGraph L L)) :
    ∏ x, spokeDim d (hub hL x) (wings hL x) e ≤ d ^ 2 := by
  classical
  by_cases h : ∃ x, IsSpoke (hub hL x) (wings hL x) e
  · obtain ⟨x, hx⟩ := h
    rw [Finset.prod_eq_single x fun y _ hy ↦
      spokeDim_of_not_isSpoke fun h ↦ hy (eq_of_isSpoke hL h hx), spokeDim_of_isSpoke hx, sq]
    exact fun h ↦ (h (Finset.mem_univ x)).elim
  · push Not at h
    rw [Finset.prod_eq_one fun x _ ↦ spokeDim_of_not_isSpoke (h x)]
    exact Nat.one_le_pow _ _ hd

/-! ### The approximation -/

/-- An operator on the links at a vertex, as one on the vertices of the network. -/
theorem reindex_blockEquiv_mem {K : Type} [Fintype K] [DecidableEq K] (hL : 0 < L)
    {x : Fin (L + 1) × Fin (L + 1)}
    {M : Matrix (Config fun _ : Link L ↦ K) (Config fun _ : Link L ↦ K) ℂ}
    (hM : M ∈ supportedOperators (fun _ : Link L ↦ K) (vertexStar x)) :
    reindex (blockEquiv L K) (blockEquiv L K) M ∈
      supportedOperators (fun _ : SquareLatticeVertex L L ↦ Fin (Fintype.card K ^ 2))
        (insert (hub hL x) (wings hL x)) := by
  have h1 := reindex_siteConfigurationEquiv_mem_supportedOperators
    (X' := fun _ : SquareLatticeVertex L L ↦ Fin (Fintype.card K ^ 2))
    (D' := (vertices (vertexStar x)).map (rectangleSiteEquiv L L).symm.toEmbedding)
    (rectangleSiteEquiv L L).symm (fun _ ↦ Equiv.refl _) (fun v ↦ by simp)
    (reindex_mem_supportedOperators hM)
  have h2 : reindex (blockEquiv L K) (blockEquiv L K) M =
      reindex (siteConfigurationEquiv (X' := fun _ : SquareLatticeVertex L L ↦
          Fin (Fintype.card K ^ 2)) (rectangleSiteEquiv L L).symm fun _ ↦ Equiv.refl _)
        (siteConfigurationEquiv (X' := fun _ : SquareLatticeVertex L L ↦
          Fin (Fintype.card K ^ 2)) (rectangleSiteEquiv L L).symm fun _ ↦ Equiv.refl _)
        (reindex (planeEquiv L K) (planeEquiv L K) M) := by
    have h3 (τ : SquareLatticeVertex L L → Fin (Fintype.card K ^ 2)) : (blockEquiv L K).symm τ =
        (planeEquiv L K).symm ((siteConfigurationEquiv (X' := fun _ : SquareLatticeVertex L L ↦
          Fin (Fintype.card K ^ 2)) (rectangleSiteEquiv L L).symm fun _ ↦ Equiv.refl _).symm τ) :=
        by
      funext e
      rw [planeEquiv_symm_apply, siteConfigurationEquiv_symm_apply, Equiv.symm_apply_apply]
      rfl
    ext τ τ'
    change M ((blockEquiv L K).symm τ) ((blockEquiv L K).symm τ') = _
    rw [h3, h3]
    rfl
  rw [h2]
  refine supportedOperators_mono (fun u hu ↦ ?_) h1
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hu
  exact mem_insert_hub_wings hL (by simpa using hv)

/-- **A gauge-invariant projected entangled pair state near a gauge-invariant state.** Let `Θ x g`
be bounded operators on the links at the vertices `x` that commute for different vertices, are
closed under the adjoint for every `x`, and commute with the cutoff of the links to the states in
`s`. Let `Ω` be a normalized vector that they leave invariant. If a multiple of a projected
entangled pair state on the states in `s` with bond dimensions at most `A L^c` is a unit vector
within `ε < 1` of `Ω`, then there is a multiple `χ` of one with bond dimensions at most
`|s|⁴ A L^c` that is a unit vector within `2 ε` of `Ω` and **invariant under all `Θ x g`**. -/
theorem _root_.LGT.LocalCutoff.HasNearbyPEPS.exists_invariant {κ : Type} {γ : Type*} [DecidableEq κ]
    (hL : 0 < L) {s : Finset κ} {A c ε : ℝ} {Ω : ConfigL2 (Link L) κ}
    (h : HasNearbyPEPS s A c ε Ω) (hΩ : ‖Ω‖ = 1) (hε : ε < 1)
    {Θ : Fin (L + 1) × Fin (L + 1) → γ → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ}
    (hmem : ∀ x g, Θ x g ∈ (configNet (Link L) κ).region (vertexStar x))
    (hadj : ∀ x g, ∃ g', ContinuousLinearMap.adjoint (Θ x g) = Θ x g')
    (hcomm : ∀ x y, x ≠ y → ∀ g g', Commute (Θ x g) (Θ y g'))
    (hcut : ∀ x g ψ, cut (Set.range (boxConfig fun _ : Link L ↦ s)) (Θ x g ψ) =
      Θ x g (cut (Set.range (boxConfig fun _ : Link L ↦ s)) ψ))
    (hinv : ∀ x g, Θ x g Ω = Ω) :
    ∃ (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ ↥s))
      (B : Tensor (squareLatticeGraph L L) (Fintype.card ↥s ^ 2)) (z : ℂ), ‖χ‖ = 1 ∧
      ‖Ω - boxIncl (boxConfig fun _ : Link L ↦ s) χ‖ ≤ 2 * ε ∧ blockVector χ = z • pepsVector B ∧
      (∀ e, 0 < B.bondDim e) ∧
      (∀ e, (B.bondDim e : ℝ) ≤ (Fintype.card ↥s : ℝ) ^ 4 * A * (L : ℝ) ^ c) ∧
      ∀ x g, Θ x g (boxIncl (boxConfig fun _ : Link L ↦ s) χ) =
        boxIncl (boxConfig fun _ : Link L ↦ s) χ := by
  classical
  obtain ⟨χ, B, z, hχ, hd, hB, hB1, hB2⟩ := h
  set j := boxConfig fun _ : Link L ↦ s with hj
  -- there is a state of a link
  have hcard : 0 < Fintype.card ↥s := by
    by_contra h1
    have h2 : IsEmpty ↥s := Fintype.card_eq_zero_iff.1 (by omega)
    have h3 : IsEmpty (Config fun _ : Link L ↦ ↥s) :=
      ⟨fun x ↦ h2.false (x ((⟨0, hL⟩, ⟨0, hL⟩), 0))⟩
    have h4 : χ = 0 := Subsingleton.elim _ _
    rw [h4, norm_zero] at hχ
    exact zero_ne_one hχ
  have hq : 0 < Fintype.card ↥s ^ 2 := pow_pos hcard 2
  have _ : NeZero (Fintype.card ↥s ^ 2) := ⟨hq.ne'⟩
  let φ := blockEquiv L ↥s
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ φ
  let C (x : Fin (L + 1) × Fin (L + 1)) (g : γ) := compressMatrix j (Θ x g)
  have hUapply (v : EuclideanSpace ℂ (Config fun _ : Link L ↦ ↥s)) (x) (g : γ) :
      reindex φ φ (C x g) *ᵥ WithLp.ofLp (U v) =
        WithLp.ofLp (U (WithLp.toLp 2 (C x g *ᵥ WithLp.ofLp v))) := by
    funext τ
    change (reindex φ φ (C x g) *ᵥ (WithLp.ofLp v ∘ φ.symm)) τ = (C x g *ᵥ WithLp.ofLp v) (φ.symm τ)
    rw [reindex_apply, submatrix_mulVec_equiv]
    simp [Function.comp_def]
  -- the part of `Ω` on the box is invariant
  set ω := boxRestr j Ω with hω
  have hωinv (x) (g : γ) : WithLp.toLp 2 (C x g *ᵥ WithLp.ofLp ω) = ω := by
    refine (boxIncl j).injective ?_
    rw [← apply_boxIncl_of_cut (hcut x g), hω, boxIncl_boxRestr, ← hcut, hinv]
  obtain ⟨B', hB'1, hB'2, hB'3⟩ := exists_invariant_tensor (G := squareLatticeGraph L L)
    (hub hL) (wings hL) (fun x u hu ↦ adj_hub_of_mem_wings hL hu)
    (fun x g ↦ reindex φ φ (C x g))
    (fun x g ↦ reindex_blockEquiv_mem hL (compressMatrix_boxConfig_mem (hmem x g) _))
    (fun x g ↦ by
      obtain ⟨g', hg'⟩ := hadj x g
      refine ⟨g', ?_⟩
      rw [conjTranspose_reindex]
      change reindex φ φ (compressMatrix j (Θ x g))ᴴ = _
      rw [conjTranspose_compressMatrix, hg'])
    (fun x y hxy g g' ↦ by
      have h1 := (commute_compressMatrix (e := j) (hcut x g) (hcut y g') (hcomm x y hxy g g')).eq
      change reindex φ φ (C x g) * reindex φ φ (C y g') =
        reindex φ φ (C y g') * reindex φ φ (C x g)
      rw [reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, h1])
    B z (ω := WithLp.ofLp (U ω)) (fun x g ↦ by rw [hUapply, hωinv])
  -- the invariant vector on the links
  set χ' := U.symm (WithLp.toLp 2 (z • stateCoeff B')) with hχ'
  have hUχ' : U χ' = WithLp.toLp 2 (z • stateCoeff B') := U.apply_symm_apply _
  have hUχ : U χ = WithLp.toLp 2 (z • stateCoeff B) := hB
  have hdist : ‖ω - χ'‖ ≤ ‖ω - χ‖ := by
    rw [← U.norm_map, ← U.norm_map (ω - χ), map_sub, map_sub, hUχ', hUχ]
    exact hB'3
  have hd' : ‖Ω - boxIncl j χ'‖ ≤ ε := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) hd
    rw [norm_sub_boxIncl_sq, norm_sub_boxIncl_sq Ω χ]
    have := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    linarith
  have hinv' (x) (g : γ) : Θ x g (boxIncl j χ') = boxIncl j χ' := by
    rw [apply_boxIncl_of_cut (hcut x g)]
    congr 1
    refine U.injective ?_
    refine WithLp.ofLp_injective 2 ?_
    change WithLp.ofLp (U (WithLp.toLp 2 (C x g *ᵥ WithLp.ofLp χ'))) = _
    rw [← hUapply, hUχ']
    exact hB'2 x g
  have hne : boxIncl j χ' ≠ 0 := fun h0 ↦ by
    rw [h0, sub_zero, hΩ] at hd'
    linarith
  have hnorm : ‖boxIncl j χ'‖ = ‖χ'‖ := (boxIncl j).norm_map χ'
  have hne' : χ' ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
  refine ⟨(‖χ'‖ : ℂ)⁻¹ • χ', B', (‖χ'‖ : ℂ)⁻¹ * z, norm_smul_inv_norm (𝕜 := ℂ) hne', ?_, ?_,
    fun e ↦ ?_, fun e ↦ ?_, fun x g ↦ ?_⟩
  · have h1 := norm_inv_norm_smul_sub_le_two_mul hΩ hne
    rw [hnorm, ← map_smul, norm_sub_rev, norm_sub_rev _ Ω] at h1
    linarith
  · change U _ = _
    rw [map_smul, hUχ', mul_smul]
    rfl
  · rw [hB'1]
    exact Nat.mul_pos (hB1 e) (Finset.prod_pos fun x _ ↦ spokeDim_pos _ _ _)
  · rw [hB'1, Nat.cast_mul]
    have h1 : ((∏ x, spokeDim (Fintype.card ↥s ^ 2) (hub hL x) (wings hL x) e : ℕ) : ℝ) ≤
        (Fintype.card ↥s : ℝ) ^ 4 := by
      have h2 := prod_spokeDim_le hL hq e
      rw [← pow_mul] at h2
      exact_mod_cast h2
    calc _ ≤ (A * (L : ℝ) ^ c) * (Fintype.card ↥s : ℝ) ^ 4 :=
          mul_le_mul (hB2 e) h1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hB2 e))
      _ = _ := by ring
  · rw [map_smul, map_smul, hinv']

end PlanarLinks

end LGT

end
