/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.PaddedSites
import LGTLean.Reduction.BoxCompression
import LGTLean.States.PEPS.InvariantProjection

/-!
# Invariant projected entangled pair states for sites with positions

Let the sites `e ∈ 𝔼` have positions at the vertices of a graph, at most `b` at a vertex, and any
set `κ` of states. Let `Ω` be a normalized state that is invariant under operators `Θ i g`, such as
the gauge transformations at the vertex `i` of a lattice, where `Θ i g` acts on sites at a vertex
`h i` and at some of its neighbors. Let these operators commute for different `i`, be closed under
the adjoint, and commute with the cutoff of the sites to a finite set `s` of states. Let further
every site `e` of `Ω` be in a set `good e` of states, which the `Θ i g` preserve.

If a projected entangled pair state on the states in `s` is within `δ < 1` of `Ω`, then **a
projected entangled pair state that is invariant under all `Θ i g`, with every site `e` in
`good e`, is within `δ` of `Ω`** (`LGT.PEPS.exists_invariant_of_near`). The bond dimension of an
edge is multiplied by `|s|^(2 b)` for every `i` such that the edge is between `h i` and one of
the neighbors.

*Proof.* The number of states of the sites at a vertex is made `|s|^b` for every vertex by idle
factors. The restriction to the idle state and to the states in `good e` is an operator on a single
vertex, which changes no bond dimension, and the projection onto the invariant vectors is treated in
`LGT.PEPS.exists_invariant_tensor`. A projection that leaves `Ω` invariant does not change the
inner product with `Ω` and does not increase the length, so that normalizing brings the vector
closer to `Ω`.

The statement mentions no gauge theory.
-/

open ManyBody Matrix LGT.FluxTail LGT.ProductTerms TNLean.PEPS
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

namespace PEPS

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### New labels -/

/-- The tensor with new labels of the states of the vertices. -/
def relabelTensor {q : ℕ} (π : V → Equiv.Perm (Fin q)) (A : Tensor G q) : Tensor G q where
  bondDim := A.bondDim
  component v η t := A.component v η (π v t)

theorem stateCoeff_relabelTensor {q : ℕ} (π : V → Equiv.Perm (Fin q)) (A : Tensor G q)
    (x : V → Fin q) : stateCoeff (relabelTensor π A) x = stateCoeff A fun v ↦ π v (x v) := rfl

theorem norm_comp_perm {q : ℕ} (π : V → Equiv.Perm (Fin q)) (f : (V → Fin q) → ℂ) :
    ‖WithLp.toLp 2 fun x : V → Fin q ↦ f fun v ↦ π v (x v)‖ = ‖WithLp.toLp 2 f‖ :=
  LinearIsometryEquiv.norm_map (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.piCongrRight fun v ↦ (π v).symm)) (WithLp.toLp 2 f)

/-! ### The invariant network -/

variable {𝔼 κ I : Type*} {γ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype I]

/-- The projection onto the vectors that are invariant under operators `C i g` on the sites, and
that vanish unless all sites are in the sets `good e` and all idle factors in the state `0`. -/
theorem exists_invariant_labels {vtx : 𝔼 → V} {b : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    [Nonempty K] (hb : ∀ v, Fintype.card {e // vtx e = v} ≤ b) {good : 𝔼 → K → Prop}
    {S : I → Finset 𝔼} (h : I → V) (N : I → Finset V) (hN : ∀ i, ∀ w ∈ N i, G.Adj (h i) w)
    (hS : ∀ i, ∀ e ∈ S i, vtx e ∈ insert (h i) (N i))
    {C : I → γ → Matrix (Config fun _ : 𝔼 ↦ K) (Config fun _ : 𝔼 ↦ K) ℂ}
    (hmem : ∀ i g, C i g ∈ supportedOperators (fun _ : 𝔼 ↦ K) (S i))
    (hadj : ∀ i g, ∃ g', (C i g)ᴴ = C i g')
    (hcomm : ∀ i i', i ≠ i' → ∀ g g', Commute (C i g) (C i' g'))
    (hpres : ∀ i g k k', C i g k k' ≠ 0 → ∀ e, good e (k e) ↔ good e (k' e))
    (A : Tensor G (Fintype.card K ^ b)) :
    ∃ B : Tensor G (Fintype.card K ^ b),
      (∀ e, B.bondDim e = A.bondDim e * ∏ i, spokeDim (Fintype.card K ^ b) (h i) (N i) e) ∧
      (∀ i g, siteOp (groupDim_mul_idleDim (K := K) hb) (C i g) *ᵥ stateCoeff B = stateCoeff B) ∧
      (∀ v, labelProj (groupDim_mul_idleDim (K := K) hb) good v *ᵥ stateCoeff B = stateCoeff B) ∧
      ‖WithLp.toLp 2 (stateCoeff B)‖ ≤ ‖WithLp.toLp 2 (stateCoeff A)‖ ∧
      ∀ ω, (∀ i g, siteOp (groupDim_mul_idleDim (K := K) hb) (C i g) *ᵥ ω = ω) →
        (∀ v, labelProj (groupDim_mul_idleDim (K := K) hb) good v *ᵥ ω = ω) →
        star ω ⬝ᵥ stateCoeff B = star ω ⬝ᵥ stateCoeff A := by
  classical
  have _ : NeZero (Fintype.card K ^ b) := ⟨(pow_pos Fintype.card_pos _).ne'⟩
  obtain ⟨B, h1, h2, h3, h4, -⟩ := exists_invariant_tensor (G := G) h N hN
    (fun i g ↦ siteOp (groupDim_mul_idleDim (K := K) hb) (C i g))
    (fun i g ↦ siteOp_mem _ (hS i) (hmem i g))
    (fun i g ↦ by
      obtain ⟨g', hg'⟩ := hadj i g
      exact ⟨g', by rw [conjTranspose_siteOp, hg']⟩)
    (fun i i' hne g g' ↦ commute_siteOp _ (hcomm i i' hne g g')) A
  obtain ⟨B', h1', h2', h3', h4', h5'⟩ := exists_invariant_tensor (G := G)
    (γ := fun _ : V ↦ Unit) id (fun _ ↦ ∅) (by simp)
    (fun v _ ↦ labelProj (groupDim_mul_idleDim (K := K) hb) good v)
    (fun v _ ↦ labelProj_mem _ v) (fun v g ↦ ⟨g, conjTranspose_labelProj _ v⟩)
    (fun v v' _ _ _ ↦ commute_labelProj _ v v') B
  refine ⟨B', fun e ↦ ?_, fun i g ↦ h5' _ (fun v _ ↦ commute_siteOp_labelProj _ (hpres i g) v)
    (h2 i g), fun v ↦ h2' v (), h3'.trans h3, fun ω hω hω' ↦ ?_⟩
  · rw [h1', h1, Finset.prod_eq_one (s := Finset.univ) (f := fun v : V ↦ spokeDim _ (id v) ∅ e)
      fun v _ ↦ spokeDim_of_not_isSpoke fun h0 ↦ by simp [IsSpoke] at h0, mul_one]
  · rw [h4' ω fun v _ ↦ hω' v, h4 ω hω]

/-- Normalizing a vector `χ'` with `‖χ'‖ ≤ 1` whose inner product with `ω` is that of a unit vector
near `ω`, for `ω` the part of the unit vector `Ω` on the box. -/
theorem norm_sub_boxIncl_normalize_le {X F : Type*} [Fintype F] {e : F ↪ X} {Ω : ℓ²(X, ℂ)}
    (hΩ : ‖Ω‖ = 1) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ωv φ u : H}
    {Φ χ' : EuclideanSpace ℂ F} {δ₁ δ₂ : ℝ} (hωv : ‖ωv‖ = ‖boxRestr e Ω‖)
    (hφ : ‖ωv - φ‖ = ‖boxRestr e Ω - Φ‖) (hu : ‖u‖ = 1) (h₁ : ‖Ω - boxIncl e Φ‖ ≤ δ₁)
    (h₂ : ‖φ - u‖ ≤ δ₂) (hδ : δ₁ + δ₂ < 1) (hχ' : ‖χ'‖ ≤ 1)
    (hr : (⟪boxRestr e Ω, χ'⟫_ℂ).re = (⟪ωv, u⟫_ℂ).re) :
    χ' ≠ 0 ∧ ‖Ω - boxIncl e ((‖χ'‖ : ℂ)⁻¹ • χ')‖ ≤ δ₁ + δ₂ := by
  set ω := boxRestr e Ω with hω
  set r := (⟪ωv, u⟫_ℂ).re with hr'
  have hsq (v w : H) : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * (⟪v, w⟫_ℂ).re + ‖w‖ ^ 2 := by
    simpa using @norm_sub_sq ℂ _ _ _ _ v w
  have hsq' (v w : EuclideanSpace ℂ F) :
      ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * (⟪v, w⟫_ℂ).re + ‖w‖ ^ 2 := by
    simpa using @norm_sub_sq ℂ _ _ _ _ v w
  have hωn : 1 = ‖Ω - boxIncl e ω‖ ^ 2 + ‖ω‖ ^ 2 := by
    have := norm_sub_boxIncl_sq (e := e) Ω 0
    rwa [map_zero, sub_zero, sub_zero, hΩ, one_pow] at this
  have hΦ2 := norm_sub_boxIncl_sq (e := e) Ω Φ
  have hdist : ‖ωv - u‖ ≤ ‖ω - Φ‖ + δ₂ := by
    rw [← hφ, ← sub_add_sub_cancel ωv φ u]
    exact (norm_add_le _ _).trans (by gcongr)
  have hδ₂ : 0 ≤ δ₂ := (norm_nonneg _).trans h₂
  have hδ₁ : 0 ≤ δ₁ := (norm_nonneg _).trans h₁
  have hr1 : 2 - 2 * r ≤ (δ₁ + δ₂) ^ 2 := by
    have h3 := hsq ωv u
    rw [hu, hωv, ← hr'] at h3
    have h4 : ‖ω - Φ‖ ≤ δ₁ := by
      refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) h₁
      rw [hΦ2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have h5 : ‖ωv - u‖ ^ 2 ≤ (‖ω - Φ‖ + δ₂) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have h6 : ‖Ω - boxIncl e Φ‖ ^ 2 ≤ δ₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have h7 : ‖ω - Φ‖ * δ₂ ≤ δ₁ * δ₂ := mul_le_mul_of_nonneg_right h4 hδ₂
    rw [hΦ2] at h6
    nlinarith
  have hr0 : 0 < r := by nlinarith
  have hne : χ' ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_right, Complex.zero_re] at hr
    exact hr0.ne hr
  have hn0 : 0 < ‖χ'‖ := norm_pos_iff.2 hne
  refine ⟨hne, le_of_sq_le_sq ?_ (by positivity)⟩
  have h2 : ‖(‖χ'‖ : ℂ)⁻¹ • χ'‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hne
  rw [norm_sub_boxIncl_sq, hsq', h2, inner_smul_right,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, hr]
  have h3 : r ≤ ‖χ'‖⁻¹ * r := le_mul_of_one_le_left hr0.le ((one_le_inv₀ hn0).2 hχ')
  linarith

/-- **An invariant projected entangled pair state near an invariant state.** Let `Ω` be a normalized
vector, invariant under the operators `Θ i g`, with every site `e` in the set `good e`. Let `Θ i g`
act on sites `S i` at the vertex `h i` and at some of its neighbors `N i`, be closed under the
adjoint for every `i`, commute for different `i`, commute with the cutoff to `s`, and have no matrix
element between configurations of which one only has all sites in the sets `good e`, site by site.

Let `Φ` be a vector on the states in `s` within `δ₁` of `Ω`, and let a multiple `z` of the
vector of a tensor network `A` be a unit vector within `δ₂` of `Φ`, `δ₁ + δ₂ < 1`. Then there
is a unit vector `χ` within `δ₁ + δ₂` of `Ω`, invariant under all `Θ i g`, with every site `e` in
`good e`, that is a multiple of the vector of a tensor network `B`. The bond dimensions of `B`
are those of `A`, times `|s|^(2 b)` for every `i` such that the edge is between `h i` and `N i`. -/
theorem exists_invariant_of_near {vtx : 𝔼 → V} {b : ℕ}
    (hb : ∀ v, Fintype.card {e // vtx e = v} ≤ b) {s : Finset κ} [Nonempty ↥s]
    (j : ∀ v, ({e // vtx e = v} → ↥s) ↪ Fin (Fintype.card ↥s ^ b)) {Ω : ConfigL2 𝔼 κ}
    (hΩ : ‖Ω‖ = 1) {good : 𝔼 → κ → Prop} (hgood : ∀ k, Ω k ≠ 0 → ∀ e, good e (k e))
    {S : I → Finset 𝔼} (h : I → V) (N : I → Finset V) (hN : ∀ i, ∀ w ∈ N i, G.Adj (h i) w)
    (hS : ∀ i, ∀ e ∈ S i, vtx e ∈ insert (h i) (N i))
    {Θ : I → γ → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hmem : ∀ i g, Θ i g ∈ (configNet 𝔼 κ).region (S i))
    (hadj : ∀ i g, ∃ g', ContinuousLinearMap.adjoint (Θ i g) = Θ i g')
    (hcomm : ∀ i i', i ≠ i' → ∀ g g', Commute (Θ i g) (Θ i' g'))
    (hcut : ∀ i g ψ, cut (Set.range (boxConfig fun _ : 𝔼 ↦ s)) (Θ i g ψ) =
      Θ i g (cut (Set.range (boxConfig fun _ : 𝔼 ↦ s)) ψ))
    (hpres : ∀ i g k k', Θ i g (ketL2 k') k ≠ 0 → ∀ e, good e (k e) ↔ good e (k' e))
    (hinv : ∀ i g, Θ i g Ω = Ω)
    {Φ : EuclideanSpace ℂ (Config fun _ : 𝔼 ↦ ↥s)} {A : Tensor G (Fintype.card ↥s ^ b)} {z : ℂ}
    (hz : ‖WithLp.toLp 2 (z • stateCoeff A)‖ = 1) {δ₁ δ₂ : ℝ}
    (h₁ : ‖Ω - boxIncl (boxConfig fun _ : 𝔼 ↦ s) Φ‖ ≤ δ₁)
    (h₂ : ‖embedVector j Φ - WithLp.toLp 2 (z • stateCoeff A)‖ ≤ δ₂) (hδ : δ₁ + δ₂ < 1) :
    ∃ (χ : EuclideanSpace ℂ (Config fun _ : 𝔼 ↦ ↥s)) (B : Tensor G (Fintype.card ↥s ^ b))
      (z' : ℂ), ‖χ‖ = 1 ∧ ‖Ω - boxIncl (boxConfig fun _ : 𝔼 ↦ s) χ‖ ≤ δ₁ + δ₂ ∧
      (∀ k, χ k ≠ 0 → ∀ e, good e (k e)) ∧
      embedVector j χ = WithLp.toLp 2 (z' • stateCoeff B) ∧
      (∀ e, B.bondDim e =
        A.bondDim e * ∏ i, spokeDim (Fintype.card ↥s ^ b) (h i) (N i) e) ∧
      ∀ i g, Θ i g (boxIncl (boxConfig fun _ : 𝔼 ↦ s) χ) =
        boxIncl (boxConfig fun _ : 𝔼 ↦ s) χ := by
  classical
  set J := boxConfig fun _ : 𝔼 ↦ s with hJ
  have hq := groupDim_mul_idleDim (K := ↥s) hb
  obtain ⟨π, hπ⟩ := exists_perm_embedVector (X := fun _ : 𝔼 ↦ ↥s) (padLabel hq) j
  have hωinv (i) (g : γ) : WithLp.toLp 2 (compressMatrix J (Θ i g) *ᵥ
      WithLp.ofLp (boxRestr J Ω)) = boxRestr J Ω := by
    refine (boxIncl J).injective ?_
    rw [← apply_boxIncl_of_cut (hcut i g), boxIncl_boxRestr, ← hcut, hinv]
  obtain ⟨B, hB1, hB2, hB2', hB3, hB4⟩ := exists_invariant_labels hb
    (good := fun e (l : ↥s) ↦ good e l) h N hN hS
    (C := fun i g ↦ compressMatrix J (Θ i g))
    (fun i g ↦ compressMatrix_boxConfig_mem (hmem i g) _)
    (fun i g ↦ by
      obtain ⟨g', hg'⟩ := hadj i g
      exact ⟨g', by rw [conjTranspose_compressMatrix, hg']⟩)
    (fun i i' hne g g' ↦ commute_compressMatrix (hcut i g) (hcut i' g') (hcomm i i' hne g g'))
    (fun i g k k' hk ↦ hpres i g _ _ hk) (relabelTensor π A)
  -- the invariant vector on the sites
  have hwgood := (labelProj_mulVec_eq_iff hq (good := fun e (l : ↥s) ↦ good e l)
    (ψ := z • stateCoeff B)).1 fun v ↦ by rw [mulVec_smul, hB2' v]
  let χ' : EuclideanSpace ℂ (Config fun _ : 𝔼 ↦ ↥s) :=
    WithLp.toLp 2 fun a ↦ (z • stateCoeff B) (embedConfig (padLabel hq) a)
  have hχ' : WithLp.toLp 2 (z • stateCoeff B) = embedVector (padLabel hq) χ' :=
    eq_embedVector _ (fun _ ↦ rfl) fun x hx ↦ by
      by_contra h0
      obtain ⟨a, ha, -⟩ := hwgood x h0
      exact hx ⟨a, ha⟩
  clear_value χ'
  have hω := siteOp_mulVec_embedVector (X := fun _ : 𝔼 ↦ ↥s) hq
  have hinner : ⟪embedVector (padLabel hq) (boxRestr J Ω), WithLp.toLp 2 (z • stateCoeff B)⟫_ℂ =
      ⟪embedVector (padLabel hq) (boxRestr J Ω),
        WithLp.toLp 2 (z • stateCoeff (relabelTensor π A))⟫_ℂ := by
    have h3 := hB4 (WithLp.ofLp (embedVector (padLabel hq) (boxRestr J Ω)))
      (fun i g ↦ WithLp.toLp_injective 2 ((hω _ _).trans (by rw [hωinv])))
      ((labelProj_mulVec_eq_iff hq).2 fun x hx ↦ by
        by_cases hx' : x ∈ Set.range (embedConfig (padLabel hq))
        · obtain ⟨a, rfl⟩ := hx'
          refine ⟨a, rfl, ?_⟩
          change embedVector (padLabel hq) (boxRestr J Ω) _ ≠ 0 at hx
          rw [embedVector_apply] at hx
          exact fun e ↦ hgood (J a) hx e
        · exact (hx (embedVector_apply_of_notMem _ _ hx')).elim)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_comm, h3, dotProduct_comm]
  have hu1 : ‖WithLp.toLp 2 (z • stateCoeff (relabelTensor π A))‖ = 1 :=
    (norm_comp_perm π (z • stateCoeff A)).trans hz
  have hχn : ‖χ'‖ ≤ 1 := by
    rw [← norm_embedVector (padLabel hq), ← hχ', ← hu1, WithLp.toLp_smul, WithLp.toLp_smul,
      norm_smul, norm_smul]
    gcongr
  have hΦ' : ‖embedVector (padLabel hq) Φ -
      WithLp.toLp 2 (z • stateCoeff (relabelTensor π A))‖ ≤ δ₂ := by
    refine ((congrArg norm ?_).trans (norm_comp_perm π (WithLp.ofLp
      (embedVector j Φ - WithLp.toLp 2 (z • stateCoeff A))))).trans_le h₂
    ext x
    exact congrArg (· - (z • stateCoeff A) fun v ↦ π v (x v)) (hπ Φ x).symm
  obtain ⟨hne, hdist⟩ := norm_sub_boxIncl_normalize_le (e := J) (χ' := χ') hΩ
    (norm_embedVector (padLabel hq) (boxRestr J Ω))
    (by rw [← embedVector_sub, norm_embedVector]) hu1 h₁ hΦ' hδ hχn
    (by rw [← hinner, hχ', inner_embedVector])
  have hCχ (i) (g : γ) :
      WithLp.toLp 2 (compressMatrix J (Θ i g) *ᵥ WithLp.ofLp χ') = χ' := by
    have h3 : embedVector (padLabel hq) (WithLp.toLp 2 (compressMatrix J (Θ i g) *ᵥ
        WithLp.ofLp χ')) = embedVector (padLabel hq) χ' := by
      rw [← hω, ← hχ']
      refine congrArg (WithLp.toLp 2) ?_
      change _ *ᵥ (z • stateCoeff B) = z • stateCoeff B
      rw [mulVec_smul, hB2]
    rw [← sub_eq_zero, ← norm_eq_zero, ← norm_embedVector (padLabel hq), embedVector_sub, h3,
      sub_self, norm_zero]
  refine ⟨(‖χ'‖ : ℂ)⁻¹ • χ', relabelTensor (fun v ↦ (π v).symm) B, (‖χ'‖ : ℂ)⁻¹ * z,
    norm_smul_inv_norm (𝕜 := ℂ) hne, hdist, fun k hk ↦ ?_, ?_, hB1, fun i g ↦ ?_⟩
  · have h3 : (z • stateCoeff B) (embedConfig (padLabel hq) k) ≠ 0 := fun h0 ↦ hk (by
      rw [PiLp.smul_apply, ← embedVector_apply (padLabel hq) χ', ← hχ']
      change _ • (z • stateCoeff B) _ = 0
      rw [h0, smul_zero])
    obtain ⟨a, ha, ha'⟩ := hwgood _ h3
    rw [← (embedConfig (padLabel hq)).injective ha]
    exact ha'
  · ext x
    have h3 := hπ ((‖χ'‖ : ℂ)⁻¹ • χ') fun v ↦ (π v).symm (x v)
    simp only [Equiv.apply_symm_apply] at h3
    rw [h3]
    have h4 : embedVector (padLabel hq) ((‖χ'‖ : ℂ)⁻¹ • χ') =
        (‖χ'‖ : ℂ)⁻¹ • embedVector (padLabel hq) χ' := by
      refine (eq_embedVector _ (fun a ↦ ?_) fun y hy ↦ ?_).symm
      · rw [PiLp.smul_apply, embedVector_apply, PiLp.smul_apply]
      · rw [PiLp.smul_apply, embedVector_apply_of_notMem _ _ hy, smul_zero]
    rw [h4, ← hχ']
    exact (mul_assoc _ _ _).symm
  · rw [map_smul, map_smul, apply_boxIncl_of_cut (hcut i g), hCχ]

end PEPS

end LGT

end
