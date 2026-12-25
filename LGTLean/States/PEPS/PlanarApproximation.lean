/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDPlanar
import LGTLean.States.PEPS.GappedPlanarGauge
import LGTLean.States.PEPS.UniformCutoffBounds
import LGTLean.States.RectangularDomain

/-!
# Projected entangled pair states for Hamiltonians on links without a cutoff

Let `H = Σ_e u_e(k_e) + Σ_p T_p` be a planar Hamiltonian (`LGT.LocalCutoff.IsPlanarHamiltonian`) on
the links of the `L × L` square lattice, with any set `κ` of states of a link, whose terms are sums
of at most `N` products, and let `Ω` be a normalized ground state with a gap `Δ` on all states. Let
the number of states of a link with height at most `M` be at most `C e^(a M)`.

**For every `L ≥ 2` there is a unit vector `Φ` on the states with heights of at most
`⌈log (L + h₀)⌉`, within `1/L²` of `Ω`, which is within `1/L` of a projected entangled pair state on
the vertices of bond dimension at most `A L^c`**
(`LGT.LocalCutoff.exists_hasPEPSApproximation_link`, and `LGT.LocalCutoff.exists_hasNearbyPEPS` for
`Ω` itself, with the error `3/(2 L)`). The numbers `h₀`, `A` and `c` depend on the
bounds of the Hamiltonian, on `Δ`, `C` and `a` only. The physical space of a vertex is that of its
two outgoing links, and the heights are cut off at the order of `log L`.

**The gap is a hypothesis.** The tensor network state is not shown to be gauge invariant if the
Hamiltonian is. The theorem is about one lattice size at a time and not about a continuum limit.

*Proof.* `Φ` is the ground state with one cutoff for all links
(`LGT.LocalCutoff.exists_uniform_cutoff`). It satisfies the bounds that hold without a cutoff
(`LGT.LocalCutoff.exists_stateBounds`), and `LGT.ProductTerms.exists_hasPEPSApproximation` applies,
with a power of the number of states as a prefactor. The remaining finitely many sizes are covered
by exact tensor networks.
-/

open Filter ManyBody Matrix LGT.FluxTail LGT.BoxEntropy LGT.AreaLawInterface LGT.ProductTerms
  LGT.PlanarLinks LGT.CompactQED
open TNLean.PEPS TNLean.PEPS.AreaLaw TNLean.PEPS.Approximation
open scoped lp Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-! ### New labels of the states of a site -/

namespace ProductTerms

variable {V : Type*} [Fintype V] [DecidableEq V] {n m : V → ℕ}

/-- A sum of few products across a cut remains one if the states of the sites get new labels. -/
theorem hasProductDecomposition_relabel (f : ∀ v, Fin (n v) ≃ Fin (m v))
    {A : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {B : Finset V} {J : ℝ} {N : ℕ}
    (h : Matrix.HasProductDecomposition (cutOperator B A) J N) :
    Matrix.HasProductDecomposition (cutOperator B
      (reindex (siteConfigurationEquiv (X' := fun v ↦ Fin (m v)) (Equiv.refl V) f)
        (siteConfigurationEquiv (X' := fun v ↦ Fin (m v)) (Equiv.refl V) f) A)) J N := by
  let eA : (∀ v : {v // v ∈ B}, Fin (n v)) ≃ (∀ v : {v // v ∈ B}, Fin (m v)) :=
    Equiv.piCongrRight fun v ↦ f v.val
  let eC : (∀ v : {v // v ∉ B}, Fin (n v)) ≃ (∀ v : {v // v ∉ B}, Fin (m v)) :=
    Equiv.piCongrRight fun v ↦ f v.val
  have hcut (a : ∀ v : {v // v ∈ B}, Fin (m v)) (b : ∀ v : {v // v ∉ B}, Fin (m v)) :
      (siteConfigurationEquiv (X' := fun v ↦ Fin (m v)) (Equiv.refl V) f).symm
        ((cutEquiv (fun v ↦ Fin (m v)) B).symm (a, b)) =
          (cutEquiv (fun v ↦ Fin (n v)) B).symm (eA.symm a, eC.symm b) := by
    funext v
    refine (siteConfigurationEquiv_symm_apply (X' := fun v ↦ Fin (m v)) (Equiv.refl V) f _ v).trans
      ?_
    change (f v).symm ((cutEquiv (fun v ↦ Fin (m v)) B).symm (a, b) v) = _
    by_cases hv : v ∈ B
    · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hv, ↓reduceDIte]
      rfl
    · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hv, ↓reduceDIte]
      rfl
  obtain ⟨M, c, d, hM, hA, hcd⟩ := h
  refine ⟨M, fun i ↦ reindex eA eA (c i), fun i ↦ reindex eC eC (d i), hM, ?_, fun i ↦ ?_⟩
  · ext ⟨a, b⟩ ⟨a', b'⟩
    have h1 := congrFun (congrFun hA (eA.symm a, eC.symm b)) (eA.symm a', eC.symm b')
    rw [Matrix.sum_apply] at h1 ⊢
    refine Eq.trans ?_ h1
    change A ((siteConfigurationEquiv (X' := fun v ↦ Fin (m v)) (Equiv.refl V) f).symm
        ((cutEquiv (fun v ↦ Fin (m v)) B).symm (a, b)))
      ((siteConfigurationEquiv (X' := fun v ↦ Fin (m v)) (Equiv.refl V) f).symm
        ((cutEquiv (fun v ↦ Fin (m v)) B).symm (a', b'))) = _
    rw [hcut, hcut]
    rfl
  · rw [Matrix.l2_opNorm_reindex_equiv, Matrix.l2_opNorm_reindex_equiv]
    exact hcd i

/-- The bounds of a vector depend on its entropies only. -/
theorem StateBounds.congr {σ C_A D₀ Ctpl C₁ C₂ : ℝ} {N₁ N₂ : ℕ} {Λ : Finset (ℤ × ℤ)}
    {X X' : ↥Λ → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Fintype (X' v)]
    [∀ v, DecidableEq (X' v)] {Ω : EuclideanSpace ℂ (Config X)} {Ω' : EuclideanSpace ℂ (Config X')}
    (h : ∀ A, regionEntropy Ω' A = regionEntropy Ω A)
    (hΩ : StateBounds σ C_A D₀ Ctpl C₁ C₂ N₁ N₂ Ω) :
    StateBounds σ C_A D₀ Ctpl C₁ C₂ N₁ N₂ Ω' := by
  have h' (A B : Finset ↥Λ) : regionMutualInformation Ω' A B = regionMutualInformation Ω A B := by
    simp only [regionMutualInformation, h]
  obtain ⟨h1, h2, h3, h4⟩ := hΩ
  refine ⟨fun x ↦ by rw [h]; exact h1 x, fun A ↦ by rw [h]; exact h2 A, ?_, ?_⟩
  · intro n s₀ hn T
    rw [h']
    exact h3 n s₀ hn T
  · intro n hn T
    simp only [h']
    exact h4 n hn T

end ProductTerms

/-! ### The links of the square lattice -/

namespace PlanarLinks

variable {L : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- The two links at a vertex. -/
def vertexLinksEquiv (v : ↥(rectangularDomain L L)) :
    ({e : Link L // linkPos (L := L) e = v} → K) ≃ (Fin 2 → K) where
  toFun a b := a ⟨((rectangleSiteEquiv L L).symm v, b), by simp [linkPos]⟩
  invFun c e := c e.val.2
  left_inv a := by
    funext ⟨⟨w, b⟩, he⟩
    have h1 : (rectangleSiteEquiv L L).symm v = w := by
      rw [Equiv.symm_apply_eq]
      exact he.symm
    subst h1
    rfl
  right_inv c := rfl

/-- The states of the links at a vertex, with the labels of `groupEquiv` and of `pairEquiv`. -/
def vertexStateEquiv (v : ↥(rectangularDomain L L)) :
    Fin (groupDim (fun _ : Link L ↦ K) (linkPos (L := L)) v) ≃ Fin (Fintype.card K ^ 2) :=
  ((groupState (fun _ : Link L ↦ K) (linkPos (L := L)) v).symm.trans (vertexLinksEquiv v)).trans
    (pairEquiv K)

omit [DecidableEq K] in
theorem planeEquiv_eq : planeEquiv L K =
    (groupEquiv (fun _ : Link L ↦ K) (linkPos (L := L))).trans
      (siteConfigurationEquiv (X' := fun _ ↦ Fin (Fintype.card K ^ 2)) (Equiv.refl _)
        vertexStateEquiv) := by
  refine Equiv.symm_bijective.injective (Equiv.ext fun σ ↦ funext fun e ↦ ?_)
  rw [planeEquiv_symm_apply, Equiv.symm_trans_apply, groupEquiv_symm_apply,
    siteConfigurationEquiv_symm_apply]
  simp only [vertexStateEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
    Equiv.refl_apply]
  rfl

omit [DecidableEq K] in
theorem rectangleAreaLawState_blockVector_eq (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ K)) :
    rectangleAreaLawState (blockVector χ) =
      relabelVector (X' := fun _ ↦ Fin (Fintype.card K ^ 2)) (Equiv.refl _) vertexStateEquiv
        (groupVector (linkPos (L := L)) χ) := by
  rw [rectangleAreaLawState_blockVector, planeEquiv_eq]
  rfl

theorem extent_rectangularDomain_lt {n : ℕ} (hn : 0 < n) (hL : L ≤ n) :
    LocalCutoff.extent (rectangularDomain L L) < n := by
  refine (Finset.sup_lt_iff hn).2 fun x hx ↦ (Finset.sup_lt_iff hn).2 fun y hy ↦ ?_
  obtain ⟨a, ha⟩ := (rectangleSiteEquiv L L).surjective ⟨x, hx⟩
  obtain ⟨b, hb⟩ := (rectangleSiteEquiv L L).surjective ⟨y, hy⟩
  have h1 := rectangleSiteEquiv_val L L a
  have h2 := rectangleSiteEquiv_val L L b
  rw [ha] at h1
  rw [hb] at h2
  change x = _ at h1
  change y = _ at h2
  rw [h1, h2]
  have := a.1.isLt
  have := a.2.isLt
  have := b.1.isLt
  have := b.2.isLt
  simp only [supDist, rectangleEmbedding]
  omega

end PlanarLinks

/-! ### The approximation -/

namespace LocalCutoff

/-- `a + b log x ≤ x` for large `x`. -/
theorem exists_add_mul_log_le (a b : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → a + b * Real.log x ≤ x := by
  have h1 := Real.isLittleO_log_id_atTop.def (show 0 < 1 / (2 * (|b| + 1)) by positivity)
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 h1
  refine ⟨max x₁ (max 1 (2 * a)), fun x hx ↦ ?_⟩
  simp only [max_le_iff] at hx
  have h2 := hx₁ x hx.1
  rw [id, Real.norm_of_nonneg (Real.log_nonneg hx.2.1), Real.norm_of_nonneg (by linarith),
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h2
  have h3 := Real.log_nonneg hx.2.1
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self b) h3]

/-- The number of states below the cutoff `⌈log (L + n₀)⌉` is at most a power of `L`. -/
theorem card_le_of_card_states_le {C : ℝ} {a n₀ L q : ℕ} (hL : 2 ≤ L)
    (hq : (q : ℝ) ≤ C * Real.exp (a * uniformHeight (L + n₀))) :
    (q : ℝ) ≤ max C 1 * (Real.exp 1 * (1 + n₀)) ^ a * (L : ℝ) ^ a := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hn₀R : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hn : ((L + n₀ : ℕ) : ℝ) = L + n₀ := by push_cast; ring
  have h2 : Real.exp (uniformHeight (L + n₀)) ≤ Real.exp 1 * ((1 + n₀) * L) := by
    have h3 := Nat.ceil_lt_add_one (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (L + n₀ : ℕ)))
    calc Real.exp (uniformHeight (L + n₀)) ≤ Real.exp (1 + Real.log (L + n₀ : ℕ)) :=
          Real.exp_le_exp.2 (by rw [uniformHeight]; linarith)
      _ = Real.exp 1 * (L + n₀ : ℕ) := by rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ _ := by
        gcongr
        rw [hn]
        nlinarith
  calc (q : ℝ) ≤ max C 1 * Real.exp (a * uniformHeight (L + n₀)) :=
        hq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    _ = max C 1 * Real.exp (uniformHeight (L + n₀)) ^ a := by rw [Real.exp_natCast_mul]
    _ ≤ max C 1 * (Real.exp 1 * ((1 + n₀) * L)) ^ a := by gcongr
    _ = _ := by rw [← mul_assoc (Real.exp 1), mul_pow _ (L : ℝ), mul_assoc]

/-- **The truncated Hamiltonian on the vertices has product terms**, with numbers that do not depend
on the cutoff. -/
theorem isProductTermGroundState_blockVector {D : PlanarBounds} {κ : Type} [DecidableEq κ]
    {P : Type} [Fintype P] {L : ℕ} {T : P → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ}
    {S : P → Finset (Link L)} {f : κ → ℕ} {u : Link L → κ → ℝ} {o : κ}
    (h : IsPlanarHamiltonian D (linkPos (L := L)) T S f u o) (hS : ∀ p, (S p).Nonempty) {J : ℝ}
    {N : ℕ} (hprod : ∀ p, HasSiteProducts (S p) (T p) J N) {s : Finset κ} {E Δ : ℝ}
    {Φ : EuclideanSpace ℂ (Config fun _ : Link L ↦ ↥s)} (hΦ : ‖Φ‖ = 1)
    (hgap : IsGapped (boxMatrix (boxConfig fun _ : Link L ↦ s) (fun k ↦ ∑ e, u e (k e))
      (∑ p, T p)) E Δ)
    (hspan : groundSpace (boxMatrix (boxConfig fun _ : Link L ↦ s) (fun k ↦ ∑ e, u e (k e))
      (∑ p, T p)) E = Submodule.span ℂ {Φ}) :
    IsProductTermGroundState (Fintype.card ↥s ^ 2) D.R (D.degree * N + 1)
      (max J (D.degree * D.strength) + 1) Δ L (blockVector Φ) := by
  have hprodT := h.hasProductTerms_rangeInteraction hprod fun _ ↦ s
  let H : PlaneInteraction (rectangularDomain L L) (Fintype.card ↥s ^ 2) D.R :=
    (h.rangeInteraction fun _ ↦ s).relabel (X' := fun _ ↦ Fin (Fintype.card ↥s ^ 2)) (Equiv.refl _)
      (vertexStateEquiv (K := ↥s)) (fun X ↦ X.val) fun _ _ ↦ Iff.rfl
  have hH : H.hamiltonian = reindex (planeEquiv L ↥s) (planeEquiv L ↥s)
      (boxMatrix (boxConfig fun _ : Link L ↦ s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) := by
    rw [planeEquiv_eq]
    refine (Interaction.hamiltonian_relabel _ _ _ _ _).trans ?_
    rw [h.hamiltonian_rangeInteraction hS, sum_terms_eq_boxMatrix]
    rfl
  refine ⟨H, ⟨H.mem, fun X ↦ ?_, hprodT.pos, hprodT.one_le, fun B X hX ↦ ?_, fun B X hX ↦ ?_⟩, E,
    (norm_rectangleAreaLawState _).trans ((LinearIsometryEquiv.norm_map _ _).trans hΦ), ?_, ?_⟩
  · exact Interaction.isHermitian_relabel_term _ _ _ _ (hprodT.isHermitian X)
  · exact (Interaction.norm_relabel_term _ _ _ _ _ X).trans_le (hprodT.norm_le B X hX)
  · exact hasProductDecomposition_relabel (m := fun _ ↦ Fintype.card ↥s ^ 2)
      (vertexStateEquiv (K := ↥s)) (hprodT.decomposition B X hX)
  · rw [hH, isGapped_reindex_iff]
    exact hgap
  · rw [hH, rectangleAreaLawState_blockVector]
    exact groundSpace_reindex_eq_span _ hspan

/-- **An approximation by projected entangled pair states without a cutoff, from a gap.** For all
bounds `D`, `J`, `N`, `C`, `a` and every `Δ > 0` there are `h₀`, `A` and `c` with the following
property. Let `Ω` be a normalized ground state with a gap `Δ` on all states of a planar Hamiltonian
with the bounds `D` on the links of the `L × L` square lattice, `L ≥ 2`, with any set `κ` of states
of a link. Let every term be a sum of at most `N` products of contractions of the links with
coefficients of at most `J`, and let the number of states with height at most `M` be at most
`C e^(a M)`. Then there is a unit vector `Φ` on the states with heights of at most
`⌈log (L + h₀)⌉`, with `‖Ω - Φ‖ ≤ 1/L²`, that is within `1/L`, up to a phase, of the normalized
vector of a projected entangled pair state on the vertices, with the two outgoing links of a vertex
as its physical space, and with bond dimensions at most `A L^c`.

**The gap `Δ` is a hypothesis.** The constants do not depend on `L`, on `κ` or on the
Hamiltonian. -/
theorem exists_hasPEPSApproximation_link (D : PlanarBounds) (hR : 1 ≤ D.R) (J : ℝ) (N : ℕ) {Δ : ℝ}
    (hΔ : 0 < Δ) (C : ℝ) (a : ℕ) :
    ∃ (h₀ : ℕ) (A c : ℝ), 0 < A ∧ 0 < c ∧ ∀ {κ : Type} [DecidableEq κ] {P : Type*} [Fintype P]
      {L : ℕ} {T : P → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ} {S : P → Finset (Link L)}
      {f : κ → ℕ} {u : Link L → κ → ℝ} {o : κ} {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ}, 2 ≤ L →
      IsPlanarHamiltonian D (linkPos (L := L)) T S f u o →
      (∀ p, HasSiteProducts (S p) (T p) J N) →
      (∀ M : ℕ, ((states f M).card : ℝ) ≤ C * Real.exp (a * M)) →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      ∃ Φ : EuclideanSpace ℂ (Config fun _ : Link L ↦ states f (uniformHeight (L + h₀))),
        ‖Φ‖ = 1 ∧
        ‖Ω - boxIncl (boxConfig fun _ : Link L ↦ states f (uniformHeight (L + h₀))) Φ‖ ≤
          ((L : ℝ) ^ 2)⁻¹ ∧
        HasPEPSApproximation A c L (Fintype.card (states f (uniformHeight (L + h₀))) ^ 2)
          (blockVector Φ) := by
  classical
  have hΔ2 := half_pos hΔ
  obtain ⟨σ, C_A, C₁, C₂, D₀, N₁, N₂, hσ, hC_A, hD₀, HB⟩ := exists_stateBounds D J N hΔ
  set J' := max J (D.degree * D.strength) + 1
  set N' := D.degree * N + 1
  have hJ' : 0 ≤ J' := by
    have : 0 ≤ D.degree * D.strength := mul_nonneg (Nat.cast_nonneg _) D.strength_pos.le
    positivity
  obtain ⟨A₁, k, c₁, L₀, hA₁, hc₁, hL₀, HP⟩ := exists_hasPEPSApproximation (R := D.R) (N := N')
    (J := J') (Δ := Δ / 2) (σ := σ) (C_A := C_A) (D₀ := (D₀ : ℝ)) (Ctpl := 24) (C₁ := C₁) (C₂ := C₂)
    (N₁ := N₁) (N₂ := N₂) hR hJ' hΔ2 hσ hC_A (by exact_mod_cast hD₀) le_rfl
  obtain ⟨n₀, hn₀2, HU⟩ := exists_uniform_cutoff D hΔ 200
  -- the number of states of a link is at most `W L^a`
  set W : ℝ := max C 1 * (Real.exp 1 * (1 + n₀)) ^ a with hW
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hn₀R : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (le_max_right _ _)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le he1 (by linarith)))
  obtain ⟨x₀, hx₀⟩ := exists_add_mul_log_le (L₀ * (1 + 2 * Real.log W)) (L₀ * (2 * a))
  set L₁ : ℕ := ⌈x₀⌉₊ with hL₁
  set Q : ℝ := (W * (L₁ : ℝ) ^ a) ^ 2 with hQ
  refine ⟨n₀, max (A₁ * W ^ (2 * k)) (max 1 (Q ^ (L₁ * L₁))), c₁ + 2 * a * k,
    lt_max_of_lt_left (by positivity), by positivity, ?_⟩
  intro κ _ P₀ _ L T₀ S₀ f u o Ω E₀' hL h₀ hprod₀ hcard hΩ₀
  obtain ⟨m, g, E₀, hS, h, hΩ⟩ := exists_nonempty_terms h₀ hΩ₀
  set T := T₀ ∘ g
  set S := S₀ ∘ g
  have hprod : ∀ p, HasSiteProducts (S p) (T p) J N := fun p ↦ hprod₀ (g p)
  have hL0 : 0 < L := by omega
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hne : Nonempty (Link L) := ⟨((⟨0, hL0⟩, ⟨0, hL0⟩), 0)⟩
  set n := L + n₀ with hn
  have hnR : (2 : ℝ) ≤ n := by rw [hn]; push_cast; linarith
  have hext : extent (rectangularDomain L L) < n :=
    extent_rectangularDomain_lt (by omega) (Nat.le_add_right _ _)
  obtain ⟨E₁, Φ, hΦ, hgap, hspan, hd, hclose⟩ := HU n (Nat.le_add_left _ _) hne hext.le h hΩ
  have hinv : ((n : ℝ) ^ 200)⁻¹ ≤ (n : ℝ)⁻¹ := by
    refine inv_anti₀ (by linarith) ?_
    calc (n : ℝ) = n ^ 1 := (pow_one _).symm
      _ ≤ n ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hinv2 : ((n : ℝ) ^ 200)⁻¹ ≤ ((L : ℝ) ^ 2)⁻¹ := by
    have hLn : (L : ℝ) ≤ n := by rw [hn]; push_cast; linarith
    refine inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by linarith) hLn 2).trans ?_)
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨Φ, hΦ, hd.trans hinv2, ?_⟩
  have hbounds := HB hne (preconnected_rectangularDomain L) hS h hprod hΩ n hext
    (fun _ ↦ states f (uniformHeight n)) Φ hΦ
    (hd.trans (hinv.trans (by rw [one_div]; exact inv_anti₀ two_pos hnR))) hclose
  have hground := isProductTermGroundState_blockVector h hS hprod hΦ hgap hspan
  have hbounds' := hbounds.congr (Ω' := rectangleAreaLawState (blockVector Φ)) fun A ↦ by
    rw [rectangleAreaLawState_blockVector_eq Φ]
    exact regionEntropy_relabel A A (Equiv.refl _) (fun _ ↦ Iff.rfl) _ _
  have hunit : ‖blockVector Φ‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans hΦ
  -- the number of states
  have hq₁1 : 1 ≤ Fintype.card ↥(states f (uniformHeight n)) := by
    by_contra h1
    have h2 : IsEmpty ↥(states f (uniformHeight n)) := Fintype.card_eq_zero_iff.1 (by omega)
    obtain ⟨e⟩ := hne
    have h3 : IsEmpty (Config fun _ : Link L ↦ ↥(states f (uniformHeight n))) :=
      ⟨fun x ↦ h2.false (x e)⟩
    have h4 : Φ = 0 := Subsingleton.elim _ _
    rw [h4, norm_zero] at hΦ
    exact zero_ne_one hΦ
  have hq₁W : (Fintype.card ↥(states f (uniformHeight n)) : ℝ) ≤ W * (L : ℝ) ^ a :=
    card_le_of_card_states_le hL (by rw [Fintype.card_coe]; exact hcard _)
  have hP' := HP (Fintype.card ↥(states f (uniformHeight n)) ^ 2)
  generalize blockVector Φ = χ at hunit hground hbounds' ⊢
  change HasPEPSApproximation _ _ L (Fintype.card ↥(states f (uniformHeight n)) ^ 2) χ
  replace hP' := fun h1 h2 ↦ hP' h1 L hL h2 χ hground hbounds'
  clear hground hbounds' hbounds hclose hspan hgap hd
  generalize Fintype.card ↥(states f (uniformHeight n)) = q₁ at *
  have hq₁R : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁1
  have hc0 : 0 ≤ c₁ + 2 * a * k := by positivity
  -- the exact tensor network of a small lattice
  rcases lt_or_ge L L₁ with hsmall | hlarge
  · refine (hasPEPSApproximation_of_small_size (pow_pos hq₁1 2) hL0 hsmall.le 1 _ hc0 _
      hunit).mono_prefactor (max_le (le_max_of_le_right (le_max_left _ _))
        (le_max_of_le_right (le_max_of_le_right ?_)))
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [hQ]
    refine pow_le_pow_left₀ (by positivity) (hq₁W.trans ?_) 2
    gcongr
  rcases Nat.lt_or_ge q₁ 2 with hq1 | hq2
  · obtain rfl : q₁ = 1 := by omega
    refine (hasPEPSApproximation_of_small_size (pow_pos hq₁1 2) hL0 le_rfl 1 _ hc0 _
      hunit).mono_prefactor (max_le (le_max_of_le_right (le_max_left _ _))
        (le_max_of_le_right (le_max_of_le_left ?_)))
    simp
  -- the large lattices
  have hq2' : 2 ≤ q₁ ^ 2 := hq2.trans (Nat.le_self_pow two_ne_zero _)
  have hlarge' : L₀ * (1 + Real.log ((q₁ ^ 2 : ℕ) : ℝ)) ≤ L := by
    have h1 : Real.log ((q₁ ^ 2 : ℕ) : ℝ) ≤ 2 * Real.log W + 2 * a * Real.log L := by
      push_cast
      rw [Real.log_pow]
      have h2 := Real.log_le_log (by linarith) hq₁W
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h2
      push_cast
      linarith
    refine le_trans ?_ (hx₀ L ((Nat.le_ceil _).trans (by exact_mod_cast hlarge)))
    calc _ ≤ L₀ * (1 + (2 * Real.log W + 2 * a * Real.log L)) := by gcongr
      _ = _ := by ring
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := hP' hq2' hlarge'
  refine ⟨B, hB1, fun e ↦ (hB2 e).trans ?_, hB3, hB4⟩
  have hL1 : (0 : ℝ) < L := by linarith
  calc A₁ * ((q₁ ^ 2 : ℕ) : ℝ) ^ k * (L : ℝ) ^ c₁
      ≤ A₁ * ((W * (L : ℝ) ^ a) ^ 2) ^ k * (L : ℝ) ^ c₁ := by
        push_cast
        gcongr
    _ = A₁ * W ^ (2 * k) * ((L : ℝ) ^ (2 * a * k) * (L : ℝ) ^ c₁) := by ring
    _ = A₁ * W ^ (2 * k) * (L : ℝ) ^ (c₁ + 2 * a * k) := by
        rw [Real.rpow_add hL1, mul_comm ((L : ℝ) ^ c₁)]
        congr 2
        rw [← Real.rpow_natCast]
        push_cast
        rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **A projected entangled pair state near a state without a cutoff.** There is a unit vector `χ`
on the links of the `L × L` square lattice with states in the finite set `s`, within `ε` of `Ω`,
that is a multiple of the vector of a projected entangled pair state on the vertices, with the two
outgoing links of a vertex as its physical space and with bond dimensions at most `A L^c`. -/
def HasNearbyPEPS {κ : Type} [DecidableEq κ] {L : ℕ} (s : Finset κ) (A c ε : ℝ)
    (Ω : ConfigL2 (Link L) κ) : Prop :=
  ∃ (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ ↥s))
    (B : Tensor (squareLatticeGraph L L) (Fintype.card ↥s ^ 2)) (z : ℂ), ‖χ‖ = 1 ∧
    ‖Ω - boxIncl (boxConfig fun _ : Link L ↦ s) χ‖ ≤ ε ∧ blockVector χ = z • pepsVector B ∧
    (∀ e, 0 < B.bondDim e) ∧ ∀ e, (B.bondDim e : ℝ) ≤ A * (L : ℝ) ^ c

theorem HasNearbyPEPS.mono {κ : Type} [DecidableEq κ] {L : ℕ} {s : Finset κ} {A c ε ε' : ℝ}
    {Ω : ConfigL2 (Link L) κ} (h : HasNearbyPEPS s A c ε Ω) (hε : ε ≤ ε') :
    HasNearbyPEPS s A c ε' Ω := by
  obtain ⟨χ, B, z, h1, h2, h3⟩ := h
  exact ⟨χ, B, z, h1, h2.trans hε, h3⟩

/-- An approximation of a vector near `Ω` is one of `Ω`. -/
theorem hasNearbyPEPS_of_hasPEPSApproximation {κ : Type} [DecidableEq κ] {L : ℕ} {s : Finset κ}
    {A c δ : ℝ} {Ω : ConfigL2 (Link L) κ} {Φ : EuclideanSpace ℂ (Config fun _ : Link L ↦ ↥s)}
    (hd : ‖Ω - boxIncl (boxConfig fun _ : Link L ↦ s) Φ‖ ≤ δ)
    (h : HasPEPSApproximation A c L (Fintype.card ↥s ^ 2) (blockVector Φ)) :
    HasNearbyPEPS s A c (δ + (L : ℝ)⁻¹) Ω := by
  obtain ⟨B, hB1, hB2, hB3, θ, hθ⟩ := h
  set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I) with hw
  have hw1 : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hB0 : 0 < ‖pepsVector B‖ := norm_pos_iff.2 hB3
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (blockEquiv L ↥s)
  set z : ℂ := w⁻¹ * ((‖pepsVector B‖⁻¹ : ℝ) : ℂ) with hz
  set χ := U.symm (z • pepsVector B) with hχ
  have hUχ : blockVector χ = z • pepsVector B := U.apply_symm_apply _
  have hz1 : ‖z‖ = ‖pepsVector B‖⁻¹ := by
    rw [hz, norm_mul, norm_inv, hw1, inv_one, one_mul, Complex.norm_real, norm_inv, norm_norm]
  refine ⟨χ, B, z, ?_, ?_, hUχ, hB1, hB2⟩
  · rw [hχ, LinearIsometryEquiv.norm_map, norm_smul, hz1, inv_mul_cancel₀ hB0.ne']
  · have h1 : ‖Φ - χ‖ ≤ (L : ℝ)⁻¹ := by
      rw [← U.norm_map, map_sub]
      change ‖blockVector Φ - blockVector χ‖ ≤ _
      rw [hUχ]
      refine le_trans (le_of_eq ?_) hθ
      rw [← one_mul ‖blockVector Φ - _‖, ← hw1, ← norm_smul, norm_sub_rev, smul_sub, hz, smul_smul,
        mul_inv_cancel_left₀ hw0]
    calc _ = ‖(Ω - boxIncl (boxConfig fun _ : Link L ↦ s) Φ) +
          boxIncl (boxConfig fun _ : Link L ↦ s) (Φ - χ)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hd
        ((LinearIsometry.norm_map _ _).trans_le h1))

/-- **Projected entangled pair states near a gapped ground state without a cutoff.** This is
`LGT.LocalCutoff.exists_hasPEPSApproximation_link` for `Ω` itself: a unit vector within
`3/(2 L)` of `Ω`, on states with heights of at most `⌈log (L + h₀)⌉`, is a multiple of a projected
entangled pair state with bond dimensions at most `A L^c`. **The gap `Δ` is a hypothesis.** -/
theorem exists_hasNearbyPEPS (D : PlanarBounds) (hR : 1 ≤ D.R) (J : ℝ) (N : ℕ) {Δ : ℝ}
    (hΔ : 0 < Δ) (C : ℝ) (a : ℕ) :
    ∃ (h₀ : ℕ) (A c : ℝ), 0 < A ∧ 0 < c ∧ ∀ {κ : Type} [DecidableEq κ] {P : Type*} [Fintype P]
      {L : ℕ} {T : P → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ} {S : P → Finset (Link L)}
      {f : κ → ℕ} {u : Link L → κ → ℝ} {o : κ} {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ}, 2 ≤ L →
      IsPlanarHamiltonian D (linkPos (L := L)) T S f u o →
      (∀ p, HasSiteProducts (S p) (T p) J N) →
      (∀ M : ℕ, ((states f M).card : ℝ) ≤ C * Real.exp (a * M)) →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      HasNearbyPEPS (states f (uniformHeight (L + h₀))) A c (3 / (2 * L)) Ω := by
  obtain ⟨h₀, A, c, hA, hc, H⟩ := exists_hasPEPSApproximation_link D hR J N hΔ C a
  refine ⟨h₀, A, c, hA, hc,
    fun {κ _ P _ L T S f u o Ω E₀} hL h hprod hcard hΩ ↦ ?_⟩
  obtain ⟨Φ, -, hd, hP⟩ := H hL h hprod hcard hΩ
  refine (hasNearbyPEPS_of_hasPEPSApproximation hd hP).mono ?_
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : ((L : ℝ) ^ 2)⁻¹ ≤ 1 / 2 * (L : ℝ)⁻¹ := by
    rw [sq, mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [one_div]
    exact inv_anti₀ two_pos hLR
  have h2 : 3 / (2 * (L : ℝ)) = 1 / 2 * (L : ℝ)⁻¹ + (L : ℝ)⁻¹ := by
    field_simp
    ring
  rw [h2]
  linarith

end LocalCutoff

end LGT

end
