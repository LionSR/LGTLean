/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.PaddedSymmetry
import LGTLean.States.PEPS.InvariantSites
import LGTLean.States.PEPS.PolynomialApproximation
import LGTLean.States.PEPS.UniformCutoffBounds
import LGTLean.States.RectangularDomain

/-!
# Projected entangled pair states for any sites at the vertices of a square

Let `H = Σ_e u_e(k_e) + Σ_p T_p` be a planar Hamiltonian (`LGT.LocalCutoff.IsPlanarHamiltonian`)
whose sites `e ∈ 𝔼` have positions `vtx e` at the vertices of the `L × L` square lattice, at most
`b` at a vertex, with any set `κ` of states of a site, and let `Ω` be a normalized ground state that
is invariant under a local symmetry, with a gap `Δ` on the invariant functions and with exponential
tails (`LGT.LocalCutoff.IsPlanarGroundState`); a gap on all states is a special case. The sites may
be the links that begin at a vertex, together with matter at the vertex. **The number of sites may
differ from vertex to vertex**, as it does at the boundary.

For a finite set `s` of states of a site, the states of the sites at a vertex `v` are labelled by
some of the numbers below `|s|^b`, by any injective map `j v`, and a state `χ` of the sites becomes
the vector `ManyBody.embedVector j χ`, which vanishes on the labels that are not used.

* `LGT.LocalCutoff.exists_hasPEPSApproximation_site`: a unit vector `Φ` within `1/L²` of `Ω`, on the
  states with heights of at most `⌈log (L + h₀)⌉`, is within `1/L`, up to a phase, of the
  normalized vector of a projected entangled pair state with bond dimensions at most `A L^c`.
* `LGT.LocalCutoff.exists_hasNearbySitePEPS_of_groundState`: a unit vector within `3/(2L)` of
  `Ω` **is** a multiple of such a network. If every site `e` of `Ω` is in a set `good e` of
  states, so is that of this vector. `LGT.LocalCutoff.exists_hasNearbySitePEPS` is the case of a
  gap on all states. In `LGT.LocalCutoff.exists_hasNearbySitePEPS_of_height_le` the tails are
  replaced by a bound of every height with probability `3/4`.
* `LGT.LocalCutoff.HasNearbySitePEPS.exists_invariant`: the network may be taken invariant under
  operators at the vertices that leave `Ω` invariant.

*Proof.* The vertices are given idle factors that make their numbers of states equal, with an energy
`Δ` of the states other than the idle one (`LGTLean/Net/ProductTerms/Padding.lean`). This changes
neither the gap nor the entropies nor the number of products across a cut. The theorem for a finite
number `q` of states of a vertex, `LGT.ProductTerms.exists_hasPEPSApproximation`, needs a lattice of
size at least a multiple of `1 + log q`, and here `log q` grows like `log L`. The smaller
lattices are finitely many.

**The gap is a hypothesis.** The statements mention no gauge theory.
-/

open Filter ManyBody Matrix LGT.FluxTail LGT.BoxEntropy LGT.AreaLawInterface LGT.ProductTerms
  LGT.PEPS LGT.PlanarLinks
open TNLean.PEPS TNLean.PEPS.AreaLaw TNLean.PEPS.Approximation
open scoped lp Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductTerms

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

namespace LocalCutoff

/-! ### The square and its size -/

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

/-! ### The sites at the vertices, with idle factors -/

section Pad

variable {𝔼 K : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype K] [DecidableEq K] [Nonempty K]
  {L b : ℕ} {vtx : 𝔼 → SquareLatticeVertex L L}

/-- The position of a site in the plane. -/
def planePos (vtx : 𝔼 → SquareLatticeVertex L L) (e : 𝔼) : ↥(rectangularDomain L L) :=
  rectangleSiteEquiv L L (vtx e)

omit [DecidableEq 𝔼] in
theorem card_planePos_le (hb : ∀ v, Fintype.card {e // vtx e = v} ≤ b)
    (v : ↥(rectangularDomain L L)) : Fintype.card {e // planePos vtx e = v} ≤ b := by
  refine le_trans (le_of_eq (Fintype.card_congr (Equiv.subtypeEquivRight fun e ↦ ?_)))
    (hb ((rectangleSiteEquiv L L).symm v))
  exact (Equiv.eq_symm_apply _).symm

omit [DecidableEq K] in
/-- The vector on the vertices with the labels that come from the idle factors. -/
theorem rectangleAreaLawState_embedVector (hb : ∀ v, Fintype.card {e // vtx e = v} ≤ b)
    (χ : EuclideanSpace ℂ (Config fun _ : 𝔼 ↦ K)) :
    rectangleAreaLawState (embedVector (X := fun _ : 𝔼 ↦ K) (renameLabels (rectangleSiteEquiv L L)
      (padLabel (pos := planePos vtx)
        (groupDim_mul_idleDim (K := K) (card_planePos_le hb)))) χ) =
      padVector (groupDim_mul_idleDim (K := K) (card_planePos_le hb))
        (groupVector (planePos vtx) χ) := by
  rw [← embedVector_padLabel]
  ext x
  exact embedVector_renameLabels (X := fun _ : 𝔼 ↦ K) (rectangleSiteEquiv L L) _ χ x

end Pad

/-- **The truncated Hamiltonian on the vertices, with idle factors, has product terms**, with
numbers that do not depend on the cutoff, and a local symmetry of the sites is one of the
vertices. -/
theorem isProductTermGroundState_embedVector {D : PlanarBounds} {𝔼 κ : Type*} {P : Type} [Fintype 𝔼]
    [DecidableEq 𝔼] [DecidableEq κ] [Fintype P] {L b : ℕ} {vtx : 𝔼 → SquareLatticeVertex L L}
    (hb : ∀ v, Fintype.card {e // vtx e = v} ≤ b) {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ}
    (h : IsPlanarHamiltonian D (planePos vtx) T S f u o) (hS : ∀ p, (S p).Nonempty) {J : ℝ}
    {N : ℕ} (hprod : ∀ p, HasSiteProducts (S p) (T p) J N) {s : Finset κ} [Nonempty ↥s] {E Δ : ℝ}
    (hΔ : 0 < Δ) {W : Type} [Finite W] {𝔏 : LocalSymmetry (fun _ : 𝔼 ↦ ↥s) W}
    {Φ : EuclideanSpace ℂ (Config fun _ : 𝔼 ↦ ↥s)}
    (hΦ : IsInvariantGroundState 𝔏 (boxMatrix (boxConfig fun _ : 𝔼 ↦ s) (fun k ↦ ∑ e, u e (k e))
      (∑ p, T p)) Φ E Δ)
    (hcomm : ∀ w, ∀ a ∈ 𝔏.carrier w, Commute a (boxMatrix (boxConfig fun _ : 𝔼 ↦ s)
      (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)))
    (hne : ∀ w, (𝔏.region w).Nonempty)
    (hR : ∀ w, ∀ e ∈ 𝔏.region w, ∀ e' ∈ 𝔏.region w,
      (planeDomainGraph (rectangularDomain L L)).edist (planePos vtx e) (planePos vtx e') ≤ D.R) :
    IsProductTermGroundState (Fintype.card ↥s ^ b) D.R (D.degree * N + 1)
      (max J (D.degree * D.strength) + 1) Δ L
      (embedVector (X := fun _ : 𝔼 ↦ ↥s) (renameLabels (rectangleSiteEquiv L L)
        (padLabel (pos := planePos vtx)
          (groupDim_mul_idleDim (K := ↥s) (card_planePos_le hb)))) Φ) := by
  have hprodT := h.hasProductTerms_rangeInteraction hprod fun _ ↦ s
  have hH : (h.rangeInteraction fun _ ↦ s).hamiltonian =
      reindex (groupEquiv (fun _ : 𝔼 ↦ ↥s) (planePos vtx))
        (groupEquiv (fun _ : 𝔼 ↦ ↥s) (planePos vtx))
        (boxMatrix (boxConfig fun _ : 𝔼 ↦ s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) := by
    rw [h.hamiltonian_rangeInteraction hS, sum_terms_eq_boxMatrix]
  have hΦ' := hΦ.group (planePos vtx)
  rw [← hH] at hΦ'
  have hcomm' : ∀ w, ∀ a ∈ (𝔏.group (planePos vtx)).carrier w,
      Commute (h.rangeInteraction fun _ ↦ s).hamiltonian a := by
    rintro w _ ⟨a, ha, rfl⟩
    rw [hH]
    exact (commute_reindex_iff _).2 (hcomm w a ha).symm
  have hadm : ∀ w, IsAdmissibleSupport (rectangularDomain L L) D.R
      ((𝔏.group (planePos vtx)).region w) := fun w ↦ by
    refine ⟨(hne w).image _, fun y hy z hz ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hz
    have h1 := hR w e he e' he'
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top D.R) h1)
    exact ⟨p, by rw [← hp] at h1; exact_mod_cast h1⟩
  have hq := groupDim_mul_idleDim (K := ↥s) (card_planePos_le hb)
  refine ⟨padInteraction hq (h.rangeInteraction fun _ ↦ s) Δ, W, inferInstance,
    padSymmetry hq (𝔏.group (planePos vtx)), hasProductTerms_padInteraction hq hprodT, hadm,
    commute_padInteraction hq hcomm', E, ?_⟩
  rw [rectangleAreaLawState_embedVector hb]
  exact isInvariantGroundState_pad hq hprodT.isHermitian hΔ hcomm' hadm hΦ'

/-- A projected entangled pair state remains one, with the same bond dimensions, if the states of
the vertices get new labels. -/
theorem hasPEPSApproximation_relabel {L q : ℕ} {A c : ℝ}
    {Φ Φ' : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))}
    (π : SquareLatticeVertex L L → Equiv.Perm (Fin q)) (hΦ : ∀ x, Φ' (fun v ↦ π v (x v)) = Φ x)
    (h : HasPEPSApproximation A c L q Φ) : HasPEPSApproximation A c L q Φ' := by
  obtain ⟨B, h1, h2, h3, θ, h4⟩ := h
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.piCongrRight π : (SquareLatticeVertex L L → Fin q) ≃ _)
  have hB : pepsVector (relabelTensor (fun v ↦ (π v).symm) B) = U (pepsVector B) := rfl
  have hΦ' : Φ' = U Φ := by
    ext x
    refine Eq.trans ?_ (hΦ fun v ↦ (π v).symm (x v))
    simp only [Equiv.apply_symm_apply]
  refine ⟨relabelTensor (fun v ↦ (π v).symm) B, h1, h2, ?_, θ, ?_⟩
  · rw [hB]
    exact fun h ↦ h3 (U.map_eq_zero_iff.1 h)
  · rw [hB, hΦ', U.norm_map, ← map_smul, ← map_smul, ← map_sub, U.norm_map]
    exact h4

/-- **An approximation by projected entangled pair states without a cutoff, from a gap.** For all
bounds `D`, `J`, `N`, `b`, `C`, `a` and every `Δ > 0` there are `h₀`, `A` and `c` with the following
property. Let `Ω` be a ground state of a planar Hamiltonian with the bounds `D` that is invariant
under a local symmetry, with a gap `Δ` **on the invariant functions** and with the tails `e^(-p M)`,
`M ≥ m₀`, `p = D.tailPower` (`LGT.LocalCutoff.IsPlanarGroundState`), on sites at the vertices of the
`L × L` square lattice, `L ≥ 2`, at most `b` at a vertex, with any set `κ` of states of a site. Let
every term be a sum of at most `N` products of contractions of the sites with coefficients of at
most `J`, and let the number of states with height at most `M` be at most `C e^(a M)`. Then there is
a unit vector `Φ` on the states with heights of at most `⌈log (L + h₀)⌉`, with `‖Ω - Φ‖ ≤ 1/L²`,
that is within `1/L`, up to a phase, of the normalized vector of a projected entangled pair state on
the vertices, with the sites at a vertex as its physical space, and with bond dimensions at most `A
L^c`. The states of the sites at a vertex are labelled in any way by numbers below `|s|^b`, for
`|s|` the number of states of a site.

**The gap `Δ` is a hypothesis.** The constants do not depend on `L`, on the sites, on `κ` or on the
Hamiltonian. -/
theorem exists_hasPEPSApproximation_site (D : PlanarBounds) (hR : 1 ≤ D.R) (J : ℝ) (N : ℕ) {Δ : ℝ}
    (hΔ : 0 < Δ) (m₀ b : ℕ) (C : ℝ) (a : ℕ) :
    ∃ (h₀ : ℕ) (A c : ℝ), 0 < A ∧ 0 < c ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼]
      [DecidableEq 𝔼] [Nonempty 𝔼] [DecidableEq κ] [Fintype P] {L : ℕ}
      {vtx : 𝔼 → SquareLatticeVertex L L} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {W : Type} [Fintype W]
      {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}, 2 ≤ L →
      (∀ v, Fintype.card {e // vtx e = v} ≤ b) →
      IsPlanarHamiltonian D (planePos vtx) T S f u o →
      (∀ p, HasSiteProducts (S p) (T p) J N) →
      (∀ M : ℕ, ((states f M).card : ℝ) ≤ C * Real.exp (a * M)) →
      IsPlanarGroundState D (planePos vtx) T f u 𝒰 Sg D.tailPower m₀ Ω E₀ Δ →
      ∃ Φ : EuclideanSpace ℂ (Config fun _ : 𝔼 ↦ states f (uniformHeight (L + h₀))),
        ‖Φ‖ = 1 ∧
        ‖Ω - boxIncl (boxConfig fun _ : 𝔼 ↦ states f (uniformHeight (L + h₀))) Φ‖ ≤
          ((L : ℝ) ^ 2)⁻¹ ∧
        ∀ j : ∀ v, ({e // vtx e = v} → ↥(states f (uniformHeight (L + h₀)))) ↪
            Fin (Fintype.card (states f (uniformHeight (L + h₀))) ^ b),
          HasPEPSApproximation A c L (Fintype.card (states f (uniformHeight (L + h₀))) ^ b)
            (embedVector j Φ) := by
  classical
  have hΔ2 := half_pos hΔ
  obtain ⟨σ, C_A, C₁, C₂, D₀, N₁, N₂, hσ, hC_A, hD₀, HB⟩ := exists_stateBounds D J N hΔ m₀
  set J' := max J (D.degree * D.strength) + 1
  set N' := D.degree * N + 1
  have hJ' : 0 ≤ J' := by
    have : 0 ≤ D.degree * D.strength := mul_nonneg (Nat.cast_nonneg _) D.strength_pos.le
    positivity
  obtain ⟨A₁, k, c₁, L₀, hA₁, hc₁, hL₀, HP⟩ := exists_hasPEPSApproximation (R := D.R) (N := N')
    (J := J') (Δ := Δ / 2) (σ := σ) (C_A := C_A) (D₀ := (D₀ : ℝ)) (Ctpl := 24) (C₁ := C₁) (C₂ := C₂)
    (N₁ := N₁) (N₂ := N₂) hR hJ' hΔ2 hσ hC_A (by exact_mod_cast hD₀) le_rfl
  obtain ⟨n₀, hn₀2, HU⟩ := exists_uniform_cutoff D hΔ 200
    (p := D.tailPower) (by rw [PlanarBounds.tailPower]; omega) m₀
  -- the number of states of a site is at most `W L^a`
  set W : ℝ := max C 1 * (Real.exp 1 * (1 + n₀)) ^ a with hW
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hn₀R : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (le_max_right _ _)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le he1 (by linarith)))
  obtain ⟨x₀, hx₀⟩ := exists_add_mul_log_le (L₀ * (1 + b * Real.log W)) (L₀ * (b * a))
  set L₁ : ℕ := ⌈x₀⌉₊ with hL₁
  set Q : ℝ := (W * (L₁ : ℝ) ^ a) ^ b with hQ
  refine ⟨n₀, max (A₁ * W ^ (b * k)) (max 1 (Q ^ (L₁ * L₁))), c₁ + b * a * k,
    lt_max_of_lt_left (by positivity), by positivity, ?_⟩
  intro 𝔼 κ P₀ _ _ hne _ _ L vtx T₀ S₀ f u o W' _ 𝒰 Sg Ω E₀' hL hb h₀ hprod₀ hcard hΩ₀
  obtain ⟨m, g, E₀, hS, h, hΩ⟩ := hΩ₀.exists_nonempty_terms h₀
  set T := T₀ ∘ g
  set S := S₀ ∘ g
  have hprod : ∀ p, HasSiteProducts (S p) (T p) J N := fun p ↦ hprod₀ (g p)
  have hL0 : 0 < L := by omega
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hb1 : b ≠ 0 := by
    obtain ⟨e⟩ := hne
    have h1 := hb (vtx e)
    have h2 : 0 < Fintype.card {e' // vtx e' = vtx e} := Fintype.card_pos_iff.2 ⟨⟨e, rfl⟩⟩
    omega
  set n := L + n₀ with hn
  have hnR : (2 : ℝ) ≤ n := by rw [hn]; push_cast; linarith
  have hext : extent (rectangularDomain L L) < n :=
    extent_rectangularDomain_lt (by omega) (Nat.le_add_right _ _)
  obtain ⟨E₁, Φ, hΦg, hd, hclose⟩ := HU n (Nat.le_add_left _ _) hne hext.le h hΩ
  have hΦ := hΦg.norm_eq_one
  have hinv : ((n : ℝ) ^ 200)⁻¹ ≤ (n : ℝ)⁻¹ := by
    refine inv_anti₀ (by linarith) ?_
    calc (n : ℝ) = n ^ 1 := (pow_one _).symm
      _ ≤ n ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hinv2 : ((n : ℝ) ^ 200)⁻¹ ≤ ((L : ℝ) ^ 2)⁻¹ := by
    have hLn : (L : ℝ) ≤ n := by rw [hn]; push_cast; linarith
    refine inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by linarith) hLn 2).trans ?_)
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨Φ, hΦ, hd.trans hinv2, fun j ↦ ?_⟩
  have hbounds := HB hne (preconnected_rectangularDomain L) hS h hprod hΩ n hext
    (fun _ ↦ states f (uniformHeight n)) Φ hΦ
    (hd.trans (hinv.trans (by rw [one_div]; exact inv_anti₀ two_pos hnR))) hclose
  -- the number of states
  have hq₁1 : 1 ≤ Fintype.card ↥(states f (uniformHeight n)) := by
    by_contra h1
    have h2 : IsEmpty ↥(states f (uniformHeight n)) := Fintype.card_eq_zero_iff.1 (by omega)
    obtain ⟨e⟩ := hne
    have h3 : IsEmpty (Config fun _ : 𝔼 ↦ ↥(states f (uniformHeight n))) :=
      ⟨fun x ↦ h2.false (x e)⟩
    have h4 : Φ = 0 := Subsingleton.elim _ _
    rw [h4, norm_zero] at hΦ
    exact zero_ne_one hΦ
  have hq₁W : (Fintype.card ↥(states f (uniformHeight n)) : ℝ) ≤ W * (L : ℝ) ^ a :=
    card_le_of_card_states_le hL (by rw [Fintype.card_coe]; exact hcard _)
  have _ : Nonempty ↥(states f (uniformHeight n)) := Fintype.card_pos_iff.1 hq₁1
  -- the labels that come from the idle factors
  have hground := isProductTermGroundState_embedVector hb h hS hprod hΔ2 hΦg
    (fun w a ha ↦ hΩ.symmetry.commute_boxMatrix _ ha) hΩ.symmetry.nonempty hΩ.symmetry.edist_le
  have hrect := rectangleAreaLawState_embedVector (K := ↥(states f (uniformHeight n))) hb Φ
  obtain ⟨π, hπ⟩ := exists_perm_embedVector (X := fun _ : 𝔼 ↦ ↥(states f (uniformHeight n)))
    (renameLabels (rectangleSiteEquiv L L) (padLabel (pos := planePos vtx)
      (groupDim_mul_idleDim (K := ↥(states f (uniformHeight n))) (card_planePos_le hb)))) j
  refine hasPEPSApproximation_relabel π (hπ Φ) ?_
  have hbounds' := hbounds.congr
    (X' := fun _ ↦ Fin (Fintype.card ↥(states f (uniformHeight n)) ^ b)) fun A ↦
    (regionEntropy_padVector
      (groupDim_mul_idleDim (K := ↥(states f (uniformHeight n))) (card_planePos_le hb))
      (groupVector (planePos vtx) Φ) A)
  rw [← hrect] at hbounds'
  have hunit := (norm_embedVector (X := fun _ : 𝔼 ↦ ↥(states f (uniformHeight n)))
    (renameLabels (rectangleSiteEquiv L L) (padLabel (pos := planePos vtx)
      (groupDim_mul_idleDim (K := ↥(states f (uniformHeight n))) (card_planePos_le hb)))) Φ).trans
    hΦ
  clear hπ hrect
  have hP' := HP (Fintype.card ↥(states f (uniformHeight n)) ^ b)
  generalize embedVector (X := fun _ : 𝔼 ↦ ↥(states f (uniformHeight n)))
    (renameLabels (rectangleSiteEquiv L L) (padLabel (pos := planePos vtx)
      (groupDim_mul_idleDim (K := ↥(states f (uniformHeight n))) (card_planePos_le hb)))) Φ = χ
    at hunit hground hbounds' ⊢
  clear π j
  replace hP' := fun h1 h2 ↦ hP' h1 L hL h2 χ hground hbounds'
  clear hground hbounds' hbounds hclose hΦg hd
  generalize Fintype.card ↥(states f (uniformHeight n)) = q₁ at *
  have hq₁R : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁1
  have hc0 : 0 ≤ c₁ + b * a * k := by positivity
  -- the exact tensor network of a small lattice
  rcases lt_or_ge L L₁ with hsmall | hlarge
  · refine (hasPEPSApproximation_of_small_size (pow_pos hq₁1 b) hL0 hsmall.le 1 _ hc0 _
      hunit).mono_prefactor (max_le (le_max_of_le_right (le_max_left _ _))
        (le_max_of_le_right (le_max_of_le_right ?_)))
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [hQ]
    refine pow_le_pow_left₀ (by positivity) (hq₁W.trans ?_) b
    gcongr
  rcases Nat.lt_or_ge q₁ 2 with hq1 | hq2
  · obtain rfl : q₁ = 1 := by omega
    refine (hasPEPSApproximation_of_small_size (pow_pos hq₁1 b) hL0 le_rfl 1 _ hc0 _
      hunit).mono_prefactor (max_le (le_max_of_le_right (le_max_left _ _))
        (le_max_of_le_right (le_max_of_le_left ?_)))
    simp
  -- the large lattices
  have hq2' : 2 ≤ q₁ ^ b := hq2.trans (Nat.le_self_pow hb1 _)
  have hlarge' : L₀ * (1 + Real.log ((q₁ ^ b : ℕ) : ℝ)) ≤ L := by
    have h1 : Real.log ((q₁ ^ b : ℕ) : ℝ) ≤ b * Real.log W + b * a * Real.log L := by
      push_cast
      rw [Real.log_pow]
      have h2 := Real.log_le_log (by linarith) hq₁W
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) b)
      linarith
    refine le_trans ?_ (hx₀ L ((Nat.le_ceil _).trans (by exact_mod_cast hlarge)))
    calc _ ≤ L₀ * (1 + (b * Real.log W + b * a * Real.log L)) := by gcongr
      _ = _ := by ring
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := hP' hq2' hlarge'
  refine ⟨B, hB1, fun e ↦ (hB2 e).trans ?_, hB3, hB4⟩
  have hL1 : (0 : ℝ) < L := by linarith
  calc A₁ * ((q₁ ^ b : ℕ) : ℝ) ^ k * (L : ℝ) ^ c₁
      ≤ A₁ * ((W * (L : ℝ) ^ a) ^ b) ^ k * (L : ℝ) ^ c₁ := by
        push_cast
        gcongr
    _ = A₁ * W ^ (b * k) * ((L : ℝ) ^ (b * a * k) * (L : ℝ) ^ c₁) := by ring
    _ = A₁ * W ^ (b * k) * (L : ℝ) ^ (c₁ + b * a * k) := by
        rw [Real.rpow_add hL1, mul_comm ((L : ℝ) ^ c₁)]
        congr 2
        rw [← Real.rpow_natCast]
        push_cast
        rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **A projected entangled pair state near a state without a cutoff.** There is a unit vector `χ`
of the sites with states in the finite set `s`, within `ε` of `Ω` and with every site `e` in the set
`good e`, that is a multiple of the vector of a projected entangled pair state on the vertices of
the `L × L` square lattice, with the sites at a vertex as its physical space and with bond
dimensions at most `A L^c`. The states of the sites at the vertex `v` are labelled by `j v`. -/
def HasNearbySitePEPS {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {L b : ℕ}
    {vtx : 𝔼 → SquareLatticeVertex L L} {s : Finset κ}
    (j : ∀ v, ({e // vtx e = v} → ↥s) ↪ Fin (Fintype.card ↥s ^ b)) (good : 𝔼 → κ → Prop)
    (A c ε : ℝ) (Ω : ConfigL2 𝔼 κ) : Prop :=
  ∃ (χ : EuclideanSpace ℂ (Config fun _ : 𝔼 ↦ ↥s))
    (B : Tensor (squareLatticeGraph L L) (Fintype.card ↥s ^ b)) (z : ℂ), ‖χ‖ = 1 ∧
    ‖Ω - boxIncl (boxConfig fun _ : 𝔼 ↦ s) χ‖ ≤ ε ∧ (∀ k, χ k ≠ 0 → ∀ e, good e (k e)) ∧
    embedVector j χ = z • pepsVector B ∧
    (∀ e, 0 < B.bondDim e) ∧ ∀ e, (B.bondDim e : ℝ) ≤ A * (L : ℝ) ^ c

/-- **Projected entangled pair states near a ground state without a cutoff, from a gap on the
invariant functions.** This is `LGT.LocalCutoff.exists_hasPEPSApproximation_site` for `Ω` itself: a
unit vector within `3/(2 L)` of `Ω`, on states with heights of at most `⌈log (L + h₀)⌉`, is a
multiple of a projected entangled pair state with bond dimensions at most `A L^c`. If every site `e`
of `Ω` is in the set `good e`, so is that of the vector. **The gap `Δ` and the tails
are hypotheses.** -/
theorem exists_hasNearbySitePEPS_of_groundState (D : PlanarBounds) (hR : 1 ≤ D.R) (J : ℝ) (N : ℕ)
    {Δ : ℝ} (hΔ : 0 < Δ) (m₀ b : ℕ) (C : ℝ) (a : ℕ) :
    ∃ (h₀ : ℕ) (A c : ℝ), 0 < A ∧ 0 < c ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼]
      [DecidableEq 𝔼] [Nonempty 𝔼] [DecidableEq κ] [Fintype P] {L : ℕ}
      {vtx : 𝔼 → SquareLatticeVertex L L} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {W : Type} [Fintype W]
      {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}, 2 ≤ L →
      (∀ v, Fintype.card {e // vtx e = v} ≤ b) →
      IsPlanarHamiltonian D (planePos vtx) T S f u o →
      (∀ p, HasSiteProducts (S p) (T p) J N) →
      (∀ M : ℕ, ((states f M).card : ℝ) ≤ C * Real.exp (a * M)) →
      IsPlanarGroundState D (planePos vtx) T f u 𝒰 Sg D.tailPower m₀ Ω E₀ Δ →
      ∀ good : 𝔼 → κ → Prop, (∀ k, Ω k ≠ 0 → ∀ e, good e (k e)) →
      ∀ j : ∀ v, ({e // vtx e = v} → ↥(states f (uniformHeight (L + h₀)))) ↪
          Fin (Fintype.card (states f (uniformHeight (L + h₀))) ^ b),
        HasNearbySitePEPS j good A c (3 / (2 * L)) Ω := by
  obtain ⟨h₀, A, c, hA, hc, H⟩ := exists_hasPEPSApproximation_site D hR J N hΔ m₀ b C a
  refine ⟨h₀, A, c, hA, hc, ?_⟩
  intro 𝔼 κ P _ _ hne _ _ L vtx T S f u o W _ 𝒰 Sg Ω E₀ hL hb h hprod hcard hΩ good hgood j
  obtain ⟨Φ, hΦ, hd, hP⟩ := H hL hb h hprod hcard hΩ
  obtain ⟨B, hB1, hB2, hB3, θ, hθ⟩ := hP j
  have hs : Nonempty ↥(states f (uniformHeight (L + h₀))) := by
    by_contra h1
    rw [not_nonempty_iff] at h1
    obtain ⟨e⟩ := hne
    have h3 : IsEmpty (Config fun _ : 𝔼 ↦ ↥(states f (uniformHeight (L + h₀)))) :=
      ⟨fun x ↦ h1.false (x e)⟩
    have h4 : Φ = 0 := Subsingleton.elim _ _
    rw [h4, norm_zero] at hΦ
    exact zero_ne_one hΦ
  set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I) with hw
  have hw1 : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hB0 : 0 < ‖pepsVector B‖ := norm_pos_iff.2 hB3
  set z : ℂ := w⁻¹ * ((‖pepsVector B‖⁻¹ : ℝ) : ℂ) with hz
  have hz1 : ‖z‖ = ‖pepsVector B‖⁻¹ := by
    rw [hz, norm_mul, norm_inv, hw1, inv_one, one_mul, Complex.norm_real, norm_inv, norm_norm]
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLi : (L : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos hLR
  have h1 : ((L : ℝ) ^ 2)⁻¹ ≤ 1 / 2 * (L : ℝ)⁻¹ := by
    rw [sq, mul_inv]
    exact mul_le_mul_of_nonneg_right hLi (by positivity)
  have h2 : 1 / 2 * (L : ℝ)⁻¹ + (L : ℝ)⁻¹ = 3 / (2 * (L : ℝ)) := by
    field_simp
    ring
  have hz' : ‖z • pepsVector B‖ = 1 := by rw [norm_smul, hz1, inv_mul_cancel₀ hB0.ne']
  have hθ' : ‖embedVector j Φ - z • pepsVector B‖ ≤ (L : ℝ)⁻¹ := by
    refine le_trans (le_of_eq ?_) hθ
    rw [← one_mul ‖embedVector j Φ - _‖, ← hw1, ← norm_smul, norm_sub_rev, smul_sub, hz, smul_smul,
      mul_inv_cancel_left₀ hw0]
  obtain ⟨χ, B', z', h3, h4, h5, h6, h7, -⟩ := exists_invariant_of_near (I := Empty) (γ := Empty)
    (G := squareLatticeGraph L L) hb j hΩ.ground.norm_eq_one hgood (S := fun i ↦ i.elim)
    (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) (Θ := fun i ↦ i.elim)
    (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim)
    (fun i ↦ i.elim)
    (Φ := Φ) (A := B) (z := z) (δ₁ := 1 / 2 * (L : ℝ)⁻¹) (δ₂ := (L : ℝ)⁻¹) hz' (hd.trans h1) hθ'
    (by linarith)
  refine ⟨χ, B', z', h3, h4.trans h2.le, h5, h6, fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [h7]
    simpa using hB1 e
  · rw [h7]
    simpa using hB2 e

/-- **Projected entangled pair states near a ground state without a cutoff, from a gap on the
invariant functions and bounded heights.** The tails of
`LGT.LocalCutoff.exists_hasNearbySitePEPS_of_groundState` follow from the gap `Δ` on the invariant
functions if the height of every site is larger than `m₀` with probability at most `1/4`
(`LGT.LocalCutoff.exists_isPlanarGroundState_of_height_le`). The heights of the vector are at most
`(K + 1) ⌈log (L + h₀)⌉ + K`, with `K` a function of the bounds, `Δ` and `m₀`.

**The bound of the heights is a hypothesis on `Ω`**, next to the gap. It is not a consequence of
the gap on the invariant functions. -/
theorem exists_hasNearbySitePEPS_of_height_le (D : PlanarBounds) (hR : 1 ≤ D.R) (J : ℝ) (N : ℕ)
    {Δ : ℝ} (hΔ : 0 < Δ) (m₀ b : ℕ) (C : ℝ) (a : ℕ) :
    ∃ (K h₀ : ℕ) (A c : ℝ), 0 < A ∧ 0 < c ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼]
      [DecidableEq 𝔼] [Nonempty 𝔼] [DecidableEq κ] [Fintype P] {L : ℕ}
      {vtx : 𝔼 → SquareLatticeVertex L L} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {W : Type} [Fintype W]
      {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}, 2 ≤ L →
      (∀ v, Fintype.card {e // vtx e = v} ≤ b) →
      IsPlanarHamiltonian D (planePos vtx) T S f u o →
      (∀ p, HasSiteProducts (S p) (T p) J N) →
      (∀ M : ℕ, ((states f M).card : ℝ) ≤ C * Real.exp (a * M)) →
      IsPlanarSymmetry D (planePos vtx) T f u 𝒰 Sg →
      IsGappedGroundStateOn (invariantSubspace f 𝒰) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      (∀ e, ‖cut {k : 𝔼 → κ | m₀ < f (k e)} Ω‖ ^ 2 ≤ 1 / 4) →
      ∀ good : 𝔼 → κ → Prop, (∀ k, Ω k ≠ 0 → ∀ e, good e (k e)) →
      ∀ j : ∀ v, ({e // vtx e = v} → ↥(states f ((K + 1) * uniformHeight (L + h₀) + K))) ↪
          Fin (Fintype.card (states f ((K + 1) * uniformHeight (L + h₀) + K)) ^ b),
        HasNearbySitePEPS j good A c (3 / (2 * L)) Ω := by
  obtain ⟨K, m, Hm⟩ := exists_isPlanarGroundState_of_height_le D hΔ m₀ D.tailPower
  obtain ⟨h₀, A, c, hA, hc, H⟩ := exists_hasNearbySitePEPS_of_groundState (D.coarsen K) hR J N hΔ
    m b (C * Real.exp (a * K)) (a * (K + 1))
  refine ⟨K, h₀, A, c, hA, hc, ?_⟩
  intro 𝔼 κ P _ _ _ _ _ L vtx T S f u o W _ 𝒰 Sg Ω E₀ hL hb h hprod hcard hU hΩ h0 good hgood
  rw [← states_div]
  refine H hL hb (h.coarsen K) hprod (fun M ↦ ?_) (Hm h hU hΩ h0) good hgood
  rw [states_div]
  refine (hcard _).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- **Projected entangled pair states near a gapped ground state without a cutoff.** This is
`LGT.LocalCutoff.exists_hasNearbySitePEPS_of_groundState` for a normalized ground state with a gap
`Δ` on all states, for which the tails are a theorem. **The gap `Δ` is a hypothesis.** -/
theorem exists_hasNearbySitePEPS (D : PlanarBounds) (hR : 1 ≤ D.R) (J : ℝ) (N : ℕ) {Δ : ℝ}
    (hΔ : 0 < Δ) (b : ℕ) (C : ℝ) (a : ℕ) :
    ∃ (h₀ : ℕ) (A c : ℝ), 0 < A ∧ 0 < c ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼]
      [DecidableEq 𝔼] [Nonempty 𝔼] [DecidableEq κ] [Fintype P] {L : ℕ}
      {vtx : 𝔼 → SquareLatticeVertex L L} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}, 2 ≤ L →
      (∀ v, Fintype.card {e // vtx e = v} ≤ b) →
      IsPlanarHamiltonian D (planePos vtx) T S f u o →
      (∀ p, HasSiteProducts (S p) (T p) J N) →
      (∀ M : ℕ, ((states f M).card : ℝ) ≤ C * Real.exp (a * M)) →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      ∀ good : 𝔼 → κ → Prop, (∀ k, Ω k ≠ 0 → ∀ e, good e (k e)) →
      ∀ j : ∀ v, ({e // vtx e = v} → ↥(states f (uniformHeight (L + h₀)))) ↪
          Fin (Fintype.card (states f (uniformHeight (L + h₀))) ^ b),
        HasNearbySitePEPS j good A c (3 / (2 * L)) Ω := by
  obtain ⟨m, Hm⟩ := exists_isPlanarGroundState D D.tailPower
  obtain ⟨h₀, A, c, hA, hc, H⟩ := exists_hasNearbySitePEPS_of_groundState D hR J N hΔ m b C a
  exact ⟨h₀, A, c, hA, hc, fun hL hb h hprod hcard hΩ ↦ H hL hb h hprod hcard (Hm h hΔ.le hΩ)⟩

theorem HasNearbySitePEPS.mono {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {L b : ℕ}
    {vtx : 𝔼 → SquareLatticeVertex L L} {s : Finset κ}
    {j : ∀ v, ({e // vtx e = v} → ↥s) ↪ Fin (Fintype.card ↥s ^ b)} {good : 𝔼 → κ → Prop}
    {A c ε ε' : ℝ} {Ω : ConfigL2 𝔼 κ} (h : HasNearbySitePEPS j good A c ε Ω) (hε : ε ≤ ε') :
    HasNearbySitePEPS j good A c ε' Ω := by
  obtain ⟨χ, B, z, h1, h2, h3⟩ := h
  exact ⟨χ, B, z, h1, h2.trans hε, h3⟩

/-- **The network may be taken invariant.** Let `Ω` be a normalized vector with every site `e` in
the set `good e`, invariant under operators `Θ i g`. Let `Θ i g` act on sites `S i` at a vertex
`h i` and at some of its neighbors `N i`, such that an edge of the lattice is between `h i` and
`N i` for at most one `i` (`hedge`). Let the `Θ i g` be closed under the adjoint for every `i`,
commute for different `i`, commute with the cutoff to `s`, and preserve the sets `good e`. If a
multiple of a projected entangled pair state with bond dimensions at most `A L^c` is a unit
vector within `ε < 1` of `Ω`, on the states in `s`, then there is one with bond dimensions at
most `|s|^(2 b) A L^c` that is **invariant under all `Θ i g`**, within the same distance `ε`. -/
theorem HasNearbySitePEPS.exists_invariant {𝔼 κ I γ : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
    [Nonempty 𝔼] [Finite I] {L b : ℕ} {vtx : 𝔼 → SquareLatticeVertex L L} {s : Finset κ}
    {j : ∀ v, ({e // vtx e = v} → ↥s) ↪ Fin (Fintype.card ↥s ^ b)} {good : 𝔼 → κ → Prop}
    {A c ε : ℝ} {Ω : ConfigL2 𝔼 κ} (H : HasNearbySitePEPS j good A c ε Ω)
    (hb : ∀ v, Fintype.card {e // vtx e = v} ≤ b) (hΩ : ‖Ω‖ = 1) (hε : ε < 1)
    (hgood : ∀ k, Ω k ≠ 0 → ∀ e, good e (k e)) {S : I → Finset 𝔼} (h : I → SquareLatticeVertex L L)
    (N : I → Finset (SquareLatticeVertex L L))
    (hN : ∀ i, ∀ w ∈ N i, (squareLatticeGraph L L).Adj (h i) w)
    (hedge : ∀ i i' (e : Edge (squareLatticeGraph L L)), IsSpoke (h i) (N i) e →
      IsSpoke (h i') (N i') e → i = i')
    (hS : ∀ i, ∀ e ∈ S i, vtx e ∈ insert (h i) (N i))
    {Θ : I → γ → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hmem : ∀ i g, Θ i g ∈ (configNet 𝔼 κ).region (S i))
    (hadj : ∀ i g, ∃ g', ContinuousLinearMap.adjoint (Θ i g) = Θ i g')
    (hcomm : ∀ i i', i ≠ i' → ∀ g g', Commute (Θ i g) (Θ i' g'))
    (hcut : ∀ i g ψ, cut (Set.range (boxConfig fun _ : 𝔼 ↦ s)) (Θ i g ψ) =
      Θ i g (cut (Set.range (boxConfig fun _ : 𝔼 ↦ s)) ψ))
    (hpres : ∀ i g k k', Θ i g (ketL2 k') k ≠ 0 → ∀ e, good e (k e) ↔ good e (k' e))
    (hinv : ∀ i g, Θ i g Ω = Ω) :
    ∃ (χ : EuclideanSpace ℂ (Config fun _ : 𝔼 ↦ ↥s))
      (B : Tensor (squareLatticeGraph L L) (Fintype.card ↥s ^ b)) (z : ℂ), ‖χ‖ = 1 ∧
      ‖Ω - boxIncl (boxConfig fun _ : 𝔼 ↦ s) χ‖ ≤ ε ∧ (∀ k, χ k ≠ 0 → ∀ e, good e (k e)) ∧
      embedVector j χ = z • pepsVector B ∧ (∀ e, 0 < B.bondDim e) ∧
      (∀ e, (B.bondDim e : ℝ) ≤ (Fintype.card ↥s : ℝ) ^ (2 * b) * A * (L : ℝ) ^ c) ∧
      ∀ i g, Θ i g (boxIncl (boxConfig fun _ : 𝔼 ↦ s) χ) =
        boxIncl (boxConfig fun _ : 𝔼 ↦ s) χ := by
  classical
  have _ := Fintype.ofFinite I
  obtain ⟨χ, B, z, hχ, hd, -, hB, hB1, hB2⟩ := H
  have hs : Nonempty ↥s := by
    by_contra h1
    rw [not_nonempty_iff] at h1
    have h3 : IsEmpty (Config fun _ : 𝔼 ↦ ↥s) := ⟨fun x ↦ h1.false (x (Classical.arbitrary 𝔼))⟩
    have h4 : χ = 0 := Subsingleton.elim _ _
    rw [h4, norm_zero] at hχ
    exact zero_ne_one hχ
  have _ : NeZero (Fintype.card ↥s ^ b) := ⟨(pow_pos Fintype.card_pos _).ne'⟩
  obtain ⟨χ', B', z', h1, h2, h3, h4, h5, h6⟩ := exists_invariant_of_near hb j hΩ hgood h N hN hS
    hmem hadj hcomm hcut hpres hinv (Φ := χ) (A := B) (z := z) (δ₁ := ε) (δ₂ := 0)
    (by
      change ‖z • pepsVector B‖ = 1
      rw [← hB, norm_embedVector, hχ])
    hd (by
      change ‖embedVector j χ - z • pepsVector B‖ ≤ 0
      rw [hB, sub_self, norm_zero]) (by simpa using hε)
  refine ⟨χ', B', z', h1, by simpa using h2, h3, h4, fun e ↦ ?_, fun e ↦ ?_, h6⟩
  · rw [h5]
    exact Nat.mul_pos (hB1 e) (Finset.prod_pos fun x _ ↦ spokeDim_pos _ _ _)
  · have h7 : ∏ i, spokeDim (Fintype.card ↥s ^ b) (h i) (N i) e ≤ (Fintype.card ↥s ^ b) ^ 2 := by
      by_cases h8 : ∃ i, IsSpoke (h i) (N i) e
      · obtain ⟨i, hi⟩ := h8
        rw [Finset.prod_eq_single i fun i' _ hi' ↦
          spokeDim_of_not_isSpoke fun h9 ↦ hi' (hedge _ _ e h9 hi), spokeDim_of_isSpoke hi, sq]
        exact fun h ↦ (h (Finset.mem_univ i)).elim
      · push Not at h8
        rw [Finset.prod_eq_one fun i _ ↦ spokeDim_of_not_isSpoke (h8 i)]
        exact Nat.one_le_pow _ _ (pow_pos Fintype.card_pos _)
    have h8 : ((∏ i, spokeDim (Fintype.card ↥s ^ b) (h i) (N i) e : ℕ) : ℝ) ≤
        (Fintype.card ↥s : ℝ) ^ (2 * b) := by
      rw [mul_comm, pow_mul]
      exact_mod_cast h7
    rw [h5, Nat.cast_mul]
    calc _ ≤ (A * (L : ℝ) ^ c) * (Fintype.card ↥s : ℝ) ^ (2 * b) :=
          mul_le_mul (hB2 e) h8 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hB2 e))
      _ = _ := by ring

end LocalCutoff

end LGT

end
