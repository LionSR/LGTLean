/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupMatter
import LGTLean.Examples.CompactGroupPEPS
import LGTLean.Models.YangMills.MatterSitesGauss
import LGTLean.Models.YangMills.MatterSitesSymmetry

/-!
# Projected entangled pair states for a compact gauge group with matter, without a cutoff

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + β̄_p tr U_p†) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`
be the Hamiltonian of a compact matrix group with matter that commutes at different vertices, on the
`(L + 1) × (L + 1)` square of vertices, as in `LGTLean/Examples/CompactGroupMatter.lean`. The
sites are the links and the vertices, and a link has infinitely many states.

* `LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_of_gap`: if a gauge-invariant ground state `Ω`
  has a gap `Δ` on all states, then a unit vector within `3/(2 (L + 1))` of `Ω` is a multiple of a
  projected entangled pair state on the vertices, with the matter at a vertex and its outgoing links
  as the physical space, on the states of the links with `E² ≤ C ⌈log (L + 1 + h₀)⌉²`. Its bond
  dimensions are at most `A (L + 1)^w`, **and it is invariant under all gauge transformations of
  the links and the matter**. **The gap is a hypothesis.**
* `LGT.YangMills.MatterSites.hasGaussPEPS_of_nearby`: a network near a gauge-invariant state may be
  taken gauge invariant.
* `LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_closeTerms`: the same for any terms that are close
  (`LGT.YangMills.MatterSites.IsCloseTerms`).
* `LGT.YangMills.IsLinkBasis.exists_groundState_matter_hasGaussPEPS`: the first statement at strong
  coupling and for heavy matter, `320 e N B < Δ₀`, **without a hypothesis on the gap**.

The vertices on the upper and right edges of the square have fewer than two outgoing links. The
states of the sites at a vertex are labelled in any way by numbers below `|s|³`, for `s` the states
of a site, and the vector vanishes on the labels that are not used.

**What is not claimed.** The matter operators at different vertices commute, so that fermions are
not covered. The vector of the network is gauge invariant; the single tensors are not shown to be
symmetric under a group action on the bonds. The exponent `w` is very large. The statements are
about a lattice at fixed couplings, uniform in its size, and not about a continuum limit.

*Proof.* This is the case of `LGT.LocalCutoff.exists_hasNearbySitePEPS` with at most three sites
at a vertex. The gauge transformation at a vertex acts on its matter and on its links, which are
carried by the vertex and by the vertices on its left and below it
(`LGT.YangMills.MatterSites.vertexGaugeL2_mem`), so that
`LGT.LocalCutoff.HasNearbySitePEPS.exists_invariant` applies.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks LGT.PEPS
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED

namespace MatterSites

variable {L : ℕ}

/-- The vertex of a site: a link is at the vertex where it begins. -/
def siteVertex (s : Link L ⊕ Vertex L) : SquareLatticeVertex (L + 1) (L + 1) :=
  Sum.elim (squareLinks L).src id s

theorem card_siteVertex_le (v : SquareLatticeVertex (L + 1) (L + 1)) :
    Fintype.card {s : Link L ⊕ Vertex L // siteVertex s = v} ≤ 3 := by
  classical
  rw [Fintype.card_subtype]
  refine le_trans (Finset.card_le_card fun s hs ↦ ?_)
    (card_sitePos_le (rectangleSiteEquiv (L + 1) (L + 1) v))
  exact Finset.mem_filter.2 ⟨Finset.mem_univ s,
    congrArg (rectangleSiteEquiv (L + 1) (L + 1)) (Finset.mem_filter.1 hs).2⟩

/-- A vertex as a vertex of the larger lattice in which every vertex of the square has two outgoing
links. -/
def outer (v : Vertex L) : Fin (L + 1 + 1) × Fin (L + 1 + 1) := (v.1.castSucc, v.2.castSucc)

theorem outer_injective : Function.Injective (outer (L := L)) := fun _ _ h ↦
  Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h))
    (Fin.castSucc_injective _ (congrArg Prod.snd h))

/-- The sites at a vertex are carried by the vertex and by the vertices on its left and below. -/
theorem siteVertex_mem {v : Vertex L} {s : Link L ⊕ Vertex L}
    (hs : s ∈ gaussSites (squareLinks L) v) :
    siteVertex s ∈ insert (hub (Nat.succ_pos L) (outer v)) (wings (Nat.succ_pos L) (outer v)) := by
  refine mem_insert_hub_wings (Nat.succ_pos L) (mem_vertices_star.2 ?_)
  rcases Finset.mem_insert.1 hs with rfl | hs
  · exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨⟨w, d⟩, he, rfl⟩ := Finset.mem_map.1 hs
    rcases (Finset.mem_filter.1 he).2 with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · fin_cases d
      · refine Or.inr (Or.inl ?_)
        simp [siteVertex, outer, squareLinks]
      · refine Or.inr (Or.inr ?_)
        simp [siteVertex, outer, squareLinks]

/-- The states with height at most `M` of a site with an idle factor. -/
theorem card_states_fst_le {κ m : Type*} [Fintype m] [Nonempty m] {f : κ → ℕ} {M : ℕ} :
    (states (fun x : κ × m ↦ f x.1) M).card ≤ (states f M).card * Fintype.card m := by
  classical
  by_cases h : {l | f l ≤ M}.Finite
  · rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_le_card fun x hx ↦ Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
    have h1 := le_of_mem_states hx
    unfold states
    rw [dite_eq_left h]
    simpa using h1
  · have h1 : ¬{x : κ × m | f x.1 ≤ M}.Finite := fun h2 ↦ h ((h2.image Prod.fst).subset
      fun l hl ↦ ⟨(l, Classical.arbitrary m), hl, rfl⟩)
    unfold states
    rw [dite_eq_right h1]
    simp

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]

/-- **A gauge-invariant projected entangled pair state with matter near a state without a cutoff.**
There is a unit vector `χ` of the links and the vertices with states of a site in the finite set `s`
that

* is within `ε` of `Ω`;
* vanishes on the configurations in which an idle factor is not in its idle state, so that it is
  a state of the gauge field on the links and of the matter at the vertices;
* is **fixed by all gauge transformations**;
* is a multiple of the vector of a projected entangled pair state on the `(L + 1) × (L + 1)`
  square of vertices, with the matter at a vertex and its outgoing links as the physical space, and
  with bond dimensions at most `A (L + 1)^w`.

The states of the sites at the vertex `v` are labelled by `j v`. -/
def HasGaussPEPS (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
    (matter : Vertex L → Matter D (Module.End ℂ Mm)) (o : κ) (μ₀ : m) {s : Finset (κ × m)}
    (j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} → ↥s) ↪ Fin (Fintype.card ↥s ^ 3))
    (A w ε : ℝ) (Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) : Prop :=
  ∃ (χ : EuclideanSpace ℂ (Config fun _ : Link L ⊕ Vertex L ↦ ↥s))
    (P : TNLean.PEPS.Tensor (squareLatticeGraph (L + 1) (L + 1)) (Fintype.card ↥s ^ 3)) (z : ℂ),
    ‖χ‖ = 1 ∧ ‖Ω - boxIncl (boxConfig fun _ : Link L ⊕ Vertex L ↦ s) χ‖ ≤ ε ∧
    (∀ k, χ k ≠ 0 → ∀ e, idleValue o μ₀ e (fun e' ↦ (k e').val) = 1) ∧
    embedVector j χ = z • TNLean.PEPS.Approximation.pepsVector P ∧ (∀ e, 0 < P.bondDim e) ∧
    (∀ e, (P.bondDim e : ℝ) ≤ A * ((L + 1 : ℕ) : ℝ) ^ w) ∧
    ∀ g, gaugeL2 b bm (squareLinks L) matter g
      (boxIncl (boxConfig fun _ : Link L ⊕ Vertex L ↦ s) χ) =
        boxIncl (boxConfig fun _ : Link L ⊕ Vertex L ↦ s) χ

/-- A power of a number of states that is at most a power of `x`. -/
theorem pow_mul_rpow_le {q W A w x : ℝ} {d : ℕ} (hA : 0 ≤ A) (hq : q ≤ W * x ^ d) (hx : 0 < x)
    (hq0 : 0 ≤ q := by positivity) :
    q ^ (2 * 3) * A * x ^ w ≤ W ^ 6 * A * x ^ (6 * d + w) := by
  calc _ ≤ (W * x ^ d) ^ (2 * 3) * A * x ^ w := by gcongr
    _ = W ^ 6 * A * (x ^ (6 * d) * x ^ w) := by ring
    _ = _ := by
      rw [Real.rpow_add hx]
      congr 2
      rw [← Real.rpow_natCast]
      push_cast
      rfl

/-- A state of a site with the idle factor in its idle state. -/
def IsIdle (o : κ) (μ₀ : m) (s : Link L ⊕ Vertex L) (x : κ × m) : Prop :=
  Sum.elim (fun _ ↦ x.2 = μ₀) (fun _ ↦ x.1 = o) s

theorem idleValue_eq_one_iff {o : κ} {μ₀ : m} {s : Link L ⊕ Vertex L}
    {k : Link L ⊕ Vertex L → κ × m} : idleValue o μ₀ s k = 1 ↔ IsIdle o μ₀ s (k s) := by
  classical
  have h (p : Prop) [Decidable p] : (if p then (1 : ℂ) else -1) = 1 ↔ p := by
    split_ifs with hp
    · simp [hp]
    · simp only [hp, iff_false]
      norm_num
  rcases s with e | v
  · exact h _
  · exact h _

/-- The sites of a state in which the idle factors are in their idle states. -/
theorem isIdle_of_ne_zero {o : κ} {μ₀ : m} {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
    (hidle : ∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0) :
    ∀ k, Ω k ≠ 0 → ∀ e, IsIdle o μ₀ e (k e) := fun k hk e ↦ by
  rw [← idleValue_eq_one_iff]
  by_contra h1
  exact hk (hidle k e h1)

/-- **From a network near a gauge-invariant state to a gauge-invariant network**, for any function
`ev` of the states of a link that the translations preserve. See
`LGT.YangMills.MatterSites.hasGaussPEPS_of_nearby` for the electric energy. -/
theorem hasGaussPEPS_of_nearby_of_translate {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ}
    {bm : Module.Basis m ℂ Mm} {μ₀ : m} (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hev : ∀ g g' k l, b.repr ((leftHom D g * rightHom D g') (b l)) k ≠ 0 → ev k = ev l)
    {matter : Vertex L → Matter D (Module.End ℂ Mm)} (hunit : ∀ x, IsUnitaryMatter bm (matter x))
    (hL : 1 ≤ L) {F : ℝ → ℕ} {N : ℕ}
    {j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} →
      ↥(states (fun x : κ × m ↦ F (ev x.1)) N)) ↪
        Fin (Fintype.card (states (fun x : κ × m ↦ F (ev x.1)) N) ^ 3)}
    {A w W : ℝ} {d : ℕ} (hA : 0 ≤ A)
    (hcard : ((states (fun x : κ × m ↦ F (ev x.1)) N).card : ℝ) ≤ W * ((L + 1 : ℕ) : ℝ) ^ d)
    {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} (hΩ : ‖Ω‖ = 1)
    (hinv : ∀ g, gaugeL2 b bm (squareLinks L) matter g Ω = Ω)
    (hidle : ∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0)
    (hnear : HasNearbySitePEPS (vtx := siteVertex) j (IsIdle o μ₀) A w
      (3 / (2 * (L + 1 : ℕ))) Ω) :
    HasGaussPEPS b bm matter o μ₀ j (W ^ 6 * A) (6 * d + w) (3 / (2 * (L + 1 : ℕ))) Ω := by
  classical
  have hLR : (2 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hL
  obtain ⟨χ, P, z, h1, h2, h3, h4, h5, h6, h7⟩ := hnear.exists_invariant card_siteVertex_le
    hΩ (by rw [div_lt_one (by positivity)]; linarith) (isIdle_of_ne_zero hidle)
    (S := gaussSites (squareLinks L)) (fun v ↦ hub (Nat.succ_pos L) (outer v))
    (fun v ↦ wings (Nat.succ_pos L) (outer v))
    (fun v u hu ↦ adj_hub_of_mem_wings (Nat.succ_pos L) hu)
    (fun v v' e he he' ↦ outer_injective (eq_of_isSpoke (Nat.succ_pos L) he he'))
    (fun v e he ↦ siteVertex_mem he)
    (Θ := fun v g ↦ gaugeL2 b bm (squareLinks L) matter (Pi.mulSingle v g))
    (fun v g ↦ vertexGaugeL2_mem hl hr hunit v g)
    (fun v g ↦ ⟨g⁻¹, by rw [adjoint_gaugeL2 hl hr hunit, Pi.mulSingle_inv]⟩)
    (fun v v' hv g g' ↦ commute_vertexGaugeL2 hl hr hunit hv g g')
    (fun v g ψ ↦ cut_gaugeL2_of_translate hl hr hunit hev _ (fun k k' hk ↦ by
      rw [BoxEntropy.mem_range_boxConfig, BoxEntropy.mem_range_boxConfig]
      exact forall_congr' fun e ↦ mem_states_congr (by rw [hk e])) ψ)
    (fun v g k k' hk e ↦ by
      rw [← idleValue_eq_one_iff, ← idleValue_eq_one_iff,
        idleValue_eq_of_gaugeL2_ne_zero hl hr hunit o μ₀ _ hk])
    (fun v g ↦ hinv _)
  refine ⟨χ, P, z, h1, h2, fun k hk e ↦ idleValue_eq_one_iff.2 (h3 k hk e), h4, h5,
    fun e ↦ (h6 e).trans ?_, fun g ↦ ?_⟩
  · refine pow_mul_rpow_le hA ?_ (by linarith)
    rwa [Fintype.card_coe]
  · exact gaugeL2_eq_of_vertex hl hr hunit h7 g

section Theorems

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- The number of the states of a site with an idle factor grows at most exponentially with the
height. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_card_states_fst_le [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) {C : ℝ} (hC : 0 < C) :
    ∃ (K : ℝ) (d : ℕ), ∀ M : ℕ, ((states (fun x : κ × m ↦ casimirHeight C (ev x.1)) M).card : ℝ) ≤
      K * Real.exp (d * M) := by
  have _ := Fintype.ofFinite m
  obtain ⟨K, hK⟩ := hb.exists_card_states_le hT hC
  refine ⟨K * Fintype.card m, 4 * Fintype.card n ^ 2, fun M ↦ ?_⟩
  by_cases h0 : Nonempty m
  · have h1 : ((states (fun x : κ × m ↦ casimirHeight C (ev x.1)) M).card : ℝ) ≤
        ((states (fun k ↦ casimirHeight C (ev k)) M).card : ℝ) * Fintype.card m := by
      exact_mod_cast card_states_fst_le (f := fun k ↦ casimirHeight C (ev k))
    calc _ ≤ _ := h1
      _ ≤ K * Real.exp ((4 * Fintype.card n ^ 2 : ℕ) * M) * Fintype.card m := by
        gcongr
        exact hK M
      _ = _ := by ring
  · have := not_nonempty_iff.1 h0
    simp [Finset.eq_empty_of_isEmpty]

/-- **From a network near a gauge-invariant state to a gauge-invariant network.** Let `Ω` be a unit
vector that is fixed by all gauge transformations and in which the idle factors are in their idle
states. A projected entangled pair state within `3/(2 (L + 1))` of `Ω`, on the finitely many states
of a site below a height, may be taken gauge invariant. If the number of these states is at most
`W (L + 1)^d`, its bond dimensions remain at most a power of `L + 1`. -/
theorem hasGaussPEPS_of_nearby (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) {bm : Module.Basis m ℂ Mm} {μ₀ : m}
    {matter : Vertex L → Matter D (Module.End ℂ Mm)} (hunit : ∀ x, IsUnitaryMatter bm (matter x))
    (hL : 1 ≤ L) {F : ℝ → ℕ} {N : ℕ}
    {j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} →
      ↥(states (fun x : κ × m ↦ F (ev x.1)) N)) ↪
        Fin (Fintype.card (states (fun x : κ × m ↦ F (ev x.1)) N) ^ 3)}
    {A w W : ℝ} {d : ℕ} (hA : 0 ≤ A)
    (hcard : ((states (fun x : κ × m ↦ F (ev x.1)) N).card : ℝ) ≤ W * ((L + 1 : ℕ) : ℝ) ^ d)
    {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} (hΩ : ‖Ω‖ = 1)
    (hinv : ∀ g, gaugeL2 b bm (squareLinks L) matter g Ω = Ω)
    (hidle : ∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0)
    (hnear : HasNearbySitePEPS (vtx := siteVertex) j (IsIdle o μ₀) A w
      (3 / (2 * (L + 1 : ℕ))) Ω) :
    HasGaussPEPS b bm matter o μ₀ j (W ^ 6 * A) (6 * d + w) (3 / (2 * (L + 1 : ℕ))) Ω :=
  hasGaussPEPS_of_nearby_of_translate (fun g ↦ (hb.isAdjoint_translations g).1)
    (fun g ↦ (hb.isAdjoint_translations g).2) (eq_of_translate_ne_zero hT hb.casimir_eq) hunit hL hA
    hcard hΩ hinv hidle hnear

/-- **Gauge-invariant projected entangled pair states for close terms, from a gap.** There is a
height of the states of a link, given by `C > 0`, with the following property. For all bounds
`0 < a₀ ≤ a₁`, `B` and `0 ≤ Δ₀ ≤ M₁` of the couplings and of the masses, all numbers `N'`, `d` and
`R ≥ 1` and every `Δ > 0` there are `h₀`, `A` and `w` as follows. Let `L ≥ 1`, let the couplings and
the matter satisfy `LGT.YangMills.MatterSites.IsMassive` with these numbers, and let the terms be
close (`LGT.YangMills.MatterSites.IsCloseTerms`). Let `Ω` be a normalized ground state with a gap
`Δ` on all states that is fixed by all gauge transformations and in which the idle factors are in
their idle states. Then `Ω` is within
`3/(2 (L + 1))` of a vector as in `LGT.YangMills.MatterSites.HasGaussPEPS`, with bond dimensions at
most `A (L + 1)^w` and with `E² ≤ C ⌈log (L + 1 + h₀)⌉²` on every link.

**The gap `Δ` is a hypothesis.** The constants do not depend on `L`, on the couplings and the matter
within the bounds or on `Ω`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_closeTerms [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) :
    ∃ C : ℝ, 0 < C ∧ IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D) ∧
    ∀ {a₀ a₁ B Δ₀ M₁ : ℝ} (N' k d : ℕ) {R : ℕ}, 1 ≤ R → 0 < a₀ → a₀ ≤ a₁ → 0 ≤ B → 0 ≤ Δ₀ →
      Δ₀ ≤ M₁ → ∀ {Δ : ℝ}, 0 < Δ → ∃ (h₀ : ℕ) (A w : ℝ), 0 < A ∧ 0 < w ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
      {t : Link L → ℂ} {M : Vertex L → m → ℝ} {S : Corner L ⊕ Link L → Finset (Link L ⊕ Vertex L)}
      {X X' : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)}
      {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ : ℝ},
      1 ≤ L → IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ →
      IsCloseTerms sitePos (fun k ↦ casimirHeight C (ev k)) S X X' (Fintype.card n) N' k d R →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
        (∑ p, couplingTerm X X' β t p) Ω E₀ Δ →
      (∀ g, gaugeL2 b bm (squareLinks L) matter g Ω = Ω) →
      (∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0) →
      ∀ j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} →
          ↥(states (fun x : κ × m ↦ casimirHeight C (ev x.1)) (uniformHeight (L + 1 + h₀)))) ↪
          Fin (Fintype.card (states (fun x : κ × m ↦ casimirHeight C (ev x.1))
            (uniformHeight (L + 1 + h₀))) ^ 3),
        HasGaussPEPS b bm matter o μ₀ j A w (3 / (2 * (L + 1 : ℕ))) Ω := by
  classical
  have _ := Fintype.ofFinite m
  have _ : Nonempty m := ⟨μ₀⟩
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C, hC, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  refine ⟨C, hC, isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC hb.casimir_eq hCD,
    fun {a₀ a₁ B Δ₀ M₁} N' k d₀ {R} hR ha₀ ha₁ hB hΔ₀ hM₁ {Δ} hΔ ↦ ?_⟩
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT ha₀
  have hZ' := hZ hb.haarInner_eq hb.casimir_eq
  obtain ⟨K', d, hKs⟩ := hb.exists_card_states_fst_le (m := m) hT hC
  obtain ⟨h₀, A, w, hA, hw, H⟩ := exists_hasNearbySitePEPS
    (matterBounds 3 (Fintype.card n) (Fintype.card m) d₀ R hC ha₀ ha₁ hB (hΔ₀.trans hM₁) Z)
    hR B (2 * N') hΔ 3 K' d
  set W : ℝ := max K' 1 * (Real.exp 1 * (1 + h₀)) ^ d with hW
  have hW0 : 0 < W := by positivity
  refine ⟨h₀, W ^ 6 * A, 6 * d + w, by positivity, by positivity, ?_⟩
  intro L matter a β t M S X X' Ω E₀ hL h hX hΩ hinv hidle j
  have hnear := H (L := L + 1) (vtx := siteVertex) (by omega) card_siteVertex_le
    (h.isPlanarHamiltonian hev hb.ev_vacuum hC ha₀ ha₁ hB hΔ₀ hM₁ hX hZ')
    (fun p ↦ ((hX.isSiteTerm p).hasSiteProducts _).mono subset_rfl (h.norm_le p) le_rfl) hKs hΩ
    (IsIdle o μ₀) (isIdle_of_ne_zero hidle) j
  exact hasGaussPEPS_of_nearby hb hT h.unitary hL hA.le
    (card_le_of_card_states_le (by omega) (hKs _)) hΩ.norm_eq_one hinv hidle hnear

/-- **Gauge-invariant projected entangled pair states for a compact gauge group with matter, from a
gap.** For all bounds `0 < a₀ ≤ a₁`, `B` and `0 ≤ Δ₀ ≤ M₁` of the couplings and of the masses and
every `Δ > 0` there are `C > 0`, `h₀`, `A` and `w` with the following property. Let `L ≥ 1`, and let
the couplings and the matter satisfy `LGT.YangMills.MatterSites.IsMassive` with these numbers.
Let `Ω` be a normalized ground state with a gap `Δ` on all states that is fixed by all gauge
transformations and in which the idle factors are in their idle states. Then `Ω` is within
`3/(2 (L + 1))` of a vector as in `LGT.YangMills.MatterSites.HasGaussPEPS`, with bond dimensions at
most `A (L + 1)^w` and with `E² ≤ C ⌈log (L + 1 + h₀)⌉²` on every link.

**The gap `Δ` is a hypothesis.** The constants do not depend on `L`, on the couplings and the matter
within the bounds or on `Ω`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_of_gap [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B Δ₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ₀ : 0 ≤ Δ₀)
    (hM₁ : Δ₀ ≤ M₁) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
      {t : Link L → ℂ} {M : Vertex L → m → ℝ} {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ : ℝ},
      1 ≤ L → IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
        (∑ p, matterTerm b bm matter β t p) Ω E₀ Δ →
      (∀ g, gaugeL2 b bm (squareLinks L) matter g Ω = Ω) →
      (∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0) →
      ∀ j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} →
          ↥(states (fun x : κ × m ↦ casimirHeight C (ev x.1)) (uniformHeight (L + 1 + h₀)))) ↪
          Fin (Fintype.card (states (fun x : κ × m ↦ casimirHeight C (ev x.1))
            (uniformHeight (L + 1 + h₀))) ^ 3),
        HasGaussPEPS b bm matter o μ₀ j A w (3 / (2 * (L + 1 : ℕ))) Ω := by
  obtain ⟨C, hC, hf, H⟩ := hb.exists_hasGaussPEPS_closeTerms hT hTh bm μ₀
  obtain ⟨h₀, A, w, hA, hw, H⟩ := H (MatterLattice.loopProducts (Fintype.card n)) 4 4 one_le_two
    ha₀ ha₁ hB hΔ₀ hM₁ hΔ
  exact ⟨C, h₀, A, w, hC, hA, hw, fun hL h hΩ ↦ H hL h (isCloseTerms_termEnd hf h.unitary) hΩ⟩

/-- **Gauge-invariant projected entangled pair states for a compact gauge group with massive matter
at strong coupling, without a hypothesis on the gap.** Let `b` be an eigenbasis of the electric
energy of a link with a gap `c > 0` above the constant function, `0 < a₀ ≤ a₁`, `0 < Δ₀ ≤ a₀ c`,
`Δ₀ ≤ M₁` and `320 e N B < Δ₀`. There are `C > 0`, `h₀`, `A` and `w` with the following property.
For every `L ≥ 1` and all couplings and matter that satisfy
`LGT.YangMills.MatterSites.IsMassive` with these numbers, there is a vector `Ω` that

* is a normalized ground state of the Hamiltonian, with a gap of at least `(4/5) Δ₀` on all states;
* is fixed by all gauge transformations;
* vanishes on the configurations in which an idle factor is not in its idle state;
* is within `3/(2 (L + 1))` of a **gauge-invariant** unit vector, on the states of the links with
  `E² ≤ C ⌈log (L + 1 + h₀)⌉²`, that is a multiple of a projected entangled pair state on the
  vertices, with the matter at a vertex and its outgoing links as the physical space and with
  bond dimensions at most `A (L + 1)^w`.

The constants do not depend on `L`. The condition is one of strong coupling and heavy matter;
nothing is said about a continuum limit. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_groundState_matter_hasGaussPEPS [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B Δ₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ₀ : 0 < Δ₀)
    (hc : Δ₀ ≤ a₀ * c) (hM₁ : Δ₀ ≤ M₁)
    (hstrong : 320 * Real.exp 1 * Fintype.card n * B < Δ₀) :
    ∃ (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
      {t : Link L → ℂ} {M : Vertex L → m → ℝ}, 1 ≤ L →
      IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ →
      ∃ (Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) (E₀ : ℝ),
        FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
          (∑ p, matterTerm b bm matter β t p) Ω E₀ (4 / 5 * Δ₀) ∧
        (∀ g, gaugeL2 b bm (squareLinks L) matter g Ω = Ω) ∧
        (∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0) ∧
        ∀ j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} →
            ↥(states (fun x : κ × m ↦ casimirHeight C (ev x.1)) (uniformHeight (L + 1 + h₀)))) ↪
            Fin (Fintype.card (states (fun x : κ × m ↦ casimirHeight C (ev x.1))
              (uniformHeight (L + 1 + h₀))) ^ 3),
          HasGaussPEPS b bm matter o μ₀ j A w (3 / (2 * (L + 1 : ℕ))) Ω := by
  obtain ⟨C₀, -, H₀⟩ := hb.exists_groundState_matter hT hTh bm μ₀ ha₀ ha₁ hB hΔ₀ hc hM₁ hstrong
  obtain ⟨C, h₀, A, w, hC, hA, hw, H⟩ := hb.exists_hasGaussPEPS_of_gap hT hTh bm μ₀ ha₀ ha₁ hB
    hΔ₀.le hM₁ (Δ := 4 / 5 * Δ₀) (by positivity)
  refine ⟨C, h₀, A, w, hC, hA, hw, ?_⟩
  intro L matter a β t M hL h
  obtain ⟨Ω, E₀, h1, h2, h3, -⟩ := H₀ h
  exact ⟨Ω, E₀, h1, h2, h3, H hL h h1 h2 h3⟩

end Theorems

end MatterSites

end YangMills

end LGT

end
