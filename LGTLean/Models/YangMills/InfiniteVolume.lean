/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.BoxComparison
import LGTLean.Net.QuasiLocal

/-!
# The infinite-volume vacuum at strong coupling

Let `H = a Σ_e E_e² + Σ_p (β Tr U_p + β̄ Tr U_p†)` be the Hamiltonian of a compact matrix group on
finite parts of the lattice `ℤ^d`, without matter, with a gap `c` of the electric energy of a link,
and let `160 e N (d - 1) |β| ≤ ρ c a` with `0 < ρ < 1`. The operators act on `ℓ²(links → κ)`, where
`κ` labels an orthonormal basis of `L²(G)` of eigenfunctions of the electric energy, and `ω_Λ` is
the vacuum of the lattice `Λ`, with the other links without flux.

* **The infinite-volume limit exists** (`LGT.YangMills.infiniteVolumeState`) and does not depend
  on the boundary conditions: for an operator `O` on a finite set `A` of links, at a distance of at
  least `m` from the boundary of a box on which a finite lattice `Λ` agrees with `ℤ^d`,

  `|ω_Λ(O) - ω(O)| ≤ 8 (2^{1/2} e^{1/4})^{|A|} ‖O‖ ρ^m`

  (`LGT.YangMills.IsLinkBasis.norm_vacuumState_sub_infiniteVolumeState_le`). For a quasi-local
  operator `ω_{Λ_i}(X) → ω(X)` along every family of lattices that agree with `ℤ^d` on boxes that
  exhaust `ℤ^d` (`LGT.YangMills.IsLinkBasis.tendsto_vacuumState`).
* `ω` is a state of the quasi-local algebra
  (`LGT.YangMills.IsLinkBasis.exists_state_quasiLocal`), invariant under the translations of `ℤ^d`
  (`LGT.YangMills.IsLinkBasis.infiniteVolumeState_translate`).
* **Correlations decay exponentially** in the distance `n` of the sets of links: with a constant
  that depends on the numbers of links in the two sets only,

  `|ω(O₁ O₂) - ω(O₁) ω(O₂)| ≤ 6 (2^{1/2} e^{1/4})^{|A₁| + |A₂|} ‖O₁‖ ‖O₂‖ ρ^n`

  (`LGT.YangMills.IsLinkBasis.norm_infiniteVolumeState_mul_sub_le`). The same bound holds for the
  open lattices (`LGT.YangMills.IsLinkBasis.norm_vacuumState_open_mul_sub_le`), and for the tori
  with their distance (`LGT.YangMills.IsLinkBasis.norm_vacuumState_torus_mul_sub_le`), of every
  size.

The lattice spacing is fixed. For the gap `c` see `LGTLean/Realization/LinkGap.lean`; `SU(N)` and
`U(N)`, and `SO(N)` and `Sp(N)`, have one.
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

/-! ### Distances and levels -/

/-- **A function that varies by at most one on a family of sets**, from a distance `δ` of the
elements from the elements of a set `A`: the distance from `A`, at most `N`. -/
theorem exists_isLevel {E 𝔼 P : Type*} {S : P → Finset E} (δ : E → 𝔼 → ℕ)
    (hδ : ∀ p, ∀ e ∈ S p, ∀ e' ∈ S p, ∀ t, δ e t ≤ δ e' t + 1) (A : Finset 𝔼) (N : ℕ) :
    ∃ lev : E → ℕ, ProductVacuum.IsLevel S lev ∧ (∀ e, (∃ t ∈ A, δ e t = 0) → lev e = 0) ∧
      ∀ e, (∀ t ∈ A, N ≤ δ e t) → N ≤ lev e := by
  classical
  have hex : ∀ e, ∃ j, j = N ∨ ∃ t ∈ A, δ e t ≤ j := fun e ↦ ⟨N, Or.inl rfl⟩
  refine ⟨fun e ↦ Nat.find (hex e), fun p e he e' he' ↦ ?_, fun e ⟨t, ht, h⟩ ↦ ?_, fun e he ↦ ?_⟩
  · change Nat.find (hex e) ≤ Nat.find (hex e') + 1
    rcases Nat.find_spec (hex e') with h | ⟨t, ht, h⟩
    · have := Nat.find_min' (hex e) (Or.inl rfl)
      omega
    · exact Nat.find_min' (hex e) (Or.inr ⟨t, ht, (hδ p e he e' he' t).trans (by omega)⟩)
  · exact (Nat.find_eq_zero (hex e)).2 (Or.inr ⟨t, ht, h.le⟩)
  · rcases Nat.find_spec (hex e) with h | ⟨t, ht, h⟩
    · exact h.ge
    · exact (he t ht).trans h

/-- **The distance of two links of `ℤ^d`**: the maximum of `|x_i - y_i|` for the vertices `x`, `y`
where they start. -/
def linkDist {d : ℕ} (t t' : IntLink d) : ℕ :=
  Finset.univ.sup fun i ↦ (t.1 i - t'.1 i).natAbs

/-- **The distance of two links of the torus**: the maximum over the directions of the distance of
the coordinates on the circle, for the vertices where they start. -/
def torusLinkDist {L d : ℕ} (e e' : (Fin d → ZMod L) × Fin d) : ℕ :=
  Finset.univ.sup fun i ↦ (e.1 i - e'.1 i).valMinAbs.natAbs

@[simp]
theorem linkDist_self {d : ℕ} (t : IntLink d) : linkDist t t = 0 := by
  simp [linkDist]

@[simp]
theorem torusLinkDist_self {L d : ℕ} (e : (Fin d → ZMod L) × Fin d) : torusLinkDist e e = 0 := by
  simp [torusLinkDist]

theorem linkDist_le_add_one {L d : ℕ} (u : Fin d → ℤ)
    (p : {p : HypercubicOpenPlaquetteIndex L d // p.val.2.val.1 < p.val.2.val.2})
    {e e' : HypercubicOpenLink L d} (he : e ∈ (hypercubicOpenSquares L d p).2.links)
    (he' : e' ∈ (hypercubicOpenSquares L d p).2.links) (t : IntLink d) :
    linkDist (openLinkEmb u L e) t ≤ linkDist (openLinkEmb u L e') t + 1 := by
  have hmem : ∀ e ∈ (hypercubicOpenSquares L d p).2.links, ∃ s ∈ intPlaquetteSteps
      (fun i ↦ u i + ((p.val.val.1 i : ℕ) : ℤ)) p.val.val.2.val.1 p.val.val.2.val.2,
      s.1 = openLinkEmb u L e := fun e he ↦ by
    rw [Lattice.Path.mem_links_iff, Lattice.Path.linkList] at he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
    exact ⟨Prod.map (openLinkEmb u L) id s,
      map_steps_hypercubicOpenSquares u L p ▸ List.mem_map_of_mem hs, rfl⟩
  obtain ⟨s, hs, hse⟩ := hmem e he
  obtain ⟨s', hs', hse'⟩ := hmem e' he'
  refine Finset.sup_le fun i _ ↦ ?_
  have h1 := abs_sub_le_of_mem_intPlaquetteSteps hs hs' i
  rw [hse, hse', abs_le] at h1
  have h2 := Finset.le_sup (f := fun i ↦ ((openLinkEmb u L e').1 i - t.1 i).natAbs)
    (Finset.mem_univ i)
  change _ ≤ linkDist _ _ at h2
  omega

/-- The distance from zero on the circle changes by at most one in a step. -/
theorem natAbs_valMinAbs_le_add_one {L : ℕ} [NeZero L] {w z : ZMod L} {j : ℤ} (hj : |j| ≤ 1)
    (h : w = z + j) : w.valMinAbs.natAbs ≤ z.valMinAbs.natAbs + 1 := by
  refine (ZMod.natAbs_min_of_le_div_two L _ (z.valMinAbs + j) ?_
    (ZMod.natAbs_valMinAbs_le w)).trans ?_
  · push_cast
    rw [h]
  · rw [abs_le] at hj
    omega

theorem torusLinkDist_le_add_one {L d : ℕ} [NeZero L]
    (p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2})
    {e e' : (Fin d → ZMod L) × Fin d} (he : e ∈ (hypercubicSquares L d p).2.links)
    (he' : e' ∈ (hypercubicSquares L d p).2.links) (t : (Fin d → ZMod L) × Fin d) :
    torusLinkDist e t ≤ torusLinkDist e' t + 1 := by
  have key : ∀ e ∈ (hypercubicSquares L d p).2.links, ∀ i, ∃ j : ℤ, 0 ≤ j ∧ j ≤ 1 ∧
      e.1 i = p.1 i + j := fun e he i ↦ by
    have hs : ∀ κ : Fin d, ∃ j : ℤ, 0 ≤ j ∧ j ≤ 1 ∧
        (p.1 + Pi.single κ 1 : Fin d → ZMod L) i = p.1 i + j := fun κ ↦ by
      by_cases h : i = κ
      · exact ⟨1, by norm_num, le_rfl, by subst h; simp⟩
      · exact ⟨0, le_rfl, by norm_num, by simp [h]⟩
    rw [hypercubicSquares, links_hypercubicPlaquette] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨0, le_rfl, by norm_num, by simp⟩
    · exact hs _
    · exact hs _
    · exact ⟨0, le_rfl, by norm_num, by simp⟩
  refine Finset.sup_le fun i _ ↦ ?_
  obtain ⟨j, h0, h1, hj⟩ := key e he i
  obtain ⟨j', h0', h1', hj'⟩ := key e' he' i
  refine (natAbs_valMinAbs_le_add_one (j := j - j') (abs_le.2 (by omega)) ?_).trans
    (Nat.add_le_add_right (Finset.le_sup
      (f := fun i ↦ (e'.1 i - t.1 i).valMinAbs.natAbs) (Finset.mem_univ i)) 1)
  rw [hj, hj']
  push_cast
  ring

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*} [DecidableEq κ]
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ} {a : ℝ} {β : ℂ} {ρ : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)
  (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)

/-! ### Decay of correlations in finite volume -/

section Decay

variable {𝔼 V E P : Type*} [Fintype P] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {η : E ↪ 𝔼}
  {E₀ : ℝ} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}

include hb hs in
/-- **Decay of correlations in a distance that varies by at most one on the plaquettes.** -/
theorem IsLinkBasis.norm_vacuumState_mul_sub_le_of_dist
    (hlen : ∀ p, (plaq p).2.length ≤ 4)
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * (d - 1))
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β) E₀ Ω)
    (δ : 𝔼 → 𝔼 → ℕ) (hδ0 : ∀ t, δ t t = 0) (hδ : ∀ p, ∀ e ∈ (plaq p).2.links,
      ∀ e' ∈ (plaq p).2.links, ∀ t, δ (η e) t ≤ δ (η e') t + 1) {N : ℕ} {A₁ A₂ : Finset 𝔼}
    (hA : ∀ t ∈ A₂, ∀ t' ∈ A₁, N ≤ δ t t')
    {O₁ O₂ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO₁ : O₁ ∈ (configNet 𝔼 κ).region A₁)
    (hO₂ : O₂ ∈ (configNet 𝔼 κ).region A₂) :
    ‖vacuumState o η Ω (O₁ * O₂) - vacuumState o η Ω O₁ * vacuumState o η Ω O₂‖ ≤
      6 * ((√2 ^ A₁.card * ‖O₁‖) * (√2 ^ A₂.card * ‖O₂‖) *
        Real.exp ((A₁.card + A₂.card) / 4)) * ρ ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 := norm_vacuumState_le (o := o) (η := η) hΩ.norm_eq_one
    have h1 : ‖vacuumState o η Ω (O₁ * O₂) - vacuumState o η Ω O₁ * vacuumState o η Ω O₂‖ ≤
        2 * (‖O₁‖ * ‖O₂‖) := by
      refine (norm_sub_le_of_le ((h0 _).trans (norm_mul_le _ _)) (norm_mul_le_of_le (h0 O₁)
        (h0 O₂))).trans (le_of_eq (by ring))
    have h2 : ∀ j : ℕ, 1 ≤ √2 ^ j := fun j ↦ one_le_pow₀ (Real.one_le_sqrt.2 one_le_two)
    have h3 : 1 ≤ Real.exp (((A₁.card : ℝ) + A₂.card) / 4) := Real.one_le_exp (by positivity)
    have h4 : ‖O₁‖ * ‖O₂‖ ≤ (√2 ^ A₁.card * ‖O₁‖) * (√2 ^ A₂.card * ‖O₂‖) :=
      mul_le_mul (le_mul_of_one_le_left (norm_nonneg _) (h2 _))
        (le_mul_of_one_le_left (norm_nonneg _) (h2 _)) (norm_nonneg _) (by positivity)
    have h5 := h4.trans (le_mul_of_one_le_right (by positivity) h3)
    rw [pow_zero, mul_one]
    have h6 : 0 ≤ ‖O₁‖ * ‖O₂‖ := by positivity
    linarith
  · obtain ⟨lev, h1, h2, h3⟩ := exists_isLevel (S := fun p ↦ (plaq p).2.links)
      (fun e t ↦ δ (η e) t) hδ A₁ N
    have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.2 fun t ht ht' ↦ by
      have := hA t ht' t ht
      rw [hδ0] at this
      omega
    exact (hb.norm_vacuumState_mul_sub_le hs.gap_pos hs.pos hs.lt_one
      (hs.isStrongCoupling hlen hcard) hΩ h1 hdisj (fun e he ↦ h2 e ⟨_, he, hδ0 _⟩)
      (fun e he ↦ h3 e fun t ht ↦ hA _ he t ht) hO₁ hO₂).trans (le_of_eq (by norm_num))

end Decay

include hb hs in
/-- **Decay of correlations in the open lattices**, of every size: operators on the links in `A₁`
and `A₂`, at a distance of at least `N`, have in the vacuum the correlation

`|ω(O₁ O₂) - ω(O₁) ω(O₂)| ≤ 6 (2^{|A₁|/2} ‖O₁‖) (2^{|A₂|/2} ‖O₂‖) e^{(|A₁| + |A₂|)/4} ρ^N`. -/
theorem IsLinkBasis.norm_vacuumState_open_mul_sub_le (u : Fin d → ℤ) {L : ℕ}
    {E₀ : ℝ} {Ω : ℓ²(((Fin d → Fin L) → Unit) × (HypercubicOpenLink L d → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b (Fin d → Fin L) (HypercubicOpenLink L d))
      (pureHamiltonian T (hypercubicOpen L d) (fun _ ↦ a) (hypercubicOpenSquares L d) fun _ ↦ β)
      E₀ Ω) {N : ℕ} {A₁ A₂ : Finset (IntLink d)} (hA : ∀ t ∈ A₂, ∀ t' ∈ A₁, N ≤ linkDist t t')
    {O₁ O₂ : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hO₁ : O₁ ∈ (configNet (IntLink d) κ).region A₁)
    (hO₂ : O₂ ∈ (configNet (IntLink d) κ).region A₂) :
    ‖vacuumState o (openLinkEmb u L) Ω (O₁ * O₂) -
        vacuumState o (openLinkEmb u L) Ω O₁ * vacuumState o (openLinkEmb u L) Ω O₂‖ ≤
      6 * ((√2 ^ A₁.card * ‖O₁‖) * (√2 ^ A₂.card * ‖O₂‖) *
        Real.exp ((A₁.card + A₂.card) / 4)) * ρ ^ N :=
  hb.norm_vacuumState_mul_sub_le_of_dist hs length_hypercubicOpenSquares_le
    card_filter_mem_links_hypercubicOpenSquares_le hΩ linkDist linkDist_self
    (fun p _ he _ he' t ↦ linkDist_le_add_one u p he he' t) hA hO₁ hO₂

include hb hs in
/-- **Decay of correlations on the tori**, of every size, for operators on the links in `A₁` and
`A₂` at a distance of at least `N` on the torus. -/
theorem IsLinkBasis.norm_vacuumState_torus_mul_sub_le {L : ℕ} [NeZero L] [Fact (1 < L)]
    {E₀ : ℝ} {Ω : ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d))
      (pureHamiltonian T (hypercubicTorus L d) (fun _ ↦ a) (hypercubicSquares L d) fun _ ↦ β)
      E₀ Ω) {N : ℕ} {A₁ A₂ : Finset ((Fin d → ZMod L) × Fin d)}
    (hA : ∀ t ∈ A₂, ∀ t' ∈ A₁, N ≤ torusLinkDist t t')
    {O₁ O₂ : ConfigL2 ((Fin d → ZMod L) × Fin d) κ →L[ℂ] ConfigL2 ((Fin d → ZMod L) × Fin d) κ}
    (hO₁ : O₁ ∈ (configNet _ κ).region A₁) (hO₂ : O₂ ∈ (configNet _ κ).region A₂) :
    ‖vacuumState o (.refl _) Ω (O₁ * O₂) -
        vacuumState o (.refl _) Ω O₁ * vacuumState o (.refl _) Ω O₂‖ ≤
      6 * ((√2 ^ A₁.card * ‖O₁‖) * (√2 ^ A₂.card * ‖O₂‖) *
        Real.exp ((A₁.card + A₂.card) / 4)) * ρ ^ N :=
  hb.norm_vacuumState_mul_sub_le_of_dist hs length_hypercubicSquares_le
    card_filter_mem_links_hypercubicSquares_le hΩ torusLinkDist torusLinkDist_self
    (fun p _ he _ he' t ↦ torusLinkDist_le_add_one p he he' t) hA hO₁ hO₂

/-! ### The infinite-volume limit -/

/-- The links in `A` start at vertices with `|x_i| ≤ R`. -/
theorem exists_abs_le (A : Finset (IntLink d)) : ∃ R : ℕ, ∀ t ∈ A, ∀ i, |t.1 i| ≤ R := by
  refine ⟨A.sup fun t ↦ Finset.univ.sup fun i ↦ (t.1 i).natAbs, fun t ht i ↦ ?_⟩
  have h1 := Finset.le_sup (f := fun t : IntLink d ↦ Finset.univ.sup fun i ↦ (t.1 i).natAbs) ht
  have h2 := Finset.le_sup (f := fun i ↦ (t.1 i).natAbs) (Finset.mem_univ i)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2.trans h1

open Classical in
variable (T b o a β) in
/-- **The expectation value in the vacuum of the open lattice** on the box `[-L, L]^d`. -/
def openVacuumExpectation (L : ℕ) (O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ) : ℂ :=
  if h : ∃ Ω, ∃ E₀, IsGroundVector
      (pureBasis b (Fin d → Fin (2 * L + 1)) (HypercubicOpenLink (2 * L + 1) d))
      (pureHamiltonian T (hypercubicOpen (2 * L + 1) d) (fun _ ↦ a)
        (hypercubicOpenSquares (2 * L + 1) d) fun _ ↦ β) E₀ Ω then
    vacuumState o (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1)) h.choose O else 0

variable (T b o a β) in
/-- **The vacuum in infinite volume**: the limit of the expectation values in the vacua of the open
lattices on `[-L, L]^d` for `L → ∞`. -/
def infiniteVolumeState (O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ) : ℂ :=
  limUnder atTop fun L ↦ openVacuumExpectation T b o a β L O

include hb hs in
theorem IsLinkBasis.exists_openVacuumExpectation_eq (L : ℕ) : ∃ E₀ Ω, IsGroundVector
      (pureBasis b (Fin d → Fin (2 * L + 1)) (HypercubicOpenLink (2 * L + 1) d))
      (pureHamiltonian T (hypercubicOpen (2 * L + 1) d) (fun _ ↦ a)
        (hypercubicOpenSquares (2 * L + 1) d) fun _ ↦ β) E₀ Ω ∧
      ∀ O, openVacuumExpectation T b o a β L O =
        vacuumState o (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1)) Ω O := by
  classical
  obtain ⟨E₀, Ω, hΩ⟩ := hb.exists_isGroundVector (Λ := hypercubicOpen (2 * L + 1) d)
    (plaq := hypercubicOpenSquares (2 * L + 1) d) (β := fun _ ↦ β) (a := fun _ ↦ a) hs.gap_pos.le
    fun _ ↦ hs.electric_pos
  have h : ∃ Ω, ∃ E₀, IsGroundVector
      (pureBasis b (Fin d → Fin (2 * L + 1)) (HypercubicOpenLink (2 * L + 1) d))
      (pureHamiltonian T (hypercubicOpen (2 * L + 1) d) (fun _ ↦ a)
        (hypercubicOpenSquares (2 * L + 1) d) fun _ ↦ β) E₀ Ω := ⟨Ω, E₀, hΩ⟩
  exact ⟨h.choose_spec.choose, h.choose, h.choose_spec.choose_spec, fun O ↦ dite_eq_left h⟩

section Compare

variable {V E P : Type*} [Fintype P] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {η : E ↪ IntLink d}
  {E₀ : ℝ} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)} {u : Fin d → ℤ} {L m : ℕ}

include hb hs in
/-- A lattice compared with the open lattice on a box `[-L', L']^d` that contains the box where
the lattice agrees with `ℤ^d`. -/
theorem IsLinkBasis.norm_vacuumState_sub_openVacuumExpectation_le (h : AgreesOnBox plaq η u L)
    (hlen : ∀ p, (plaq p).2.length ≤ 4)
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * (d - 1))
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β) E₀ Ω)
    {A : Finset (IntLink d)} (hA : ∀ t ∈ A, InBox u L m t.1)
    {O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hO : O ∈ (configNet (IntLink d) κ).region A) {L' : ℕ} (hu : ∀ i, -(L' : ℤ) ≤ u i)
    (hL : ∀ i, u i + L ≤ L' + 1) :
    ‖vacuumState o η Ω O - openVacuumExpectation T b o a β L' O‖ ≤
      8 * (√2 ^ A.card * ‖O‖ * Real.exp (A.card / 4)) * ρ ^ m := by
  obtain ⟨E₀', Ω', hΩ', hexp⟩ := hb.exists_openVacuumExpectation_eq hs L'
  rw [hexp]
  refine hb.norm_vacuumState_sub_le_of_agreesOnBox hs h hlen hcard hΩ
    ((agreesOnBox_hypercubicOpen (fun _ ↦ -(L' : ℤ)) (2 * L' + 1)).mono hu fun i ↦ ?_)
    length_hypercubicOpenSquares_le card_filter_mem_links_hypercubicOpenSquares_le hΩ' hA hO
  have := hL i
  push_cast
  omega

end Compare

include hb hs in
/-- **The expectation values converge** for every operator on finitely many links. -/
theorem IsLinkBasis.tendsto_openVacuumExpectation_of_mem {A : Finset (IntLink d)}
    {O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hO : O ∈ (configNet (IntLink d) κ).region A) :
    Tendsto (fun L ↦ openVacuumExpectation T b o a β L O) atTop
      (𝓝 (infiniteVolumeState T b o a β O)) := by
  obtain ⟨R, hR⟩ := exists_abs_le A
  set C := 8 * (√2 ^ A.card * ‖O‖ * Real.exp (A.card / 4)) with hC
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ m L' : ℕ, m ≤ L' → ‖openVacuumExpectation T b o a β (m + R) O -
      openVacuumExpectation T b o a β (L' + R) O‖ ≤ C * ρ ^ m := fun m L' hm ↦ by
    obtain ⟨E₀, Ω, hΩ, hexp⟩ := hb.exists_openVacuumExpectation_eq hs (m + R)
    rw [hexp]
    refine hb.norm_vacuumState_sub_openVacuumExpectation_le hs (agreesOnBox_hypercubicOpen _ _)
      length_hypercubicOpenSquares_le card_filter_mem_links_hypercubicOpenSquares_le hΩ
      (fun t ht i ↦ ?_) hO (fun i ↦ ?_) fun i ↦ ?_
    · have := abs_le.1 (hR t ht i)
      push_cast
      omega
    · push_cast
      omega
    · push_cast
      omega
  have h0 : Tendsto (fun m : ℕ ↦ 2 * (C * ρ ^ m)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.pos.le hs.lt_one).const_mul C).const_mul 2
    simpa using this
  have hcau : CauchySeq fun L ↦ openVacuumExpectation T b o a β (L + R) O := by
    refine cauchySeq_of_le_tendsto_0 _ (fun L L' m hL hL' ↦ ?_) h0
    rw [dist_eq_norm]
    have h1 := key m L hL
    have h2 := key m L' hL'
    rw [norm_sub_rev] at h1
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans ?_)
    exact (two_mul _).ge
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
  exact tendsto_nhds_limUnder ⟨z, (tendsto_add_atTop_iff_nat R).1 hz⟩

section Compare

variable {V E P : Type*} [Fintype P] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {η : E ↪ IntLink d}
  {E₀ : ℝ} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)} {u : Fin d → ℤ} {L m : ℕ}

include hb hs in
/-- **Finite volume and infinite volume.** Let a finite lattice, with arbitrary boundary conditions,
agree with `ℤ^d` on the box with corner `u` and side `L`, and let `O` be an operator on the links in
`A`, which start at a distance of at least `m` from the boundary of the box. For couplings with
`160 e N (d - 1) |β| ≤ ρ c a` its expectation values in the vacuum of the lattice and in infinite
volume differ by at most `8 · 2^{|A|/2} e^{|A|/4} ‖O‖ ρ^m`. -/
theorem IsLinkBasis.norm_vacuumState_sub_infiniteVolumeState_le (h : AgreesOnBox plaq η u L)
    (hlen : ∀ p, (plaq p).2.length ≤ 4)
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * (d - 1))
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β) E₀ Ω)
    {A : Finset (IntLink d)} (hA : ∀ t ∈ A, InBox u L m t.1)
    {O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hO : O ∈ (configNet (IntLink d) κ).region A) :
    ‖vacuumState o η Ω O - infiniteVolumeState T b o a β O‖ ≤
      8 * (√2 ^ A.card * ‖O‖ * Real.exp (A.card / 4)) * ρ ^ m := by
  refine le_of_tendsto (tendsto_const_nhds.sub (hb.tendsto_openVacuumExpectation_of_mem hs hO)).norm
    ?_
  filter_upwards [eventually_ge_atTop ((Finset.univ.sup fun i ↦ (u i).natAbs) + L)] with L' hL'
  have hu : ∀ i, (u i).natAbs + L ≤ L' := fun i ↦ (Nat.add_le_add_right
    (Finset.le_sup (f := fun i ↦ (u i).natAbs) (Finset.mem_univ i)) L).trans hL'
  exact hb.norm_vacuumState_sub_openVacuumExpectation_le hs h hlen hcard hΩ hA hO
    (fun i ↦ by have := hu i; omega) fun i ↦ by have := hu i; omega

end Compare

end YangMills

end LGT

end
