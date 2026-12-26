/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexVacuum
import LGTLean.Examples.FreeVertexWallSpace

/-!
# The two crystal states on a ring

Fermions with a free sublattice `A` on a ring, `LGTLean/Examples/FreeVertexWalls.lean`, without
plaquettes, for a gauge group whose centre contains a primitive `N`-th root of unity, `N ≥ 3`, and
matrices of determinant one, with a chemical potential `ξ`. Suppose that the energies of the
fillings in the orders two to four are, with the chemical potential,

`Φ(ν) - ξ N K(ν) = const + ∑_z w(n_z)`, `w(0) = h / 2`, `w(1) = 0`, `w(2) = W - h / 2`,

`n_z` the number of the full neighbours of the vertex `z` of the other sublattice, and
`0 < h < 2 W`. If the terms of the fifth order are small compared to `J₂ = min(h / 2, W - h / 2)`,
the Hamiltonian has on the gauge-invariant states, for all numbers of fermions together, two low
energies, in a window that is exponentially small in the length of the ring, and the gap
`2 (1 - ε) J₂` above them (`LGT.YangMills.MatterSites.exists_crystal`).

The energies `D₀` that `LGT.YangMills.MatterSites.wallEnergy` gives to the vertices of `A` that are
neither empty nor full do not occur in the Hamiltonian. On the gauge-invariant states such a vertex
has flux on one of its links, so there the sum of these energies is a sum of local operators that
vanish without flux (`LGT.YangMills.MatterSites.sum_partialTerm_apply`), and it is subtracted.
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum LGT.UniformTrotter
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

/-- **Two Hamiltonians that agree on `K`** up to the constant `E'` have the same low states. -/
theorem IsGappedGroundSpaceOn.congr_on {X ι : Type*} {d d₂ : X → ℝ}
    {T V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : ι → ℓ²(X, ℂ)} {E : ι → ℝ}
    {E₀ δ Δ E' : ℝ} (h : IsGappedGroundSpaceOn K d₂ V Ψ E E₀ δ Δ)
    (hQ : ∀ ψ ∈ K, ∀ x, (d x : ℂ) * ψ x + T ψ x = d₂ x * ψ x + V ψ x + E' * ψ x) :
    IsGappedGroundSpaceOn K d T Ψ (fun j ↦ E j + E') (E₀ + E') δ Δ where
  mem := h.mem
  orthonormal := h.orthonormal
  eigen j x := by
    rw [hQ _ (h.mem j) x, h.eigen j x]
    push_cast
    ring
  le_energy j := by linarith [h.le_energy j]
  energy_le j := by linarith [h.energy_le j]
  gap y hy hfin h0 := by
    have h1 := h.gap y hy hfin h0
    obtain ⟨η, hη⟩ := exists_diag_of_finite (d := d) hfin
    obtain ⟨η₂, hη₂⟩ := exists_diag_of_finite (d := d₂) hfin
    have h2 : η + T y = η₂ + V y + (E' : ℂ) • y := lp.ext (funext fun x ↦ by
      change η x + T y x = η₂ x + V y x + E' * y x
      rw [hη, hη₂, hQ y hy])
    have h3 := congrArg (fun z ↦ (⟪y, z⟫_ℂ).re) h2
    simp only [inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul] at h3
    have h4 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [h4] at h3
    rw [tsum_diag_eq_inner hη₂] at h1
    rw [tsum_diag_eq_inner hη, h3]
    linarith

end FluxTail

namespace PatternGap

/-- The adjoint of a unitary operator preserves the norm. -/
theorem norm_star_apply {X : Type*} {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hU : U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) (ψ : ℓ²(X, ℂ)) : ‖star U ψ‖ = ‖ψ‖ := by
  have h1 : U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU).2 ψ
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    show ⟪star U ψ, star U ψ⟫_ℂ = ⟪ψ, U (star U ψ)⟫_ℂ from
      ContinuousLinearMap.adjoint_inner_left U _ ψ, h1]

/-- The adjoint of a unitary operator preserves orthonormal families. -/
theorem orthonormal_star {X ι : Type*} {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hU : U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) {φ : ι → ℓ²(X, ℂ)} (hφ : Orthonormal ℂ φ) :
    Orthonormal ℂ fun i ↦ star U (φ i) := by
  refine ⟨fun i ↦ (norm_star_apply hU _).trans (hφ.1 i), fun i j hij ↦ ?_⟩
  have h1 : U (star U (φ j)) = φ j := DFunLike.congr_fun (Unitary.mem_iff.1 hU).2 _
  change ⟪star U (φ i), star U (φ j)⟫_ℂ = 0
  rw [show ⟪star U (φ i), star U (φ j)⟫_ℂ = ⟪φ i, U (star U (φ j))⟫_ℂ from
    ContinuousLinearMap.adjoint_inner_left U _ _, h1]
  exact hφ.2 hij

/-- The operators of larger local spaces have fewer commuting operators. -/
theorem IsNearlyLocal.of_le {𝔼 κ : Type*} [DecidableEq 𝔼]
    {𝒞 𝒞' : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {s : ℝ}
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hU : IsNearlyLocal 𝒞 s U) (h : ∀ X, 𝒞 X ≤ 𝒞' X) :
    IsNearlyLocal 𝒞' s U := fun X₀ A hA ↦ hU X₀ A fun X hX T hT ↦ hA X hX T (h X hT)

/-- **The bound of a function of the configuration relative to the energy**, if the function is
bounded by the energy inside the set. -/
theorem hasEnergyColumn_mulOp {𝔼 κ B : Type*} [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
    {I : B → Finset 𝔼} {J v : ℝ} {X : Finset 𝔼} {f : (𝔼 → κ) → ℝ} {c : ℝ} (hc : ∀ x, |f x| ≤ c)
    (hv : 0 ≤ v) (hJ : 0 ≤ J) (hf : ∀ x, |f x| ≤ v * max (labelEnergy (energyLabel h I X x)) J) :
    HasEnergyColumn h I J X (mulOp f c hc) v := by
  classical
  intro l F
  have h0 : 0 ≤ v * max (labelEnergy l) J := mul_nonneg hv (hJ.trans (le_max_right _ _))
  have h1 : ∀ k, (1 : (B → ℝ) → ℝ) k * ‖labelCut (energyLabel h I X) k *
      (mulOp f c hc : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) * labelCut (energyLabel h I X) l‖ ≤
        if k = l then v * max (labelEnergy l) J else 0 := fun k ↦ by
    have hel : ∀ (ψ : ConfigL2 𝔼 κ) x, (labelCut (energyLabel h I X) k *
        (mulOp f c hc : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) * labelCut (energyLabel h I X) l) ψ x =
          if energyLabel h I X x = k ∧ energyLabel h I X x = l then (f x : ℂ) * ψ x else 0 :=
      fun ψ x ↦ by
        change labelCut (energyLabel h I X) k (mulOp f c hc (labelCut _ l ψ)) x = _
        rw [labelCut_apply, ite_and]
        refine if_congr Iff.rfl ?_ rfl
        change (f x : ℂ) * labelCut (energyLabel h I X) l ψ x = _
        rw [labelCut_apply]
        split_ifs
        exacts [rfl, mul_zero _]
    rw [Pi.one_apply, one_mul]
    split_ifs with hk
    · subst hk
      have hg : ∀ x, |if energyLabel h I X x = k then f x else 0| ≤ v * max (labelEnergy k) J :=
        fun x ↦ by
          split_ifs with hx
          · rw [← hx]; exact hf x
          · rwa [abs_zero]
      have h2 : labelCut (energyLabel h I X) k * (mulOp f c hc : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) *
          labelCut (energyLabel h I X) k = mulOp _ _ hg :=
        ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
          rw [hel]
          change _ = ((if energyLabel h I X x = k then f x else 0 : ℝ) : ℂ) * ψ x
          by_cases hx : energyLabel h I X x = k
          · rw [ite_eq_left ⟨hx, hx⟩, ite_eq_left hx]
          · rw [ite_eq_right fun h2 ↦ hx h2.1, ite_eq_right hx]
            simp)
      rw [h2]
      exact norm_mulOp_le _ _ hg h0
    · refine le_of_eq (norm_eq_zero.2 (ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)))
      rw [hel, ite_eq_right fun h2 ↦ hk (h2.1.symm.trans h2.2)]
      rfl
  refine (Finset.sum_le_sum fun k _ ↦ h1 k).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  exacts [le_rfl, h0]

end PatternGap

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- The energies of the second scale are not negative. -/
theorem wallEnergy_nonneg {n κ V E : Type*} [Fintype n] [DecidableEq V] [Fintype E]
    {Λ : Lattice V E} {s : V → Bool} {D₀ h W : ℝ} (hJ₂ : 0 ≤ D₀) (hh : D₀ ≤ h / 2)
    (hW : D₀ ≤ W - h / 2) (i : V ⊕ V) (x : E ⊕ V → κ × Finset n) :
    0 ≤ wallEnergy Λ s D₀ h W i x := by
  classical
  rcases wallEnergy_eq_zero_or_le le_rfl hh hW i x with h1 | h1
  exacts [h1.ge, hJ₂.trans h1]

section Partial

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {Ji m₀ : ℝ} {s : V → Bool} {D₀ h W J₂ : ℝ}

variable (Λ s) in
/-- The union of the stars at a vertex. -/
def vertexHull (v : V) : Finset (E ⊕ V) := starHull (fullStar Λ s) {.inr v}

open Classical in
variable (Λ o u s m₀ Ji D₀) in
/-- **The energy of a vertex of `A` that is neither empty nor full, if there is an energy of the
first scale near it**, with the opposite sign. -/
def partialEnergy (v : V) (x : E ⊕ V → κ × Finset n) : ℝ :=
  if (s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧ (x (.inr v)).2.card ≠ Fintype.card n) ∧
    energyLabel (freeEnergy o u s m₀ Ji) freeSupport (vertexHull Λ s v) x ≠ 0 then -D₀ else 0

theorem abs_partialEnergy_le (v : V) (x : E ⊕ V → κ × Finset n) :
    |partialEnergy Λ o u Ji m₀ s D₀ v x| ≤ |D₀| := by
  rw [partialEnergy]
  split_ifs
  exacts [(abs_neg D₀).le, by simp]

variable (Λ o u s m₀ Ji D₀) in
/-- The operator of the vertex `v`. -/
def partialOp (v : V) : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  mulOp (partialEnergy Λ o u Ji m₀ s D₀ v) |D₀| (abs_partialEnergy_le v)

variable (n Λ o u s m₀ Ji D₀) in
/-- **The terms that compensate the energies of the vertices that are neither empty nor full.** -/
def partialTerm : OpFamily (E ⊕ V) (κ × Finset n) := fun Y ↦
  ∑ v with vertexHull Λ s v = Y, partialOp Λ o u Ji m₀ s D₀ v


variable [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D} {T : ι → lieAlgebra D} {ev : κ → ℝ} {c a₀ C J : ℝ}
  (r : V ↪ ℕ) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hb : IsLinkBasis μ hD hU T b ev o c)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)

omit [LinearOrder n] in
theorem inr_mem_vertexHull (v : V) : (.inr v : E ⊕ V) ∈ vertexHull Λ s v :=
  subset_starHull exists_mem_fullStar _ (Finset.mem_singleton_self _)

theorem isSelfAdjoint_partialTerm (Y : Finset (E ⊕ V)) :
    IsSelfAdjoint (partialTerm (κ := κ) n Λ o u Ji m₀ s D₀ Y) :=
  isSelfAdjoint_sum _ fun _ _ ↦ isSelfAdjoint_mulOp _ _ _

include hb htr hm in
omit [Nonempty n] in
/-- The terms are local operators, with the size `|D₀| / J`: they vanish where there is no energy
of the first scale. -/
theorem isBoundedFamily_partialTerm (hJ₂ : 0 ≤ J₂) :
    IsBoundedFamily (Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
      (Sum.elim freeSupport (scaleSupport Λ s)) J₂ (wallSpace b Λ o u Ji m₀ s D₀ h W r)
      (partialTerm n Λ o u Ji m₀ s D₀) fun Y ↦ ∑ v with vertexHull Λ s v = Y, |D₀| / J := by
  classical
  have hJ := hm.pos
  have h0 : 0 ≤ |D₀| / J := div_nonneg (abs_nonneg _) hJ.le
  refine ⟨fun Y ↦ Submodule.sum_mem _ fun v hv ↦ ?_, fun Y ↦ Finset.sum_nonneg fun _ _ ↦ h0,
    fun Y ↦ ?_⟩
  · have hY := (Finset.mem_filter.1 hv).2
    rw [← hY]
    refine diagonal_mem_wallSpace r hU hb htr (starHull_mem_connectedUnions
      (isConnectedIn_singleton _ _)) (e := fun x ↦ (partialEnergy Λ o u Ji m₀ s D₀ v x : ℂ))
        (fun ψ x ↦ rfl) fun x y h1 h2 h3 ↦ ?_
    have h4 : energyLabel (freeEnergy (n := n) o u s m₀ Ji) freeSupport (vertexHull Λ s v) x =
        energyLabel (freeEnergy o u s m₀ Ji) freeSupport (vertexHull Λ s v) y := funext fun i ↦ by
      rw [energyLabel, energyLabel]
      split_ifs with hi
      swap
      · rfl
      have hi' : freeSite i ∈ vertexHull Λ s v := Finset.singleton_subset_iff.1 hi
      rcases i with ⟨e, g⟩ | w | c
      · exact h1 g e hi'
      · simp only [freeEnergy, h2 w hi']
      · simp only [freeEnergy, h3 c hi']
    have h5 : partialEnergy Λ o u Ji m₀ s D₀ v x = partialEnergy Λ o u Ji m₀ s D₀ v y := by
      simp only [partialEnergy, h4, h2 v (inr_mem_vertexHull v)]
    rw [h5]
  · refine (HasColumn.sum (fun _ ↦ zero_le_one) (Finset.univ.filter fun v ↦ vertexHull Λ s v = Y)
      (W := fun _ l ↦ |D₀| / J * max (labelEnergy l) J₂) fun v hv ↦ ?_).mono
        fun l ↦ le_of_eq (Finset.sum_mul _ _ _).symm
    rw [← (Finset.mem_filter.1 hv).2]
    refine hasEnergyColumn_mulOp (abs_partialEnergy_le v) h0 hJ₂ fun x ↦ ?_
    rw [partialEnergy]
    split_ifs with hx
    swap
    · rw [abs_zero]
      exact mul_nonneg h0 (hJ₂.trans (le_max_right _ _))
    rw [abs_neg]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.2
    have hi1 : freeSupport i ⊆ vertexHull Λ s v := by
      by_contra h1
      exact hi (ite_eq_right h1)
    have hi2 : freeEnergy o u s m₀ Ji i x ≠ 0 := by
      rwa [energyLabel, ite_eq_left hi1] at hi
    have hi3 : J ≤ freeEnergy o u s m₀ Ji i x := (hm.eq_zero_or_le i x).resolve_left hi2
    have h1 : J ≤ labelEnergy (energyLabel (Sum.elim (freeEnergy (n := n) o u s m₀ Ji)
        (wallEnergy Λ s D₀ h W)) (Sum.elim freeSupport (scaleSupport Λ s))
          (vertexHull Λ s v) x) := by
      have h2 : |energyLabel (Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s D₀ h W))
          (Sum.elim freeSupport (scaleSupport Λ s)) (vertexHull Λ s v) x (.inl i)| =
            freeEnergy o u s m₀ Ji i x := by
        rw [energyLabel]
        exact (congrArg abs (ite_eq_left hi1)).trans (abs_of_nonneg (hm.nonneg i x))
      refine hi3.trans (h2.symm.le.trans ?_)
      exact Finset.single_le_sum (f := fun j ↦ |energyLabel (Sum.elim (freeEnergy (n := n) o u s m₀
        Ji) (wallEnergy Λ s D₀ h W)) (Sum.elim freeSupport (scaleSupport Λ s))
          (vertexHull Λ s v) x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (Sum.inl i))
    calc |D₀| = |D₀| / J * J := (div_mul_cancel₀ _ hJ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) h0

omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The weight of the terms. -/
theorem hasWeight_partialTerm {q : ℕ}
    (hq : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) {a : ℝ}
    (ha : 0 ≤ a) : HasWeight 1 (fun Y ↦ ∑ v with vertexHull Λ s v = Y, a)
      (((1 + q) * (1 + 2 * q) : ℕ) * Real.exp (1 * ((1 + 2 * q) * (1 + q) : ℕ)) * a) := by
  refine hasWeight_termFamily (fun v ↦ ?_) (fun c ↦ ?_) zero_le_one ha
  · have h1 := card_starHull_le (card_fullStar_le (s := s) hq) (card_fullStars_le (s := s) hq)
      ({.inr v} : Finset (E ⊕ V))
    rwa [Finset.card_singleton, mul_one] at h1
  · obtain ⟨S, hS, h1⟩ := exists_near_of_mem_starHull (card_fullStar_le (s := s) hq)
      (card_fullStars_le (s := s) hq) c
    refine le_trans (Finset.card_le_card_of_injOn (Sum.inr : V → E ⊕ V) (fun v hv ↦ ?_)
      Sum.inr_injective.injOn) hS
    obtain ⟨c', h2, h3⟩ := h1 _ (Finset.mem_filter.1 hv).2
    rwa [Finset.mem_singleton.1 h3] at h2

include hU in
omit [Nonempty n] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The terms are invariant under the symmetries of the lattice. -/
theorem conjFamily_partialTerm {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}
    (hσ : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP) (hs : ∀ v, s (σV v) = s v)
    (hu : ∀ g e k, u g (σE e) k = u g e k) :
    conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE)
      (partialTerm n Λ o u Ji m₀ s D₀) = partialTerm n Λ o u Ji m₀ s D₀ := funext fun Y ↦ by
  classical
  have hW := isEnergySymmetry_fockSymmetry (b := b) (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) r hU
    hs hu
  have hhull : ∀ v, vertexHull Λ s (σV v) =
      (vertexHull Λ s v).map (MatterLattice.siteEquiv σV σE).toEmbedding := fun v ↦ by
    have h1 := starHull_map (fullStar_map hσ hs) ({.inr v} : Finset (E ⊕ V))
    rw [Finset.map_singleton] at h1
    exact h1
  change fockSymmetry b Λ r σV σE * (∑ v with vertexHull Λ s v =
    Y.map (MatterLattice.siteEquiv σV σE).symm.toEmbedding, partialOp Λ o u Ji m₀ s D₀ v) *
      star (fockSymmetry b Λ r σV σE) = ∑ v with vertexHull Λ s v = Y, partialOp Λ o u Ji m₀ s D₀ v
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_equiv σV (fun v ↦ ?_) fun v _ ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhull]
    constructor
    · intro h1; rw [h1, map_perm_symm]
    · rintro rfl; rw [map_symm_perm]
  · refine fockSymmetry_conj_diagonal r hU (e := fun x ↦ (partialEnergy Λ o u Ji m₀ s D₀ v x : ℂ))
      (e' := fun x ↦ (partialEnergy Λ o u Ji m₀ s D₀ (σV v) x : ℂ)) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) fun x ↦ congrArg _ ?_
    have h1 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport (vertexHull Λ s (σV v)) x = 0 ↔
        energyLabel (freeEnergy o u s m₀ Ji) freeSupport (vertexHull Λ s v)
          (x ∘ MatterLattice.siteEquiv σV σE) = 0 := by
      obtain ⟨z, hz, h2⟩ := fockSymmetry_ketL2 (b := b) (Λ := Λ) (σV := σV) (σE := σE) r hU x
      have h3 : fockSymmetry b Λ r σV σE (ketL2 (x ∘ MatterLattice.siteEquiv σV σE)) x ≠ 0 := by
        rw [h2]
        change z * ketL2 x x ≠ 0
        rw [ketL2_apply, ite_eq_left rfl, mul_one]
        exact norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
      have h4 := hW.energyLabel_eq (vertexHull Λ s (σV v)) h3
      rw [hhull, map_symm_perm] at h4
      rw [hhull]
      constructor
      · intro h5
        funext i
        rw [← h4 i, h5]
        rfl
      · intro h5
        funext i
        obtain ⟨i, rfl⟩ := (energyPerm σV σE).surjective i
        rw [h4 i, h5]
        rfl
    simp only [partialEnergy, ne_eq, h1, hs]
    rfl

include hU hb hm in
/-- **On the gauge-invariant states the terms are the energies of the vertices that are neither
empty nor full**, with the opposite sign: such a vertex has flux on one of its links. -/
theorem sum_partialTerm_apply {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (x : E ⊕ V → κ × Finset n) : (∑ Y, partialTerm n Λ o u Ji m₀ s D₀ Y) ψ x =
      ((-∑ v, if s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧ (x (.inr v)).2.card ≠ Fintype.card n
        then D₀ else 0 : ℝ) : ℂ) * ψ x := by
  classical
  have h1 : ∑ Y, partialTerm (κ := κ) n Λ o u Ji m₀ s D₀ Y = ∑ v, partialOp Λ o u Ji m₀ s D₀ v :=
    Finset.sum_fiberwise _ _ _
  rw [h1, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, ← Finset.sum_neg_distrib,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change (partialEnergy Λ o u Ji m₀ s D₀ v x : ℂ) * ψ x = _
  by_cases h0 : ψ x = 0
  · rw [h0, mul_zero, mul_zero]
  by_cases hv : s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧ (x (.inr v)).2.card ≠ Fintype.card n
  swap
  · rw [partialEnergy, ite_eq_right fun h2 ↦ hv h2.1, ite_eq_right hv, neg_zero]
  have h2 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport (vertexHull Λ s v) x ≠ 0 := fun h3 ↦ by
    have h4 : energyLabel (freeEnergy o u s m₀ Ji) freeSupport
        (withLinks Λ ({.inr v} : Finset (E ⊕ V))) x = 0 :=
      energyLabel_eq_zero_iff.2 fun i hi ↦ energyLabel_eq_zero_iff.1 h3 i
        (hi.trans (withLinks_subset_starHull _))
    have h5 : (x (.inr v)).2 = fill n (s v || fillingOf x v) := congrArg Prod.snd
      (eq_fillingState_of_mem hm hU hb hζ hz₀ hψ h0 h4 (Finset.mem_singleton_self _))
    obtain ⟨-, h6, h7⟩ := hv
    rw [h5] at h6 h7
    revert h6 h7
    cases (s v || fillingOf x v) <;> simp [fill]
  rw [partialEnergy, ite_eq_left ⟨hv, h2⟩, ite_eq_left hv]

end Partial

/-- A configuration without energy of both scales is one of the two alternating states. -/
theorem IsRing.eq_or_eq_univ {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ V E ι : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] [Fintype ι] [TopologicalSpace G] {Λ : Lattice V E} {o : κ}
    {u : Bool → E → κ → ℝ} {Ji m₀ a₀ C J D₀ h W : ℝ} {s : V → Bool} {ev : κ → ℝ}
    {T : ι → lieAlgebra D} {σ : Equiv.Perm V} {e₁ e₂ : V → E} {ν₀ : V → Bool}
    (hR : IsRing Λ s σ e₁ e₂ ν₀) (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J) (hD₀ : D₀ ≠ 0)
    (hh : 0 < h / 2) (hW : 0 < W - h / 2) (hA : ∃ v, s v = false) {x : E ⊕ V → κ × Finset n}
    (hx : ∀ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x = 0) :
    x = alternatingState n E o s ν₀ false ∨ x = alternatingState n E o s ν₀ true := by
  obtain ⟨v₀, hv₀⟩ := hA
  have h1 := hm.eq_fillingState_of_wall (X := Finset.univ) hD₀ fun i _ ↦ hx i
  have hstep : ∀ v, s v = false → isOff false x (σ v) = !isOff false x v := fun v hv ↦ by
    have h2 := hx (.inr (.inr (fullEnd Λ s (e₁ v))))
    change wallEnergy Λ s D₀ h W (.inr (fullEnd Λ s (e₁ v))) x = 0 at h2
    rw [hR.wallEnergy_eq hm.bipartite hv] at h2
    exact eq_not_of_wallValue hh hW h2
  have hall : ∀ v, s v = false →
      (ν₀ v ^^ isOff false x v) = (ν₀ v₀ ^^ isOff false x v₀) := fun v hv ↦ by
    obtain ⟨k, rfl⟩ := hR.transitive v₀ v hv₀ hv
    have h2 : ∀ k : ℕ, s (σ^[k] v₀) = false ∧ (ν₀ (σ^[k] v₀) ^^ isOff false x (σ^[k] v₀)) =
        (ν₀ v₀ ^^ isOff false x v₀) := fun k ↦ by
      induction k with
      | zero => exact ⟨hv₀, rfl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', hR.sublattice, hR.alternating _ ih.1, hstep _ ih.1,
          ← ih.2]
        refine ⟨ih.1, ?_⟩
        cases ν₀ (σ^[k] v₀) <;> cases isOff false x (σ^[k] v₀) <;> rfl
    exact (h2 k).2
  have key : ∀ a, (ν₀ v₀ ^^ isOff false x v₀) = a → x = alternatingState n E o s ν₀ a :=
    fun a ha ↦ funext fun c ↦ by
      rw [h1 c (Finset.mem_univ c)]
      rcases c with e | v
      · rfl
      · change (o, fill n (s v || isOff false x v)) = (o, fill n (s v || (ν₀ v ^^ a)))
        cases hv : s v
        · rw [← ha, ← hall v hv]
          cases ν₀ v <;> cases isOff false x v <;> rfl
        · rfl
  cases h2 : (ν₀ v₀ ^^ isOff false x v₀)
  exacts [.inl (key _ h2), .inr (key _ h2)]

/-- **Walls come in pairs**: if there is a wall on a ring, there is a second one. -/
theorem IsRing.exists_second_wall {V E : Type*} [Fintype V] {Λ : Lattice V E} {s : V → Bool}
    {σ : Equiv.Perm V} {e₁ e₂ : V → E} {ν₀ : V → Bool} (hR : IsRing Λ s σ e₁ e₂ ν₀) (ν : V → Bool)
    {v : V} (hv : s v = false) (h : ν (σ v) = ν v) :
    ∃ v', s v' = false ∧ v' ≠ v ∧ ν (σ v') = ν v' := by
  classical
  let k : V → Bool := fun w ↦ ν₀ w ^^ ν w
  have hk : ∀ w, s w = false → (ν (σ w) = ν w ↔ k (σ w) = !k w) := fun w hw ↦ by
    simp only [k, hR.alternating w hw]
    cases ν₀ w <;> cases ν w <;> cases ν (σ w) <;> decide
  set A := Finset.univ.filter fun w ↦ s w = false ∧ k w = true with hA
  set A' := Finset.univ.filter fun w ↦ s w = false ∧ k (σ w) = true with hA'
  have h1 : A'.card = A.card := Finset.card_equiv σ fun w ↦ by
    simp only [hA, hA', Finset.mem_filter, Finset.mem_univ, true_and, hR.sublattice]
  have h2 : (A' \ A).card = (A \ A').card := Finset.card_sdiff_comm h1
  have h3 := (hk v hv).1 h
  cases h4 : k v
  · rw [h4, Bool.not_false] at h3
    have h5 : v ∈ A' \ A := by simp [hA, hA', hv, h3, h4]
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (h2 ▸ Finset.card_pos.2 ⟨v, h5⟩)
    simp only [hA, hA', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      Bool.not_eq_true] at hw
    refine ⟨w, hw.1.1, fun h6 ↦ ?_, (hk w hw.1.1).2 ?_⟩
    · rw [h6, h4] at hw; exact Bool.false_ne_true hw.1.2
    · rw [hw.2 hw.1.1, hw.1.2]; rfl
  · rw [h4, Bool.not_true] at h3
    have h5 : v ∈ A \ A' := by simp [hA, hA', hv, h3, h4]
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (h2.symm ▸ Finset.card_pos.2 ⟨v, h5⟩)
    simp only [hA, hA', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      Bool.not_eq_true] at hw
    have h7 := hw.2 hw.1.1
    refine ⟨w, hw.1.1, fun h6 ↦ ?_, (hk w hw.1.1).2 ?_⟩
    · rw [h6, h4] at h7; exact Bool.false_ne_true h7.symm
    · rw [h7, hw.1.2]; rfl

/-- **The energy above the two alternating states** is at least that of two walls, on the
configurations that occur in gauge-invariant states. -/
theorem IsRing.two_mul_le_energy {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ V E ι : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] [Fintype ι] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E}
    {o : κ} {u : Bool → E → κ → ℝ} {Ji m₀ a₀ C J D₀ h W J₂ : ℝ} {s : V → Bool} {ev : κ → ℝ}
    {T : ι → lieAlgebra D} {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c)
    {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz₀ : D z₀ = ζ • 1)
    {σ : Equiv.Perm V} {e₁ e₂ : V → E} {ν₀ : V → Bool} (hR : IsRing Λ s σ e₁ e₂ ν₀)
    (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J) (hA : ∃ v, s v = false) (hJ₂ : 0 < J₂)
    (hD₀ : J₂ ≤ D₀) (hh : J₂ ≤ h / 2) (hW : J₂ ≤ W - h / 2) (hJ : 2 * J₂ ≤ J)
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    {x : E ⊕ V → κ × Finset n} (hx : ψ x ≠ 0) (h₀ : x ≠ alternatingState n E o s ν₀ false)
    (h₁ : x ≠ alternatingState n E o s ν₀ true) :
    2 * J₂ ≤ ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x := by
  classical
  have hle : ∀ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x = 0 ∨
      J₂ ≤ Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x := fun i ↦ by
    rcases i with i | i
    · exact (hm.eq_zero_or_le i x).imp id fun h ↦ by
        change _ ≤ freeEnergy o u s m₀ Ji i x
        linarith
    · exact wallEnergy_eq_zero_or_le hD₀ hh hW i x
  have hpos : ∀ i, 0 ≤ Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x := fun i ↦
    (hle i).elim (fun h ↦ h.ge) fun h ↦ hJ₂.le.trans h
  by_cases h0 : ∀ i, freeEnergy o u s m₀ Ji i x = 0
  swap
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    refine (hJ.trans ((hm.eq_zero_or_le i x).resolve_left hi)).trans ?_
    exact Finset.single_le_sum (f := fun i ↦ Sum.elim (freeEnergy o u s m₀ Ji)
      (wallEnergy Λ s D₀ h W) i x) (fun j _ ↦ hpos j) (Finset.mem_univ (.inl i))
  -- no energy of the first scale
  have h2 : ∀ v, (x (.inr v)).2 = fill n (s v || fillingOf x v) := fun v ↦ congrArg Prod.snd
    (eq_fillingState_of_mem hm hU hb hζ hz₀ hψ hx (X := Finset.univ)
      (energyLabel_eq_zero_iff.2 fun i _ ↦ h0 i) (Finset.mem_univ _))
  have hh0 : 0 < h / 2 := hJ₂.trans_le hh
  have hW0 : 0 < W - h / 2 := hJ₂.trans_le hW
  have hwall : ∀ v, s v = false → isOff false x (σ v) = isOff false x v →
      J₂ ≤ Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W)
        (.inr (.inr (fullEnd Λ s (e₁ v)))) x := fun v hv h3 ↦ by
    refine (hle _).resolve_left fun h4 ↦ ?_
    change wallEnergy Λ s D₀ h W (.inr (fullEnd Λ s (e₁ v))) x = 0 at h4
    rw [hR.wallEnergy_eq hm.bipartite hv] at h4
    have h5 := eq_not_of_wallValue hh0 hW0 h4
    rw [h3] at h5
    revert h5
    cases isOff false x v <;> simp
  obtain ⟨v, hv, h3⟩ : ∃ v, s v = false ∧ isOff false x (σ v) = isOff false x v := by
    by_contra h4
    push Not at h4
    refine (hR.eq_or_eq_univ hm (D₀ := D₀) (hJ₂.trans_le hD₀).ne' hh0 hW0 hA
      fun i ↦ ?_).elim h₀ h₁
    rcases i with i | v | z
    · exact h0 i
    · change (if s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧ (x (.inr v)).2.card ≠ Fintype.card n
        then D₀ else 0) = 0
      rw [ite_eq_right]
      rintro ⟨-, h6, h7⟩
      rw [h2] at h6 h7
      revert h6 h7
      cases (s v || fillingOf x v) <;> simp [fill]
    · change wallEnergy Λ s D₀ h W (.inr z) x = 0
      cases hz : s z
      · simp only [wallEnergy, hz]; rfl
      · obtain ⟨v, hv, rfl⟩ := hR.exists_eq z hz
        rw [hR.wallEnergy_eq hm.bipartite hv]
        have h5 := h4 v hv
        revert h5
        cases isOff false x v <;> cases isOff false x (σ v) <;> simp [wallValue]
  obtain ⟨v', hv', hne, h4⟩ := hR.exists_second_wall _ hv h3
  have hne' : (.inr (.inr (fullEnd Λ s (e₁ v'))) : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ (V ⊕ V)) ≠
      .inr (.inr (fullEnd Λ s (e₁ v))) := fun h5 ↦
    hne (hR.injective _ _ hv' hv (Sum.inr.inj (Sum.inr.inj h5)))
  calc 2 * J₂ ≤ _ := by linarith [hwall v' hv' h4, hwall v hv h3]
    _ = ∑ i ∈ {.inr (.inr (fullEnd Λ s (e₁ v'))), .inr (.inr (fullEnd Λ s (e₁ v)))},
        Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x :=
      (Finset.sum_pair hne').symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hpos i

/-- **The low states of the second problem**: terms of the size `a₃` relative to the energies of
both scales leave two low states with the gap `2 (1 - ε) J₂`. -/
theorem exists_crystal_scale {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 ≤ c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₃ : ℝ, 0 < a₃ ∧ ∀ {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
      {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {u : Bool → E → κ → ℝ}
      {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ),
      IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J →
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) →
      ∀ {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P} {e₁ e₂ : V → E}
        {ν₀ : V → Bool}, MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP →
      (∀ g e k, u g (σE e) k = u g e k) → IsRing Λ s σV e₁ e₂ ν₀ → (∃ v, s v = false) →
      ∀ {J₂ h W : ℝ}, 0 < J₂ → 2 * J₂ ≤ J → J₂ ≤ h / 2 → J₂ ≤ W - h / 2 →
      ∀ {Vt : OpFamily (E ⊕ V) (κ × Finset n)} {v : Finset (E ⊕ V) → ℝ},
      IsBoundedFamily (Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W))
        (Sum.elim freeSupport (scaleSupport Λ s)) J₂ (wallSpace b Λ o u Ji m₀ s J₂ h W r) Vt v →
      (∀ Y, IsSelfAdjoint (Vt Y)) →
      conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE) Vt = Vt →
      HasWeight 1 v a₃ → ∀ {η : ℝ}, η = 3 * J₂ * Fintype.card (E ⊕ V) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false})) → 2 * η < (1 - ε) * (2 * J₂) →
      ∃ (Ψ : Fin 2 → ConfigL2 (E ⊕ V) (κ × Finset n)) (E' : Fin 2 → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (fun x ↦ ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x)
          (∑ Y, Vt Y) Ψ E' E₀ (2 * η) ((1 - ε) * (2 * J₂)) ∧
        (∀ i, Ψ i ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ)
          (Fintype.card n * fullNumber s ν₀)) ∧
        ∃ (U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
          (φ : Fin 2 → ConfigL2 (E ⊕ V) (κ × Finset n)),
          U ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) ∧
          IsNearlyLocal (freeSpace b Λ o u Ji m₀ s r) ε U ∧ Orthonormal ℂ φ ∧
          (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
          ∀ i, ‖φ i - star U (ketL2 (![alternatingState n E o s ν₀ false,
            alternatingState n E o s ν₀ true] i))‖ ≤ 4 * η / ((1 - ε) * (2 * J₂)) := by
  obtain ⟨a₂, C₂, ha₂, hC₂, -, H⟩ :=
    exists_isGappedGroundSpaceOn_of_balancedPair (κ₀ := 1) one_pos (1 + q) (1 + 2 * q)
  set a₃ := min a₂ (ε / (C₂ + 1)) with ha₃
  have ha₃0 : 0 < a₃ := lt_min ha₂ (by positivity)
  have hCa₃ : C₂ * a₃ ≤ ε := by
    calc C₂ * a₃ ≤ (C₂ + 1) * (ε / (C₂ + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) ha₃0.le (by linarith)
      _ = ε := by field_simp
  refine ⟨a₃, ha₃0, ?_⟩
  intro V E P _ _ _ _ Λ plaq u Ji m₀ a₀ C J s r hmod htr hq σV σE σP e₁ e₂ ν₀ hσ hu hR hA J₂ h W
    hJ₂0 hJ₂J hJh hJW Vt v hV hVs hVi hvw' η hη hη2
  classical
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hJ := hmod.pos
  have hMat := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  have hh0 : 0 < h / 2 := hJ₂0.trans_le hJh
  have hW0 : 0 < W - h / 2 := hJ₂0.trans_le hJW
  -- the gauge-invariant states
  set K := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ with hK
  have hKc : IsClosed (K : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_physicalSubspace
  have hsym := fun U hU' ↦ isNumberSymmetry_of_mem_freeSymmetries (Λ := Λ) (o := o) (u := u) hU hb
    htr (U := U) hU'
  have hgauge : ∀ g, gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g ∈
      freeSymmetries (n := n) b Λ o := fun g ↦ .inl (.inr (.inl ⟨g, rfl⟩))
  have hfree : ∀ {X : Finset (E ⊕ V)} {A}, A ∈ wallSpace b Λ o u Ji m₀ s J₂ h W r X →
      A ∈ freeSpace b Λ o u Ji m₀ s r X := fun {X A} hA ↦ by
    exact mem_freeSpace_of_wallSpace r hA
  have hnum : ∀ M₁, IsClosed (numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ :
      Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_numberSubspace
  set h₂ := Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s J₂ h W) with hh₂
  have hphaseK : ∀ s, ∀ ψ ∈ K, phase (fun x ↦ ∑ b, h₂ b x) s ψ ∈ K := fun s ψ hψ ↦ by
    refine mul_mem_physicalSubspace (phase_apply _ s) (fun g x y hxy ↦ ?_) hψ
    have h1 : ∀ i, h₂ i x = h₂ i y := fun i ↦ by
      rcases i with i | i
      · exact (hsym _ (hgauge g)).freeEnergy_eq i hxy
      · exact wallEnergy_congr i fun v _ ↦ (hsym _ (hgauge g)).card_eq x y hxy v
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.trans (hb.le_ev k hk)
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hbox : ∀ M, ∀ ψ ∈ K, cut (MatterLattice.energyBox E V (Finset n) ev M) ψ ∈ K := fun M ψ hψ ↦
    MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hMat hT hb.casimir_eq M hψ
  let d' : (E ⊕ V → κ × Finset n) → ℝ := fun x ↦ ∑ b, h₂ b x + ∑ v, ev (x (.inr v)).1
  have hd' : Tendsto d' cofinite atTop := by
    refine tendsto_atTop_mono (fun x ↦ ?_) (tendsto_idleEnergy (E := E) (V := V) (m := Finset n)
      (a := fun _ ↦ a₀) (M := fun _ _ ↦ 0) (M₁ := 0) hmod.coupling_pos (fun _ ↦ le_rfl) (by simp)
      hev hb.finite)
    refine add_le_add_left ?_ _
    have h1 : ∑ b, h₂ b x = ∑ i, freeEnergy o u s m₀ Ji i x + ∑ i, wallEnergy Λ s J₂ h W i x :=
      Fintype.sum_sum_type _
    have h2 : 0 ≤ ∑ v, (if s v then m₀ * (Fintype.card n - ((x (.inr v)).2.card : ℝ)) else 0) :=
      Finset.sum_nonneg fun v _ ↦ by
        split_ifs
        · refine mul_nonneg (hJ.le.trans hmod.le_mass) (sub_nonneg.2 ?_)
          exact_mod_cast (x (.inr v)).2.card_le_univ
        · exact le_rfl
    have h3 : 0 ≤ ∑ c, if idleValue o ∅ c x = 1 then 0 else Ji := Finset.sum_nonneg fun c _ ↦ by
      split_ifs
      exacts [le_rfl, hJ.le.trans hmod.le_idle]
    have h4 : 0 ≤ ∑ i, wallEnergy Λ s J₂ h W i x := Finset.sum_nonneg fun i _ ↦
      wallEnergy_nonneg hJ₂0.le hJh hJW i x
    rw [MatterLattice.latticeEnergy, h1, sum_freeEnergy hmod.add_eq]
    simp only [Finset.sum_const_zero, add_zero]
    linarith
  have hdd : ∀ x ∈ {x : E ⊕ V → κ × Finset n | ∀ v, (x (.inr v)).1 = o},
      d' x = ∑ b, h₂ b x := by
    intro x hx
    have h1 : ∑ v, ev (x (.inr v)).1 = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hx v, hb.ev_vacuum]
    change _ + _ = _
    rw [h1, add_zero]
  have hket : ∀ a, (ketL2 (alternatingState n E o s ν₀ a) :
      ConfigL2 (E ⊕ V) (κ × Finset n)) ∈ K := fun a ↦ (ketL2_fillingState_mem hU hb hdet _).1
  have hketn : ∀ a, (ketL2 (alternatingState n E o s ν₀ a) :
      ConfigL2 (E ⊕ V) (κ × Finset n)) ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ)
        (Fintype.card n * fullNumber s ν₀) := fun a ↦ by
    rw [← hR.fullNumber_xor a]
    exact (ketL2_fillingState_mem (Λ := Λ) hU hb hdet _).2
  have hle : ∀ i x, h₂ i x = 0 ∨ J₂ ≤ h₂ i x := fun i x ↦ by
    rcases i with i | i
    · exact (hmod.eq_zero_or_le i x).imp id fun h ↦ (by linarith : J₂ ≤ J).trans h
    · exact wallEnergy_eq_zero_or_le le_rfl hJh hJW i x
  have hne : alternatingState (κ := κ) n E o s ν₀ false ≠ alternatingState n E o s ν₀ true := by
    obtain ⟨v, hv⟩ := hA
    exact fun h ↦ alternatingState_ne (κ := κ) (E := E) (n := n) (o := o) (ν₀ := ν₀) hv false
      (congrFun h (.inr v))
  have hC1 := mul_le_mul_of_nonneg_right hCa₃ hJ₂0.le
  obtain ⟨Ψ, E', E₀, h1, -, hF, hφ⟩ := H (I := Sum.elim freeSupport (scaleSupport Λ s)) (F := K)
    (d' := d') (S := {x | ∀ v, (x (.inr v)).1 = o}) (D := MatterLattice.energyBox E V (Finset n) ev)
    (Δ₀ := 2 * J₂) (η := η) hJ₂0 (Fintype.card_pos_iff.2 (hA.elim fun v hv ↦ ⟨⟨v, hv⟩⟩)) hle
    (fun i ↦ by
      rcases i with i | i
      exacts [freeSupport_nonempty i, scaleSupport_nonempty i])
    (isPatternSpace_wall r hU hb htr) (isEnergySymmetry_wall r hU hσ hR.sublattice hu)
    (hR.isBalancedPair r hU hb htr hmod hσ hq hJ₂0.ne' hh0 hW0)
    hV hVs hVi hvw' ha₃0.le (min_le_left _ _) hne
    (fun x hx ↦ hR.eq_or_eq_univ hmod hJ₂0.ne' hh0 hW0 hA hx) hKc (hket false) (hket true)
    (fun X A hA ψ hψ ↦ freeSpace_apply_mem_physicalSubspace hl hr hU r (hfree hA) hψ)
    hphaseK hd' hdd (fun ψ hψ x hx ↦ apply_eq_zero_of_idle _ _ hψ hx) hfin
    MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev) (by linarith)
    (fun χ hχ h0 h0' hsum ↦ by
      rw [← tsum_norm_sq, ← tsum_mul_left]
      refine ((FluxTail.summable_norm_sq χ).mul_left (2 * J₂)).tsum_le_tsum (fun x ↦ ?_) hsum
      by_cases hx : χ x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_right (hR.two_mul_le_energy hb hζ hz₀ hmod hA hJ₂0 le_rfl hJh
          hJW hJ₂J hχ hx (fun h ↦ hx (h ▸ h0)) fun h ↦ hx (h ▸ h0')) (sq_nonneg _))
    hη (by linarith)
  refine ⟨Ψ, E', E₀, ⟨h1.mem, h1.orthonormal, h1.eigen, h1.le_energy, h1.energy_le,
    fun y hy hfin h0 ↦ (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
      (h1.gap y hy hfin h0)⟩, hF hbox _ (hnum _) (hketn false) (hketn true)
        (fun X A hA ψ hψ ↦ freeSpace_apply_mem_numberSubspace hl r (hfree hA) hψ)
        fun s ψ hψ x hx ↦ by rw [phase_apply, hψ x hx, mul_zero], ?_⟩
  obtain ⟨U, φ, h2, h3, h4, h5, h6⟩ := hφ hbox
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  exact ⟨U, φ, h2, (IsNearlyLocal.mono h3 hCa₃).of_le fun X A hA ↦ hfree hA, h4, h5, fun i ↦
    (h6 i).trans (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))⟩

/-- **The two crystal states on a ring.** See the module docstring. The constants depend on the
number `N`, the largest number `q` of links at a vertex, and `ε`. The hypotheses are:

* a ring without plaquettes (`LGT.YangMills.MatterSites.IsRing`), whose translation `σ` by one
  vertex of the free sublattice `A` preserves the hopping amplitudes, not only their moduli, and the
  electric energies;
* couplings that are a bounded family of the size `a ≤ a₁` with the exponential weight `c₀`;
* `N |ξ| ≤ a₁ J`, `0 < J₂ ≤ a₁ J`, `a⁵ J ≤ a₁ J₂` and `J₂ ≤ min(h / 2, W - h / 2)`;
* the form of the energies of the fillings;
* a long ring: `2 η < 2 (1 - ε) J₂` for `η = 3 J₂ (|E| + |V|) e^{-|A| / 2}`.

On all gauge-invariant states the operator `H₀ + ∑_i t_i - ξ n`, `n` the number of the fermions, has
two orthonormal eigenvectors with energies in `[E₀, E₀ + 2 η]`, and it is at least
`E₀ + 2 (1 - ε) J₂` on the vectors that are orthogonal to both: walls come in pairs
(`LGT.YangMills.MatterSites.IsRing.exists_second_wall`), and one costs at least `J₂`. The two
eigenvectors have exactly the number of fermions of the alternating filling. Their span has an
orthonormal basis `φ₀, φ₁` such that the matrix elements of every bounded operator `A` that commutes
with the local operators away from a set `X₀` differ from those between the two alternating states
by at most `(2 ε |X₀| + 4 η / ((1 - ε) J₂)) ‖A‖`. -/
theorem exists_crystal {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 ≤ c) (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hdet : ∀ g, (D g).det = 1) {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (hN : 3 ≤ Fintype.card n) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₁ c₀ : ℝ, 0 < a₁ ∧ 0 ≤ c₀ ∧ a₁ ≤ 1 / 10 ^ 4 ∧ ∀ {V E P : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [IsEmpty P] {Λ : Lattice V E}
      {u : Bool → E → κ → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
      {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ)
      (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J),
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) →
      ∀ {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P} {e₁ e₂ : V → E}
        {ν₀ : V → Bool}, MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP →
      (∀ g e k, u g (σE e) k = u g e k) → (∀ e, t (σE e) = t e) →
      IsRing Λ s σV e₁ e₂ ν₀ → (∃ v, s v = false) →
      ∀ {τ : Finset (E ⊕ V) → ℝ} {a : ℝ},
      IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
        (∑ i, couplingFamily b Λ plaq β t r i) τ → HasWeight c₀ τ a → 0 ≤ a → a ≤ a₁ →
      ∀ {ξ J₂ h W e₀ : ℝ}, Fintype.card n * |ξ| ≤ a₁ * J → 0 < J₂ → J₂ ≤ a₁ * J →
      J₂ ≤ h / 2 → J₂ ≤ W - h / 2 → a ^ 5 * J ≤ a₁ * J₂ →
      (∀ ν : V → Bool, fillingEnergy b plaq β t r hm ν - ξ * (Fintype.card n * fullNumber s ν) =
        e₀ + ∑ z, if s z = true then wallValue h W (fullNeighbours Λ s ν z) else 0) →
      ∀ {η : ℝ}, η = 3 * J₂ * Fintype.card (E ⊕ V) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false})) → 2 * η < (1 - ε) * (2 * J₂) →
      ∃ (Ψ : Fin 2 → ConfigL2 (E ⊕ V) (κ × Finset n)) (E' : Fin 2 → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ))
          (∑ i, quarkTerm b Λ plaq β t r i) Ψ E' E₀ (2 * η) ((1 - ε) * (2 * J₂)) ∧
        (∀ i, Ψ i ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ)
          (Fintype.card n * fullNumber s ν₀)) ∧
        ∃ φ : Fin 2 → ConfigL2 (E ⊕ V) (κ × Finset n), Orthonormal ℂ φ ∧
          (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
          ∀ (X₀ : Finset (E ⊕ V))
            (A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)),
            (∀ X, ¬(X ∩ X₀).Nonempty → ∀ T ∈ freeSpace b Λ o u Ji m₀ s r X, Commute T A) →
            ∀ i j, ‖⟪φ i, A (φ j)⟫_ℂ -
              ⟪ketL2 (![alternatingState n E o s ν₀ false, alternatingState n E o s ν₀ true] i),
                A (ketL2 (![alternatingState n E o s ν₀ false,
                  alternatingState n E o s ν₀ true] j))⟫_ℂ‖ ≤
                (2 * ε * X₀.card + 2 * (4 * η / ((1 - ε) * (2 * J₂)))) * ‖A‖ := by
  obtain ⟨a₃, ha₃, H₂⟩ := exists_crystal_scale hT hc hb hdet hζ hz₀ q hε
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁', H₁⟩ := exists_scaled_terms_of hb hUl hζ hz₀ hN
    ((1 + 2 * q) * (1 + q)) ((1 + q) * (1 + 2 * q)) (by nlinarith) (half_pos ha₃)
  set k₀ : ℝ := ((1 + q) * (1 + 2 * q) : ℕ) * Real.exp (1 * ((1 + 2 * q) * (1 + q) : ℕ)) with hk₀
  have hk₀0 : 0 < k₀ := by
    have h1 : (0 : ℝ) < ((1 + q) * (1 + 2 * q) : ℕ) := by exact_mod_cast (by positivity)
    exact mul_pos h1 (Real.exp_pos _)
  refine ⟨min (min a₁ (ε / 7)) (a₃ / 2 / k₀), c₀, by positivity, hc₀,
    ((min_le_left _ _).trans (min_le_left _ _)).trans ha₁', ?_⟩
  intro V E P _ _ _ _ _ _ Λ u plaq β t Ji m₀ a₀ C J s r hmod htr hq σV σE σP e₁ e₂ ν₀ hσ hu ht hR
    hA τ a hTb hτ ha0 ha ξ J₂ h W e₀ hξ hJ₂0 hJ₂J hJh hJW haJ₂ hΦ η hη hη2
  classical
  have hJ := hmod.pos
  have hmin : min (min a₁ (ε / 7)) (a₃ / 2 / k₀) ≤ a₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hJ₂J' : 2 * J₂ ≤ J := by
    have h1 : min (min a₁ (ε / 7)) (a₃ / 2 / k₀) ≤ 1 / 2 := hmin.trans (ha₁'.trans (by norm_num))
    have h2 := mul_le_mul_of_nonneg_right h1 hJ.le
    linarith
  have hsp : HasSimplePlaquettes plaq := ⟨fun p ↦ isEmptyElim p, fun p ↦ isEmptyElim p,
    fun p ↦ isEmptyElim p⟩
  -- the couplings on connected sets
  have hTb' : IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J
      (classSpace {X | IsConnectedIn (supportGraph (fullStar Λ s)) X}
        (freeSpace b Λ o u Ji m₀ s r)) (∑ i, couplingFamily b Λ plaq β t r i) τ :=
    ⟨fun X ↦ sum_couplingFamily_mem_classSpace r (hTb.mem X), hTb.nonneg, hTb.column⟩
  obtain ⟨U, T', Vt, v, hV, hVs, hvw, hUeq, hUF, hT', hVi, hUN₁⟩ := H₁ r hmod htr hsp
    (w := wallEnergy Λ s J₂ h W) (I' := scaleSupport Λ s) (J₂ := J₂)
    (𝒞' := wallSpace b Λ o u Ji m₀ s J₂ h W r) (N := starHull (fullStar Λ s))
    (wallEnergy_nonneg hJ₂0.le hJh hJW) (fun i _ _ h ↦ wallEnergy_congr i h)
    (isPatternSpace_wall r hU hb htr)
    (fun X hX Y hY hXY ↦ IsConnectedIn.union hX hY fun h ↦
      hXY.ne_empty (Finset.disjoint_iff_inter_eq_empty.1 h))
    (fun v ↦ isConnectedIn_singleton _ _) (fun X A hA ↦ mem_wallSpace r hA)
    (fun X hX A e hA he ↦ diagonal_mem_wallSpace r hU hb htr (starHull_mem_connectedUnions hX)
      hA fun x y _ h2 _ ↦ by
        rw [he x y fun v hv ↦ h2 v (subset_starHull exists_mem_fullStar X hv)])
    withLinks_subset_starHull (card_starHull_le (card_fullStar_le hq) (card_fullStars_le hq))
    (exists_near_of_mem_starHull (card_fullStar_le hq) (card_fullStars_le hq)) hTb' hτ ha0
    (ha.trans hmin) (g := false) (ξ := ξ) (hξ.trans (mul_le_mul_of_nonneg_right hmin hJ.le)) hJ₂0
    (haJ₂.trans (mul_le_mul_of_nonneg_right hmin hJ₂0.le))
  -- the terms with the compensation
  have hG := isBoundedFamily_partialTerm (D₀ := J₂) (h := h) (W := W) r hU hb htr hmod hJ₂0.le
  have hGw := hasWeight_partialTerm (s := s) hq (div_nonneg (abs_nonneg J₂) hJ.le)
  have hsize : k₀ * (|J₂| / J) ≤ a₃ / 2 := by
    rw [abs_of_pos hJ₂0]
    have h1 : J₂ / J ≤ a₃ / 2 / k₀ :=
      (div_le_iff₀ hJ).2 (hJ₂J.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hJ.le))
    calc k₀ * (J₂ / J) ≤ k₀ * (a₃ / 2 / k₀) := mul_le_mul_of_nonneg_left h1 hk₀0.le
      _ = a₃ / 2 := by field_simp
  have hVi' := hVi hσ hR.sublattice hu (fun p ↦ isEmptyElim p) ht
    fun X ↦ starHull_map (fullStar_map hσ hR.sublattice) X
  obtain ⟨Ψ, E', E₀, hE₀, hΨn, U₂, φ, hU₂, hUN₂, hφ, hφs, hφn⟩ :=
    H₂ (Vt := Vt + partialTerm n Λ o u Ji m₀ s J₂) r hmod htr hq hσ hu hR hA hJ₂0 hJ₂J' hJh hJW
    ⟨fun Y ↦ Submodule.add_mem _ (hV.mem Y) (hG.mem Y), fun Y ↦ add_nonneg (hV.nonneg Y)
      (hG.nonneg Y), fun Y ↦ (HasColumn.add (hV.column Y) (hG.column Y)
        fun _ ↦ zero_le_one).mono fun l ↦ le_of_eq (add_mul _ _ _).symm⟩
    (fun Y ↦ (hVs Y).add (isSelfAdjoint_partialTerm Y))
    (by rw [IsEnergySymmetry.conjFamily_add, hVi', conjFamily_partialTerm r hU hσ hR.sublattice hu])
    (fun e ↦ ((hvw.add hGw) e).trans (by linarith)) hη hη2
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hMat := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  set K := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ with hK
  have hnum : ∀ M₁, IsClosed (numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ :
      Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_numberSubspace
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.trans (hb.le_ev k hk)
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hbox : ∀ M, ∀ ψ ∈ K, cut (MatterLattice.energyBox E V (Finset n) ev M) ψ ∈ K := fun M ψ hψ ↦
    MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hMat hT hb.casimir_eq M hψ
  -- the number of the fermions as an operator
  have hcount : ∀ x : E ⊕ V → κ × Finset n,
      |-ξ * (totalNumber Finset.card x : ℕ)| ≤ |ξ| * (Fintype.card V * Fintype.card n) := fun x ↦ by
    rw [abs_mul, abs_neg, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : totalNumber Finset.card x ≤ Fintype.card V * Fintype.card n := by
      rw [totalNumber, ← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun v _ ↦ (x (.inr v)).2.card_le_univ
    exact_mod_cast h1
  let Q : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
    mulOp _ _ hcount
  have hQ : ∀ ψ x, Q ψ x = ((-ξ * (totalNumber Finset.card x : ℕ) : ℝ) : ℂ) * ψ x :=
    fun ψ x ↦ rfl
  -- the transformation
  have hUN : ∀ M₁, ∀ ψ ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁,
      U ψ ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ := fun M₁ ↦
    (hUF _ (hnum M₁) fun X A hA ψ hψ ↦
      freeSpace_apply_mem_numberSubspace hl r hA hψ).1
  have hUN' : ∀ M₁, ∀ ψ ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁,
      star U ψ ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ := fun M₁ ↦
    (hUF _ (hnum M₁) fun X A hA ψ hψ ↦
      freeSpace_apply_mem_numberSubspace hl r hA hψ).2
  have hUQ : Commute U Q := by
    refine ext_ketL2_apply fun x y ↦ ?_
    have h1 : Q (ketL2 y) = ((-ξ * (totalNumber Finset.card y : ℕ) : ℝ) : ℂ) • ketL2 y :=
      lp.ext (funext fun k ↦ by
        rw [hQ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
        by_cases hk : k = y
        · rw [hk]
        · rw [ite_eq_right hk, mul_zero, mul_zero])
    change U (Q (ketL2 y)) x = Q (U (ketL2 y)) x
    rw [h1, map_smul, hQ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hx : totalNumber Finset.card x = totalNumber Finset.card y
    · rw [hx]
    · have h2 := hUN (totalNumber Finset.card y) (ketL2 y) (fun z hz ↦ by
        rw [ketL2_apply]
        exact ite_eq_right fun h ↦ hz (by rw [h])) x hx
      rw [h2, mul_zero, mul_zero]
  obtain ⟨hUK, hUK'⟩ := hUF K isClosed_physicalSubspace fun X A hA ψ hψ ↦
    freeSpace_apply_mem_physicalSubspace hl hr hU r hA hψ
  -- the Hamiltonian after the four steps
  have hagree : ∀ ψ ∈ K, ∀ x, ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x + (T' + Q) ψ x =
      ((∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x : ℝ) : ℂ) * ψ x +
        (∑ Y, (Vt + partialTerm n Λ o u Ji m₀ s J₂) Y) ψ x + e₀ * ψ x := fun ψ hψ x ↦ by
      have h3 : ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x =
          ∑ i, freeEnergy o u s m₀ Ji i x + ((∑ v, if s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧
            (x (.inr v)).2.card ≠ Fintype.card n then J₂ else 0) + ∑ z, if s z = true then
              wallValue h W (fullNeighbours Λ s (isOff false x) z) else 0) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun i ↦
          Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) (.inr i) x)]
        rfl
      have h4 : nearFilling false x = isOff false x := funext fun v ↦ Bool.xor_false _
      have h5 := hΦ (isOff false x)
      have h6 : (∑ Y, (Vt + partialTerm n Λ o u Ji m₀ s J₂) Y) ψ x =
          (∑ Y, Vt Y) ψ x + (∑ Y, partialTerm n Λ o u Ji m₀ s J₂ Y) ψ x := by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        rfl
      change _ + (T' ψ x + Q ψ x) = _
      rw [hT' ψ hψ x, h4, h3, hQ, h6, sum_partialTerm_apply hU hb hmod hζ hz₀ hψ]
      have h7 : fillingEnergy b plaq β t r hmod (isOff false x) = e₀ + (∑ z, if s z = true then
          wallValue h W (fullNeighbours Λ s (isOff false x) z) else 0) +
            ξ * (Fintype.card n * fullNumber s (isOff false x)) := by linarith
      rw [h7]
      push_cast
      ring
  have hE₁ := hE₀.congr_on (d := fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x) hagree
  -- the original Hamiltonian
  have hE₂ := hE₁.of_isEquivalent (hUeq.add_commute hUQ) hUK hUK' hfin
    MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev) hbox
  have hback : ∀ (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) (x : E ⊕ V → κ × Finset n),
      ((∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ) : ℝ) : ℂ) * ψ x +
        (∑ i, quarkTerm b Λ plaq β t r i) ψ x =
      ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x +
        (∑ i, quarkTerm b Λ plaq β t r i + Q) ψ x + ((0 : ℝ) : ℂ) * ψ x := fun ψ x ↦ by
    change _ = _ + ((∑ i, quarkTerm b Λ plaq β t r i) ψ x + Q ψ x) + _
    rw [hQ]
    push_cast
    ring
  refine ⟨_, _, _, hE₂.congr_on (d := fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x -
    ξ * (totalNumber Finset.card x : ℕ)) (T := ∑ i, quarkTerm b Λ plaq β t r i)
      fun ψ _ x ↦ hback ψ x, fun i ↦ hUN' _ _ (hΨn i), fun i ↦ star U (φ i),
    orthonormal_star hUeq.mem_unitary hφ, fun i ↦ ?_, fun X₀ A hA i j ↦ ?_⟩
  · have h1 := Submodule.mem_map_of_mem (f := (star U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)).toLinearMap) (hφs i)
    rwa [Submodule.map_span, ← Set.range_comp] at h1
  · have hN : IsNearlyLocal (freeSpace b Λ o u Ji m₀ s r) (2 * ε) (U₂ * U) :=
      (hUN₂.mul hUN₁ (norm_le_one_of_mem_unitary hUeq.mem_unitary)
        (norm_le_one_of_mem_unitary hU₂)).mono (by
          have h1 := ha.trans ((min_le_left _ _).trans (min_le_right _ _))
          linarith)
    have hφn' : ∀ i, ‖star U (φ i) - star (U₂ * U) (ketL2 (![alternatingState n E o s ν₀ false,
        alternatingState n E o s ν₀ true] i))‖ ≤ 4 * η / ((1 - ε) * (2 * J₂)) := fun i ↦ by
      rw [star_mul]
      change ‖star U (φ i) - star U (star U₂ _)‖ ≤ _
      rw [← map_sub, norm_star_apply hUeq.mem_unitary]
      exact hφn i
    exact hN.norm_inner_sub_le (mul_mem hU₂ hUeq.mem_unitary) hA (norm_ketL2_eq_one _)
      (norm_ketL2_eq_one _) (by rw [norm_star_apply hUeq.mem_unitary]; exact hφ.1 i) (hφn' i)
      (hφn' j)

end MatterSites

end YangMills

end LGT

end
