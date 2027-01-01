/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.PEPS.AreaLaw.AmplificationCutClearance
import TNLean.PEPS.AreaLaw.BirthRegions.FinalRegions.TwoFamilyAssembly

/-!
# The area law from two bounds on the mutual information of a state

The proof of the area law for spins in two space dimensions ends with an argument that uses the
Hamiltonian through two estimates of the ground state only: the collar bound and its amplification
(Propositions 9.6 and 10.2 of the manuscript). In TNLean
(`TNLean.PEPS.AreaLaw.regionEntropy_le_of_collar_amplification_twoFamilies_at`) the statement still
contains the Hamiltonian, sites of equal dimension, and some facts about the regions that are
geometry. Here **no Hamiltonian occurs, the spaces of the sites are arbitrary, and the dimension of
a site is replaced by a bound of its entropy** (`LGT.AreaLawInterface.exists_regionEntropy_le`):

if a unit vector `Ω` on the sites of a connected region `Λ` of the plane has site entropies at most
`s`, and satisfies for a set `A` of sites the collar bound with constants `C₁`, `N₁`
(`LGT.AreaLawInterface.CollarBound`) and the amplification bound with constants `C₂`, `N₂`
(`LGT.AreaLawInterface.Amplification`), then `S(A) ≤ C |∂A|`, with `C` a function of `s`, `C₁`,
`N₁`, `C₂`, `N₂` and the constants of the templates.

**This is an implication and not an area law**: the two bounds are hypotheses. They are proved in
TNLean for the ground state of a gapped spin system, with constants that depend on the dimension of
a site and on the norm of the on-site terms, and in `LGTLean.States.PlanarScan` and
`LGTLean.States.PlanarAmplification` for planar Hamiltonians without a cutoff, given the gap.

The two bounds are asked for only where the proof uses them: for a target that contains a site of
`A` and has distance more than `2 n^β` from the boundary of `A`. In particular `2 n^β` is then less
than the extension of `Λ` (`LGT.AreaLawInterface.exists_lt_supDist_of_isClear`), so that for a fixed
`Λ` only finitely many scales `n` occur. This matters if `Ω` is the restriction of a ground state to
finitely many fluxes, chosen for the size of `Λ`, while `C` must not depend on that size.

The sizes of the regions and of their boundaries, and the inclusion of the neighborhood of the
target in `A`, are proved and are not part of the hypotheses. A region without boundary has entropy
zero because `Λ` is connected.

## Main definitions

* `LGT.AreaLawInterface.target`, `LGT.AreaLawInterface.collar` — the part of `A` in a set `T` of
  points of the plane, and in the enlargement of `T` by `⌊n^(1-ε)⌋`.
* `LGT.AreaLawInterface.IsClear` — `T` has distance more than `2 n^β` from the boundary of `A`.
* `LGT.AreaLawInterface.CollarBound` — the target and the complement of its collar have mutual
  information at most `C n^(1-ε)`.
* `LGT.AreaLawInterface.Amplification` — such a bound implies one by `C n^(-100)` at a larger
  distance.

## Main results

* `LGT.AreaLawInterface.exists_regionEntropy_le` — **the two bounds imply the area law for `Ω`**.
* `LGT.AreaLawInterface.collarBound_of_sublinearCollarBoundAt`,
  `LGT.AreaLawInterface.amplification_of_amplificationBoundAt` — the ground states of gapped spin
  systems satisfy the two bounds.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, proof of
  Theorem 1.1, as formalized in TNLean. The manuscript was not consulted for this file; the numbers
  of the propositions are those recorded in TNLean.
-/

open ManyBody TNLean.PEPS.AreaLaw

noncomputable section

namespace LGT

namespace AreaLawInterface

variable {Λ : Finset (ℤ × ℤ)} {X : ↥Λ → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- The sites of `A` in `T`. -/
def target (A : Finset ↥Λ) (T : Finset (ℤ × ℤ)) : Finset ↥Λ :=
  A.filter fun x ↦ x.val ∈ T

/-- The width `⌊n^(1-ε)⌋` of the collar at the scale `n`, `ε = 10⁻⁵`. -/
def width (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ))⌋₊

/-- The sites of `A` in the enlargement of `T` by the width of the collar. -/
def collar (A : Finset ↥Λ) (T : Finset (ℤ × ℤ)) (n : ℕ) : Finset ↥Λ :=
  A.filter fun x ↦ x.val ∈ ambientDilation T (width n)

/-- `T` has distance more than `2 n^β` from the endpoints of the edges between `A` and its
complement. -/
def IsClear (A : Finset ↥Λ) (T : Finset (ℤ × ℤ)) (n : ℕ) : Prop :=
  ∀ t ∈ T, ∀ z ∈ boundaryEndpoints Λ A,
    2 * (n : ℝ) ^ (Exponents.beta : ℝ) < ((supDist t z : ℤ) : ℝ)

/-- **The collar bound for a state** (Proposition 9.6): at every scale `n ≥ N`, for every template
`T` that is separated from the boundary of `A`, contains a site of `A` and is clear at the scale
`n`, the mutual information of the target and of the complement of the collar is at most
`C n^(1-ε)`. -/
def CollarBound (Ω : EuclideanSpace ℂ (Config X)) (A : Finset ↥Λ) (D₀ Ctpl C : ℝ) (N : ℕ) : Prop :=
  ∀ n s₀ : ℕ, N ≤ n → ∀ T : Template Ctpl n s₀, T.IsSeparated D₀ (boundaryEndpoints Λ A) →
    width n ≤ s₀ → (target A T.points).Nonempty → IsClear A T.points n →
    regionMutualInformation Ω (target A T.points) (collar A T.points n)ᶜ ≤
      C * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ))

/-- **The amplification bound for a state** (Proposition 10.2): at every scale `n ≥ N`, for every
set `T` of diameter at most `n` in the maximum distance that contains a site of `A` and is clear at
the scale `n`, whose collar has at most `10 n²` sites and boundaries of at most `8 n` edges, a bound
`C₀ n^(1-ε)` of the mutual information of the target and of the complement of the collar implies
that every part of the target has mutual information at most `C n^(-100)` with every set outside the
`2r`-neighborhood of the collar, for some `r ≤ C n^((1-ε)/α)`. -/
def Amplification (Ω : EuclideanSpace ℂ (Config X)) (A : Finset ↥Λ) (C₀ C : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∀ T : Finset (ℤ × ℤ), (∀ x ∈ T, ∀ y ∈ T, supDist x y ≤ n) →
    (target A T).Nonempty → IsClear A T n → (collar A T n).card ≤ 10 * n ^ 2 →
    (edgeBoundary (planeDomainGraph Λ) (target A T)).card ≤ 8 * n →
    (edgeBoundary (planeDomainGraph Λ) (collar A T n \ target A T)).card ≤ 8 * n →
    (edgeBoundary (planeDomainGraph Λ) (collar A T n)).card ≤ 8 * n →
    regionMutualInformation Ω (target A T) (collar A T n)ᶜ ≤
      C₀ * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) →
    ∃ r : ℕ, (r : ℝ) ≤ C * (n : ℝ) ^ (Exponents.radiusExponent : ℝ) ∧
      ∀ Y ⊆ target A T, ∀ J : Finset ↥Λ,
        Disjoint J (graphNeighborhood (planeDomainGraph Λ) (collar A T n) (2 * r)) →
          regionMutualInformation Ω Y J ≤ C * ((n : ℝ) ^ 100)⁻¹

/-! ### The regions -/

/-- **Only finitely many scales occur for a given `Λ`**: if a target that contains a site of `A` is
clear at the scale `n`, and `A` has a boundary, then `2 n^β` is less than the distance of two points
of `Λ`. -/
theorem exists_lt_supDist_of_isClear {A : Finset ↥Λ} {T : Finset (ℤ × ℤ)} {n : ℕ}
    (hA : (edgeBoundary (planeDomainGraph Λ) A).Nonempty) (hT : (target A T).Nonempty)
    (h : IsClear A T n) :
    ∃ x ∈ Λ, ∃ y ∈ Λ, 2 * (n : ℝ) ^ (Exponents.beta : ℝ) < ((supDist x y : ℤ) : ℝ) := by
  obtain ⟨x, hx⟩ := hT
  obtain ⟨-, hxT⟩ := Finset.mem_filter.1 hx
  obtain ⟨e, he⟩ := hA
  obtain ⟨-, y, -, z, -, rfl⟩ := mem_edgeBoundary.1 he
  exact ⟨x.val, x.property, y.val, y.property, h x.val hxT y.val
    (mem_boundaryEndpoints_of_mem_edgeBoundary he (Sym2.mem_mk_left y z))⟩

/-- In a connected region a set of sites without boundary is empty or everything. -/
theorem eq_empty_or_eq_univ_of_edgeBoundary (hΛ : (planeDomainGraph Λ).Preconnected)
    {A : Finset ↥Λ} (hA : edgeBoundary (planeDomainGraph Λ) A = ∅) :
    A = ∅ ∨ A = Finset.univ := by
  rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr (Finset.eq_univ_of_forall fun y ↦
      (mem_iff_of_reachable_of_edgeBoundary_eq_empty hA (hΛ x y)).1 hx)

/-- The entropy of a region is at most the sum of the entropies of its sites. -/
theorem regionEntropy_le_card_mul {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) {s : ℝ}
    (hs : ∀ x, regionEntropy Ω {x} ≤ s) (B : Finset ↥Λ) : regionEntropy Ω B ≤ B.card * s := by
  induction B using Finset.induction_on with
  | empty => rw [regionEntropy_empty _ _ hΩ]; simp
  | insert x B hx ih =>
    rw [Finset.insert_eq, Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2 hx),
      Finset.card_singleton]
    refine (regionEntropy_union_le _ Ω hΩ _ _ (Finset.disjoint_singleton_left.2 hx)).trans ?_
    push_cast
    linarith [hs x]

/-! ### The area law -/

/-- **The area law from the collar bound and its amplification.** For all constants there is `C ≥ 0`
with the following property. Let `Λ` be a finite region of the plane with a connected graph, with
arbitrary finite-dimensional spaces at its sites, and `Ω` a unit vector with site entropies at most
`s`. Let `A` be a set of sites for which `Ω` satisfies the collar bound with the constants `C₁`,
`N₁` and the amplification bound for the input constant `C₁` with the constants `C₂`, `N₂`. Then
`S(A) ≤ C |∂A|`. The constant does not depend on `Λ`, on `A`, on `Ω` or on the dimensions. -/
theorem exists_regionEntropy_le {s D₀ Ctpl : ℝ} (hs0 : 0 ≤ s) (hD₀ : 1 ≤ D₀) (hCtpl : 24 ≤ Ctpl)
    (C₁ C₂ : ℝ) (N₁ N₂ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Finset (ℤ × ℤ)), (planeDomainGraph Λ).Preconnected →
      ∀ (X : ↥Λ → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        (Ω : EuclideanSpace ℂ (Config X)), ‖Ω‖ = 1 → (∀ x, regionEntropy Ω {x} ≤ s) →
      ∀ A : Finset ↥Λ, CollarBound Ω A D₀ Ctpl C₁ N₁ → Amplification Ω A C₁ C₂ N₂ →
        regionEntropy Ω A ≤ C * (edgeBoundary (planeDomainGraph Λ) A).card := by
  classical
  obtain ⟨C₃, hC₃⟩ := twoFamilyDecomposition D₀ Ctpl
    (uniformAreaLawScale N₁ N₂ C₂) (one_le_two.trans (two_le_uniformAreaLawScale N₁ N₂ C₂))
  set cD := max C₃ 0
  set cM := max C₂ 0
  have hcD : 0 ≤ cD := le_max_right _ _
  have hcM : 0 ≤ cM := le_max_right _ _
  refine ⟨cD * s + cM * cD / 2, by positivity, ?_⟩
  intro Λ hΛ X _ _ Ω hΩ hs A hcol hamp
  rcases Nat.eq_zero_or_pos (edgeBoundary (planeDomainGraph Λ) A).card with hb | hb
  · rw [hb, Nat.cast_zero, mul_zero]
    rcases eq_empty_or_eq_univ_of_edgeBoundary hΛ (Finset.card_eq_zero.1 hb) with rfl | rfl
    · exact (regionEntropy_empty _ Ω hΩ).le
    · exact (regionEntropy_univ _ Ω hΩ).le
  obtain ⟨P, n, t, T, hres, hne, hsub, hsep, hL, hn, hclear, hord, hsum⟩ := hC₃ Λ A hb
  have hN₁ : N₁ ≤ uniformAreaLawScale N₁ N₂ C₂ := le_max_left _ _
  have hN₂ : N₂ ≤ uniformAreaLawScale N₁ N₂ C₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hN₃ : Exponents.collarRadiusThreshold C₂ 1 ≤ uniformAreaLawScale N₁ N₂ C₂ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h2 := two_le_uniformAreaLawScale N₁ N₂ C₂
  have hell : (Exponents.geometryEll : ℝ) = Exponents.amplificationEpsilon := by
    norm_num [Exponents.geometryEll, Exponents.amplificationEpsilon]
  -- the mutual information of a piece with the exterior and the earlier pieces of its family
  have hpiece : ∀ i, regionMutualInformation Ω (P.piece i) (Aᶜ ∪ P.earlierSameFamily i) ≤
      cM * ((n i : ℝ) ^ 100)⁻¹ := fun i ↦ by
    have hni := hn i
    have hnpos : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
    have hLs : width (n i) ≤ t i := by
      have := hL i
      rwa [hell] at this
    have hTne : (target A (T i).points).Nonempty := (hne i).mono (hsub i)
    obtain ⟨hX, hS, hY, hcard⟩ := (T i).collar_cut_card_le hCtpl Λ A (hsep i) hD₀ hLs
    obtain ⟨r, hr, hinfo⟩ := hamp (n i) (hN₂.trans hni) (T i).points
      (fun x hx y hy ↦ by
        have h := (T i).diameter x hx y hy
        rw [← cast_supDist] at h
        exact_mod_cast h) hTne (hclear i) hcard
      (hX.trans (by omega)) hY (hS.trans (by omega))
      (hcol (n i) (t i) (hN₁.trans hni) (T i) (hsep i) hLs hTne (hclear i))
    have hsmall :=
      Exponents.collar_radius_lt_of_collarRadiusThreshold_le one_pos (hN₃.trans hni) r hr
    have hβ : 0 < (n i : ℝ) ^ (Exponents.beta : ℝ) := Real.rpow_pos_of_pos hnpos _
    have hA := graphNeighborhood_collar_subset_of_threshold_le C₂ (hN₃.trans hni) r hr Λ A
      (T i).points fun x hx z hz ↦ by
        have := hclear i x hx z hz
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith only [this, hsmall, hr0]
    refine (hinfo (P.piece i) (hsub i) _ ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [Finset.disjoint_union_left]
    refine ⟨disjoint_compl_left.mono_right hA, Finset.disjoint_left.2 fun y hy hyN ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := exists_supDist_le_of_mem_graphNeighborhood (T i).nonempty
      (fun x hx ↦ (Finset.mem_filter.1 hx).2) hyN
    have hxy' : ((supDist x y.val : ℤ) : ℝ) ≤ (width (n i) : ℝ) + 2 * r := by exact_mod_cast hxy
    have hsmall' : (width (n i) : ℝ) + 2 * r < 1 * (n i : ℝ) ^ (Exponents.beta : ℝ) := hsmall
    linarith only [hord i x hx y hy, hxy', hsmall', hβ]
  -- the pieces, the residual set and the sum over the scales
  have hbR : (0 : ℝ) ≤ (edgeBoundary (planeDomainGraph Λ) A).card := Nat.cast_nonneg _
  have h1 := P.entropy_le_residual_add_half_sum _ Ω hΩ _ hpiece
  have h3 := regionEntropy_le_card_mul hΩ hs P.residual
  have h4 : (P.residual.card : ℝ) * s ≤ cD * (edgeBoundary (planeDomainGraph Λ) A).card * s :=
    mul_le_mul_of_nonneg_right
      (hres.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hbR)) hs0
  have h5 : ∑ i, cM * ((n i : ℝ) ^ 100)⁻¹ ≤
      cM * (cD * (edgeBoundary (planeDomainGraph Λ) A).card) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hbR)) hcM
  linarith only [h1, h3, h4, h5]

/-! ### Gapped spin systems -/

open scoped Matrix.Norms.L2Operator in
/-- The hypotheses are satisfied by the ground states of gapped spin systems: the collar bound of
TNLean gives `LGT.AreaLawInterface.CollarBound`. -/
theorem collarBound_of_sublinearCollarBoundAt {q R : ℕ} {J Δ D₀ Ctpl C : ℝ} {N : ℕ}
    (h : SublinearCollarBoundAt q R J Δ D₀ Ctpl C N) (H : PlaneInteraction Λ q R)
    (hH : ∀ Y, (H.term Y).IsHermitian) (hJ : ∀ Y, ‖H.term Y‖ ≤ J) {E₀ : ℝ}
    {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1) (hgap : IsGapped H.hamiltonian E₀ Δ)
    (hspan : groundSpace H.hamiltonian E₀ = Submodule.span ℂ {Ω}) (A : Finset ↥Λ) :
    CollarBound (X := fun _ ↦ Fin q) Ω A D₀ Ctpl C N :=
  fun n s₀ hn T hsep hw _ _ ↦ (h n s₀ hn Λ Ω ⟨H, hH, hJ, E₀, hΩ, hgap, hspan⟩
    A T hsep hw).information

open scoped Matrix.Norms.L2Operator in
/-- The hypotheses are satisfied by the ground states of gapped spin systems: the amplification
bound of TNLean gives `LGT.AreaLawInterface.Amplification`. -/
theorem amplification_of_amplificationBoundAt {q R : ℕ} {J Δ C₀ C : ℝ} {N : ℕ}
    (h : AmplificationBoundAt q R J Δ (max C₀ 10) 100 C N) (H : PlaneInteraction Λ q R)
    (hH : ∀ Y, (H.term Y).IsHermitian) (hJ : ∀ Y, ‖H.term Y‖ ≤ J) {E₀ : ℝ}
    {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1) (hgap : IsGapped H.hamiltonian E₀ Δ)
    (hspan : groundSpace H.hamiltonian E₀ = Submodule.span ℂ {Ω}) (A : Finset ↥Λ) :
    Amplification (X := fun _ ↦ Fin q) Ω A C₀ C (max 2 N) := by
  intro n hn T _ _ _ hcard hX hY hS hI
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h10 : (10 : ℝ) ≤ max C₀ 10 := le_max_right _ _
  have h8 {m : ℕ} (hm : m ≤ 8 * n) : (m : ℝ) ≤ max C₀ 10 * n := by
    have : (m : ℝ) ≤ 8 * n := by exact_mod_cast hm
    nlinarith
  obtain ⟨r, hr, hinfo, -⟩ := h n ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) Λ Ω
    ⟨H, hH, hJ, E₀, hΩ, hgap, hspan⟩ A T
    ⟨hI.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), h8 hX, h8 hS,
      h8 hY, by
        have h1 : ((collar A T n).card : ℝ) ≤ 10 * (n : ℝ) ^ 2 := by exact_mod_cast hcard
        exact h1.trans (mul_le_mul_of_nonneg_right h10 (by positivity))⟩
  exact ⟨r, hr, hinfo⟩

end AreaLawInterface

end LGT
