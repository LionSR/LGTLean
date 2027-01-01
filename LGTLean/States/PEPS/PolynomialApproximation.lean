/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.CellInformation
import LGTLean.States.PEPS.InformationReset
import LGTLean.States.PEPS.PatchSupply
import TNLean.PEPS.Approximation.Exact.ExactFiniteException
import TNLean.PEPS.Approximation.PolynomialPEPSExplicitConstant

/-!
# Projected entangled pair states with a polynomial dependence on the local dimension

TNLean proves that the ground state, with a gap `Δ`, of a Hamiltonian of finite range on the `L × L`
square is within `1/L` of a projected entangled pair state of bond dimension `C L^c`. There `C` and
`c` depend in an uncontrolled way on the number `q` of states of a site and on a bound of all terms
of the Hamiltonian. A lattice gauge theory with a cutoff that grows with `L` has a `q` and on-site
terms that grow with `L`, and the theorem does not apply with fixed constants.

Here the bond dimension is at most **`A q^k L^c`, where `A`, `k` and `c` depend neither on `q` nor
on the terms on one site**, for all `L ≥ L₀ (1 + log q)`
(`LGT.ProductTerms.exists_hasPEPSApproximation`). If `q` is at most a power of `log L`, the bond
dimension is polynomial in `L`.

**Hypotheses.** Two conditions on the vector `Ω`.

* `LGT.ProductTerms.IsProductTermGroundState`: `Ω` is the only ground state among the vectors
  that are invariant under a local symmetry of range `R`, with a gap `Δ` **on these vectors**, of a
  Hamiltonian of range `R` that commutes with the symmetry and whose terms across a cut are sums of
  at most `N²` products and have norm at most `J`. Without a symmetry this is a gap on all vectors.
* `LGT.ProductTerms.StateBounds`: bounds of the entropy of a site, the area law, and the collar and
  amplification bounds for the set of all sites, with given constants.

In TNLean the second condition follows from the first one with constants that depend on `q`. **Here
it is a hypothesis**; for planar Hamiltonians without a cutoff, `LGTLean.States.PlanarAreaLaw` and
`LGTLean.States.PlanarAmplification` are about it. No gauge theory is treated here, see
`docs/conjectures/peps_without_cutoff.md`.

The statements mention no gauge theory and belong in TNLean.

## Main definitions

* `LGT.ProductTerms.StateBounds` — the bounds on a vector.
* `LGT.ProductTerms.PolyBound` — a function of `q ≥ 1` that is at most `C q^k`.

## Main results

* `LGT.ProductTerms.polyBound_pepsLargeSizePrefactorOf` — TNLean's prefactor of the bond dimension
  is at most a power of `q`.
* `LGT.ProductTerms.exists_hasPEPSApproximation` — **the approximation**.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*, September 24, 2026,
  Theorem 1.1, as formalized in TNLean. The manuscript was not consulted for this file; the number
  is that recorded in TNLean.
-/

open ManyBody TNLean.PEPS.Approximation TNLean.PEPS.AreaLaw TNLean.PEPS.EncodedFrame
  TNLean.Network LGT.AreaLawInterface

noncomputable section

namespace LGT

namespace ProductTerms

/-! ### The dependence of the prefactor on the dimension of a site -/

/-- `|f q| ≤ C q^k` for all `q ≥ 1`, for some `C` and `k`. -/
def PolyBound (f : ℕ → ℝ) : Prop := ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → |f q| ≤ C * q ^ k

namespace PolyBound

variable {f g : ℕ → ℝ}

theorem const (c : ℝ) : PolyBound fun _ ↦ c := ⟨|c|, 0, abs_nonneg c, fun q _ ↦ by simp⟩

theorem natCast : PolyBound fun q ↦ (q : ℝ) := ⟨1, 1, zero_le_one, fun q _ ↦ by simp⟩

theorem mono (hf : PolyBound f) (h : ∀ q, |g q| ≤ |f q|) : PolyBound g := by
  obtain ⟨C, k, hC, hf⟩ := hf
  exact ⟨C, k, hC, fun q hq ↦ (h q).trans (hf q hq)⟩

theorem abs (hf : PolyBound f) : PolyBound fun q ↦ |f q| := hf.mono fun q ↦ (abs_abs (f q)).le

theorem add (hf : PolyBound f) (hg : PolyBound g) : PolyBound fun q ↦ f q + g q := by
  obtain ⟨C, k, hC, hf⟩ := hf
  obtain ⟨D, l, hD, hg⟩ := hg
  refine ⟨C + D, k + l, by positivity, fun q hq ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q : ℝ) ^ k ≤ q ^ (k + l) := pow_le_pow_right₀ hq1 (Nat.le_add_right k l)
  have h2 : (q : ℝ) ^ l ≤ q ^ (k + l) := pow_le_pow_right₀ hq1 (Nat.le_add_left l k)
  calc |f q + g q| ≤ C * q ^ k + D * q ^ l :=
        (abs_add_le _ _).trans (add_le_add (hf q hq) (hg q hq))
    _ ≤ C * q ^ (k + l) + D * q ^ (k + l) := by gcongr
    _ = _ := by ring

theorem mul (hf : PolyBound f) (hg : PolyBound g) : PolyBound fun q ↦ f q * g q := by
  obtain ⟨C, k, hC, hf⟩ := hf
  obtain ⟨D, l, hD, hg⟩ := hg
  refine ⟨C * D, k + l, by positivity, fun q hq ↦ ?_⟩
  rw [abs_mul]
  calc |f q| * |g q| ≤ (C * q ^ k) * (D * q ^ l) :=
        mul_le_mul (hf q hq) (hg q hq) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem pow (hf : PolyBound f) (j : ℕ) : PolyBound fun q ↦ f q ^ j := by
  induction j with
  | zero => simpa using const 1
  | succ j ih => simpa only [pow_succ] using ih.mul hf

theorem max (hf : PolyBound f) (hg : PolyBound g) : PolyBound fun q ↦ max (f q) (g q) :=
  (hf.abs.add hg.abs).mono fun q ↦ by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (f q)) (abs_nonneg (g q)))]
    rcases max_cases (f q) (g q) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)

theorem natCeil (hf : PolyBound f) : PolyBound fun q ↦ ((⌈f q⌉₊ : ℕ) : ℝ) :=
  (hf.abs.add (const 1)).mono fun q ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (add_nonneg (abs_nonneg (f q)) zero_le_one)]
    exact (Nat.cast_le.2 (Nat.ceil_mono (le_abs_self (f q)))).trans
      (Nat.ceil_lt_add_one (abs_nonneg (f q))).le

end PolyBound

/-- The prefactor of the patches is at most a power of `q`. -/
theorem polyBound_adaptivePatchPrefactor (B₀ : ℝ) :
    PolyBound fun q ↦ adaptivePatchPrefactor q B₀ := by
  unfold adaptivePatchPrefactor
  exact (PolyBound.natCast.pow 81).max (.const _)

theorem polyBound_protocolExpansionConstant (ν : ℝ) {C : ℕ → ℝ} (hC : PolyBound C) :
    PolyBound fun q ↦ protocolExpansionConstant ν (C q) := by
  unfold protocolExpansionConstant rewriteGatePrefactor
  push_cast
  have h1 := hC.natCeil.add (.const 1)
  exact (h1.pow _).mul ((((PolyBound.const _).mul (h1.pow _)).add (.const 1)).pow _)

/-- The prefactor of the links is at most a power of `q`. -/
theorem polyBound_pepsLinkPrefactorOf (D : ℝ) : PolyBound fun q ↦ pepsLinkPrefactorOf q D := by
  have hE := polyBound_protocolExpansionConstant protocolMeshRatio
    (polyBound_adaptivePatchPrefactor (20 * D))
  unfold pepsLinkPrefactorOf sumCompressionPrefactor sampledNetworkPrefactor
  have hK := (hE.max (.const 0)).max (.const 0)
  have hS := (PolyBound.const 1).add (hE.max (.const 0))
  have hq := (PolyBound.const 1).add (PolyBound.natCast.max (.const 0))
  exact ((hK.mul (((((PolyBound.const _)).mul (((PolyBound.const _).mul hS).pow 2)).add
    (.const 2)).pow _)).pow 2).add
      (((PolyBound.const _).mul (((hS.pow _).mul (hq.pow 4)).pow 2)).add (.const 2))

/-- **The prefactor of the bond dimension is at most a power of `q`.** -/
theorem polyBound_pepsLargeSizePrefactorOf (D : ℝ) :
    PolyBound fun q ↦ pepsLargeSizePrefactorOf q D := by
  unfold pepsLargeSizePrefactorOf
  exact ((polyBound_pepsLinkPrefactorOf D).max (.const 1)).pow _

/-! ### The approximation -/

/-- **The bounds on a vector** `Ω` on the sites of a finite region of the plane. The entropy of a
site is at most `σ`; the entropy of a set of sites is at most `C_A` times the number of its boundary
edges; and the collar bound and the amplification bound hold for the set of all sites, with the
constants `C₁`, `N₁` and `C₂`, `N₂`. -/
structure StateBounds (σ C_A D₀ Ctpl C₁ C₂ : ℝ) (N₁ N₂ : ℕ) {Λ : Finset (ℤ × ℤ)} {X : ↥Λ → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] (Ω : EuclideanSpace ℂ (Config X)) : Prop where
  site_le : ∀ x, regionEntropy Ω {x} ≤ σ
  areaLaw : ∀ A : Finset ↥Λ,
    regionEntropy Ω A ≤ C_A * (edgeBoundary (planeDomainGraph Λ) A).card
  collar : CollarBound Ω Finset.univ D₀ Ctpl C₁ N₁
  amplification : Amplification Ω Finset.univ C₁ C₂ N₂

/-- **An approximation by projected entangled pair states with a polynomial dependence on the local
dimension.** For all constants there are `A`, `k`, `c` and `L₀` with the following property. Let `Ω`
be a vector on the `L × L` square lattice, `L ≥ 2`, with `q ≥ 2` states at a site and `L ≥ L₀ (1 +
log q)`. Let `Ω` be an eigenvector of a Hamiltonian of range `R` whose terms across a cut have norm
at most `J` and are sums of at most `N²` products, invariant under a local symmetry of the
Hamiltonian, with a gap `Δ` **on the invariant vectors**
(`LGT.ProductTerms.IsProductTermGroundState`), and let it satisfy `LGT.ProductTerms.StateBounds`.
Then `Ω` is within `1/L`, up to a phase, of the normalized vector of a projected entangled pair
state of bond dimension at most `A q^k L^c`.

**The constants depend neither on `q` nor on the terms on one site.** -/
theorem exists_hasPEPSApproximation {R N : ℕ} {J Δ σ C_A D₀ Ctpl C₁ C₂ : ℝ} {N₁ N₂ : ℕ} (hR : 1 ≤ R)
    (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hσ : 0 ≤ σ) (hC_A : 0 ≤ C_A) (hD₀ : 1 ≤ D₀) (hCtpl : 24 ≤ Ctpl) :
    ∃ (A : ℝ) (k : ℕ) (c L₀ : ℝ), 0 < A ∧ 0 < c ∧ 1 ≤ L₀ ∧ ∀ q : ℕ, 2 ≤ q → ∀ L : ℕ, 2 ≤ L →
      L₀ * (1 + Real.log q) ≤ L →
      ∀ Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)),
        IsProductTermGroundState q R N J Δ L Ω →
        StateBounds (X := fun _ ↦ Fin q) σ C_A D₀ Ctpl C₁ C₂ N₁ N₂ (rectangleAreaLawState Ω) →
        HasPEPSApproximation (A * q ^ k) c L q Ω := by
  -- the angular scale
  set a : ℝ := angularConstant / 2 with ha_def
  have ha : 0 < a := by unfold a angularConstant; norm_num
  obtain ⟨ha', ha'a, hd, hda', -⟩ := angularMargin_cellSide_bounds ha
  set cl := angularClearance a (angularMargin a) (angularCellSide a) with hcl
  have hc : 0 < cl := div_pos (AngularGrid.angular_clearance_pos ha' ha'a hda') hd
  set Kc := cellInformationExponent cl Ctpl N₁ C₂ N₂
  set Cc := cellConstant σ cl Ctpl N₁ C₂ N₂
  set Cp := onsiteResetWidth R J Δ ((60 : ℕ) : ℝ) with hCp
  have hCp0 : 0 < Cp := onsiteResetWidth_pos R J hΔ (by norm_num)
  set D := angularCellResetSlope Cp (angularMargin a) (angularCellSide a) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  set T := angularCellResetThreshold (angularMargin a) (angularCellSide a) Cp Cc
    (angularCellCount a 1 4) Kc with hT
  set P := 8 * √(2 * onsiteFilterPrefactor R J Δ (2 * ((60 : ℕ) : ℝ) + 10)) with hP
  have hP0 : 0 ≤ P := by positivity
  obtain ⟨A, k, hA0, hA⟩ := polyBound_pepsLargeSizePrefactorOf D
  set e := patchExponent R N J Δ (20 * D) 60 C_A
  refine ⟨A + 1, k, pepsBondExponentOfPatch e,
    max (max T P) (max 1 (2 * pepsNetworkErrorConstant)), by linarith,
    pepsBondExponentOfPatch_pos e, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro q hq L hL hqL Ω hΩ hb
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq1'
  set M := max (max T P) (max 1 (2 * pepsNetworkErrorConstant)) with hM
  have hM1 : 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hML : M ≤ L := (le_mul_of_one_le_right (by linarith) (by linarith)).trans hqL
  -- the family
  set G : ∀ L : ℕ, EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) → Prop :=
    fun L Ω ↦ IsProductTermGroundState q R N J Δ L Ω ∧
      StateBounds (X := fun _ ↦ Fin q) σ C_A D₀ Ctpl C₁ C₂ N₁ N₂ (rectangleAreaLawState Ω) with hG
  have hunit : ∀ L Ω, G L Ω → ‖Ω‖ = 1 := fun L Ω h ↦ by
    obtain ⟨⟨H, W, _, 𝔏, -, -, -, E₀, h1⟩, -⟩ := h
    exact (norm_rectangleAreaLawState Ω).symm.trans h1.norm_eq_one
  have hcell : SquareCellInformationBound q G cl Cc Kc :=
    squareCellInformationBound hσ hD₀ hCtpl (fun L Ω h ↦
      ⟨(norm_rectangleAreaLawState Ω).trans (hunit L Ω h), h.2.site_le, h.2.collar,
        h.2.amplification⟩) hc
  have hreset : SquareResetBound q G ((60 : ℕ) : ℝ) Cp
      (onsiteResetThreshold q R J Δ ((60 : ℕ) : ℝ)) := fun L hL Ω h ↦
    IsProductTermGroundState.squareResetBound hq1 hJ hΔ (by norm_num) L hL Ω h.1
  have hang : IsAngularScale q G (angularConstant / 2) 1 4 60 D (M * (1 + Real.log q)) := by
    refine isAngularScale_of_bounds hunit ha 4 (p := 60) (by norm_num) hcell hreset
      (cellConstant_pos _ _ _ _ _ _) (cellInformationExponent_pos _ _ _ _ _).le hCp0 le_rfl ?_
    have h1 : M ≤ M * (1 + Real.log q) := le_mul_of_one_le_right (by linarith) (by linarith)
    refine max_le (((le_max_left _ _).trans (le_max_left _ _)).trans h1) (max_le (hM1.trans h1) ?_)
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by linarith)
  have harea : SquareEntropyAreaLawAt q G C_A := by
    refine ⟨hC_A, fun L Ω h A ↦ ?_⟩
    have h1 := h.2.areaLaw (A.map (rectangleSiteEquiv L L).toEmbedding)
    rw [card_edgeBoundary_rectangle] at h1
    exact (finiteProductEntropy_relabel (rectangleSiteEquiv L L) q Ω A).symm.trans_le h1
  have hsupply : ∀ L : ℕ, 2 ≤ L →
      ∀ Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)), G L Ω →
      AdaptivePatchSupply (cellCenterPos L) Ω (20 * D) (adaptivePatchPrefactor q (20 * D)) e
        60 L := fun L hL Ω h ↦ by
    obtain ⟨H, W, _, 𝔏, hH, -, -, E₀, h1⟩ := h.1
    exact AdaptivePatchSupply.cellCenterPos (adaptivePatchSupply_of_invariantGap harea (by omega) hR
      hΔ (by linarith) (by norm_num) hL h H hH 𝔏.toOnsite h1.norm_eq_one h1.isInvariantVector
      h1.eigen h1.gap)
  have hsize : pepsSizeThresholdOf (M * (1 + Real.log q)) ≤ L :=
    max_le (Nat.ceil_le.2 (max_le hqL (hM1.trans hML)))
      (Nat.ceil_le.2 (((le_max_right _ _).trans (le_max_right _ _)).trans hML))
  refine (hasPEPSApproximation_of_patchSupply hq hunit hD1 hang hsupply L hL hsize Ω
    ⟨hΩ, hb⟩).mono_prefactor ?_
  have h1 : 0 ≤ (q : ℝ) ^ k := by positivity
  linarith [(le_abs_self _).trans (hA q hq1)]

end ProductTerms

end LGT
