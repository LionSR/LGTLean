/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.AreaLawInterface
import TNLean.PEPS.Approximation.Information.SquareCellConditionalInformation

/-!
# The information of a cell from two bounds on the state

TNLean's approximation of a gapped ground state by projected entangled pair states needs a bound of
the information of a cell of side `s`, conditioned on other cells, with everything at a distance
`c s`: at most `C₁ (1 + log s)^K`. TNLean proves it from the collar bound and its amplification,
**as statements on all Hamiltonians with a given bound of the terms**, and charges a site with the
logarithm of its dimension.

Here the two bounds are hypotheses on **one vector** `Ω`
(`LGT.AreaLawInterface.CollarBound`, `LGT.AreaLawInterface.Amplification`, for the set of all
sites), no Hamiltonian occurs, the spaces of the sites are arbitrary, and a site is charged with its
entropy (`LGT.AreaLawInterface.cell_information_le`). So the constants do not see a cutoff of the
spaces of the sites if the two bounds and the site entropies do not.

The set of all sites has no boundary. So the conditions of the two bounds on the distance from the
boundary are empty here.

**This is an implication.** The two bounds are hypotheses; for planar Hamiltonians with a gap and
without a cutoff they are the subject of `LGTLean.States.PlanarScan` and
`LGTLean.States.PlanarAmplification`.

## Main results

* `LGT.AreaLawInterface.coarse_information_le` — the mutual information of a union of few boxes of
  diameter about `u` with everything at a distance more than `u^β`, `β < 1`, is bounded.
* `LGT.AreaLawInterface.cell_information_le` — **the information of a cell**.
* `LGT.AreaLawInterface.squareCellInformationBound` — the same in the form in which
  `TNLean.PEPS.Approximation.isAngularScale_of_bounds` uses it.

The statements mention no gauge theory and belong in TNLean.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*, September 24, 2026,
  Proposition 3.1 and Lemma 3.2, as formalized in TNLean. The manuscript was not consulted for this
  file; the numbers are those recorded in TNLean.
-/

open ManyBody TNLean.PEPS.AreaLaw TNLean.PEPS.Approximation

noncomputable section

namespace LGT

namespace AreaLawInterface

variable {Λ : Finset (ℤ × ℤ)} {X : ↥Λ → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

theorem boundaryEndpoints_univ (Λ : Finset (ℤ × ℤ)) :
    boundaryEndpoints Λ (Finset.univ : Finset ↥Λ) = ∅ := by
  classical
  unfold boundaryEndpoints
  rw [edgeBoundary_univ]
  simp

theorem regionMutualInformation_empty_left {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    (E : Finset ↥Λ) : regionMutualInformation Ω ∅ E = 0 := by
  simp only [regionMutualInformation, Finset.empty_union, regionEntropy_empty _ Ω hΩ]
  ring

/-- **The coarse bound for one state.** Let `Ω` satisfy the collar bound and the amplification bound
for the set of all sites. For `u` at least the threshold `coarseInformationThreshold` of TNLean, a
union `T` of at most `N₀` boxes of diameter at most `A₀ u`, sites `Y` in `T`, and sites `E` at a
distance more than `u^β` from `T`, the mutual information of `Y` and `E` is at most
`max C_a 0`. -/
theorem coarse_information_le {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    {D₀ Ctpl C Ca : ℝ} {N Na : ℕ} (hD₀ : 1 ≤ D₀) (hCtpl : 24 ≤ Ctpl)
    (hcol : CollarBound Ω Finset.univ D₀ Ctpl C N)
    (hamp : Amplification Ω Finset.univ C Ca Na) (N₀ : ℕ) (A₀ : ℝ) {u : ℝ}
    (hu : coarseInformationThreshold Ctpl N₀ A₀ N Ca Na ≤ u) {T : Finset (ℤ × ℤ)}
    (hT : IsBoxUnion N₀ T) (hdiam : ∀ x ∈ T, ∀ y ∈ T, ((supDist x y : ℤ) : ℝ) ≤ A₀ * u)
    {Y : Finset ↥Λ} (hY : ∀ y ∈ Y, y.val ∈ T) {E : Finset ↥Λ}
    (hE : ∀ t ∈ T, ∀ y ∈ E, u ^ (Exponents.beta : ℝ) < ((supDist t y.val : ℤ) : ℝ)) :
    regionMutualInformation Ω Y E ≤ max Ca 0 := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · rw [regionMutualInformation_empty_left hΩ]
    exact le_max_right _ _
  have hTne : T.Nonempty := ⟨_, hY y₀ hy₀⟩
  unfold coarseInformationThreshold coarseScaleFactor at hu
  set ε : ℝ := (Exponents.amplificationEpsilon : ℝ) with hε
  set β₀ : ℝ := (Exponents.beta : ℝ) with hβ₀
  have hε0 : 0 < ε := by norm_num [hε, Exponents.amplificationEpsilon]
  have hε1 : ε ≤ 1 := by norm_num [hε, Exponents.amplificationEpsilon]
  have hβ₀0 : 0 ≤ β₀ := by norm_num [hβ₀, Exponents.beta, Exponents.boxError]
  set A : ℝ := max A₀ 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  set c₁ : ℝ := (max Ctpl 0 + 1) * (N₀ + 1) with hc₁
  have hc₁1 : 1 ≤ c₁ := by
    have h1 : 1 ≤ max Ctpl 0 + 1 := by linarith [le_max_right Ctpl 0]
    have h2 : (1 : ℝ) ≤ N₀ + 1 := by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    nlinarith
  set K : ℝ := c₁ * (A + 4) with hK
  have hK1 : 1 ≤ K := by nlinarith
  have hK0 : 0 < K := by linarith
  set η : ℝ := (K ^ β₀)⁻¹ with hη
  have hηpos : 0 < η := inv_pos.mpr (Real.rpow_pos_of_pos hK0 _)
  set N₃ := Exponents.collarRadiusThreshold Ca η
  have huN : ((max (max N Na) (max N₃ 2) : ℕ) : ℝ) ≤ u := (le_max_left _ _).trans hu
  have huK : K ^ ε⁻¹ ≤ u := (le_max_right _ _).trans hu
  have hu2 : (2 : ℝ) ≤ u := le_trans (by exact_mod_cast (by omega :
    2 ≤ max (max N Na) (max N₃ 2))) huN
  have hu0 : 0 ≤ u := by linarith
  -- the scales of the template
  set s₀ : ℕ := ⌈A * u⌉₊ + 1 with hs₀
  set n : ℕ := ⌈c₁ * (A * u + 3)⌉₊ with hn
  have hAu : 0 ≤ A * u := by positivity
  have hs₀lo : A * u + 1 ≤ s₀ := by
    rw [hs₀]; push_cast; linarith [Nat.le_ceil (A * u)]
  have hs₀hi : (s₀ : ℝ) ≤ A * u + 2 := by
    rw [hs₀]; push_cast; linarith [Nat.ceil_lt_add_one hAu]
  have hnlo : c₁ * (A * u + 3) ≤ n := Nat.le_ceil _
  have hnhi : (n : ℝ) ≤ K * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ c₁ * (A * u + 3) by positivity)
    rw [← hn] at this
    have : c₁ * (A * u + 3) + 1 ≤ c₁ * (A * u + 4) := by nlinarith
    rw [hK]; nlinarith
  have hnu : u ≤ n := by nlinarith
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hnN : max (max N Na) (max N₃ 2) ≤ n := by exact_mod_cast huN.trans hnu
  obtain ⟨Tt, hTt⟩ := hT.exists_template hTne (Ctpl := Ctpl) (n := n) (s₀ := s₀)
    (D := A * u)
    (fun x hx y hy ↦ (hdiam x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0))
    hs₀lo (by nlinarith) hn0 (by
      have h1 : max Ctpl 0 * N₀ ≤ c₁ := by
        rw [hc₁]
        nlinarith [le_max_right Ctpl 0, (Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
      have h3 : (s₀ + 1 : ℝ) ≤ A * u + 3 := by linarith
      calc max Ctpl 0 * N₀ * (s₀ + 1 : ℝ) ≤ c₁ * (A * u + 3) :=
            mul_le_mul h1 h3 (by positivity) (by linarith)
        _ ≤ n := hnlo)
  subst hTt
  -- the width of the collar
  have hpow : (n : ℝ) ^ (1 - ε) ≤ u := by
    have hKε : K ≤ u ^ ε := by
      calc K = (K ^ ε⁻¹) ^ ε := (Real.rpow_inv_rpow hK0.le hε0.ne').symm
        _ ≤ u ^ ε := Real.rpow_le_rpow (by positivity) huK hε0.le
    calc (n : ℝ) ^ (1 - ε) ≤ (K * u) ^ (1 - ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hnhi (by linarith)
      _ = K ^ (1 - ε) * u ^ (1 - ε) := Real.mul_rpow hK0.le hu0
      _ ≤ K * u ^ (1 - ε) := by
          gcongr
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hK1 (show 1 - ε ≤ 1 by linarith)
      _ ≤ u ^ ε * u ^ (1 - ε) := by gcongr
      _ = u := by
          rw [← Real.rpow_add (by linarith), add_sub_cancel, Real.rpow_one]
  have hℓ : width n ≤ s₀ := Nat.floor_le_of_le (by nlinarith)
  -- the set of all sites has no boundary
  have hsep : Tt.IsSeparated D₀ (boundaryEndpoints Λ Finset.univ) := by
    intro x _ z hz
    rw [boundaryEndpoints_univ] at hz
    simp at hz
  have hclear : IsClear (Finset.univ : Finset ↥Λ) Tt.points n := by
    intro x _ z hz
    rw [boundaryEndpoints_univ] at hz
    simp at hz
  have hYT : Y ⊆ target Finset.univ Tt.points := fun y hy ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hY y hy⟩
  have htne : (target (Finset.univ : Finset ↥Λ) Tt.points).Nonempty := ⟨y₀, hYT hy₀⟩
  obtain ⟨hX, hS, hYc, hcard⟩ := Tt.collar_cut_card_le hCtpl Λ Finset.univ hsep hD₀ hℓ
  obtain ⟨r, hr, hout⟩ := hamp n ((le_max_right _ _).trans ((le_max_left _ _).trans hnN)) Tt.points
    (fun x hx y hy ↦ by
      have h := Tt.diameter x hx y hy
      rw [← cast_supDist] at h
      exact_mod_cast h) htne hclear hcard (hX.trans (by omega)) hYc (hS.trans (by omega))
    (hcol n s₀ ((le_max_left _ _).trans ((le_max_left _ _).trans hnN)) Tt hsep hℓ htne hclear)
  -- the collar and twice the radius stay below `u^β`
  have hrad : (width n : ℝ) + 2 * r < u ^ β₀ := by
    have h : (width n : ℝ) + 2 * r < η * (n : ℝ) ^ β₀ :=
      Exponents.collar_radius_lt_of_collarRadiusThreshold_le hηpos
        ((le_max_left _ _).trans ((le_max_right _ _).trans hnN)) r hr
    calc (width n : ℝ) + 2 * r < η * (n : ℝ) ^ β₀ := h
      _ ≤ η * (K * u) ^ β₀ := by gcongr
      _ = u ^ β₀ := by
          rw [Real.mul_rpow hK0.le hu0, ← mul_assoc, hη,
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hK0 _).ne', one_mul]
  have hdisj : Disjoint E (graphNeighborhood (planeDomainGraph Λ)
      (collar Finset.univ Tt.points n) (2 * r)) := by
    rw [Finset.disjoint_left]
    intro y hyE hyN
    obtain ⟨t, ht, hdist⟩ := exists_supDist_le_of_mem_graphNeighborhood
      Tt.nonempty (fun x hx ↦ (Finset.mem_filter.mp hx).2) hyN
    have hdist' : ((supDist t y.val : ℤ) : ℝ) ≤ (width n : ℝ) + 2 * r := by exact_mod_cast hdist
    linarith [hE t ht y hyE]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 100 := one_le_pow₀ (by exact_mod_cast hn0)
  calc regionMutualInformation Ω Y E ≤ Ca * ((n : ℝ) ^ 100)⁻¹ := hout Y hYT E hdisj
    _ ≤ max Ca 0 * ((n : ℝ) ^ 100)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max Ca 0 := mul_le_of_le_one_right (le_max_right _ _) (inv_le_one_of_one_le₀ hn1)

/-- The prefactor of the information of a cell. It is TNLean's `cellInformationConstant` with a
bound `σ` of the entropies of the sites in place of the logarithm of their dimension. -/
def cellConstant (σ c Ctpl : ℝ) (N : ℕ) (Ca : ℝ) (Na : ℕ) : ℝ :=
  max 1 (max (2 * σ) (max Ca 0)) *
    CellPartition.cellPartitionConstant (Exponents.beta : ℝ) (cellInformationScale c Ctpl N Ca Na)

theorem cellConstant_pos (σ c Ctpl : ℝ) (N : ℕ) (Ca : ℝ) (Na : ℕ) :
    0 < cellConstant σ c Ctpl N Ca Na :=
  mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (CellPartition.cellPartitionConstant_pos _ _)

open Classical in
/-- **The information of a cell for one state.** Let the unit vector `Ω`, on the sites of a finite
region of the plane with arbitrary finite-dimensional spaces, have site entropies at most `σ`, and
let it satisfy the collar bound and the amplification bound for the set of all sites. Let `G` be the
sites in a cell of side `s ≥ 1` of a square grid, `B` those in a set of other cells, and `E` other
sites at a distance of at least `c s` from the cell. Then the information of `G` and `E` given `B`
is at most `C₁ (1 + log s)^K`. The constants depend on `σ`, `c` and the constants of the two bounds,
and not on the dimensions of the spaces. -/
theorem cell_information_le {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : ∀ x, regionEntropy Ω {x} ≤ σ) {D₀ Ctpl C Ca : ℝ} {N Na : ℕ} (hD₀ : 1 ≤ D₀)
    (hCtpl : 24 ≤ Ctpl) (hcol : CollarBound Ω Finset.univ D₀ Ctpl C N)
    (hamp : Amplification Ω Finset.univ C Ca Na) {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : 1 ≤ s)
    (o : ℝ × ℝ) (m₀ : ℤ × ℤ) (A : Set (ℤ × ℤ)) (hm₀ : m₀ ∉ A) :
    let G : Finset ↥Λ := Finset.univ.filter (fun x ↦ x.val ∈ CellPartition.cellSample o s m₀)
    let B : Finset ↥Λ := Finset.univ.filter
      (fun x ↦ CellPartition.cellIndex o s (integerPoint x.val) ∈ A)
    ∀ E : Finset ↥Λ, E ⊆ (G ∪ B)ᶜ →
      (∀ x ∈ closure (CellPartition.box (CellPartition.cellCorner o s m₀) s),
        ∀ y ∈ E, c * s ≤ dist x (integerPoint y.val)) →
      conditionalMutualInformation X Ω G E B ≤ cellConstant σ c Ctpl N Ca Na *
          (1 + Real.log s) ^ cellInformationExponent c Ctpl N Ca Na := by
  have hβ : (Exponents.beta : ℝ) < 1 := beta_lt_one
  unfold cellConstant cellInformationExponent cellInformationScale
  set β : ℝ := (Exponents.beta : ℝ)
  set C₂ := max Ca 0
  set u₀ := coarseInformationThreshold Ctpl (66 * 66) 1 N Ca Na
  set u₁ := cellPowerThreshold (2 / c) β 1
  have hsmall : ∀ u, u₁ ≤ u → 2 / c * u ^ β ≤ u ^ (1 : ℝ) := fun _ hu ↦
    const_mul_rpow_le_rpow_of_cellPowerThreshold_le (div_pos two_pos hc) hβ hu
  have hustar : max u₀ u₁ ≤ CellPartition.cellStopScale β (max u₀ u₁) :=
    CellPartition.le_cellStopScale β _
  have hpart := CellPartition.cell_twoFamily_partition hβ (max u₀ u₁)
  set ustar := CellPartition.cellStopScale β (max u₀ u₁)
  set Cp := CellPartition.cellPartitionConstant β (max u₀ u₁)
  set K := CellPartition.cellPartitionExponent β (max u₀ u₁)
  intro G B E hE hclear
  obtain ⟨P, scale, hscale, hrect, hdiam, houtside, hearlier, hcount⟩ :=
    hpart s hs o m₀ (fun i ↦ if i ∈ A then 0 else 1)
  let Q : OrderedTwoFamilyPartition G := P.comap (fun x : ↥Λ ↦ x.val)
  have hbox (i : Fin P.pieceCount) : IsBoxUnion (66 * 66) (P.piece i) := by
    rcases hrect i with ⟨n, hn, R, hR, hT⟩
    choose a₁ b₁ a₂ b₂ hR using hR
    exact ⟨n, hn, fun j ↦ (a₁ j, a₂ j), fun j ↦ (b₁ j, b₂ j),
      hT.trans (congrArg (fun F : Fin n → Finset (ℤ × ℤ) ↦ Finset.univ.biUnion F)
        (funext fun j ↦ (hR j).trans (Finset.Icc_product_Icc _ _ _ _)))⟩
  have hdist (x y : ℤ × ℤ) : ((supDist x y : ℤ) : ℝ) =
      dist (integerPoint x) (integerPoint y) := by
    simp only [natCast_supDist, integerPoint, Prod.dist_eq, Real.dist_eq,
      Int.cast_max, Int.cast_abs, Int.cast_sub]
  have hGB : Disjoint G B := Finset.disjoint_left.mpr fun x hxG hxB ↦
    hm₀ (((CellPartition.mem_cellSample (lt_of_lt_of_le zero_lt_one hs)).mp
      (Finset.mem_filter.mp hxG).2) ▸ (Finset.mem_filter.mp hxB).2)
  have hdisj : Disjoint G E ∧ Disjoint B E :=
    ⟨Finset.disjoint_left.mpr fun x hxG hxE ↦
      Finset.mem_compl.mp (hE hxE) (Finset.mem_union_left _ hxG),
     Finset.disjoint_left.mpr fun x hxB hxE ↦
      Finset.mem_compl.mp (hE hxE) (Finset.mem_union_right _ hxB)⟩
  have hpiece (i : Fin P.pieceCount) : ∀ y ∈ Q.piece i, y.val ∈ P.piece i := fun y hy ↦ by
    simpa [Q, OrderedTwoFamilyPartition.comap] using hy
  have htile (i : Fin P.pieceCount) (F : Finset ↥Λ)
      (hF : ∀ x ∈ P.piece i, ∀ y ∈ F,
        scale i ^ β < dist (integerPoint x) (integerPoint y.val)) :
      regionMutualInformation Ω (Q.piece i) F ≤ C₂ :=
    coarse_information_le hΩ hD₀ hCtpl hcol hamp (66 * 66) 1 (u := scale i)
      ((le_max_left _ _).trans (hustar.trans (hscale i).1)) (hbox i)
      (fun x hx y hy ↦ by simpa only [hdist, one_mul] using hdiam i x hx y hy) (hpiece i)
      (fun x hx y hy ↦ by simpa only [hdist] using hF x hx y hy)
  have hclosure (i : Fin P.pieceCount) (x : ℤ × ℤ) (hx : x ∈ P.piece i) :
      integerPoint x ∈ closure (CellPartition.box (CellPartition.cellCorner o s m₀) s) :=
    subset_closure (CellPartition.mem_latticeBox.mp ((Finset.ext_iff.mp P.cover x).mpr
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))))
  have hfar (i : Fin P.pieceCount) : scale i ^ β < c * s := by
    have hh : 2 * scale i ^ β / c ≤ scale i := by
      simpa only [Real.rpow_one, div_mul_eq_mul_div] using
        hsmall (scale i) ((le_max_right _ _).trans (hustar.trans (hscale i).1))
    nlinarith only [(div_le_iff₀ hc).mp hh,
      mul_le_mul_of_nonneg_left (hscale i).2 hc.le,
      mul_pos hc (lt_of_lt_of_le zero_lt_one hs)]
  have h₀ (i : Fin P.pieceCount) (hi : P.family i = 0) :
      regionMutualInformation Ω (Q.piece i) (E ∪ B ∪ Q.earlierSameFamily i) ≤ C₂ := by
    apply htile i
    intro x hx y hy
    simp only [Finset.mem_union] at hy
    rcases hy with (hy | hy) | hy
    · exact (hfar i).trans_le (hclear _ (hclosure i x hx) y hy)
    · exact houtside i x hx y.val
        (fun heq ↦ hm₀ (heq ▸ (Finset.mem_filter.mp hy).2))
        ((ite_eq_left (Finset.mem_filter.mp hy).2).trans hi.symm)
    · exact hearlier i x hx y.val (by
        simpa only [Q, OrderedTwoFamilyPartition.earlierSameFamily_comap,
          Finset.mem_filter, Finset.mem_univ, true_and] using hy)
  have h₁ (i : Fin P.pieceCount) (hi : P.family i = 1) :
      regionMutualInformation Ω (Q.piece i) ((G ∪ B)ᶜ ∪ Q.earlierSameFamily i) ≤ C₂ := by
    refine htile i _ (fun x hx y hy ↦ ?_)
    rcases Finset.mem_union.mp hy with hy | hy
    · simp only [Finset.mem_compl, Finset.mem_union, not_or] at hy
      exact houtside i x hx y.val
        (fun heq ↦ hy.1 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (CellPartition.mem_cellSample
            (lt_of_lt_of_le zero_lt_one hs)).mpr heq⟩))
        ((ite_eq_right (fun hA ↦ hy.2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩))).trans hi.symm)
    · exact hearlier i x hx y.val (by
        simpa only [Q, OrderedTwoFamilyPartition.earlierSameFamily_comap,
          Finset.mem_filter, Finset.mem_univ, true_and] using hy)
  have hinfo := Q.conditionalMutualInformation_le_sum X Ω hΩ B E hGB hdisj.1 hdisj.2
    (fun _ ↦ C₂) h₀ h₁
  have hresS := regionEntropy_le_card_mul hΩ hσ Q.residual
  have hres : (Q.residual.card : ℝ) ≤ P.residual.card :=
    Nat.cast_le.mpr (P.card_residual_comap_le (fun x : ↥Λ ↦ x.val) Subtype.val_injective)
  let M := max 1 (max (2 * σ) C₂)
  have hMσ : 2 * σ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMC : C₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hcost : conditionalMutualInformation X Ω G E B ≤
      M * ((P.pieceCount : ℝ) + P.residual.card) := by
    have h3 : ∑ _i : Fin Q.pieceCount, C₂ = (P.pieceCount : ℝ) * C₂ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    rw [h3] at hinfo
    nlinarith only [hinfo, hresS, mul_le_mul_of_nonneg_right hres hσ0,
      mul_le_mul_of_nonneg_right hMσ (Nat.cast_nonneg P.residual.card),
      mul_le_mul_of_nonneg_left hMC (Nat.cast_nonneg P.pieceCount)]
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  exact hcost.trans ((mul_le_mul_of_nonneg_left hcount hM).trans (le_of_eq (mul_assoc _ _ _).symm))

/-- **The information of a cell for a family of states on squares**, in the form in which TNLean's
bound of the angular information uses it. Every state of the family, placed on the integer square,
has site entropies at most `σ` and satisfies the two bounds with common constants. -/
theorem squareCellInformationBound {q : ℕ}
    {G : ∀ L : ℕ, EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) → Prop}
    {σ : ℝ} (hσ0 : 0 ≤ σ) {D₀ Ctpl C Ca : ℝ} {N Na : ℕ} (hD₀ : 1 ≤ D₀) (hCtpl : 24 ≤ Ctpl)
    (h : ∀ L Ω, G L Ω → ‖rectangleAreaLawState Ω‖ = 1 ∧
      (∀ x, regionEntropy (rectangleAreaLawState Ω) {x} ≤ σ) ∧
      CollarBound (X := fun _ ↦ Fin q) (rectangleAreaLawState Ω) Finset.univ D₀ Ctpl C N ∧
      Amplification (X := fun _ ↦ Fin q) (rectangleAreaLawState Ω) Finset.univ C Ca Na)
    {c : ℝ} (hc : 0 < c) :
    SquareCellInformationBound q G c (cellConstant σ c Ctpl N Ca Na)
      (cellInformationExponent c Ctpl N Ca Na) := by
  intro s hs o m₀ A hm₀ L Ω hΩ
  obtain ⟨h1, h2, h3, h4⟩ := h L Ω hΩ
  exact cell_conditionalMutualInformation_le_square_of_rectangle Ω o m₀ A
    (cell_information_le h1 hσ0 h2 hD₀ hCtpl h3 h4 hc hs (o - (1, 1)) m₀ A hm₀)

end AreaLawInterface

end LGT
