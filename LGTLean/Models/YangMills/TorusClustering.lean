/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteVolume
import LGTLean.Models.YangMills.LatticeCommutator
import LGTLean.Net.StatesProjection

/-!
# Overlaps of local excitations on the torus

The connected two-point function is the overlap of two local excitations after
subtracting the vacuum component of either one. The distance between the supports
can be replaced by that between their centres, at the cost of a prefactor depending on
the radii. The resulting bound is uniform in the period and summable over the relative
coordinate. We use the strong-coupling threshold for `ρ = 1/2` throughout this file.
-/

open ManyBody MeasureTheory
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Subtract the vacuum component from an excitation. -/
def centeredVector (Ω x : H) : H := x - ⟪Ω, x⟫_ℂ • Ω

theorem inner_centeredVector {Ω : H} (hΩ : ‖Ω‖ = 1) (x y : H) :
    ⟪centeredVector Ω x, centeredVector Ω y⟫_ℂ = ⟪centeredVector Ω x, y⟫_ℂ := by
  have he : ⟪centeredVector Ω x, Ω⟫_ℂ = 0 := by
    rw [inner_eq_zero_symm, centeredVector, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hΩ]
    simp
  change ⟪centeredVector Ω x, y - ⟪Ω, y⟫_ℂ • Ω⟫_ℂ = _
  rw [inner_sub_right, inner_smul_right, he, mul_zero, sub_zero]

variable {L d : ℕ} {𝔼 : Type*} {η : (Fin d → ZMod L) × Fin d ↪ 𝔼}
  {A B : Finset 𝔼} {x y : Fin d → ZMod L} {r s : ℕ}

/-- All starting vertices of the specified links of the torus lie within `r` of `x`. -/
def TorusSupport (η : (Fin d → ZMod L) × Fin d ↪ 𝔼) (x : Fin d → ZMod L)
    (r : ℕ) (A : Finset 𝔼) : Prop :=
  ∀ t ∈ A, ∃ e, η e = t ∧ ∀ j, (e.1 j - x j).valMinAbs.natAbs ≤ r

/-- A plaquette is supported within one lattice spacing of its base point. -/
theorem torusSupport_plaquette [NeZero L] (η : (Fin d → ZMod L) × Fin d ↪ 𝔼)
    (p : (Fin d → ZMod L) × {ij : Fin d × Fin d // ij.1 < ij.2}) :
    TorusSupport η p.1 1 ((hypercubicSquares L d p).2.links.map η) := by
  intro t ht
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 ht
  refine ⟨e, rfl, fun j ↦ ?_⟩
  let t := (p.1, p.2.val.1)
  have ht : t ∈ (hypercubicSquares L d p).2.links := by
    rw [hypercubicSquares, links_hypercubicPlaquette]
    exact Finset.mem_insert_self _ _
  have h := torusLinkDist_le_add_one p he ht t
  rw [torusLinkDist_self, zero_add] at h
  exact (Finset.le_sup (f := fun j ↦ (e.1 j - p.1 j).valMinAbs.natAbs)
    (Finset.mem_univ j)).trans h

private theorem distance_three (x y u v : ZMod L) :
    (x - y).valMinAbs.natAbs ≤
      (u - v).valMinAbs.natAbs + ((u - x).valMinAbs.natAbs + (v - y).valMinAbs.natAbs) := by
  have h : x - y = (u - v) + (-(u - x) + (v - y)) := by abel
  conv_lhs => rw [h]
  refine (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans ?_)
  refine Nat.add_le_add_left ((ZMod.natAbs_valMinAbs_add_le _ _).trans
    ((Int.natAbs_add_le _ _).trans ?_)) _
  rw [ZMod.natAbs_valMinAbs_neg]

/-- The constant in the bound by an exponential of the centre distance. -/
def torusClusterBound (n m r s : ℕ) (X Y : ℝ) : ℝ :=
  6 * ((√2 ^ n * X) * (√2 ^ m * Y) * Real.exp (((n : ℝ) + m) / 4)) *
    Real.exp (((r : ℝ) + s) / 2)

theorem torusClusterBound_nonneg (n m r s : ℕ) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ torusClusterBound n m r s X Y := by
  unfold torusClusterBound
  positivity

private theorem half_pow_le (x y : Fin d → ZMod L) (r s : ℕ) :
    (1 / 2 : ℝ) ^ ((Finset.univ.sup fun j ↦ (x j - y j).valMinAbs.natAbs) - (r + s)) ≤
      Real.exp (((r : ℝ) + s) / 2) * Real.exp (-(1 / 2 * ‖fun j ↦ (x j - y j).valMinAbs‖)) := by
  let n := Finset.univ.sup fun j ↦ (x j - y j).valMinAbs.natAbs
  have h₁ : ‖fun j ↦ (x j - y j).valMinAbs‖ ≤ (n : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun j ↦ ?_
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun j ↦ (x j - y j).valMinAbs.natAbs) (Finset.mem_univ j)
  have h₂ : (n : ℝ) ≤ (↑(n - (r + s)) : ℝ) + (r + s) := by
    exact_mod_cast (show n ≤ n - (r + s) + (r + s) by omega)
  have h₃ : 1 / 2 ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2))]
  refine (pow_le_pow_left₀ (by norm_num) h₃ _).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  change (↑(n - (r + s)) : ℝ) * _ ≤ _
  linarith

private theorem inner_centered_latticeOperator {V E κ : Type*} (o : κ) {η : E ↪ 𝔼}
    (Ω : ℓ²((V → Unit) × (E → κ), ℂ)) (hA : ∀ t ∈ A, t ∈ Set.range η)
    (hB : ∀ t ∈ B, t ∈ Set.range η)
    {X Y : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region A) (hY : Y ∈ (configNet 𝔼 κ).region B) :
    ⟪centeredVector Ω (latticeOperator o V η X Ω), latticeOperator o V η Y Ω⟫_ℂ =
      vacuumState o η Ω (star X * Y) - vacuumState o η Ω (star X) * vacuumState o η Ω Y := by
  rw [centeredVector, inner_sub_left, inner_smul_left, inner_conj_symm,
    ← (embedL2 (placeLinks o V η)).inner_map_map (latticeOperator o V η X Ω),
    ← (embedL2 (placeLinks o V η)).inner_map_map (latticeOperator o V η X Ω),
    embedL2_latticeOperator hA hX, embedL2_latticeOperator hB hY, inner_latticeOperator]
  simp only [vacuumState, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c a : ℝ} {β : ℂ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

include hb in
/-- **A summable bound on the overlap of centered excitations**, in the coordinates
of the torus centred at the second excitation. It suffices to centre the first vector. -/
theorem IsLinkBasis.norm_inner_centered_le [NeZero L] [Fact (1 < L)]
    (hs : IsUniformStrongCoupling (Fintype.card n) d c a β (1 / 2))
    {E₀ : ℝ} {Ω : ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d))
      (pureHamiltonian T (hypercubicTorus L d) (fun _ ↦ a) (hypercubicSquares L d) fun _ ↦ β)
      E₀ Ω) (hA : TorusSupport η x r A) (hB : TorusSupport η y s B)
    {X Y : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hX : X ∈ (configNet 𝔼 κ).region A)
    (hY : Y ∈ (configNet 𝔼 κ).region B) {X₀ Y₀ : ℝ} (hx : ‖X‖ ≤ X₀) (hy : ‖Y‖ ≤ Y₀) :
    ‖⟪centeredVector Ω (latticeOperator o _ η X Ω), latticeOperator o _ η Y Ω⟫_ℂ‖ ≤
      torusClusterBound A.card B.card r s X₀ Y₀ *
        Real.exp (-(1 / 2 * ‖fun j ↦ (x j - y j).valMinAbs‖)) := by
  classical
  let φ := Function.extend η Prod.fst (fun _ ↦ 0)
  let δ := fun t t' ↦ Finset.univ.sup fun j ↦ (φ t j - φ t' j).valMinAbs.natAbs
  have hφ : ∀ e, φ (η e) = e.1 := fun e ↦ η.injective.extend_apply _ _ e
  have hδ : ∀ p, ∀ e ∈ (hypercubicSquares L d p).2.links,
      ∀ e' ∈ (hypercubicSquares L d p).2.links,
        ∀ t, δ (η e) t ≤ δ (η e') t + 1 := by
    intro p e he e' he' t
    simp only [δ, hφ]
    exact torusLinkDist_le_add_one p he he' (φ t, e.2)
  let N := (Finset.univ.sup fun j ↦ (x j - y j).valMinAbs.natAbs) - (r + s)
  have hN : ∀ t ∈ B, ∀ t' ∈ A, N ≤ δ t t' := by
    intro t ht t' ht'
    obtain ⟨v, rfl, hv⟩ := hB t ht
    obtain ⟨u, rfl, hu⟩ := hA t' ht'
    refine Nat.sub_le_iff_le_add.2 (Finset.sup_le fun j _ ↦ ?_)
    have h := distance_three (y j) (x j) (v.1 j) (u.1 j)
    rw [← neg_sub (x j) (y j), ZMod.natAbs_valMinAbs_neg] at h
    simp only [δ, hφ]
    exact h.trans (Nat.add_le_add (Finset.le_sup
      (f := fun j ↦ (v.1 j - u.1 j).valMinAbs.natAbs) (Finset.mem_univ j))
      (by rw [add_comm r s]; exact Nat.add_le_add (hv j) (hu j)))
  rw [inner_centered_latticeOperator o Ω
    (fun t ht ↦ (hA t ht).imp fun _ h ↦ h.1) (fun t ht ↦ (hB t ht).imp fun _ h ↦ h.1) hX hY]
  refine (hb.norm_vacuumState_mul_sub_le_of_dist hs length_hypercubicSquares_le
    card_filter_mem_links_hypercubicSquares_le hΩ δ (fun t ↦ by simp [δ]) hδ hN
      (star_mem_configNet_region hX) hY).trans ?_
  have hx' := (norm_nonneg _).trans hx
  have hy' := (norm_nonneg _).trans hy
  unfold torusClusterBound
  rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map,
    mul_assoc (6 * _ : ℝ) (Real.exp _)]
  refine mul_le_mul ?_ (half_pow_le x y r s) (by positivity) (by positivity)
  gcongr

end LGT.YangMills

end
