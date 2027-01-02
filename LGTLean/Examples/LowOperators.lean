/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonBand
import LGTLean.Examples.QuarkHopFrame
import LGTLean.Reduction.ProductVacuum.FermionNetOrder

/-!
# The local operators of bounded energy in the strong-coupling expansion

The local operators between states of bounded energy near the origin
(`LGT.YangMills.MatterSites.IsLowOperator`) satisfy the hypotheses of the theorem on the states that
local operators create (`LGT.PatternGap.HasCreatedStates`), uniformly in the torus:

* `LGT.YangMills.MatterSites.IsLowOperator.mem_quarkHoleSpace`: they are in the spaces of the local
  operators of the expansion;
* `LGT.YangMills.MatterSites.exists_finset_quarkHoleEnergy`: the energies of the sites have finitely
  many values below a bound, which do not depend on the torus, so
  `LGT.YangMills.MatterSites.exists_hasEnergyColumn` holds;
* `LGT.YangMills.MatterSites.dist_lt_of_mem_originSites`: the cubes around the origin are connected.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

section General

variable {d L : ℕ} [NeZero L] {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {e : κ → ℝ}
  {M J : ℝ} {r : (Fin d → ZMod L) ↪ ℕ} {hL : 2 ∣ L} {c : ZMod 2} {q : ℕ} {M' m₀ : ℝ}
  {T : ConfigL2 (TorusSite L d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite L d) (κ × Finset n)}

/-- **The cubes around the origin are connected sets of sites.** -/
theorem originSites_mem_siteClass :
    originSites L d q ∈ siteClass (hypercubicTorus L d) (hypercubicNeighbours L d) := by
  classical
  change IsConnectedIn _ ((originSites L d q).image _)
  refine isConnectedIn_of_cubeNorm_le (q := q) fun v ↦ ?_
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_originSites] at ha
    rcases a with l | w <;> exact ha
  · exact fun hv ↦ ⟨.inr v, mem_originSites.2 hv, rfl⟩

omit [NeZero L] in
/-- Their number of sites is bounded uniformly in the torus. -/
theorem card_originSites_le : (originSites L d q).card ≤ (originSites 0 d q).card := by
  refine Finset.card_le_card_of_injOn (liftSite d L) (fun a ha ↦ ?_) (liftSite d L).injective.injOn
  have ha' := mem_originSites.1 ha
  refine mem_originSites.2 ?_
  rcases a with l | v
  · exact (cubeNorm_cubeLift l.1).trans_le ha'
  · exact (cubeNorm_cubeLift v).trans_le ha'

/-- The links of a cube are close to the origin. -/
theorem dist_lt_of_mem_originSites {l : (Fin d → ZMod L) × Fin d}
    (hl : (.inl l : TorusSite L d) ∈ originSites L d q) :
    (hypercubicNeighbours L d).dist 0 l.1 < (originSites 0 d q).card := by
  have h0 : (.inr 0 : TorusSite L d) ∈ originSites L d q :=
    mem_originSites.2 (by simp [siteBase, cubeNorm])
  have h1 := dist_lt_coverSize (Λ := siteLattice (hypercubicTorus L d))
    (Γ := hypercubicNeighbours L d) (e := .inr 0) (e' := .inl l)
    (by rw [Fintype.card_sum]; exact Nat.le_add_left _ _) h0 hl
  exact h1.trans_le ((coverSize_le originSites_mem_siteClass subset_rfl).trans card_originSites_le)

/-- **They are local operators of the expansion.** -/
theorem IsLowOperator.mem_quarkHoleSpace (hT : IsLowOperator b r o e hL c M J q M' m₀ T)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹)) {u : Bool → (Fin d → ZMod L) × Fin d →
      κ → ℝ} {Ji M₁ : ℝ} {s : (Fin d → ZMod L) → Bool} :
    T ∈ quarkHoleSpace b (hypercubicTorus L d) o u Ji M₁ s (hypercubicNeighbours L d) r
      (originSites L d q) := by
  classical
  let _ := rankOrder r
  refine (MatterSites.mem_quarkHoleSpace r originSites_mem_siteClass).2
    ((mem_freeSpace r).2 ⟨?_, ?_⟩)
  · have h1 := hT.region
    rw [stringRegion_eq_fermionRegion] at h1
    refine fermionRegion_le_of_swap (isOddOrder_vertexStrings (mem_rankStrings_iff_notMem r) _ _)
      (fun a a' ↦ ?_) _ h1
    rcases a with l | v <;> rcases a' with l' | v'
    · simp [vertexRel, inString, vertexStrings]
    · simp [vertexRel, inString, vertexStrings]
    · simp [vertexRel, inString, vertexStrings]
    · simp only [inString, vertexStrings, Sum.elim_inr, Finset.mem_map, mem_rankStrings,
        Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right]
      exact Iff.rfl
  · rintro U ((rfl | ⟨g, rfl⟩ | ⟨a, rfl⟩) | ⟨ζ, hζ, rfl⟩)
    · exact Commute.one_left _
    · exact hT.gauge g
    · refine ext_ketL2_apply fun x z ↦ ?_
      change idleOp b o a (T (ketL2 z)) x = T (idleOp b o a (ketL2 z)) x
      obtain ⟨h2, h3⟩ := isAdjoint_idleSign (b := b) (bm := FermionFock.basis n)
        (V := Fin d → ZMod L) (E := (Fin d → ZMod L) × Fin d) o ∅ a
      rw [idleOp_ketL2, map_smul, idleOp, extendL2_apply_of_eigen
        (isL2Bounded_of_mem_isometrySubmonoid (h2.mem_isometrySubmonoid h3)) (idleSign_basis o ∅ a)]
      change _ = _ * T (ketL2 z) x
      by_cases h0 : T (ketL2 z) x = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [(hT.label x z h0).2 a]
    · refine ext_ketL2_apply fun x z ↦ ?_
      change numberPhase b _ ζ (T (ketL2 z)) x = T (numberPhase b _ ζ (ketL2 z)) x
      have h2 : numberPhase b (hypercubicTorus L d) ζ (ketL2 z) =
          ((ζ : ℂ) ^ fermionCount z) • (ketL2 z : ConfigL2 (TorusSite L d) (κ × Finset n)) :=
        lp.ext (funext fun k ↦ by
          rw [numberPhase_apply hl hζ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
          split_ifs with hk
          · rw [hk]
          · rw [mul_zero, mul_zero])
      rw [h2, map_smul, numberPhase_apply hl hζ]
      change _ = _ * T (ketL2 z) x
      by_cases h0 : T (ketL2 z) x = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [show fermionCount x = fermionCount z from (hT.label x z h0).1]

/-! ### The energies of the sites -/

/-- **Finitely many energies.** The energies of the sites of a cube around the origin have, in the
configurations of bounded energy, values in a finite set that does not depend on the torus. -/
theorem exists_finset_quarkHoleEnergy {ev u₀ : κ → ℝ} {a : ℝ} (ha : 0 < a) (hev : ∀ k, 0 ≤ ev k)
    (hfin : ∀ x, {k | ev k ≤ x}.Finite) (hM : 0 ≤ M) (hJ : 0 ≤ J) (M' : ℝ) :
    ∃ W : Finset ℝ, ∀ {L : ℕ} [NeZero L] (hL : 2 ∣ L) (c : ZMod 2) (q : ℕ)
      (x : TorusSite L d → κ × Finset n),
      nearEnergy o (fun k ↦ a * ev k) c M J L d hL q x ≤ M' → ∀ i,
        quarkHoleSupport i ⊆ originSites L d q → quarkHoleEnergy o
          (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (staggering hL c) M J i x ∈ W := by
  classical
  refine ⟨((hfin (M' / a)).toFinset.image fun k ↦ a * u₀ k) ∪
    ((hfin (M' / a)).toFinset.image fun k ↦ a * (ev k - u₀ k)) ∪
    ((Finset.range (Fintype.card n + 1)).image fun i : ℕ ↦ M * (Fintype.card n - (i : ℝ))) ∪
    ((Finset.range (Fintype.card n + 1)).image fun i : ℕ ↦ M * (i : ℝ)) ∪ {0, J},
    fun {L} _ hL c q x hx i hi ↦ ?_⟩
  have hpos : ∀ a', 0 ≤ siteEnergies o (fun k ↦ a * ev k) (staggering hL c) M J a' (x a') :=
    fun a' ↦ siteEnergies_nonneg (fun k ↦ mul_nonneg ha.le (hev k)) hM hJ a' _
  have hcard : ∀ S : Finset n, S.card ∈ Finset.range (Fintype.card n + 1) := fun S ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ S))
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  rcases i with (⟨l, g⟩ | v | a') | v
  · have h1 : (.inl l : TorusSite L d) ∈ originSites L d q := hi (Finset.mem_singleton_self _)
    have h2 := (Finset.single_le_sum (fun a' _ ↦ hpos a') h1).trans hx
    have h3 : a * ev (x (.inl l)).1 ≤ M' := by
      refine le_trans ?_ h2
      unfold siteEnergies
      simp only [Sum.elim_inl]
      split_ifs <;> linarith
    have h4 : (x (.inl l)).1 ∈ (hfin (M' / a)).toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, le_div_iff₀ ha, mul_comm]
      exact h3
    cases g
    · exact .inl (.inl (.inl (.inr ⟨_, h4, rfl⟩)))
    · exact .inl (.inl (.inl (.inl ⟨_, h4, rfl⟩)))
  · by_cases hs : staggering hL c v = true
    · exact .inl (.inl (.inr ⟨_, hcard (x (.inr v)).2, (ite_eq_left hs).symm⟩))
    · exact .inr (.inl (ite_eq_right hs))
  · change _ ∨ (if idleValue o ∅ a' x = 1 then 0 else J) = 0 ∨
      (if idleValue o ∅ a' x = 1 then 0 else J) = J
    split_ifs
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · by_cases hs : staggering hL c v = true
    · exact .inr (.inl (ite_eq_left hs))
    · exact .inl (.inr ⟨_, hcard (x (.inr v)).2, (ite_eq_right hs).symm⟩)

/-- **The column bound of the local operators of bounded energy**, uniformly in the torus. -/
theorem exists_hasEnergyColumn {ev u₀ : κ → ℝ} {a : ℝ} (ha : 0 < a) (hev : ∀ k, 0 ≤ ev k)
    (hfin : ∀ x, {k | ev k ≤ x}.Finite) (hM : 0 ≤ M) (hJ : 0 < J) (q : ℕ) (M' m₀ : ℝ)
    (hm₀ : 0 ≤ m₀) : ∃ v : ℝ, 0 ≤ v ∧ ∀ {L : ℕ} [NeZero L] {hL : 2 ∣ L} {c : ZMod 2}
      {r : (Fin d → ZMod L) ↪ ℕ}
      {T : ConfigL2 (TorusSite L d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite L d) (κ × Finset n)},
      IsLowOperator b r o (fun k ↦ a * ev k) hL c M J q M' m₀ T →
        HasEnergyColumn (quarkHoleEnergy o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀)
          (staggering hL c) M J) quarkHoleSupport J (originSites L d q) T (v / J) := by
  classical
  obtain ⟨W, hW⟩ := exists_finset_quarkHoleEnergy (d := d) (n := n) (o := o) (u₀ := u₀) ha hev hfin
    hM hJ.le M'
  set Y := (originSites 0 d q).card with hY
  refine ⟨((W.card + 1 : ℕ) : ℝ) ^ (5 * Y) * m₀, by positivity, fun {L} _ {hL c r T} hT ↦ ?_⟩
  refine hasEnergyColumn_of_const hJ (by positivity) (hasColumn_energyLabel_of_reach hT.norm_le
    (Nat.le_add_left 1 _) ((card_quarkHoleSupport_subset_le _).trans
      (Nat.mul_le_mul_left 5 card_originSites_le)) fun l ↦ ⟨fun _ ↦ W, fun _ ↦ Nat.le_succ _,
        fun x y _ hxy i hi ↦ hW hL c q x (hT.low x y hxy).1 i hi⟩)

end General

end MatterSites

end YangMills

end LGT

end
