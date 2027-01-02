/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupLattice.TwoStates
import LGTLean.Models.PureGauge.TwoFieldClustering
import LGTLean.Net.PlacedMatrices

/-!
# Exponential clustering on the infinite lattice away from the transition

The theory in two fields of a finite group on the links of `ℤ^d`, `d ≥ 2`
(`LGT.GroupLattice.latticeDynamics`).

* `LGT.GroupLattice.exists_clustering_limit`: **let `ω` be a limit of ground states of tori with a
  gap of at least `g > 0`, the same for all of them. Then for operators `B` and `X` on finite sets
  of links at the distance `2 r`, `|ω(B X) - ω(B) ω(X)| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{- κ r}`, `|Z|` the
  number of the links of `X`.** `C` and `κ > 0` depend on `d`, on `g` and on a bound for `b` and `J`
  only.
* `LGT.Hypercubic.IsTransition.exists_clustering_state`: **so for every field `h ≥ 0` other than
  that of the transition there is a translation invariant ground state of `ℤ^d` with exponentially
  decaying correlations**, with the same constants for all these fields.

*Proof.* `ManyBody.exists_clustering_onsite` on the tori. The distance from the support of `B` is
cut off at a large number, so that it changes by at most two in every term, also at the boundary of
the torus that is cut open.

**What is not proved.** That there is only one such state for given `h`.
-/

open Finset Filter Topology Function ManyBody
open scoped InnerProductSpace lp Matrix.Norms.L2Operator

noncomputable section

namespace LGT.GroupLattice

open GroupElement StrongFields
open Z2 (isNearShift_addRight isNearShift_torusShift torusShift)

variable {d : ℕ}

/-! ### The distance from a set of links -/

/-- The distance of a vertex from the links in `Y`, at most `R`. -/
def capDist (R : ℕ) (Y : Finset ((Fin d → ℤ) × Fin d)) (x : Fin d → ℤ) : ℕ :=
  Y.fold min R fun y ↦ size (x - y.1)

variable {R : ℕ} {Y : Finset ((Fin d → ℤ) × Fin d)} {x x' : Fin d → ℤ}

theorem le_capDist {r : ℕ} : r ≤ capDist R Y x ↔ r ≤ R ∧ ∀ y ∈ Y, r ≤ size (x - y.1) :=
  Finset.le_fold_min r

theorem capDist_le : capDist R Y x ≤ R := (le_capDist.1 le_rfl).1

theorem capDist_le_size {y : (Fin d → ℤ) × Fin d} (hy : y ∈ Y) : capDist R Y x ≤ size (x - y.1) :=
  (le_capDist.1 le_rfl).2 y hy

theorem capDist_le_add_one (h : ∀ y ∈ Y, size (x - y.1) ≤ size (x' - y.1) + 1) :
    capDist R Y x ≤ capDist R Y x' + 1 := by
  rcases Nat.eq_zero_or_pos (capDist R Y x) with h0 | h0
  · omega
  have h1 : capDist R Y x - 1 ≤ capDist R Y x' := le_capDist.2
    ⟨(Nat.sub_le _ _).trans capDist_le, fun y hy ↦ by
      have h2 := capDist_le_size (R := R) (x := x) hy
      have h3 := h y hy
      omega⟩
  omega

theorem size_le_add (x y : Fin d → ℤ) : size x ≤ size (x - y) + size y := by
  unfold size
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Pi.sub_apply]
  omega

/-- **One step on the torus** changes the distance by at most one. -/
theorem capDist_step {L : ℕ} [NeZero L] (hL : 2 * ((Y.sup fun y ↦ size y.1) + R) + 4 < L)
    (x : Fin d → ZMod L) (i : Fin d) :
    capDist R Y (placeVertex d L (x + Pi.single i 1)) ≤ capDist R Y (placeVertex d L x) + 1 ∧
      capDist R Y (placeVertex d L x) ≤ capDist R Y (placeVertex d L (x + Pi.single i 1)) + 1 := by
  rw [← bump_placeVertex]
  set v := placeVertex d L x with hv
  have hsup : ∀ y ∈ Y, size y.1 ≤ Y.sup fun y ↦ size y.1 := fun y hy ↦
    Finset.le_sup (f := fun y : (Fin d → ℤ) × Fin d ↦ size y.1) hy
  rcases le_or_gt (size v) ((Y.sup fun y ↦ size y.1) + R + 1) with h1 | h1
  · have h2 : bump (torusShift L) i v = bump (Equiv.addRight 1) i v :=
      bump_congr (R := (Y.sup fun y ↦ size y.1) + R + 1)
        (fun x hx ↦ Z2.torusShift_eq L (by omega)) h1 i
    have h3 : ∀ y : (Fin d → ℤ) × Fin d,
        bump (Equiv.addRight 1) i v - y.1 = bump (Equiv.addRight 1) i (v - y.1) := fun y ↦ by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [bump, Pi.sub_apply, update_self, Equiv.coe_addRight]
        ring
      · simp only [bump, Pi.sub_apply, update_of_ne hj]
    have h4 := fun y : (Fin d → ℤ) × Fin d ↦ size_bump isNearShift_addRight i (v - y.1)
    rw [h2]
    exact ⟨capDist_le_add_one fun y _ ↦ by rw [h3]; exact (h4 y).1,
      capDist_le_add_one fun y _ ↦ by rw [h3]; exact (h4 y).2⟩
  · have h2 := (size_bump (isNearShift_torusShift L) i v).2
    have h3 : ∀ u : Fin d → ℤ, (Y.sup fun y ↦ size y.1) + R ≤ size u → capDist R Y u = R :=
      fun u hu ↦ le_antisymm capDist_le (le_capDist.2 ⟨le_rfl, fun y hy ↦ by
        have h4 := size_le_add u y.1
        have h5 := hsup y hy
        omega⟩)
    rw [h3 v (by omega), h3 _ (by omega)]
    omega

/-- **The level of the links of the torus** changes by at most one in every term. -/
theorem level_le {L : ℕ} [NeZero L] (hL : 2 * ((Y.sup fun y ↦ size y.1) + R) + 4 < L)
    (i : ((Fin d → ZMod L) × Plane d) ⊕ (Fin d → ZMod L)) :
    ∀ e ∈ termLinks (hypercubicTorus L d) (hypercubicSquares L d) i,
      ∀ e' ∈ termLinks (hypercubicTorus L d) (hypercubicSquares L d) i,
        capDist R Y (placeVertex d L e.1) / 2 ≤ capDist R Y (placeVertex d L e'.1) / 2 + 1 := by
  obtain ⟨v, hv⟩ : ∃ v, ∀ e ∈ termLinks (hypercubicTorus L d) (hypercubicSquares L d) i,
      capDist R Y (placeVertex d L e.1) ≤ capDist R Y (placeVertex d L v) + 1 ∧
        capDist R Y (placeVertex d L v) ≤ capDist R Y (placeVertex d L e.1) + 1 := by
    rcases i with p | v
    · refine ⟨p.1, fun e he ↦ ?_⟩
      have h1 := links_hypercubicPlaquette p.1 p.2.val.1 p.2.val.2
      change e ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links at he
      rw [h1] at he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
      · exact capDist_step hL _ _
      · exact capDist_step hL _ _
      · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
    · refine ⟨v, fun e he ↦ ?_⟩
      rcases (mem_filter.1 he).2 with h | h
      · rw [show e.1 = v from h]
        omega
      · rw [← show e.1 + Pi.single e.2 1 = v from h]
        exact (capDist_step hL e.1 e.2).symm
  intro e he e' he'
  have h1 := hv e he
  have h2 := hv e' he'
  omega

/-! ### Clustering -/

/-- **Exponential clustering** of a functional `ω` with the constant `C` and the rate `κ`: for
operators `B` and `X` on sets of links at the distance `2 r`,
`|ω(B X) - ω(B) ω(X)| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{- κ r}`, `|Z|` the number of the links of `X`. -/
def Clusters {G : Type*} (C κ : ℝ) (ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ) :
    Prop :=
  ∀ {Y Z : Finset ((Fin d → ℤ) × Fin d)} {r : ℕ}, 1 ≤ r →
    (∀ y ∈ Y, ∀ z ∈ Z, 2 * r ≤ size (z.1 - y.1)) →
    ∀ {B X : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G}, B.val ∈ (configNet _ G).region Y →
      X.val ∈ (configNet _ G).region Z →
      ‖ω (B * X) - ω B * ω X‖ ≤ C * (#Z + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ * r)

/-- **A uniform gap on the tori gives exponential clustering in the limit.** -/
theorem exists_clustering_limit (hd : 0 < d) {g v : ℝ} (hg : 0 < g) (hv : 0 < v) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] {a b J : ℝ}
      {h : ℕ → ℝ}, |b| ≤ v → |J| ≤ v → ∀ {L : ℕ → ℕ} [∀ n, NeZero (L n)], Tendsto L atTop atTop →
      ∀ {E₀ : ℕ → ℝ} {f : ∀ n, EuclideanSpace ℂ ((Fin d → ZMod (L n)) × Fin d → G)},
      (∀ n, ‖f n‖ = 1) → (∀ n, IsLowestTwoField (hypercubicTorus (L n) d)
        (hypercubicSquares (L n) d) a b J (h n) (E₀ n) (f n)) →
      (∀ᶠ n in atTop, HasGapTwoField G (hypercubicTorus (L n) d) (hypercubicSquares (L n) d)
        a b J (h n) g) →
      ∀ {ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ},
      (∀ X, Tendsto (fun n ↦ ⟪placed (torusPlacement G hd (L n)).link fun g ↦ f n g,
        X.val (placed (torusPlacement G hd (L n)).link fun g ↦ f n g)⟫_ℂ) atTop (𝓝 (ω X))) →
      Clusters C κ ω := by
  obtain ⟨C, κ, hC, hκ, H⟩ := exists_clustering_twoField (k := 2 * d + 4) (D := 2 * d + 2) hg hv
    (by omega) (by omega)
  refine ⟨C, κ, hC, hκ, fun {G} _ _ _ {a b J h} hb hJ {L} _ hL {E₀ f} hn hf hgap {ω} hω {Y Z r} hr
    hYZ {B X} hB hX ↦ ?_⟩
  refine le_of_tendsto ((hω (B * X)).sub ((hω B).mul (hω X))).norm ?_
  filter_upwards [hgap, hL.eventually_gt_atTop (2 * ((Y.sup fun y ↦ size y.1) + 2 * r) + 4),
    hL.eventually_gt_atTop (2 * ((Y ∪ Z).sup fun y ↦ size y.1))] with n hgn hL1 hL2
  set w := (torusPlacement G hd (L n)).link with hw
  have hfact : Fact (1 < L n) := ⟨by omega⟩
  have hS : Y ∪ Z ⊆ univ.map w := fun e he ↦ mem_torusLinks hd (by
    have h1 := Finset.le_sup (f := fun y : (Fin d → ℤ) × Fin d ↦ size y.1) he
    beta_reduce at h1
    omega)
  have hB' := (configNet ((Fin d → ℤ) × Fin d) G).mono (subset_union_left (s₁ := Y) (s₂ := Z)) hB
  have hX' := (configNet ((Fin d → ℤ) × Fin d) G).mono (subset_union_right (s₁ := Y) (s₂ := Z)) hX
  have h1 := H (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) (fun p ↦ by
      rw [card_links_hypercubicSquares]
      omega) (fun v ↦ (card_filter_hypercubic_ends v).le.trans (by omega)) (fun e ↦ by
      have h2 := card_filter_mem_links_hypercubicSquares_le e
      omega) hb hJ (hf n) (hn n) (fun f' hf' ↦ hgn.le_of_isLowest hg (hf n) hf')
      (d := fun e ↦ capDist (2 * r) Y (placeVertex d (L n) e.1) / 2) (level_le hL1)
      (Y := {e | w e ∈ Y}) (Z := {e | w e ∈ Z}) (fun y hy ↦ ?_) hr (fun z hz ↦ ?_)
      (placedMatrix_mem hB) (placedMatrix_mem hX)
  · have h2 : ⟪placed w fun g ↦ f n g, (B * X).val (placed w fun g ↦ f n g)⟫_ℂ = _ :=
      inner_placed_mul hS hX' hB' (f n)
    rw [h2, inner_placed_apply hS hB', inner_placed_apply hS hX']
    refine h1.trans ?_
    have h3 : #({e | w e ∈ Z} : Finset _) ≤ #Z := by
      rw [← card_map w]
      refine card_le_card fun e he ↦ ?_
      obtain ⟨e', he', rfl⟩ := mem_map.1 he
      exact (mem_filter.1 he').2
    have h4 := norm_placedMatrix_le hS hB'
    have h5 := norm_placedMatrix_le hS hX'
    change _ ≤ C * (#Z + 1) * ‖B.val‖ * ‖X.val‖ * _
    have h6 : (#({e | w e ∈ Z} : Finset _) : ℝ) ≤ #Z := by exact_mod_cast h3
    gcongr
  · have h2 := capDist_le_size (R := 2 * r) (x := placeVertex d (L n) y.1) (mem_filter.1 hy).2
    have h3 : placeVertex d (L n) y.1 - (w y).1 = 0 := sub_self _
    rw [h3] at h2
    have h4 : size (0 : Fin d → ℤ) = 0 := by simp [size]
    omega
  · have h2 : 2 * r ≤ capDist (2 * r) Y (placeVertex d (L n) z.1) :=
      le_capDist.2 ⟨le_rfl, fun y hy ↦ hYZ y hy _ (mem_filter.1 hz).2⟩
    omega

end LGT.GroupLattice

namespace LGT.Hypercubic

open GroupElement GroupLattice

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- **Exponential clustering away from the transition.** -/
theorem IsTransition.exists_clustering_state (hd : 2 ≤ d) {e : ℝ → ℝ} {a b J ε g r c : ℝ}
    (H : IsTransition G d e a b J ε g r c) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hg : 0 < g) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ h, 0 ≤ h → h ≠ c →
      ∃ ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ,
        ManyBody.IsGroundState (latticeDynamics d G a b J h) ω ∧
        (∀ z X, ω (translate G z X) = ω X) ∧
        Clusters C κ ω := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, κ, hC, hκ, hcl⟩ := exists_clustering_limit (d := d) hd0 hg
    (by positivity : 0 < |b| + |J| + 1)
  refine ⟨C, κ, hC, hκ, fun h hh hne ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := H.hasGap h hh hne
  set L : ℕ → ℕ := fun n ↦ 2 * (n + L₀ + 1) with hL
  have hne : ∀ n, NeZero (L n) := fun n ↦ ⟨by simp only [hL]; omega⟩
  have hLt : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ by simp only [hL, id]; omega)
    tendsto_id
  have hgap : ∀ n, HasGapTwoField G (hypercubicTorus (L n) d) (hypercubicSquares (L n) d)
      a b J h g := fun n ↦ hL₀ (n + L₀ + 1) (by omega)
  choose E₀ f hn hf _ using fun n ↦ (hgap n).exists_unit
  obtain ⟨σ, ω, hσ, hω, hgs, ht⟩ := exists_limitState hd0 ha hb hJ (h := fun _ ↦ h) (fun _ ↦ hh)
    tendsto_const_nhds hLt hn hf
  refine ⟨ω, hgs, ht, fun {Y Z n} h1 h2 {B X} hB hX ↦ ?_⟩
  exact hcl (h := fun _ ↦ h) (L := fun n ↦ L (σ n)) (f := fun n ↦ f (σ n))
    (by linarith [abs_nonneg J]) (by linarith [abs_nonneg b])
    (hLt.comp hσ.tendsto_atTop) (fun n ↦ hn _) (fun n ↦ hf _) (.of_forall fun n ↦ hgap _) hω h1 h2
    hB hX

end LGT.Hypercubic

end
