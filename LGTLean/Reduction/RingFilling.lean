/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ChargeIndex
import LGTLean.Reduction.ConfigClusteringOn
import LGTLean.Gauge.Lattices.TorusDistance

/-!
# The charge of one step of a ring in a gapped state

Let `H = ∑_e u_e(x_e) + ∑_k h_k` be a Hamiltonian on a ring of length `L` with a cross section of
any size: the sites have a coordinate in `ℤ/L`, and every term acts within two neighbouring
coordinates.
The energies `u_e` may be unbounded. Let `H` conserve a charge, a sum of bounded functions of the
sites, and be invariant under the translation by one step. Let `H` have a unique ground state `Ω` on
a closed subspace `𝒦`, with the gap `Δ`.

`LGT.ChargeEnds.exists_norm_exp_meanCharge_sub_one_le`: **if the phase `e^{-iφ C}` of the charge of
one step is, on `𝒦`, a product of operators at the two boundaries of the step, the mean charge `ν`
of one step satisfies `|e^{-iφν} - 1| ≤ C (|𝔼| + 1) (1 + |φ|) e^{-c L^α}`.** The constants depend on
`Δ` and the bounds of the local terms only. For a charge with integer values and `φ = 2π` this is a
theorem of Lieb–Schultz–Mattis type in any dimension: if `ν` is not an integer, there is no unique
ground state with a gap that is uniform in `L`, as long as the number of the sites grows at most
like a power of `L`. For a gauge theory the operators at the boundaries are those of the center of
the gauge group, and `φ` is a fraction of `2π`.

*Proof.* The filtered charge of an arc has `Ω` as an eigenvector, by the gap, and differs from the
charge by an operator at each end. So the phase of its mean value is `⟨M₁⟩ ⟨M₂⟩` up to small errors,
with an operator `M_i` for each end, since `M₁` and `M₂` are nearly uncorrelated
(`LGTLean/Reduction/ChargeIndex.lean`). For the arc without its first step `M₂` is the same and `M₁`
is translated by one step, which does not change its mean value.

The proof follows the index theorem of Bachmann, Bols, De Roeck and Fraas, arXiv:1810.07351v3,
`thm:main` (lines 419–424), and its application to translations (lines 815–829), for finite systems
of spins with bounded terms and a charge with integer values. Here the energies of the sites may be
unbounded, the gap is needed on `𝒦` only, and the integrality of the charge is replaced by the
condition on the phase of one step.

The file mentions no gauge theory and belongs in QICLean.
-/

open LGT.AbelianDuality (cycleDist)
open Filter ManyBody MeasureTheory SpectralFilter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

open FluxTail UniformTrotter LocalCutoff

namespace ChargeEnds

/-! ### Arcs of a ring -/

section Ring

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem ringDist_triangle (x y z : ZMod L) : cycleDist x z ≤ cycleDist x y + cycleDist y z := by
  have h1 := ZMod.natAbs_valMinAbs_add_le (x - y) (y - z)
  rw [sub_add_sub_cancel] at h1
  exact h1.trans (Int.natAbs_add_le _ _)

omit [NeZero L] in
theorem ringDist_comm (x y : ZMod L) : cycleDist x y = cycleDist y x := by
  rw [cycleDist, cycleDist, ← ZMod.natAbs_valMinAbs_neg, neg_sub]

omit [NeZero L] in
theorem ringDist_self (x : ZMod L) : cycleDist x x = 0 := by
  rw [cycleDist, sub_self, ZMod.valMinAbs_zero]
  rfl

theorem ringDist_eq_min (x y : ZMod L) : cycleDist x y = min (x - y).val (L - (x - y).val) :=
  ZMod.valMinAbs_natAbs_eq_min _

theorem ringDist_add_one (x : ZMod L) : cycleDist (x + 1) x ≤ 1 := by
  rw [ringDist_eq_min, add_sub_cancel_left]
  refine (min_le_left _ _).trans ?_
  rw [ZMod.val_one_eq_one_mod]
  exact Nat.mod_le _ _

omit [NeZero L] in
theorem ringDist_add_right (x y z : ZMod L) : cycleDist (x + z) (y + z) = cycleDist x y := by
  rw [cycleDist, cycleDist, add_sub_add_right_eq_sub]

/-- The distance of the two ends of an arc of length `l ≤ L / 2`. -/
theorem ringDist_add_natCast (a : ZMod L) {l : ℕ} (hl : 2 * l ≤ L) :
    cycleDist (a + (l : ZMod L)) a = l := by
  have h0 := NeZero.pos L
  rw [ringDist_eq_min, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

variable {𝔼 : Type*} [Fintype 𝔼] [DecidableEq 𝔼] (ρ : 𝔼 → ZMod L)

/-- The sites with the coordinates `a, a + 1, …, a + l - 1`. -/
def arc (a : ZMod L) (l : ℕ) : Finset 𝔼 := Finset.univ.filter fun e ↦ (ρ e - a).val < l

omit [NeZero L] [DecidableEq 𝔼] in
theorem mem_arc {a : ZMod L} {l : ℕ} {e : 𝔼} : e ∈ arc ρ a l ↔ (ρ e - a).val < l := by
  simp [arc]

/-- The sites within the distance `r` of the coordinate `a`. -/
def window (a : ZMod L) (r : ℕ) : Finset 𝔼 := Finset.univ.filter fun e ↦ cycleDist (ρ e) a ≤ r

omit [NeZero L] [DecidableEq 𝔼] in
theorem mem_window {a : ZMod L} {r : ℕ} {e : 𝔼} : e ∈ window ρ a r ↔ cycleDist (ρ e) a ≤ r := by
  simp [window]

/-- One more step of an arc. -/
theorem arc_succ (a : ZMod L) {l : ℕ} (hl : l < L) :
    arc ρ a (l + 1) = arc ρ a l ∪ arc ρ (a + l) 1 ∧ Disjoint (arc ρ a l) (arc ρ (a + l) 1) := by
  have h1 : ∀ e, (ρ e - (a + l)).val < 1 ↔ (ρ e - a).val = l := fun e ↦ by
    rw [Nat.lt_one_iff, ZMod.val_eq_zero, sub_eq_zero, ← sub_eq_iff_eq_add']
    constructor
    · intro h
      rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hl]
    · intro h
      rw [← h, ZMod.natCast_zmod_val]
  refine ⟨?_, Finset.disjoint_left.2 fun e he he' ↦ ?_⟩
  · ext e
    rw [Finset.mem_union, mem_arc, mem_arc, mem_arc, h1]
    omega
  · rw [mem_arc] at he he'
    rw [h1] at he'
    omega

/-- An arc without its first step. -/
theorem arc_eq_first_union (a : ZMod L) {l : ℕ} (hl : l < L) :
    arc ρ a (l + 1) = arc ρ a 1 ∪ arc ρ (a + 1) l ∧ Disjoint (arc ρ a 1) (arc ρ (a + 1) l) := by
  have h1 : ∀ x : ZMod L, x ≠ 0 → (x - 1).val + 1 = x.val := fun x hx ↦ by
    have h2 : x.val ≠ 0 := fun h ↦ hx ((ZMod.val_eq_zero x).1 h)
    have h3 := ZMod.val_lt x
    have h4 : x - 1 = ((x.val - 1 : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
    rw [h4, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  have h5 : ∀ e, ρ e - (a + 1) = ρ e - a - 1 := fun e ↦ by ring
  refine ⟨?_, Finset.disjoint_left.2 fun e he he' ↦ ?_⟩
  · ext e
    rw [Finset.mem_union, mem_arc, mem_arc, mem_arc, h5]
    by_cases h0 : ρ e - a = 0
    · simp [h0]
    · have h6 := h1 _ h0
      omega
  · rw [mem_arc] at he he'
    have h0 : ρ e - a = 0 := (ZMod.val_eq_zero _).1 (by omega)
    rw [h5, h0, zero_sub] at he'
    have h6 : (-1 : ZMod L).val + 1 = L := by
      obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
      subst hL'
      rw [ZMod.val_neg_one]
    omega

variable {ρ}

/-- A translation moves the arcs and the windows. -/
theorem map_arc {σ : 𝔼 ≃ 𝔼} (hσ : ∀ e, ρ (σ e) = ρ e + 1) (a : ZMod L) (l : ℕ) :
    (arc ρ a l).map σ.toEmbedding = arc ρ (a + 1) l := by
  ext e
  rw [Finset.mem_map_equiv, mem_arc, mem_arc]
  have h1 := hσ (σ.symm e)
  rw [σ.apply_symm_apply] at h1
  rw [h1, add_sub_add_right_eq_sub]

/-- Near its lower end an arc looks like any other that is long enough. -/
theorem arc_inter_window_eq (a : ZMod L) {l l' r : ℕ} (hl : r < l) (hl' : r < l')
    (h : l + r ≤ L) (h' : l' + r ≤ L) : arc ρ a l ∩ window ρ a r = arc ρ a l' ∩ window ρ a r := by
  ext e
  rw [Finset.mem_inter, Finset.mem_inter, mem_arc, mem_arc, mem_window, ringDist_eq_min]
  omega

/-- The first step of an arc is not near its upper end. -/
theorem arc_inter_window_upper (a : ZMod L) {l r : ℕ} (hl : 2 * (l + 1) ≤ L) (hr : r < l + 1) :
    arc ρ a (l + 1) ∩ window ρ (a + (l + 1 : ℕ)) r =
      arc ρ (a + 1) l ∩ window ρ (a + (l + 1 : ℕ)) r := by
  rw [(arc_eq_first_union ρ a (by omega : l < L)).1, Finset.union_inter_distrib_right]
  refine Finset.union_eq_right.2 fun e he ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 he
  rw [mem_arc] at h1
  have h3 : ρ e = a := sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (by omega))
  rw [mem_window, h3, ringDist_comm, ringDist_add_natCast a hl] at h2
  omega

theorem disjoint_window (a : ZMod L) {l r : ℕ} (hl : 2 * l ≤ L) (hr : 2 * r < l) :
    Disjoint (window ρ a r) (window ρ (a + (l : ZMod L)) r) := by
  refine Finset.disjoint_left.2 fun e he he' ↦ ?_
  rw [mem_window] at he he'
  have h1 := ringDist_triangle (a + (l : ZMod L)) (ρ e) a
  rw [ringDist_add_natCast a hl, ringDist_comm (a + (l : ZMod L))] at h1
  omega

variable (ρ) in
/-- **A translation-invariant additive function of the sets of sites** has the value `g(all)/L` on
one step of the ring. -/
theorem eq_div_of_additive {g : Finset 𝔼 → ℝ}
    (hadd : ∀ Γ Γ', Disjoint Γ Γ' → g (Γ ∪ Γ') = g Γ + g Γ')
    (hg : ∀ x, g (arc ρ (x + 1) 1) = g (arc ρ x 1)) : g (arc ρ 0 1) = g Finset.univ / L := by
  have h0 : g ∅ = 0 := by
    have h1 := hadd ∅ ∅ (Finset.disjoint_empty_left _)
    rw [Finset.empty_union] at h1
    linarith
  have h3 : ∀ m : ℕ, g (arc ρ (m : ZMod L) 1) = g (arc ρ 0 1) := by
    intro m
    induction m with
    | zero => rw [Nat.cast_zero]
    | succ m ih => rw [Nat.cast_succ, hg, ih]
  have h2 : ∀ l : ℕ, l ≤ L → g (arc ρ 0 l) = l * g (arc ρ 0 1) := by
    intro l
    induction l with
    | zero =>
      intro _
      have h4 : arc ρ (0 : ZMod L) 0 = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
        simp [mem_arc] at he
      rw [h4, h0, Nat.cast_zero, zero_mul]
    | succ l ih =>
      intro hl
      obtain ⟨h4, h5⟩ := arc_succ ρ 0 (by omega : l < L)
      rw [h4, hadd _ _ h5, ih (by omega), zero_add, h3]
      push_cast
      ring
  have h1 : arc ρ (0 : ZMod L) L = Finset.univ := Finset.eq_univ_of_forall fun e ↦
    (mem_arc ρ).2 (ZMod.val_lt _)
  have h5 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [← h1, h2 L le_rfl, mul_div_cancel_left₀ _ h5]

end Ring

/-! ### A charge on a ring -/

section System

variable {𝔼 κ K : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype K] [DecidableEq K] {L : ℕ}
  [NeZero L] {w : 𝔼 → κ → ℝ} {c₀ : ℝ}

/-- The terms that cross from the coordinate `y - 1` to `y`. -/
def crossingTerms (S : K → Finset 𝔼) (ρ : 𝔼 → ZMod L) (y : ZMod L) : Finset K :=
  Finset.univ.filter fun k ↦ (∃ e ∈ S k, ρ e = y - 1) ∧ ∃ e ∈ S k, ρ e = y

/-- The terms within the distance `r` of the coordinate `y`. -/
def nearTerms (S : K → Finset 𝔼) (ρ : 𝔼 → ZMod L) (y : ZMod L) (r : ℕ) : Finset K :=
  Finset.univ.filter fun k ↦ S k ⊆ window ρ y r

/-- **A conserved charge on a ring.** Let `H = ∑_e u_e(x_e) + ∑_k h_k`, let `𝒦` be a closed
subspace, and let `ρ` be a coordinate of the sites in `ℤ/L`.

* Every term acts within two neighbouring coordinates and conserves the total charge
  `∑_e w_e(x_e)`.
* **The defect condition**: on `𝒦` the phase `e^{-iφ C}` of the charge `C` of one step `ρ = x` is
  `ζ_x η_{x+1}`, with operators `ζ_x`, `η_x` at the boundary between `x - 1` and `x`, `η_x ζ_x = 1`.
  For a charge with integer values and `φ = 2π` one can take `ζ = η = 1`; for a gauge theory they
  are the operators of the center of the gauge group on the links.
* `U` is the translation by one step: it preserves the norm, permutes the terms, and maps the charge
  of a set of sites to that of the moved set and `ζ_x` to `ζ_{x+1}`.
* All operators commute with the projection onto `𝒦`, and `𝒦` is invariant under the restrictions to
  the level sets of the energy and to finite boxes that exhaust the configurations. -/
structure IsChargedRing {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {S : K → Finset 𝔼}
    (Φ : 𝔄.Interaction S) (u : 𝔼 → κ → ℝ) (hw : ∀ e l, |w e l| ≤ c₀)
    (𝒦 : Submodule ℂ (ConfigL2 𝔼 κ)) [𝒦.HasOrthogonalProjection] (ρ : 𝔼 → ZMod L) (φ : ℝ)
    (ζ η : ZMod L → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (σ : 𝔼 ≃ 𝔼) (σK : K ≃ K) : Prop where
  isSiteNet : IsSiteNet 𝔄
  isCommutantNet : 𝔄.IsCommutantNet
  isOnSite : ∀ g : 𝔼 → κ → ℝ, IsOnSite 𝔄 fun x ↦ ∑ e, g e (x e)
  exists_step : ∀ k, ∃ x, ∀ e ∈ S k, ρ e = x ∨ ρ e = x + 1
  conserved : ∀ k, UnitaryFlow.current (Φ.term k) (chargeOp hw Finset.univ) = 0
  commute_term : ∀ k, Commute 𝒦.starProjection (Φ.term k)
  commute_energy : ∀ t, Commute 𝒦.starProjection (phase (fun x ↦ ∑ e, u e (x e)) t)
  commute_charge : ∀ Γ, Commute 𝒦.starProjection (chargeOp hw Γ)
  commute_phase : ∀ Γ t, Commute 𝒦.starProjection (phase (chargeFn w Γ) t)
  cut_level : ∀ c, ∀ ψ ∈ 𝒦, cut {x | ∑ e, u e (x e) = c} ψ ∈ 𝒦
  exists_boxes : ∃ b : ℕ → 𝔼 → Finset κ, (∀ M M', M ≤ M' → ∀ e, b M e ⊆ b M' e) ∧
    (∀ x : 𝔼 → κ, ∃ M, ∀ e, x e ∈ b M e) ∧
      ∀ M, ∀ ψ ∈ 𝒦, cut (Set.range (boxConfig (b M))) ψ ∈ 𝒦
  defect_mem : ∀ x, ζ x ∈ 𝔄.region (window ρ x 1) ∧ η x ∈ 𝔄.region (window ρ x 1)
  defect_norm : ∀ x, ‖ζ x‖ ≤ 1 ∧ ‖η x‖ ≤ 1
  defect_mul : ∀ x, η x * ζ x = 1
  defect_commute : ∀ x, Commute 𝒦.starProjection (ζ x) ∧ Commute 𝒦.starProjection (η x)
  defect : ∀ x, ∀ ψ ∈ 𝒦, phase (chargeFn w (arc ρ x 1)) φ ψ = ζ x (η (x + 1) ψ)
  symmetry : IsChargeSymmetry hw Φ (fun x ↦ ∑ e, u e (x e)) U σ σK
  norm_symmetry : ∀ ψ, ‖U ψ‖ = ‖ψ‖
  coordinate : ∀ e, ρ (σ e) = ρ e + 1
  support : ∀ k, S (σK k) = (S k).map σ.toEmbedding
  symmetry_defect : ∀ x ψ, U (ζ x ψ) = ζ (x + 1) (U ψ)

namespace IsChargedRing

variable {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {S : K → Finset 𝔼}
  {Φ : 𝔄.Interaction S} {u : 𝔼 → κ → ℝ} {hw : ∀ e l, |w e l| ≤ c₀}
  {𝒦 : Submodule ℂ (ConfigL2 𝔼 κ)} [𝒦.HasOrthogonalProjection] {ρ : 𝔼 → ZMod L} {φ : ℝ}
  {ζ η : ZMod L → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {σ : 𝔼 ≃ 𝔼} {σK : K ≃ K} (h : IsChargedRing Φ u hw 𝒦 ρ φ ζ η U σ σK)

omit [DecidableEq 𝔼] [Fintype K] [DecidableEq K] [Fintype 𝔼] [NeZero L] in
/-- An operator that commutes with the projection preserves the subspace. -/
theorem apply_mem {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hA : Commute 𝒦.starProjection A)
    {ψ : ConfigL2 𝔼 κ} (hψ : ψ ∈ 𝒦) : A ψ ∈ 𝒦 := by
  have h1 := congrArg (fun B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ B ψ) hA.eq
  change 𝒦.starProjection (A ψ) = A (𝒦.starProjection ψ) at h1
  rw [𝒦.starProjection_eq_self_iff.2 hψ] at h1
  exact 𝒦.starProjection_eq_self_iff.1 h1

include h

/-- The coordinates of the sites of a term are at most one step from each of them. -/
theorem ringDist_le_one (k : K) {e e' : 𝔼} (he : e ∈ S k) (he' : e' ∈ S k) :
    cycleDist (ρ e) (ρ e') ≤ 1 := by
  obtain ⟨x, hx⟩ := h.exists_step k
  have h1 := ringDist_add_one x
  rcases hx e he with h2 | h2 <;> rcases hx e' he' with h3 | h3 <;> rw [h2, h3]
  · exact (ringDist_self x).le.trans zero_le_one
  · rwa [ringDist_comm]
  · exact h1
  · exact (ringDist_self _).le.trans zero_le_one

/-- The terms that are reached from a crossing term in fewer than `R` steps are near it. -/
theorem ball_subset {y : ZMod L} {k : K} (hk : k ∈ crossingTerms S ρ y) (R : ℕ) :
    ball S (S k) R ⊆ nearTerms S ρ y (R + 1) := by
  obtain ⟨-, e₀, he₀, hρ⟩ := (Finset.mem_filter.1 hk).2.imp_left id
  have hreach : ∀ r, ∀ j ∈ reach S (S k) r, ∀ e ∈ S j, cycleDist (ρ e) y ≤ r + 2 := by
    intro r
    induction r with
    | zero =>
      intro j hj e he
      obtain ⟨e', h1, h2⟩ := Finset.not_disjoint_iff.1 (mem_reach_zero.1 hj)
      have h3 := h.ringDist_le_one j he h1
      have h4 := h.ringDist_le_one k h2 he₀
      rw [hρ] at h4
      have h5 := ringDist_triangle (ρ e) (ρ e') y
      omega
    | succ r ih =>
      intro j hj e he
      obtain ⟨i, hi, h1⟩ := mem_reach_succ.1 hj
      obtain ⟨e', h2, h3⟩ := Finset.not_disjoint_iff.1 (mem_near.1 h1)
      have h4 := ih i hi e' h2
      have h5 := h.ringDist_le_one j he h3
      have h6 := ringDist_triangle (ρ e) (ρ e') y
      omega
  intro j hj
  obtain ⟨r, hr, h1⟩ := mem_ball.1 hj
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e he ↦ (mem_window ρ).2 ?_⟩
  exact (hreach r j h1 e he).trans (by omega)

theorem crossingTerms_subset (y : ZMod L) (r : ℕ) (hr : 1 ≤ r) :
    crossingTerms S ρ y ⊆ nearTerms S ρ y r := fun k hk ↦ by
  obtain ⟨-, e₀, he₀, hρ⟩ := (Finset.mem_filter.1 hk).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e he ↦ (mem_window ρ).2 ?_⟩
  have h1 := h.ringDist_le_one k he he₀
  rw [hρ] at h1
  exact h1.trans hr

/-- **The two ends of an arc.** -/
theorem hasEnds (a : ZMod L) {l R : ℕ} (hl : 2 * l ≤ L) (hR : 2 * (R + 1) < l) :
    HasEnds Φ hw (arc ρ a l) (crossingTerms S ρ a) (crossingTerms S ρ (a + (l : ZMod L)))
      (nearTerms S ρ a (R + 1)) (nearTerms S ρ (a + (l : ZMod L)) (R + 1)) R := by
  have hdisj := disjoint_window (ρ := ρ) a hl hR
  have hno : ∀ k, k ∈ nearTerms S ρ a (R + 1) →
      k ∉ crossingTerms S ρ (a + (l : ZMod L)) := fun k hk hk' ↦ by
    obtain ⟨-, e₀, he₀, -⟩ := (Finset.mem_filter.1 hk').2
    exact Finset.disjoint_left.1 hdisj ((Finset.mem_filter.1 hk).2 he₀)
      ((Finset.mem_filter.1 (h.crossingTerms_subset _ _ (by omega) hk')).2 he₀)
  have hno' : ∀ k, k ∈ nearTerms S ρ (a + (l : ZMod L)) (R + 1) →
      k ∉ crossingTerms S ρ a := fun k hk hk' ↦ by
    obtain ⟨-, e₀, he₀, -⟩ := (Finset.mem_filter.1 hk').2
    exact Finset.disjoint_left.1 hdisj
      ((Finset.mem_filter.1 (h.crossingTerms_subset _ _ (by omega) hk')).2 he₀)
        ((Finset.mem_filter.1 hk).2 he₀)
  refine
    { disjoint := Finset.disjoint_left.2 fun k hk ↦
        hno k (h.crossingTerms_subset _ _ (by omega) hk)
      current_eq_zero := fun k hk ↦ ?_
      subset₁ := h.crossingTerms_subset _ _ (by omega)
      subset₂ := h.crossingTerms_subset _ _ (by omega)
      disjoint₁ := Finset.disjoint_left.2 hno
      disjoint₂ := Finset.disjoint_left.2 hno'
      ball₁ := fun k hk ↦ h.ball_subset hk R
      ball₂ := fun k hk ↦ h.ball_subset hk R }
  rw [Finset.mem_union, not_or] at hk
  rw [current_chargeOp_eq hw h.isSiteNet (Φ.mem k)]
  -- a term that crosses no end is inside or outside
  by_cases hin : S k ⊆ arc ρ a l
  · rw [Finset.inter_eq_right.2 hin, ← Finset.univ_inter (S k),
      ← current_chargeOp_eq hw h.isSiteNet (Φ.mem k)]
    exact h.conserved k
  · have hout : arc ρ a l ∩ S k = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
      obtain ⟨he1, he2⟩ := Finset.mem_inter.1 he
      obtain ⟨e', he3, he4⟩ := Finset.not_subset.1 hin
      rw [mem_arc] at he1 he4
      obtain ⟨x, hx⟩ := h.exists_step k
      have hstep : ∀ y : ZMod L, y + 1 ≠ 0 → (y + 1).val = y.val + 1 := fun y hy ↦ by
        have h1 := ZMod.val_lt y
        have h2 : y + 1 = ((y.val + 1 : ℕ) : ZMod L) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rcases Nat.lt_or_ge (y.val + 1) L with h3 | h3
        · rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt h3]
        · refine absurd ?_ hy
          rw [h2, show y.val + 1 = L by omega, ZMod.natCast_self]
      rcases hx e he2 with h2 | h2 <;> rcases hx e' he3 with h3 | h3
      · rw [h2] at he1; rw [h3] at he4; exact he4 he1
      · -- across the upper end
        rw [h2] at he1
        rw [h3, add_sub_right_comm] at he4
        by_cases h0 : x - a + 1 = 0
        · rw [h0, ZMod.val_zero] at he4
          omega
        · rw [hstep _ h0] at he4
          have h5 : x + 1 = a + (l : ZMod L) := by
            have h6 : (x - a).val + 1 = l := by omega
            rw [← h6, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
            ring
          refine hk.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨e, he2, ?_⟩, e', he3, ?_⟩)
          · rw [h2, ← h5, add_sub_cancel_right]
          · rw [h3, h5]
      · -- across the lower end
        rw [h2, add_sub_right_comm] at he1
        rw [h3] at he4
        by_cases h0 : x - a + 1 = 0
        · have h5 : x + 1 = a := by linear_combination h0
          refine hk.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨e', he3, ?_⟩, e, he2, ?_⟩)
          · rw [h3, ← h5, add_sub_cancel_right]
          · rw [h2, h5]
        · rw [hstep _ h0] at he1
          omega
      · rw [h2] at he1; rw [h3] at he4; exact he4 he1
    rw [hout]
    refine UnitaryFlow.current_eq_zero ?_
    have h1 : chargeOp hw (∅ : Finset 𝔼) = 0 := by rw [chargeOp_eq_sum, Finset.sum_empty]
    rw [h1]
    exact Commute.zero_right _

/-- **The phase of the charge of an arc** is a product of operators at its two ends. -/
theorem phase_arc (a : ZMod L) (l : ℕ) (hl : l < L) :
    ∀ ψ ∈ 𝒦, phase (chargeFn w (arc ρ a (l + 1))) φ ψ = ζ a (η (a + ((l + 1 : ℕ) : ZMod L)) ψ) := by
  induction l with
  | zero =>
    intro ψ hψ
    simpa using h.defect a ψ hψ
  | succ l ih =>
    intro ψ hψ
    obtain ⟨h1, h2⟩ := arc_succ ρ a hl
    have h3 : chargeFn w (arc ρ a (l + 1 + 1)) = fun x ↦ chargeFn w (arc ρ a (l + 1)) x +
        chargeFn w (arc ρ (a + ((l + 1 : ℕ) : ZMod L)) 1) x := by
      funext x
      rw [h1]
      exact Finset.sum_union h2
    have h4 := apply_mem (h.commute_phase (arc ρ (a + ((l + 1 : ℕ) : ZMod L)) 1) φ) hψ
    rw [h3, phase_add]
    change phase _ φ (phase _ φ ψ) = _
    rw [ih (by omega) _ h4, h.defect _ ψ hψ]
    have h5 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦
      A (η (a + ((l + 1 : ℕ) : ZMod L) + 1) ψ)) (h.defect_mul (a + ((l + 1 : ℕ) : ZMod L)))
    change η _ (ζ _ _) = _ at h5
    rw [h5]
    change ζ a (η _ ψ) = _
    congr 3
    push_cast
    ring

/-- The translation moves the terms near a coordinate. -/
theorem map_nearTerms (y : ZMod L) (r : ℕ) :
    (nearTerms S ρ y r).map σK.toEmbedding = nearTerms S ρ (y + 1) r := by
  have h1 : ∀ e, σ.symm e ∈ window ρ y r ↔ e ∈ window ρ (y + 1) r := fun e ↦ by
    have h2 := h.coordinate (σ.symm e)
    rw [σ.apply_symm_apply] at h2
    rw [mem_window, mem_window, h2, ringDist_add_right]
  ext k
  rw [Finset.mem_map_equiv, nearTerms, nearTerms, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have h3 := h.support (σK.symm k)
  rw [σK.apply_symm_apply] at h3
  rw [h3]
  constructor
  · intro h4 e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 he
    exact (h1 _).1 (by simpa using h4 he')
  · intro h4 e he
    have h5 := h4 (Finset.mem_map_of_mem σ.toEmbedding he)
    simpa using (h1 _).2 h5

omit [DecidableEq K] in
/-- The number of the crossing terms. -/
theorem card_crossingTerms_le {n q : ℕ} {J : ℝ} (hU : Φ.IsUniform n q J) (y : ZMod L) :
    ((crossingTerms S ρ y).card : ℝ) ≤ n * Fintype.card 𝔼 := by
  classical
  have h1 : crossingTerms S ρ y ⊆ Finset.univ.biUnion fun e ↦ (hU.finite_setOf_mem e).toFinset :=
    fun k hk ↦ by
      obtain ⟨-, e, he, -⟩ := (Finset.mem_filter.1 hk).2
      exact Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, by simpa using he⟩
  have h2 : (crossingTerms S ρ y).card ≤ Fintype.card 𝔼 * n :=
    (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ n fun e _ ↦ by
      rw [← Set.ncard_eq_toFinset_card _ (hU.finite_setOf_mem e)]
      exact hU.ncard_le e)
  rw [mul_comm]
  exact_mod_cast h2

omit [Fintype K] [DecidableEq K] [DecidableEq 𝔼] h in
/-- The norm of a current. -/
theorem norm_current_le {n q : ℕ} {J : ℝ} (hU : Φ.IsUniform n q J) (h𝔄 : IsSiteNet 𝔄)
    (hc₀ : 0 ≤ c₀) (Γ : Finset 𝔼) (k : K) :
    ‖UnitaryFlow.current (Φ.term k) (chargeOp hw Γ)‖ ≤ 2 * J * (q * c₀) := by
  classical
  have hJ := hU.bound_nonneg
  rw [current_chargeOp_eq hw h𝔄 (Φ.mem k), UnitaryFlow.current, norm_smul, Complex.norm_I, one_mul]
  have h1 : ‖chargeOp hw (Γ ∩ S k)‖ ≤ q * c₀ := by
    refine (norm_chargeOp_le hw hc₀ _).trans (mul_le_mul_of_nonneg_right ?_ hc₀)
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (hU.card_le k)
  have h2 := hU.norm_term_le k
  have h3 : ‖Φ.term k * chargeOp hw (Γ ∩ S k)‖ ≤ J * (q * c₀) :=
    (norm_mul_le _ _).trans (mul_le_mul h2 h1 (norm_nonneg _) hJ)
  have h4 : ‖chargeOp hw (Γ ∩ S k) * Φ.term k‖ ≤ J * (q * c₀) :=
    (norm_mul_le _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans
      (mul_comm _ _).le)
  exact (norm_sub_le _ _).trans (by linarith)

/-- The operators of the ends commute with the projection. -/
theorem commute_endOp {n q : ℕ} {J s : ℝ} (hU : Φ.IsUniform n q J) (hs : 0 < s) (F : Finset K)
    (Γ : Finset 𝔼) : Commute 𝒦.starProjection
      (endOp hw (fun x ↦ ∑ e, u e (x e)) hU.isSelfAdjoint_term hs F Γ φ) :=
  ChargeEnds.commute_endOp hw _ hs F Γ h.commute_energy (fun k _ ↦ h.commute_term k)
    (h.commute_charge Γ) (h.commute_phase Γ) φ

end IsChargedRing

/-! ### The theorem -/

/-- **The estimate for one arc**, with the constants `C₁`, `κ₁` of the clustering and `C₂`, `κ₂` of
the locality of the filtered charge. -/
theorem exists_norm_arc_le (n q : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hc₀ : 0 ≤ c₀) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {𝔼 κ K : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype K]
      [DecidableEq K] {L : ℕ} [NeZero L] {w : 𝔼 → κ → ℝ}
      {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {S : K → Finset 𝔼}
      {Φ : 𝔄.Interaction S} {u : 𝔼 → κ → ℝ} {hw : ∀ e l, |w e l| ≤ c₀}
      {𝒦 : Submodule ℂ (ConfigL2 𝔼 κ)} [𝒦.HasOrthogonalProjection] {ρ : 𝔼 → ZMod L} {φ : ℝ}
      {ζ η : ZMod L → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {σ : 𝔼 ≃ 𝔼} {σK : K ≃ K} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ} (hU : Φ.IsUniform n q J),
      IsChargedRing Φ u hw 𝒦 ρ φ ζ η U σ σK →
      IsGappedGroundStateOn 𝒦 (fun x ↦ ∑ e, u e (x e)) (Φ.hamiltonianOn Finset.univ) Ω E₀ Δ →
      ∀ (a : ZMod L) {l R : ℕ}, 2 * l ≤ L → 2 * (R + 1) < l →
        ‖⟪Ω, (ζ a * endOp hw (fun x ↦ ∑ e, u e (x e)) hU.isSelfAdjoint_term (half_pos hΔ)
            (nearTerms S ρ a (R + 1)) (arc ρ a l) φ) Ω⟫_ℂ *
          ⟪Ω, (η (a + (l : ZMod L)) * endOp hw (fun x ↦ ∑ e, u e (x e)) hU.isSelfAdjoint_term
            (half_pos hΔ) (nearTerms S ρ (a + (l : ZMod L)) (R + 1)) (arc ρ a l) φ) Ω⟫_ℂ -
          Complex.exp (-(φ * meanCharge w Ω (arc ρ a l)) * Complex.I)‖ ≤
        C * (Fintype.card 𝔼 + 1) * (1 + |φ|) * (Real.exp (-c * (l - 2 * (R + 1) : ℕ)) +
          Real.exp (-(c * (R : ℝ) ^ kernelExponent 1))) := by
  obtain ⟨C₁, κ₁, hC₁, hκ₁, H⟩ := exists_clustering_on_net hΔ
    (by positivity : (0 : ℝ) < q * n * J + 1)
  set κ₂ := filterLocalityRate 1 (Δ / 2) (filterSpeed n q J + 1) 1 with hκ₂
  have hκ₂0 : 0 < κ₂ := filterLocalityRate_pos le_rfl (half_pos hΔ)
    (by have := filterSpeed_pos hJ n q; positivity) one_pos
  set C₂ := filterLocalityConst 1 (Δ / 2) (4 * (q * n)) 1 with hC₂
  have hC₂0 : 0 ≤ C₂ := filterLocalityConst_nonneg 1 (half_pos hΔ) (by positivity) 1
  set A := 3 * c₀ + 2 * n * (2 * J * (q * c₀)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨C₁ + A * C₂, min κ₁ κ₂, by positivity, lt_min hκ₁ hκ₂0, ?_⟩
  intro 𝔼 κ K _ _ _ _ L _ w 𝔄 S Φ u hw 𝒦 _ ρ φ ζ η U σ σK Ω E₀ hU h hΩ a l R hl hR
  set d : (𝔼 → κ) → ℝ := fun x ↦ ∑ e, u e (x e) with hd
  set b := a + (l : ZMod L) with hb
  set Γ := arc ρ a l with hΓ
  have h𝔄 := h.isSiteNet
  have honsite : IsOnSite 𝔄 d := h.isOnSite u
  have hq : IsOnSite 𝔄 (chargeFn w Γ) := by
    have h1 := h.isOnSite fun e l ↦ if e ∈ Γ then w e l else 0
    refine (congrArg (IsOnSite 𝔄) (funext fun x ↦ ?_)).mp h1
    rw [chargeFn, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  have hends := h.hasEnds a hl hR
  have hdisj := disjoint_window (ρ := ρ) a hl hR
  have hcard : (0 : ℝ) ≤ Fintype.card 𝔼 := Nat.cast_nonneg _
  -- the boxes
  obtain ⟨bx, hbmono, hbex, hbK⟩ := h.exists_boxes
  have hB1 : ∀ M, (Set.range (boxConfig (bx M))).Finite := fun M ↦ Set.finite_range _
  have hB2 : Monotone fun M ↦ Set.range (boxConfig (bx M)) := fun M M' hM ↦
    BoxEntropy.range_boxConfig_mono (hbmono M M' hM)
  have hB3 : ∀ x, ∃ M, x ∈ Set.range (boxConfig (bx M)) := fun x ↦
    (hbex x).imp fun M hM ↦ BoxEntropy.mem_range_boxConfig.2 hM
  have hTK : Commute 𝒦.starProjection (Φ.hamiltonianOn Finset.univ) :=
    Commute.sum_right _ _ _ fun k _ ↦ h.commute_term k
  -- the ground state is an eigenvector of the filtered charge
  have hfilter := filter_charge_apply hw (half_pos hΔ) (Γ := Γ)
    (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hU.isSelfAdjoint_term Finset.univ) hΩ
    (half_lt_self hΔ) hB1 hB2 hB3 hbK (fun ψ hψ ↦ IsChargedRing.apply_mem hTK hψ)
    (fun t ψ hψ ↦ IsChargedRing.apply_mem (h.commute_energy t) hψ)
    fun ψ hψ ↦ IsChargedRing.apply_mem (h.commute_charge Γ) hψ
  -- the filtered charge
  have hε := norm_filter_charge_sub_le hw (half_pos hΔ) hU honsite h𝔄
    (by positivity : 0 ≤ 2 * J * (q * c₀))
    (fun k ↦ IsChargedRing.norm_current_le hU h𝔄 hc₀ Γ k) hends
  -- the operators at the ends
  have hF₁ : ∀ k ∈ nearTerms S ρ a (R + 1), S k ⊆ window ρ a (R + 1) := fun k hk ↦
    (Finset.mem_filter.1 hk).2
  have hF₂ : ∀ k ∈ nearTerms S ρ b (R + 1), S k ⊆ window ρ b (R + 1) := fun k hk ↦
    (Finset.mem_filter.1 hk).2
  have hwin : ∀ y, window ρ y 1 ⊆ window ρ y (R + 1) := fun y e he ↦
    (mem_window ρ).2 (((mem_window ρ).1 he).trans (by omega))
  set X₁ := endOp hw d hU.isSelfAdjoint_term (half_pos hΔ) (nearTerms S ρ a (R + 1)) Γ φ with hX₁
  set X₂ := endOp hw d hU.isSelfAdjoint_term (half_pos hΔ) (nearTerms S ρ b (R + 1)) Γ φ with hX₂
  have hX₁m : X₁ ∈ 𝔄.region (window ρ a (R + 1)) := endOp_mem_region hw h𝔄 _ _ _ _
    h.isCommutantNet honsite hq hF₁ φ
  have hX₂m : X₂ ∈ 𝔄.region (window ρ b (R + 1)) := endOp_mem_region hw h𝔄 _ _ _ _
    h.isCommutantNet honsite hq hF₂ φ
  have hζm := 𝔄.mem_region_of_subset (hwin a) (h.defect_mem a).1
  have hηm := 𝔄.mem_region_of_subset (hwin b) (h.defect_mem b).2
  have hM₁ : ‖ζ a * X₁‖ ≤ 1 := (norm_mul_le _ _).trans ((mul_le_mul (h.defect_norm a).1
    (norm_endOp_le _ _ _ _ _ _) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  have hM₂ : ‖η b * X₂‖ ≤ 1 := (norm_mul_le _ _).trans ((mul_le_mul (h.defect_norm b).2
    (norm_endOp_le _ _ _ _ _ _) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  -- they are nearly uncorrelated
  have hcl := H (T := Φ.term) (u := u) (K := 𝒦) (Ω := Ω) (E₀ := E₀) h𝔄 Φ.mem
    hU.isSelfAdjoint_term (fun k ↦ (hU.sum_near_le k).trans (by linarith)) h.commute_term
    h.cut_level (fun η hη ↦ by
      have h1 := (tendsto_cut_of_monotone hB1 hB2 hB3 Ω).const_sub Ω
      rw [sub_self] at h1
      obtain ⟨M, hM⟩ := (h1.norm.eventually (gt_mem_nhds (by rwa [norm_zero]))).exists
      exact ⟨bx M, by rwa [← sub_cut_apply], hbK M⟩) hΩ
    (d := fun e ↦ cycleDist (ρ e) a - (R + 1)) (fun k e he e' he' ↦ by
      have h1 := h.ringDist_le_one k he he'
      have h2 := ringDist_triangle (ρ e) (ρ e') a
      omega) (Y := window ρ a (R + 1)) (Z := window ρ b (R + 1)) (fun e he ↦ by
        have := (mem_window ρ).1 he
        omega) (r := l - 2 * (R + 1)) (by omega) (fun e he ↦ by
        have h1 := (mem_window ρ).1 he
        have h2 := ringDist_triangle b (ρ e) a
        rw [hb, ringDist_add_natCast a hl, ← hb, ringDist_comm b] at h2
        omega) (B := ζ a * X₁) (X := η b * X₂) (mul_mem hζm hX₁m)
    ((h.defect_commute a).1.mul_right (h.commute_endOp hU _ _ _)) (mul_mem hηm hX₂m)
  have hmain := norm_mul_sub_exp_le hw (half_pos hΔ) h𝔄 h.isCommutantNet honsite hq
    hU.isSelfAdjoint_term hF₁ hF₂ hdisj hΩ.norm_eq_one hΩ.mem hfilter hε hηm
    (ζ₁ := ζ a) (φ := φ) (fun ψ hψ ↦ by
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      exact h.phase_arc a l' (by omega) ψ hψ)
    (fun F ψ hψ ↦ IsChargedRing.apply_mem (h.commute_endOp hU _ F Γ) hψ) hcl
  refine hmain.trans ?_
  -- the constants
  have hφ := abs_nonneg φ
  have e1 : Real.exp (-κ₁ * (l - 2 * (R + 1) : ℕ)) ≤
      Real.exp (-min κ₁ κ₂ * (l - 2 * (R + 1) : ℕ)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ?_)
    exact Nat.cast_nonneg _
  have e2 : Real.exp (-(κ₂ * (R : ℝ) ^ kernelExponent 1)) ≤
      Real.exp (-(min κ₁ κ₂ * (R : ℝ) ^ kernelExponent 1)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
  have e3 : ((window ρ b (R + 1)).card : ℝ) ≤ Fintype.card 𝔼 := by
    exact_mod_cast Finset.card_le_univ _
  have e4 : 3 * ‖chargeOp hw Γ‖ + ((crossingTerms S ρ a).card + (crossingTerms S ρ b).card) *
      (2 * J * (q * c₀)) ≤ A * (Fintype.card 𝔼 + 1) := by
    have h1 : ‖chargeOp hw Γ‖ ≤ Fintype.card 𝔼 * c₀ := (norm_chargeOp_le hw hc₀ Γ).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hc₀)
    have h2 := add_le_add (h.card_crossingTerms_le hU a) (h.card_crossingTerms_le hU b)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * J * (q * c₀))
    rw [hA]
    nlinarith [(by positivity : 0 ≤ 3 * c₀ + 2 * n * (2 * J * (q * c₀)))]
  set x₁ := Real.exp (-min κ₁ κ₂ * (l - 2 * (R + 1) : ℕ))
  set x₂ := Real.exp (-(min κ₁ κ₂ * (R : ℝ) ^ kernelExponent 1))
  have hx₁ : 0 < x₁ := Real.exp_pos _
  have hx₂ : 0 < x₂ := Real.exp_pos _
  have t1 : C₁ * ((window ρ b (R + 1)).card + 1) * ‖ζ a * X₁‖ * ‖η b * X₂‖ *
      Real.exp (-κ₁ * (l - 2 * (R + 1) : ℕ)) ≤ C₁ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x₁ := by
    calc _ ≤ C₁ * (Fintype.card 𝔼 + 1) * 1 * 1 * x₁ := by gcongr
      _ = C₁ * (Fintype.card 𝔼 + 1) * 1 * x₁ := by ring
      _ ≤ _ := by gcongr; linarith
  have t2 : (3 * ‖chargeOp hw Γ‖ + ((crossingTerms S ρ a).card + (crossingTerms S ρ b).card) *
      (2 * J * (q * c₀))) * (C₂ * Real.exp (-(κ₂ * (R : ℝ) ^ kernelExponent 1))) * |φ| ≤
      A * C₂ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x₂ := by
    calc _ ≤ A * (Fintype.card 𝔼 + 1) * (C₂ * x₂) * (1 + |φ|) := by gcongr; linarith
      _ = _ := by ring
  refine (add_le_add t1 t2).trans ?_
  have p1 : 0 ≤ C₁ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x₂ := by positivity
  have p2 : 0 ≤ A * C₂ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x₁ := by positivity
  calc _ ≤ C₁ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x₁ +
        A * C₂ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x₂ +
          (C₁ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x₂ +
            A * C₂ * (Fintype.card 𝔼 + 1) * (1 + |φ|) * x₁) := by linarith
    _ = _ := by ring

namespace IsChargedRing

variable {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {S : K → Finset 𝔼}
  {Φ : 𝔄.Interaction S} {u : 𝔼 → κ → ℝ} {hw : ∀ e l, |w e l| ≤ c₀}
  {𝒦 : Submodule ℂ (ConfigL2 𝔼 κ)} [𝒦.HasOrthogonalProjection] {ρ : 𝔼 → ZMod L} {φ : ℝ}
  {ζ η : ZMod L → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {σ : 𝔼 ≃ 𝔼} {σK : K ≃ K} {Ω : ConfigL2 𝔼 κ}

omit [Fintype 𝔼] in
/-- The mean charge is additive. -/
theorem _root_.LGT.ChargeEnds.meanCharge_union (hw : ∀ e l, |w e l| ≤ c₀) (Ω : ConfigL2 𝔼 κ)
    {Γ Γ' : Finset 𝔼} (hd : Disjoint Γ Γ') :
    meanCharge w Ω (Γ ∪ Γ') = meanCharge w Ω Γ + meanCharge w Ω Γ' := by
  have h1 : chargeOp hw (Γ ∪ Γ') Ω = chargeOp hw Γ Ω + chargeOp hw Γ' Ω := by
    refine lp.ext (funext fun x ↦ ?_)
    rw [lp.coeFn_add, Pi.add_apply, chargeOp_apply, chargeOp_apply, chargeOp_apply, chargeFn,
      Finset.sum_union hd]
    simp only [chargeFn]
    push_cast
    ring
  have h2 := inner_chargeOp hw Ω (Γ ∪ Γ')
  rw [h1, inner_add_right, inner_chargeOp, inner_chargeOp] at h2
  exact_mod_cast h2.symm

/-- The expectation of an operator and of its translate agree. -/
theorem _root_.LGT.ChargeEnds.inner_eq_of_translate (hUn : ∀ ψ, ‖U ψ‖ = ‖ψ‖) {z : ℂ}
    (hΩ1 : ‖Ω‖ = 1) (hUΩ : U Ω = z • Ω) {M M' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hM : U (M Ω) = M' (U Ω)) : ⟪Ω, M Ω⟫_ℂ = ⟪Ω, M' Ω⟫_ℂ := by
  let V : ConfigL2 𝔼 κ →ₗᵢ[ℂ] ConfigL2 𝔼 κ := ⟨U.toLinearMap, hUn⟩
  have h1 : ⟪U Ω, U (M Ω)⟫_ℂ = ⟪Ω, M Ω⟫_ℂ := V.inner_map_map _ _
  have hz : ‖z‖ = 1 := by
    have h2 := hUn Ω
    rwa [hUΩ, norm_smul, hΩ1, mul_one] at h2
  rw [← h1, hM, hUΩ, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', hz]
  simp

variable (h : IsChargedRing Φ u hw 𝒦 ρ φ ζ η U σ σK)

include h

/-- The mean charge of one step is the mean charge per length. -/
theorem meanCharge_arc_one (hΩ1 : ‖Ω‖ = 1) {z : ℂ} (hUΩ : U Ω = z • Ω) :
    meanCharge w Ω (arc ρ 0 1) = meanCharge w Ω Finset.univ / L :=
  eq_div_of_additive ρ (fun _ _ hd ↦ meanCharge_union hw Ω hd) fun x ↦ by
    have h2 := inner_eq_of_translate h.norm_symmetry hΩ1 hUΩ
      (h.symmetry.charge (arc ρ x 1) Ω)
    rw [map_arc h.coordinate, inner_chargeOp, inner_chargeOp] at h2
    exact_mod_cast h2.symm

end IsChargedRing

/-- **The charge of one step of a ring in a gapped state.** Let `ν` be the mean charge divided by
the length `L` of the ring, in a ground state `Ω` with the gap `Δ` on `𝒦` that is an eigenvector of
the translation. Then `|e^{-iφν} - 1| ≤ C (|𝔼| + 1) (1 + |φ|) e^{-c L^α}`, where `α > 0` is the
exponent of the filter and `C`, `c` depend on `Δ`, the bounds `n`, `q`, `J` of the local terms and
the bound `c₀` of the charge of a site only: not on `L`, the cross section or the energies `u`. -/
theorem exists_norm_exp_meanCharge_sub_one_le (n q : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hc₀ : 0 ≤ c₀) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {𝔼 κ K : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype K]
      [DecidableEq K] {L : ℕ} [NeZero L] {w : 𝔼 → κ → ℝ}
      {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {S : K → Finset 𝔼}
      {Φ : 𝔄.Interaction S} {u : 𝔼 → κ → ℝ} {hw : ∀ e l, |w e l| ≤ c₀}
      {𝒦 : Submodule ℂ (ConfigL2 𝔼 κ)} [𝒦.HasOrthogonalProjection] {ρ : 𝔼 → ZMod L} {φ : ℝ}
      {ζ η : ZMod L → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {σ : 𝔼 ≃ 𝔼} {σK : K ≃ K} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ} {z : ℂ}, Φ.IsUniform n q J →
      IsChargedRing Φ u hw 𝒦 ρ φ ζ η U σ σK →
      IsGappedGroundStateOn 𝒦 (fun x ↦ ∑ e, u e (x e)) (Φ.hamiltonianOn Finset.univ) Ω E₀ Δ →
      U Ω = z • Ω →
        ‖Complex.exp (-(φ * (meanCharge w Ω Finset.univ / L : ℝ)) * Complex.I) - 1‖ ≤
          C * (Fintype.card 𝔼 + 1) * (1 + |φ|) *
            Real.exp (-(c * (L : ℝ) ^ kernelExponent 1)) := by
  obtain ⟨C, c, hC, hc, H⟩ := exists_norm_arc_le (c₀ := c₀) n q hJ hΔ hc₀
  have hα0 : 0 < kernelExponent 1 := kernelExponent_pos le_rfl
  have hα1 : kernelExponent 1 ≤ 1 := kernelExponent_le_one 1
  set α := kernelExponent 1 with hα
  refine ⟨4 * C + 2 * Real.exp (c / 32 * 16), c / 32, by positivity, by positivity, ?_⟩
  intro 𝔼 κ K _ _ _ _ L _ w 𝔄 S Φ u hw 𝒦 _ ρ φ ζ η U σ σK Ω E₀ z hU h hΩ hUΩ
  rw [← h.meanCharge_arc_one hΩ.norm_eq_one hUΩ]
  have hcard : (0 : ℝ) ≤ Fintype.card 𝔼 := Nat.cast_nonneg _
  have hφ := abs_nonneg φ
  have hP : 1 ≤ ((Fintype.card 𝔼 : ℝ) + 1) * (1 + |φ|) := by nlinarith
  have hLpos : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hLα : (L : ℝ) ^ α ≤ L := by
    calc (L : ℝ) ^ α ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLpos hα1
      _ = L := Real.rpow_one _
  set y := Real.exp (-(c / 32 * (L : ℝ) ^ α)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hexp1 : ∀ t : ℝ, ‖Complex.exp (-(φ * t) * Complex.I)‖ = 1 := fun t ↦ by
    have := Complex.norm_exp_ofReal_mul_I (-(φ * t))
    rwa [Complex.ofReal_neg, Complex.ofReal_mul] at this
  rcases lt_or_ge L 16 with hL | hL
  · -- a short ring
    have h1 : 1 ≤ Real.exp (c / 32 * 16) * y := by
      rw [hy, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h2 : (L : ℝ) ≤ 16 := by exact_mod_cast hL.le
      nlinarith
    have h3 : ‖Complex.exp (-(φ * meanCharge w Ω (arc ρ 0 1)) * Complex.I) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [hexp1, norm_one]
      norm_num
    refine h3.trans ?_
    have h4 : 1 ≤ ((Fintype.card 𝔼 : ℝ) + 1) * (1 + |φ|) * (Real.exp (c / 32 * 16) * y) :=
      one_le_mul_of_one_le_of_one_le hP h1
    have h5 : 0 ≤ C * (Fintype.card 𝔼 + 1) * (1 + |φ|) * y := by positivity
    calc (2 : ℝ) ≤ 4 * (C * (Fintype.card 𝔼 + 1) * (1 + |φ|) * y) +
          2 * (((Fintype.card 𝔼 : ℝ) + 1) * (1 + |φ|) * (Real.exp (c / 32 * 16) * y)) := by
          linarith
      _ = _ := by ring
  · -- a long ring
    obtain ⟨l, hl⟩ : ∃ l, L / 2 = l + 1 := ⟨L / 2 - 1, by omega⟩
    set R := L / 8 with hR
    have hR1 : 2 * (R + 1) < l := by omega
    set d : (𝔼 → κ) → ℝ := fun x ↦ ∑ e, u e (x e) with hd
    have hdon : IsOnSite 𝔄 d := h.isOnSite u
    set b : ZMod L := 0 + ((l + 1 : ℕ) : ZMod L) with hb
    have hb' : (1 : ZMod L) + (l : ZMod L) = b := by rw [hb]; push_cast; ring
    have k1 := H hU h hΩ 0 (l := l + 1) (R := R) (by omega) (by omega)
    have k2 := H hU h hΩ 1 (l := l) (R := R) (by omega) hR1
    rw [← hb] at k1
    rw [hb'] at k2
    have hnear : ∀ x, ∀ k ∈ nearTerms S ρ x (R + 1), S k ⊆ window ρ x (R + 1) := fun x k hk ↦
      (Finset.mem_filter.1 hk).2
    -- the upper ends agree
    have e1 := endOp_congr hw h.isSiteNet hU.isSelfAdjoint_term (half_pos hΔ)
      (nearTerms S ρ b (R + 1)) (arc ρ 0 (l + 1)) h.isCommutantNet hdon (hnear b)
      (Γ' := arc ρ 1 l) (by
        have := arc_inter_window_upper (ρ := ρ) (0 : ZMod L) (l := l) (r := R + 1) (by omega)
          (by omega)
        rwa [zero_add (1 : ZMod L), ← hb] at this) φ
    -- the lower ends are translates of each other
    have e2 := endOp_congr hw h.isSiteNet hU.isSelfAdjoint_term (half_pos hΔ)
      (nearTerms S ρ 0 (R + 1)) (arc ρ 0 (l + 1)) h.isCommutantNet hdon (hnear 0)
      (Γ' := arc ρ 0 l) (arc_inter_window_eq (ρ := ρ) (0 : ZMod L) (by omega) (by omega)
        (by omega) (by omega)) φ
    have e3 := inner_eq_of_translate (Ω := Ω) h.norm_symmetry hΩ.norm_eq_one hUΩ
      (M := ζ 0 * endOp hw d hU.isSelfAdjoint_term (half_pos hΔ) (nearTerms S ρ 0 (R + 1))
        (arc ρ 0 l) φ)
      (M' := ζ 1 * endOp hw d hU.isSelfAdjoint_term (half_pos hΔ) (nearTerms S ρ 1 (R + 1))
        (arc ρ 1 l) φ) (by
        rw [mul_apply_eq_comp, h.symmetry_defect,
          h.symmetry.intertwine_endOp hw, h.map_nearTerms, map_arc h.coordinate,
          zero_add, mul_apply_eq_comp])
    rw [e1, e2, e3] at k1
    have hun := (arc_eq_first_union ρ (0 : ZMod L) (by omega : l < L))
    rw [zero_add] at hun
    rw [hun.1, meanCharge_union hw Ω hun.2] at k1
    set m := meanCharge w Ω (arc ρ 0 1)
    set m' := meanCharge w Ω (arc ρ 1 l)
    -- the exponentials
    have hRL : (L : ℝ) / 32 ≤ (l - 2 * (R + 1) : ℕ) := by
      have h1 : L ≤ 32 * (l - 2 * (R + 1)) := by omega
      have h2 : (L : ℝ) ≤ 32 * (l - 2 * (R + 1) : ℕ) := by exact_mod_cast h1
      linarith
    have hRL' : (L : ℝ) / 32 ≤ (l + 1 - 2 * (R + 1) : ℕ) :=
      hRL.trans (by exact_mod_cast Nat.sub_le_sub_right (Nat.le_succ l) _)
    have hRα : (L : ℝ) ^ α / 32 ≤ (R : ℝ) ^ α := by
      have h1 : (L : ℝ) / 32 ≤ R := by
        have h1 : L ≤ 32 * R := by omega
        have h2 : (L : ℝ) ≤ 32 * R := by exact_mod_cast h1
        linarith
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h1 hα0.le)
      rw [Real.div_rpow (by positivity) (by norm_num)]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc (32 : ℝ) ^ α ≤ (32 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
        _ = 32 := Real.rpow_one _
    have x1 : ∀ m : ℕ, (L : ℝ) / 32 ≤ m → Real.exp (-c * m) ≤ y := fun m hm ↦
      Real.exp_le_exp.2 (by nlinarith)
    have x2 : Real.exp (-(c * (R : ℝ) ^ α)) ≤ y := Real.exp_le_exp.2 (by nlinarith)
    have hCP : 0 ≤ C * (Fintype.card 𝔼 + 1) * (1 + |φ|) := by positivity
    have k1' := k1.trans (mul_le_mul_of_nonneg_left (add_le_add (x1 _ hRL') x2) hCP)
    have k2' := k2.trans (mul_le_mul_of_nonneg_left (add_le_add (x1 _ hRL) x2) hCP)
    have k3 := (norm_sub_le _ _).trans (add_le_add k2' k1')
    rw [sub_sub_sub_cancel_left] at k3
    have k4 : Complex.exp (-(φ * (m + m' : ℝ)) * Complex.I) - Complex.exp (-(φ * m') * Complex.I) =
        (Complex.exp (-(φ * m) * Complex.I) - 1) * Complex.exp (-(φ * m') * Complex.I) := by
      rw [sub_mul, one_mul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [k4, norm_mul, hexp1, mul_one] at k3
    refine k3.trans ?_
    have h5 : 0 ≤ 2 * Real.exp (c / 32 * 16) * (((Fintype.card 𝔼 : ℝ) + 1) * (1 + |φ|)) * y := by
      positivity
    calc _ = 4 * C * (Fintype.card 𝔼 + 1) * (1 + |φ|) * y := by ring
      _ ≤ 4 * C * (Fintype.card 𝔼 + 1) * (1 + |φ|) * y +
          2 * Real.exp (c / 32 * 16) * (((Fintype.card 𝔼 : ℝ) + 1) * (1 + |φ|)) * y := by linarith
      _ = _ := by ring

end System

end ChargeEnds

end LGT

end
