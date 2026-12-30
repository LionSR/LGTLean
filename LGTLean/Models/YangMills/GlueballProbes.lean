/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballPlaneWaves
import LGTLean.Models.YangMills.TorusClustering
import LGTLean.Net.LocalFrame

/-!
# The centered plaquette probes detect local states uniformly

A plaquette probe is the state created by the trace of a Wilson loop with its vacuum
mean subtracted. The subtraction leaves its overlaps on the excited band unchanged
and removes the disconnected term from its Gram matrix. The correlation bound on the
unprojected loops now gives a Bessel bound on the entire Hilbert space and a summable
majorant for the squared overlaps of any fixed local state.
-/

open Filter ManyBody MeasureTheory Topology LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

variable {L D : ℕ} {Q : Type*}

/-- The torus label at a fixed position of the infinite lattice. -/
def plaquettePosition (L : ℕ) (k : (Fin D → ℤ) × Q) : (Fin D → ZMod L) × Q :=
  (torusPoint L k.1, k.2)

/-- The representative of a plaquette, chosen near the origin of the infinite lattice. -/
def plaquetteLabel (p : (Fin D → ZMod L) × Q) : (Fin D → ℤ) × Q :=
  (minRep (p.1 - torusPoint L 0), p.2)

theorem plaquettePosition_label [NeZero L] (p : (Fin D → ZMod L) × Q) :
    plaquettePosition L (plaquetteLabel p) = p := by
  simp [plaquettePosition, plaquetteLabel, torusPoint_minRep]

theorem eventually_plaquetteLabel_position {I : Type*} {l : Filter I}
    {P : I → ℕ} [∀ i, NeZero (P i)] (hP : Tendsto P l atTop) (k : (Fin D → ℤ) × Q) :
    ∀ᶠ i in l, plaquetteLabel (plaquettePosition (P i) k) = k := by
  rcases k with ⟨z, q⟩
  filter_upwards [eventually_mem_range_minRep hP z] with i hi
  obtain ⟨w, hw⟩ := hi
  subst z
  simp [plaquettePosition, plaquetteLabel, torusPoint_minRep]

private theorem summable_probe [Finite Q] (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Summable fun k : (Fin D → ℤ) × Q ↦ C * Real.exp (-(a * intNorm k.1)) := by
  let := Fintype.ofFinite Q
  simpa using ((summable_exp_neg_intNorm (D := D) ha).mul_of_nonneg
    (hasSum_fintype (fun _ : Q ↦ (1 : ℝ))).summable (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ zero_le_one)).mul_left C

/-- The origin of the torus box may move with the period. A fixed local observable
remains within a fixed radius of the point representing zero. -/
private theorem eventually_torusSupport {I : Type*} {l : Filter I} {P : I → ℕ}
    [∀ i, NeZero (P i)] (hP : Tendsto P l atTop) (A : Finset (IntLink D)) :
    ∃ s : ℕ, ∀ᶠ i in l, TorusSupport (torusLinkEmb (torusCorner (P i) D) (P i))
      (torusPoint (P i) 0) s A := by
  let r := fun t : IntLink D ↦ Finset.univ.sup fun j ↦ (t.1 j).natAbs
  refine ⟨A.sup r, ?_⟩
  filter_upwards [(Finset.eventually_all A).2 fun t _ ↦
    eventually_inBox_torusCorner hP t.1 0] with i hi
  intro t ht
  refine ⟨(torusPoint (P i) t.1, t.2), Prod.ext (funext (torusCorner_add_val (hi t ht))) rfl,
    fun j ↦ ?_⟩
  refine (ZMod.natAbs_min_of_le_div_two (P i) _ (t.1 j) ?_
    (ZMod.natAbs_valMinAbs_le _)).trans ((Finset.le_sup
      (f := fun j ↦ (t.1 j).natAbs) (Finset.mem_univ j)).trans (Finset.le_sup (f := r) ht))
  simp [torusPoint]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c a : ℝ} {β : ℂ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (dir : Q → Directions D) (ori : Q → Bool)

variable [NeZero L]

/-- A plaquette trace on the links of the box representing the torus. -/
def IsLinkBasis.torusLoop (p : (Fin D → ZMod L) × Q) :=
  hb.loopOperator ((orientedSteps (p.1, dir p.2) (ori p.2)).map
    (Prod.map (torusLinkEmb (torusCorner L D) L) id))

theorem IsLinkBasis.torusLoop_mem (p : (Fin D → ZMod L) × Q) :
    hb.torusLoop dir ori p ∈ (configNet (IntLink D) κ).region
      ((hypercubicSquares L D (p.1, dir p.2)).2.links.map
        (torusLinkEmb (torusCorner L D) L)) := by
  refine hb.loopOperator_mem fun t ht ↦ ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact Finset.mem_map_of_mem _ ((mem_map_fst_orientedSteps _ (ori p.2) u.1).1
    (List.mem_map_of_mem hu))

/-- The unprojected Wilson excitation. -/
def IsLinkBasis.torusExcitation
    (Ω : ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ))
    (p : (Fin D → ZMod L) × Q) :=
  latticeOperator o (Fin D → ZMod L) (torusLinkEmb (torusCorner L D) L)
    (hb.torusLoop dir ori p) Ω

variable {I : Type*} {l : Filter I} {P : I → ℕ} [∀ i, NeZero (P i)] [∀ i, Fact (1 < P i)]
  {Ω : ∀ i, ℓ²(((Fin D → ZMod (P i)) → Unit) × ((Fin D → ZMod (P i)) × Fin D → κ), ℂ)}
  {E₀ : I → ℝ} (hs : IsUniformStrongCoupling (Fintype.card n) D c a β (1 / 2))
  (hΩ : ∀ i, IsGroundVector (pureBasis b (Fin D → ZMod (P i)) ((Fin D → ZMod (P i)) × Fin D))
    (pureHamiltonian T (hypercubicTorus (P i) D) (fun _ ↦ a) (hypercubicSquares (P i) D)
      fun _ ↦ β) (E₀ i) (Ω i))

include hs hΩ

/-- **Uniform Bessel bound on the unprojected centered plaquette probes.** -/
theorem IsLinkBasis.exists_torusExcitation_bound [Fintype Q] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (w : ℓ²(((Fin D → ZMod (P i)) → Unit) ×
      ((Fin D → ZMod (P i)) × Fin D → κ), ℂ)),
      ∑ p, ‖⟪centeredVector (Ω i) (hb.torusExcitation dir ori (Ω i) p), w⟫_ℂ‖ ^ 2 ≤
        C * ‖w‖ ^ 2 := by
  classical
  let r := (Fintype.card n : ℝ)
  let C := torusClusterBound 4 4 1 1 r r
  have hC : 0 ≤ C := torusClusterBound_nonneg _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let b₀ := fun k : (Fin D → ℤ) × Q ↦ C * Real.exp (-(1 / 2 * intNorm k.1))
  have hb₀ : Summable b₀ := summable_probe _ (by norm_num)
  have h₀ : 0 ≤ ∑' k, b₀ k := tsum_nonneg fun _ ↦ mul_nonneg hC (Real.exp_pos _).le
  refine ⟨_, h₀, fun i w ↦ LocalFrame.sum_sq_le h₀ (fun u ↦ ?_) w⟩
  let f := fun p ↦ centeredVector (Ω i) (hb.torusExcitation dir ori (Ω i) p)
  have hrow : ∀ q, ∑ p, ‖⟪f q, f p⟫_ℂ‖ ≤ ∑' k, b₀ k := by
    intro q
    let ι := fun p : (Fin D → ZMod (P i)) × Q ↦ (minRep (p.1 - q.1), p.2)
    have hinj : Function.Injective ι := fun _ _ h ↦ Prod.ext
      (sub_left_inj.1 (minRep_injective (Prod.ext_iff.1 h).1)) (Prod.ext_iff.1 h).2
    refine (Finset.sum_le_sum (g := fun p ↦ b₀ (ι p)) fun p _ ↦ ?_).trans ?_
    · unfold f
      rw [norm_inner_symm, inner_centeredVector (hΩ i).norm_eq_one]
      have h := hb.norm_inner_centered_le hs (hΩ i)
        (torusSupport_plaquette _ (p.1, dir p.2)) (torusSupport_plaquette _ (q.1, dir q.2))
        (hb.torusLoop_mem dir ori p) (hb.torusLoop_mem dir ori q)
        (hb.norm_loopOperator_le _) (hb.norm_loopOperator_le _)
      rw [Finset.card_map, Finset.card_map, card_links_hypercubicSquares,
        card_links_hypercubicSquares] at h
      exact h
    · rw [← Finset.sum_image hinj.injOn]
      exact hb₀.sum_le_tsum _ (fun _ _ ↦ mul_nonneg hC (Real.exp_pos _).le)
  have h := abs_norm_sum_sq_sub_le (g := f) (z := 0) (k := fun p q ↦ ‖⟪f p, f q⟫_ℂ‖)
    (fun p q ↦ by simp) (fun p q ↦ norm_inner_symm _ _) hrow u
  simpa using h

/-- **Uniform summability on local vectors.** Only the support and norm of the local
observable enter the majorant. -/
theorem IsLinkBasis.exists_torusExcitation_majorant [Finite Q]
    (hP : Tendsto P l atTop) (X : localOperators D κ) :
    ∃ b₀ : (Fin D → ℤ) × Q → ℝ, Summable b₀ ∧ (∀ k, 0 ≤ b₀ k) ∧
      ∀ᶠ i in l, ∀ p, ‖⟪centeredVector (Ω i) (hb.torusExcitation dir ori (Ω i) p),
        torusVector o P Ω i X⟫_ℂ‖ ^ 2 ≤ b₀ (plaquetteLabel p) := by
  obtain ⟨A, hX⟩ := mem_localOperators.1 X.property
  obtain ⟨s, hs'⟩ := eventually_torusSupport hP A
  let C := torusClusterBound 4 A.card 1 s (Fintype.card n) ‖X.val‖
  refine ⟨fun k ↦ C ^ 2 * Real.exp (-(1 * intNorm k.1)),
    summable_probe _ one_pos, fun _ ↦ by positivity, ?_⟩
  filter_upwards [hs'] with i hi p
  have h := hb.norm_inner_centered_le hs (hΩ i) (torusSupport_plaquette _ (p.1, dir p.2)) hi
    (hb.torusLoop_mem dir ori p) hX (hb.norm_loopOperator_le _) le_rfl
  rw [Finset.card_map, card_links_hypercubicSquares] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (le_of_eq ?_)
  change (C * Real.exp (-(1 / 2 * intNorm (plaquetteLabel p).1))) ^ 2 = _
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  ring_nf

end LGT.YangMills

end
