/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.AxisPermutation
import LGTLean.Models.YangMills.FieldConjugation
import LGTLean.Models.YangMills.WaveConjugation
import LGTLean.Models.YangMills.PlaquettePotential

/-!
# Symmetries of a covariant band with oriented plaquettes

Axis permutations can reverse the orientation chosen for a plaquette.
Both orientations occur in the band, so this gives an action on the
indices of its basis. For a real magnetic coefficient, charge conjugation
also acts by simultaneous reversal.

Suppose an involutive endomorphism of the group gives the dual of the
defining representation. Composing its action on the fields with complex
conjugation of the wave function gives an antiunitary operator that
commutes with each oriented trace. This makes the matrix of the band real.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ} [NeZero L]

omit [NeZero L] in
/-- Each permutation of the axes induces a permutation of the oriented squares. -/
theorem exists_oriented_axis_permutation (σ : Equiv.Perm (Fin D)) :
    ∃ π : Equiv.Perm ((Fin D → ZMod L) × Directions D × Bool),
      (∀ i, ((π i).1, (π i).2.1) = axisPlaquettes L σ (i.1, i.2.1)) ∧
      ∀ i, (orientedSteps (i.1, i.2.1) i.2.2).map (Prod.map (axisLinks L σ) id) =
        orientedSteps ((π i).1, (π i).2.1) (π i).2.2 := by
  have H : ∀ p : PlaquetteIndex L D, ∃ e : Equiv.Perm Bool, ∀ s,
      (orientedSteps p s).map (Prod.map (axisLinks L σ) id) =
        orientedSteps (axisPlaquettes L σ p) (e s) := by
    intro p
    rcases steps_axisPlaquettes σ p with h | h
    · refine ⟨Equiv.refl _, ?_⟩
      intro s
      cases s <;> simp [orientedSteps, ← reverseSteps_map, h]
    · refine ⟨Equiv.boolNot, ?_⟩
      intro s
      cases s <;> simp [orientedSteps, ← reverseSteps_map, h, reverseSteps_reverseSteps]
  choose e he using H
  let f : PlaquetteIndex L D × Bool ≃ (Fin D → ZMod L) × Directions D × Bool :=
    Equiv.prodAssoc _ _ _
  exact ⟨f.symm.trans ((Equiv.prodShear (axisPlaquettes L σ) e).trans f), fun _ ↦ rfl,
    fun i ↦ he (i.1, i.2.1) i.2.2⟩

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D₀ : G →* Matrix n n ℂ}
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
    {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D₀} {κ : Type*}
    {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    {hb : IsLinkBasis μ hD hU T b ev o c}
    {β : ℂ} {a θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- For constant real coupling the Hamiltonian commutes with the axis permutations. -/
theorem IsLinkBasis.oriented_axis_symmetry (hb : IsLinkBasis μ hD hU T b ev o c)
    (hβ : star β = β) (a : ℝ) (σ : Equiv.Perm (Fin D)) :
    IsEnergySymmetry (fun x ↦ ∑ e, a * ev (x e)) (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps)
      (invariantLinks b (hypercubicTorus L D)) (relabelL2 (axisLinks L σ)) := by
  refine ⟨inner_relabelL2 _, fun w hw ↦ relabelL2_mem_invariantLinks hb (axisLinks L σ)
    (σ := axisSites L σ) (src_axisLinks σ) (dst_axisLinks σ) hw, fun w z hz x ↦ ?_⟩
  have h1 : relabelL2 (axisLinks L σ) ((∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps) w) =
        (∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps)
          (relabelL2 (axisLinks L σ) w) := by
    rw [_root_.sum_apply, _root_.sum_apply, map_sum, ← Equiv.sum_comp (axisPlaquettes L σ)
      fun p ↦ hb.magneticOperator β (hypercubicSquares L D p).2.steps
        (relabelL2 (axisLinks L σ) w)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h2 := DFunLike.congr_fun (hb.relabelL2_magneticOperator (axisLinks L σ) β
      (hypercubicSquares L D p).2.steps) w
    rcases steps_axisPlaquettes σ p with hp | hp
    · rw [hp] at h2
      exact h2
    · let l := (hypercubicSquares L D (axisPlaquettes L σ p)).2.steps
      have h3 : hb.magneticOperator β (reverseSteps l) = hb.magneticOperator β l := by
        rw [IsLinkBasis.magneticOperator, IsLinkBasis.magneticOperator,
          reverseSteps_reverseSteps, hβ, add_comm]
      rw [hp, h3] at h2
      exact h2
  rw [← h1, relabelL2_apply, relabelL2_apply, relabelL2_apply, hz]
  congr 3
  exact Equiv.sum_comp (axisLinks L σ) fun e ↦ a * ev (x e)

/-- Axis covariance, allowing for the exchange of a trace and its conjugate. -/
theorem IsLinkBasis.IsCovariantBand.exists_oriented_axis_matrix (hβ : star β = β)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (σ : Equiv.Perm (Fin D)) :
    ∃ π : Equiv.Perm ((Fin D → ZMod L) × Directions D × Bool),
      (∀ i, ((π i).1, (π i).2.1) = axisPlaquettes L σ (i.1, i.2.1)) ∧
      ∀ i j, t (π i) (π j) = t i j := by
  obtain ⟨π, hπ, hπ'⟩ := exists_oriented_axis_permutation (L := L) σ
  have hsym := hb.oriented_axis_symmetry hβ a σ (L := L)
  obtain ⟨_, -, -, -, ht⟩ := h.symmetry (relabelL2 (axisLinks L σ)) π hsym fun i w ↦ by
    have h1 := DFunLike.congr_fun (hb.relabelL2_loopOperator (axisLinks L σ)
      (orientedSteps (i.1, i.2.1) i.2.2)) w
    rw [hπ'] at h1
    exact h1
  exact ⟨π, hπ, ht⟩

omit [NeZero L] [μ.IsMulLeftInvariant] in
private theorem oriented_loop_conjugate
    (hb : IsLinkBasis μ hD hU T b ev o c)
    {J : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →ₗ⋆[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hJ : ∀ (z : ℂ) (p : PlaquetteIndex L D) ψ,
      J (hb.magneticOperator z (hypercubicSquares L D p).2.steps ψ) =
        hb.magneticOperator z (hypercubicSquares L D p).2.steps (J ψ))
    (p : PlaquetteIndex L D) (s : Bool) ψ :
    J (hb.loopOperator (orientedSteps p s) ψ) =
      hb.loopOperator (orientedSteps p (!s)) (J ψ) := by
  rw [hb.loopOperator_orientedSteps, hb.loopOperator_orientedSteps]
  cases s <;> simp only [_root_.smul_apply, _root_.add_apply,
    map_smulₛₗ, map_add, hJ, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
    ite_true, map_div₀, map_one, map_ofNat, map_neg, Complex.conj_I, neg_neg]

/-- Composing the conjugation of the field with conjugation of the wave function
preserves both orientations separately. The covariant matrix is therefore real. -/
theorem IsLinkBasis.IsCovariantBand.im_eq_zero_oriented [DecidableEq ι]
    {θ₀ : G →* G} (hθ : Continuous θ₀) (hs : Function.Surjective θ₀)
    (hinv : ∀ g, θ₀ (θ₀ g) = g) (hd : IsDualHom D₀ θ₀) (hinj : Function.Injective D₀)
    (hT : IsColourBasis T) (hβ : star β = β)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∀ i j, (t i j).im = 0 := by
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨C, hC⟩ := hb.exists_isFieldConjugation hinj (hypercubicTorus L D) hθ hs
  have hCs := hC.isEnergySymmetry hθ hs hd hT a (β := fun _ ↦ β) (fun _ ↦ hβ)
  have hCC := hC.apply_apply hθ hs hinv
  have hCl := hC.loopOperator hθ hs hd
  obtain ⟨J, hJ, hact⟩ := hC
  obtain ⟨hW, hE, hB⟩ := hb.waveConj_symmetry hT (hypercubicTorus L D) hJ
  have hCW : ∀ ψ, C (waveConj J ψ) = waveConj J (C ψ) := fun ψ ↦ by
    refine J.injective (Lp.ext ?_)
    have hm := measurePreserving_mapConfig (μ := μ) (E := (Fin D → ZMod L) × Fin D) hθ hs
    filter_upwards [hact (waveConj J ψ), hm.quasiMeasurePreserving.ae
      (coeFn_waveConj (J := J) ψ), coeFn_waveConj (J := J) (C ψ), hact ψ] with u h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have hL : ∀ (z : ℂ) (p : PlaquetteIndex L D) ψ,
      waveConj J (hb.magneticOperator z (hypercubicSquares L D p).2.steps ψ) =
        hb.magneticOperator z (hypercubicSquares L D p).2.steps (waveConj J ψ) := by
    intro z p ψ
    simpa only [Finset.univ_unique, Finset.sum_singleton] using
      hB (fun _ : Unit ↦ z) (fun _ ↦ hypercubicSquares L D p) ψ
  let W := (C.toLinearMap.comp (waveConj J))
  have hW' : ∀ ψ, W ψ = C (waveConj J ψ) := fun _ ↦ rfl
  refine h.im_eq_zero_of_conj W (fun u w ↦ ?_) (fun w ↦ ?_)
    (fun w hw ↦ hCs.mem _ (hW w hw)) (fun w z hz ↦ ?_) (fun z q w ↦ ?_)
  · rw [hW', hW', hCs.inner, inner_waveConj]
  · rw [hW', hW', ← hCW, hCC, waveConj_waveConj]
  · refine hCs.energy _ _ fun k ↦ ?_
    have h1 := hE (fun _ ↦ a) w (z - (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps) w) (fun x ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]) k
    rw [map_sub, hB (fun _ : PlaquetteIndex L D ↦ β) (hypercubicSquares L D) w,
      lp.coeFn_sub, Pi.sub_apply] at h1
    exact sub_eq_iff_eq_add.1 h1
  · rw [hW', hW', oriented_loop_conjugate hb hL, hCl, Bool.not_not]

end LGT.YangMills
