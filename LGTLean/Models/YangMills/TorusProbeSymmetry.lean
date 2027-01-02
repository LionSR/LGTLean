/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.OrientedBandSymmetry
import LGTLean.Models.YangMills.GlueballProjections
import LGTLean.Models.YangMills.GlueballProbes
import LGTLean.Models.YangMills.TorusTranslations

/-!
# Time correlations of oriented plaquettes on a torus

On the torus `(ℤ/L)^D` with one real coupling `β` of all plaquettes let `Ω` be the vacuum, of energy
`E_0`, and let the trace of an oriented plaquette `p` create the vector `f_p = tr U_p Ω`
(`torusExcitation`). Let `W(s)` be the time evolution `e^{-i s H}`, with the energies measured from
`E_0 + 4 a c`, the centre of the glueball band at strong coupling (`IsCovariantBand`,
`GlueballDispersion.lean`). For every permutation `σ` of the axes and every translation `v`, acting
on oriented plaquettes by `π`,

  `⟨W(s) f_p, W(r) f_q⟩ = ⟨W(s) f_{π p}, W(r) f_{π q}⟩`,

and `⟨W(s) f_p, W(r) f_p⟩` is the same for all oriented plaquettes `p`, independently of the
position, the plane and the orientation.

Translations and permutations of the axes are symmetries of `H` under which the vacuum is multiplied
by a phase, which cancels in the scalar product, and they act transitively on the oriented
plaquettes. No reflection is used.

## Main results

* `LGT.YangMills.exists_axisOrientedPair_eq`: transitivity on the oriented planes.
* `LGT.YangMills.IsLinkBasis.IsCovariantBand.torus_probe_covariance`,
  `LGT.YangMills.IsLinkBasis.IsCovariantBand.torus_probe_inner`: the two statements on correlations.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ}

private theorem perm_two {i j k l : Fin D} (h : i ≠ j) (h' : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin D), σ i = k ∧ σ j = l := by
  let τ := Equiv.swap i k
  have he : τ i = k := Equiv.swap_apply_left _ _
  have hn : k ≠ τ j := fun eq ↦ h (τ.injective (he.trans eq))
  exact ⟨τ.trans (Equiv.swap (τ j) l),
    by rw [Equiv.trans_apply, he, Equiv.swap_apply_of_ne_of_ne hn h'],
    Equiv.swap_apply_left _ _⟩

/-- The permutations of the axes act transitively on the pairs of a coordinate plane and an
orientation. -/
theorem exists_axisOrientedPair_eq (p q : Plane D × Bool) :
    ∃ σ : Equiv.Perm (Fin D), axisOrientedPair σ p = q := by
  obtain ⟨⟨⟨i, j⟩, h⟩, s⟩ := p
  obtain ⟨⟨⟨k, l⟩, h'⟩, r⟩ := q
  dsimp only at h h'
  by_cases hs : s = r
  · obtain ⟨σ, hi, hj⟩ := perm_two h.ne h'.ne
    refine ⟨σ, ?_⟩
    change (axisPair σ _, axisSign σ _ s) = _
    simp [axisPair, axisSign, hi, hj, h', hs]
  · obtain ⟨σ, hi, hj⟩ := perm_two h.ne h'.ne'
    refine ⟨σ, ?_⟩
    change (axisPair σ _, axisSign σ _ s) = _
    have hsr : (!s) = r := (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ hs
    simp [axisPair, axisSign, hi, hj, h'.not_gt, hsr]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {μ : Measure G} {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {c : ℝ} {β : ℂ} {a θ K g : ℝ}
  {ι : Type*} {d : ι → Type*} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)}
  {C : ι → ℝ} {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b (fun k ↦ C k.1) o c}
  [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)} {E : Fin (m + 1) → ℝ}
  {Φ : OrientedIndex L D → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
  {t : Matrix (OrientedIndex L D) (OrientedIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}
  {Ω : ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → Σ J, d J × d J), ℂ)}
  {U : UnitaryFlow ℓ²(((Fin D → ZMod L) → Unit) ×
    ((Fin D → ZMod L) × Fin D → Σ J, d J × d J), ℂ)} {z : ℂ}

variable (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ β) a θ K g Ψ E Φ t lam)
  (hΩ : linkFunctions o (Fin D → ZMod L) _ Ω = z • Ψ 0)
  (hU₀ : IsGeneratedBy (pureBasis b (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)) U
    (pureHamiltonian T (hypercubicTorus L D) (fun _ ↦ a) (hypercubicSquares L D) fun _ ↦ β))

omit [μ.IsMulLeftInvariant] in
include h hΩ hU₀ in
private theorem torus_inner (σ : Equiv.Perm ((Fin D → ZMod L) × Fin D))
    (π : Equiv.Perm (OrientedIndex L D))
    (hE : IsEnergySymmetry (fun x ↦ ∑ e, a * C (x e).1) (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps)
      (invariantLinks b (hypercubicTorus L D)) (relabelL2 σ))
    (hπ : ∀ i : OrientedIndex L D,
      (orientedSteps (i.1, i.2.1) i.2.2).map (Prod.map σ id) =
        orientedSteps ((π i).1, (π i).2.1) (π i).2.2)
    (i j : OrientedIndex L D) (s r : ℝ) :
    let W := (U.rotate (E 0)).rotate (4 * a * c)
    let f := hb.torusExcitation Prod.fst Prod.snd Ω
    ⟪W s (f i), W r (f j)⟫_ℂ = ⟪W s (f (π i)), W r (f (π j))⟫_ℂ := by
  intro W f
  let S := latticeRelabel (κ := Σ J, d J × d J) (Fin D → ZMod L) σ
  have hc : ∀ τ x, S (W τ x) = W τ (S x) := by
    refine UnitaryFlow.apply_comm_of_mapsTo (B := S.toContinuousLinearMap) ?_
    intro x y hxy
    simp only [W, UnitaryFlow.mem_generatorGraph_iff_generator, hb.mem_rotate_graph_iff _ _ hU₀]
      at hxy ⊢
    rw [← map_smul]
    let d₀ := (((E 0 + 4 * a * c : ℝ) : ℂ))
    let J := linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)
    have h₁ := hE.energy (J x) (J (Complex.I • y) + d₀ • J x) fun k ↦ by
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact eq_sub_iff_add_eq.mp (hxy k)
    intro k
    simp only [S, LinearIsometry.coe_toContinuousLinearMap, linkFunctions_latticeRelabel]
    have h₂ := h₁ k
    rw [map_add, map_smul _ d₀, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul] at h₂
    exact eq_sub_iff_add_eq.mpr h₂
  have hL (p : OrientedIndex L D) w :
      relabelL2 σ (hb.loopOperator (orientedSteps (p.1, p.2.1) p.2.2) w) =
        hb.loopOperator (orientedSteps ((π p).1, (π p).2.1) (π p).2.2) (relabelL2 σ w) := by
    have e := DFunLike.congr_fun (hb.relabelL2_loopOperator σ
      (orientedSteps (p.1, p.2.1) p.2.2)) w
    rw [hπ] at e
    exact e
  obtain ⟨u, hu, he, -⟩ := h.symmetry (relabelL2 σ) π hE hL
  have hf (p) : S (f p) = u • f (π p) := by
    apply (linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)).injective
    simp only [S, f, IsLinkBasis.torusExcitation, IsLinkBasis.torusLoop,
      linkFunctions_latticeRelabel, map_smul, hb.linkFunctions_latticeOperator_orientedSteps, hΩ]
    rw [hL, he, map_smul, smul_comm]
  rw [← S.inner_map_map, hc, hc, hf, hf, map_smul, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, Complex.conj_mul', hu, Complex.ofReal_one, one_pow, one_mul]

include h hΩ hU₀

/-- For a real coupling the correlation `⟨W(s) tr U_i Ω, W(r) tr U_j Ω⟩` at the times `s, r` does
not change if both oriented plaquettes are moved by the same permutation of the axes and the same
translation. -/
theorem IsLinkBasis.IsCovariantBand.torus_probe_covariance (hβ : star β = β)
    (σ : Equiv.Perm (Fin D)) (v : Fin D → ZMod L)
    (i j : OrientedIndex L D) (s r : ℝ) :
    let π : OrientedIndex L D → OrientedIndex L D :=
      fun p ↦ (axisSites L σ p.1 + v, axisOrientedPair σ p.2)
    let W := (U.rotate (E 0)).rotate (4 * a * c)
    let f := hb.torusExcitation Prod.fst Prod.snd Ω
    ⟪W s (f i), W r (f j)⟫_ℂ = ⟪W s (f (π i)), W r (f (π j))⟫_ℂ := by
  let τ := (axisSites L σ).prodCongr (axisOrientedPair σ)
  let ρ := (Equiv.addRight v).prodCongr (Equiv.refl (Plane D × Bool))
  have h₁ := torus_inner h hΩ hU₀ (axisLinks L σ) τ
    (hb.oriented_axis_symmetry hβ a σ)
    (fun p ↦ oriented_axes_steps σ (p.1, p.2.1) p.2.2) i j s r
  have h₂ := torus_inner h hΩ hU₀ (torusLinkShift v) ρ
    ⟨inner_relabelL2 _, fun w hw ↦ relabelL2_torusLinkShift_mem hb v hw,
      fun w z hz ↦ hb.relabelL2_energy (β := fun _ ↦ β) (a := a) v w z hz⟩
    (fun p ↦ (orientedSteps_plaquetteShift v (p.1, p.2.1) p.2.2).symm) (τ i) (τ j) s r
  exact h₁.trans h₂

/-- For a real coupling the correlation `⟨W(s) tr U_p Ω, W(r) tr U_p Ω⟩` is the same for all
oriented plaquettes `p`. -/
theorem IsLinkBasis.IsCovariantBand.torus_probe_inner (hβ : star β = β)
    (p q : OrientedIndex L D) (s r : ℝ) :
    let W := (U.rotate (E 0)).rotate (4 * a * c)
    let f := hb.torusExcitation Prod.fst Prod.snd Ω
    ⟪W s (f p), W r (f p)⟫_ℂ = ⟪W s (f q), W r (f q)⟫_ℂ := by
  obtain ⟨σ, hσ⟩ := exists_axisOrientedPair_eq p.2 q.2
  have e := h.torus_probe_covariance hΩ hU₀ hβ σ (q.1 - axisSites L σ p.1) p p s r
  simpa only [add_sub_cancel, hσ, Prod.mk.eta] using e

end LGT.YangMills
