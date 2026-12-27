/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballDispersion
import LGTLean.Models.YangMills.LatticeResolvent
import LGTLean.Reduction.BandResolvent

/-!
# The band of glueballs as an isolated band of the self-adjoint Hamiltonian

Let `H` be the self-adjoint Hamiltonian of the pure gauge theory of a compact group on a torus, for
one coupling `β` at strong coupling, and let `c` be the electric energy of the defining
representation. The states of one glueball are an isolated band of `H - E_0 - 4 a c` in the sense of
`LGT.IsIsolatedBand` (`LGT.YangMills.IsLinkBasis.IsCovariantBand.isIsolatedBand`). The projection of
the created state `tr U_p Ω` on the band, for the ground state `Ω` among all states, is up to a
phase that of `tr U_p Ψ_0` (`LGT.YangMills.IsLinkBasis.IsCovariantBand.exists_split`).
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}
  {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q] {dir : Q → Directions D} {ori : Q → Bool}
  {β : ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}
  {U : UnitaryFlow ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ)}

/-- The identification of the states of a lattice with the functions of the links. -/
def linkEquiv (o : κ) (V E : Type*) : ℓ²((V → Unit) × (E → κ), ℂ) ≃ₗᵢ[ℂ] ConfigL2 E κ :=
  LinearIsometryEquiv.ofSurjective (linkFunctions o V E) (linkFunctions_surjective o V E)

theorem linkEquiv_apply (o : κ) (V E : Type*) (f : ℓ²((V → Unit) × (E → κ), ℂ)) :
    linkEquiv o V E f = linkFunctions o V E f := rfl

theorem linkFunctions_symm (o : κ) (V E : Type*) (f : ConfigL2 E κ) :
    linkFunctions o V E ((linkEquiv o V E).symm f) = f := (linkEquiv o V E).apply_symm_apply f

/-- The gap of the band of glueballs, from the energy `E_0 + 4 a c`. -/
def bandGap (a c g : ℝ) : ℝ := a * min (4 * c) (g / 2)

/-- **The states of one glueball are an isolated band** of `H - E_0 - 4 a c` in the gauge-invariant
states. -/
theorem IsLinkBasis.IsCovariantBand.isIsolatedBand
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) (ha : 0 < a) (hc : 0 < c)
    (hg : 0 < g) (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2)
    (hUH : IsGeneratedBy (pureBasis b (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)) U
      (pureHamiltonian T (hypercubicTorus L D) (fun _ ↦ a) (hypercubicSquares L D) fun _ ↦ β)) :
    IsIsolatedBand ((U.rotate (E 0)).rotate (4 * a * c)).generator
      ((invariantLinks b (hypercubicTorus L D)).comap
        (linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)).toLinearMap)
      (fun j ↦ (linkEquiv o (Fin D → ZMod L) _).symm (Ψ j)) (fun j ↦ E j - E 0 - 4 * a * c) (K * θ)
      (bandGap a c g) := by
  have hG : 0 < min (4 * c) (g / 2) := lt_min (by positivity) (by positivity)
  refine ⟨h.orthonormal.comp_linearIsometryEquiv _, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_,
    (mul_pos ha hG).le, fun x y hxy hx hj ↦ ?_⟩
  · refine (hb.mem_rotate_graph_iff (hypercubicSquares L D) (fun _ ↦ β) hUH _ _).2 fun k ↦ ?_
    rw [map_smul, linkFunctions_symm, h.eigen j k]
    change ((E j - E 0 - 4 * a * c : ℝ) : ℂ) * Ψ j k = _
    push_cast
    ring
  · change linkFunctions o _ _ ((linkEquiv o _ _).symm (Ψ j)) ∈
      invariantLinks b (hypercubicTorus L D)
    rw [linkFunctions_symm]
    exact h.mem_invariantLinks j
  · exact h.energy _ (Fin.succ_ne_zero j)
  · rw [sub_self, zero_sub, abs_neg, abs_of_pos (by positivity), bandGap, mul_comm]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le).trans_eq (by ring)
  · have h1 := (hb.mem_rotate_graph_iff (hypercubicSquares L D) (fun _ ↦ β) hUH _ _).1 hxy
    set x' := linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D) x with hx'
    set y' := linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D) y with hy'
    have h2 := h.gap x' hx (y' + ((E 0 + 4 * a * c : ℝ) : ℂ) • x') (fun k ↦ by
      change y' k + ((E 0 + 4 * a * c : ℝ) : ℂ) * x' k = _
      rw [h1, sub_add_cancel]) fun j ↦ by
        rw [← hj j, hx', ← linkEquiv_apply, ← (linkEquiv o _ _).inner_map_map,
          LinearIsometryEquiv.apply_symm_apply]
    have h3 : ⟪x', y'⟫_ℂ = ⟪x, y⟫_ℂ := (linkFunctions o _ _).inner_map_map x y
    have h4 : ‖x'‖ = ‖x‖ := (linkFunctions o _ _).norm_map x
    have h5 : (⟪x', ((E 0 + 4 * a * c : ℝ) : ℂ) • x'⟫_ℂ).re = (E 0 + 4 * a * c) * ‖x‖ ^ 2 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul, h4]
      norm_cast
    rw [inner_add_right, Complex.add_re, h5, h3, h4] at h2
    have h6 : bandGap a c g ≤ (1 - K * (θ / a)) * (a * (4 * c + g)) - 4 * a * c := by
      have h7 : a * min (4 * c) (g / 2) ≤ a * (g / 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le
      have h8 := mul_le_mul_of_nonneg_left hsm ha.le
      rw [bandGap]
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖x‖)
    linarith

/-- The span of the band in the states of the lattice. -/
theorem IsLinkBasis.IsCovariantBand.symm_mem_bandSpan
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    {w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ} (hw : w ∈ Submodule.span ℂ (Set.range Φ)) :
    (linkEquiv o (Fin D → ZMod L) _).symm w ∈
      bandSpan fun j ↦ (linkEquiv o (Fin D → ZMod L) _).symm (Ψ j) := by
  rw [h.span_eq] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, rfl⟩ := hw
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add w w' _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul r w _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

/-- The states of one glueball are gauge invariant. -/
theorem IsLinkBasis.IsCovariantBand.span_le
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    Submodule.span ℂ (Set.range Φ) ≤ invariantLinks b (hypercubicTorus L D) := by
  rw [h.span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, rfl⟩
  exact h.mem_invariantLinks _

/-- A plaquette maps gauge-invariant states to gauge-invariant states. -/
theorem IsLinkBasis.loopOperator_mem_invariantLinks [μ.IsMulLeftInvariant]
    (hb : IsLinkBasis μ hD hU T b ev o c) (p : PlaquetteIndex L D) (s : Bool)
    {ψ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ} (hψ : ψ ∈ invariantLinks b (hypercubicTorus L D)) :
    hb.loopOperator (orientedSteps p s) ψ ∈ invariantLinks b (hypercubicTorus L D) := by
  classical
  have h0 : ∀ z : ℂ, hb.magneticOperator z (hypercubicSquares L D p).2.steps ψ ∈
      invariantLinks b (hypercubicTorus L D) := fun z ↦ mem_invariantLinks.2 fun g ↦
    (DFunLike.congr_fun (commute_linksGaugeL2_magneticOperator hb g z
      (hypercubicSquares L D p)).eq ψ).trans
        (congrArg (hb.magneticOperator z (hypercubicSquares L D p).2.steps)
          (mem_invariantLinks.1 hψ g))
  rw [hb.loopOperator_orientedSteps]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h0 1) (Submodule.smul_mem _ _ (h0 _)))

/-- A plaquette of the infinite lattice, in one of the orientations, as an operator on a torus. -/
theorem IsLinkBasis.linkFunctions_latticeOperator_orientedSteps
    (hb : IsLinkBasis μ hD hU T b ev o c) {𝔼 : Type*} [DecidableEq 𝔼]
    (η : (Fin D → ZMod L) × Fin D ↪ 𝔼) (p : PlaquetteIndex L D) (s : Bool)
    (f : ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ)) :
    linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D) (latticeOperator o
      (Fin D → ZMod L) η (hb.loopOperator ((orientedSteps p s).map (Prod.map η id))) f) =
        hb.loopOperator (orientedSteps p s) (linkFunctions o (Fin D → ZMod L) _ f) := by
  cases s
  · exact hb.linkFunctions_latticeOperator_loop η (hypercubicSquares L D p).2 f
  · have h1 := hb.linkFunctions_latticeOperator_loop η (hypercubicSquares L D p).2.reverse f
    rw [Lattice.Path.steps_reverse] at h1
    exact h1

/-- **The created states of a lattice and their projections on the band.** Let `Ω` be a state whose
function is `z Ψ_0`, and let `g'` be the projection of `tr U_p Ψ_0` on the band, with
`y = (H - E_0 - 4 a c) g'`. Then `z g'`, as a state of the lattice, is the part in the band of the
operator `tr U_p` of the infinite lattice on `Ω`, and `H - E_0 - 4 a c` maps it to `z y`. -/
theorem IsLinkBasis.IsCovariantBand.exists_split [μ.IsMulLeftInvariant]
    (h : hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hUH : IsGeneratedBy (pureBasis b (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)) U
      (pureHamiltonian T (hypercubicTorus L D) (fun _ ↦ a) (hypercubicSquares L D) fun _ ↦ β))
    {𝔼 : Type*} [DecidableEq 𝔼] (η : (Fin D → ZMod L) × Fin D ↪ 𝔼)
    {Ω : ℓ²(((Fin D → ZMod L) → Unit) × ((Fin D → ZMod L) × Fin D → κ), ℂ)} {z : ℂ}
    (hΩ : linkFunctions o (Fin D → ZMod L) _ Ω = z • Ψ 0) (p : (Fin D → ZMod L) × Q)
    {g' y : ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hg : g' ∈ Submodule.span ℂ (Set.range Φ)) (hy : y ∈ Submodule.span ℂ (Set.range Φ))
    (hgo : ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps (p.1, dir p.2) (ori p.2)) (Ψ 0) - g'⟫_ℂ = 0)
    (hgy : ∀ x, y x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * g' x + (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps) g' x -
        ((E 0 + 4 * a * c : ℝ) : ℂ) * g' x) :
    z • (linkEquiv o (Fin D → ZMod L) _).symm g' ∈
        bandSpan (fun j ↦ (linkEquiv o (Fin D → ZMod L) _).symm (Ψ j)) ∧
      z • (linkEquiv o (Fin D → ZMod L) _).symm y ∈
        bandSpan (fun j ↦ (linkEquiv o (Fin D → ZMod L) _).symm (Ψ j)) ∧
      latticeOperator o (Fin D → ZMod L) η (hb.loopOperator
          ((orientedSteps (p.1, dir p.2) (ori p.2)).map (Prod.map η id))) Ω -
            z • (linkEquiv o (Fin D → ZMod L) _).symm g' ∈
        (invariantLinks b (hypercubicTorus L D)).comap
          (linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)).toLinearMap ⊓
            (bandSpan fun j ↦ (linkEquiv o (Fin D → ZMod L) _).symm (Ψ j))ᗮ ∧
      (z • (linkEquiv o (Fin D → ZMod L) _).symm g', z • (linkEquiv o (Fin D → ZMod L) _).symm y) ∈
        ((U.rotate (E 0)).rotate (4 * a * c)).generator.graph := by
  refine ⟨Submodule.smul_mem _ _ (h.symm_mem_bandSpan hg),
    Submodule.smul_mem _ _ (h.symm_mem_bandSpan hy), ?_, ?_⟩
  · -- the function of the difference
    have h1 : linkFunctions o (Fin D → ZMod L) _ (latticeOperator o (Fin D → ZMod L) η
        (hb.loopOperator ((orientedSteps (p.1, dir p.2) (ori p.2)).map (Prod.map η id))) Ω -
          z • (linkEquiv o (Fin D → ZMod L) _).symm g') =
            z • (hb.loopOperator (orientedSteps (p.1, dir p.2) (ori p.2)) (Ψ 0) - g') := by
      rw [map_sub, map_smul, linkFunctions_symm, hb.linkFunctions_latticeOperator_orientedSteps, hΩ,
        map_smul, smul_sub]
    refine ⟨?_, (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_⟩
    · change linkFunctions o (Fin D → ZMod L) _ _ ∈ invariantLinks b (hypercubicTorus L D)
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (hb.loopOperator_mem_invariantLinks _ _ (h.mem_invariantLinks 0)) (h.span_le hg))
    · rw [← (linkFunctions o (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)).inner_map_map, h1,
        inner_smul_right]
      refine mul_eq_zero_of_right _ (hgo _ ?_)
      rw [h.span_eq]
      induction hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        rw [linkFunctions_symm]
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add w w' _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
      | smul r w _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
  · refine (((U.rotate (E 0)).rotate (4 * a * c)).generator.graph).smul_mem z
      ((hb.mem_rotate_graph_iff (hypercubicSquares L D) (fun _ ↦ β) hUH _ _).2 fun k ↦ ?_)
    rw [linkFunctions_symm, linkFunctions_symm]
    exact hgy k

end YangMills

end LGT

end
