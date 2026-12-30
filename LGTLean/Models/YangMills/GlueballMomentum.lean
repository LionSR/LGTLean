/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballDispersion
import LGTLean.Reduction.BlochBasis
import LGTLean.Reduction.BlochNearest

/-!
# Physical glueball energies at fixed momentum

For the dispersion problem of `mission.yaml`, the characteristic roots of
the Bloch matrix count the energies of an orthonormal basis of the whole
momentum space in the band, including multiplicity. The momentum is taken
relative to that of the vacuum. This holds for every covariant band and
allows different magnetic coefficients in different planes.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}
  {L D : ℕ} [NeZero L] {Q : Type*} [Fintype Q]
  {dir : Q → Directions D} {ori : Q → Bool}
  {β : Directions D → ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- **A complete set of simultaneous eigenstates at a given momentum.**
The plane wave with coefficients `χ(x)` acquires the factor `χ(-v)` under
translation by `v`, in addition to the phase of the vacuum. -/
theorem IsLinkBasis.IsCovariantBand.exists_momentum_basis [DecidableEq Q]
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ ν, χ (Pi.single ν 1) = Complex.exp (Complex.I * k ν)) :
    ∃ (w : Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (e : Q → ℝ),
      Orthonormal ℂ w ∧
      (∀ u, u ∈ Submodule.span ℂ (Set.range w) ↔
        u ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ) ∧
          ∀ v, relabelL2 (torusLinkShift v) u = (lam v * χ (-v)) • u) ∧
      (∀ i, w i ∈ invariantLinks b (hypercubicTorus L D)) ∧
      (∀ i x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * w i x +
        (∑ p : PlaquetteIndex L D,
          hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (w i) x =
            e i * w i x) ∧
      (∀ i, ∃ j : Fin m, e i = E j.succ) ∧
      (blochMatrix t fun ν ↦ k ν).charpoly.roots =
        Multiset.map (fun i ↦ (e i : ℂ)) Finset.univ.val := by
  classical
  let W := fun q ↦ ∑ x, χ x • Φ (x, q)
  let A := blochMatrix t fun ν ↦ (k ν : ℂ)
  have hA : A.IsHermitian := isHermitian_blochMatrix h.isHermitian h.shift_matrix
    (fun _ ↦ Complex.ofReal_im _)
  have hV : (0 : ℝ) < Fintype.card (Fin D → ZMod L) := by positivity
  have hW (i j : Q) : ⟪W i, W j⟫_ℂ =
      if i = j then ((Fintype.card (Fin D → ZMod L) : ℝ) : ℂ) else 0 := by
    simpa [W] using inner_planeWave h.basis_orthonormal χ χ i j
  obtain ⟨w, hw, hspan, he⟩ := exists_eigenbasis_of_planeWaves
    (d := fun x ↦ ∑ e, a * ev (x e))
    (T := ∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) hA hV hW
    (fun j x ↦ by
      unfold A
      simp_rw [blochMatrix_eq_of_addChar _ hk]
      exact energy_planeWave h.basis_eigen h.shift_matrix χ j x)
  have hs (u : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :
      u ∈ Submodule.span ℂ (Set.range w) ↔
        u ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ) ∧
        ∀ v, relabelL2 (torusLinkShift v) u = (lam v * χ (-v)) • u := by
    rw [hspan, ← h.span_eq]
    exact mem_span_planeWave_iff h.basis_orthonormal
      (fun v ↦ inner_relabelL2 (torusLinkShift v)) h.norm_phase h.shift_basis χ u
  have hm (i : Q) : w i ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ) :=
    ((hs _).1 (Submodule.subset_span (Set.mem_range_self i))).1
  refine ⟨w, hA.eigenvalues, hw, hs, fun i ↦ ?_, he, fun i ↦ ?_,
    hA.roots_charpoly_eq_eigenvalues⟩
  · have hle : Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ) ≤
        invariantLinks b (hypercubicTorus L D) := by
      apply Submodule.span_le.2
      rintro _ ⟨j, rfl⟩
      exact h.mem_invariantLinks _
    exact hle (hm i)
  · obtain ⟨j, hj⟩ := exists_eq_of_mem_span (Ψ := fun j : Fin m ↦ Ψ j.succ)
      (E := fun j ↦ (E j.succ : ℂ)) (h.orthonormal.comp _ (Fin.succ_injective m))
      (fun j x ↦ h.eigen j.succ x) (hm i) (fun h0 ↦ by simpa [h0] using hw.1 i) (he i)
    exact ⟨j, by exact_mod_cast hj⟩

/-- A physical eigenstate in the first band with translation character
`χ` relative to the vacuum and energy `e`. -/
def IsLinkBasis.HasMomentumLevel (hb : IsLinkBasis μ hD hU T b ev o c)
    (β : Directions D → ℂ) (a : ℝ)
    (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (lam : (Fin D → ZMod L) → ℂ) (χ : AddChar (Fin D → ZMod L) ℂ) (e : ℝ) : Prop :=
  ∃ w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ,
    ‖w‖ = 1 ∧ w ∈ invariantLinks b (hypercubicTorus L D) ∧
    w ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ) ∧
    (∀ v, relabelL2 (torusLinkShift v) w = (lam v * χ (-v)) • w) ∧
    ∀ x, ((∑ r, a * ev (x r) : ℝ) : ℂ) * w x +
      (∑ p : PlaquetteIndex L D,
        hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) w x = e * w x

/-- The levels in the trace can be taken from the physical list `E`. -/
theorem IsLinkBasis.IsCovariantBand.exists_momentum_sum
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ ν, χ (Pi.single ν 1) = Complex.exp (Complex.I * k ν)) :
    ∃ j : Q → Fin m, (∀ i, hb.HasMomentumLevel β a Ψ lam χ (E (j i).succ)) ∧
      (blochMatrix t fun ν ↦ k ν).trace.re = ∑ i, E (j i).succ := by
  classical
  obtain ⟨w, e, hw, hs, hm, he, hj, hroot⟩ := h.exists_momentum_basis hk
  choose j hj using hj
  refine ⟨j, fun i ↦ ?_, (trace_re_eq_sum_of_roots hroot).trans
    (Finset.sum_congr rfl fun i _ ↦ hj i)⟩
  obtain ⟨hx, hy⟩ := (hs (w i)).1 (Submodule.subset_span (Set.mem_range_self i))
  rw [← hj i]
  exact ⟨w i, hw.1 i, hm i, hx, hy, he i⟩

/-- **Physical changes of energy between two momenta.** Some pair of
normalised eigenstates has energy difference at least the change in
the mean energy of the band. -/
theorem IsLinkBasis.IsCovariantBand.exists_momentum_difference [Nonempty Q]
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam)
    {χ χ' : AddChar (Fin D → ZMod L) ℂ} {k k' : Fin D → ℝ}
    (hk : ∀ ν, χ (Pi.single ν 1) = Complex.exp (Complex.I * k ν))
    (hk' : ∀ ν, χ' (Pi.single ν 1) = Complex.exp (Complex.I * k' ν)) :
    ∃ i j : Fin m, hb.HasMomentumLevel β a Ψ lam χ (E i.succ) ∧
      hb.HasMomentumLevel β a Ψ lam χ' (E j.succ) ∧
      (blochMatrix t fun ν ↦ k' ν).trace.re - (blochMatrix t fun ν ↦ k ν).trace.re ≤
        Fintype.card Q * (E j.succ - E i.succ) := by
  obtain ⟨i, hi, hsum⟩ := h.exists_momentum_sum hk
  obtain ⟨j, hj, hsum'⟩ := h.exists_momentum_sum hk'
  obtain ⟨p, hp⟩ := exists_le_card_mul_sub (a := fun q ↦ E (i q).succ)
    (b := fun q ↦ E (j q).succ)
  exact ⟨i p, j p, hi p, hj p, by rw [hsum', hsum]; exact hp⟩

end LGT.YangMills
