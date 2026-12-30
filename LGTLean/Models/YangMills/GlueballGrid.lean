/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballCount
import LGTLean.Reduction.MomentumCenter
import LGTLean.Reduction.EigenstateList

/-!
# The physical energy list on a finite torus

Sum any function of energy above the vacuum over the physical
band. The result is the sum over the full momentum grid of the
same function of the ordered Bloch energies, including repetitions.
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

variable [DecidableEq Q]

theorem IsLinkBasis.IsCovariantBand.isHermitian_excitation
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (k : Fin D → ℝ) :
    (blochMatrix t (fun i ↦ k i) - (E 0 : ℂ) • 1).IsHermitian :=
  (isHermitian_blochMatrix h.isHermitian h.shift_matrix fun _ ↦ Complex.ofReal_im _).sub
    (Matrix.isHermitian_one.smul (Complex.conj_ofReal (E 0)))

/-- The nonincreasing list of energies above the vacuum at a
momentum on a finite torus. -/
def IsLinkBasis.IsCovariantBand.orderedLevels
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (k : Fin D → ℝ) :
    Fin (Fintype.card Q) → ℝ :=
  (h.isHermitian_excitation k).eigenvalues₀

/-- Evaluate a test function on all excited entries of the
physical list. Each translation character contributes the
whole list of ordered eigenvalues of its Bloch matrix. -/
theorem IsLinkBasis.IsCovariantBand.sum_eq_grid_of_phase
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam)
    {k : (Fin D → Fin L) → Fin D → ℝ}
    {χ : (Fin D → Fin L) ↪ AddChar (Fin D → ZMod L) ℂ}
    (hk : ∀ p μ, χ p (Pi.single μ 1) = Complex.exp (Complex.I * k p μ)) (f : ℝ → ℝ) :
    ∑ i : Fin m, f (E i.succ - E 0) =
      ∑ p : Fin D → Fin L, ∑ i, f (h.orderedLevels (k p) i) := by
  classical
  choose w e hw hs _ heig _ hroot using fun p : Fin D → Fin L ↦
    h.exists_momentum_basis (hk p)
  let W := fun j : (Fin D → Fin L) × Q ↦ w j.1 j.2
  have ht (p : Fin D → Fin L) (i : Q) :=
    ((hs p _).1 (Submodule.subset_span (Set.mem_range_self i)))
  have ho : Orthonormal ℂ W := by
    refine orthonormal_of_characters (w := W) (lam := lam)
      (fun j ↦ χ j.1) h.norm_phase (fun j ↦ (hw j.1).1 j.2) ?_ ?_
    swap
    · exact fun ⟨p, i⟩ ↦ (ht p i).2
    rintro ⟨p, i⟩ ⟨q, j⟩ hn hpq
    have hp : p = q := χ.injective hpq
    subst q
    exact (hw p).2 (fun hij ↦ hn (Prod.ext rfl hij))
  have hc : Fintype.card (Fin m) = Fintype.card ((Fin D → Fin L) × Q) := by
    have hc := congrArg (fun S : Submodule ℂ _ ↦ Module.finrank ℂ S) h.span_eq
    have hΨ : Orthonormal ℂ (fun k : Fin m ↦ Ψ k.succ) :=
      h.orthonormal.comp _ (Fin.succ_injective m)
    rw [finrank_span_eq_card h.basis_orthonormal.linearIndependent,
      finrank_span_eq_card hΨ.linearIndependent] at hc
    simpa [Fintype.card_fun, ZMod.card] using hc.symm
  let d : (((Fin D → ZMod L) × Fin D) → κ) → ℂ := fun x ↦ ((∑ r, a * ev (x r) : ℝ) : ℂ)
  let M : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ :=
    ∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps
  have hΨe : ∀ (i : Fin m) (x : ((Fin D → ZMod L) × Fin D) → κ),
      d x * Ψ i.succ x + M (Ψ i.succ) x = (E i.succ : ℂ) * Ψ i.succ x := fun i ↦ h.eigen i.succ
  have hwe : ∀ (j : (Fin D → Fin L) × Q) (x : ((Fin D → ZMod L) × Fin D) → κ),
      d x * W j x + M (W j) x = (e j.1 j.2 : ℂ) * W j x := fun j ↦ heig j.1 j.2
  have hlist := energies_eq_of_mem_span_eigen (w := W)
    (Ψ := fun i : Fin m ↦ Ψ i.succ) (E := fun i : Fin m ↦ E i.succ)
    (e := fun j ↦ e j.1 j.2) (d := d) (T := M)
    hc (h.orthonormal.comp _ (Fin.succ_injective m)) hΨe ho (fun j ↦ (ht j.1 j.2).1) hwe
  have he := congrArg (Multiset.map (fun x ↦ f (x - E 0))) hlist
  rw [Multiset.map_map, Multiset.map_map] at he
  refine (congrArg Multiset.sum he).trans ?_
  change ∑ j : (Fin D → Fin L) × Q, f (e j.1 j.2 - E 0) = _
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun p _ ↦
    sum_shifted_of_roots (hroot p) (h.isHermitian_excitation (k p)) f

/-- The sum over the momentum grid with components in `[0,2π)`. -/
theorem IsLinkBasis.IsCovariantBand.sum_eq_grid
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (f : ℝ → ℝ) :
    ∑ i : Fin m, f (E i.succ - E 0) =
      ∑ p : Fin D → Fin L, ∑ i, f (h.orderedLevels (gridMomentum p) i) :=
  h.sum_eq_grid_of_phase gridCharacterFin_phase f

/-- The same sum over the centred momentum grid. -/
theorem IsLinkBasis.IsCovariantBand.sum_eq_centered
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (f : ℝ → ℝ) :
    ∑ i : Fin m, f (E i.succ - E 0) =
      ∑ p : Fin D → Fin L, ∑ i, f (h.orderedLevels (centeredMomentum p) i) :=
  h.sum_eq_grid_of_phase centeredCharacter_phase f

end LGT.YangMills
