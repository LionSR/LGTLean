/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballCount
import LGTLean.Reduction.MomentumCenter
import LGTLean.Reduction.EigenstateList

/-!
# The levels of the glueball band as eigenvalues on the momentum grid

*Setting.* On the torus `(ℤ/L)^D` let `H = a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, for a compact gauge
group, act on the square-summable functions of the labels of the links, for an eigenbasis of `E²` on
one link with the gap `c` (`IsLinkBasis`). `IsLinkBasis.IsCovariantBand` (`GlueballDispersion.lean`)
describes the lowest levels at strong coupling: a vacuum `Ψ_0` of energy `E_0`; orthonormal
gauge-invariant eigenvectors `Ψ_1, …, Ψ_m`, the band of one glueball, with
`|E_k - E_0 - 4 a c| ≤ K θ`; no other gauge-invariant state below `E_0 + (1 - K θ / a) a (4 c + g)`;
and an orthonormal basis `Φ_{x,q}` of the band, permuted by the translations, in which `H` has the
matrix `t`. The index `q ∈ Q` gives the plane and the orientation of a plaquette, and
`t(k) = blochMatrix t k` is the `Q × Q` matrix of `H` at the momentum `k`. Here the coupling `β` may
depend on the plane of the plaquette.

At real `k` the matrix `t(k) - E_0` is Hermitian; its eigenvalues in nonincreasing order are
`orderedLevels k j`. For every function `f : ℝ → ℝ`,

  `∑_{i=1}^m f(E_i - E_0) = ∑_p ∑_j f(orderedLevels k_p j)`,

where `k_p = 2 π p / L`, `p ∈ {0, …, L - 1}^D`, runs through the momenta of the torus. The same
holds for the representatives of the momenta centred at zero. Hence the levels of the band are, with
multiplicity, the eigenvalues of `t(k) - E_0` at all momenta of the torus.

## Main definitions

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.orderedLevels`: the ordered eigenvalues.

## Main results

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.sum_eq_grid`,
  `LGT.YangMills.IsLinkBasis.IsCovariantBand.sum_eq_centered`: the formula for the two grids.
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
  {dir : Q → Plane D} {ori : Q → Bool}
  {β : Plane D → ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}

variable [DecidableEq Q]

/-- The matrix `t(k) - E_0` is Hermitian at real momenta `k`. -/
theorem IsLinkBasis.IsCovariantBand.isHermitian_excitation
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (k : Fin D → ℝ) :
    (blochMatrix t (fun i ↦ k i) - (E 0 : ℂ) • 1).IsHermitian :=
  (isHermitian_blochMatrix h.isHermitian h.shift_matrix fun _ ↦ Complex.ofReal_im _).sub
    (Matrix.isHermitian_one.smul (Complex.conj_ofReal (E 0)))

/-- The eigenvalues of `t(k) - E_0`, the energies above the vacuum at the momentum `k`, in
nonincreasing order and with multiplicity. -/
def IsLinkBasis.IsCovariantBand.orderedLevels
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (k : Fin D → ℝ) :
    Fin (Fintype.card Q) → ℝ :=
  (h.isHermitian_excitation k).eigenvalues₀

/-- Let the momenta `k_p`, `p ∈ {0, …, L - 1}^D`, represent distinct characters of the torus. Then
`∑_i f(E_i - E_0) = ∑_p ∑_j f(orderedLevels k_p j)` for every function `f`, the sum on the left
being over the levels of the band. -/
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

/-- The sum of `f(E_i - E_0)` over the levels of the band is the sum of `f` over the eigenvalues of
`t(k) - E_0` at the momenta `k ∈ (2π / L) {0, …, L - 1}^D`. -/
theorem IsLinkBasis.IsCovariantBand.sum_eq_grid
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (f : ℝ → ℝ) :
    ∑ i : Fin m, f (E i.succ - E 0) =
      ∑ p : Fin D → Fin L, ∑ i, f (h.orderedLevels (gridMomentum p) i) :=
  h.sum_eq_grid_of_phase gridCharacterFin_phase f

/-- The sum of `f(E_i - E_0)` over the levels of the band is the sum of `f` over the eigenvalues of
`t(k) - E_0` at the representatives of the momenta centred at zero. -/
theorem IsLinkBasis.IsCovariantBand.sum_eq_centered
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) (f : ℝ → ℝ) :
    ∑ i : Fin m, f (E i.succ - E 0) =
      ∑ p : Fin D → Fin L, ∑ i, f (h.orderedLevels (centeredMomentum p) i) :=
  h.sum_eq_grid_of_phase centeredCharacter_phase f

end LGT.YangMills
