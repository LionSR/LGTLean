/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballMomentum
import LGTLean.Reduction.BlochGrid
import LGTLean.Reduction.EigenstateCount

/-!
# Counting physical levels by distinct momenta

Each character of translations whose Bloch matrix has an energy in
a given set supplies one physical state in that set. Even when the
energies coincide, the states are orthogonal. We count the entries
of the original finite list of energies with multiplicity.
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

/-- A root of the Bloch polynomial at a torus momentum supplies a
normalised gauge invariant eigenstate of that energy. -/
theorem IsLinkBasis.IsCovariantBand.hasMomentumLevel [DecidableEq Q]
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ ν, χ (Pi.single ν 1) = Complex.exp (Complex.I * k ν))
    {e : ℝ} (he : (e : ℂ) ∈ spectrum ℂ (blochMatrix t fun ν ↦ k ν)) :
    hb.HasMomentumLevel β a Ψ lam χ e := by
  obtain ⟨w, f, hw, hs, hm, heig, -, hroot⟩ := h.exists_momentum_basis hk
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, hroot, Multiset.mem_map] at he
  obtain ⟨i, -, hi⟩ := he
  obtain ⟨hx, hy⟩ := (hs (w i)).1 (Submodule.subset_span (Set.mem_range_self i))
  rw [← Complex.ofReal_injective hi]
  exact ⟨w i, hw.1 i, hm i, hx, hy, heig i⟩

/-- For translation eigenvectors with a common vacuum phase,
only vectors with the same character need an orthogonality check. -/
theorem orthonormal_of_characters {J : Type*}
    (χ : J → AddChar (Fin D → ZMod L) ℂ)
    {w : J → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hl : ∀ v, ‖lam v‖ = 1) (hw : ∀ j, ‖w j‖ = 1)
    (hs : ∀ ⦃i j⦄, i ≠ j → χ i = χ j → ⟪w i, w j⟫_ℂ = 0)
    (ht : ∀ j v, relabelL2 (torusLinkShift v) (w j) = (lam v * χ j (-v)) • w j) :
    Orthonormal ℂ w := by
  refine ⟨hw, fun i j hij ↦ ?_⟩
  by_contra hn
  apply hn
  apply hs hij
  apply DFunLike.ext
  intro v
  have he := inner_relabelL2 (torusLinkShift (-v)) (w i) (w j)
  rw [ht, ht, neg_neg, inner_smul_left, inner_smul_right, ← mul_assoc] at he
  have h₁ := mul_right_cancel₀ hn (he.trans (one_mul _).symm)
  have h₂ : starRingEnd ℂ (lam (-v) * χ i v) * (lam (-v) * χ i v) = 1 := by
    rw [Complex.conj_mul', norm_mul, hl, AddChar.norm_apply]
    norm_num
  have hl' : lam (-v) ≠ 0 := norm_ne_zero_iff.1 (by rw [hl]; norm_num)
  have hs : starRingEnd ℂ (lam (-v) * χ i v) ≠ 0 := left_ne_zero_of_mul_eq_one h₂
  exact mul_left_cancel₀ hl' (mul_left_cancel₀ hs (h₂.trans h₁.symm))

/-- **Distinct translation characters count with multiplicity.**
The set of allowed energies need not be an interval. -/
theorem IsLinkBasis.IsCovariantBand.card_le_of_momenta
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam)
    {J : Type*} [Fintype J] (χ : J ↪ AddChar (Fin D → ZMod L) ℂ)
    {s : Set ℝ} (he : ∀ j, ∃ e ∈ s, hb.HasMomentumLevel β a Ψ lam (χ j) e) :
    Fintype.card J ≤ {i : Fin m | E i.succ ∈ s}.ncard := by
  classical
  choose e hs hlev using he
  choose w hw hm hspan ht heig using hlev
  have ho := orthonormal_of_characters χ h.norm_phase hw
    (fun _ _ hij he ↦ (hij (χ.injective he)).elim) ht
  rw [← Set.fintypeCard_eq_ncard]
  let d : (((Fin D → ZMod L) × Fin D) → κ) → ℂ := fun x ↦ ((∑ r, a * ev (x r) : ℝ) : ℂ)
  let M : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ :=
    ∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps
  have hΨe : ∀ (i : Fin m) (x : ((Fin D → ZMod L) × Fin D) → κ),
      d x * Ψ i.succ x + M (Ψ i.succ) x = (E i.succ : ℂ) * Ψ i.succ x := fun i ↦ h.eigen i.succ
  have hwe : ∀ (j : J) (x : ((Fin D → ZMod L) × Fin D) → κ),
      d x * w j x + M (w j) x = (e j : ℂ) * w j x := heig
  refine card_le_of_mem_span_eigen (Ψ := fun i : Fin m ↦ Ψ i.succ)
    (E := fun i : Fin m ↦ (E i.succ : ℂ))
    (s := {i : Fin m | E i.succ ∈ s})
    (ε := fun j ↦ (e j : ℂ)) (d := d) (T := M)
    (h.orthonormal.comp _ (Fin.succ_injective m)) hΨe ho hspan hwe (fun j i hi ↦ ?_)
  change E i.succ ∈ s
  rw [Complex.ofReal_injective hi]
  exact hs j

/-- A quantitative count of physical levels relative to a fixed level
at rest. The window can be chosen after the anchor energy. The
cardinality counts entries of the band list, including repetitions. -/
def IsLinkBasis.HasWindowCount (hb : IsLinkBasis μ hD hU T b ev o c)
    (β : Directions D → ℂ) (a : ℝ)
    (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (E : Fin (m + 1) → ℝ) (lam : (Fin D → ZMod L) → ℂ) (δ H : ℝ) : Prop :=
  ∃ e₀, hb.HasMomentumLevel β a Ψ lam 1 e₀ ∧
    ∀ u w : ℝ, e₀ + δ ≤ u → u + w ≤ e₀ + 3 * δ → 4 * Real.pi * H ≤ L * w →
      ∃ (n : ℕ) (χ : Fin n ↪ AddChar (Fin D → ZMod L) ℂ),
        (δ / (4 * Real.pi * H)) ^ (D - 1) * (w / (8 * Real.pi * H)) * (L : ℝ) ^ D ≤ n ∧
        n ≤ {i : Fin m | E i.succ ∈ Set.Icc u (u + w)}.ncard ∧
        ∀ j, ∃ e ∈ Set.Icc u (u + w), hb.HasMomentumLevel β a Ψ lam (χ j) e

/-- One dispersive energy suffices for the count, even if it crosses other levels. -/
theorem IsLinkBasis.IsCovariantBand.hasWindowCount [DecidableEq Q] [NeZero D]
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam)
    {F : (Fin D → ℝ) → ℝ} (hF : ∀ k, (F k : ℂ) ∈ spectrum ℂ (blochMatrix t fun ν ↦ k ν))
    {H δ : ℝ} (hH : 0 < H) (hl : ∀ p q, |F p - F q| ≤ H * dist p q)
    (hr : 4 * δ ≤ F (fun _ ↦ Real.pi) - F 0) :
    hb.HasWindowCount β a Ψ E lam δ H := by
  refine ⟨F 0, h.hasMomentumLevel (fun _ ↦ by simp) (hF 0), fun u w hu hv hw ↦ ?_⟩
  obtain ⟨n, χ, hn, hχ⟩ := exists_many_grid_momenta hH hl hr hu hv hw
  have he (j) : ∃ e ∈ Set.Icc u (u + w), hb.HasMomentumLevel β a Ψ lam (χ j) e := by
    obtain ⟨k, hk, hp⟩ := hχ j
    exact ⟨F k, hk, h.hasMomentumLevel hp (hF k)⟩
  exact ⟨n, χ, hn, by simpa only [Fintype.card_fin] using h.card_le_of_momenta χ he, he⟩

/-- A fixed fraction of the volume fits in the full interval as
soon as `L o ≥ 2π V`. Here `r` is the energy scale. -/
theorem IsLinkBasis.HasWindowCount.full_interval [NeZero D] {o' V r : ℝ}
    (h : hb.HasWindowCount β a Ψ E lam (o' * r) (V * r))
    (hr : 0 < r) (hV : 0 < V) (hL : 2 * Real.pi * V ≤ L * o') :
    ∃ e₀, hb.HasMomentumLevel β a Ψ lam 1 e₀ ∧
      (o' / (4 * Real.pi * V)) ^ D * (L : ℝ) ^ D ≤
        ({i : Fin m | E i.succ ∈ Set.Icc (e₀ + o' * r) (e₀ + 3 * (o' * r))}.ncard : ℝ) := by
  obtain ⟨e₀, he₀, hh⟩ := h
  have hw : 4 * Real.pi * (V * r) ≤ L * (2 * (o' * r)) := by
    linarith only [mul_le_mul_of_nonneg_right hL hr.le]
  obtain ⟨n, -, hn, hc, -⟩ := hh _ _ le_rfl (le_of_eq (by ring)) hw
  have hd : D - 1 + 1 = D := Nat.sub_add_cancel (NeZero.pos D)
  refine ⟨e₀, he₀, ?_⟩
  rw [show e₀ + o' * r + 2 * (o' * r) = e₀ + 3 * (o' * r) by ring] at hc
  refine le_trans ?_ ((Nat.cast_le (α := ℝ)).2 hc)
  rw [show o' * r / (4 * Real.pi * (V * r)) = o' / (4 * Real.pi * V) by field_simp,
    show 2 * (o' * r) / (8 * Real.pi * (V * r)) = o' / (4 * Real.pi * V) by
      field_simp
      ring, ← pow_succ, hd] at hn
  exact hn

end LGT.YangMills
