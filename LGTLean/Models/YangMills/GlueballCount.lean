/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballMomentum
import LGTLean.Reduction.BlochGrid
import LGTLean.Reduction.EigenstateCount

/-!
# Counting the glueball levels in an energy window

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

An eigenvalue of `t(k)` at a momentum `k` of the torus is the energy of a gauge-invariant eigenstate
on which the translations act by the corresponding character (`HasMomentumLevel`). Since states with
different characters are orthogonal, if `t(k)` has an eigenvalue in a set `s` for `n` different
momenta, at least `n` of the levels `E_1, …, E_m`, counted with multiplicity, lie in `s`.

Let `F(k)` be an eigenvalue of `t(k)` for every real `k`, with the Lipschitz constant `H > 0` and
`F(π, …, π) - F(0) ≥ 4 δ`. Then every window of width `w ≥ 4 π H / L` in `[e₀ + δ, e₀ + 3 δ]`, where
`e₀ = F(0)`, contains at least

  `(δ / (4 π H))^(D-1) · (w / (8 π H)) · L^D`

levels, a fixed fraction of the volume.

## Main definitions

* `LGT.YangMills.IsLinkBasis.HasWindowCount`: the lower bound on the number of levels.

## Main results

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.card_le_of_momenta`: counting by momenta.
* `LGT.YangMills.IsLinkBasis.IsCovariantBand.hasWindowCount`: the bound for a dispersing eigenvalue.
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

/-- An eigenvalue `e` of `t(k)` at a momentum `k` of the torus, with the character `χ`, is the
energy of a normalized gauge-invariant eigenstate in the band on which the translations act by
`χ`. -/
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

/-- Let normalized vectors `w_j` satisfy `T_v w_j = λ_v χ_j(-v) w_j` for all translations `T_v`,
with common phases `λ_v`. If the vectors with equal characters are orthogonal, then all of them are
orthonormal. -/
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

/-- If a set `s` of energies contains for every character of a finite family of distinct characters
the energy of an eigenstate of the band with this character, then at least as many of the levels
`E_1, …, E_m`, with multiplicity, lie in `s`. -/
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

/-- There is a level `e₀` at momentum zero such that every window `[u, u + w]` inside
`[e₀ + δ, e₀ + 3 δ]` with `L w ≥ 4 π H` contains the energies of eigenstates with `n` different
characters, where `n ≥ (δ / (4 π H))^(D-1) (w / (8 π H)) L^D`. Hence at least `n` of the levels
`E_1, …, E_m` lie in the window. -/
def IsLinkBasis.HasWindowCount (hb : IsLinkBasis μ hD hU T b ev o c)
    (β : Plane D → ℂ) (a : ℝ)
    (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (E : Fin (m + 1) → ℝ) (lam : (Fin D → ZMod L) → ℂ) (δ H : ℝ) : Prop :=
  ∃ e₀, hb.HasMomentumLevel β a Ψ lam 1 e₀ ∧
    ∀ u w : ℝ, e₀ + δ ≤ u → u + w ≤ e₀ + 3 * δ → 4 * Real.pi * H ≤ L * w →
      ∃ (n : ℕ) (χ : Fin n ↪ AddChar (Fin D → ZMod L) ℂ),
        (δ / (4 * Real.pi * H)) ^ (D - 1) * (w / (8 * Real.pi * H)) * (L : ℝ) ^ D ≤ n ∧
        n ≤ {i : Fin m | E i.succ ∈ Set.Icc u (u + w)}.ncard ∧
        ∀ j, ∃ e ∈ Set.Icc u (u + w), hb.HasMomentumLevel β a Ψ lam (χ j) e

/-- One eigenvalue `F(k)` of `t(k)`, for every real `k`, with the Lipschitz constant `H` and
`F(π, …, π) - F(0) ≥ 4 δ`, gives the lower bound on the number of levels in windows, even if it
crosses other eigenvalues. -/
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

/-- The count for the whole interval: if the bound holds with `δ = o' r` and `H = V r`, and
`L o' ≥ 2 π V`, then at least `(o' / (4 π V))^D L^D` levels lie in `[e₀ + o' r, e₀ + 3 o' r]`. -/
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
