/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.PackingBound

/-!
# A relative magnetic bound by deleting a plaquette cover

Choose a set `A` of links meeting every nonempty plaquette. At strong
coupling every physical min–max value, relative to the pure vacuum, pays
at least `1 - δ/g` times the electric energy *off* `A` of some physical
electric configuration. Here `g` is a common lower bound on the energy
of a nonvacuum link and `δ` is quadratic in the plaquette strength.

Thus one can delete all electric terms on `A` in the lower bound. The
state still obeys Gauss' law on the full graph. In particular the bound
is useful whenever one can choose the cover to preserve the entire
minimum electric cost. No assumption on the dimension of that minimum
space is needed. The argument works for arbitrary static matter and
nonuniform link and plaquette weights.
-/

open Matrix ManyBody MeasureTheory Finset LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

private theorem cover_loss {g δ t u s b : ℝ} (hg : 0 < g) (hd : δ ∈ Set.Icc 0 (g / 2))
    (hb : 0 ≤ b) (he : g * s ≤ t) (hu : u + g * b ≤ t) :
    (1 - δ / g) * u ≤ t - (δ * s + g / 2 * b) := by
  have hr := div_nonneg hd.1 hg.le
  have h := mul_le_mul_of_nonneg_left he hr
  rw [← mul_assoc, div_mul_cancel₀ _ hg.ne'] at h
  have hr' : 0 ≤ 1 - δ / g := sub_nonneg.mpr ((div_le_one hg).mpr (by linarith [hd.2]))
  calc
    _ ≤ (1 - δ / g) * (t - g * b) :=
      mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hu) hr'
    _ = t - δ / g * t - (g - δ) * b := by
      rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hg.ne']
      ring
    _ ≤ _ := by linarith only [h, mul_le_mul_of_nonneg_right hd.2 hb]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {κM : V → Type*} [∀ v, Fintype (κM v)] {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  {P : Type*} [Fintype P]
  {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
  {C c g Δ v : ℝ} {k d : ℕ}

/-- **Delete a plaquette cover at quadratic relative cost.** The defining
Casimir `C` may differ from the one-link gap `c`. The lower bound `g`
on the weighted gap can always be taken to be `Δ`. -/
theorem exists_physicalLinkEnergies_of_cover
    (hD : Continuous D) (hU : ∀ z, D z ∈ unitaryGroup n ℂ)
    (hT : IsColourBasis T) (hc : HasLinkGap T c)
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1) (h₀ : C ≠ 0)
    (hp : ∀ i, (plaq i).2.links.card = (plaq i).2.length)
    (A : E → Prop) [DecidablePred A]
    (hA : ∀ i, (plaq i).2.links.Nonempty → ∃ e ∈ (plaq i).2.links, A e)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d)
    (hg : 0 < g) (hprice : ∀ e, g ≤ a e * c)
    (hsmall : 4 * k * d * dressingError v k d ≤ g)
    {m : ℕ} (hne : (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
      (system Λ matter).physical m).Nonempty) :
    let δ := packingError g Δ (dressingError v k d) k d
    ∃ ξ ∈ physicalLinkEnergies Λ matter T,
      (1 - δ / g) * (∑ e ∈ univ.filter fun e ↦ ¬A e, a e * ξ e) ≤
        minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) (system Λ matter).physical m -
          vacuumEnergy Λ T μ a plaq β := by
  intro δ
  let B := fun J : Finset E ↦ J.filter A
  have hcut {l : ℕ} {T' : Fin l → lieAlgebra D} (h : IsColourBasis T') :
      IsCutoffError Λ matter T' μ hD hU a plaq β Δ v k d
        (fun J ↦ δ * J.card + g / 2 * (B J).card) := by
    refine isCutoffError_quadratic ((hT.sum_mul_self_eq_sum h).trans hC) h₀ hp
      (M := fun i ↦ B (plaq i).2.links) (fun i ↦ ⟨filter_subset _ _, ?_⟩) B ?_ ?_
      hs hg hsmall
    · intro hi
      obtain ⟨e, he, he'⟩ := hA i hi
      exact ⟨e, mem_filter.mpr ⟨he, he'⟩⟩
    · exact fun _ _ h e he ↦ mem_filter.mpr ⟨h he, (mem_filter.mp he).2⟩
    · exact fun _ _ _ e he hn heq ↦ hn (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, ne_of_eq_of_ne heq h₀⟩, (mem_filter.mp he).2⟩)
  obtain ⟨ξ, hξ, hb⟩ := exists_physicalLinkEnergies_minMaxValue_of_cutoffError
    hD hU hT hc hs hcut hne
  have hlink (e : E) : ξ e = 0 ∨ c ≤ ξ e := by
    obtain ⟨_, _, _, hev, _, hgap⟩ := exists_spectral_basis_of_hasLinkGap hD hU hT hc
    obtain ⟨_, _, j, _, rfl⟩ := exists_repr_of_mem_physicalLinkEnergies bM hev hξ
    exact hgap (j.2 e)
  have he (s : Finset E) : g * (s.filter fun e ↦ ξ e ≠ 0).card ≤ ∑ e ∈ s, a e * ξ e := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun e _ ↦ ?_
    split
    next hn =>
      have ha := pos_of_mul_pos_left (hg.trans_le (hprice e)) hc.pos.le
      exact (hprice e).trans (mul_le_mul_of_nonneg_left ((hlink e).resolve_left hn) ha.le)
    next hn => simp [not_ne_iff.mp hn]
  let J := univ.filter fun e ↦ ξ e ≠ 0
  have hB := he (univ.filter A)
  rw [show (univ.filter A).filter (fun e ↦ ξ e ≠ 0) = B J by
    ext e; simp [J, B, and_comm]] at hB
  have hu := (add_le_add_left hB (∑ e ∈ univ.filter fun e ↦ ¬A e, a e * ξ e)).trans_eq
    (sum_filter_add_sum_filter_not univ A (fun e ↦ a e * ξ e))
  rw [add_comm] at hu
  refine ⟨ξ, hξ, (cover_loss hg (hs.packingError_mem_Icc hg hsmall)
    (Nat.cast_nonneg _) (he univ) hu).trans ?_⟩
  linarith only [(abs_le.mp hb).1]

end LGT.YangMills

