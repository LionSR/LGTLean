/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupThermal
import LGTLean.Examples.SelectedVacuum
import LGTLean.Models.YangMills.SignedFermionEntropy
import LGTLean.Reduction.NearVacuumEntropy
import LGTLean.Reduction.SelectedHeights

/-!
# The entropy of a low state near a selected ground state, for a gauge theory with fermions

Let `H` be the Kogut–Susskind Hamiltonian of a compact matrix group with canonical fermions on a
finite lattice, on the untruncated link spaces, `h` a bounded local term, and `χ` a ground state of
`H + h` on the gauge-invariant states with a gap `Δ`.

* `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_filterVec_le`: **the entropy of every region in
  the vector `∫ f(t) e^{it(H - E₀)} χ dt` is at most `C (S + 1)`**, `S` the entropy of the region in
  `χ`. The constant depends on the bounds only, not on the lattice or the region.

This is `LGT.LocalCutoff.exists_signedEntropy_filterVec_le`. The exponential moments of the electric
fluxes in `χ` are bounded because of the gap (`LGT.LocalCutoff.exists_norm_exp_height_le`), and
`∑_l e^{-ev(l)}` is finite for every compact matrix group.
-/

open ManyBody MeasureTheory SpectralFilter Filter Topology LGT.FluxTail LGT.LocalCutoff
  LGT.ProductVacuum LGT.UniformTrotter
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions MatterSites MatterLattice

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
  (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (k : ℕ) {β₀ : ℝ}
  (hβ₀ : 0 ≤ β₀)

include hb hT in
/-- The partition function of the states of a link and of the matter is finite. -/
theorem IsLinkBasis.summable_exp_ev : Summable fun x : κ × m ↦ Real.exp (-ev x.1) := by
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT one_pos
  have h1 : Summable fun k ↦ Real.exp (-(1 * ev k)) :=
    summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) (hZ hb.haarInner_eq hb.casimir_eq)
  have h2 : Summable fun _ : m ↦ (1 : ℝ) := Summable.of_finite
  refine (h1.mul_of_nonneg h2 (fun _ ↦ (Real.exp_pos _).le) fun _ ↦ zero_le_one).congr fun x ↦ ?_
  rw [mul_one, one_mul]

include hb hT hTh hβ₀ in
/-- **The entropy of a low state near the ground state of `H + h`.** For all bounds there is a
constant `C₁ ≥ 0` with the following property. On a finite lattice with plaquettes let
`|β_p|, |t_e| ≤ β₀`, let the matter be canonical fermions, let every term have at most `k` links and
vertices, let at most `k` terms contain a given one, and let no plaquette contain a link twice. Let

* `h`, `‖h‖ ≤ J₀`, be a self-adjoint and even operator on at most `N₀` links and vertices `Y`, such
  that `h - c` connects only configurations with electric energies of at most `ε₁` in `Y`;
* the number of the links and vertices in `Y` and in the terms that are reached from `Y` in fewer
  than `R` steps be at most `g (R + 1)^ν`;
* `χ` be a normalized ground state of `H + h` on the gauge-invariant states with the gap `Δ`, in
  which the energy of every link exceeds `ε₂` with probability at most `1/4`.

Then for every `E₀` and every set `A` of vertices the entropy of the fermions at the vertices of `A`
and of the links that begin there in the vector `∫ f(t) e^{it(H - E₀)} χ dt` is at most
`C₁ (S(A; χ) + 1)`. The vector is not normalized; the entropy is `‖u‖²` times that of the normalized
vector. **The gap, the bound of the electric energies and the growth of the balls are
hypotheses.** -/
theorem IsLinkBasis.exists_fermionEntropy_filterVec_le {Δ w J₀ g : ℝ} (hΔ : 0 < Δ) (hw : 0 < w)
    (hJ₀ : 0 ≤ J₀) (hg : 0 ≤ g) (N₀ ν : ℕ) (ε₁ ε₂ : ℝ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Pq]
      [DecidableEq Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {qf : V → m → ℂ}
      {Y : Finset (E ⊕ V)} {h : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
      {c' : ℝ} {χ : ConfigL2 (E ⊕ V) (κ × m)} {E₁ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ qf →
      (∀ i, (fermionSites pl i).card ≤ k) →
      (∀ x, (Finset.univ.filter fun i ↦ x ∈ fermionSites pl i).card ≤ k) →
      (∀ p, ((pl p).2.steps.map Prod.fst).Nodup) → ∀ r : V ↪ ℕ,
      h ∈ (evenNet (E := E) κ qf μ₀ r).region Y → IsSelfAdjoint h → ‖h‖ ≤ J₀ → Y.card ≤ N₀ →
      (∀ x y, (h - (c' : ℂ) • 1) (ketL2 y) x ≠ 0 →
        (∀ s ∈ Y, ev (x s).1 ≤ ε₁) ∧ ∀ s ∈ Y, ev (y s).1 ≤ ε₁) →
      (∀ R, ((Y ∪ (ball (fermionSites pl) Y R).biUnion (fermionSites pl)).card : ℝ) ≤
        g * ((R : ℝ) + 1) ^ ν) →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t i + h) χ E₁ Δ →
      (∀ e, ‖cut {x : E ⊕ V → κ × m | ε₂ < ev (x (.inl e)).1} χ‖ ^ 2 ≤ 1 / 4) →
      ∀ (hTs : IsSelfAdjoint (∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t i)) (E₀ : ℝ) (A : Finset V),
        fermionEntropy Λ qf r ((diagonalAddFlow (latticeEnergy ev a M) hTs).filterVec
            (spectralKernel 1 w) E₀ χ : ConfigL2 (E ⊕ V) (κ × m)) A ≤
          ENNReal.ofReal C₁ * (fermionEntropy Λ qf r χ A + 1) := by
  classical
  have _ := Fintype.ofFinite m
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have _ : Nonempty κ := ⟨o⟩
  have hev (x : κ) : 0 ≤ ev x :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq x
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  set f : κ → ℕ := fun x ↦ casimirHeight C₀ (ev x) with hfdef
  have hfle : ∀ (N : ℕ) (x : κ), f x ≤ N ↔ ev x ≤ C₀ * N ^ 2 := fun N x ↦
    casimirHeight_le_iff hC₀
  have hflt : ∀ (N : ℕ) (x : κ), N < f x ↔ C₀ * N ^ 2 < ev x := fun N x ↦
    not_iff_not.1 (by rw [not_lt, not_lt]; exact hfle N x)
  set v : ℝ := 2 * β₀ * Fintype.card n with hv
  have hv0 : 0 ≤ v := by positivity
  obtain ⟨M', hM'⟩ := exists_nat_le_mul_sq hC₀ ε₁
  obtain ⟨m₀, hm₀⟩ := exists_nat_le_mul_sq hC₀ ε₂
  obtain ⟨t₀, ht₀, Cχ, hCχ, H1⟩ := exists_norm_exp_height_le (b := J₀) hv0 k m₀ hΔ
  set z := max 1 (∑' x : κ × m, Real.exp (-ev x.1)) with hz
  obtain ⟨C₁, hC₁, H⟩ := exists_signedEntropy_filterVec_le k k N₀ 0 ν 2 (J := v) (b := J₀)
    (s := t₀ / 4) (C := Cχ) (w := w) (c₀ := C₀ * (1 + M') ^ 2) (z := z) (g := g) hv0 hJ₀
    (by positivity) hCχ hw (by positivity) (le_max_left _ _) hg
  refine ⟨C₁, hC₁, ?_⟩
  intro V E Pq _ _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ qf Y h c' χ E₁ hB hF hk hk' hnodup r hhm
    hhs hhn hYN hhe hgrow hχ hχε hTs E₀ A
  let Φ : (evenNet (E := E) κ qf μ₀ r).Interaction (fermionSites pl) :=
    ⟨fermionCoupling b bm Λ matter τ r pl β t, hF.fermionCoupling_mem_evenNet r hf⟩
  have hTh : IsHeightInteraction (fermionCoupling b bm Λ matter τ r pl β t) (fermionSites pl)
      (fun x : κ × m ↦ f x.1) v k :=
    hF.isHeightInteraction bm k hf r hB.plaquette_le hB.hopping_le hk' hnodup hβ₀ μ₀
  have hΦ : Φ.IsUniform k k v :=
    { isSelfAdjoint_term := hTh.isSelfAdjoint
      bound_nonneg := hv0
      norm_term_le := hTh.norm_le
      finite_setOf_mem := fun _ ↦ Set.toFinite _
      ncard_le := fun x ↦ by
        rw [Set.ncard_eq_toFinset_card']
        refine le_trans (le_of_eq ?_) (hk' x)
        congr 1
        ext i
        simp
      card_le := hk }
  have hlow : IsLowTerm h (fun x : κ × m ↦ f x.1) Y M' c' :=
    { isSelfAdjoint := hhs
      apply_eq_zero := (isSiteNet_evenNet (E := E) (κ := κ) qf μ₀ r).apply_eq_zero hhm
      height_le := fun x y hxy ↦ ⟨fun s hs ↦ (hfle _ _).2 (((hhe x y hxy).1 s hs).trans hM'),
        fun s hs ↦ (hfle _ _).2 (((hhe x y hxy).2 s hs).trans hM')⟩ }
  have hfin (N : ℕ) : {x : κ × m | f x.1 ≤ N}.Finite :=
    ((finite_casimirHeight_le hD hU hT hC₀ hb.casimir_eq N).prod Set.finite_univ).subset
      fun x hx ↦ ⟨hx, Set.mem_univ _⟩
  -- the exponential moments
  have hmom := H1 hTh hfin hlow hhn hχ (fun F ψ y hψ hy ↦
    mem_physicalSubspace_of_height hl hr hB.unitary hT hb.casimir_eq f
      (fun x x' hx ↦ by simp only [hfdef, hx]) F hψ hy) fun s ↦ by
    rcases s with e | y
    · refine (pow_le_pow_left₀ (norm_nonneg _) (norm_cut_le_of_subset (fun x hx ↦ ?_) χ) 2).trans
        (hχε e)
      exact hm₀.trans_lt ((hflt _ _).1 hx)
    · -- the idle factor of a vertex is in its vacuum
      have h1 : cut {x : E ⊕ V → κ × m | m₀ < f (x (.inr y)).1} χ = 0 :=
        lp.ext (funext fun x ↦ by
          by_cases hx : x ∈ {x : E ⊕ V → κ × m | m₀ < f (x (.inr y)).1}
          · rw [cut_apply_of_mem hx]
            refine apply_eq_zero_of_idle bm μ₀ hχ.mem fun h2 ↦ ?_
            have h6 : m₀ < f (x (.inr y)).1 := hx
            rw [hflt, h2 y, hb.ev_vacuum] at h6
            exact absurd h6 (not_lt.2 (by positivity))
          · exact cut_apply_of_notMem hx _)
      rw [h1, norm_zero, zero_pow two_ne_zero]
      norm_num
  have hq := string_value_mul_self hF.string_apply hF.mul_self
  have hd : IsOnSite (evenNet (E := E) κ qf μ₀ r) (latticeEnergy ev a M) :=
    isOnSite_latticeEnergy qf μ₀ r ev a M
  have key := H (p := vertexParity (E := E) (κ := κ) qf μ₀) (r := rankRel E r)
    (letI := rankOrder r; isOddOrder_vertexParity qf μ₀) (Φ := Φ) (d := latticeEnergy ev a M)
    (f := fun x : κ × m ↦ f x.1 - M') (h := h) (Y := Y) (c := c') (χ := χ) (E₁ := E₁)
    (u := fun x ↦ ev x.1) hΦ hd ?_ hhm hYN hlow.isHeightPenalty hhn hgrow hχ.norm_eq_one
    (fun x ↦ (hχ.eigen x).symm) hmom (fun x ↦ hev _) (fun x ↦ ?_) (hb.summable_exp_ev hT)
    (le_max_right _ _) E₀ (regionSites Λ A)ᶜ
  · rw [fermionEntropy_eq_signedEntropy Λ hq μ₀, fermionEntropy_eq_signedEntropy Λ hq μ₀]
    exact key
  · exact hTh.shift M'
  · -- the energy grows like the square of the height
    have h1 := (hfle (f x.1) x.1).1 le_rfl
    have h2 : (f x.1 : ℝ) ≤ (1 + M') * (1 + (f x.1 - M' : ℕ)) := by
      have h3 : f x.1 ≤ (1 + M') * (1 + (f x.1 - M')) := by
        have h4 : f x.1 ≤ M' + (f x.1 - M') := by omega
        nlinarith [Nat.zero_le (M' * (f x.1 - M'))]
      exact_mod_cast h3
    calc ev x.1 ≤ C₀ * (f x.1 : ℝ) ^ 2 := h1
      _ ≤ C₀ * ((1 + M') * (1 + (f x.1 - M' : ℕ))) ^ 2 := by gcongr
      _ = _ := by ring

end YangMills

end LGT

end
