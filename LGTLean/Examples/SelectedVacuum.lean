/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GaugeOrderParameter
import LGTLean.Reduction.DiagonalLowStates

/-!
# The selection of one vacuum in a gauge theory with fermions

The setting is that of `LGTLean/Examples/GaugeOrderParameter.lean`: a compact matrix group with
canonical fermions on a finite lattice of any shape and dimension, on the untruncated link spaces,
with a gap `Δ` on the gauge-invariant states above finitely many states `Ψ_j` with energies in
`[E₀, E₀ + δ]`. Let `W` be the span of the `Ψ_j`, and let a local, gauge-invariant and even order
parameter `A` be diagonal in an orthonormal basis `v_j` of `W`, with values `m_j` at mutual
distances of at least `ε`.

`LGT.YangMills.IsLinkBasis.exists_selected_vacuum`: **for every `j` there is a local term `h` such
that `H + h` has a unique gauge-invariant ground state `χ` with a gap `Δ / 2`, and `χ` is near
`v_j`.** The term is bounded, even and gauge invariant, acts on a bounded number of sites near `A`,
and is constant on the configurations with a large electric energy. In `χ` the electric energy of
every link is bounded with probability `3/4`. The bounds do not depend on the lattice.

**Hypotheses.** The gap above the `Ψ_j`; that `δ` is small; the bound (M) of the electric energy of
every link in every normalized state of `W`; and that the order parameter distinguishes the vacua.
So this is a step in the area law for nearly degenerate vacua, which is not proved here; see
`docs/conjectures/degenerate_vacua.md`.
-/

open ManyBody MeasureTheory SpectralFilter Filter Topology LGT.FluxTail LGT.LocalCutoff
  LGT.ProductVacuum LGT.UniformTrotter
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

/-! ### Preparations -/

/-- An operator `h` that commutes with the restriction to `B` and is the number `c` on the
complement: `h - c` has matrix elements between configurations in `B` only. -/
theorem mem_of_sub_smul_apply_ne_zero {X : Type*} {h : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {B : Set X} {c : ℂ}
    (hQ : Commute (cut B) h) (hc : h * (1 - cut B) = c • (1 - cut B)) {x y : X}
    (hxy : (h - c • 1) (ketL2 y) x ≠ 0) : x ∈ B ∧ y ∈ B := by
  classical
  have hy : y ∈ B := by
    by_contra hy
    have h1 : cut B (ketL2 y) = 0 := lp.ext (funext fun z ↦ by
      by_cases hz : z ∈ B
      · rw [cut_apply_of_mem hz, ketL2_apply, ite_eq_right]
        · rfl
        · rintro rfl
          exact hy hz
      · rw [cut_apply_of_notMem hz]
        rfl)
    have h2 := DFunLike.congr_fun hc (ketL2 y)
    change h (ketL2 y - cut B (ketL2 y)) = c • (ketL2 y - cut B (ketL2 y)) at h2
    rw [h1, sub_zero] at h2
    refine hxy ?_
    change (h (ketL2 y) - c • ketL2 y) x = 0
    rw [h2, sub_self]
    rfl
  refine ⟨by_contra fun hx ↦ hxy ?_, hy⟩
  have h1 : cut B (ketL2 y) = ketL2 y := lp.ext (funext fun z ↦ by
    by_cases hz : z ∈ B
    · rw [cut_apply_of_mem hz]
    · rw [cut_apply_of_notMem hz, ketL2_apply, ite_eq_right]
      rintro rfl
      exact hz hy)
  have h2 : (h - c • 1) (ketL2 y) = cut B ((h - c • 1) (ketL2 y)) := by
    have h3 : Commute (cut B) (h - c • 1) := hQ.sub_right ((Commute.one_right _).smul_right c)
    conv_lhs => rw [← h1]
    exact (DFunLike.congr_fun h3.eq (ketL2 y)).symm
  rw [h2, cut_apply_of_notMem hx]

theorem exists_nat_le_mul_sq {C₀ : ℝ} (hC₀ : 0 < C₀) (r : ℝ) : ∃ m₀ : ℕ, r ≤ C₀ * (m₀ : ℝ) ^ 2 := by
  obtain ⟨m₀, h1⟩ := exists_nat_ge (max 1 (r / C₀))
  refine ⟨m₀, ?_⟩
  have h2 : (1 : ℝ) ≤ m₀ := (le_max_left _ _).trans h1
  have h3 := (div_le_iff₀ hC₀).1 ((le_max_right _ _).trans h1)
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (m₀ : ℝ) ≤ (m₀ : ℝ) ^ 2) hC₀.le]

theorem exists_tail_le {t₀ r : ℝ} (ht₀ : 0 < t₀) (q m₀ : ℕ) (c : ℝ) (hr : 0 < r) :
    ∃ M₀ : ℕ, c * (16 * q * Real.exp (-(t₀ * (M₀ - m₀)))) ≤ r := by
  have h1 : Tendsto (fun M₀ : ℕ ↦ c * (16 * q * Real.exp (-(t₀ * (M₀ - m₀))))) atTop
      (𝓝 (c * (16 * q * 0))) := by
    refine ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop ht₀ ?_)).const_mul _).const_mul _
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [mul_zero, mul_zero] at h1
  exact (h1.eventually (ge_mem_nhds hr)).exists

/-- The filter is close to one at small frequencies. -/
theorem exists_abs_spectralCutoff_sub_one_le {s κ₀ : ℝ} (hs : 0 < s) (hκ₀ : 0 < κ₀) :
    ∃ δ₁ > 0, ∀ ω : ℝ, |ω| ≤ δ₁ → |spectralCutoff 1 s ω - 1| ≤ κ₀ := by
  have h1 := (continuous_spectralCutoff (p := 1) le_rfl hs).tendsto 0
  rw [spectralCutoff_zero 1 hs] at h1
  obtain ⟨d, hd, h2⟩ := Metric.tendsto_nhds_nhds.1 h1 κ₀ hκ₀
  refine ⟨d / 2, by positivity, fun ω hω ↦ ?_⟩
  have h3 := h2 (x := ω) (by rw [Real.dist_eq, sub_zero]; linarith)
  rw [Real.dist_eq] at h3
  exact h3.le

theorem exists_locality_le {c' r : ℝ} (hc' : 0 < c') (C : ℝ) (hr : 0 < r) :
    ∃ R : ℕ, C * Real.exp (-(c' * (R : ℝ) ^ kernelExponent 1)) ≤ r := by
  have h1 : Tendsto (fun R : ℕ ↦ C * Real.exp (-(c' * (R : ℝ) ^ kernelExponent 1))) atTop
      (𝓝 (C * 0)) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hc' ?_)).const_mul _
    exact (tendsto_rpow_atTop (kernelExponent_pos le_rfl)).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at h1
  exact (h1.eventually (ge_mem_nhds hr)).exists

/-- The number of the sites that are reached in fewer than `R` steps. -/
def reachedSites (k N R : ℕ) : ℕ :=
  N + (∑ r ∈ Finset.range R, N * k * (k * k) ^ r) * k

theorem card_union_ball_le {K V : Type*} [DecidableEq K] [DecidableEq V] [Fintype K]
    {S : K → Finset V} {k : ℕ} (hS : ∀ i, (S i).card ≤ k)
    (hk : ∀ x, (Finset.univ.filter fun i ↦ x ∈ S i).card ≤ k) (Y : Finset V) (R : ℕ) :
    (Y ∪ (ball S Y R).biUnion S).card ≤ reachedSites k Y.card R := by
  have h1 : (ball S Y R).card ≤ ∑ r ∈ Finset.range R, Y.card * k * (k * k) ^ r := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ ↦ ?_)
    refine (card_reach_le (fun j ↦ card_near_support_le hk hS j) r).trans ?_
    exact Nat.mul_le_mul_right _ (card_reach_zero_le hk Y)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  exact (Finset.card_biUnion_le_card_mul _ _ _ fun i _ ↦ hS i).trans (Nat.mul_le_mul_right _ h1)

namespace YangMills

open RepFunctions MatterSites MatterLattice

section Main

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

/-- The energy with the energies of the idle factors of the vertices added. On the gauge-invariant
states it is the energy, and it tends to infinity. -/
def idleEnergy {V E : Type*} [Fintype V] [Fintype E] (ev : κ → ℝ) (a : E → ℝ) (M : V → m → ℝ)
    (x : E ⊕ V → κ × m) : ℝ :=
  latticeEnergy ev a M x + ∑ v, ev (x (.inr v)).1

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
theorem tendsto_idleEnergy {V E : Type*} [Fintype V] [Fintype E] {a : E → ℝ} {M : V → m → ℝ}
    {a₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ e, a₀ ≤ a e) (hM : ∀ v ν, |M v ν| ≤ M₁)
    (hev : ∀ x, 0 ≤ ev x) (hfin : ∀ r, {x | ev x ≤ r}.Finite) :
    Tendsto (idleEnergy (E := E) ev a M) cofinite atTop := by
  classical
  refine tendsto_atTop.2 fun r ↦ ?_
  rw [Filter.eventually_cofinite]
  obtain ⟨j, hj⟩ := exists_nat_ge (max ((r + Fintype.card V * M₁) / a₀) (r + Fintype.card V * M₁))
  refine (finite_energyBox (E := E) (V := V) (m := m) hfin j).subset fun x hx s ↦ ?_
  have h1 : idleEnergy ev a M x < r := not_le.1 hx
  have hmass : -(Fintype.card V * M₁) ≤ ∑ v, M v (x (.inr v)).2 := by
    have h2 : ∑ _v : V, -M₁ ≤ ∑ v, M v (x (.inr v)).2 :=
      Finset.sum_le_sum fun v _ ↦ (abs_le.1 (hM v _)).1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    linarith
  have hlink : ∀ e, 0 ≤ a e * ev (x (.inl e)).1 := fun e ↦
    mul_nonneg (ha₀.le.trans (ha e)) (hev _)
  have h3 : 0 ≤ ∑ e, a e * ev (x (.inl e)).1 := Finset.sum_nonneg fun e _ ↦ hlink e
  have h4 : 0 ≤ ∑ v, ev (x (.inr v)).1 := Finset.sum_nonneg fun v _ ↦ hev _
  rw [idleEnergy, latticeEnergy] at h1
  rcases s with e | v
  · have h5 := Finset.single_le_sum (f := fun e ↦ a e * ev (x (.inl e)).1) (fun e _ ↦ hlink e)
      (Finset.mem_univ e)
    have h6 : a₀ * ev (x (.inl e)).1 ≤ r + Fintype.card V * M₁ := by
      have := mul_le_mul_of_nonneg_right (ha e) (hev (x (.inl e)).1)
      linarith
    rw [mul_comm, ← le_div_iff₀ ha₀] at h6
    exact h6.trans ((le_max_left _ _).trans hj)
  · have h5 := Finset.single_le_sum (f := fun v ↦ ev (x (.inr v)).1) (fun v _ ↦ hev _)
      (Finset.mem_univ v)
    have h6 : ev (x (.inr v)).1 ≤ r + Fintype.card V * M₁ := by
      linarith
    exact h6.trans ((le_max_right _ _).trans hj)

omit [Finite m] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The idle factors of the vertices of a gauge-invariant state are in the vacuum. -/
theorem apply_eq_zero_of_idle {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)} {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) {x : E ⊕ V → κ × m}
    (hx : ¬∀ v, (x (.inr v)).1 = o) : ψ x = 0 := by
  push Not at hx
  obtain ⟨v, hv⟩ := hx
  refine hψ.2 x (.inr v) fun h ↦ ?_
  have h1 : idleValue o μ₀ (.inr v) x = -1 := by simp [idleValue, hv]
  rw [h1] at h
  norm_num at h

include hb hT hTh hβ₀ in
/-- **The electric energy of a link in the low states.** For all bounds `β₀`, `k`, `Δ > 0`, `q`,
`ε_M` and `ρ > 0` there is `ε₂` with the following property. Let the lattice, the couplings and at
most `q` low states be as in `LGT.YangMills.IsLinkBasis.exists_penalty_cutoff`. If the energy of
every link exceeds `ε_M` with probability at most `1/4` in every normalized state of their span `W`,
then it exceeds `ε₂` with probability at most `ρ`. -/
theorem IsLinkBasis.exists_link_energy_le {Δ ρ : ℝ} (hΔ : 0 < Δ) (q : ℕ) (εM : ℝ) (hρ : 0 < ρ) :
    ∃ ε₂ : ℝ,
      ∀ {V E Pq J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Pq]
      [Fintype J] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {qf : V → m → ℂ}
      {Ψ : J → ConfigL2 (E ⊕ V) (κ × m)} {En : J → ℝ} {E₀ δ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ qf →
      (∀ x, (Finset.univ.filter fun i ↦ x ∈ fermionSites pl i).card ≤ k) →
      (∀ p, ((pl p).2.steps.map Prod.fst).Nodup) → ∀ r : V ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t i) Ψ En E₀ δ Δ →
      δ ≤ Δ / 4 → Fintype.card J ≤ q →
      (∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
        ‖cut {x : E ⊕ V → κ × m | εM < ev (x (.inl e)).1} w‖ ^ 2 ≤ 1 / 4) →
      ∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
        ‖cut {x : E ⊕ V → κ × m | ε₂ < ev (x (.inl e)).1} w‖ ^ 2 ≤ ρ := by
  obtain ⟨C₀, t₀, hC₀, ht₀, H2⟩ := hb.exists_penalty_cutoff hT hTh bm μ₀ k hβ₀ hΔ
  obtain ⟨m₀, hm₀⟩ := exists_nat_le_mul_sq hC₀ εM
  obtain ⟨M₂, hM₂⟩ := exists_tail_le ht₀ q m₀ 3 hρ
  refine ⟨C₀ * M₂ ^ 2, ?_⟩
  intro V E Pq J _ _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ qf Ψ En E₀ δ h hF hk' hnodup r hΨ hδ
    hJ hM e w hw hw1
  set Q₂ := cut {x : E ⊕ V → κ × m | ∀ s ∈ ({.inl e} : Finset (E ⊕ V)),
    ev (x s).1 ≤ C₀ * M₂ ^ 2} with hQ₂
  -- the penalty for the order parameter zero is the projection onto the large energies
  have h1 := (H2 h hF hk' hnodup r hΨ hδ (Z := {.inl e}) (X := 0) (zero_mem _)
    (IsSelfAdjoint.zero _) ⟨fun _ ↦ Commute.zero_right _, fun _ ↦ Commute.zero_right _⟩
    (m₁ := 0) (y₀ := 1) (lam := 1) zero_le_one (by simp) M₂).2.2.2 m₀ (fun e _ w hw hw1 ↦
      (pow_le_pow_left₀ (norm_nonneg _) (norm_cut_le_of_subset (fun x hx ↦ hm₀.trans_lt hx) w)
        2).trans (hM e w hw hw1)) w hw hw1
  have hQQ : Q₂ * Q₂ = Q₂ := ContinuousLinearMap.ext fun ψ ↦ by
    change cut _ (cut _ ψ) = cut _ ψ
    rw [LocalCutoff.cut_cut, Set.inter_self]
  rw [inner_cutPenalty (by simp) (isSelfAdjoint_cut _) hQQ, Complex.ofReal_re] at h1
  have h2 : w - Q₂ w = cut {x : E ⊕ V → κ × m | C₀ * M₂ ^ 2 < ev (x (.inl e)).1} w := by
    rw [hQ₂, sub_cut_apply]
    congr 2
    ext x
    simp
  rw [h2] at h1
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, zero_apply, norm_zero, one_pow, one_mul,
    mul_one, Finset.card_singleton, Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add] at h1
  refine h1.trans (le_trans ?_ hM₂)
  have hJq : (Fintype.card J : ℝ) ≤ q := by exact_mod_cast hJ
  have := (Real.exp_pos (-(t₀ * (M₂ - m₀)))).le
  gcongr

include hb hT hTh hβ₀ in
/-- **The selection of one vacuum in a gauge theory.** For all bounds `β₀`, `k`, `a₀ > 0`, `Δ > 0`,
`q`, `n₀`, `ε > 0`, `ε_M` and `θ > 0` there are `R`, `N`, `J₀`, `ε₁`, `ε₂` and `δ₀ > 0` with the
following property. On a finite lattice with plaquettes let `|β_p|, |t_e| ≤ β₀` and `a_e ≥ a₀`, let
the matter be canonical fermions, let every term have at most `k` links and vertices, let at most
`k` terms contain a given one, and let no plaquette contain a link twice. Let

* `H` have a gap `Δ` on the gauge-invariant states above at most `q` states `Ψ_j` with energies in
  `[E₀, E₀ + δ]`, `δ ≤ δ₀`, and let `W` be their span;
* the energy `ev(k_e)` of every link exceed `ε_M` with probability at most `1/4` in every normalized
  state of `W`;
* `A`, `‖A‖ ≤ 1`, be self-adjoint, gauge invariant and even on `n₀` links and vertices `Y`, and
  diagonal in an orthonormal basis `v_j` of `W`, with values `m_j` at mutual distances of at least
  `ε`.

Let `Z` consist of `Y` and of the terms that are reached from `Y` in fewer than `R` steps. It has at
most `N` sites. For every `j` there are a self-adjoint, gauge-invariant and even operator `h` on
`Z`, `‖h‖ ≤ J₀`, and a number `c`, `|c| ≤ J₀`, such that `h - c` has matrix elements only between
configurations with energies of at most `ε₁` in `Z`, and a normalized ground state `χ` of `H + h` on
the gauge-invariant states with the gap `Δ / 2`, such that `1 - |⟨v_j, χ⟩|² ≤ θ`, and the energy of
every link exceeds `ε₂` with probability at most `1/4` in `χ`.

**The gap above the `Ψ_j`, the bound of the electric energies and the order parameter are
hypotheses.** The constants do not depend on the lattice and the masses. -/
theorem IsLinkBasis.exists_selected_vacuum {Δ a₀ ε θ : ℝ} (hΔ : 0 < Δ) (ha₀ : 0 < a₀) (hε : 0 < ε)
    (hθ : 0 < θ) (q n₀ : ℕ) (εM : ℝ) :
    ∃ (R N : ℕ) (J₀ ε₁ ε₂ δ₀ : ℝ), 0 < δ₀ ∧
      ∀ {V E Pq J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Pq]
      [DecidableEq Pq] [Fintype J] [DecidableEq J] {Λ : Lattice V E}
      {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {qf : V → m → ℂ}
      {Ψ : J → ConfigL2 (E ⊕ V) (κ × m)} {En : J → ℝ} {E₀ δ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ qf →
      (∀ i, (fermionSites pl i).card ≤ k) →
      (∀ x, (Finset.univ.filter fun i ↦ x ∈ fermionSites pl i).card ≤ k) →
      (∀ p, ((pl p).2.steps.map Prod.fst).Nodup) → ∀ r : V ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t i) Ψ En E₀ δ Δ →
      δ ≤ δ₀ → Fintype.card J ≤ q →
      (∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
        ‖cut {x : E ⊕ V → κ × m | εM < ev (x (.inl e)).1} w‖ ^ 2 ≤ 1 / 4) →
      ∀ {Y : Finset (E ⊕ V)} {A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)},
        Y.card = n₀ → A ∈ (evenNet (E := E) κ qf μ₀ r).region Y →
        IsPhysicalOperator b bm Λ matter o μ₀ A → IsSelfAdjoint A → ‖A‖ ≤ 1 →
      ∀ {v : J → ConfigL2 (E ⊕ V) (κ × m)} {mv : J → ℝ}, Orthonormal ℂ v →
        Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range Ψ) →
        (∀ i j, ⟪v i, A (v j)⟫_ℂ = if i = j then (mv j : ℂ) else 0) →
        (∀ i j, i ≠ j → ε ≤ |mv i - mv j|) → ∀ j,
        let Z := Y ∪ (ball (fermionSites pl) Y R).biUnion (fermionSites pl)
        Z.card ≤ N ∧
        ∃ (h : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) (c : ℝ)
          (χ : ConfigL2 (E ⊕ V) (κ × m)) (E₁ : ℝ),
          (h ∈ (evenNet (E := E) κ qf μ₀ r).region Z ∧ IsSelfAdjoint h ∧
            IsPhysicalOperator b bm Λ matter o μ₀ h ∧ ‖h‖ ≤ J₀ ∧ |c| ≤ J₀ ∧
            ∀ x y, (h - (c : ℂ) • 1) (ketL2 y) x ≠ 0 →
              (∀ s ∈ Z, ev (x s).1 ≤ ε₁) ∧ ∀ s ∈ Z, ev (y s).1 ≤ ε₁) ∧
          IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
            (∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
              (fermionTermAdjoint b bm Λ matter τ r pl) β t i + h) χ E₁ (Δ / 2) ∧
          1 - ‖⟪v j, χ⟫_ℂ‖ ^ 2 ≤ θ ∧
          ∀ e, ‖cut {x : E ⊕ V → κ × m | ε₂ < ev (x (.inl e)).1} χ‖ ^ 2 ≤ 1 / 4 := by
  classical
  have _ := Fintype.ofFinite m
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have _ : Nonempty κ := ⟨o⟩
  have hev (x : κ) : 0 ≤ ev x :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq x
  have hs : 0 < Δ / 2 := by positivity
  obtain ⟨C, c', hC, hc', H1⟩ := hb.exists_localOrderParameter hT hTh bm μ₀ k hβ₀
    (p := 1) le_rfl hs
  obtain ⟨C₀, t₀, hC₀, ht₀, H2⟩ := hb.exists_penalty_cutoff hT hTh bm μ₀ k hβ₀ hΔ
  obtain ⟨ε₂, H3⟩ := hb.exists_link_energy_le hT hTh bm μ₀ k hβ₀ hΔ q εM
    (show (0 : ℝ) < 1 / 16 by norm_num)
  -- the choice of the constants
  set L₁ := filterL1 1 (Δ / 2) with hL₁
  have hL₁0 : 0 ≤ L₁ := filterL1_nonneg _ _
  set σ := Δ * min (1 / 16) θ with hσ
  have hσ0 : 0 < σ := mul_pos hΔ (lt_min (by norm_num) hθ)
  set lam := 4 * Δ / ε ^ 2 with hlam
  have hlam0 : 0 < lam := by positivity
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ 5 / 2 * lam * η ^ 2 ≤ σ / 3 := by
    refine ⟨√(σ / (3 * (5 / 2 * lam))), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    apply le_of_eq
    field_simp
  set κ₀ := η / (2 * (q ^ 2 + 1)) with hκ₀
  have hκ₀0 : 0 < κ₀ := by positivity
  obtain ⟨δ₁, hδ₁, hcut⟩ := exists_abs_spectralCutoff_sub_one_le hs hκ₀0
  obtain ⟨R, hR⟩ := exists_locality_le hc' (C n₀) (show 0 < η / 2 by positivity)
  set N := reachedSites k n₀ R with hN
  set y₀ := L₁ + 1 with hy₀
  obtain ⟨m₀, hm₀⟩ := exists_nat_le_mul_sq hC₀ εM
  obtain ⟨M₀, hM₀⟩ := exists_tail_le ht₀ q m₀ (3 * lam * y₀ ^ 2 * N)
    (show 0 < σ / 3 by positivity)
  refine ⟨R, N, lam * y₀ ^ 2, C₀ * M₀ ^ 2, ε₂, min (σ / 3) (min δ₁ (Δ / 4)),
    by positivity, ?_⟩
  intro V E Pq J _ _ _ _ _ _ _ _ Λ pl matter a β t M a₁ M₁ τ qf Ψ En E₀ δ h hF hk hk' hnodup r hΨ
    hδ hJ hM Y A hY hA hAp hAs hA1 v mv hv hvΨ hdiag hsep j Z
  have hδ1 : δ ≤ σ / 3 := hδ.trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₁ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ ≤ Δ / 4 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hZN : Z.card ≤ N := by
    rw [hN, ← hY]
    exact card_union_ball_le hk hk' Y R
  refine ⟨hZN, ?_⟩
  -- the order parameter, and the nearby one that is diagonal on `W`
  obtain ⟨A', hA's, -, hA'W, hA'e, hloc⟩ := H1 h hF hk hk' r hΨ (by linarith) hA hAp hAs
  obtain ⟨X, hXm, hXs, hXp, hXn, hXd⟩ := hloc R
  have hJ2 : κ₀ * (Fintype.card J : ℝ) ^ 2 ≤ η / 2 := by
    have h1 : (Fintype.card J : ℝ) ^ 2 ≤ q ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hJ) 2
    calc _ ≤ κ₀ * (q ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hκ₀0.le
      _ = _ := by rw [hκ₀]; field_simp
  obtain ⟨A₂, hA₂s, hA₂d, hA₂W, hA₂v, hA₂sep⟩ := exists_diagonal_on_span (A := A) (κ := κ₀)
    hΨ.orthonormal hv hvΨ hA's hA'W (fun i l ↦ by
      rw [hA'e, ← sub_one_mul, norm_mul]
      have h1 : ‖(spectralCutoff 1 (Δ / 2) (En i - En l) : ℂ) - 1‖ ≤ κ₀ := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        refine hcut _ (abs_le.2 ⟨?_, ?_⟩) <;>
          linarith [hΨ.le_energy i, hΨ.le_energy l, hΨ.energy_le i, hΨ.energy_le l]
      have h2 : ‖⟪Ψ i, A (Ψ l)⟫_ℂ‖ ≤ 1 := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [hΨ.orthonormal.1 i, one_mul]
        exact (A.le_of_opNorm_le hA1 _).trans (by rw [hΨ.orthonormal.1 l, one_mul])
      calc _ ≤ κ₀ * 1 := mul_le_mul h1 h2 (norm_nonneg _) hκ₀0.le
        _ = κ₀ := mul_one _) hdiag hsep hε.le
  have hvW : v j ∈ Submodule.span ℂ (Set.range Ψ) := hvΨ ▸ Submodule.subset_span ⟨j, rfl⟩
  have hηX : ‖A₂ - X‖ ≤ η := by
    have h1 : A₂ - X = (A' - X) - (A' - A₂) := by abel
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    have h2 : ‖A' - X‖ ≤ η / 2 := hXd.trans (by
      rw [hY]
      exact (mul_le_of_le_one_left (mul_nonneg (hC _) (Real.exp_pos _).le) hA1).trans hR)
    linarith [hA₂d.trans hJ2]
  -- the values of the order parameter
  have hmv : |mv j| ≤ 1 := by
    have h1 := hdiag j j
    rw [ite_eq_left rfl] at h1
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h1]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hv.1 j, one_mul]
    exact (A.le_of_opNorm_le hA1 _).trans (by rw [hv.1 j, one_mul])
  have hYn : ‖X - (mv j : ℂ) • 1‖ ≤ y₀ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact hXn.trans (mul_le_of_le_one_right hL₁0 hA1)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hmv ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans
        (one_mul 1).le
  have hMm : ∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
      ‖cut {x : E ⊕ V → κ × m | C₀ * m₀ ^ 2 < ev (x (.inl e)).1} w‖ ^ 2 ≤ 1 / 4 :=
    fun e w hw hw1 ↦ (pow_le_pow_left₀ (norm_nonneg _)
      (norm_cut_le_of_subset (fun x hx ↦ hm₀.trans_lt hx) w) 2).trans (hM e w hw hw1)
  obtain ⟨⟨hhm, hhs, hhp⟩, ⟨hhn, hhQ, hhc⟩, hhle, hhv⟩ :=
    H2 h hF hk' hnodup r hΨ hδ3 hXm hXs hXp (m₁ := mv j) hlam0.le hYn M₀
  set hop := cutPenalty lam y₀ (X - (mv j : ℂ) • 1)
    (cut {x : E ⊕ V → κ × m | ∀ s ∈ Z, ev (x s).1 ≤ C₀ * M₀ ^ 2}) with hhop
  have hJq : (Fintype.card J : ℝ) ≤ q := by exact_mod_cast hJ
  have hexp0 : ∀ M' : ℕ, 0 ≤ Real.exp (-(t₀ * (M' - m₀))) := fun _ ↦ (Real.exp_pos _).le
  -- the penalty in the vacuum `v_j`
  have hθv : (⟪v j, hop (v j)⟫_ℂ).re ≤ 2 * lam * η ^ 2 + σ / 3 := by
    refine (hhv m₀ (fun e _ ↦ hMm e) (v j) hvW (hv.1 j)).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)
      have h1 : (X - (mv j : ℂ) • 1) (v j) = -((A₂ - X) (v j)) := by
        change X (v j) - (mv j : ℂ) • v j = -(A₂ (v j) - X (v j))
        rw [hA₂v]
        abel
      rw [h1, norm_neg]
      exact ((A₂ - X).le_of_opNorm_le hηX _).trans (by rw [hv.1 j, mul_one])
    · refine le_trans ?_ hM₀
      have h1 : (Z.card : ℝ) ≤ N := by exact_mod_cast hZN
      have h2 : 16 * (Fintype.card J : ℝ) * Real.exp (-(t₀ * (M₀ - m₀))) ≤
          16 * q * Real.exp (-(t₀ * (M₀ - m₀))) := by
        have := hexp0 M₀
        gcongr
      calc _ ≤ 3 * lam * y₀ ^ 2 * (N * (16 * q * Real.exp (-(t₀ * (M₀ - m₀))))) := by
            have := hexp0 M₀
            gcongr
        _ = _ := by ring
  -- the terms and the energies on the gauge-invariant states
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  set Tm := ∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
    (fermionTermAdjoint b bm Λ matter τ r pl) β t i with hTm
  have hTs : IsSelfAdjoint Tm := isSelfAdjoint_sum
    (R := ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) _ fun i _ ↦
      hF.isSelfAdjoint hf r i
  have hTp : IsPhysicalOperator b bm Λ matter o μ₀ Tm :=
    ⟨fun g ↦ Commute.sum_right _ _ _ fun i _ ↦ hF.commute_gaugeL2 hf r hl hr g i,
      fun x ↦ Commute.sum_right _ _ _ fun i _ ↦ hF.commute_idleSign hf r o μ₀ x i⟩
  obtain ⟨χ, E₁, hχ, hχv⟩ := hΨ.exists_isGappedGroundStateOn_penalty hΔ
    (d' := idleEnergy ev a M) (S := {x | ∀ v, (x (.inr v)).1 = o})
    (tendsto_idleEnergy ha₀ h.le_electric h.mass_le hev hb.finite) (fun x hx ↦ by
      rw [idleEnergy, Finset.sum_eq_zero fun v _ ↦ by rw [hx v, hb.ev_vacuum], add_zero])
    (fun ψ hψ x hx ↦ apply_eq_zero_of_idle bm μ₀ hψ hx) hTs (fun ψ hψ ↦ hTp.apply_mem hψ)
    (fun x ψ hψ ↦ (isPhysicalOperator_phase hl hr h.unitary hT hb.casimir_eq a h.mass_invariant
      x).apply_mem hψ)
    (finite_energyBox (E := E) (V := V) (m := m) hb.finite) monotone_energyBox
    (exists_mem_energyBox hev)
    (fun j ψ hψ ↦ cut_energyBox_mem_physicalSubspace hl hr h.unitary hT hb.casimir_eq j hψ)
    hA₂s hA₂W hvW (hv.1 j) (hA₂sep j) (Y := X - (mv j : ℂ) • 1) (η := η) (by
      rw [sub_sub_sub_cancel_right]
      exact hηX) hlam0.le (by
      rw [hlam]
      apply le_of_eq
      field_simp) hhs (fun ψ hψ ↦ hhp.apply_mem hψ) hhle hθv
  have hσle : δ + lam * η ^ 2 / 2 + (2 * lam * η ^ 2 + σ / 3) ≤ σ := by linarith
  have hσ16 : σ ≤ Δ * (1 / 16) := mul_le_mul_of_nonneg_left (min_le_left _ _) hΔ.le
  have hσθ : σ ≤ Δ * θ := mul_le_mul_of_nonneg_left (min_le_right _ _) hΔ.le
  have hov := hχv.trans hσle
  refine ⟨hop, lam * y₀ ^ 2, χ, E₁, ⟨hhm, hhs, hhp, hhn, le_of_eq (abs_of_nonneg (by positivity)),
    fun x y hxy ↦ mem_of_sub_smul_apply_ne_zero hhQ hhc hxy⟩,
    ⟨hχ.mem, hχ.norm_eq_one, hχ.eigen, fun y hy hfin h0 ↦ ?_⟩,
    le_of_mul_le_mul_left (hov.trans hσθ) hΔ, fun e ↦ ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hχ.gap y hy hfin h0)
    linarith
  · -- the energy of a link
    have hlink := H3 h hF hk' hnodup r hΨ hδ3 hJ hM e (v j) hvW (hv.1 j)
    have h1 := norm_sq_cut_le_of_overlap (hv.1 j) hχ.norm_eq_one
      {x : E ⊕ V → κ × m | ε₂ < ev (x (.inl e)).1}
    have h2 := le_of_mul_le_mul_left (hov.trans hσ16) hΔ
    linarith

end Main

end YangMills

end LGT

end
