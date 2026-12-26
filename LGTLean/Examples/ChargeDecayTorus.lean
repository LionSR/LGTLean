/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ChargeDecay
import LGTLean.Examples.ThermalDisorderTorus
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# No order of charged operators at positive temperature in one and two dimensions

For a compact gauge group of `N × N` matrices with fermions on the torus `(ℤ/L)^D`, at every
coupling and every temperature `T = 1/β₀ > 0`, an operator `O` that moves the charge `q ≠ 0` from a
set `W₀` of vertices to a set `W₁` at the distance `ℓ` has a mean in the Gibbs state that vanishes
as `ℓ → ∞`, uniformly in `L`:

* `LGT.YangMills.IsLinkBasis.norm_charged_mean_le_one`: exponentially for `D = 1`;
* `LGT.YangMills.IsLinkBasis.norm_charged_mean_le_two`: with a power of `ℓ` for `D = 2`.

These are the theorems of Koma and Tasaki (arXiv:cond-mat/9709068v1) for the Hubbard model, for
matter coupled to a dynamical gauge field without a cutoff. The constants are ours. The exponents
tend to zero as `T → 0`; the theorems say nothing about the ground state.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites MatterLattice GaugeSystem

/-! ### The shells of the torus -/

/-- At most two points of the cycle are at a given distance from a point. -/
theorem card_filter_torusDist_eq_le {L : ℕ} [NeZero L] (x : ZMod L) (k : ℕ) :
    #{z | torusDist x z = k} ≤ 2 := by
  calc _ ≤ #({(k : ℤ), -(k : ℤ)} : Finset ℤ) :=
        card_le_card_of_injOn (fun z : ZMod L ↦ (z - x).valMinAbs) (fun z hz ↦ by
          have hz : (z - x).valMinAbs.natAbs = k := (mem_filter.1 (mem_coe.1 hz)).2
          refine mem_coe.2 ?_
          rw [mem_insert, mem_singleton]
          beta_reduce
          omega) fun z _ z' _ h ↦ sub_left_injective (ZMod.valMinAbs_inj.1 h)
    _ ≤ 2 := card_le_two

/-- A shell of the torus of dimension one has at most two points. -/
theorem card_shell_one_le {L : ℕ} [NeZero L] (w : Fin 1 → ZMod L) (k : ℕ) :
    #{v | latticeDist w v = k} ≤ 2 := by
  refine (card_le_card_of_injOn (fun v : Fin 1 → ZMod L ↦ v 0) (fun v hv ↦ ?_)
    fun v _ v' _ h ↦ funext fun i ↦ ?_).trans (card_filter_torusDist_eq_le (w 0) k)
  · have hv := (mem_filter.1 (mem_coe.1 hv)).2
    rw [latticeDist, Fin.sum_univ_one] at hv
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, hv⟩)
  · rw [Subsingleton.elim i 0]
    exact h

/-- A shell of radius `k` of the torus of dimension two has at most `4 (k + 1)` points. -/
theorem card_shell_two_le {L : ℕ} [NeZero L] (w : Fin 2 → ZMod L) (k : ℕ) :
    #{v | latticeDist w v = k} ≤ 4 * (k + 1) := by
  classical
  calc _ ≤ #((range (k + 1)).biUnion fun j ↦
          (univ.filter fun z ↦ torusDist (w 0) z = j) ×ˢ
            univ.filter fun z ↦ torusDist (w 1) z = k - j) := by
        refine card_le_card_of_injOn (fun v : Fin 2 → ZMod L ↦ (v 0, v 1)) (fun v hv ↦ ?_)
          fun v _ v' _ h ↦ funext fun i ↦ ?_
        · have hv := (mem_filter.1 (mem_coe.1 hv)).2
          rw [latticeDist, Fin.sum_univ_two] at hv
          refine mem_coe.2 (mem_biUnion.2 ⟨torusDist (w 0) (v 0), mem_range.2 (by omega), ?_⟩)
          exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩,
            mem_filter.2 ⟨mem_univ _, by dsimp only; omega⟩⟩
        · have h := Prod.mk.inj h
          fin_cases i
          exacts [h.1, h.2]
    _ ≤ ∑ j ∈ range (k + 1), 2 * 2 := card_biUnion_le.trans (sum_le_sum fun j _ ↦ by
        rw [card_product]
        exact Nat.mul_le_mul (card_filter_torusDist_eq_le _ _) (card_filter_torusDist_eq_le _ _))
    _ = _ := by
        rw [sum_const, card_range, smul_eq_mul]
        ring

/-- **The distance from a set of vertices** of the torus. It changes by at most one along a link,
and at most `2 d |W| S_k` links have their nearer end at the distance `k` from `W`, when the shells
of radius `k` have at most `S_k` points. -/
theorem exists_distance_torus {L d : ℕ} [NeZero L] {W : Finset (Fin d → ZMod L)} (hW : W.Nonempty)
    {S : ℕ → ℕ} (hS : ∀ (w : Fin d → ZMod L) k, #{v | latticeDist w v = k} ≤ S k) :
    ∃ δ : (Fin d → ZMod L) → ℕ, (∀ v ∈ W, δ v = 0) ∧
      (∀ v ℓ, (∀ w ∈ W, ℓ ≤ latticeDist w v) → ℓ ≤ δ v) ∧
      (∀ e, δ ((hypercubicTorus L d).src e) ≤ δ ((hypercubicTorus L d).dst e) + 1 ∧
        δ ((hypercubicTorus L d).dst e) ≤ δ ((hypercubicTorus L d).src e) + 1) ∧
      ∀ k, #{e | min (δ ((hypercubicTorus L d).src e)) (δ ((hypercubicTorus L d).dst e)) = k} ≤
        2 * (d * (#W * S k)) := by
  classical
  set δ : (Fin d → ZMod L) → ℕ := fun v ↦ W.inf' hW fun w ↦ latticeDist w v with hδ
  have hδ1 : ∀ {v v' : Fin d → ZMod L}, (∀ w, latticeDist w v ≤ latticeDist w v' + 1) →
      δ v ≤ δ v' + 1 := fun {v v'} h ↦ by
    obtain ⟨w, hw, h1⟩ := exists_mem_eq_inf' hW fun w ↦ latticeDist w v'
    calc δ v ≤ latticeDist w v := inf'_le _ hw
      _ ≤ latticeDist w v' + 1 := h w
      _ = _ := by rw [← h1]
  have hshell : ∀ k, #{v | δ v = k} ≤ #W * S k := fun k ↦ by
    calc _ ≤ #(W.biUnion fun w ↦ univ.filter fun v ↦ latticeDist w v = k) :=
          card_le_card fun v hv ↦ by
            obtain ⟨w, hw, h1⟩ := exists_mem_eq_inf' hW fun w ↦ latticeDist w v
            exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨mem_univ _,
              h1.symm.trans (mem_filter.1 hv).2⟩⟩
      _ ≤ _ := card_biUnion_le_card_mul _ _ _ fun w _ ↦ hS w k
  refine ⟨δ, fun v hv ↦ Nat.le_zero.1 ((inf'_le _ hv).trans_eq (latticeDist_self v)),
    fun v ℓ h ↦ le_inf' _ _ h,
    fun e ↦ ⟨hδ1 fun w ↦ (latticeDist_link w e).1, hδ1 fun w ↦ (latticeDist_link w e).2⟩,
    fun k ↦ ?_⟩
  set F : Finset (Fin d → ZMod L) := univ.filter fun v ↦ δ v = k with hF
  have h1 : #{e | δ ((hypercubicTorus L d).src e) = k} ≤ d * #F := by
    calc _ ≤ #(F ×ˢ (univ : Finset (Fin d))) := card_le_card fun e he ↦
          mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩, mem_univ _⟩
      _ = _ := by rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  have h2 : #{e | δ ((hypercubicTorus L d).dst e) = k} ≤ d * #F := by
    calc _ ≤ #(F ×ˢ (univ : Finset (Fin d))) := by
          refine card_le_card_of_injOn (fun e ↦ ((hypercubicTorus L d).dst e, e.2))
            (fun e he ↦ mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _,
              (mem_filter.1 (mem_coe.1 he)).2⟩, mem_univ _⟩)) ?_
          rintro ⟨v, i⟩ _ ⟨v', i'⟩ _ h
          obtain ⟨h3, rfl⟩ := Prod.mk.inj h
          have h3 : v + Pi.single i 1 = v' + Pi.single i 1 := h3
          rw [add_right_cancel h3]
      _ = _ := by rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  calc _ ≤ #((univ.filter fun e ↦ δ ((hypercubicTorus L d).src e) = k) ∪
          univ.filter fun e ↦ δ ((hypercubicTorus L d).dst e) = k) := card_le_card fun e he ↦ by
        have he := (mem_filter.1 he).2
        rw [mem_union, mem_filter, mem_filter]
        rcases min_choice (δ ((hypercubicTorus L d).src e)) (δ ((hypercubicTorus L d).dst e))
          with h | h
        · exact Or.inl ⟨mem_univ _, h ▸ he⟩
        · exact Or.inr ⟨mem_univ _, h ▸ he⟩
    _ ≤ d * #F + d * #F := (card_union_le _ _).trans (add_le_add h1 h2)
    _ = 2 * (d * #F) := (two_mul _).symm
    _ ≤ _ := by
        gcongr
        exact hshell k

/-! ### The theorems -/

/-- **Exponential decay of charged correlations in one dimension**, at every coupling and every
positive temperature. In the Gibbs state on the gauge-invariant states of a compact group of
`N × N` matrices with fermions on the cycle of length `L`, let `O` be a bounded operator that
changes the numbers of fermions only in two sets `W₀` and `W₁` of vertices at a distance at least
`ℓ`, and raises the number in `W₁` by `q`. Then

`|ρ(O)| ≤ ‖O‖ exp (-q² ℓ / (4 (8 N t₀ β₀ |W₀| + |q|)))`.

The length `L`, the electric couplings `a_e ≥ 0`, the couplings `β_p` of any finite set of loops and
the masses `M_v ≥ 0` do not enter. -/
theorem IsLinkBasis.norm_charged_mean_le_one {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm]
    [Module ℂ Mm] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {bm : Module.Basis m ℂ Mm}
    (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T) (hc₀ : 0 < c₀) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) {μ₀ : m} {P η : Type*} [Fintype P] {L : ℕ}
    [NeZero L]
    {matter : (Fin 1 → ZMod L) → Matter D (Module.End ℂ Mm)} {τ : (Fin 1 → ZMod L) → Module.End ℂ
    Mm} {par : (Fin 1 → ZMod L) → m → ℂ}
    {N : m → ℕ} {plaq : P → Σ x : Fin 1 → ZMod L, (hypercubicTorus L 1).Path x x}
    {a : (Fin 1 → ZMod L) × Fin 1 → ℝ} {M : (Fin 1 → ZMod L) → m → ℝ} {β : P → ℂ}
    {t : (Fin 1 → ZMod L) × Fin 1 → ℂ} {β₀ t₀ : ℝ} (hF : IsFermionMatter bm matter τ par)
    (hN : IsNumberedMatter bm matter N) (r : (Fin 1 → ZMod L) ↪ ℕ) (ha : ∀ e, 0 ≤ a e)
    (hM : ∀ v ν, 0 ≤ M v ν)
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ)))
    (ht : ∀ e, ‖t e‖ ≤ t₀) (hβ₀ : 0 < β₀)
    {ψ : η → ConfigL2 (((Fin 1 → ZMod L) × Fin 1) ⊕ (Fin 1 → ZMod L)) (κ × m)} {lam p : η → ℝ}
    {z : ℝ}
    (hψ : IsThermalFamily (latticeEnergy ev a M) (∑ i, fermionCoupling b bm
    (hypercubicTorus L 1) matter τ r plaq β t i)
      β₀ ψ lam p z)
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm (hypercubicTorus L 1) matter o μ₀)
    (hψc : ∀ x ∈ physicalSubspace b bm (hypercubicTorus L 1) matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    {W₀ W₁ : Finset (Fin 1 → ZMod L)} (hW : W₀.Nonempty) {q : ℝ}
    {O : ConfigL2 (((Fin 1 → ZMod L) × Fin 1) ⊕ (Fin 1 → ZMod L)) (κ × m) →L[ℂ]
      ConfigL2 (((Fin 1 → ZMod L) × Fin 1) ⊕ (Fin 1 → ZMod L)) (κ × m)}
    (hO : ∀ x y, O (ketL2 y) x ≠ 0 →
      (∀ v, v ∉ W₀ → v ∉ W₁ → N (x (.inr v)).2 = N (y (.inr v)).2) ∧
        ∑ v ∈ W₁, ((N (x (.inr v)).2 : ℝ) - N (y (.inr v)).2) = q)
    {ℓ : ℕ} (hℓ : ∀ v ∈ W₀, ∀ w ∈ W₁, ℓ ≤ latticeDist v w) (ht₀ : 0 ≤ t₀) {x₀ : ℂ}
    (hx₀ : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x₀) :
    ‖x₀‖ ≤ ‖O‖ * Real.exp (-(q ^ 2 / (4 * (8 * Fintype.card n * t₀ * β₀ * #W₀ + |q|)) * ℓ)) := by
  obtain ⟨δ, h0, h1, h2, h3⟩ := exists_distance_torus hW (S := fun _ ↦ 2) card_shell_one_le
  have h4 := hb.norm_mean_le_of_shells hT hc₀ hf hF hN r ha hM hmass ht hβ₀ hψ hψP hψc hO h0
    (fun v hv ↦ h1 v ℓ fun w hw ↦ hℓ w hw v hv) h2 (g := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ le_rfl) (A := 4 * #W₀) (by positivity) ht₀ (fun k ↦ by
      rw [mul_one]
      have h5 := h3 k
      have h6 : 2 * (1 * (#W₀ * 2)) = 4 * #W₀ := by ring
      rw [h6] at h5
      exact_mod_cast h5) hx₀
  rw [sum_const, card_range, nsmul_eq_mul, mul_one] at h4
  refine h4.trans_eq ?_
  congr 6
  ring

/-- **Decay of charged correlations with a power of the distance in two dimensions**, at every
coupling and every positive temperature. In the Gibbs state on the gauge-invariant states of a
compact group of `N × N` matrices with fermions on the torus `(ℤ/L)²`, let `O` be a bounded
operator that changes the numbers of fermions only in two sets `W₀` and `W₁` of vertices at a
distance at least `ℓ`, and raises the number in `W₁` by `q`. Then

`|ρ(O)| ≤ ‖O‖ (ℓ + 1)^{-η}` with `η = q² / (4 (32 N t₀ β₀ |W₀| + |q|))`.

The size `L`, the electric couplings `a_e ≥ 0`, the couplings `β_p` of any finite set of loops and
the masses `M_v ≥ 0` do not enter. In particular there is no order of a charged operator. -/
theorem IsLinkBasis.norm_charged_mean_le_two {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm]
    [Module ℂ Mm] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {bm : Module.Basis m ℂ Mm}
    (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T) (hc₀ : 0 < c₀) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) {μ₀ : m} {P η : Type*} [Fintype P] {L : ℕ}
    [NeZero L]
    {matter : (Fin 2 → ZMod L) → Matter D (Module.End ℂ Mm)} {τ : (Fin 2 → ZMod L) → Module.End ℂ
    Mm} {par : (Fin 2 → ZMod L) → m → ℂ}
    {N : m → ℕ} {plaq : P → Σ x : Fin 2 → ZMod L, (hypercubicTorus L 2).Path x x}
    {a : (Fin 2 → ZMod L) × Fin 2 → ℝ} {M : (Fin 2 → ZMod L) → m → ℝ} {β : P → ℂ}
    {t : (Fin 2 → ZMod L) × Fin 2 → ℂ} {β₀ t₀ : ℝ} (hF : IsFermionMatter bm matter τ par)
    (hN : IsNumberedMatter bm matter N) (r : (Fin 2 → ZMod L) ↪ ℕ) (ha : ∀ e, 0 ≤ a e)
    (hM : ∀ v ν, 0 ≤ M v ν)
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ)))
    (ht : ∀ e, ‖t e‖ ≤ t₀) (hβ₀ : 0 < β₀)
    {ψ : η → ConfigL2 (((Fin 2 → ZMod L) × Fin 2) ⊕ (Fin 2 → ZMod L)) (κ × m)} {lam p : η → ℝ}
    {z : ℝ}
    (hψ : IsThermalFamily (latticeEnergy ev a M) (∑ i, fermionCoupling b bm
    (hypercubicTorus L 2) matter τ r plaq β t i)
      β₀ ψ lam p z)
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm (hypercubicTorus L 2) matter o μ₀)
    (hψc : ∀ x ∈ physicalSubspace b bm (hypercubicTorus L 2) matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    {W₀ W₁ : Finset (Fin 2 → ZMod L)} (hW : W₀.Nonempty) {q : ℝ}
    {O : ConfigL2 (((Fin 2 → ZMod L) × Fin 2) ⊕ (Fin 2 → ZMod L)) (κ × m) →L[ℂ]
      ConfigL2 (((Fin 2 → ZMod L) × Fin 2) ⊕ (Fin 2 → ZMod L)) (κ × m)}
    (hO : ∀ x y, O (ketL2 y) x ≠ 0 →
      (∀ v, v ∉ W₀ → v ∉ W₁ → N (x (.inr v)).2 = N (y (.inr v)).2) ∧
        ∑ v ∈ W₁, ((N (x (.inr v)).2 : ℝ) - N (y (.inr v)).2) = q)
    {ℓ : ℕ} (hℓ : ∀ v ∈ W₀, ∀ w ∈ W₁, ℓ ≤ latticeDist v w) (ht₀ : 0 ≤ t₀) {x₀ : ℂ}
    (hx₀ : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x₀) :
    ‖x₀‖ ≤ ‖O‖ *
      ((ℓ : ℝ) + 1) ^ (-(q ^ 2 / (4 * (32 * Fintype.card n * t₀ * β₀ * #W₀ + |q|)))) := by
  obtain ⟨δ, h0, h1, h2, h3⟩ := exists_distance_torus hW (S := fun k ↦ 4 * (k + 1))
    card_shell_two_le
  have h4 := hb.norm_mean_le_of_shells hT hc₀ hf hF hN r ha hM hmass ht hβ₀ hψ hψP hψc hO h0
    (fun v hv ↦ h1 v ℓ fun w hw ↦ hℓ w hw v hv) h2 (g := fun k ↦ ((k : ℝ) + 1)⁻¹)
    (fun _ ↦ by positivity) (fun k ↦ inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)]))
    (A := 16 * #W₀) (by positivity) ht₀ (fun k ↦ by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h5 := h3 k
      have h6 : 2 * (2 * (#W₀ * (4 * (k + 1)))) = 16 * #W₀ * (k + 1) := by ring
      rw [h6] at h5
      exact_mod_cast h5) hx₀
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h7 : Real.log ((ℓ : ℝ) + 1) ≤ ∑ k ∈ range ℓ, ((k : ℝ) + 1)⁻¹ := by
    have h8 := log_add_one_le_harmonic ℓ
    rw [harmonic] at h8
    push_cast at h8
    exact h8
  have h9 : (2 * Fintype.card n * t₀ * β₀ * (16 * #W₀) : ℝ) =
      32 * Fintype.card n * t₀ * β₀ * #W₀ := by ring
  rw [h9, Real.rpow_def_of_pos (by positivity)]
  refine Real.exp_le_exp.2 ?_
  rw [mul_neg, mul_comm (Real.log _)]
  exact neg_le_neg (mul_le_mul_of_nonneg_left h7 (by positivity))

end YangMills

end LGT
