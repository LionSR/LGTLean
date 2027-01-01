/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GaussCells
import LGTLean.Gauge.Lattices.LevelCuts

/-!
# Decay of correlations at high temperature in lattice gauge theory with fermions

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact group of `N × N` matrices with canonical fermions on a finite lattice,
without a cutoff of the electric field, and `ρ` its Gibbs state on the gauge-invariant states at the
inverse temperature `β₀`.

**The theorem** (`LGT.YangMills.IsLinkBasis.norm_covariance_le`). There is an explicit `ε₀ > 0`
(`LGT.YangMills.disorderThreshold`), a function of `N`, the number of states of the matter at a
vertex and the number of plaquettes and links at a vertex, such that for

`β₀ |β_p|, β₀ |t_e| ≤ ε₀` and `Σ_{k ≠ vacuum} e^{-β₀ a₀ E_k} ≤ ε₀`, `a₀ ≤ a_e`,

with the sum over the excited states of a link, the even operators `A`, `B` of disjoint regions
satisfy

`|ρ(A B) - ρ(A) ρ(B)| ≤ C ‖A‖ ‖B‖ e^{-dist(A, B)}`.

`C` depends on the sizes of the two regions and on the number of states of the matter. The volume,
the masses and the signs of the couplings do not enter. The operators need not be gauge invariant.
The window is the one of temperatures above the couplings and below the energy of the excited links.

*Proof.* `LGT.ProductVacuum.GaussLattice.norm_covariance_le`: an expansion of the trace in the
couplings and in the excited links. If all links are in their vacuum, the Gauss laws decouple.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.ProductVacuum
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace ManyBody

variable {W : Type*} [DecidableEq W] {d : W → ℕ}

theorem IsGapless.union {J J' : Finset W} (h : IsGapless d J) (h' : IsGapless d J') {w : W}
    (hw : w ∈ J) (hw' : w ∈ J') : IsGapless d (J ∪ J') := by
  have key : ∀ {J J' : Finset W}, IsGapless d J → IsGapless d J' → w ∈ J → w ∈ J' → ∀ x ∈ J,
      ∀ y ∈ J', ∀ n, d x ≤ n → n ≤ d y → ∃ z, (z ∈ J ∨ z ∈ J') ∧ d z = n :=
    fun {J J'} h h' hw hw' x hx y hy n h1 h2 ↦ by
      rcases le_total n (d w) with h3 | h3
      · obtain ⟨z, hz, h4⟩ := h x hx w hw n h1 h3
        exact ⟨z, .inl hz, h4⟩
      · obtain ⟨z, hz, h4⟩ := h' w hw' y hy n h3 h2
        exact ⟨z, .inr hz, h4⟩
  intro x hx y hy n h1 h2
  simp only [mem_union] at hx hy ⊢
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨z, hz, h4⟩ := h x hx y hy n h1 h2
    exact ⟨z, .inl hz, h4⟩
  · exact key h h' hw hw' x hx y hy n h1 h2
  · obtain ⟨z, hz, h4⟩ := key h' h hw' hw x hx y hy n h1 h2
    exact ⟨z, hz.symm, h4⟩
  · obtain ⟨z, hz, h4⟩ := h' x hx y hy n h1 h2
    exact ⟨z, .inr hz, h4⟩

theorem isGapless_pair {x y : W} (h : d x ≤ d y + 1) (h' : d y ≤ d x + 1) :
    IsGapless d {x, y} := by
  intro v hv w hw n h1 h2
  simp only [mem_insert, mem_singleton] at hv hw ⊢
  have h3 : n = d v ∨ n = d w := by
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> omega
  rcases h3 with rfl | rfl
  exacts [⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩]

theorem isGapless_of_const {J : Finset W} {c : ℕ} (h : ∀ w ∈ J, d w = c) : IsGapless d J :=
  fun x hx y hy n h1 h2 ↦ ⟨x, hx, by rw [h x hx] at h1 ⊢; rw [h y hy] at h2; omega⟩

end ManyBody

namespace LGT

namespace YangMills

open MatterSites MatterLattice GaugeSystem

section Geometry

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {d : V → ℕ}

/-- The vertices of a path have no gap in a function that changes by at most one along a link. -/
theorem isGapless_path (hd : ∀ e, d (Λ.src e) ≤ d (Λ.dst e) + 1 ∧ d (Λ.dst e) ≤ d (Λ.src e) + 1) :
    ∀ {x y : V} (l : Λ.Path x y),
      IsGapless d (insert x (l.links.biUnion fun e ↦ {Λ.src e, Λ.dst e}))
  | _, _, .nil x => by
    simp only [Lattice.Path.links, biUnion_empty]
    refine isGapless_of_const (c := d x) fun w hw ↦ ?_
    rw [mem_singleton.1 (show w ∈ ({x} : Finset V) from hw)]
  | _, _, .forward e p => by
    have h1 := (isGapless_pair (hd e).1 (hd e).2).union (isGapless_path hd p)
      (w := Λ.dst e) (by simp) (mem_insert_self _ _)
    convert h1 using 1
    ext v
    simp only [Lattice.Path.links, biUnion_insert, mem_insert, mem_union, mem_singleton]
    tauto
  | _, _, .backward e p => by
    have h1 := (isGapless_pair (hd e).1 (hd e).2).union (isGapless_path hd p)
      (w := Λ.src e) (by simp) (mem_insert_self _ _)
    convert h1 using 1
    ext v
    simp only [Lattice.Path.links, biUnion_insert, mem_insert, mem_union, mem_singleton]
    tauto

theorem mem_ends_of_links_nonempty : ∀ {x y : V} (l : Λ.Path x y), l.links.Nonempty →
    x ∈ l.links.biUnion fun e ↦ {Λ.src e, Λ.dst e}
  | _, _, .nil _, h => absurd h (by simp [Lattice.Path.links])
  | _, _, .forward e p, _ => mem_biUnion.2 ⟨e, mem_insert_self _ _, by simp⟩
  | _, _, .backward e p, _ => mem_biUnion.2 ⟨e, mem_insert_self _ _, by simp⟩

variable [Fintype V] [Fintype E]

/-- The vertices of the sites of a plaquette are the ends of its links. -/
theorem biUnion_fermionSites_inl (plaq : P → Σ x : V, Λ.Path x x) (p : P) :
    (fermionSites plaq (.inl p)).biUnion (siteEnds Λ) =
      (plaq p).2.links.biUnion fun e ↦ {Λ.src e, Λ.dst e} := by
  ext v
  simp only [fermionSites, Sum.elim_inl, mem_biUnion, mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
    exact ⟨e, he, hv⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨_, ⟨e, he, rfl⟩, hv⟩

theorem biUnion_fermionSites_inr (plaq : P → Σ x : V, Λ.Path x x) (e : E) :
    (fermionSites plaq (.inr e)).biUnion (siteEnds Λ) = {Λ.src e, Λ.dst e} := by
  ext v
  simp [fermionSites, hopSites, siteEnds]

/-- **The terms have no gap** in a function that changes by at most one along a link. -/
theorem isGapless_term (hd : ∀ e, d (Λ.src e) ≤ d (Λ.dst e) + 1 ∧ d (Λ.dst e) ≤ d (Λ.src e) + 1)
    {plaq : P → Σ x : V, Λ.Path x x} (hlinks : ∀ p, (plaq p).2.links.Nonempty) (i : P ⊕ E) :
    IsGapless d ((fermionSites plaq i).biUnion (siteEnds Λ)) := by
  rcases i with p | e
  · rw [biUnion_fermionSites_inl]
    have h1 := isGapless_path hd (plaq p).2
    rwa [insert_eq_of_mem (mem_ends_of_links_nonempty _ (hlinks p))] at h1
  · rw [biUnion_fermionSites_inr]
    exact isGapless_pair (hd e).1 (hd e).2

theorem card_siteEnds_le (s : E ⊕ V) : #(siteEnds Λ s) ≤ 2 := by
  rcases s with e | v
  exacts [card_le_two, (card_singleton v).trans_le (by norm_num)]

theorem card_biUnion_siteEnds_le (S : Finset (E ⊕ V)) : #(S.biUnion (siteEnds Λ)) ≤ 2 * #S := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun s _ ↦ card_siteEnds_le s).trans_eq ?_)
  rw [smul_eq_mul, mul_comm]

end Geometry

universe uG un uκ um uM uι

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {bm : Module.Basis m ℂ Mm}

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The Gibbs state on the physical states does not see the energies of the idle factors. -/
theorem isThermalFamily_siteWeight {V E η : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ}
    {M : V → m → ℝ} {μ₀ : m} {a₀ Δ₀ β₀ : ℝ}
    {X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam w : η → ℝ} {z : ℝ} (hev : ev o = 0)
    (hψ : IsThermalFamily (latticeEnergy ev a M) X β₀ ψ lam w z)
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm Λ matter o μ₀) :
    IsThermalFamily (fun x ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (x s)) X β₀ ψ lam w z where
  orthonormal := hψ.orthonormal
  eigen k x := by
    by_cases hx : ∀ s, idleValue o μ₀ s x = 1
    · rw [sum_siteWeight_eq hev hx]
      exact hψ.eigen k x
    · push Not at hx
      obtain ⟨s, hs⟩ := hx
      have h1 := hψ.eigen k x
      have h2 : ψ k x = 0 := (hψP k).2 x s hs
      rw [h2, mul_zero, mul_zero, zero_add] at h1 ⊢
      exact h1
  pos := hψ.pos
  weight_eq := hψ.weight_eq
  hasSum := hψ.hasSum

/-- The number that measures the window of temperatures, for `N × N` matrices, `M` states of the
matter at a vertex and at most `k` plaquettes and links at a vertex. -/
def disorderThreshold (N M k : ℕ) : ℝ :=
  (2 ^ 14 * ((N + 1) * (k + 1)) * ((2 * M) ^ 8 * Real.exp 32))⁻¹

/-- **Decay of correlations at high temperature for a compact gauge group with fermions.** -/
theorem IsLinkBasis.norm_covariance_le [Fintype m] [DecidableEq κ] [DecidableEq m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hc : 0 < c) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) {μ₀ : m} {V E P η : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P] {Λ : Lattice V E}
    {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
    {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {M : V → m → ℝ} {β : P → ℂ} {t : E → ℂ}
    {a₀ β₀ B : ℝ} {k : ℕ} (hF : IsFermionMatter bm matter τ q) (r : V ↪ ℕ)
    -- the lattice
    (hlinks : ∀ p, (plaq p).2.links.Nonempty) (hlinks4 : ∀ p, #(plaq p).2.links ≤ 4)
    (hk : ∀ v, #{i : P ⊕ E | v ∈ (fermionSites plaq i).biUnion (siteEnds Λ)} ≤ k)
    -- the matter
    (hM0 : ∀ v ν, 0 ≤ M v ν) (hMμ : ∀ v, M v μ₀ = 0)
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ)))
    (hμ₀ : ∀ v g, ((matter v).charge g).val (bm μ₀) = bm μ₀)
    -- the window of the temperature
    (ha₀ : 0 < a₀) (hae : ∀ e, a₀ ≤ a e) (hβB : ∀ p, ‖β p‖ ≤ B) (htB : ∀ e, ‖t e‖ ≤ B)
    (hβ₀ : 0 < β₀) (hB : β₀ * B ≤ disorderThreshold (Fintype.card n) (Fintype.card m) k)
    (hex : ∀ F : Finset κ, ∑ k' ∈ F.erase o, Real.exp (-(β₀ * (a₀ * ev k'))) ≤
      disorderThreshold (Fintype.card n) (Fintype.card m) k)
    -- the Gibbs state
    {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam w : η → ℝ} {z : ℝ}
    (hψ : IsThermalFamily (latticeEnergy ev a M) (∑ i, fermionCoupling b bm Λ matter τ r plaq β t i)
      β₀ ψ lam w z)
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm Λ matter o μ₀)
    (hψc : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    -- the operators
    {A : Fin 2 → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    {R : Fin 2 → Finset (E ⊕ V)} (hA : ∀ i, A i ∈ (evenNet κ q μ₀ r).region (R i))
    (hR : Disjoint (R 0) (R 1)) (hR0 : ∀ i, (R i).Nonempty) {d : V → ℕ} {ℓ : ℕ}
    (hd : ∀ e, d (Λ.src e) ≤ d (Λ.dst e) + 1 ∧ d (Λ.dst e) ≤ d (Λ.src e) + 1)
    (hd0 : ∀ v ∈ (R 1).biUnion (siteEnds Λ), d v = 0)
    (hd1 : ∀ v ∈ (R 0).biUnion (siteEnds Λ), ℓ ≤ d v) {x₀₁ x₀ x₁ : ℂ}
    (h₀₁ : HasSum (fun k ↦ (w k : ℂ) * ⟪ψ k, (A 0 * A 1) (ψ k)⟫_ℂ) x₀₁)
    (h₀ : HasSum (fun k ↦ (w k : ℂ) * ⟪ψ k, A 0 (ψ k)⟫_ℂ) x₀)
    (h₁ : HasSum (fun k ↦ (w k : ℂ) * ⟪ψ k, A 1 (ψ k)⟫_ℂ) x₁) :
    ‖x₀₁ - x₀ * x₁‖ ≤ covarianceConst (2 * Fintype.card m) #(R 0) #((R 0).biUnion (siteEnds Λ))
      #(R 1) #((R 1).biUnion (siteEnds Λ)) * ‖A 0‖ * ‖A 1‖ * Real.exp (-ℓ) := by
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  set N := Fintype.card n with hN
  set m₁ : ℝ := 2 * Fintype.card m with hm₁
  have hm : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos_iff.2 ⟨μ₀⟩
  have hm1 : 1 ≤ m₁ := by linarith
  set ε₀ := disorderThreshold N (Fintype.card m) k with hε₀
  have hden : 0 < 2 ^ 14 * (((N : ℝ) + 1) * (k + 1)) * (m₁ ^ 8 * Real.exp 32) := by positivity
  have hε₀eq : ε₀ * (2 ^ 14 * (((N : ℝ) + 1) * (k + 1)) * (m₁ ^ 8 * Real.exp 32)) = 1 :=
    inv_mul_cancel₀ hden.ne'
  have hε₀0 : 0 < ε₀ := inv_pos.2 hden
  -- the energy of the idle factors
  set Δ₀ := Fintype.card m / (ε₀ * β₀) with hΔ₀
  have hΔ : Fintype.card m * Real.exp (-(β₀ * Δ₀)) ≤ ε₀ := by
    have h1 : β₀ * Δ₀ = Fintype.card m / ε₀ := by rw [hΔ₀]; field_simp
    have h2 : Fintype.card m / ε₀ * Real.exp (-(Fintype.card m / ε₀)) ≤ 1 := by
      have h3 := Real.add_one_le_exp (Fintype.card m / ε₀)
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).2 (by linarith)
    rw [h1]
    calc _ = ε₀ * (Fintype.card m / ε₀ * Real.exp (-(Fintype.card m / ε₀))) := by field_simp
      _ ≤ ε₀ * 1 := by gcongr
      _ = ε₀ := mul_one _
  -- the size of the numbers
  have he32 : (1 : ℝ) ≤ Real.exp 32 := Real.one_le_exp (by norm_num)
  have hm8 : (1 : ℝ) ≤ m₁ ^ 8 := one_le_pow₀ hm1
  have hY : 1 ≤ m₁ ^ 8 * Real.exp 32 := one_le_mul_of_one_le_of_one_le hm8 he32
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hp : ε₀ * (((N : ℝ) + 1) * (k + 1) * (m₁ ^ 8 * Real.exp 32)) = 1 / 2 ^ 14 := by
    rw [eq_div_iff (by positivity)]
    linear_combination hε₀eq
  have hNk : (N : ℝ) * k ≤ (N + 1) * (k + 1) := by gcongr <;> linarith
  have hB1 : 4 * N * ε₀ * (k * (2 ^ 4 * (m₁ ^ 8 * Real.exp 32))) ≤ 1 / 64 := by
    calc _ = 64 * (ε₀ * (N * k * (m₁ ^ 8 * Real.exp 32))) := by ring
      _ ≤ 64 * (ε₀ * ((N + 1) * (k + 1) * (m₁ ^ 8 * Real.exp 32))) := by gcongr
      _ ≤ 1 / 64 := by rw [hp]; norm_num
  have hB2 : 4 * ε₀ * ((k + 1) * (m₁ ^ 2 * Real.exp 8)) ≤ 1 / 64 := by
    calc _ = 4 * (ε₀ * (1 * (k + 1) * (m₁ ^ 2 * Real.exp 8))) := by ring
      _ ≤ 4 * (ε₀ * ((N + 1) * (k + 1) * (m₁ ^ 8 * Real.exp 32))) := by
          gcongr
          · linarith
          · norm_num
          · norm_num
      _ ≤ 1 / 64 := by rw [hp]; norm_num
  have hNk1 : (N : ℝ) + 1 ≤ (N + 1) * (k + 1) * (m₁ ^ 8 * Real.exp 32) := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith) hY)
  have hB4 : (N + 1) * ε₀ ≤ 1 / 2 ^ 14 := by
    rw [← hp, mul_comm]
    gcongr
  have hB3 : 4 * ε₀ ≤ 1 := by
    have h1 : 0 ≤ N * ε₀ := by positivity
    norm_num at hB4
    linarith
  have hG := hb.gaussLattice (Λ := Λ) (plaq := plaq) (β := β) (t := t) (a := a) (M := M)
    (Δ₀ := Δ₀) (ε := 4 * ε₀) hT hc hF hf r hlinks hM0 hMμ hmass hμ₀ ha₀ hae (by positivity) hβ₀
    (by positivity) hB3 (fun F ↦ (hex F).trans_eq (by ring)) (hΔ.trans_eq (by ring))
  have hcm : 2 * (Fintype.card m : ℝ) * Real.exp (β₀ * 0) = m₁ := by
    rw [mul_zero, Real.exp_zero, mul_one]
  -- the Gibbs state in terms of the energies of the sites
  have hψ' : IsThermalFamily (fun x ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (x s))
      (∑ i, fermionCoupling b bm Λ matter τ r plaq β t i) β₀ ψ lam w z :=
    isThermalFamily_siteWeight hb.ev_vacuum hψ hψP
  have h𝓥 : ∀ x, x ∈ physicalSubspace b bm Λ matter o μ₀ ↔
      ∀ v, cellProjection b bm Λ matter o μ₀ v x = x := fun x ↦
    mem_physicalSubspace_iff_cellProjection hl hr hF.unitary o μ₀
  -- the distance, constant far away
  set d' : V → ℕ := fun v ↦ min (d v) ℓ with hd'
  have hd'1 : ∀ e, d' (Λ.src e) ≤ d' (Λ.dst e) + 1 ∧ d' (Λ.dst e) ≤ d' (Λ.src e) + 1 := fun e ↦ by
    have := hd e
    simp only [hd']
    omega
  have hgap : ∀ γ, IsGapless d' (polymerCells (siteEnds Λ) (fermionSites plaq) R γ) := by
    rintro (i | s | i)
    · exact isGapless_term hd'1 hlinks i
    · rcases s with e | v
      · exact isGapless_pair (hd'1 e).1 (hd'1 e).2
      · exact isGapless_of_const (c := d' v) fun w hw ↦ by rw [mem_singleton.1 hw]
    · fin_cases i
      · exact isGapless_of_const (c := ℓ) fun v hv ↦ min_eq_right (hd1 v hv)
      · exact isGapless_of_const (c := 0) fun v hv ↦ by simp only [hd', hd0 v hv, zero_min]
  have hcount : ∀ v, #{s : E ⊕ V | v ∈ siteEnds Λ s} ≤ k + 1 := fun v ↦ by
    have h1 : (univ.filter fun s : E ⊕ V ↦ v ∈ siteEnds Λ s) ⊆ insert (.inr v)
        ((univ.filter fun e : E ↦ v ∈ siteEnds Λ (.inl e)).map Function.Embedding.inl) :=
      fun s hs ↦ by
        rcases s with e | w
        · exact mem_insert_of_mem (mem_map_of_mem _ (mem_filter.2
            ⟨mem_univ e, (mem_filter.1 hs).2⟩))
        · rw [mem_singleton.1 (mem_filter.1 hs).2]
          exact mem_insert_self _ _
    refine (card_le_card h1).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1))
    rw [card_map]
    refine le_trans (card_le_card_of_injOn (Sum.inr : E → P ⊕ E) (fun e he ↦ ?_)
      Sum.inr_injective.injOn) (hk v)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [biUnion_fermionSites_inr]
    exact (mem_filter.1 (mem_coe.1 he)).2
  have key := hG.norm_covariance_le hψ' (fun k v ↦ (h𝓥 _).1 (hψP k) v)
    (fun x hx ↦ hψc x ((h𝓥 x).2 hx)) (fun v ↦ ?_) (fun v ↦ ?_) hA hR hR0 (d := d') (ℓ := ℓ) hgap
    (fun v hv ↦ by simp only [hd', hd0 v hv, zero_min])
    (fun v hv ↦ (min_eq_right (hd1 v hv)).ge) h₀₁ h₀ h₁
  · rwa [hcm] at key
  · -- the terms
    simp only [hcm]
    have hterm : ∀ i : P ⊕ E, (Real.exp (β₀ * ‖fermionCoupling b bm Λ matter τ r plaq β t i‖) - 1) *
        2 ^ #(fermionSites plaq i) * m₁ ^ #((fermionSites plaq i).biUnion (siteEnds Λ)) *
          Real.exp (4 * #((fermionSites plaq i).biUnion (siteEnds Λ))) ≤
        4 * N * ε₀ * (2 ^ 4 * (m₁ ^ 8 * Real.exp 32)) := fun i ↦ by
      have h1 : β₀ * ‖fermionCoupling b bm Λ matter τ r plaq β t i‖ ≤ 2 * N * ε₀ := by
        calc _ ≤ β₀ * (2 * N * B) := by
              gcongr
              exact hF.norm_fermionCoupling_le' hf r hβB htB i
          _ = 2 * N * (β₀ * B) := by ring
          _ ≤ _ := by gcongr
      have h2 : Real.exp (β₀ * ‖fermionCoupling b bm Λ matter τ r plaq β t i‖) - 1 ≤
          4 * N * ε₀ := by
        have h3 := Real.abs_exp_sub_one_le (x := 2 * N * ε₀) (by
          rw [abs_of_nonneg (by positivity)]
          norm_num at hB4
          linarith)
        rw [abs_of_nonneg (show 0 ≤ 2 * N * ε₀ by positivity)] at h3
        calc _ ≤ Real.exp (2 * N * ε₀) - 1 := sub_le_sub_right (Real.exp_le_exp.2 h1) 1
          _ ≤ _ := (le_abs_self _).trans (h3.trans_eq (by ring))
      have h0 : 0 ≤ Real.exp (β₀ * ‖fermionCoupling b bm Λ matter τ r plaq β t i‖) - 1 :=
        sub_nonneg.2 (Real.one_le_exp (by positivity))
      have h4 : #(fermionSites plaq i) ≤ 4 := by
        rcases i with p | e
        · exact (card_map _).trans_le (hlinks4 p)
        · exact card_le_three.trans (by norm_num)
      have h5 : #((fermionSites plaq i).biUnion (siteEnds Λ)) ≤ 8 :=
        (card_biUnion_siteEnds_le _).trans (by omega)
      have h6 : (#((fermionSites plaq i).biUnion (siteEnds Λ)) : ℝ) ≤ 8 := by exact_mod_cast h5
      have h7 : (2 : ℝ) ^ #(fermionSites plaq i) ≤ 2 ^ 4 := pow_le_pow_right₀ one_le_two h4
      have h8 := pow_le_pow_right₀ hm1 h5
      have h9 : Real.exp (4 * #((fermionSites plaq i).biUnion (siteEnds Λ))) ≤ Real.exp 32 :=
        Real.exp_le_exp.2 (by linarith)
      rw [mul_assoc, mul_assoc]
      gcongr
    refine (sum_le_card_nsmul _ _ _ fun i _ ↦ hterm i).trans ?_
    rw [nsmul_eq_mul]
    refine le_trans ?_ hB1
    rw [mul_left_comm]
    gcongr
    exact_mod_cast hk v
  · -- the links
    simp only [hcm]
    have hterm : ∀ s : E ⊕ V, 4 * ε₀ * m₁ ^ #(siteEnds Λ s) * Real.exp (4 * #(siteEnds Λ s)) ≤
        4 * ε₀ * (m₁ ^ 2 * Real.exp 8) := fun s ↦ by
      have h5 := card_siteEnds_le (Λ := Λ) s
      have h6 : (#(siteEnds Λ s) : ℝ) ≤ 2 := by exact_mod_cast h5
      have h8 := pow_le_pow_right₀ hm1 h5
      have h9 : Real.exp (4 * #(siteEnds Λ s)) ≤ Real.exp 8 := Real.exp_le_exp.2 (by linarith)
      rw [mul_assoc]
      gcongr
    refine (sum_le_card_nsmul _ _ _ fun i _ ↦ hterm i).trans ?_
    rw [nsmul_eq_mul]
    refine le_trans ?_ hB2
    rw [mul_left_comm]
    gcongr
    exact_mod_cast hcount v

end YangMills

end LGT

end
