/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HoppingNumbers
import LGTLean.Examples.MasslessStaggeredOrder
import LGTLean.Examples.StaggeredTransition
import LGTLean.Examples.ThermalDisorderTorus
import LGTLean.Reduction.ThermalFieldJump

/-!
# The first-order transition in the mass of the quarks at positive temperature

The Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 3`, on the torus `(ℤ/L)^D`, `D ≥ 2`, with one
species of fermions, without a truncation of the links, at strong coupling and a fixed lattice
spacing, with the staggered mass `m ∑_v χ_v (n_v - N / 2)` of either sign
(`LGT.YangMills.IsStaggeredGibbs`).

* `LGT.YangMills.le_sum_staggeredDensity_of_order`: for the same couplings and the same
  temperature, long-range order of the staggered density at mass zero, `⟨s_v s_w⟩ ≥ 1 - δ`, implies
  that the average of the staggered density at the mass `m > 0` is at least
  `1 - δ - (2 / (m N V)) (log 2 / b₀ + D π² θ / V)`, `V = L^D`, for every even `L` and `N ≥ 2`.
* `LGT.YangMills.exists_thermal_firstOrderTransition_of_reflectionPositive`: for temperatures of at
  most `j / y₀`, `j = θ²/(a C_F)`, and any fixed `m ≠ 0`, the average is at least `1 - ε` for
  `m > 0` and at most `-(1 - ε)` for `m < 0` on all large tori.

**Conditional statement.** The second theorem has the hypothesis that the distribution of the
numbers of fermions in the Gibbs state at mass zero is reflection positive, as
`LGTLean/Examples/MasslessStaggeredOrder.lean`. It is not proved here.

*Proof.* The charge conjugation changes the sign of the staggered density, a hop changes the sum of
the densities by exactly `± 4 / N`, and the plaquettes do not change it. So the general theorem
`LGT.IsThermalFamily.le_configMean_of_field` applies.

*What is not stated.* A bound for the density at a single vertex, the existence of the limit
`L → ∞`, and anything on temperatures above `j / y₀`. In the window of
`LGTLean/Examples/ThermalDisorderTorus.lean`, at higher temperatures, the correlations decay
exponentially; no statement is made on the temperatures between.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum
open Matrix (specialUnitaryGroup)
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites RepFunctions GaugeSystem MatterLattice

/-- **The Gibbs state with a staggered mass** `m ∑_v χ_v (n_v - N / 2)` of either sign, on the
gauge-invariant states, `χ_v = -1` at the vertices with `s v`. For `m = 0` it is
`LGT.YangMills.IsGaugeGibbs`. -/
def IsStaggeredGibbs {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ V E P η : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] [Fintype P] (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (Λ : Lattice V E)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) (a : ℝ) (r : V ↪ ℕ) (b₀ : ℝ)
    (s : V → Bool) (m : ℝ) (ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)) (lam p : η → ℝ) (z : ℝ) :
    Prop :=
  IsThermalFamily (latticeEnergy ev (fun _ ↦ a) (staggeredField n s m))
    (∑ i, quarkTerm b Λ plaq β t r i) b₀ ψ lam p z ∧
  (∀ k, ψ k ∈ physicalSubspace b (FermionFock.basis n) Λ
    (fun _ ↦ FermionFock.matter D) o ∅) ∧
  ∀ x ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D) o ∅,
    HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)

/-- **The Gibbs state with a staggered mass exists** on every finite lattice, for a mass of either
sign and at every temperature. -/
theorem IsLinkBasis.exists_isStaggeredGibbs {G : Type*} [Group G] {n : Type} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {κ : Type} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) {V : Type} {E : Type}
    {P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [Nonempty V]
    {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) (r : V ↪ ℕ)
    {a b₀ : ℝ} (ha : 0 < a) (hb₀ : 0 < b₀) (s : V → Bool) (m : ℝ) :
    ∃ (η : Type) (ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)) (lam p : η → ℝ) (z : ℝ),
      IsStaggeredGibbs b ev o Λ plaq β t a r b₀ s m ψ lam p z := by
  classical
  set N : ℝ := (Fintype.card n : ℝ) with hN
  set M : V → ℕ → ℝ := fun v k ↦
    max 0 (m * (if s v then N / 2 - k else k - N / 2) + |m| * (N / 2)) with hM
  obtain ⟨η, ψ, lam, p, z, h1, h2, h3⟩ := hb.exists_isThermalFamily_mass hT hc hUl plaq β t r ha hb₀
    (M := M) fun _ _ ↦ le_max_left _ _
  have key : ∀ v (S : Finset n), M v S.card = staggeredField n s m v S + |m| * (N / 2) :=
    fun v S ↦ by
      have h4 : (S.card : ℝ) ≤ N := Nat.cast_le.2 S.card_le_univ
      have h5 : |if s v then N / 2 - S.card else (S.card : ℝ) - N / 2| ≤ N / 2 := by
        have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
        rw [abs_le]
        split_ifs <;> constructor <;> linarith
      have h6 : |m * if s v then N / 2 - S.card else (S.card : ℝ) - N / 2| ≤ |m| * (N / 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      exact max_eq_right (by linarith [(abs_le.1 h6).1])
  have h4 := h1.add_const (-(|m| * (N / 2) * Fintype.card V))
  have h5 : (latticeEnergy ev (fun _ ↦ a) (staggeredField n s m) :
      (E ⊕ V → κ × Finset n) → ℝ) = fun x ↦ latticeEnergy ev (fun _ ↦ a)
        (fun v S ↦ M v S.card) x + -(|m| * (N / 2) * Fintype.card V) := funext fun x ↦ by
    rw [latticeEnergy, latticeEnergy]
    simp only [key, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [← h5] at h4
  exact ⟨η, ψ, _, p, _, h4, h2, h3⟩

/-- **The charge conjugation of `SU(N)` on the torus** for real couplings: a unitary operator that
preserves the gauge-invariant states, commutes with the terms, and changes the electric energy not
at all and the staggered densities by a sign. -/
theorem exists_torus_conjugation {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir (Fin N))) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
      (linkUrev (specialUnitaryHom (Fin N)))) {D L : ℕ} [NeZero L] (hL : Even L)
    {t : (Fin D → ZMod L) × Fin D → ℂ}
    {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
    (r : (Fin D → ZMod L) ↪ ℕ) (ht : ∀ e, star (t e) = t e) (hβ : ∀ p, star (β p) = β p) (a : ℝ) :
    ∃ C : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)) →L[ℂ]
        ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)),
      (∀ φ χ, ⟪C φ, C χ⟫_ℂ = ⟪φ, χ⟫_ℂ) ∧
      (∀ ψ ∈ physicalSubspace b (FermionFock.basis (Fin N)) (hypercubicTorus L D)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅,
        C ψ ∈ physicalSubspace b (FermionFock.basis (Fin N)) (hypercubicTorus L D)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅) ∧
      Commute C (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) ∧
      (∀ x y, C (ketL2 y) x ≠ 0 → latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x =
        latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) y) ∧
      ∀ x y, C (ketL2 y) x ≠ 0 → ∀ (s : (Fin D → ZMod L) → Bool) v,
        staggeredDensity N s v (x (.inr v)).2.card =
          -staggeredDensity N s v (y (.inr v)).2.card := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hs := evenVertex_dst (D := D) hL
  obtain ⟨Cj, hCj, hCjF, hCp, hCe⟩ := hb.exists_isConjugationOp hT hf
    (fun g ↦ g.property.2) (hypercubicTorus L D) r (hypercubicSquares L D) hβ ht
    isDualHom_specialUnitaryConj continuous_specialUnitaryConj surjective_specialUnitaryConj
    (η := fun v ↦ if evenVertex L D v then 1 else -1) (fun v ↦ by split_ifs <;> norm_num)
    (u := fun _ _ k ↦ ev k) fun _ _ ↦ by
      have h1 : diagonalEnd b (fun k ↦ (ev k : ℂ)) = casimir T := b.ext fun k ↦ by
        rw [diagonalEnd_basis, hb.casimir_eq]
      rw [h1]
      exact commute_dualLink_casimir _ hT
  refine ⟨Cj, fun φ χ ↦ ?_, hCjF, Commute.sum_right _ _ _ fun i _ ↦ ?_, fun x y hxy ↦ ?_,
    fun x y hxy s v ↦ ?_⟩
  · rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg _ (DFunLike.congr_fun (Unitary.mem_iff.1 hCj.mem_unitary).1 χ)
  · rcases i with p | e
    · exact hCp p
    · have h2 := hs e
      refine hCe e (fun h ↦ ?_) ?_
      · rw [← h] at h2
        cases h3 : evenVertex L D ((hypercubicTorus L D).src e) <;> simp [h3] at h2
      · rw [h2]
        cases evenVertex L D ((hypercubicTorus L D).src e) <;> simp
  · rw [latticeEnergy, latticeEnergy]
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ congrArg (a * ·) (hCj.electric x y hxy true e)
  · have h2 := hCj.card_add x y hxy v
    rw [Fintype.card_fin] at h2
    exact staggeredDensity_of_add_eq (by omega) v h2

/-- **Order at mass zero implies a staggered density for any positive mass.** The state is that on
the torus with the mass zero (`ψ`, `p`) and with the mass `m > 0` (`φ`, `q`), for the same couplings
and the same temperature. If `⟨s_v s_w⟩ ≥ 1 - δ` for all vertices at mass zero, then the average
over the torus of the staggered density at the mass `m` is at least
`1 - δ - (2 / (m N V)) (log 2 / b₀ + D π² θ / V)`, `V = L^D`. -/
theorem le_sum_staggeredDensity_of_order {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir (Fin N))) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
      (linkUrev (specialUnitaryHom (Fin N)))) {D L : ℕ} [NeZero L] (hL : Even L)
    {t : (Fin D → ZMod L) × Fin D → ℂ}
    {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
    (r : (Fin D → ZMod L) ↪ ℕ) (ht : ∀ e, star (t e) = t e) (hβ : ∀ p, star (β p) = β p)
    {a θ b₀ m δ : ℝ} (ha : 0 < a) (hθ : ∀ e, ‖t e‖ ≤ θ) (hb₀ : 0 < b₀) (hm : 0 < m)
    {s : (Fin D → ZMod L) → Bool}
    (hs : ∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e))
    {η η' : Type*} {ψ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
      (κ × Finset (Fin N))} {lam p : η → ℝ} {z : ℝ}
    {φ : η' → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))}
    {mu q : η' → ℝ} {w : ℝ}
    (h : IsGaugeGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) β t a r b₀ ψ lam p z)
    (h' : IsStaggeredGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) β t a r b₀ s m
      φ mu q w)
    (hord : ∀ v v', 1 - δ ≤ configMean p ψ fun x ↦
      staggeredDensity N s v (x (.inr v)).2.card * staggeredDensity N s v' (x (.inr v')).2.card) :
    1 - δ - 2 / (m * N * L ^ D) * (Real.log 2 / b₀ + D * Real.pi ^ 2 * θ / L ^ D) ≤
      (∑ v, configMean q φ fun x ↦ staggeredDensity N s v (x (.inr v)).2.card) / L ^ D := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set V : ℝ := (L : ℝ) ^ D with hV
  have hV0 : 0 < V := by positivity
  have hcardV : (Fintype.card (Fin D → ZMod L) : ℝ) = V := by simp [ZMod.card, hV]
  obtain ⟨C, hC, hC𝓥, hCT, hCu, hCd⟩ := exists_torus_conjugation (D := D) hN hT hb hf hL r ht hβ a
  set g : (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) → κ × Finset (Fin N)) → ℝ :=
    fun x ↦ ∑ v, staggeredDensity N s v (x (.inr v)).2.card with hg
  have hd1 : ∀ v (x : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) → κ × Finset (Fin N)),
      |staggeredDensity N s v (x (.inr v)).2.card| ≤ 1 := fun v x ↦
    abs_staggeredDensity_le (by omega) v (card_finset_fin_le _)
  have hgV : ∀ x, |g x| ≤ V := fun x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun v _ ↦ hd1 v x).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardV]
  have hF := isFermionMatter_fock_lattice (V := Fin D → ZMod L)
    (specialUnitaryHom_mem_unitaryGroup (n := Fin N))
  -- the potential with the mass
  have hpot : (latticeEnergy ev (fun _ ↦ a) (staggeredField (Fin N) s m) :
      (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) → κ × Finset (Fin N)) → ℝ) =
      fun x ↦ latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x - m * N / 2 * g x := funext fun x ↦ by
    have h1 := latticeEnergy_staggeredField_add (n := Fin N) (s := s) (ev := ev)
      (a := fun _ : (Fin D → ZMod L) × Fin D ↦ a) 0 m x
    have h2 : staggeredField (V := Fin D → ZMod L) (Fin N) s 0 = fun _ _ ↦ 0 := by
      funext v S
      rw [staggeredField, zero_mul]
    rw [h1, h2, Fintype.card_fin, hg]
    ring
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rw [hpot] at h1'
  have key := h1.le_configMean_of_field (δ := Sum.elim (fun _ ↦ 0) fun _ ↦ 4 / N) h1'
    (fun x ↦ ?_) (isSelfAdjoint_sum _ fun i _ ↦ hF.isSelfAdjoint hf r i) hb₀ (by positivity) hV0 hgV
    h2 h3 h2' h3' (fun F hF χ hχ ↦ ?_) hC hC𝓥 hCT hCu (fun x y hxy ↦ ?_) (fun i x y hxy ↦ ?_)
  rotate_left
  · -- the potential is not negative
    rw [latticeEnergy]
    exact add_nonneg (Finset.sum_nonneg fun e _ ↦
      mul_nonneg ha.le (hb.ev_nonneg fundamentalCasimir_pos _))
      (Finset.sum_nonneg fun _ _ ↦ le_rfl)
  · -- the functions of the densities preserve the gauge-invariant states
    refine mul_mem_physicalSubspace (f := fun x ↦ (F (g x) : ℂ)) (fun _ _ ↦ rfl)
      (fun u x y hxy ↦ ?_) hχ
    have h4 : g x = g y := Finset.sum_congr rfl fun v _ ↦ by
      rw [card_eq_of_gaugeL2_ne_zero (fun g ↦ (hb.isAdjoint_translations g).1)
        (fun g ↦ (hb.isAdjoint_translations g).2)
        specialUnitaryHom_mem_unitaryGroup u hxy v]
    rw [h4]
  · rw [hg]
    dsimp only
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ hCd x y hxy s v
  · rcases i with i | e
    · have h4 : g x = g y := Finset.sum_congr rfl fun v _ ↦ by
        rw [card_of_quarkTerm_plaquette_ne_zero specialUnitaryHom_mem_unitaryGroup hf r i hxy v]
      rw [h4, sub_self, abs_zero]
      rfl
    · have h4 := abs_sum_staggeredDensity_sub_of_hop specialUnitaryHom_mem_unitaryGroup hf r e
        (hs e) hxy
      rw [Fintype.card_fin] at h4
      exact h4
  -- the mean of the square
  have hp0 : ∀ k, 0 ≤ p k := fun k ↦ (h1.weight_pos k).le
  have hq0 : ∀ k, 0 ≤ q k := fun k ↦ (h1'.weight_pos k).le
  have hsq : (1 - δ) * V ≤ configMean p ψ fun x ↦ g x ^ 2 / V := by
    have h4 : (fun x ↦ g x ^ 2 / V) = fun x ↦ ∑ vv : (Fin D → ZMod L) × (Fin D → ZMod L),
        V⁻¹ * (staggeredDensity N s vv.1 (x (.inr vv.1)).2.card *
          staggeredDensity N s vv.2 (x (.inr vv.2)).2.card) := funext fun x ↦ by
      rw [← Finset.mul_sum, Fintype.sum_prod_type, hg, sq, Finset.sum_mul_sum]
      ring
    have h5 : ∀ (f : (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) → κ × Finset (Fin N)) → ℝ),
        configMean p ψ (fun x ↦ V⁻¹ * f x) = V⁻¹ * configMean p ψ f := fun f ↦ by
      rw [configMean, configMean, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have h6 : ∑' x, V⁻¹ * f x * ‖ψ k x‖ ^ 2 = V⁻¹ * ∑' x, f x * ‖ψ k x‖ ^ 2 := by
        rw [← tsum_mul_left]
        simp only [mul_assoc]
      rw [h6]
      ring
    rw [h4, IsThermalFamily.configMean_sum (G := V⁻¹) hp0 h1.hasSum.summable h1.orthonormal.1
      fun vv x ↦ ?_]
    · simp only [h5]
      rw [← Finset.mul_sum]
      have h6 := Finset.card_nsmul_le_sum (Finset.univ : Finset ((Fin D → ZMod L) ×
        (Fin D → ZMod L))) _ (1 - δ) fun vv _ ↦ hord vv.1 vv.2
      rw [Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, hcardV] at h6
      calc (1 - δ) * V = V⁻¹ * (V * V * (1 - δ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ V⁻¹)]
      exact mul_le_of_le_one_right (by positivity)
        ((mul_le_mul (hd1 _ x) (hd1 _ x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  -- the kinetic term
  have hκ : ∑ i, ‖quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i‖ *
      (1 - Real.cos (Real.pi * (Sum.elim (fun _ ↦ 0) (fun _ ↦ 4 / (N : ℝ)) i) / (4 * V))) ≤
        D * Real.pi ^ 2 * θ / V := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, zero_div, Real.cos_zero, sub_self,
      Finset.sum_const_zero, zero_add]
    have h4 : ∀ e, ‖quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r (.inr e)‖ *
        (1 - Real.cos (Real.pi * (4 / N) / (4 * V))) ≤ Real.pi ^ 2 * θ / V ^ 2 := fun e ↦ by
      have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (hθ e)
      have h5 : ‖quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r (.inr e)‖ ≤
          2 * (N : ℝ) ^ 2 * θ := by
        have h6 := hF.norm_fermionCoupling_le (Λ := hypercubicTorus L D)
          (plaq := hypercubicSquares L D) hf r (β := fun _ ↦ 0) (t := t) (B := θ)
          (fun _ ↦ by simpa using hθ0) hθ (.inr e)
        rwa [Fintype.card_fin] at h6
      have h7 : 1 - Real.cos (Real.pi * (4 / N) / (4 * V)) ≤ (Real.pi / (N * V)) ^ 2 / 2 := by
        have h8 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * (4 / N) / (4 * V))
        have h9 : Real.pi * (4 / N) / (4 * V) = Real.pi / (N * V) := by field_simp
        rw [h9] at h8 ⊢
        linarith
      calc _ ≤ 2 * (N : ℝ) ^ 2 * θ * ((Real.pi / (N * V)) ^ 2 / 2) :=
            mul_le_mul h5 h7 (sub_nonneg.2 (Real.cos_le_one _)) (by positivity)
        _ = _ := by field_simp
    refine (Finset.sum_le_sum fun e _ ↦ h4 e).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, hcardV]
    field_simp
  have hmean := IsThermalFamily.configMean_sum (G := 1) hq0 h1'.hasSum.summable
    h1'.orthonormal.1 hd1
  rw [← hmean, le_div_iff₀ hV0]
  refine le_trans ?_ key
  have h8 : (1 - δ - 2 / (m * N * V) * (Real.log 2 / b₀ + D * Real.pi ^ 2 * θ / V)) * V =
      (1 - δ) * V - D * Real.pi ^ 2 * θ / V / (m * N / 2) - Real.log 2 / (b₀ * (m * N / 2)) := by
    field_simp
    ring
  rw [h8]
  exact sub_le_sub_right (sub_le_sub hsq (div_le_div_of_nonneg_right hκ (by positivity))) _

/-- **A first-order transition in the mass at positive temperature, if the state at mass zero is
reflection positive.** Let `N ≥ 3`. There is an eigenbasis `b` of the electric energy of a link of
`SU(N)`, such that for `D ≥ 2`, `K ≥ 1` and `ε > 0` there are `x₀ > 0` and `y₀ > 0` with the
following property. Let `0 < θ ≤ x₀ a`, let `b₀` be an inverse temperature with `b₀ j ≥ y₀`,
`j = θ²/(a C_F)`, and let `m ≠ 0`. There is `L₁`, such that for all multiples `L ≥ L₁` of four, all
real hopping amplitudes on the torus `(ℤ/L)^D` with `|t_e| = θ` and all real coefficients of the
plaquettes with `|β_p| ≤ K θ`

* the Gibbs state on the gauge-invariant states with the staggered mass `m` exists;
* if the distribution of the numbers of fermions in the Gibbs state **with the mass zero** is
  reflection positive, then the average over the torus of the staggered density, with values in
  `[-1, 1]`, in the Gibbs state with the mass `m` is at least `1 - ε` for `m > 0` and at most
  `-(1 - ε)` for `m < 0`.

The numbers `x₀` and `y₀` do not depend on `m`, so the limit points of the averaged density for
`L → ∞` jump by at least `2 (1 - ε)` at `m = 0`. The size `L₁` depends on `m`. There is no
truncation. -/
theorem exists_thermal_firstOrderTransition_of_reflectionPositive {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (D : ℕ), 2 ≤ D → ∀ (K ε : ℝ), 1 ≤ K → 0 < ε → ∃ x₀ y₀ : ℝ, 0 < x₀ ∧ 0 < y₀ ∧
        ∀ {a θ b₀ m : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a →
        y₀ ≤ b₀ * (θ ^ 2 / (a * fundamentalCasimir (Fin N))) → m ≠ 0 →
        ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], 4 ∣ L → L₁ ≤ L →
        ∀ {t : (Fin D → ZMod L) × Fin D → ℂ}
          {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
          (r : (Fin D → ZMod L) ↪ ℕ),
        (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) →
        (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
        (∃ (η : Type) (φ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))) (mu q : η → ℝ) (w : ℝ),
          IsStaggeredGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) β t a r b₀
            (evenVertex L D) m φ mu q w) ∧
        ∀ {η : Type} {ψ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))} {lam p : η → ℝ} {z : ℝ},
          IsGaugeGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) β t a r b₀
            ψ lam p z →
          IsTorusReflectionPositive (stateDistribution occupation p ψ) →
          ∀ {η' : Type} {φ : η' → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))} {mu q : η' → ℝ} {w : ℝ},
          IsStaggeredGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) β t a r b₀
            (evenVertex L D) m φ mu q w →
          (0 < m → 1 - ε ≤ (∑ v, configMean q φ (torusStaggeredDensity N v)) / L ^ D) ∧
          (m < 0 → (∑ v, configMean q φ (torusStaggeredDensity N v)) / L ^ D ≤ -(1 - ε)) := by
  obtain ⟨κ, b, ev, o, hb, ⟨f, hf⟩, H⟩ := exists_staggered_order_of_reflectionPositive hN μ hT
  refine ⟨κ, b, ev, o, hb, fun D hD K ε hK hε ↦ ?_⟩
  have hC : 0 < fundamentalCasimir (Fin N) := by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact fundamentalCasimir_pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨x₀, y₀, L₀, hx₀, hy₀, H⟩ := H D hD K (ε / 2) hK (by positivity)
  refine ⟨x₀, y₀, hx₀, hy₀, fun {a θ b₀ m} ha hθ hθa hb₀ hm ↦ ?_⟩
  have hj0 : 0 < θ ^ 2 / (a * fundamentalCasimir (Fin N)) := by positivity
  have hb₀0 : 0 < b₀ := pos_of_mul_pos_left (hy₀.trans_le hb₀) hj0.le
  have hm0 : 0 < |m| := abs_pos.2 hm
  set A : ℝ := Real.log 2 / b₀ + D * Real.pi ^ 2 * θ with hA
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA0 : 0 < A := by positivity
  obtain ⟨L₂, hL₂⟩ := exists_nat_ge (4 * A / (|m| * N * ε))
  refine ⟨max L₀ L₂, fun L _ hL4 hL t β r ht hteq hβ hβle ↦ ⟨?_, ?_⟩⟩
  · exact hb.exists_isStaggeredGibbs hT hC hf _ β t r ha hb₀0 _ m
  intro η ψ lam p z hG hRP η' φ mu q w hG'
  have hLeven : Even L := (by norm_num : Even 4).trans_dvd hL4
  have hord := H L hL4 ((le_max_left _ _).trans hL) r ha hθ hθa ht hteq hβ hβle hb₀ hG hRP
  have hs := evenVertex_dst (D := D) hLeven
  -- the error on a large torus
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hVL : (L : ℝ) ≤ (L : ℝ) ^ D := le_self_pow₀ hL1 (by omega)
  have hV1 : (1 : ℝ) ≤ (L : ℝ) ^ D := hL1.trans hVL
  have herr : 2 / (|m| * N * L ^ D) * (Real.log 2 / b₀ + D * Real.pi ^ 2 * θ / L ^ D) ≤ ε / 2 := by
    have h1 : 4 * A / (|m| * N * ε) ≤ (L : ℝ) ^ D :=
      (hL₂.trans (by exact_mod_cast (le_max_right _ _).trans hL)).trans hVL
    rw [div_le_iff₀ (by positivity)] at h1
    calc _ ≤ 2 / (|m| * N * L ^ D) * A := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
          exact div_le_self (by positivity) hV1
      _ ≤ _ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
  refine ⟨fun hm1 ↦ ?_, fun hm1 ↦ ?_⟩
  · have h1 := le_sum_staggeredDensity_of_order (by omega) hT hb hf hLeven r ht hβ ha
      (fun e ↦ (hteq e).le) hb₀0 hm1 hs hG hG' hord
    rw [abs_of_pos hm1] at herr
    refine le_trans ?_ h1
    linarith
  · -- a negative mass is a positive one for the opposite colouring
    have h2 : IsStaggeredGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) β t a r b₀
        (fun v ↦ !evenVertex L D v) (-m) φ mu q w := by
      rw [IsStaggeredGibbs, staggeredField_not, neg_neg]
      exact hG'
    have h1 := le_sum_staggeredDensity_of_order (δ := ε / 2) (by omega) hT hb hf hLeven r ht hβ ha
      (fun e ↦ (hteq e).le) hb₀0 (neg_pos.2 hm1) (fun e ↦ congrArg not (hs e)) hG h2
      fun v w ↦ by
        simp only [staggeredDensity_not, neg_mul_neg]
        exact hord v w
    rw [abs_of_neg hm1] at herr
    have h3 : ∀ v, (configMean q φ fun x ↦ staggeredDensity N (fun v ↦ !evenVertex L D v) v
        (x (.inr v)).2.card) = -configMean q φ (torusStaggeredDensity N v) := fun v ↦ by
      simp only [staggeredDensity_not, configMean, neg_mul, tsum_neg, mul_neg]
    simp only [h3, Finset.sum_neg_distrib, neg_div] at h1
    linarith

end YangMills

end LGT

end
