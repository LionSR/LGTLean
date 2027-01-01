/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LinkEnergyBound
import LGTLean.Examples.StringLifetime

/-!
# The energy of the long-lived string

`LGT.YangMills.MatterSites.IsLongLivedString.le_energyForm`: **the energy of the long-lived string
above the vacuum grows with its length**. Let `E₀` be a lower bound of the energies of all states of
the chain, for example their infimum. Then the energy of the string between `x` and `y` is at least

`E₀ + (y - x) (a C(A) (1 - K θ / (a c)) - 4 N θ)`.

This is one half of the statement that a long string is not the lowest state with its static
charges. The other half, a state with two screened charges whose energy above the vacuum is bounded
in the distance, is `LGT.YangMills.MatterSites.exists_screened_family`, and
`LGT.YangMills.exists_metastable_string` combines the two.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.PatternGap LGT.ProductVacuum LGT.FluxTail
  LGT.SiteVacuum LGT.LocalCutoff
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] {ι : Type*} {d : ι → Type*}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}
  {f : (Σ J, d J × d J) → ℕ} {o : Σ J, d J × d J} {C : ι → ℝ} {A : ι}
  {L x y : ℕ} {a M θ c K : ℝ} {t : Fin L → ℂ} {σ : Fin (L + 1) → Bool} {r : Fin (L + 1) ↪ ℕ}

/-- A link without flux in place of any other state keeps the idle factors in their idle states. -/
theorem siteUnit_mem_idleSpace (e : Fin L) (k : (Σ J, d J × d J) × Finset n)
    {ψ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
    (hψ : ψ ∈ idleSpace b L o) :
    siteUnit (Finsupp.basisSingleOne : Module.Basis ((Σ J, d J × d J) × Finset n) ℂ _) (.inl e)
      (o, ∅) k ψ ∈ idleSpace b L o := by
  classical
  refine mem_idleSpace fun z hz ↦ ?_
  rw [siteUnit_apply] at hz
  split_ifs at hz with h
  swap
  · exact (hz rfl).elim
  obtain ⟨h1, h2⟩ := idle_of_mem_idleSpace hψ hz
  refine ⟨fun e' ↦ ?_, fun v ↦ ?_⟩
  · by_cases he : e' = e
    · rw [he, h]
    · have h3 := h1 e'
      rwa [Function.update_of_ne fun h0 ↦ he (Sum.inl_injective h0)] at h3
  · have h3 := h2 v
    rwa [Function.update_of_ne Sum.inr_ne_inl] at h3

/-- **The energy of the string grows with its length.** Let `E₀` be a lower bound of the energies of
all states of the chain, with the idle factors in their idle states. Then the energy of a long-lived
string of the length `y - x` is at least
`E₀ + (y - x) (a C(A) (1 - K θ / (a c)) - 4 N θ)`. -/
theorem IsLongLivedString.le_energyForm (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (hC : ∀ J, 0 ≤ C J) (hCo : C o.1 = 0)
    (h : IsStringCoupling L x y a M θ c t)
    {hHs : IsSelfAdjoint (∑ e, stringHop (n := n) b t r e)}
    {Φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
    (hΦ : IsLongLivedString b C σ o A x y a M θ c K t r hHs Φ) {E₀ : ℝ}
    (hE : IsFormBound (idleSpace b L o : Set _) (bareEnergy (n := n) C σ a M)
      (∑ e, stringHop b t r e) E₀) :
    E₀ + (y - x : ℕ) * (a * C A * (1 - K * (θ / (a * c))) - 4 * Fintype.card n * θ) ≤
      energyForm (bareEnergy C σ a M) (∑ e, stringHop b t r e) Φ := by
  classical
  have : Nonempty (Σ J, d J × d J) := ⟨o⟩
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU
  have hM0 : 0 ≤ M := by
    have := h.le_mass
    have := h.coupling_pos
    have := h.gap_pos
    exact le_trans (by positivity) h.le_mass
  have hsum : ∑ i : Empty ⊕ Fin L, quarkTerm b (chain L) (fun p : Empty ↦ p.elim)
      (fun p ↦ p.elim) t r i = ∑ e, stringHop (n := n) b t r e := by
    rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rfl
  -- the energies are summable
  obtain ⟨φ, hφ⟩ := hΦ.domain
  have hd0 : ∀ z, 0 ≤ bareEnergy (n := n) (d := d) C σ a M z := fun z ↦ add_nonneg
    (Finset.sum_nonneg fun e _ ↦ mul_nonneg h.coupling_pos.le (hC _))
    (Finset.sum_nonneg fun v _ ↦ mul_nonneg hM0 (quarkDefect_nonneg _ _))
  have hd : Summable fun z ↦ bareEnergy C σ a M z * ‖Φ z‖ ^ 2 := by
    refine Summable.of_norm ?_
    refine ((lp.hasSum_inner (𝕜 := ℂ) Φ φ).summable.norm).congr fun z ↦ ?_
    rw [RCLike.inner_apply, hφ, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      norm_pow, norm_norm]
    ring
  let S : Finset (Fin L) := Finset.univ.filter fun e ↦ x ≤ (e : ℕ) ∧ (e : ℕ) < y
  have hS : S.card = y - x := by
    rw [← Nat.card_Ico]
    refine Finset.card_bij (fun e _ ↦ (e : ℕ)) (fun e he ↦ ?_) (fun e _ e' _ h ↦ Fin.ext h)
      fun k hk ↦ ?_
    · simpa [S] using he
    · have hk' := Finset.mem_Ico.1 hk
      have := h.le
      exact ⟨⟨k, by omega⟩, by simpa [S] using hk', rfl⟩
  have h1 := le_energyForm_links (Λ := chain L) (plaq := fun p : Empty ↦ p.elim)
    (β := fun p ↦ p.elim) (t := t) (o := o) hF hUl r (∅ : Finset n) (ev := fun k ↦ C k.1) hCo
    (fun k ↦ hC _) (a := fun _ ↦ a) (fun _ ↦ h.coupling_pos.le)
    (M := fun v ν ↦ M * quarkDefect σ v ν) (fun v ν ↦ mul_nonneg hM0 (quarkDefect_nonneg _ _)) S
    (fun e _ z hz k ↦ siteUnit_mem_idleSpace e k hz) (by rw [hsum]; exact hE) hΦ.mem_idleSpace
    hΦ.norm_eq_one hd
  rw [hsum] at h1
  refine le_trans ?_ h1
  -- the terms on the string
  have h2 : ‖∑ i : Empty ⊕ Fin L with ∃ e ∈ S, .inl e ∈ fermionSites (Λ := chain L)
      (fun p : Empty ↦ p.elim) i, quarkTerm (n := n) b (chain L) (fun p : Empty ↦ p.elim)
        (fun p ↦ p.elim) t r i‖ ≤ (y - x : ℕ) * (2 * Fintype.card n * θ) := by
    rw [← hS]
    refine (norm_sum_le _ _).trans ?_
    have h3 : (Finset.univ.filter fun i : Empty ⊕ Fin L ↦ ∃ e ∈ S, (.inl e : Fin L ⊕ Fin (L + 1)) ∈
        fermionSites (Λ := chain L) (fun p : Empty ↦ p.elim) i) ⊆
          S.map Function.Embedding.inr := fun i hi ↦ by
      obtain ⟨e, he, hei⟩ := (Finset.mem_filter.1 hi).2
      rcases i with i | e'
      · exact i.elim
      · obtain rfl : e = e' := inl_mem_hopSites.1 hei
        exact Finset.mem_map.2 ⟨e, he, rfl⟩
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦
      hF.norm_fermionCoupling_le' hUl r (fun p ↦ p.elim) h.hop i).trans ?_
    rw [nsmul_eq_mul]
    have hθ : 0 ≤ θ := (norm_nonneg _).trans (h.hop ⟨x, by have := h.lt; have := h.le; omega⟩)
    have h4 := (Finset.card_le_card h3).trans (Finset.card_map _).le
    gcongr
  -- the electric energy of the string
  have h3 : ∀ e ∈ S, a * C A * (1 - K * (θ / (a * c))) ≤
      ∑' k, a * C (k (.inl e)).1.1 * ‖Φ k‖ ^ 2 := fun e he ↦ by
    have he' : refLabel A o.1 x y e = A := refLabel_of_mem (by simpa [S] using he)
    have h4 := hΦ.flux 0 le_rfl e
    simp only [propagator_zero, he', mul_zero, zero_mul, add_zero] at h4
    set B := {z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n | (z (.inl e)).1.1 ≠ A}
    have h5 := FluxTail.hasSum_norm_sq Φ
    rw [hΦ.norm_eq_one, one_pow] at h5
    have h6 : Summable fun k ↦ B.indicator
      (1 : (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n) → ℝ) k * ‖Φ k‖ ^ 2 :=
      .of_nonneg_of_le (fun k ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (sq_nonneg _)) (fun k ↦ mul_le_of_le_one_left (sq_nonneg _)
          (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)) h5.summable
    have h7 : 0 ≤ a * C A := mul_nonneg h.coupling_pos.le (hC A)
    have h8 := ((h5.sub h6.hasSum).mul_left (a * C A))
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h4 1) h7) ?_
    refine hasSum_le (fun k ↦ ?_) h8 (Summable.hasSum ?_)
    · by_cases hk : k ∈ B
      · rw [Set.indicator_of_mem hk, Pi.one_apply, one_mul, sub_self, mul_zero]
        exact mul_nonneg (mul_nonneg h.coupling_pos.le (hC _)) (sq_nonneg _)
      · rw [Set.indicator_of_notMem hk, zero_mul, sub_zero, show (k (.inl e)).1.1 = A from
          not_not.1 hk]
    · refine .of_nonneg_of_le (fun k ↦ mul_nonneg (mul_nonneg h.coupling_pos.le (hC _))
        (sq_nonneg _)) (fun k ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hd
      exact (Finset.single_le_sum (f := fun e ↦ a * C (k (.inl e)).1.1)
        (fun e _ ↦ mul_nonneg h.coupling_pos.le (hC _)) (Finset.mem_univ e)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦
            mul_nonneg hM0 (quarkDefect_nonneg _ _)))
  have h4 := Finset.card_nsmul_le_sum S _ _ h3
  rw [nsmul_eq_mul, hS] at h4
  have h5 : E₀ + (y - x : ℕ) * (a * C A * (1 - K * (θ / (a * c))) - 4 * Fintype.card n * θ) =
      E₀ + (y - x : ℕ) * (a * C A * (1 - K * (θ / (a * c)))) -
        2 * ((y - x : ℕ) * (2 * Fintype.card n * θ)) := by ring
  rw [h5]
  refine sub_le_sub (add_le_add_right h4 E₀) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  convert h2

end MatterSites

end YangMills

end LGT

end
