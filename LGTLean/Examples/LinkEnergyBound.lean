/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GaussCells
import LGTLean.Reduction.SiteVacuumEnergy

/-!
# The energy of a state with electric flux on a set of links

For a lattice gauge theory with fermions on a finite lattice of any dimension, let `E₀` be a lower
bound of the Hamiltonian. The energy of a state `Φ` is at least `E₀` plus the mean electric energy
of any set `S` of links, up to twice the norm of the sum of the plaquettes and hopping terms that
act on `S` (`LGT.YangMills.MatterSites.le_energyForm_links`). There is no cutoff, and no condition
on the couplings. For a string of flux at strong coupling this means that its energy above the
vacuum grows with its length.
-/

open ManyBody Finset LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum LGT.SiteVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem MatterLattice

section Unit

variable {κ m V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The matrix units of a link are even operators on the link. -/
theorem siteUnit_mem_evenNet (t : V → m → ℂ) (μ₀ : m) (r : V ↪ ℕ) (e : E) (a a' : κ × m) :
    siteUnit (Finsupp.basisSingleOne : Module.Basis (κ × m) ℂ ((κ × m) →₀ ℂ)) (.inl e) a a' ∈
      (evenNet (E := E) κ t μ₀ r).region {.inl e} := by
  let _ := rankOrder r
  have h1 := siteUnit_mem_region (b := (Finsupp.basisSingleOne : Module.Basis (κ × m) ℂ _))
    (.inl e : E ⊕ V) a a'
  have h2 : ∀ s ∈ ({.inl e} : Finset (E ⊕ V)), s ≠ .inl e →
      ∀ a, vertexParity (E := E) (κ := κ) t μ₀ s a = 0 :=
    fun s hs hne ↦ (hne (mem_singleton.1 hs)).elim
  exact mem_fermionRegion_of_single h2 h1 fun x y _ ↦ rfl

end Unit

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {o : κ}

open Classical in
/-- **The energy of a state with electric flux on the links in `S`.** Let `K` be a set of states
that is preserved when a link of `S` is moved to the state `(o, μ₀)` without flux, for example all
states, and let `E₀` be a lower bound of the energies of the states in `K`, for `H = ∑_e a_e ev +
∑_v M_v + ∑_p (β_p tr U_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)`, with electric energies and
masses that are not negative. Then for every unit vector `Φ` of `K` with a finite mean of the
electric energy and of the mass

`E₀ + ∑_{e ∈ S} a_e ⟨Φ, ev_e Φ⟩ - 2 ‖B‖ ≤ ⟨Φ, H Φ⟩`,

where `B` is the sum of the plaquettes and hopping terms that contain a link of `S`. -/
theorem le_energyForm_links [Nonempty κ] (hF : IsFermionMatter bm matter τ q)
    (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) (μ₀ : m) {ev : κ → ℝ}
    (ho : ev o = 0) (hev : ∀ k, 0 ≤ ev k) {a : E → ℝ} (ha : ∀ e, 0 ≤ a e)
    {M : V → m → ℝ} (hM : ∀ v ν, 0 ≤ M v ν)
    (S : Finset E) {K : Set (ConfigL2 (E ⊕ V) (κ × m))}
    (hK : ∀ e ∈ S, ∀ y ∈ K, ∀ x, siteUnit (Finsupp.basisSingleOne : Module.Basis (κ × m) ℂ _)
      (.inl e) (o, μ₀) x y ∈ K) {E₀ : ℝ}
    (h : IsFormBound K (latticeEnergy ev a M)
      (∑ i, fermionCoupling b bm Λ matter τ r plaq β t i) E₀)
    {Φ : ConfigL2 (E ⊕ V) (κ × m)} (hΦK : Φ ∈ K) (hΦ : ‖Φ‖ = 1)
    (hd : Summable fun k ↦ latticeEnergy ev a M k * ‖Φ k‖ ^ 2) :
    E₀ + ∑ e ∈ S, ∑' k, a e * ev (k (.inl e)).1 * ‖Φ k‖ ^ 2 -
        2 * ‖∑ i with ∃ e ∈ S, .inl e ∈ fermionSites plaq i,
          fermionCoupling b bm Λ matter τ r plaq β t i‖ ≤
      energyForm (latticeEnergy ev a M) (∑ i, fermionCoupling b bm Λ matter τ r plaq β t i) Φ := by
  let T := fun i ↦ fermionCoupling b bm Λ matter τ r plaq β t i
  let u : E ⊕ V → κ × m → ℝ := Sum.elim (fun e x ↦ a e * ev x.1) fun _ _ ↦ 0
  let d : (E ⊕ V → κ × m) → ℝ := fun k ↦
    ∑ e ∈ Sᶜ, a e * ev (k (.inl e)).1 + ∑ v, M v (k (.inr v)).2
  let S' : Finset (E ⊕ V) := S.map Function.Embedding.inl
  let A := ∑ i with ¬∃ e ∈ S, .inl e ∈ fermionSites plaq i, T i
  let B := ∑ i with ∃ e ∈ S, .inl e ∈ fermionSites plaq i, T i
  have hS' : ∀ s ∈ S', ∃ e ∈ S, s = .inl e := fun s hs ↦ by
    obtain ⟨e, he, rfl⟩ := mem_map.1 hs
    exact ⟨e, he, rfl⟩
  have hAB : ∑ i, T i = A + B := by
    rw [add_comm]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hdu : latticeEnergy ev a M = fun k ↦ d k + ∑ s ∈ S', u s (k s) := funext fun k ↦ by
    simp only [d, S', sum_map]
    change _ = _ + ∑ e ∈ S, a e * ev (k (.inl e)).1
    rw [latticeEnergy, ← sum_add_sum_compl S fun e ↦ a e * ev (k (.inl e)).1]
    ring
  have hu0 : ∀ s x, 0 ≤ u s x := fun s x ↦ by
    rcases s with e | v
    exacts [mul_nonneg (ha e) (hev _), le_rfl]
  have hd0 : ∀ k, 0 ≤ d k := fun k ↦ add_nonneg
    (sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hev _)) (sum_nonneg fun v _ ↦ hM v _)
  have hle : ∀ {g : (E ⊕ V → κ × m) → ℝ}, (∀ k, 0 ≤ g k) → (∀ k, g k ≤ latticeEnergy ev a M k) →
      Summable fun k ↦ g k * ‖Φ k‖ ^ 2 := fun h0 h1 ↦
    .of_nonneg_of_le (fun k ↦ mul_nonneg (h0 k) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (h1 k) (sq_nonneg _)) hd
  change IsFormBound K _ (∑ i, T i) E₀ at h
  change _ ≤ energyForm _ (∑ i, T i) Φ
  rw [hAB, hdu] at h ⊢
  have h1 := le_energyForm (o := (o, μ₀)) (S := S') (u := u) (fun s hs ↦ ?_) (fun s hs k x ↦ ?_)
    (fun s hs x x' ↦ ?_) (fun s hs y hy x ↦ ?_) h hΦK hΦ (hle hd0 fun k ↦ ?_)
    fun s hs ↦ hle (fun k ↦ hu0 s _) fun k ↦ ?_
  · rw [show ∑ s ∈ S', ∑' k, u s (k s) * ‖Φ k‖ ^ 2 = _ from sum_map _ _ _] at h1
    exact h1
  · obtain ⟨e, -, rfl⟩ := hS' s hs
    change a e * ev o = 0
    rw [ho, mul_zero]
  · obtain ⟨e, he, rfl⟩ := hS' s hs
    refine congrArg₂ (· + ·) (sum_congr rfl fun e' he' ↦ ?_) (sum_congr rfl fun v _ ↦ ?_)
    · rw [Function.update_of_ne fun h0 ↦ ne_of_mem_of_not_mem he (mem_compl.1 he')
        (Sum.inl_injective h0).symm]
    · rw [Function.update_of_ne Sum.inr_ne_inl]
  · obtain ⟨e, he, rfl⟩ := hS' s hs
    refine Commute.sum_right _ _ _ fun i hi ↦ ?_
    refine (evenNet (E := E) κ q μ₀ r).commute_of_disjoint ?_ (siteUnit_mem_evenNet q μ₀ r e x x')
      (hF.fermionCoupling_mem_evenNet r hU i)
    rw [disjoint_singleton_left]
    exact fun h0 ↦ (mem_filter.1 hi).2 ⟨e, he, h0⟩
  · obtain ⟨e, he, rfl⟩ := hS' s hs
    exact hK e he y hy x
  · rw [hdu]
    exact le_add_of_nonneg_right (sum_nonneg fun s _ ↦ hu0 s _)
  · rw [hdu]
    exact (single_le_sum (f := fun s ↦ u s (k s)) (fun s _ ↦ hu0 s _) hs).trans
      (le_add_of_nonneg_left (hd0 k))

end MatterSites

end YangMills

end LGT

end
