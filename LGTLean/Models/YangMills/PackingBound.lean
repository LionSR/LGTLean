/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.CutoffSelection
import LGTLean.Models.YangMills.StaticSpectrum
import LGTLean.Reduction.ProductVacuum.PackingEnclosure

/-!
# A bound on the magnetic energy that is quadratic in the coupling

*Setting.* For the Hamiltonian `∑_e a_e E_e² + ∑_p (β_p tr U_p + h.c.)` with static matter,
`IsCutoffError … r` (`StaticSpectrum.lean`) says: for every cutoff, a finite set of basis functions
on each link, every eigenvalue above the vacuum energy that belongs to the gauge-invariant sector
differs from the electric energy of some configuration by at most `r J`, where `J` is the set of
links that are excited in the configuration. At strong coupling `r J = ε |J|` is possible, with
`ε = dressingError v k d`, linear in the bound `v` of the magnetic terms; here a plaquette has at
most `k` links and a link lies in at most `d` plaquettes.

A plaquette operator can remove the flux of a link only if the link has the energy `C` of the
defining representation. Suppose that in every plaquette a nonempty set `M_p` of links is chosen and
that in the sector in question no link of `M_p` outside an exceptional set `B J` has this energy,
where `B J` contains every `M_p` that `J` contains. Then the bound improves to

  `r J = ε² (2 k d / g + (k + 1) / Δ) |J| + (g / 2) |B J|`

for every `g > 0` with `4 k d ε ≤ g`, where `Δ > 0` is a lower bound of the electric energy of an
excited link with `(k + 1) ε ≤ Δ`. It is quadratic in `ε` on the excited links, and every
exceptional link costs `g / 2`.

## Main definitions

* `LGT.YangMills.packingError`: the coefficient of `|J|`.

## Main results

* `LGT.YangMills.isCutoffError_packing`: the bound with two free parameters.
* `LGT.YangMills.isCutoffError_quadratic`: the bound displayed above.
-/

open Matrix ManyBody MeasureTheory LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ}
  {P : Type*} [Fintype P]
  {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
  {C τ c Δ v : ℝ} {k d : ℕ}

/-- Let every plaquette visit each of its links once and let `E²` have the value `C ≠ 0` on the
defining representation. Let `M_p` be a nonempty set of links in every nonempty plaquette, let `B J`
contain `M_p` whenever `J` does, and let no link of `M_p` outside `B J` have the energy `C` in a
gauge-invariant state with the excited links `J`. Then, for `0 < τ ≤ 1` and `c > 0` with
`ε (k + 1) ≤ c Δ`, `ε = dressingError v k d`, the number `ε ((τ + c) |J| + (k d / τ) |B J|)` is a
cutoff error. -/
theorem isCutoffError_packing
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1) (h₀ : C ≠ 0)
    (hp : ∀ i, (plaq i).2.links.card = (plaq i).2.length)
    {M : P → Finset E} (hM : ∀ i, M i ⊆ (plaq i).2.links ∧
      ((plaq i).2.links.Nonempty → (M i).Nonempty))
    (B : Finset E → Finset E)
    (hb : ∀ J i, M i ⊆ J → M i ⊆ B J)
    (hfree : ∀ ξ ∈ physicalLinkEnergies Λ matter T,
      ∀ i, ∀ e ∈ M i, e ∉ B (Finset.univ.filter fun e ↦ ξ e ≠ 0) → ξ e ≠ C)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hc : 0 < c)
    (hle : dressingError v k d * (k + 1) ≤ c * Δ) :
    IsCutoffError Λ matter T μ hD hU a plaq β Δ v k d
      (fun J ↦ dressingError v k d * ((τ + c) * J.card + k * (d : ℝ) / τ * (B J).card)) := by
  classical
  intro κ _ F b ev s o S E₁ hd hcl t φ hφ ht hrow
  refine hcl.packing_enclosure hτ hτ' hc hle hM B hb hφ ht ?_ ?_
  · intro i x y hy hn hxy e he
    apply (ProductVacuum.mem_excited _).mpr
    intro hx
    have hev := IsDressedCutoff.ev_of_cutoffInteraction_vacuum hC hd (hp i) hxy ((hM i).1 he) hx
    apply hfree _ (hrow y hy) i e he ?_ hev
    intro h
    apply hn
    apply ProductVacuum.meeting_subset_nearbyTerms
    refine (ProductVacuum.mem_meeting _).mpr ⟨e, (hM i).1 he, ?_⟩
    rw [excited_eq_excitedLinks hd.vacuum]
    exact h
  · intro i x hx
    ext e
    rw [ProductVacuum.mem_excited]
    constructor
    · intro hn
      by_contra he
      exact hn (((hcl.1.isLocal i).excited_iff _ _ hx e he).mpr rfl)
    · intro he hz
      have hev := IsDressedCutoff.ev_of_cutoffInteraction_vacuum hC hd (hp i) hx he hz
      exact h₀ (hev.symm.trans ((hd.vacuum o).mpr rfl))

/-- The coefficient `η² (2 k d / g + (k + 1) / Δ)` of the number of excited links in the quadratic
bound. Every exceptional link costs the energy `g / 2`, and `Δ` is a lower bound of the electric
energy of an excited link. -/
def packingError (g Δ η : ℝ) (k d : ℕ) : ℝ :=
  η ^ 2 * (2 * k * d / g + (k + 1) / Δ)

private theorem packing_parameters {g Δ η : ℝ} {k d : ℕ}
    (hg : 0 < g) (hΔ : 0 < Δ) (hη : 0 < η) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hw : η * (k + 1) ≤ Δ) (hsmall : 4 * k * d * η ≤ g) :
    ∃ τ c : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 0 < c ∧ η * (k + 1) ≤ c * Δ ∧
      packingError g Δ η k d = η * (τ + c) ∧ η * (k * (d : ℝ) / τ) = g / 2 ∧
      η * (τ + c) ≤ g / 2 := by
  let τ := 2 * k * d * η / g
  let c := η * (k + 1) / Δ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ : τ ≤ 1 := (div_le_iff₀ hg).mpr (by linarith only [hsmall, hg])
  have hc : c ≤ 1 := (div_le_one hΔ).mpr hw
  refine ⟨τ, c, by unfold τ; positivity, hτ, by unfold c; positivity, ?_, ?_, ?_, ?_⟩
  · unfold c
    rw [div_mul_cancel₀ _ hΔ.ne']
  · unfold packingError τ c
    ring
  · unfold τ
    field_simp
  have h := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hk' hd') hη.le
  linarith only [h, hsmall, mul_le_mul_of_nonneg_left (add_le_add hτ hc) hη.le]

omit [DecidableEq V] [Fintype V] [Fintype E] in
/-- At strong coupling, for `ε = dressingError v k d` and `4 k d ε ≤ g`, the coefficient
`packingError g Δ ε k d` lies in `[0, g / 2]`. -/
theorem IsStrongCoupling.packingError_mem_Icc {N : ℕ} {g : ℝ}
    (hs : IsStrongCoupling Λ N a plaq β C Δ v k d)
    (hg : 0 < g) (hsmall : 4 * k * d * dressingError v k d ≤ g) :
    packingError g Δ (dressingError v k d) k d ∈ Set.Icc 0 (g / 2) := by
  have hη : 0 ≤ dressingError v k d := by
    have := hs.nonneg
    unfold dressingError
    positivity
  rcases hη.eq_or_lt with h | h
  · simp [← h, packingError, (half_pos hg).le]
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun he ↦ by simp [he, dressingError] at h
  obtain ⟨τ, c, hτ, _, hc, _, he, _, hle⟩ :=
    packing_parameters hg hs.pos h hs.one_le hd hs.weak hsmall
  rw [he]
  exact ⟨by positivity, hle⟩

/-- **The quadratic bound.** Under the hypotheses of `isCutoffError_packing` on the sets `M_p` and
`B J`, at strong coupling and for `g > 0` with `4 k d ε ≤ g`, `ε = dressingError v k d`, the number
`packingError g Δ ε k d · |J| + (g / 2) |B J|` is a cutoff error. Here `|J|` is the number of
excited links. Vanishing couplings are included. -/
theorem isCutoffError_quadratic {g : ℝ} {γ : P → ℂ}
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1) (h₀ : C ≠ 0)
    (hp : ∀ i, (plaq i).2.links.card = (plaq i).2.length)
    {M : P → Finset E} (hM : ∀ i, M i ⊆ (plaq i).2.links ∧
      ((plaq i).2.links.Nonempty → (M i).Nonempty))
    (B : Finset E → Finset E)
    (hb : ∀ J i, M i ⊆ J → M i ⊆ B J)
    (hfree : ∀ ξ ∈ physicalLinkEnergies Λ matter T,
      ∀ i, ∀ e ∈ M i, e ∉ B (Finset.univ.filter fun e ↦ ξ e ≠ 0) → ξ e ≠ C)
    {N : ℕ} (hs : IsStrongCoupling Λ N a plaq β c Δ v k d)
    (hg : 0 < g) (hsmall : 4 * k * d * dressingError v k d ≤ g) :
    IsCutoffError Λ matter T μ hD hU a plaq γ Δ v k d
      (fun J ↦ packingError g Δ (dressingError v k d) k d * J.card + g / 2 * (B J).card) := by
  have hη : 0 ≤ dressingError v k d := by
    have := hs.nonneg
    unfold dressingError
    positivity
  intro κ _ F b ev s o S E₁ hd hcl t φ hφ ht hrow
  rcases hη.eq_or_lt with h | h
  · obtain ⟨y, hy, hb⟩ := hcl.enclosure hφ ht
    refine ⟨y, hy, hb.trans ?_⟩
    change dressingError v k d * _ ≤ _
    simp only [← h, packingError, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add]
    positivity
  have hd' : 1 ≤ d := Nat.pos_of_ne_zero fun he ↦ by simp [he, dressingError] at h
  obtain ⟨τ, c, hτ, hτ', hc, hle, he, hcost, _⟩ :=
    packing_parameters hg hs.pos h hs.one_le hd' hs.weak hsmall
  obtain ⟨y, hy, hy'⟩ :=
    isCutoffError_packing hC h₀ hp hM B hb hfree hτ hτ' hc hle hd hcl hφ ht hrow
  refine ⟨y, hy, ?_⟩
  dsimp only at hy'
  rw [mul_add, ← mul_assoc, ← mul_assoc (dressingError _ _ _) (_ / _), ← he, hcost] at hy'
  exact hy'

end LGT.YangMills
