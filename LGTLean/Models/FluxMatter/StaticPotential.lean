/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Screening
import LGTLean.Reduction.LocalExcitation

/-!
# The static potential of `U(1)` gauge theory with fermions at strong coupling

`U(1)` gauge theory with one fermionic mode at every vertex of a finite lattice, without truncation
of the fluxes,

`H = (g²/2) Σ_e l_e² + Σ_x m_x n_x - (1/(2g²)) Σ_p (U_p + U_p†) +
  Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`,

is considered with static charges `q` in addition to those of the state without flux and with the
occupations `s`, which have the least mass energy: Gauss' law is `n_x = (div l)_x + s_x + q_x`. Let
`E(q)` be the least energy. Let every vertex be an end of at most `z` links and every link lie in at
most `b` plaquettes, let `|t_e| ≤ v`, and `1/g² ≤ v` if there are plaquettes.

**The energy of static charges is the classical energy.** Let

`V_κ(q) = min { Σ_{x, n_x ≠ s_x} |m_x| + κ Σ_e l_e² }`

be the least mass and electric energy of the occupations `n` and the fluxes `l` that obey Gauss' law
with the charges `q`: the charges are joined by flux, or screened by fermions, whichever costs less.
Then, with `λ = 8 z (z + 1) (b + 1) v`,

`E(q) - E(0) ≥ V_κ(q) - λ Σ_x |q_x|`, `κ = g²/2 - 3 λ`

(`LGT.FluxMatter.add_le_groundEnergy_charges`), and if `12 λ ≤ g²`, for all `(n, l)` that obey
Gauss' law, and such that `n` differs from `s` on a set `F` of vertices with `|F| ε² ≤ 1/2`,

`E(q) - E(0) ≤ Σ_{x ∈ F} |m_x| + (g²/2) (1 + 4 ε²/3) Σ_e l_e² + ε √(2 |F|) Σ_{e at F} |t_e|`,

`ε = 48 z (b + 1) v/g²` (`LGT.FluxMatter.groundEnergy_charges_le`). The bounds do not depend on the
size of the lattice. For a pair of charges `1` at `x` and `-1` at `y` the energy of the string,
`g²/2` times the distance, competes with the mass energy of a pair of fermions
(`LGT.FluxMatter.min_le_groundEnergy_pair`, `LGT.FluxMatter.groundEnergy_pair_le_string`,
`LGT.FluxMatter.groundEnergy_pair_le_broken`): **the string breaks**. For the hypercubic lattice see
`LGTLean/Examples/StaggeredQEDStringBreaking.lean`.

*The argument.* In the variables of the excitations
(`LGTLean/Models/FluxMatter/StrongCoupling.lean`) the Hamiltonian has the same local coefficients
for all static charges, since the signs of the fermions that the charges change are absorbed into
the basis states (`LGT.FluxMatter.isFluxSign`). For the lower bound the cluster of excited vertices
and links at the charges is removed from the state, which leaves a state without additional charges
(`LGT.FluxTail.IsLocalShiftSystem.add_le_groundEnergy_of_removal`). For the upper bound the
occupations and the fluxes of the ground state are changed by those of the classical configuration
(`LGT.FluxMatter.groundEnergy_flip_add_le`); that this costs little more than the classical energy
follows from a bound on the fluctuations of the vacuum: the occupation of a vertex differs from `s`
with a probability of at most `ε²`, and the mean value of `l_e²` is at most `ε²/3`
(`LGT.FluxMatter.vacuum_fluctuations_le`), which is proved by the same removal of a cluster. Neither
an expansion nor the gap is used.

The Hamiltonian is that of arXiv:1503.02312, lines 450–530 and 1960–2010; for string breaking see
arXiv:1505.04441 and arXiv:1509.00246. The statements, the proof and the constants are the library's
own.

## Main definitions

* `LGT.FluxMatter.Adjacent` — neighbouring vertices and links.
* `LGT.FluxMatter.excessMass` — the mass energy relative to `s`.
* `LGT.FluxMatter.pairCharge` — two opposite static charges.

## Main results

* `LGT.FluxMatter.IsExcitation.restrict_of_adjacent` — Gauss' law for a part of an excitation.
* `LGT.FluxMatter.vacuum_fluctuations_le` — **the fluctuations of the vacuum**.
* `LGT.FluxMatter.add_le_groundEnergy_charges`, `LGT.FluxMatter.groundEnergy_charges_le` — **the
  energy of static charges is the classical energy**, up to small corrections.
* `LGT.FluxMatter.min_le_groundEnergy_pair`, `LGT.FluxMatter.groundEnergy_pair_le_string`,
  `LGT.FluxMatter.groundEnergy_pair_le_broken` — pairs of charges.
-/

open Finset
open scoped lp

noncomputable section

namespace LGT

namespace FluxMatter

open FluxTail ClusterAlgebra

variable {V E : Type*} [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {m : V → ℝ}
  {t : E → ℂ} {s : V → Bool} {q q' : V → ℤ} {l : V ⊕ E → ℤ} {z b : ℕ} {v : ℝ}

/-! ### Neighbouring vertices and links -/

/-- The vertex `x` and the links at `x`. -/
def siteStar (Λ : Lattice V E) (x : V) : Finset (V ⊕ E) := ({x} : Finset V).disjSum (star Λ x)

/-- Two vertices or links are neighbours if they are equal, or a link and its end, or two links with
a common end. -/
def Adjacent (Λ : Lattice V E) (i j : V ⊕ E) : Prop := ∃ x, i ∈ siteStar Λ x ∧ j ∈ siteStar Λ x

omit [DecidableEq E] [Fintype V] in
theorem inl_mem_siteStar {w x : V} : (.inl w : V ⊕ E) ∈ siteStar Λ x ↔ w = x := by
  rw [siteStar, inl_mem_disjSum, mem_singleton]

omit [DecidableEq E] [Fintype V] in
theorem inr_mem_siteStar {e : E} {x : V} :
    (.inr e : V ⊕ E) ∈ siteStar Λ x ↔ Λ.src e = x ∨ Λ.dst e = x := by
  rw [siteStar, inr_mem_disjSum, star, mem_filter, and_iff_right (mem_univ e)]

omit [DecidableEq E] [Fintype V] in
/-- **The number of neighbours.** -/
theorem exists_card_le_of_adjacent (hz : ∀ x, (star Λ x).card ≤ z) (i : V ⊕ E) :
    ∃ N : Finset (V ⊕ E), N.card ≤ 2 * (z + 1) ∧ i ∈ N ∧ ∀ j, Adjacent Λ i j → j ∈ N := by
  classical
  have h1 : ∀ x, (siteStar Λ x).card ≤ z + 1 := fun x ↦ by
    rw [siteStar, card_disjSum, card_singleton, add_comm]
    exact Nat.add_le_add_right (hz x) 1
  cases i with
  | inl w =>
    refine ⟨siteStar Λ w, (h1 w).trans (by omega), inl_mem_siteStar.2 rfl, ?_⟩
    rintro j ⟨x, h2, h3⟩
    rwa [inl_mem_siteStar.1 h2]
  | inr e =>
    refine ⟨siteStar Λ (Λ.src e) ∪ siteStar Λ (Λ.dst e), (card_union_le _ _).trans ?_,
      mem_union_left _ (inr_mem_siteStar.2 (Or.inl rfl)), ?_⟩
    · have h2 := h1 (Λ.src e)
      have h3 := h1 (Λ.dst e)
      omega
    · rintro j ⟨x, h2, h3⟩
      rcases inr_mem_siteStar.1 h2 with rfl | rfl
      · exact mem_union_left _ h3
      · exact mem_union_right _ h3

omit [DecidableEq E] [Fintype V] in
/-- The divergence at a vertex depends on the links at the vertex. -/
theorem divergence_congr_star {x y : E → ℤ} {w : V}
    (h : ∀ e, (.inr e : V ⊕ E) ∈ siteStar Λ w → x e = y e) :
    Λ.divergence x w = Λ.divergence y w := by
  rw [Lattice.divergence, Lattice.divergence]
  congr 1 <;> refine sum_congr rfl fun e _ ↦ ?_
  · split_ifs with h1
    · exact h e (inr_mem_siteStar.2 (Or.inl h1))
    · rfl
  · split_ifs with h1
    · exact h e (inr_mem_siteStar.2 (Or.inr h1))
    · rfl

omit [Fintype V] in
/-- **Gauss' law for a part of an excitation**: the restriction of an excitation with static charges
`q` to a set `B`, such that no excited neighbours connect `B` with the complement, is an excitation
with the charges of the vertices at which `B` contains something excited. -/
theorem IsExcitation.restrict_of_adjacent (hl : IsExcitation Λ s q l) {B : Finset (V ⊕ E)}
    (hB : ∀ i ∈ B, ∀ j ∉ B, Adjacent Λ i j → l i = 0 ∨ l j = 0)
    (h1 : ∀ x, (∃ i ∈ B, i ∈ siteStar Λ x ∧ l i ≠ 0) → q' x = q x)
    (h2 : ∀ x, (∀ i ∈ B, i ∈ siteStar Λ x → l i = 0) → q' x = 0) :
    IsExcitation Λ s q' (restrict B l) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [restrict_apply]
    split_ifs
    · exact hl.1 x
    · exact Or.inl rfl
  · by_cases h : ∃ i ∈ B, i ∈ siteStar Λ x ∧ l i ≠ 0
    · have h3 : ∀ j ∈ siteStar Λ x, restrict B l j = l j := fun j hj ↦ by
        rw [restrict_apply]
        by_cases h4 : j ∈ B
        · rw [ite_eq_left h4]
        · obtain ⟨i, h5, h6, h7⟩ := h
          rw [ite_eq_right h4, (hB i h5 j h4 ⟨x, h6, hj⟩).resolve_left h7]
      rw [h3 _ (inl_mem_siteStar.2 rfl), hl.2 x, h1 x h,
        divergence_congr_star (x := fun e ↦ restrict B l (.inr e)) fun e he ↦ h3 _ he]
    · push Not at h
      have h3 : ∀ j ∈ siteStar Λ x, restrict B l j = 0 := fun j hj ↦ by
        rw [restrict_apply]
        by_cases h4 : j ∈ B
        · rw [ite_eq_left h4, h j h4 hj]
        · rw [ite_eq_right h4]
      rw [h3 _ (inl_mem_siteStar.2 rfl), h2 x h,
        divergence_congr_star (x := fun e ↦ restrict B l (.inr e)) (y := 0)
          fun e he ↦ h3 _ he]
      simp

/-! ### The classical energy -/

/-- **The mass energy of the occupations `occ` relative to `s`.** -/
def excessMass (s : V → Bool) (m : V → ℝ) (occ : V → Bool) : ℝ :=
  ∑ x, if occ x = s x then 0 else excitationMass s m x

omit [LinearOrder V] in
theorem flipMass_filter_ne (occ : V → Bool) :
    flipMass (univ.filter fun x ↦ occ x ≠ s x) s m = excessMass s m occ := by
  rw [flipMass, excessMass, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : occ x = s x <;> simp [h, excitationMass]

omit [LinearOrder V] [DecidableEq E] in
/-- The energy of the variables of a configuration. -/
theorem sum_excitationEnergy (c : (V → Bool) × (E → ℤ)) :
    ∑ i, excitationEnergy s g m i (excitation s c i) =
      excessMass s m c.1 + g ^ 2 / 2 * ∑ e, (c.2 e : ℝ) ^ 2 := by
  rw [Fintype.sum_sum_type, mul_sum, excessMass]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [excitationEnergy, excitation, Sum.elim_inl]
  by_cases h : c.1 x = s x <;> simp [h]

omit [DecidableEq E] in
/-- The energy per excited vertex or link. -/
theorem mul_card_le_sum_excitationEnergy (hs : ∀ x, 0 ≤ excitationMass s m x)
    (hl : IsExcitation Λ s 0 l) :
    g ^ 2 / 6 * (univ.filter fun i ↦ l i ≠ 0).card ≤ ∑ i, excitationEnergy s g m i (l i) := by
  refine le_trans ?_ (mul_sum_sq_le_sum_excitationEnergy hs l)
  have h1 := mul_le_mul_of_nonneg_left (card_excitation_le hl) (by positivity : 0 ≤ g ^ 2 / 6)
  linarith

/-! ### The lower bound -/

/-- **A lower bound of the energy of static charges at strong coupling: the classical energy.** Let
every vertex be an end of at most `z` links and every link lie in at most `b` plaquettes, let
`|t_e| ≤ v`, and `1/g² ≤ v` if there are plaquettes, and let the occupations `s` have the least mass
energy. Let `m₀` be a lower bound of the classical energy

`Σ_{x, n_x ≠ s_x} |m_x| + (g²/2 - 3 λ) Σ_e l_e²`, `λ = 8 z (z + 1) (b + 1) v`,

of all occupations `n` and fluxes `l` that obey Gauss' law with the static charges `s + q`. Then the
least energy with these static charges is at least `m₀ - λ Σ_x |q_x|` above the least energy with
the static charges `s`. -/
theorem add_le_groundEnergy_charges (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hz : ∀ x, (star Λ x).card ≤ z) (hb : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ b)
    (hv : 0 ≤ v) (hvp : P → (g ^ 2)⁻¹ ≤ v) (hvt : ∀ e, ‖t e‖ ≤ v)
    (hq : ∃ c, staticCharge Λ c = occNum s + q) {m₀ : ℝ}
    (hm₀ : ∀ c, staticCharge Λ c = occNum s + q → m₀ ≤ excessMass s m c.1 +
      (g ^ 2 / 2 - 24 * (z * (z + 1) * (b + 1)) * v) * ∑ e, (c.2 e : ℝ) ^ 2) :
    (hopData Λ plaq g m t).groundEnergy (vacuumSector Λ s) +
        (m₀ - 8 * (z * (z + 1) * (b + 1)) * v * ∑ x, |(q x : ℝ)|) ≤
      (hopData Λ plaq g m t).groundEnergy {c | staticCharge Λ c = occNum s + q} := by
  classical
  by_cases hq0 : q = 0
  · subst hq0
    have h1 : m₀ ≤ 0 := (hm₀ (s, 0) (funext fun x ↦ by
      simp [staticCharge, Lattice.divergence])).trans_eq (by simp [excessMass])
    rw [add_zero]
    refine (add_le_add le_rfl ?_).trans_eq (add_zero _)
    simpa using h1
  have hr : Function.Injective fun e ↦ (Fintype.equivFin E e : ℕ) :=
    Fin.val_injective.comp (Fintype.equivFin E).injective
  have h0 := isFluxSign (plaq := plaq) hΛ (occNum s) 0 hr
  rw [add_zero] at h0
  have h1 := isLocalShiftSystem (m := m) hΛ h0 hvp hvt
  have h2 := isShiftChart (m := m) (isFluxSign (plaq := plaq) hΛ (occNum s) q hr) hvp hvt
  set F : Finset (V ⊕ E) := univ.filter fun i ↦ ∃ x, q x ≠ 0 ∧ i ∈ siteStar Λ x with hF
  have hFmem : ∀ {i x}, q x ≠ 0 → i ∈ siteStar Λ x → i ∈ F := fun h3 h4 ↦
    mem_filter.2 ⟨mem_univ _, _, h3, h4⟩
  -- at a charged vertex something is excited
  have hex : ∀ l, IsExcitation Λ s q l → ∀ x, q x ≠ 0 → ∃ i ∈ siteStar Λ x, l i ≠ 0 :=
    fun l hl x hx ↦ by
      by_contra h3
      push Not at h3
      have h4 := hl.2 x
      rw [h3 _ (inl_mem_siteStar.2 rfl), divergence_congr_star (x := fun e ↦ l (.inr e)) (y := 0)
        fun e he ↦ h3 _ he] at h4
      simp at h4
      exact hx h4.symm
  have hsep : ∀ l : V ⊕ E → ℤ, ∀ i ∈ clusterAt (Adjacent Λ) F l, ∀ j ∉ clusterAt (Adjacent Λ) F l,
      Adjacent Λ i j → l i = 0 ∨ l j = 0 := fun l i hi j hj hij ↦ eq_zero_or_of_clusterAt hi hj hij
  -- the cluster at the charges contains all charges
  have hA : ∀ l, IsExcitation Λ s q l →
      IsExcitation Λ s q (restrict (clusterAt (Adjacent Λ) F l) l) := fun l hl ↦
    hl.restrict_of_adjacent (hsep l) (fun _ _ ↦ rfl) fun x h3 ↦ by
      by_contra h4
      obtain ⟨i, h5, h6⟩ := hex l hl x h4
      exact h6 (h3 i (mem_clusterAt_of_mem (hFmem h4 h5) h6) h5)
  have hn := card_filter_mem_excitationSupport_le (plaq := plaq) hz hb
  have h3 := h1.add_le_groundEnergy_of_removal h2 (d₀ := -∑ x, |m x|) neg_sum_abs_le_diag hv hn
    (isClusterChoice_clusterAt (Adjacent Λ) F) (z := 2 * (z + 1)) (fun l hl ↦ ?_)
    (fun l hl h3 ↦ ?_) (fun l hl ↦ ?_) hq
    (m := m₀ - 8 * (z * (z + 1) * (b + 1)) * v * ∑ x, |(q x : ℝ)|) fun l hl ↦ ?_
  · exact h3
  · have h4 : l - restrict (clusterAt (Adjacent Λ) F l) l =
        restrict (clusterAt (Adjacent Λ) F l)ᶜ l := by
      funext i
      rw [Pi.sub_apply, restrict_apply, restrict_apply]
      by_cases h5 : i ∈ clusterAt (Adjacent Λ) F l <;> simp [h5]
    rw [h4]
    refine hl.restrict_of_adjacent (fun i hi j hj hij ↦ ?_) (fun x h5 ↦ ?_) fun _ _ ↦ rfl
    · rw [mem_compl] at hi
      rw [mem_compl, not_not] at hj
      obtain ⟨x, h5, h6⟩ := hij
      exact (hsep l j hj i hi ⟨x, h6, h5⟩).symm
    · by_contra h6
      obtain ⟨i, h7, h8, h9⟩ := h5
      exact mem_compl.1 h7 (mem_clusterAt_of_mem (hFmem (Ne.symm h6) h8) h9)
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 hq0
    obtain ⟨i, h4, h5⟩ := hex l hl x hx
    exact h5 (clusterAt_eq_empty_iff.1 h3 i (hFmem hx h4))
  · refine card_clusterHull_le (exists_card_le_of_adjacent hz) fun i hi ↦ ?_
    obtain ⟨x, h4, h5⟩ := (mem_filter.1 hi).2
    obtain ⟨j, h6, h7⟩ := hex l hl x h4
    exact Or.inr ⟨j, mem_clusterAt_of_mem (hFmem h4 h6) h7, x, h6, h5⟩
  · obtain ⟨c, hc, h4⟩ := isExcitation_iff.1 (hA l hl)
    have h5 := card_excitation_le_add (hA l hl)
    have h6 : (univ.filter fun i ↦ restrict (clusterAt (Adjacent Λ) F l) l i ≠ 0) =
        clusterAt (Adjacent Λ) F l := by
      ext i
      rw [mem_filter, restrict_apply]
      by_cases hi : i ∈ clusterAt (Adjacent Λ) F l
      · simp [hi, ne_zero_of_mem_clusterAt hi]
      · simp [hi]
    have h7 : ∑ i ∈ clusterAt (Adjacent Λ) F l, excitationEnergy s g m i (l i) =
        excessMass s m c.1 + g ^ 2 / 2 * ∑ e, (c.2 e : ℝ) ^ 2 := by
      rw [← sum_excitationEnergy, h4, ← sum_subset (subset_univ (clusterAt (Adjacent Λ) F l))
        fun i _ hi ↦ by rw [restrict_apply, ite_eq_right hi, h1.map_zero]]
      exact sum_congr rfl fun i hi ↦ by rw [restrict_apply, ite_eq_left hi]
    have h8 : ∀ e, restrict (clusterAt (Adjacent Λ) F l) l (.inr e) = c.2 e := fun e ↦ by
      rw [← h4]
      rfl
    simp only [h8] at h5
    rw [h6] at h5
    rw [h7]
    have h9 := hm₀ c hc
    have h10 := mul_le_mul_of_nonneg_left h5
      (by positivity : 0 ≤ 8 * (z * (z + 1) * (b + 1) : ℝ) * v)
    push_cast
    nlinarith

/-! ### The fluctuations of the vacuum -/

/-- **The fluctuations of the vacuum at strong coupling.** Let `Ω` be a normalized ground state with
the static charges `s`, let `96 z (z + 1) (b + 1) v ≤ g²`, and `ε = 48 z (b + 1) v / g²`. Then the
probability that the occupation of a vertex differs from `s` is at most `ε²`, and the mean value of
the square of the flux of a link is at most `ε²/3`, whatever the size of the lattice. The gap and
the uniqueness of the ground state are not used. -/
theorem vacuum_fluctuations_le (hg : g ≠ 0) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hs : ∀ x, 0 ≤ excitationMass s m x) (hz : ∀ x, (star Λ x).card ≤ z)
    (hb : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ b)
    (hv : 0 ≤ v) (hvp : P → (g ^ 2)⁻¹ ≤ v) (hvt : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 96 * (z * (z + 1) * (b + 1)) * v ≤ g ^ 2)
    {Ω : ℓ²((V → Bool) × (E → ℤ), ℂ)} (hΩ1 : ‖Ω‖ = 1) (hΩS : ∀ c ∉ vacuumSector Λ s, Ω c = 0)
    (hΩ : ∀ c, (hopData Λ plaq g m t).act Ω c =
      (hopData Λ plaq g m t).groundEnergy (vacuumSector Λ s) * Ω c) :
    (∀ x, ‖cut {c | c.1 x ≠ s x} Ω‖ ^ 2 ≤ (48 * (z * (b + 1)) * v / g ^ 2) ^ 2) ∧
      ∀ e, meanFluxSq Ω e ≤ (48 * (z * (b + 1)) * v / g ^ 2) ^ 2 / 3 := by
  classical
  have hg2 : 0 < g ^ 2 := by positivity
  have hr : Function.Injective fun e ↦ (Fintype.equivFin E e : ℕ) :=
    Fin.val_injective.comp (Fintype.equivFin E).injective
  have h0 := isFluxSign (plaq := plaq) hΛ (occNum s) 0 hr
  rw [add_zero] at h0
  have h1 := isLocalShiftSystem (m := m) hΛ h0 hvp hvt
  have hn := card_filter_mem_excitationSupport_le (plaq := plaq) hz hb
  have hsym : ∀ i j, Adjacent Λ i j → Adjacent Λ j i := fun i j ⟨x, h2, h3⟩ ↦ ⟨x, h3, h2⟩
  have hQ : ∀ l B, IsExcitation Λ s 0 l →
      (∀ i ∈ B, ∀ j ∉ B, Adjacent Λ i j → l i = 0 ∨ l j = 0) →
        IsExcitation Λ s 0 (restrict B l) := fun l B hl hB ↦
    hl.restrict_of_adjacent hB (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have hΩ' : ∀ c, (hopData Λ plaq g m t).diag c * Ω c + hoppingPart (hopData Λ plaq g m t) Ω c =
      (hopData Λ plaq g m t).groundEnergy (vacuumSector Λ s) * Ω c := fun c ↦ by
    rw [← act_eq, hΩ]
  have hsmall' : 2 * ((2 * (z * (b + 1)) : ℕ) : ℝ) * ((2 * (z + 1) : ℕ) : ℝ) * v ≤
      g ^ 2 / 12 := by
    push_cast
    linarith
  have hsmall2 : 2 * ((2 * (z * (b + 1)) : ℕ) : ℝ) * ((2 * (z + 1) : ℕ) : ℝ) * v < g ^ 2 / 6 := by
    linarith
  have hε : (2 * ((2 * (z * (b + 1)) : ℕ) : ℝ) * v /
      (g ^ 2 / 6 - 2 * ((2 * (z * (b + 1)) : ℕ) : ℝ) * ((2 * (z + 1) : ℕ) : ℝ) * v)) ^ 2 ≤
        (48 * (z * (b + 1)) * v / g ^ 2) ^ 2 := by
    refine pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) ?_ 2
    calc _ ≤ 2 * ((2 * (z * (b + 1)) : ℕ) : ℝ) * v / (g ^ 2 / 12) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by
          push_cast
          field_simp
          ring
  refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
  · have h2 := h1.norm_sq_cut_excited_le neg_sum_abs_le_diag hv hsym
      (exists_card_le_of_adjacent hz) hn hQ
      (fun l hl ↦ mul_card_le_sum_excitationEnergy hs hl) hsmall2 hΩ1 hΩS hΩ' (.inl x)
    have h3 : {c : (V → Bool) × (E → ℤ) | excitation s c (.inl x) ≠ 0} = {c | c.1 x ≠ s x} := by
      ext c
      simp [excitation]
    rw [h3] at h2
    exact h2.trans hε
  · obtain ⟨-, h2⟩ := h1.tsum_energy_site_le neg_sum_abs_le_diag hv hsym
      (exists_card_le_of_adjacent hz) hn hQ
      (fun l hl ↦ mul_card_le_sum_excitationEnergy hs hl) (fun i a ↦ by
        cases i with
        | inl x =>
          simp only [excitationEnergy, Sum.elim_inl]
          split_ifs
          · exact le_rfl
          · exact hs x
        | inr e =>
          simp only [excitationEnergy, Sum.elim_inr]
          positivity) hsmall2 hΩ1 hΩS hΩ' (.inr e)
    have h3 : ∑' c, excitationEnergy s g m (.inr e) (excitation s c (.inr e)) * ‖Ω c‖ ^ 2 =
        g ^ 2 / 2 * meanFluxSq Ω e := by
      rw [meanFluxSq, ← tsum_mul_left]
      exact tsum_congr fun c ↦ mul_assoc _ _ _
    rw [h3] at h2
    have h4 := h2.trans (mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ g ^ 2 / 6))
    refine le_of_mul_le_mul_left (h4.trans_eq ?_) (by positivity : 0 < g ^ 2 / 2)
    ring

/-! ### The upper bound -/

/-- **An upper bound of the energy of static charges at strong coupling: the classical energy.**
Under the conditions of `LGT.FluxMatter.vacuum_fluctuations_le` let the occupations `n` and fluxes
`l` of the configuration `c` obey Gauss' law with the static charges `s + q`, and let `F` be the set
of the vertices with `n_x ≠ s_x`, with `|F| ε² ≤ 1/2`. Then the least energy with the static charges
`s + q` is at most

`Σ_{x ∈ F} |m_x| + (g²/2) (1 + 4 ε²/3) Σ_e l_e² + ε √(2 |F|) Σ_{e at F} |t_e|`

above the least energy with the static charges `s`. -/
theorem groundEnergy_charges_le (hg : g ≠ 0) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hs : ∀ x, 0 ≤ excitationMass s m x) (hz : ∀ x, (star Λ x).card ≤ z)
    (hb : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ b)
    (hv : 0 ≤ v) (hvp : P → (g ^ 2)⁻¹ ≤ v) (hvt : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 96 * (z * (z + 1) * (b + 1)) * v ≤ g ^ 2) {ε : ℝ}
    (hε : ε = 48 * (z * (b + 1)) * v / g ^ 2) {c : (V → Bool) × (E → ℤ)}
    (hc : staticCharge Λ c = occNum s + q)
    (hF : ((univ.filter fun x ↦ c.1 x ≠ s x).card : ℝ) * ε ^ 2 ≤ 1 / 2) :
    (hopData Λ plaq g m t).groundEnergy {c | staticCharge Λ c = occNum s + q} ≤
      (hopData Λ plaq g m t).groundEnergy (vacuumSector Λ s) + (excessMass s m c.1 +
        g ^ 2 / 2 * (1 + 4 / 3 * ε ^ 2) * ∑ e, (c.2 e : ℝ) ^ 2 +
          ε * √(2 * (univ.filter fun x ↦ c.1 x ≠ s x).card) *
            hopSum Λ t (univ.filter fun x ↦ c.1 x ≠ s x)) := by
  classical
  have hg2 : 0 < g ^ 2 := by positivity
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  set F := univ.filter fun x ↦ c.1 x ≠ s x with hFdef
  obtain ⟨Ω, h1, h2, h3⟩ := (hopData Λ plaq g m t).exists_act_eq_groundEnergy
    (tendsto_diag_cofinite hg) (S := vacuumSector Λ s)
    ⟨(s, 0), funext fun x ↦ by simp [staticCharge, Lattice.divergence]⟩ fun k c ↦ by
      change staticCharge Λ _ = _ ↔ staticCharge Λ c = _
      rw [staticCharge_perm]
  obtain ⟨h4, h5⟩ := vacuum_fluctuations_le hg hΛ hs hz hb hv hvp hvt hsmall h1 h2 h3
  rw [← hε] at h4 h5
  set w := ‖cut (pattern F s) Ω‖ ^ 2 with hw
  have hw1 : 1 - F.card * ε ^ 2 ≤ w := by
    refine le_trans ?_ (one_sub_sum_le_norm_sq_cut h1 F (fun x ↦ {c | c.1 x ≠ s x})
      (W := pattern F s) fun c hc' x hx ↦ not_not.1 (hc' x hx))
    refine sub_le_sub_left ((sum_le_card_nsmul _ _ _ fun x _ ↦ h4 x).trans_eq ?_) 1
    rw [nsmul_eq_mul]
  have hw2 : 1 / 2 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have h6 := groundEnergy_flip_add_le hg hΛ F s c.2 h1 h2 h3 hw0
  have h7 : occNum s + (flipCharge F s - Λ.divergence c.2) = occNum s + q := by
    rw [← hc]
    funext x
    rw [Pi.add_apply, Pi.sub_apply, staticCharge, flipCharge, occNum, occNum]
    by_cases h8 : c.1 x = s x
    · simp [hFdef, h8, sub_eq_add_neg]
    · have h9 : x ∈ F := mem_filter.2 ⟨mem_univ x, h8⟩
      rw [ite_eq_left h9]
      revert h8
      cases c.1 x <;> cases s x <;> simp [sub_eq_add_neg]
  rw [h7, flipMass_filter_ne] at h6
  refine h6.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · rw [add_assoc]
    refine add_le_add le_rfl ?_
    have h8 : ∑ e, (c.2 e : ℝ) ^ 2 * meanFluxSq Ω e ≤ ε ^ 2 / 3 * ∑ e, (c.2 e : ℝ) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun e _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h5 e) (sq_nonneg _)
    have h9 : g ^ 2 * (∑ e, (c.2 e : ℝ) ^ 2 * meanFluxSq Ω e) / w ≤
        2 * (g ^ 2 * (ε ^ 2 / 3 * ∑ e, (c.2 e : ℝ) ^ 2)) := by
      rw [div_le_iff₀ hw0]
      have h10 : 0 ≤ g ^ 2 * (ε ^ 2 / 3 * ∑ e, (c.2 e : ℝ) ^ 2) := by positivity
      have h11 := mul_le_mul_of_nonneg_left h8 hg2.le
      nlinarith
    linarith
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hopSum_nonneg _)
    have h8 : ε * √(2 * F.card) = √(2 * F.card * ε ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg ε), Real.sqrt_sq hε0, mul_comm]
    rw [h8]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hw0]
    have h9 : 0 ≤ (F.card : ℝ) * ε ^ 2 := by positivity
    nlinarith

/-! ### Pairs of static charges -/

/-- The static charges `1` at `x` and `-1` at `y`. -/
def pairCharge {V : Type*} [DecidableEq V] (x y : V) : V → ℤ := Pi.single x 1 - Pi.single y 1

theorem pairCharge_apply {V : Type*} [DecidableEq V] (x y w : V) :
    pairCharge x y w = (if x = w then 1 else 0) - if y = w then 1 else 0 := by
  rw [pairCharge, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  simp only [eq_comm]

/-- **The lower bound of the static potential at strong coupling**: under the conditions of
`LGT.FluxMatter.add_le_groundEnergy_charges` let `f` be a function on the vertices that changes by
at most one along every link, for example the distance from `y`, and let the creation of a pair of
fermions cost at least the mass energy `M`. Then the energy of the static charges `1` at `x` and
`-1` at `y` is at least `min((g²/2 - 3 λ) (f(x) - f(y)), M) - 2 λ`, `λ = 8 z (z + 1) (b + 1) v`. -/
theorem min_le_groundEnergy_pair [inst : DecidableEq V] (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hs : ∀ x, 0 ≤ excitationMass s m x) (hz : ∀ x, (star Λ x).card ≤ z)
    (hb : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ b)
    (hv : 0 ≤ v) (hvp : P → (g ^ 2)⁻¹ ≤ v) (hvt : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 96 * (z * (z + 1) * (b + 1)) * v ≤ g ^ 2) {x y : V}
    (hq : ∃ c, staticCharge Λ c = occNum s + pairCharge x y) {f : V → ℤ}
    (hf : ∀ e, |f (Λ.src e) - f (Λ.dst e)| ≤ 1) {M : ℝ}
    (hM : ∀ x y, s x = false → s y = true → M ≤ m x - m y) :
    (hopData Λ plaq g m t).groundEnergy (vacuumSector Λ s) +
        (min ((g ^ 2 / 2 - 24 * (z * (z + 1) * (b + 1)) * v) * ((f x - f y : ℤ) : ℝ)) M -
          16 * (z * (z + 1) * (b + 1)) * v) ≤
      (hopData Λ plaq g m t).groundEnergy {c | staticCharge Λ c = occNum s + pairCharge x y} := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  classical
  have hκ : 0 ≤ g ^ 2 / 2 - 24 * (z * (z + 1) * (b + 1)) * v := by nlinarith [sq_nonneg g]
  have h1 := add_le_groundEnergy_charges (m := m) hΛ hz hb hv hvp hvt hq
    (m₀ := min ((g ^ 2 / 2 - 24 * (z * (z + 1) * (b + 1)) * v) * ((f x - f y : ℤ) : ℝ)) M)
    fun c hc ↦ ?_
  · refine le_trans (add_le_add le_rfl (sub_le_sub_left ?_ _)) h1
    have h2 : ∑ w, |((pairCharge x y w : ℤ) : ℝ)| ≤ 2 := by
      refine (sum_le_sum (g := fun w ↦ (if x = w then 1 else 0) + if y = w then (1 : ℝ) else 0)
        fun w _ ↦ ?_).trans_eq ?_
      · rw [pairCharge_apply]
        push_cast
        refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;> simp
      · rw [sum_add_distrib]
        simp
        norm_num
    have h3 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 8 * (z * (z + 1) * (b + 1) : ℝ) * v)
    linarith
  -- the classical energy
  have hmass : ∀ w, 0 ≤ if c.1 w = s w then 0 else excitationMass s m w := fun w ↦ by
    split_ifs
    · exact le_rfl
    · exact hs w
  have hgauss : ∀ w, occNum c.1 w - occNum s w = Λ.divergence c.2 w + pairCharge x y w := fun w ↦ by
    have h2 : occNum c.1 w - Λ.divergence c.2 w = occNum s w + pairCharge x y w := congrFun hc w
    linarith
  by_cases h2 : c.1 = s
  · refine (min_le_left _ _).trans ?_
    have h3 : excessMass s m c.1 = 0 := by simp [excessMass, h2]
    rw [h3, zero_add]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    have h4 : ∀ w, Λ.divergence c.2 w = -pairCharge x y w := fun w ↦ by
      have := hgauss w
      rw [h2] at this
      linarith
    have h5 := Lattice.sum_mul_divergence (Λ := Λ) (R := ℤ) c.2 f
    simp only [h4, Int.cast_id, pairCharge_apply, neg_sub, mul_sub, mul_ite, mul_one, mul_zero,
      sum_sub_distrib, sum_ite_eq, mem_univ, ite_true] at h5
    have h6 : f x - f y ≤ ∑ e, c.2 e ^ 2 := by
      rw [← neg_sub, h5, ← sum_neg_distrib]
      refine sum_le_sum fun e _ ↦ ?_
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (hf e) (abs_nonneg _)).trans ?_
      rw [one_mul, ← sq_abs]
      rcases (abs_nonneg (c.2 e)).eq_or_lt with h | h
      · rw [← h]
        norm_num
      · nlinarith
    exact_mod_cast h6
  · refine (min_le_right _ _).trans ?_
    -- the numbers of additional and of missing fermions are equal
    have h3 : ∑ w, (occNum c.1 w - occNum s w) = 0 := by
      simp only [hgauss, sum_add_distrib, Lattice.sum_divergence, zero_add, pairCharge_apply,
        sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sub_self]
    obtain ⟨w₀, hw₀⟩ := Function.ne_iff.1 h2
    have h4 : (∃ w, s w = false ∧ c.1 w = true) ∧ ∃ w, s w = true ∧ c.1 w = false := by
      constructor
      · by_contra h5
        push Not at h5
        have h6 : ∀ w ∈ univ, occNum c.1 w - occNum s w ≤ 0 := fun w _ ↦ by
          have h7 := h5 w
          rw [occNum, occNum]
          revert h7
          cases c.1 w <;> cases s w <;> simp
        have h7 := (sum_eq_zero_iff_of_nonpos h6).1 h3 w₀ (mem_univ _)
        rw [occNum, occNum] at h7
        revert h7 hw₀
        cases c.1 w₀ <;> cases s w₀ <;> simp
      · by_contra h5
        push Not at h5
        have h6 : ∀ w ∈ univ, 0 ≤ occNum c.1 w - occNum s w := fun w _ ↦ by
          have h7 := h5 w
          rw [occNum, occNum]
          revert h7
          cases c.1 w <;> cases s w <;> simp
        have h7 := (sum_eq_zero_iff_of_nonneg h6).1 h3 w₀ (mem_univ _)
        rw [occNum, occNum] at h7
        revert h7 hw₀
        cases c.1 w₀ <;> cases s w₀ <;> simp
    obtain ⟨⟨w₁, h5, h6⟩, w₂, h7, h8⟩ := h4
    have h9 : w₁ ≠ w₂ := fun h ↦ by
      rw [h, h7] at h5
      simp at h5
    have h10 : M ≤ excessMass s m c.1 := by
      refine (hM w₁ w₂ h5 h7).trans ?_
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ {w₁, w₂})
        fun w _ _ ↦ hmass w)
      rw [sum_pair h9]
      simp [h5, h6, h7, h8, excitationMass, sub_eq_add_neg]
    have h11 : 0 ≤ (g ^ 2 / 2 - 24 * (z * (z + 1) * (b + 1)) * v) * ∑ e, (c.2 e : ℝ) ^ 2 :=
      mul_nonneg hκ (sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

/-- **The energy of the string**: under the conditions of
`LGT.FluxMatter.groundEnergy_charges_le` the energy of the static charges `1` at `x` and `-1` at `y`
is at most `(g²/2) (1 + 4 ε²/3) Σ_e f_e²` for every flux `f` from `x` to `y`. -/
theorem groundEnergy_pair_le_string [inst : DecidableEq V] (hg : g ≠ 0)
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hs : ∀ x, 0 ≤ excitationMass s m x) (hz : ∀ x, (star Λ x).card ≤ z)
    (hb : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ b)
    (hv : 0 ≤ v) (hvp : P → (g ^ 2)⁻¹ ≤ v) (hvt : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 96 * (z * (z + 1) * (b + 1)) * v ≤ g ^ 2) {ε : ℝ}
    (hε : ε = 48 * (z * (b + 1)) * v / g ^ 2) {x y : V} {f : E → ℤ}
    (hf : ∀ w, Λ.divergence f w = pairCharge x y w) :
    (hopData Λ plaq g m t).groundEnergy {c | staticCharge Λ c = occNum s + pairCharge x y} ≤
      (hopData Λ plaq g m t).groundEnergy (vacuumSector Λ s) +
        g ^ 2 / 2 * (1 + 4 / 3 * ε ^ 2) * ∑ e, (f e : ℝ) ^ 2 := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have h1 := groundEnergy_charges_le (q := pairCharge x y) (c := (s, -f)) hg hΛ hs hz hb hv hvp hvt
    hsmall hε (funext fun w ↦ by
      rw [staticCharge, Lattice.divergence_neg, hf, sub_neg_eq_add, Pi.add_apply]) (by
      simp)
  simpa [excessMass, hopSum] using h1

/-- **The energy of the broken string**: under the conditions of
`LGT.FluxMatter.groundEnergy_charges_le` let the vertex `x'` be empty and `y'` occupied in `s`, and
let `f` be a flux from `x` to `x'` and from `y'` to `y`. Then the energy of the static charges `1`
at `x` and `-1` at `y` is at most

`m_{x'} - m_{y'} + (g²/2) (1 + 4 ε²/3) Σ_e f_e² + 2 ε Σ_{e at x' or y'} |t_e|`. -/
theorem groundEnergy_pair_le_broken [inst : DecidableEq V] (hg : g ≠ 0)
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hs : ∀ x, 0 ≤ excitationMass s m x) (hz : ∀ x, (star Λ x).card ≤ z)
    (hb : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ b)
    (hv : 0 ≤ v) (hvp : P → (g ^ 2)⁻¹ ≤ v) (hvt : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 96 * (z * (z + 1) * (b + 1)) * v ≤ g ^ 2) {ε : ℝ}
    (hε : ε = 48 * (z * (b + 1)) * v / g ^ 2) {x y x' y' : V} (hx' : s x' = false)
    (hy' : s y' = true) {f : E → ℤ}
    (hf : ∀ w, Λ.divergence f w = pairCharge x y w - pairCharge x' y' w) :
    (hopData Λ plaq g m t).groundEnergy {c | staticCharge Λ c = occNum s + pairCharge x y} ≤
      (hopData Λ plaq g m t).groundEnergy (vacuumSector Λ s) + (m x' - m y' +
        g ^ 2 / 2 * (1 + 4 / 3 * ε ^ 2) * ∑ e, (f e : ℝ) ^ 2 +
          2 * ε * hopSum Λ t {x', y'}) := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  classical
  have hg2 : 0 < g ^ 2 := by positivity
  have hxy : x' ≠ y' := fun h ↦ by
    rw [h, hy'] at hx'
    simp at hx'
  have hF : (univ.filter fun w ↦ flipSet {x', y'} s w ≠ s w) = {x', y'} := by
    ext w
    rw [mem_filter, and_iff_right (mem_univ w), flipSet]
    split_ifs with hw
    · exact iff_of_true (by cases s w <;> simp) hw
    · exact iff_of_false (fun h ↦ h rfl) hw
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε, div_le_iff₀ hg2]
    have h1 : 0 ≤ (z : ℝ) * (z * (b + 1)) * v := by positivity
    nlinarith
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have h1 := groundEnergy_charges_le (q := pairCharge x y) (c := (flipSet {x', y'} s, -f)) hg hΛ hs
    hz hb hv hvp hvt hsmall hε (funext fun w ↦ by
      rw [staticCharge, Lattice.divergence_neg, hf, Pi.add_apply,
        occNum_flipSet (b := s) fun _ _ ↦ rfl, flipCharge, pairCharge_apply x' y']
      by_cases h2 : w = x'
      · subst h2
        simp [hx', hxy.symm]
        ring
      · by_cases h3 : w = y'
        · subst h3
          simp [hy', hxy]
          ring
        · simp [h2, h3, Ne.symm h2, Ne.symm h3]) (by
      rw [hF, card_pair hxy]
      push_cast
      nlinarith)
  rw [← flipMass_filter_ne, hF, card_pair hxy, flipMass, sum_pair hxy] at h1
  have h2 : √(2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2] at h1
  simp only [hx', hy', Bool.false_eq_true, ite_false, ite_true, Pi.neg_apply, Int.cast_neg, neg_sq,
    ← sub_eq_add_neg] at h1
  linarith

end FluxMatter

end LGT
