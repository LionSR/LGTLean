/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.StrongCouplingGap
import LGTLean.Net.LocalPotential
import LGTLean.Reduction.RegisterBox

/-!
# `U(1)` gauge theory with fermions on finite link spaces

`U(1)` gauge theory with one fermionic mode at every vertex of a finite graph,

`H = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_p (U_p + U_p†) + Σ_v m_v n_v +
  Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`,

with the fluxes in a finite set `R` that contains zero and one, for instance `|l_e| ≤ M`
(`LGT.FluxMatter.truncatedHamiltonian`). The variables of the excitations above the state with the
occupations `s` and without flux are zero or one at a vertex, for the occupation `s_v` or the
opposite one, and the flux on a link; they satisfy Gauss' law (`LGT.FluxMatter.IsExcitation`).

A numerical method or a tensor network uses all values of these variables. The interaction
`LGT.FluxMatter.excitationInteraction` is a Hamiltonian on all of them: the energies, the plaquette
and hopping terms with the signs of the fermions made local as in arXiv:1805.05347, and an energy
`κ` for every vertex at which a condition is violated.

**Theorem** (`LGT.FluxMatter.exists_isGapped_excitationInteraction`,
`LGT.FluxMatter.isSectorGroundState_of_excitationInteraction`). If the terms are small,
`12 (k₀ + 2) e n v < g²`, and `κ ≥ g²/2 - 4 e n v`, the ground state of this Hamiltonian is unique
among all states, with a gap of at least `g²/2 - 6 e n v`. It obeys Gauss' law, and the state with
the same amplitudes up to the signs of the fermions is the unique ground state of the truncated
theory among the states that obey Gauss' law, with the same gap.

The bounds do not depend on the size of the graph. They are the library's own; so is the choice of
the energy of a violation, which is a device of the proof and not a part of the model.
-/

open Finset Matrix ManyBody
open scoped Matrix.Norms.L2Operator lp

noncomputable section

namespace LGT

namespace FluxMatter

open FluxTail

variable {V E : Type*} [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {m : V → ℝ}
  {t : E → ℂ}

/-! ### The conditions and the supports, vertex by vertex -/

omit [DecidableEq E] [Fintype V] in
/-- The conditions on the variables as one condition at every vertex. -/
theorem isExcitation_iff_forall [inst : DecidableEq V] {s : V → Bool} {l : V ⊕ E → ℤ} :
    IsExcitation Λ s 0 l ↔ ∀ v, (l (.inl v) = 0 ∨ l (.inl v) = 1) ∧
      (if s v then -l (.inl v) else l (.inl v)) = Λ.divergence (fun e ↦ l (.inr e)) v + 0 := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  exact forall_and.symm

omit [Fintype V] [Fintype P] in
/-- A term acts on the matter only if it is a hopping term, and then at the ends of its link. -/
theorem inl_mem_excitationSupport_touching {k : P ⊕ E} {v : V} :
    .inl v ∈ excitationSupport Λ plaq (touching Λ plaq) k ↔
      ∃ e, k = .inr e ∧ (v = Λ.src e ∨ v = Λ.dst e) := by
  rw [excitationSupport_touching, inl_mem_disjSum]
  cases k with
  | inl p => simp
  | inr e => simp

omit [Fintype V] [Fintype P] in
/-- A term acts on the links that meet a link that it changes. -/
theorem inr_mem_excitationSupport_touching {k : P ⊕ E} {f : E} :
    .inr f ∈ excitationSupport Λ plaq (touching Λ plaq) k ↔
      ∃ e, fluxChange Λ plaq k e ≠ 0 ∧ Λ.Touch e f := by
  rw [excitationSupport_touching, inr_mem_disjSum, touching, mem_filter]
  exact and_iff_right (mem_univ f)

/-! ### The violations of Gauss' law -/

/-- **The violation at the vertex `v`** of the conditions on the variables: whether the variable of
the vertex is neither zero nor one, and the defect of Gauss' law. -/
def violation (Λ : Lattice V E) (s : V → Bool) (l : V ⊕ E → ℤ) (v : V) : ℤ × ℤ :=
  (if l (.inl v) = 0 ∨ l (.inl v) = 1 then 0 else 1,
    (if s v then -l (.inl v) else l (.inl v)) - Λ.divergence (fun e ↦ l (.inr e)) v)

omit [DecidableEq E] [Fintype V] in
theorem isExcitation_iff_violation {s : V → Bool} {l : V ⊕ E → ℤ} :
    IsExcitation Λ s 0 l ↔ violation Λ s l = 0 := by
  rw [IsExcitation, ← forall_and, funext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [violation, Pi.zero_apply, Pi.zero_apply, Prod.mk_eq_zero, add_zero, sub_eq_zero]
  refine and_congr_left fun _ ↦ ?_
  split_ifs with h <;> simp [h]

omit [DecidableEq E] [Fintype V] in
theorem violation_add (s : V → Bool) (x y : V ⊕ E → ℤ) (h : ∀ i, x i = 0 ∨ y i = 0) :
    violation Λ s (x + y) = violation Λ s x + violation Λ s y := by
  funext v
  have h1 : Λ.divergence (fun e ↦ (x + y) (.inr e)) v =
      Λ.divergence (fun e ↦ x (.inr e)) v + Λ.divergence (fun e ↦ y (.inr e)) v :=
    Λ.divergence_add (fun e ↦ x (.inr e)) (fun e ↦ y (.inr e)) v
  rw [Pi.add_apply, violation, violation, violation, h1]
  refine Prod.ext ?_ ?_
  · rcases h (.inl v) with h | h <;> simp [h]
  · simp only [Pi.add_apply, Prod.snd_add]
    split_ifs <;> ring

omit [DecidableEq E] [Fintype V] in
/-- The violation at a vertex depends on the vertex and its links only. -/
theorem violation_congr (s : V → Bool) {x y : V ⊕ E → ℤ} {v : V} (h : x (.inl v) = y (.inl v))
    (h' : ∀ e ∈ star Λ v, x (.inr e) = y (.inr e)) : violation Λ s x v = violation Λ s y v := by
  have h1 : Λ.divergence (fun e ↦ x (.inr e)) v = Λ.divergence (fun e ↦ y (.inr e)) v := by
    rw [Lattice.divergence, Lattice.divergence]
    refine congrArg₂ _ (sum_congr rfl fun e _ ↦ ?_) (sum_congr rfl fun e _ ↦ ?_)
    · by_cases he : Λ.src e = v
      · rw [h' e (mem_filter.2 ⟨mem_univ e, Or.inl he⟩)]
      · rw [ite_eq_right he, ite_eq_right he]
    · by_cases he : Λ.dst e = v
      · rw [h' e (mem_filter.2 ⟨mem_univ e, Or.inr he⟩)]
      · rw [ite_eq_right he, ite_eq_right he]
  rw [violation, violation, h, h1]

omit [Fintype V] [Fintype P] in
/-- **The terms of the Hamiltonian conserve the violations.** -/
theorem violation_add_excitationShift (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (s : V → Bool)
    {σ : P ⊕ E → (E → ℤ) → ℂ} (k : P ⊕ E) (l : V ⊕ E → ℤ) (hk : excitationCoeff Λ g t s σ k l ≠ 0) :
    violation Λ s (l + excitationShift Λ plaq s k) = violation Λ s l := by
  funext v
  cases k with
  | inl p =>
    have h1 : Λ.divergence (fun e ↦ (l + excitationShift Λ plaq s (.inl p)) (.inr e)) v =
        Λ.divergence (fun e ↦ l (.inr e)) v := by
      change Λ.divergence ((fun e ↦ l (.inr e)) + (plaq p).2.flow) v = _
      rw [Lattice.divergence_add, Lattice.Path.divergence_flow_loop, add_zero]
    have h2 : (l + excitationShift Λ plaq s (.inl p)) (.inl v) = l (.inl v) := add_zero _
    rw [violation, violation, h1, h2]
  | inr e =>
    have h0 : l (.inl (Λ.src e)) = (if s (Λ.src e) then 0 else 1) ∧
        l (.inl (Λ.dst e)) = (if s (Λ.dst e) then 1 else 0) := by
      by_contra h1
      exact hk (ite_eq_right h1)
    have h1 : Λ.divergence (fun f ↦ (l + excitationShift Λ plaq s (.inr e)) (.inr f)) v =
        Λ.divergence (fun e ↦ l (.inr e)) v +
          ((if Λ.src e = v then -1 else 0) - if Λ.dst e = v then -1 else 0) := by
      change Λ.divergence ((fun e ↦ l (.inr e)) + Pi.single e (-1)) v = _
      rw [Lattice.divergence_add, Lattice.divergence_single]
    have h2 : (l + excitationShift Λ plaq s (.inr e)) (.inl v) = l (.inl v) +
        if v = Λ.src e then (if s v then 1 else -1) else
          if v = Λ.dst e then (if s v then -1 else 1) else 0 := rfl
    rw [violation, violation, h1, h2]
    by_cases h3 : v = Λ.src e
    · subst h3
      rw [h0.1]
      have h5 := (hΛ e).symm
      cases s (Λ.src e) <;> simp [h5]
      ring
    · by_cases h4 : v = Λ.dst e
      · subst h4
        rw [h0.2]
        cases s (Λ.dst e) <;> simp [h3, hΛ e]
        ring
      · simp [h3, h4, Ne.symm h3, Ne.symm h4]

omit [DecidableEq E] in
/-- **The number of excited vertices and links** is at most three times the sum of the squares of
the fluxes and the number of violations: at an excited vertex without a violation flux ends. -/
theorem card_ne_zero_le_violation (s : V → Bool) (l : V ⊕ E → ℤ) :
    ((univ.filter fun i ↦ l i ≠ 0).card : ℝ) ≤
      3 * ∑ e, (l (.inr e) : ℝ) ^ 2 + (univ.filter fun v ↦ violation Λ s l v ≠ 0).card := by
  have h1 : ∀ v, (if l (.inl v) ≠ 0 then 1 else 0 : ℤ) ≤
      |Λ.divergence (fun e ↦ l (.inr e)) v| + if violation Λ s l v ≠ 0 then 1 else 0 := fun v ↦ by
    by_cases h : violation Λ s l v = 0
    · rw [violation, Prod.mk_eq_zero, sub_eq_zero] at h
      rw [← h.2]
      have h3 : l (.inl v) = 0 ∨ l (.inl v) = 1 := by
        by_contra h4
        rw [ite_eq_right h4] at h
        exact one_ne_zero h.1
      rcases h3 with h3 | h3 <;> cases s v <;> simp [h3] <;> split_ifs <;> simp
    · rw [ite_eq_left h]
      have := abs_nonneg (Λ.divergence (fun e ↦ l (.inr e)) v)
      split_ifs <;> omega
  have h2 : ∀ e, (if l (.inr e) ≠ 0 then 1 else 0 : ℤ) ≤ l (.inr e) ^ 2 := fun e ↦ by
    split_ifs with h
    · exact Order.one_le_iff_pos.2 (sq_pos_iff.2 h)
    · positivity
  have h3 : ∀ e, |l (.inr e)| ≤ l (.inr e) ^ 2 := fun e ↦ by
    rw [← sq_abs]
    rcases (abs_nonneg (l (.inr e))).eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith
  have h4 : ((univ.filter fun i ↦ l i ≠ 0).card : ℤ) ≤
      3 * ∑ e, l (.inr e) ^ 2 + (univ.filter fun v ↦ violation Λ s l v ≠ 0).card := by
    rw [card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, Fintype.sum_sum_type]
    push_cast
    have h7 := sum_le_sum fun v (_ : v ∈ univ) ↦ h1 v
    rw [sum_add_distrib] at h7
    have h5 := (sum_abs_divergence_le (Λ := Λ) fun e ↦ l (.inr e)).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦ h3 e) (by norm_num))
    have h6 := sum_le_sum fun e (_ : e ∈ univ) ↦ h2 e
    linarith
  exact_mod_cast h4

/-! ### The Hamiltonian on a register -/

variable {s : V → Bool} {θ : (V → Bool) × (E → ℤ) → ℂ} {σ : P ⊕ E → (E → ℤ) → ℂ}
  {N : P ⊕ E → Finset E} {v : ℝ} {R : Finset ℤ}

/-- The energy `κ` of a violation at the vertex `x`. -/
def violationEnergy (Λ : Lattice V E) (s : V → Bool) (R : Finset ℤ) (κ : ℝ) (x : V)
    (l : V ⊕ E → R) : ℝ := if violation Λ s (lift l) x = 0 then 0 else κ

/-- The vertex `x` and its links. -/
def starSupport (Λ : Lattice V E) (x : V) : Finset (V ⊕ E) := disjSum {x} (star Λ x)

omit [DecidableEq E] [Fintype V] in
theorem inl_mem_starSupport {x v : V} : .inl v ∈ starSupport Λ x ↔ v = x := by
  rw [starSupport, inl_mem_disjSum, mem_singleton]

omit [DecidableEq E] [Fintype V] in
theorem inr_mem_starSupport {x : V} {e : E} :
    .inr e ∈ starSupport Λ x ↔ Λ.src e = x ∨ Λ.dst e = x := by
  rw [starSupport, inr_mem_disjSum, star, mem_filter]
  exact and_iff_right (mem_univ e)

/-- A variable belongs to the regions of at most two vertices. -/
theorem card_filter_mem_starSupport_le (i : V ⊕ E) :
    (univ.filter fun x ↦ i ∈ starSupport Λ x).card ≤ 2 := by
  cases i with
  | inl v =>
    refine (card_le_card (t := {v}) fun x hx ↦ ?_).trans (by simp)
    exact mem_singleton.2 (inl_mem_starSupport.1 (mem_filter.1 hx).2).symm
  | inr e =>
    refine (card_le_card (t := {Λ.src e, Λ.dst e}) fun x hx ↦ ?_).trans card_le_two
    rcases inr_mem_starSupport.1 (mem_filter.1 hx).2 with h | h
    · exact mem_insert.2 (Or.inl h.symm)
    · exact mem_insert_of_mem (mem_singleton.2 h.symm)

omit [DecidableEq E] [Fintype V] in
theorem violationEnergy_congr (Λ : Lattice V E) (s : V → Bool) (R : Finset ℤ) (κ : ℝ) (x : V)
    (l l' : V ⊕ E → R) (h : ∀ i ∈ starSupport Λ x, l i = l' i) :
    violationEnergy Λ s R κ x l = violationEnergy Λ s R κ x l' :=
  congrArg (fun a ↦ if a = 0 then 0 else κ) (violation_congr s
    (congrArg Subtype.val (h _ (inl_mem_starSupport.2 rfl))) fun _ he ↦
      congrArg Subtype.val (h _ (inr_mem_starSupport.2 (mem_filter.1 he).2)))

/-- **The Hamiltonian in the variables of the excitations on a register, with an energy `κ` of the
violations of Gauss' law**, as a sum of local terms. On the configurations without violations it is
the Hamiltonian of the gauge theory; the values of the register at a vertex other than zero and one
are violations. -/
def excitationInteraction
    (h : IsLocalShiftSystem (hopData Λ plaq g m t) (vacuumSector Λ s) (excitation s) θ
      (excitationEnergy s g m) (∑ x, m x * if s x then 1 else 0) (IsExcitation Λ s 0)
      (excitationCoeff Λ g t s σ) (excitationShift Λ plaq s) (excitationSupport Λ plaq N) v)
    (R : Finset ℤ) (κ : ℝ) :
    Interaction (fun _ : V ⊕ E ↦ R)
      (Sum.elim (Sum.elim (fun i ↦ {i}) (excitationSupport Λ plaq N)) (starSupport Λ) :
        ((V ⊕ E) ⊕ (P ⊕ E)) ⊕ V → Finset (V ⊕ E)) :=
  interactionUnion (shiftInteraction R (excitationEnergy s g m) h.isLocal h.support)
    (potentialInteraction (violationEnergy Λ s R κ) (violationEnergy_congr Λ s R κ))

theorem hamiltonian_excitationInteraction
    (h : IsLocalShiftSystem (hopData Λ plaq g m t) (vacuumSector Λ s) (excitation s) θ
      (excitationEnergy s g m) (∑ x, m x * if s x then 1 else 0) (IsExcitation Λ s 0)
      (excitationCoeff Λ g t s σ) (excitationShift Λ plaq s) (excitationSupport Λ plaq N) v)
    (R : Finset ℤ) (κ : ℝ) : (excitationInteraction h R κ).hamiltonian =
      (shiftInteraction R (excitationEnergy s g m) h.isLocal h.support).hamiltonian +
        diagonal fun l ↦ ((∑ x, violationEnergy Λ s R κ x l : ℝ) : ℂ) := by
  rw [excitationInteraction, hamiltonian_interactionUnion]
  exact congrArg _ (hamiltonian_potentialInteraction _ _)

omit [Fintype P] in
theorem isHermitian_excitationInteraction
    (h : IsLocalShiftSystem (hopData Λ plaq g m t) (vacuumSector Λ s) (excitation s) θ
      (excitationEnergy s g m) (∑ x, m x * if s x then 1 else 0) (IsExcitation Λ s 0)
      (excitationCoeff Λ g t s σ) (excitationShift Λ plaq s) (excitationSupport Λ plaq N) v)
    (R : Finset ℤ) (κ : ℝ) (j) : ((excitationInteraction h R κ).term j).IsHermitian := by
  rcases j with j | x
  · exact isHermitian_shiftInteraction h.isLocal h.support j
  · exact isHermitian_potentialInteraction _ (violationEnergy_congr Λ s R κ) x

omit [Fintype P] in
/-- **A bound of the terms that does not depend on the lattice**: with `|m_x| ≤ μ` and
`(g²/2) b² ≤ A` for the fluxes `b` of the register, the terms have norm at most `μ + A + 2v + κ`. -/
theorem norm_excitationInteraction_le
    (h : IsLocalShiftSystem (hopData Λ plaq g m t) (vacuumSector Λ s) (excitation s) θ
      (excitationEnergy s g m) (∑ x, m x * if s x then 1 else 0) (IsExcitation Λ s 0)
      (excitationCoeff Λ g t s σ) (excitationShift Λ plaq s) (excitationSupport Λ plaq N) v)
    (hv : 0 ≤ v) {μ A κ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ x, |m x| ≤ μ) (hA0 : 0 ≤ A)
    (hA : ∀ b ∈ R, g ^ 2 / 2 * (b : ℝ) ^ 2 ≤ A) (hκ : 0 ≤ κ) (j) :
    ‖(excitationInteraction h R κ).term j‖ ≤ μ + A + 2 * v + κ := by
  rcases j with j | x
  · refine norm_shiftInteraction_le h.isLocal h.support (by positivity) (fun i b hb ↦ ?_) hv
      (fun k x ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (h.norm_le k x)) (by linarith) j
    cases i with
    | inl x =>
      rw [excitationEnergy, Sum.elim_inl]
      split_ifs
      · rw [abs_zero]
        positivity
      · have h1 : |excitationMass s m x| ≤ μ := by
          rw [excitationMass]
          split_ifs
          · rw [abs_neg]
            exact hμ x
          · exact hμ x
        linarith
    | inr e =>
      rw [excitationEnergy, Sum.elim_inr, abs_of_nonneg (by positivity)]
      linarith [hA b hb]
  · refine norm_potentialInteraction_le (violationEnergy_congr Λ s R κ) (by positivity)
      (fun x l ↦ ?_) x
    rw [violationEnergy]
    split_ifs
    · rw [abs_zero]
      positivity
    · rw [abs_of_nonneg hκ]
      linarith

/-- The number of terms at a variable. -/
theorem card_filter_mem_excitationInteraction_le {n : ℕ}
    (hn : ∀ i, (univ.filter fun k ↦ i ∈ excitationSupport Λ plaq N k).card ≤ n) (i : V ⊕ E) :
    (univ.filter fun j ↦ i ∈ (Sum.elim (Sum.elim (fun i ↦ {i}) (excitationSupport Λ plaq N))
      (starSupport Λ) : ((V ⊕ E) ⊕ (P ⊕ E)) ⊕ V → Finset (V ⊕ E)) j).card ≤ n + 3 := by
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, ← card_filter, ← card_filter,
    ← card_filter]
  have h1 : (univ.filter fun i' : V ⊕ E ↦ i ∈ ({i'} : Finset (V ⊕ E))).card ≤ 1 :=
    card_le_one.2 fun a ha b hb ↦ (mem_singleton.1 (mem_filter.1 ha).2).symm.trans
      (mem_singleton.1 (mem_filter.1 hb).2)
  have h2 := hn i
  have h3 := card_filter_mem_starSupport_le (Λ := Λ) i
  exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans_eq (by ring)

/-- **The gap on a register at strong coupling.** Let `12 (k₀ + 2) e n v < g²`, `k₀` the number of
variables of a term and `n` the number of terms at a variable, let the occupations `s` have the
least mass energy, and let a violation of Gauss' law have the energy `κ ≥ g²/2 - 4 e n v`. Then the
Hamiltonian on the register has a unique ground state among all states, with a gap of at least
`g²/2 - 6 e n v`, and this state obeys Gauss' law. -/
theorem exists_isGapped_excitationInteraction [Fact ((0 : ℤ) ∈ R)] (hg : g ≠ 0)
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (h : IsLocalShiftSystem (hopData Λ plaq g m t) (vacuumSector Λ s) (excitation s) θ
      (excitationEnergy s g m) (∑ x, m x * if s x then 1 else 0) (IsExcitation Λ s 0)
      (excitationCoeff Λ g t s σ) (excitationShift Λ plaq s) (excitationSupport Λ plaq N) v)
    (hs : ∀ x, 0 ≤ excitationMass s m x) (hv : 0 ≤ v) {k₀ n : ℕ} (hk₀ : 0 < k₀)
    (hk : ∀ k, (excitationSupport Λ plaq N k).card ≤ k₀)
    (hn : ∀ i, (univ.filter fun k ↦ i ∈ excitationSupport Λ plaq N k).card ≤ n)
    (hsmall : 12 * (k₀ + 2) * Real.exp 1 * n * v < g ^ 2) {κ : ℝ}
    (hκ : g ^ 2 / 2 - 4 * Real.exp 1 * n * v ≤ κ) :
    ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (V ⊕ E → R)), ‖Ω‖ = 1 ∧ Ω 0 ≠ 0 ∧
      (∀ l, Ω l ≠ 0 → IsExcitation Λ s 0 (lift l)) ∧
      IsGapped (excitationInteraction h R κ).hamiltonian E₀
        (g ^ 2 / 2 - 6 * Real.exp 1 * n * v) ∧
      groundSpace (excitationInteraction h R κ).hamiltonian E₀ = Submodule.span ℂ {Ω} := by
  have hg2 : 0 < g ^ 2 := by positivity
  set a := Real.exp 1 * n * v with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : 6 * Real.exp 1 * n * v = 6 * a := by rw [ha]; ring
  have ha2 : 4 * Real.exp 1 * n * v = 4 * a := by rw [ha]; ring
  rw [ha1]
  rw [ha2] at hκ
  have h0 : 12 * a ≤ 12 * (k₀ + 2) * Real.exp 1 * n * v := by
    have : 0 ≤ (k₀ : ℝ) * a := by positivity
    calc _ ≤ 12 * ((k₀ + 2) * a) := by nlinarith
      _ = _ := by rw [ha]; ring
  -- the energy of the violations as a function of the violations
  let W : (V → ℤ × ℤ) → ℝ := fun q ↦ ∑ x, if q x = 0 then 0 else κ
  have hW (q : V → ℤ × ℤ) : W q = κ * (univ.filter fun x ↦ q x ≠ 0).card := by
    rw [card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : q x = 0 <;> simp [hx]
  rw [hamiltonian_excitationInteraction]
  refine h.exists_isGapped_add_penalty hv (Δ := g ^ 2 / 6) (by positivity) (fun l hl ↦ ?_) hk₀ hk hn
    (by linarith) (σ := violation Λ s) (fun l ↦ isExcitation_iff_violation)
    (violation_add s) (violation_add_excitationShift hΛ s) (W := W)
    (sum_eq_zero fun x _ ↦ ite_eq_left rfl) (by linarith) fun l hl0 ↦ ?_
  · refine le_trans ?_ (mul_sum_sq_le_sum_excitationEnergy hs l)
    have := mul_le_mul_of_nonneg_left (card_excitation_le hl) (by positivity : 0 ≤ g ^ 2 / 6)
    linarith
  · have h1 := card_ne_zero_le_violation (Λ := Λ) s l
    have h2 := mul_sum_sq_le_sum_excitationEnergy (g := g) hs l
    have h3 : 0 < (univ.filter fun i ↦ l i ≠ 0).card := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hl0
      exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
    have h4 : 2 * Real.exp 1 * n * v = 2 * a := by rw [ha]; ring
    rw [hW, h4]
    obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℤ) = ∑ e, l (.inr e) ^ 2 :=
      ⟨(∑ e, l (.inr e) ^ 2).toNat, Int.toNat_of_nonneg (by positivity)⟩
    have hA' : ∑ e, (l (.inr e) : ℝ) ^ 2 = A := by exact_mod_cast hA.symm
    rw [hA'] at h1 h2
    set B := (univ.filter fun x ↦ violation Λ s l x ≠ 0).card with hB
    have h5 : 1 ≤ A + B := by
      by_contra h6
      have h7 : A = 0 ∧ B = 0 := by omega
      rw [h7.1, h7.2, Nat.cast_zero, mul_zero, add_zero] at h1
      have h8 : (0 : ℝ) < (univ.filter fun i ↦ l i ≠ 0).card := by exact_mod_cast h3
      linarith
    have h5' : (1 : ℝ) ≤ A + B := by exact_mod_cast h5
    have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * a)
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have h7 : (g ^ 2 / 2 - 6 * a) * 1 ≤ (g ^ 2 / 2 - 6 * a) * (A + B) :=
      mul_le_mul_of_nonneg_left h5' (by linarith)
    have h8 := mul_le_mul_of_nonneg_right hκ hB0
    nlinarith

/-! ### The truncated Hamiltonian -/

/-- The configurations with fluxes in `R`. -/
def boxEmbedding (V E : Type*) (R : Finset ℤ) :
    (V → Bool) × (E → R) ↪ (V → Bool) × (E → ℤ) where
  toFun c := (c.1, lift c.2)
  inj' _ _ h := Prod.ext (Prod.ext_iff.1 h).1 (lift_injective (Prod.ext_iff.1 h).2)

/-- **The Hamiltonian of `U(1)` gauge theory with fermions, with fluxes in the finite set `R`**: the
matrix of the Hamiltonian on the configurations of occupations and of fluxes in `R`; the terms that
lead out of `R` are omitted. The occupations are those of the fermionic modes in the order of the
vertices. -/
def truncatedHamiltonian (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ) (m : V → ℝ)
    (t : E → ℂ) (R : Finset ℤ) :
    Matrix ((V → Bool) × (E → R)) ((V → Bool) × (E → R)) ℂ :=
  boxMatrix (boxEmbedding V E R) (hopData Λ plaq g m t).diag (hoppingPart (hopData Λ plaq g m t))

/-- **The configurations of the truncated theory that obey Gauss' law** `n_v = (div l)_v + s_v`. -/
def truncatedSector (Λ : Lattice V E) (s : V → Bool) (R : Finset ℤ) :
    Set ((V → Bool) × (E → R)) := {c | boxEmbedding V E R c ∈ vacuumSector Λ s}

omit [DecidableEq E] [Fintype E] [LinearOrder V] [Fintype V] in
theorem excitation_mem (h0 : (0 : ℤ) ∈ R) (h1 : (1 : ℤ) ∈ R) (s : V → Bool)
    (c : (V → Bool) × (E → R)) (i : V ⊕ E) : excitation s (boxEmbedding V E R c) i ∈ R := by
  cases i with
  | inl x =>
    rw [excitation, Sum.elim_inl]
    split_ifs
    exacts [h0, h1]
  | inr e => exact (c.2 e).2

/-- **The ground state of the truncated theory from that on the register.** -/
theorem isSectorGroundState_of_excitationInteraction [Fact ((0 : ℤ) ∈ R)] (h1 : (1 : ℤ) ∈ R)
    (h : IsLocalShiftSystem (hopData Λ plaq g m t) (vacuumSector Λ s) (excitation s) θ
      (excitationEnergy s g m) (∑ x, m x * if s x then 1 else 0) (IsExcitation Λ s 0)
      (excitationCoeff Λ g t s σ) (excitationShift Λ plaq s) (excitationSupport Λ plaq N) v)
    {κ Δ E₀ : ℝ} (hΔ : 0 < Δ) {Ω : EuclideanSpace ℂ (V ⊕ E → R)} (hΩ : ‖Ω‖ = 1)
    (hs : ∀ l, Ω l ≠ 0 → IsExcitation Λ s 0 (lift l))
    (hgap : IsGapped (excitationInteraction h R κ).hamiltonian E₀ Δ)
    (hspan : groundSpace (excitationInteraction h R κ).hamiltonian E₀ = Submodule.span ℂ {Ω}) :
    IsSectorGroundState (truncatedHamiltonian Λ plaq g m t R) (truncatedSector Λ s R)
      (IsLocalShiftSystem.fromRegister (vacuumSector Λ s) (excitation s) θ (boxEmbedding V E R) Ω)
      (E₀ + ∑ x, m x * if s x then 1 else 0) Δ := by
  rw [hamiltonian_excitationInteraction] at hgap hspan
  refine h.isSectorGroundState_fromRegister (fun x hx ↦ ?_) (fun c _ ↦
    excitation_mem Fact.out h1 s c) (fun l hl ↦ sum_eq_zero fun x _ ↦ ?_) hΔ hΩ hs hgap hspan
  · exact ⟨(x.1, fun e ↦ ⟨x.2 e, hx.2 (.inr e)⟩), rfl⟩
  · exact ite_eq_left (congrFun (isExcitation_iff_violation.1 hl) x)

omit [DecidableEq E] [Fintype E] [LinearOrder V] [Fintype V] in
/-- The configurations of the truncated theory are those that the excitations on the register
describe. -/
theorem mem_range_boxEmbedding {S : Set ((V → Bool) × (E → ℤ))} {s : V → Bool}
    {x : (V → Bool) × (E → ℤ)} (hx : x ∈ IsLocalShiftSystem.sectorIn S (excitation s) R) :
    x ∈ Set.range (boxEmbedding V E R) :=
  ⟨(x.1, fun e ↦ ⟨x.2 e, hx.2 (.inr e)⟩), rfl⟩

omit [Fintype P] in
/-- **The amplitudes of the truncated theory, up to the phase, are those of the excitations**, for a
state of the excitations that obeys Gauss' law. -/
theorem mul_fromRegister_boxEmbedding [Fact ((0 : ℤ) ∈ R)] (h1 : (1 : ℤ) ∈ R)
    (h : IsLocalShiftSystem (hopData Λ plaq g m t) (vacuumSector Λ s) (excitation s) θ
      (excitationEnergy s g m) (∑ x, m x * if s x then 1 else 0) (IsExcitation Λ s 0)
      (excitationCoeff Λ g t s σ) (excitationShift Λ plaq s) (excitationSupport Λ plaq N) v)
    {Φ : EuclideanSpace ℂ (V ⊕ E → R)} (hs : ∀ l, Φ l ≠ 0 → IsExcitation Λ s 0 (lift l))
    (c : (V → Bool) × (E → R)) :
    θ (boxEmbedding V E R c) * IsLocalShiftSystem.fromRegister (vacuumSector Λ s) (excitation s) θ
      (boxEmbedding V E R) Φ c =
        Φ (Sum.elim (fun x ↦ if c.1 x = s x then 0 else ⟨1, h1⟩) c.2) := by
  have h2 : lift (Sum.elim (fun x ↦ if c.1 x = s x then (0 : R) else ⟨1, h1⟩) c.2) =
      excitation s (boxEmbedding V E R c) := funext fun i ↦ by
    cases i with
    | inl x =>
      rw [lift_apply, Sum.elim_inl, excitation, Sum.elim_inl]
      change _ = if c.1 x = s x then (0 : ℤ) else 1
      split_ifs <;> rfl
    | inr e => rfl
  by_cases hc : boxEmbedding V E R c ∈ vacuumSector Λ s
  · rw [h.mul_fromRegister hc]
    refine congrArg _ (lift_injective ?_)
    rw [h2, IsLocalShiftSystem.lift_toRegister (S := vacuumSector Λ s)
      ⟨hc, excitation_mem Fact.out h1 s c⟩]
  · rw [IsLocalShiftSystem.fromRegister_of_notMem hc, mul_zero]
    refine (by_contra fun h3 ↦ hc ?_ : _ = _).symm
    have h4 := hs _ h3
    rw [h2] at h4
    obtain ⟨x, hx, h5⟩ := (h.mem_iff _).1 h4
    rwa [← excitation_injective s h5]

end FluxMatter

end LGT
