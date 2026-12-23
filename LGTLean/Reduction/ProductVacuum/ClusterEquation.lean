/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ConfigAlgebra
import QICLean.Analysis.FixedPoint.CompactConvexFixedPoint
import QICLean.ManyBody.Dynamics.Interaction

/-!
# The cluster equation of a perturbed product vacuum

Let `H = Σ_e ε_e + Σ_p V_p` on a system of finitely many sites, with one-site energies `ε_e ≥ 0`
that vanish exactly on the vacuum state of the site and are at least `Δ` elsewhere, and terms
`V_p` supported on at most `k` sites, at most `d` of them at any site, with column sums at most
`v`. An eigenvector is sought in the form `e^T |o⟩`, with `T` a combination of creation operators
without the vacuum component. Since `Σ_e ε_e` is a derivation of the algebra of excitations, the
eigenvalue equation is the fixed-point equation

`ε(x) T(x) = - ⟨x| e^{-T} (Σ_p V_p) e^T |o⟩` for `x ≠ o`.

In `e^{-T} V_p e^T` only the part of `T` that is excited on the support of `V_p` remains. With the
norm `sup_e Σ_{x excited at e} |supp x| |T(x)|` this shows that the right side maps a ball into
itself when `2 e v d (k + 1) ≤ Δ`, whatever the number of sites and the number of states of a
site, and Brouwer's theorem gives a solution.

If the terms preserve a charge `q`, additive over disjoint excitations, the solution can be taken
neutral: `T(x) = 0` unless `q(x) = 0`.

The method is the one of the theory of weak perturbations of product ground states, D. Yarotsky,
arXiv:math-ph/0412040 and J. Stat. Phys. 118 (2005) 119; the argument here is a variant for a
finite system, not a transcription. This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.energy` — the sum of the one-site energies.
* `LGT.ProductVacuum.IsWeakPerturbation` — the hypotheses on the energies and on the terms.
* `LGT.ProductVacuum.siteNorm` — the weight of `T` at a site.

## Main results

* `LGT.ProductVacuum.IsWeakPerturbation.exists_cluster_solution_mem` — the cluster equation has a
  solution of small norm in every subspace that it preserves, uniformly in the number of sites and
  of states.
-/

open ManyBody

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (o : Config X)

/-! ### Weights of a function of the configuration -/

omit [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
/-- The sum of one-site energies. -/
def energy (ε : ∀ e, X e → ℝ) (x : Config X) : ℝ :=
  ∑ e, ε e (x e)

/-- The weight of `T` at the site `e`: `Σ |supp x| |T(x)|` over the configurations `x` excited at
`e`. -/
def siteNorm (T : Config X → ℂ) (e : E) : ℝ :=
  ∑ x, if x e ≠ o e then ((excited o x).card : ℝ) * ‖T x‖ else 0

/-- The part of `T` on the configurations excited somewhere in `s`. -/
def near (s : Finset E) (T : Config X → ℂ) (x : Config X) : ℂ :=
  if ∃ e ∈ s, x e ≠ o e then T x else 0

theorem siteNorm_nonneg (T : Config X → ℂ) (e : E) : 0 ≤ siteNorm o T e :=
  Finset.sum_nonneg fun x _ ↦ by split_ifs <;> positivity

/-- The coefficient at a configuration excited at `e` is bounded by the weight at `e`. -/
theorem norm_le_siteNorm (T : Config X → ℂ) {e : E} {x : Config X} (hx : x e ≠ o e) :
    ‖T x‖ ≤ siteNorm o T e := by
  have h1 : (1 : ℝ) ≤ (excited o x).card := by
    exact_mod_cast one_le_card_excited o fun h ↦ hx (congrFun h e)
  calc ‖T x‖ ≤ (excited o x).card * ‖T x‖ := le_mul_of_one_le_left (norm_nonneg _) h1
    _ = if x e ≠ o e then ((excited o x).card : ℝ) * ‖T x‖ else 0 := (ite_eq_left hx).symm
    _ ≤ _ := Finset.single_le_sum
        (f := fun x : Config X ↦ if x e ≠ o e then ((excited o x).card : ℝ) * ‖T x‖ else 0)
        (fun x _ ↦ by split_ifs <;> positivity) (Finset.mem_univ x)

/-- The part of `T` excited in `s` has norm at most the sum of the weights at the sites of `s`. -/
theorem sum_norm_near_le (s : Finset E) (T : Config X → ℂ) :
    ∑ x, ‖near o s T x‖ ≤ ∑ e ∈ s, siteNorm o T e := by
  simp only [siteNorm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hnn : ∀ e ∈ s, 0 ≤ if x e ≠ o e then ((excited o x).card : ℝ) * ‖T x‖ else 0 :=
    fun e _ ↦ by split_ifs <;> positivity
  rw [near]
  split_ifs with h
  · obtain ⟨e, he, hx⟩ := h
    have h1 : (1 : ℝ) ≤ (excited o x).card := by
      exact_mod_cast one_le_card_excited o fun h ↦ hx (congrFun h e)
    calc ‖T x‖ ≤ (excited o x).card * ‖T x‖ := le_mul_of_one_le_left (norm_nonneg _) h1
      _ = if x e ≠ o e then ((excited o x).card : ℝ) * ‖T x‖ else 0 := (ite_eq_left hx).symm
      _ ≤ _ := Finset.single_le_sum hnn he
  · simpa using Finset.sum_nonneg hnn

/-- **Only the part of `T` near the support contributes** to `e^{-T} A e^T`. -/
theorem conjExp_creation_eq {A : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hA : A ∈ supportedOperators X s) (T : Config X → ℂ) :
    conjExp (creation o T) (ofMatrix A) = conjExp (creation o (near o s T)) (ofMatrix A) := by
  have hT : T = near o s T + fun x ↦ if ∃ e ∈ s, x e ≠ o e then 0 else T x := by
    funext x
    simp only [near, Pi.add_apply]
    split_ifs <;> simp
  conv_lhs => rw [hT, creation_add]
  refine conjExp_add_of_commute (commute_creation o _ _) (commute_creation_ofMatrix o hA ?_)
  intro x hx e he
  by_contra h
  exact hx (ite_eq_left ⟨e, he, h⟩)

/-- The norm of `e^{-T} A e^T` for `A` supported on `s`, when the part of `T` near `s` has norm at
most `1/2`. -/
theorem norm_conjExp_creation_le {A : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hA : A ∈ supportedOperators X s) {v : ℝ} (hv : ‖ofMatrix A‖ ≤ v) {T : Config X → ℂ}
    (hT : ∑ x, ‖near o s T x‖ ≤ 1 / 2) :
    ‖conjExp (creation o T) (ofMatrix A)‖ ≤ v * Real.exp 1 := by
  rw [conjExp_creation_eq o hA]
  refine (norm_conjExp_le norm_one_le _ _).trans ?_
  have h := (norm_creation_le o (near o s T)).trans hT
  have h0 : 0 ≤ v := (norm_nonneg _).trans hv
  gcongr
  linarith

/-- **The excitation of a site by a term elsewhere**: for `A` supported on `s` and a site `e`
outside `s`, the weight of `e^{-T} A e^T |o⟩` on the configurations excited at `e` is at most
`2 e v` times the weight of the part of `T` that is excited both at `e` and in `s`. -/
theorem sum_conjExp_creation_le {A : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hA : A ∈ supportedOperators X s) {v : ℝ} (hv : ‖ofMatrix A‖ ≤ v) {T : Config X → ℂ}
    (hT : ∑ x, ‖near o s T x‖ ≤ 1 / 2) {e : E} (he : e ∉ s) :
    ∑ x, (if x e ≠ o e then ‖conjExp (creation o T) (ofMatrix A) (ket o) x‖ else 0) ≤
      2 * v * Real.exp 1 * ∑ x, if x e ≠ o e then ‖near o s T x‖ else 0 := by
  set a : Config X → ℂ := fun x ↦ if x e ≠ o e then near o s T x else 0 with ha
  set b : Config X → ℂ := fun x ↦ if x e ≠ o e then 0 else near o s T x with hb
  have hab : near o s T = a + b := by
    funext x
    simp only [ha, hb, Pi.add_apply]
    split_ifs <;> simp
  have hsum : (∑ x, ‖a x‖) + ∑ x, ‖b x‖ = ∑ x, ‖near o s T x‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [ha, hb]
    split_ifs <;> simp
  have hasum : ∑ x, ‖a x‖ = ∑ x, if x e ≠ o e then ‖near o s T x‖ else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by simp only [ha]; split_ifs <;> simp
  -- The conjugation by the part not excited at `e` leaves the site `e` in the vacuum.
  set P := diag (Ω := Config X) fun x ↦ if x e ≠ o e then 1 else 0 with hP
  have hcomm : Commute (conjExp (creation o b) (ofMatrix A)) P := by
    refine commute_conjExp (commute_creation_diag o fun x hx y _ ↦ ?_) ?_
    · have hxe : x e = o e := by
        by_contra h
        exact hx (ite_eq_left h)
      simp [join, hxe]
    · refine ext_ket fun y ↦ ?_
      ext w
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hP, diag_ket, map_smul, diag_apply,
        PiLp.smul_apply, ofMatrix_ket_apply, smul_eq_mul]
      by_cases h : w e = y e
      · rw [h]
      · rw [apply_eq_zero_of_mem_supportedOperators hA he h, mul_zero, mul_zero]
  have hzero : ∀ x : Config X, x e ≠ o e →
      conjExp (creation o b) (ofMatrix A) (ket o) x = 0 := by
    intro x hx
    have h := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o) x) hcomm.eq
    simpa [hP, mul_apply_eq_comp, hx] using h.symm
  have hv0 : 0 ≤ v := (norm_nonneg _).trans hv
  have hna := norm_creation_le o a
  have hnb := norm_creation_le o b
  have hbd := norm_conj_exp_sub_le norm_one_le (commute_creation o a b) (ofMatrix A)
  rw [conjExp_creation_eq o hA, hab, creation_add]
  calc _ ≤ ∑ x, ‖((conjExp (creation o a + creation o b) (ofMatrix A) -
          conjExp (creation o b) (ofMatrix A)) (ket o)) x‖ := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        split_ifs with hx
        · rw [sub_apply, PiLp.sub_apply, hzero x hx, sub_zero]
        · exact norm_nonneg _
    _ = ‖(conjExp (creation o a + creation o b) (ofMatrix A) -
          conjExp (creation o b) (ofMatrix A)) (ket o)‖ := (PiLp.norm_eq_of_L1 _).symm
    _ ≤ _ := norm_apply_ket_le _ _
    _ ≤ _ := hbd
    _ ≤ 2 * (∑ x, ‖a x‖) * v * Real.exp 1 := by
        gcongr
        linarith
    _ = _ := by rw [hasum, ← hab]; ring

/-! ### Charges -/

section Charge

variable {Q : Type*} [AddCommGroup Q] {q : Config X → Q}

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
/-- An additive charge vanishes on the vacuum. -/
theorem charge_vacuum (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y) : q o = 0 := by
  have h := hq o o fun _ ↦ Or.inl rfl
  rwa [join_vacuum, left_eq_add] at h

/-- The creation of neutral excitations commutes with every function of the charge. -/
theorem commute_creation_charge (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    {T : Config X → ℂ} (hT : ∀ x, q x ≠ 0 → T x = 0) (f : Q → ℂ) :
    Commute (creation o T) (diag fun x ↦ f (q x)) :=
  commute_creation_diag o fun x hx y hxy ↦ by
    rw [hq x y hxy, not_not.mp fun h ↦ hx (hT x h), zero_add]

omit o [AddCommGroup Q] in
/-- A matrix that preserves the charge commutes with every function of the charge. -/
theorem commute_ofMatrix_charge {A : Matrix (Config X) (Config X) ℂ}
    (hA : ∀ x y, A x y ≠ 0 → q x = q y) (f : Q → ℂ) :
    Commute (ofMatrix A) (diag fun x ↦ f (q x)) := by
  refine ext_ket fun y ↦ ?_
  ext x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_ket, map_smul, diag_apply, PiLp.smul_apply,
    ofMatrix_ket_apply, smul_eq_mul]
  by_cases h : A x y = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hA x y h]

end Charge

/-! ### Weak perturbations -/

variable {ι : Type*} [Fintype ι] {S : ι → Finset E}

/-- **A weak perturbation of a product vacuum**: one-site energies that vanish on the vacuum
state of the site and are at least `Δ > 0` on the others, and an interaction whose terms are
supported on at most `k` sites, at most `d` of them at any site, with column sums at most `v`,
such that `2 e v d (k + 1) ≤ Δ`. The condition does not involve the number of sites, the number of
states of a site, or the number of terms. -/
structure IsWeakPerturbation (ε : ∀ e, X e → ℝ) (Φ : Interaction X S) (Δ v : ℝ) (k d : ℕ) :
    Prop where
  /-- The vacuum state of a site has energy zero. -/
  energy_vacuum : ∀ e, ε e (o e) = 0
  /-- The other states of a site have energy at least `Δ`. -/
  le_energy : ∀ e a, a ≠ o e → Δ ≤ ε e a
  /-- The gap of a site is positive. -/
  gap_pos : 0 < Δ
  /-- A term is supported on at most `k` sites. -/
  card_support_le : ∀ p, (S p).card ≤ k
  /-- The bound on the number of sites of a term is not zero. -/
  one_le : 1 ≤ k
  /-- At most `d` terms act at a site. -/
  card_terms_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ d
  /-- The bound on the terms is not negative. -/
  nonneg : 0 ≤ v
  /-- The column sums of a term are at most `v`. -/
  column_sum_le : ∀ p y, ∑ x, ‖Φ.term p x y‖ ≤ v
  /-- The perturbation is weak. -/
  weak : 2 * Real.exp 1 * v * d * (k + 1) ≤ Δ

variable {o} {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ}

namespace IsWeakPerturbation

theorem energy_eq_zero (h : IsWeakPerturbation o ε Φ Δ v k d) : energy ε o = 0 :=
  Finset.sum_eq_zero fun e _ ↦ h.energy_vacuum e

/-- The energy of a configuration is at least `Δ` for every excited site. -/
theorem mul_card_le_energy (h : IsWeakPerturbation o ε Φ Δ v k d) (x : Config X) :
    Δ * (excited o x).card ≤ energy ε x := by
  rw [mul_comm, ← nsmul_eq_mul, energy, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e ↦ x e ≠ o e)]
  have h1 : (excited o x).card • Δ ≤ ∑ e ∈ excited o x, ε e (x e) :=
    Finset.card_nsmul_le_sum _ _ _ fun e he ↦ h.le_energy e _ ((mem_excited o).mp he)
  have h2 : ∑ e with ¬ x e ≠ o e, ε e (x e) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      rw [not_not.mp (Finset.mem_filter.mp he).2, h.energy_vacuum]
  rw [h2, add_zero]
  exact h1

theorem energy_pos (h : IsWeakPerturbation o ε Φ Δ v k d) {x : Config X} (hx : x ≠ o) :
    0 < energy ε x := by
  refine lt_of_lt_of_le ?_ (h.mul_card_le_energy x)
  have := one_le_card_excited o hx
  have := h.gap_pos
  positivity

/-- The energy is additive over disjoint excitations. -/
theorem energy_join (h : IsWeakPerturbation o ε Φ Δ v k d) {x y : Config X} (hxy : Apart o x y) :
    energy ε (join o x y) = energy ε x + energy ε y := by
  rw [energy, energy, energy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hx : x e = o e
  · simp [join, hx, h.energy_vacuum]
  · simp [join, hx, (hxy e).resolve_left hx, h.energy_vacuum]

theorem norm_term_le (h : IsWeakPerturbation o ε Φ Δ v k d) (p : ι) : ‖ofMatrix (Φ.term p)‖ ≤ v :=
  norm_ofMatrix_le h.nonneg (h.column_sum_le p)

/-- The number of terms acting on an excited site of `x` is at most `d |supp x|`. -/
theorem card_terms_excited_le (h : IsWeakPerturbation o ε Φ Δ v k d) (x : Config X) :
    (Finset.univ.filter fun p ↦ ∃ e ∈ S p, x e ≠ o e).card ≤ d * (excited o x).card := by
  classical
  calc _ ≤ ((excited o x).biUnion fun e ↦ Finset.univ.filter fun p ↦ e ∈ S p).card :=
        Finset.card_le_card fun p hp ↦ by
          obtain ⟨e, he, hx⟩ := (Finset.mem_filter.mp hp).2
          simp only [Finset.mem_biUnion, mem_excited, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨e, hx, he⟩
    _ ≤ (excited o x).card * d := Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦
        h.card_terms_le e
    _ = _ := mul_comm _ _

/-- A function of weight at most `1/(2k)` at every site has norm at most `1/2` near the support of
every term. -/
theorem sum_norm_near_le_half (h : IsWeakPerturbation o ε Φ Δ v k d) {T : Config X → ℂ}
    (hT : ∀ e, siteNorm o T e ≤ 1 / (2 * k)) (p : ι) : ∑ x, ‖near o (S p) T x‖ ≤ 1 / 2 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  calc _ ≤ ∑ e ∈ S p, siteNorm o T e := sum_norm_near_le o _ _
    _ ≤ (S p).card • (1 / (2 * k) : ℝ) := Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hT e
    _ ≤ k * (1 / (2 * k) : ℝ) := by
        rw [nsmul_eq_mul]
        gcongr
        exact h.card_support_le p
    _ = 1 / 2 := by field_simp

/-- The parts of `T` excited at `e` and near the supports of the terms have total weight at most
`d` times the weight of `T` at `e`. -/
theorem sum_sum_near_le (h : IsWeakPerturbation o ε Φ Δ v k d) (T : Config X → ℂ) (e : E) :
    ∑ p, ∑ x, (if x e ≠ o e then ‖near o (S p) T x‖ else 0) ≤ d * siteNorm o T e := by
  rw [Finset.sum_comm, siteNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs with hx
  · have : ∀ p, ‖near o (S p) T x‖ = if ∃ e ∈ S p, x e ≠ o e then ‖T x‖ else 0 := fun p ↦ by
      rw [near]
      split_ifs <;> simp
    simp only [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    gcongr
    exact_mod_cast h.card_terms_excited_le x
  · simp

/-- The right side of the cluster equation, divided by the energy: the map whose fixed points
are the solutions. -/
def step (_ : IsWeakPerturbation o ε Φ Δ v k d) (T : Config X → ℂ) (x : Config X) : ℂ :=
  -(conjExp (creation o T) (ofMatrix Φ.hamiltonian) (ket o) x) / (energy ε x : ℂ)

/-- **The cluster equation maps a ball into itself**, uniformly in the size of the system. -/
theorem siteNorm_step_le (h : IsWeakPerturbation o ε Φ Δ v k d) {T : Config X → ℂ}
    (hT : ∀ e, siteNorm o T e ≤ 1 / (2 * k)) (e : E) : siteNorm o (h.step T) e ≤ 1 / (2 * k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  have hv := h.nonneg
  set F : ι → Config X → ℝ := fun p x ↦
    ‖conjExp (creation o T) (ofMatrix (Φ.term p)) (ket o) x‖ with hF
  -- The weight of the new function is bounded by the excitations at `e` of the separate terms.
  have h1 : siteNorm o (h.step T) e ≤ Δ⁻¹ * ∑ p, ∑ x, if x e ≠ o e then F p x else 0 := by
    rw [Finset.sum_comm, siteNorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs with hx
    · have hxo : x ≠ o := fun h ↦ hx (congrFun h e)
      have hpos := h.energy_pos hxo
      have hsum : ‖conjExp (creation o T) (ofMatrix Φ.hamiltonian) (ket o) x‖ ≤ ∑ p, F p x := by
        rw [Interaction.hamiltonian, ofMatrix_sum, conjExp_sum]
        simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
        exact norm_sum_le _ _
      have hE := h.mul_card_le_energy x
      have hΔ := h.gap_pos
      rw [step, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_eq_div,
        le_div_iff₀ hΔ, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hpos]
      calc _ = Δ * (excited o x).card *
            ‖conjExp (creation o T) (ofMatrix Φ.hamiltonian) (ket o) x‖ := by ring
        _ ≤ energy ε x * ∑ p, F p x := by gcongr
        _ = _ := mul_comm _ _
    · simp
  have h2 : ∀ p, (∑ x, if x e ≠ o e then F p x else 0) ≤
      v * Real.exp 1 * (if e ∈ S p then 1 else 0) +
        2 * v * Real.exp 1 * ∑ x, if x e ≠ o e then ‖near o (S p) T x‖ else 0 := by
    intro p
    have hnn : 0 ≤ ∑ x, if x e ≠ o e then ‖near o (S p) T x‖ else 0 :=
      Finset.sum_nonneg fun x _ ↦ by split_ifs <;> positivity
    have hhalf := h.sum_norm_near_le_half hT p
    by_cases he : e ∈ S p
    · rw [ite_eq_left he, mul_one]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      calc _ ≤ ∑ x, F p x := Finset.sum_le_sum fun x _ ↦ by
            split_ifs
            · exact le_rfl
            · exact norm_nonneg _
        _ = ‖conjExp (creation o T) (ofMatrix (Φ.term p)) (ket o)‖ :=
            (PiLp.norm_eq_of_L1 _).symm
        _ ≤ _ := norm_apply_ket_le _ _
        _ ≤ _ := norm_conjExp_creation_le o (Φ.mem p) (h.norm_term_le p) hhalf
    · rw [ite_eq_right he, mul_zero, zero_add]
      exact sum_conjExp_creation_le o (Φ.mem p) (h.norm_term_le p) hhalf he
  have h3 : ∑ p, ∑ x, (if x e ≠ o e then F p x else 0) ≤
      v * Real.exp 1 * d + 2 * v * Real.exp 1 * (d * (1 / (2 * k))) := by
    refine (Finset.sum_le_sum fun p _ ↦ h2 p).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]
    gcongr
    · exact h.card_terms_le e
    · exact (h.sum_sum_near_le T e).trans (by gcongr; exact hT e)
  refine h1.trans ((mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr h.gap_pos.le)).trans ?_)
  rw [inv_mul_le_iff₀ h.gap_pos]
  calc _ = 2 * Real.exp 1 * v * d * (k + 1) * (1 / (2 * k)) := by field_simp
    _ ≤ _ := by gcongr; exact h.weak

theorem continuous_step (h : IsWeakPerturbation o ε Φ Δ v k d) : Continuous h.step := by
  refine continuous_pi fun x ↦ ?_
  have h1 : Continuous fun T ↦ conjExp (creation o T) (ofMatrix Φ.hamiltonian) :=
    (continuous_conjExp _).comp (continuous_creation o)
  have h2 : Continuous fun T ↦ conjExp (creation o T) (ofMatrix Φ.hamiltonian) (ket o) x :=
    (PiLp.continuous_apply 1 _ x).comp (h1.clm_apply continuous_const)
  exact h2.neg.div_const _

/-- **The cluster equation has a small solution in every subspace that it preserves**, uniformly in
the size of the system. There is `T` in the subspace `L`, without vacuum component and of weight at
most `1/(2k)` at every site, with `ε(x) T(x) = - ⟨x| e^{-T} (Σ_p V_p) e^T |o⟩` for `x ≠ o`. -/
theorem exists_cluster_solution_mem (h : IsWeakPerturbation o ε Φ Δ v k d)
    (L : Submodule ℂ (Config X → ℂ)) (hL : ∀ T ∈ L, h.step T ∈ L) :
    ∃ T ∈ L, T o = 0 ∧ (∀ e, siteNorm o T e ≤ 1 / (2 * k)) ∧
      ∀ x ≠ o, (energy ε x : ℂ) * T x =
        -(conjExp (creation o T) (ofMatrix Φ.hamiltonian) (ket o) x) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  set K : Set (Config X → ℂ) := {T | T o = 0 ∧ T ∈ L ∧
    ∀ e, siteNorm o T e ≤ 1 / (2 * k)} with hK
  have hcont : ∀ e, Continuous fun T ↦ siteNorm o T e := fun e ↦ by
    unfold siteNorm
    refine continuous_finsetSum _ fun x _ ↦ ?_
    split_ifs <;> fun_prop
  have hclosed : IsClosed K := by
    have h1 : IsClosed {T : Config X → ℂ | T o = 0} :=
      isClosed_eq (continuous_apply o) continuous_const
    have h3 : IsClosed {T : Config X → ℂ | ∀ e, siteNorm o T e ≤ 1 / (2 * k)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun e ↦ isClosed_le (hcont e) continuous_const
    exact h1.inter (L.closed_of_finiteDimensional.inter h3)
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : Config X → ℂ)) (r := 1 / (2 * k))).subset ?_
    rintro T ⟨h1, -, h3⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro x
    by_cases hx : x = o
    · rw [hx, h1, norm_zero]
      positivity
    · obtain ⟨e, he⟩ := Function.ne_iff.mp hx
      exact (norm_le_siteNorm o T he).trans (h3 e)
  have hconv : Convex ℝ K := by
    rintro T ⟨h1, h2, h3⟩ T' ⟨h1', h2', h3'⟩ a b ha hb hab
    refine ⟨by simp [h1, h1'], ?_, fun e ↦ ?_⟩
    · have h4 := L.add_mem (L.smul_mem (a : ℂ) h2) (L.smul_mem (b : ℂ) h2')
      simpa only [Complex.coe_smul] using h4
    calc _ ≤ a * siteNorm o T e + b * siteNorm o T' e := by
          rw [siteNorm, siteNorm, siteNorm, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          split_ifs
          · have h4 : ‖(a • T + b • T') x‖ ≤ a * ‖T x‖ + b * ‖T' x‖ := by
              refine (norm_add_le _ _).trans (le_of_eq ?_)
              simp [abs_of_nonneg ha, abs_of_nonneg hb]
            calc _ ≤ ((excited o x).card : ℝ) * (a * ‖T x‖ + b * ‖T' x‖) := by gcongr
              _ = _ := by ring
          · simp
      _ ≤ a * (1 / (2 * k)) + b * (1 / (2 * k)) := by
          gcongr
          · exact h3 e
          · exact h3' e
      _ = _ := by rw [← add_mul, hab, one_mul]
  have hne : K.Nonempty :=
    ⟨0, rfl, L.zero_mem, fun e ↦ by simp [siteNorm]⟩
  have hmaps : Set.MapsTo h.step K K := by
    rintro T ⟨-, h2, h3⟩
    exact ⟨by simp [step, h.energy_eq_zero], hL T h2, h.siteNorm_step_le h3⟩
  obtain ⟨T, ⟨h1, h2, h3⟩, hfix⟩ := brouwer_fixedPoint_compactConvex_of_finiteDimensional hne
    (Metric.isCompact_of_isClosed_isBounded hclosed hbdd) hconv h.continuous_step.continuousOn
    hmaps
  refine ⟨T, h2, h1, h3, fun x hx ↦ ?_⟩
  have h5 : (energy ε x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.energy_pos hx).ne'
  conv_lhs => rw [← hfix, step]
  field_simp

/-- **The cluster equation preserves neutral functions**: those supported on the configurations
without charge, for a charge `q` additive over disjoint excitations and preserved by the terms. -/
theorem step_eq_zero_of_charge (h : IsWeakPerturbation o ε Φ Δ v k d) {Q : Type*}
    [AddCommGroup Q] {q : Config X → Q}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hΦ : ∀ p x y, Φ.term p x y ≠ 0 → q x = q y) {T : Config X → ℂ}
    (hT : ∀ x, q x ≠ 0 → T x = 0) (x : Config X) (hx : q x ≠ 0) : h.step T x = 0 := by
  classical
  have hcomm : Commute (conjExp (creation o T) (ofMatrix Φ.hamiltonian))
      (diag fun x ↦ if q x = 0 then 1 else 0) := by
    refine commute_conjExp (commute_creation_charge o hq hT fun c ↦ if c = 0 then 1 else 0) ?_
    rw [Interaction.hamiltonian, ofMatrix_sum]
    exact Commute.sum_left _ _ _ fun p _ ↦
      commute_ofMatrix_charge (hΦ p) fun c ↦ if c = 0 then 1 else 0
  have h4 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o) x) hcomm.eq
  simp only [mul_apply_eq_comp, diag_ket, charge_vacuum o hq, ite_true, one_smul, diag_apply,
    hx, ite_false, zero_mul] at h4
  rw [step, h4, neg_zero, zero_div]

end IsWeakPerturbation

end ProductVacuum

end LGT

end
