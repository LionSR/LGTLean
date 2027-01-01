/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Expectation
import LGTLean.Reduction.ProductVacuum.Symmetry

/-!
# The dressed vacuum of two regions without interaction

Let `A` be a set of sites such that every term of a weak perturbation of a product vacuum acts
either in `A` or outside `A`. Then the dressing `T` is the sum of a function excited in `A` only and
one excited outside `A` only, and

* the part of `T` in `A`, and the expectation values of the operators on `A`, depend only on the
  terms in `A` (`expectation_eq_of_isSplit`);
* `⟨O₁ O₂⟩ = ⟨O₁⟩ ⟨O₂⟩` for `O₁` on `A` and `O₂` outside `A` (`expectation_mul_of_isSplit`).

No tensor factorization of the space of configurations is used: the Hamiltonian is `H_A + H'` with
commuting parts, the vacuum functional `ℓ` is also an eigenvector of the conjugate `K_A` of `H_A`,
and `K_A` commutes with the creation of excitations outside `A`.

This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.IsSplit` — the terms and the dressing do not connect `A` with its complement.
* `LGT.ProductVacuum.regionVectors` — the functions excited in `A` only.

## Main results

* `LGT.ProductVacuum.IsWeakPerturbationIn.isSplit_dressing` — the dressing splits with the terms.
* `LGT.ProductVacuum.IsWeakPerturbationIn.expectation_eq_of_isSplit`,
  `LGT.ProductVacuum.IsWeakPerturbationIn.expectation_mul_of_isSplit`.
-/

open ManyBody Filter Topology
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

open ExchangeFactor

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (o : Config X) {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {Φ Ψ : Interaction X S} {Δ v : ℝ} {k d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {T T' : Config X → ℂ} {A : Finset E}

/-! ### Products -/

theorem conjExp_mul {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (a V W : R) :
    conjExp a (V * W) = conjExp a V * conjExp a W := by
  simp only [conjExp, mul_assoc]
  rw [← mul_assoc (NormedSpace.exp a) (NormedSpace.exp (-a)), ProductFormula.exp_mul_exp_neg,
    one_mul]

/-! ### Functions excited in a region only -/

/-- The projection onto the functions excited at `e`. -/
def excitedAt (e : E) : L1 (Config X) →L[ℂ] L1 (Config X) :=
  diag fun x ↦ if x e ≠ o e then 1 else 0

theorem commute_creation_excitedAt {e : E} (hT : ∀ x, T x ≠ 0 → x e = o e) :
    Commute (creation (.trivial o) T) (excitedAt o e) :=
  commute_creation_diag (.trivial o) fun x hx y _ ↦ by simp [join, hT x hx]

theorem commute_ofMatrix_excitedAt {O : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hO : O ∈ supportedOperators X s) {e : E} (he : e ∉ s) :
    Commute (ofMatrix O) (excitedAt o e) := by
  refine ext_ket fun y ↦ ?_
  ext w
  rw [mul_apply_eq_comp, mul_apply_eq_comp, excitedAt, diag_ket, map_smul, diag_apply,
    PiLp.smul_apply, ofMatrix_ket_apply, smul_eq_mul]
  by_cases h : w e = y e
  · rw [h]
  · rw [apply_eq_zero_of_mem_supportedOperators hO he h, mul_zero, mul_zero]

/-- The functions of the configuration that vanish unless all excited sites are in `A`. -/
def regionVectors (A : Finset E) : Submodule ℂ (L1 (Config X)) where
  carrier := {f | ∀ x, f x ≠ 0 → excited o x ⊆ A}
  add_mem' {f g} hf hg x hx := by
    by_cases h : f x = 0
    · exact hg x fun h' ↦ hx (by rw [PiLp.add_apply, h, h', add_zero])
    · exact hf x h
  zero_mem' x hx := absurd rfl hx
  smul_mem' c f hf x hx := hf x fun h ↦ hx (by rw [PiLp.smul_apply, h, smul_zero])

variable {o}

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem mem_regionVectors {f : L1 (Config X)} :
    f ∈ regionVectors o A ↔ ∀ x, f x ≠ 0 → excited o x ⊆ A :=
  Iff.rfl

theorem mem_regionVectors_iff_excitedAt {f : L1 (Config X)} :
    f ∈ regionVectors o A ↔ ∀ e ∉ A, excitedAt o e f = 0 := by
  constructor
  · intro hf e he
    ext x
    rw [excitedAt, diag_apply, PiLp.zero_apply]
    split_ifs with hx
    · rw [one_mul]
      by_contra h
      exact he (hf x h ((mem_excited o).2 hx))
    · rw [zero_mul]
  · intro hf x hx e he
    by_contra h
    have h1 := congrArg (fun g : L1 (Config X) ↦ g x) (hf e h)
    simp only [excitedAt, diag_apply, PiLp.zero_apply] at h1
    rw [ite_eq_left ((mem_excited o).1 he), one_mul] at h1
    exact hx h1

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem ket_mem_regionVectors : ket o ∈ regionVectors o A := fun x hx ↦ by
  rw [ket_apply] at hx
  rw [(ite_ne_right_iff.1 hx).1, (excited_eq_empty_iff o).2 rfl]
  exact Finset.empty_subset _

/-- An operator commuting with the projections `excitedAt o e`, `e ∉ A`, preserves the functions
excited in `A` only. -/
theorem apply_mem_regionVectors {B : L1 (Config X) →L[ℂ] L1 (Config X)}
    (hB : ∀ e ∉ A, Commute B (excitedAt o e)) {f : L1 (Config X)} (hf : f ∈ regionVectors o A) :
    B f ∈ regionVectors o A := by
  rw [mem_regionVectors_iff_excitedAt] at hf ⊢
  intro e he
  rw [← mul_apply_eq_comp, ← (hB e he).eq, mul_apply_eq_comp, hf e he, map_zero]

omit [∀ e, Fintype (X e)] in
/-- Only the vacuum is excited neither in `A` nor outside. -/
theorem eq_smul_ket_of_mem_of_mem {f : L1 (Config X)} (h1 : f ∈ regionVectors o A)
    (h2 : f ∈ regionVectors o Aᶜ) : f = f o • ket o := by
  ext x
  rw [PiLp.smul_apply, ket_apply]
  by_cases hx : x = o
  · simp [hx]
  · rw [ite_eq_right hx, smul_zero]
    by_contra h
    refine hx ((excited_eq_empty_iff o).1 (Finset.eq_empty_of_forall_notMem fun e he ↦ ?_))
    exact Finset.mem_compl.1 (h2 x h he) (h1 x h he)

/-! ### Splitting -/

variable (o Ψ T A) in
/-- **The region `A` does not interact with its complement**: every term acts in `A` or outside, and
the dressing `T` creates excitations either in `A` or outside. -/
structure IsSplit : Prop where
  /-- Every nonzero term acts in `A` or in its complement. -/
  term : ∀ i, Ψ.term i ≠ 0 → S i ⊆ A ∨ S i ⊆ Aᶜ
  /-- The dressing connects no site of `A` with a site outside. -/
  dressing : ∀ x, T x ≠ 0 → excited o x ⊆ A ∨ excited o x ⊆ Aᶜ

omit [Fintype ι] in
theorem IsSplit.compl (h : IsSplit o Ψ T A) : IsSplit o Ψ T Aᶜ where
  term i hi := by simpa [or_comm] using h.term i hi
  dressing x hx := by simpa [or_comm] using h.dressing x hx

/-- The conjugate of an operator on `s ⊆ A` commutes with the projections onto the excitations
outside `A`, when `T` connects no site of `A` with a site outside. -/
theorem commute_conjExp_excitedAt (hT : ∀ x, T x ≠ 0 → excited o x ⊆ A ∨ excited o x ⊆ Aᶜ)
    {O : Matrix (Config X) (Config X) ℂ} {s : Finset E} (hO : O ∈ supportedOperators X s)
    (hs : s ⊆ A) {e : E} (he : e ∉ A) :
    Commute (conjExp (creation (.trivial o) T) (ofMatrix O)) (excitedAt o e) := by
  rw [conjExp_creation_trivial_eq hO _]
  refine commute_conjExp (commute_creation_excitedAt o fun x hx ↦ ?_)
    (commute_ofMatrix_excitedAt o hO fun h ↦ he (hs h))
  rw [near_apply] at hx
  obtain ⟨⟨a, ha, hax⟩, hx⟩ := ite_ne_right_iff.1 hx
  by_contra h
  rcases hT x hx with h1 | h1
  · exact he (h1 ((mem_excited o).2 h))
  · exact Finset.mem_compl.1 (h1 ((mem_excited o).2 hax)) (hs ha)

/-- The conjugate of an operator on `s ⊆ A` depends on the part of `T` in `A` only, when `T`
connects no site of `A` with a site outside. -/
theorem conjExp_eq_of_eqOn (hT : ∀ x, T x ≠ 0 → excited o x ⊆ A ∨ excited o x ⊆ Aᶜ)
    (hT' : ∀ x, T' x ≠ 0 → excited o x ⊆ A ∨ excited o x ⊆ Aᶜ)
    (h : ∀ x, excited o x ⊆ A → T x = T' x) {O : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hO : O ∈ supportedOperators X s) (hs : s ⊆ A) :
    conjExp (creation (.trivial o) T) (ofMatrix O) =
      conjExp (creation (.trivial o) T') (ofMatrix O) := by
  rw [conjExp_creation_trivial_eq hO _, conjExp_creation_trivial_eq hO T']
  congr 2
  funext x
  rw [near_apply, near_apply]
  split_ifs with hx
  · obtain ⟨a, ha, hax⟩ := hx
    by_cases h1 : excited o x ⊆ A
    · exact h x h1
    · have h2 : ¬ excited o x ⊆ Aᶜ := fun h2 ↦
        Finset.mem_compl.1 (h2 ((mem_excited o).2 hax)) (hs ha)
      rw [not_not.1 fun h3 ↦ (hT x h3).elim h1 h2, not_not.1 fun h3 ↦ (hT' x h3).elim h1 h2]
  · rfl

/-- The image of the vacuum under the conjugate of an operator on `s ⊆ A` is excited in `A` only. -/
theorem conjExp_vacuum_mem (hT : ∀ x, T x ≠ 0 → excited o x ⊆ A ∨ excited o x ⊆ Aᶜ)
    {O : Matrix (Config X) (Config X) ℂ} {s : Finset E} (hO : O ∈ supportedOperators X s)
    (hs : s ⊆ A) : conjExp (creation (.trivial o) T) (ofMatrix O) (ket o) ∈ regionVectors o A :=
  apply_mem_regionVectors (fun _ he ↦ commute_conjExp_excitedAt hT hO hs he) ket_mem_regionVectors

section Exchange

variable {σ : ExchangeFactor o}

/-- **A local term excites sites of its side only**, for any exchange factor: if a central `T`
connects no site of `A` with a site outside and `O` is local on `s ⊆ A`, then `e^{-T} O e^T |o⟩`
is excited in `A` only. -/
theorem conjExp_vacuum_mem_of_isLocal (hT : ∀ x, T x ≠ 0 → excited o x ⊆ A ∨ excited o x ⊆ Aᶜ)
    (hTc : σ.IsCentralFun T) {O : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hO : IsLocal σ s O) (hs : s ⊆ A) :
    conjExp (creation σ T) (ofMatrix O) (ket o) ∈ regionVectors o A := by
  refine apply_mem_regionVectors (fun e he ↦ ?_) ket_mem_regionVectors
  rw [conjExp_creation_eq hO hTc]
  refine commute_conjExp (commute_creation_diag σ fun x hx y _ ↦ ?_) ?_
  · rw [near_apply] at hx
    obtain ⟨⟨e', he', hxe'⟩, hTx⟩ := ite_ne_right_iff.1 hx
    have hxe : x e = o e := by
      by_contra h
      rcases hT x hTx with h1 | h1
      · exact he (h1 ((mem_excited o).2 h))
      · exact Finset.mem_compl.1 (h1 ((mem_excited o).2 hxe')) (hs he')
    simp [join, hxe]
  · refine ext_ket fun y ↦ ?_
    ext w
    rw [mul_apply_eq_comp, mul_apply_eq_comp, excitedAt, diag_ket, map_smul, diag_apply,
      PiLp.smul_apply, ofMatrix_ket_apply, smul_eq_mul]
    by_cases h : O w y = 0
    · rw [h, mul_zero, mul_zero]
    · have h1 := hO.excited_iff w y h e fun h ↦ he (hs h)
      simp only [ne_eq, h1]

end Exchange

/-- Couplings between `A` and its complement vanish. -/
abbrev SplitsAt (S : ι → Finset E) (c : ι → ℂ) (A : Finset E) : Prop :=
  ∀ i, c i ≠ 0 → S i ⊆ A ∨ S i ⊆ Aᶜ

/-- The iterates of the cluster equation split with the terms. -/
private theorem clusterIterate_split {c : ι → ℂ} (hc : SplitsAt S c A) (n : ℕ) :
    ∀ x, clusterIterate o ε Φ n c x ≠ 0 → excited o x ⊆ A ∨ excited o x ⊆ Aᶜ := by
  induction n with
  | zero => exact fun x hx ↦ absurd rfl hx
  | succ n ih =>
    intro x hx
    rw [clusterIterate_succ, clusterStep_coupled] at hx
    have h1 := neg_ne_zero.1 (left_ne_zero_of_mul (div_eq_mul_inv (G := ℂ) _ _ ▸ hx))
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    refine (hc i (left_ne_zero_of_mul hi)).imp (fun h ↦ ?_) fun h ↦ ?_
    · exact conjExp_vacuum_mem ih (Φ.mem i) h x (right_ne_zero_of_mul hi)
    · refine conjExp_vacuum_mem (A := Aᶜ) (fun y hy ↦ ?_) (Φ.mem i) h x (right_ne_zero_of_mul hi)
      simpa [or_comm] using ih y hy

private theorem clusterIterate_eqOn (hε : energy ε o = 0) {c c' : ι → ℂ} (hc : SplitsAt S c A)
    (hc' : SplitsAt S c' A) (h : ∀ i, S i ⊆ A → c i = c' i) (n : ℕ) :
    ∀ x, excited o x ⊆ A → clusterIterate o ε Φ n c x = clusterIterate o ε Φ n c' x := by
  induction n with
  | zero => exact fun x _ ↦ by rw [clusterIterate_zero, clusterIterate_zero]
  | succ n ih =>
    intro x hx
    rw [clusterIterate_succ, clusterIterate_succ, clusterStep_coupled, clusterStep_coupled]
    by_cases hxo : x = o
    · rw [hxo, hε, Complex.ofReal_zero, div_zero, div_zero]
    suffices hsum : ∀ i, c i * conjExp (creation (.trivial o) (clusterIterate o ε Φ n c))
        (ofMatrix (Φ.term i)) (ket o) x = c' i *
          conjExp (creation (.trivial o) (clusterIterate o ε Φ n c')) (ofMatrix (Φ.term i)) (ket o)
            x by
      rw [Finset.sum_congr rfl fun i _ ↦ hsum i]
    intro i
    by_cases hi : S i ⊆ A
    · rw [h i hi, conjExp_eq_of_eqOn (clusterIterate_split hc n) (clusterIterate_split hc' n) ih
        (Φ.mem i) hi]
    · -- A term outside `A` does not excite sites in `A` only.
      have key : ∀ {c : ι → ℂ}, SplitsAt S c A → c i *
          conjExp (creation (.trivial o) (clusterIterate o ε Φ n c)) (ofMatrix (Φ.term i)) (ket o)
            x = 0 := by
        intro c hc
        by_contra h0
        have h1 := conjExp_vacuum_mem (A := Aᶜ) (fun y hy ↦ by
          simpa [or_comm] using clusterIterate_split hc n y hy) (Φ.mem i)
          ((hc i (left_ne_zero_of_mul h0)).resolve_left hi) x (right_ne_zero_of_mul h0)
        refine hxo ((excited_eq_empty_iff o).1 (Finset.eq_empty_of_forall_notMem fun e he ↦ ?_))
        exact Finset.mem_compl.1 (h1 he) (hx he)
      rw [key hc, key hc']

namespace IsWeakPerturbationIn

/-- **The dressing splits with the terms**, for any exchange factor. -/
theorem dressingWith_split {σ : ExchangeFactor o} {V : ι → Matrix (Config X) (Config X) ℂ}
    {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (h : IsWeakPerturbationIn σ p ε S V Δ v k d) (hq : IsCentralCharge σ V q) {c : ι → ℂ}
    (hc1 : ‖c‖ < 1) (hc : SplitsAt S c A) (x : Config X) (hx : dressingWith σ ε V c x ≠ 0) :
    excited o x ⊆ A ∨ excited o x ⊆ Aᶜ := by
  have key : ∀ n x, clusterIterateWith σ ε V n c x ≠ 0 →
      excited o x ⊆ A ∨ excited o x ⊆ Aᶜ := fun n ↦ by
    induction n with
    | zero => exact fun x hx ↦ absurd rfl hx
    | succ n ih =>
      intro x hx
      have hTc := hq.isCentralFun (hq.clusterIterateWith_eq_zero (ε := ε) c n)
      rw [clusterIterateWith_succ, clusterStep_smul] at hx
      have h1 := neg_ne_zero.1 (left_ne_zero_of_mul (div_eq_mul_inv (G := ℂ) _ _ ▸ hx))
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      refine (hc i (left_ne_zero_of_mul hi)).imp (fun h' ↦ ?_) fun h' ↦ ?_
      · exact conjExp_vacuum_mem_of_isLocal ih hTc (h.isLocal i) h' x (right_ne_zero_of_mul hi)
      · refine conjExp_vacuum_mem_of_isLocal (A := Aᶜ) (fun y hy ↦ ?_) hTc (h.isLocal i) h' x
          (right_ne_zero_of_mul hi)
        simpa [or_comm] using ih y hy
  by_contra hx'
  refine hx (tendsto_nhds_unique
    ((tendsto_pi_nhds.1 (h.tendsto_clusterIterateWith hq hc1)) x) ?_)
  exact tendsto_const_nhds.congr fun n ↦ (not_not.1 fun h0 ↦ hx' (key n x h0)).symm

/-- **The dressing splits with the terms.** -/
theorem isSplit_dressing (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ}
    (hc1 : ‖c‖ < 1)
    (hc : SplitsAt S c A) : IsSplit o (coupled Φ c) (dressing o ε Φ c) A where
  term i hi := hc i fun h0 ↦ hi (by rw [coupled_term, h0, zero_smul])
  dressing := h.dressingWith_split (isCentralCharge_trivial _) hc1 hc

/-- The dressing in `A` depends on the terms in `A` only. -/
theorem dressing_eqOn (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c c' : ι → ℂ}
    (hc1 : ‖c‖ < 1)
    (hc1' : ‖c'‖ < 1) (hc : SplitsAt S c A) (hc' : SplitsAt S c' A)
    (hcc : ∀ i, S i ⊆ A → c i = c' i) (x : Config X) (hx : excited o x ⊆ A) :
    dressing o ε Φ c x = dressing o ε Φ c' x :=
  tendsto_nhds_unique ((tendsto_pi_nhds.1 (h.tendsto_clusterIterate hc1)) x)
    (((tendsto_pi_nhds.1 (h.tendsto_clusterIterate hc1')) x).congr fun n ↦
      (clusterIterate_eqOn h.energy_eq_zero hc hc' hcc n x hx).symm)

end IsWeakPerturbationIn

/-! ### The Hamiltonian of a region -/

variable (ε Ψ A) in
/-- The energies and the terms in the region `A`. -/
def regionHam : Matrix (Config X) (Config X) ℂ :=
  Matrix.diagonal (fun x ↦ ((∑ e ∈ A, ε e (x e) : ℝ) : ℂ)) + ∑ i with S i ⊆ A, Ψ.term i

theorem diagonal_sum_mem (A : Finset E) :
    Matrix.diagonal (fun x : Config X ↦ ((∑ e ∈ A, ε e (x e) : ℝ) : ℂ)) ∈
      supportedOperators X A :=
  diagonal_mem_supportedOperators fun x y h ↦ by
    congr 1
    exact Finset.sum_congr rfl fun e he ↦ by rw [h e he]

theorem regionHam_mem : regionHam ε Ψ A ∈ supportedOperators X A :=
  add_mem (diagonal_sum_mem A) (sum_mem fun i hi ↦
    supportedOperators_mono (Finset.mem_filter.1 hi).2 (Ψ.mem i))

/-- The rest of the Hamiltonian acts outside `A`. -/
theorem sub_regionHam_mem (h : ∀ i, Ψ.term i ≠ 0 → S i ⊆ A ∨ S i ⊆ Aᶜ) :
    Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Ψ.hamiltonian - regionHam ε Ψ A ∈
      supportedOperators X Aᶜ := by
  have h1 : Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Ψ.hamiltonian - regionHam ε Ψ A =
      Matrix.diagonal (fun x ↦ ((∑ e ∈ Aᶜ, ε e (x e) : ℝ) : ℂ)) +
        ∑ i with ¬ S i ⊆ A, Ψ.term i := by
    rw [regionHam, LocalInteraction.hamiltonian,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ S i ⊆ A) Ψ.term]
    have h2 : Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) =
        Matrix.diagonal (fun x ↦ ((∑ e ∈ A, ε e (x e) : ℝ) : ℂ)) +
          Matrix.diagonal (fun x ↦ ((∑ e ∈ Aᶜ, ε e (x e) : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_add]
      congr 1
      funext x
      rw [energy, ← Finset.sum_add_sum_compl A]
      push_cast
      rfl
    rw [h2]
    abel
  rw [h1]
  refine add_mem (diagonal_sum_mem _) (sum_mem fun i hi ↦ ?_)
  by_cases h0 : Ψ.term i = 0
  · rw [h0]
    exact zero_mem _
  · exact supportedOperators_mono ((h i h0).resolve_left (Finset.mem_filter.1 hi).2) (Ψ.mem i)

/-! ### The vacuum functional of a split system -/

variable (o ε Ψ T A) in
/-- The conjugate `K_A` of the Hamiltonian of the region `A`. -/
def undressedRegion : L1 (Config X) →L[ℂ] L1 (Config X) :=
  conjExp (creation (.trivial o) T) (ofMatrix (regionHam ε Ψ A))

section Split

variable (hs : IsSplit o Ψ T A) (hT : IsClusterSolution o ε Ψ p T k)
  (h : IsWeakPerturbationIn (.trivial o) p ε S Ψ.term Δ v k d)

omit [Fintype ι] in
/-- The conjugate of an operator on `A` commutes with the creation of excitations outside `A`. -/
theorem commute_conjExp_creation_compl {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X A) {g : L1 (Config X)} (hg : g ∈ regionVectors o Aᶜ) :
    Commute (conjExp (creation (.trivial o) T) (ofMatrix O))
      (creation (.trivial o) (WithLp.ofLp g)) :=
  commute_conjExp (commute_creation (isCentralFun_trivial _) _)
    ((isLocal_of_mem_supportedOperators hO).commute_creation fun x hx e he ↦ by
    by_contra h'
    exact Finset.mem_compl.1 (hg x hx ((mem_excited o).2 h')) he).symm

theorem creation_vacuum (g : L1 (Config X)) :
    creation (.trivial o) (WithLp.ofLp g) (ket o) = g := by
  ext x
  exact creation_vacuum_apply (.trivial o) _ x

include hs hT h in
/-- On the functions excited in `A` only, `K - E₀ = K_A - e_A`, where `K_A |o⟩ = e_A |o⟩`. -/
theorem undressed_apply_of_mem {g : L1 (Config X)} (hg : g ∈ regionVectors o A) :
    undressedRegion o ε Ψ T A (ket o) = undressedRegion o ε Ψ T A (ket o) o • ket o ∧
    undressed o ε Ψ T g - dressedEnergy o Ψ T • g =
      undressedRegion o ε Ψ T A g - undressedRegion o ε Ψ T A (ket o) o • g := by
  set K' := conjExp (creation (.trivial o) T) (ofMatrix
    (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Ψ.hamiltonian - regionHam ε Ψ A)) with hK'
  have hsum : undressed o ε Ψ T = undressedRegion o ε Ψ T A + K' := by
    rw [undressed, undressedRegion, hK', ← conjExp_add, ← ofMatrix_add, add_sub_cancel,
      ofMatrix_add, ofMatrix_diagonal]
  have hvac := hT.undressed_vacuum h
  rw [hsum, add_apply] at hvac
  have h1 : undressedRegion o ε Ψ T A (ket o) ∈ regionVectors o A :=
    conjExp_vacuum_mem hs.dressing regionHam_mem subset_rfl
  have h2 : K' (ket o) ∈ regionVectors o Aᶜ :=
    conjExp_vacuum_mem hs.compl.dressing (sub_regionHam_mem hs.term) subset_rfl
  have h1' : undressedRegion o ε Ψ T A (ket o) ∈ regionVectors o Aᶜ := by
    rw [eq_sub_of_add_eq hvac]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ket_mem_regionVectors) h2
  have h3 := eq_smul_ket_of_mem_of_mem h1 h1'
  refine ⟨h3, ?_⟩
  have h4 : K' (ket o) = (dressedEnergy o Ψ T - undressedRegion o ε Ψ T A (ket o) o) • ket o := by
    rw [sub_smul, ← h3, ← hvac, add_sub_cancel_left]
  have h5 : K' g = (dressedEnergy o Ψ T - undressedRegion o ε Ψ T A (ket o) o) • g := by
    have h6 : Commute K' (creation (.trivial o) (WithLp.ofLp g)) :=
      commute_conjExp_creation_compl (sub_regionHam_mem hs.term) (by rwa [compl_compl])
    conv_lhs => rw [← creation_vacuum (o := o) g]
    rw [← mul_apply_eq_comp, h6.eq, mul_apply_eq_comp, h4, map_smul, creation_vacuum]
  rw [hsum, add_apply, h5]
  module

include hs hT h in
/-- The operator `M` preserves the functions excited in `A` only, and is given there by `K_A`. -/
theorem excitationOp_apply_of_mem {f : L1 (Config X)} (hf : f ∈ regionVectors o A) :
    excitationOp o ε Ψ T f =
      undressedRegion o ε Ψ T A (diag (fun x ↦ (energy ε x : ℂ)⁻¹) f) -
        undressedRegion o ε Ψ T A (ket o) o • diag (fun x ↦ (energy ε x : ℂ)⁻¹) f + f o • ket o ∧
    excitationOp o ε Ψ T f ∈ regionVectors o A := by
  have hg : diag (fun x ↦ (energy ε x : ℂ)⁻¹) f ∈ regionVectors o A := fun x hx ↦ by
    rw [diag_apply] at hx
    exact hf x (right_ne_zero_of_mul hx)
  have h1 : excitationOp o ε Ψ T f =
      undressedRegion o ε Ψ T A (diag (fun x ↦ (energy ε x : ℂ)⁻¹) f) -
        undressedRegion o ε Ψ T A (ket o) o • diag (fun x ↦ (energy ε x : ℂ)⁻¹) f +
          f o • ket o := by
    rw [excitationOp_apply, (undressed_apply_of_mem hs hT h hg).2]
  refine ⟨h1, ?_⟩
  rw [h1]
  refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ hg))
    (Submodule.smul_mem _ _ ket_mem_regionVectors)
  exact apply_mem_regionVectors
    (fun _ he ↦ commute_conjExp_excitedAt hs.dressing regionHam_mem subset_rfl he) hg

include hs hT h in
/-- The vacuum functional is an eigenvector of `K_A`. -/
theorem vacuumFunctional_undressedRegion (f : L1 (Config X)) :
    vacuumFunctional o ε Ψ T (undressedRegion o ε Ψ T A f) =
      undressedRegion o ε Ψ T A (ket o) o * vacuumFunctional o ε Ψ T f := by
  have hcomm : Commute (undressedRegion o ε Ψ T A) (undressed o ε Ψ T) := by
    have h1 : Commute (regionHam ε Ψ A)
        (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Ψ.hamiltonian) := by
      have h2 := (commute_of_mem_supportedOperators_of_disjoint (regionHam_mem (ε := ε) (Ψ := Ψ))
        (sub_regionHam_mem (ε := ε) hs.term) disjoint_compl_right).add_right
          (Commute.refl (regionHam ε Ψ A))
      rwa [sub_add_cancel] at h2
    rw [undressed, ← ofMatrix_diagonal, ← ofMatrix_add, undressedRegion, Commute, SemiconjBy,
      ← conjExp_mul, ← conjExp_mul, ← ofMatrix_mul, ← ofMatrix_mul, h1.eq]
  have hv := (undressed_apply_of_mem hs hT h (ket_mem_regionVectors (o := o) (A := A))).1
  have key := hT.eq_smul_vacuumFunctional h (L := ⊤)
    (l := (vacuumFunctional o ε Ψ T : L1 (Config X) →ₗ[ℂ] ℂ) ∘ₗ
      (undressedRegion o ε Ψ T A : L1 (Config X) →ₗ[ℂ] L1 (Config X)))
    (a := undressedRegion o ε Ψ T A (ket o) o) (fun _ _ ↦ Submodule.mem_top) (fun f _ ↦ ?_)
    (f := f) Submodule.mem_top
  · exact key
  · change vacuumFunctional o ε Ψ T (undressedRegion o ε Ψ T A (excitationOp o ε Ψ T f)) = _
    rw [excitationOp_apply, map_add, map_sub, map_smul, map_smul, map_add, map_sub, map_smul,
      map_smul, ← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, hT.vacuumFunctional_undressed h,
      hv, map_smul, hT.vacuumFunctional_vacuum h]
    simp [mul_comm, ket_apply]

include hs hT h in
/-- **The vacuum functional factorizes**: `ℓ(g f) = ℓ(g) ℓ(f)` in the algebra of excitations, for
`f` excited in `A` only and `g` excited outside `A` only. -/
theorem vacuumFunctional_creation {f g : L1 (Config X)} (hf : f ∈ regionVectors o A)
    (hg : g ∈ regionVectors o Aᶜ) :
    vacuumFunctional o ε Ψ T (creation (.trivial o) (WithLp.ofLp g) f) =
      vacuumFunctional o ε Ψ T g * vacuumFunctional o ε Ψ T f := by
  have hcomm : Commute (undressedRegion o ε Ψ T A) (creation (.trivial o) (WithLp.ofLp g)) :=
    commute_conjExp_creation_compl regionHam_mem hg
  refine hT.eq_smul_vacuumFunctional h (L := regionVectors o A)
    (l := (vacuumFunctional o ε Ψ T : L1 (Config X) →ₗ[ℂ] ℂ) ∘ₗ
      (creation (.trivial o) (WithLp.ofLp g) : L1 (Config X) →ₗ[ℂ] L1 (Config X)))
    (fun f hf ↦ (excitationOp_apply_of_mem hs hT h hf).2) (fun f hf ↦ ?_) hf
  change vacuumFunctional o ε Ψ T
    (creation (.trivial o) (WithLp.ofLp g) (excitationOp o ε Ψ T f)) = _
  rw [(excitationOp_apply_of_mem hs hT h hf).1, map_add, map_sub, map_smul, map_smul, map_add,
    map_sub, map_smul, map_smul, ← mul_apply_eq_comp, ← hcomm.eq, mul_apply_eq_comp,
    vacuumFunctional_undressedRegion hs hT h, creation_vacuum]
  simp [mul_comm]

end Split

namespace IsWeakPerturbationIn

/-- **The expectation values in `A` depend on the terms in `A` only**, when no term connects `A`
with its complement. -/
theorem expectation_eq_of_isSplit (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    {c c' : ι → ℂ}
    (hc1 : ‖c‖ < 1) (hc1' : ‖c'‖ < 1) (hc : SplitsAt S c A) (hc' : SplitsAt S c' A)
    (hcc : ∀ i, S i ⊆ A → c i = c' i) {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X A) :
    expectation o ε (coupled Φ c) (dressing o ε Φ c) O =
      expectation o ε (coupled Φ c') (dressing o ε Φ c') O := by
  have hs := h.isSplit_dressing hc1 hc
  have hs' := h.isSplit_dressing hc1' hc'
  have hT := h.isClusterSolution_dressing hc1
  have hT' := h.isClusterSolution_dressing hc1'
  have hw := h.withCouplings hc1.le
  have hw' := h.withCouplings hc1'.le
  have heq := h.dressing_eqOn hc1 hc1' hc hc' hcc
  have hK : undressedRegion o ε (coupled Φ c) (dressing o ε Φ c) A =
      undressedRegion o ε (coupled Φ c') (dressing o ε Φ c') A := by
    have h1 : regionHam ε (coupled Φ c) A = regionHam ε (coupled Φ c') A := by
      rw [regionHam, regionHam]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [coupled_term, coupled_term, hcc i (Finset.mem_filter.1 hi).2]
    rw [undressedRegion, undressedRegion, h1]
    exact conjExp_eq_of_eqOn hs.dressing hs'.dressing heq regionHam_mem subset_rfl
  have h2 := hT'.eq_smul_vacuumFunctional hw' (L := regionVectors o A)
    (l := (vacuumFunctional o ε (coupled Φ c) (dressing o ε Φ c) : L1 (Config X) →ₗ[ℂ] ℂ))
    (a := 1) (fun f hf ↦ (excitationOp_apply_of_mem hs' hT' hw' hf).2) (fun f hf ↦ ?_)
    (conjExp_vacuum_mem hs'.dressing hO subset_rfl)
  · rw [expectation, conjExp_eq_of_eqOn hs.dressing hs'.dressing heq hO subset_rfl, expectation]
    exact h2.trans (one_mul _)
  · have h3 : excitationOp o ε (coupled Φ c') (dressing o ε Φ c') f =
        excitationOp o ε (coupled Φ c) (dressing o ε Φ c) f := by
      rw [(excitationOp_apply_of_mem hs' hT' hw' hf).1, (excitationOp_apply_of_mem hs hT hw hf).1,
        hK]
    rw [h3, one_mul]
    exact hT.vacuumFunctional_excitationOp hw f

/-- **Regions without interaction are uncorrelated**: `⟨O₁ O₂⟩ = ⟨O₁⟩ ⟨O₂⟩` for `O₁` on `A` and `O₂`
outside `A`, when no term connects `A` with its complement. -/
theorem expectation_mul_of_isSplit (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    {c : ι → ℂ}
    (hc1 : ‖c‖ < 1) (hc : SplitsAt S c A) {O₁ O₂ : Matrix (Config X) (Config X) ℂ}
    (hO₁ : O₁ ∈ supportedOperators X A) (hO₂ : O₂ ∈ supportedOperators X Aᶜ) :
    expectation o ε (coupled Φ c) (dressing o ε Φ c) (O₁ * O₂) =
      expectation o ε (coupled Φ c) (dressing o ε Φ c) O₁ *
        expectation o ε (coupled Φ c) (dressing o ε Φ c) O₂ := by
  have hs := h.isSplit_dressing hc1 hc
  have h1 := conjExp_vacuum_mem hs.dressing hO₁ subset_rfl
  have h2 := conjExp_vacuum_mem hs.compl.dressing hO₂ subset_rfl
  have h3 := commute_conjExp_creation_compl (T := dressing o ε Φ c) hO₁ h2
  rw [expectation, ofMatrix_mul, conjExp_mul, mul_apply_eq_comp,
    ← creation_vacuum (o := o)
      (conjExp (creation (.trivial o) (dressing o ε Φ c)) (ofMatrix O₂) (ket o)),
    ← mul_apply_eq_comp, h3.eq, mul_apply_eq_comp,
    vacuumFunctional_creation hs (h.isClusterSolution_dressing hc1) (h.withCouplings hc1.le) h1 h2,
    mul_comm]
  rfl

end IsWeakPerturbationIn

end ProductVacuum

end LGT

end
