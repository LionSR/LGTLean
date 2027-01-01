/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuantumLinkDimers.Dimers
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# The Gauss law in the sector `(d, -d)`

The states `A.state b` of the matchings `b` are a basis of the sector `(d, -d)`
(`gaussSector_eq_span`), and the Hamiltonian preserves it (`hamiltonian_mem_gaussSector`). For two
kinds of matter with signs `s` and `s'` the linear map which sends the states of the matchings to
each other intertwines the Hamiltonians with plaquette couplings `J` and `J'` if `J s = J' s'`
(`exists_intertwiner`).
-/

open Finset

noncomputable section

namespace LGT.QuantumLinkDimers

variable {V E P : Type*} [Fintype E] [DecidableEq E] {G : Graph V E P}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {cr an : V → Module.End ℂ M} {s : ℂ}

/-! ### Changing a matching -/

omit [Fintype E] in
lemma Matching.remove {b : E → Bool} (hb : Matching G b) (l : E) :
    Matching G (Function.update b l false) := by
  intro k k' hk hk' h
  have key (k : E) (hk : Function.update b l false k = true) : b k = true := by
    by_cases h : k = l
    · subst h; simp at hk
    · rwa [Function.update_of_ne h] at hk
  exact hb k k' (key k hk) (key k' hk') h

omit [Fintype E] in
lemma Matching.add {b : E → Bool} (hb : Matching G b) {l : E}
    (hl : ¬ (Covered G b (G.ev l) ∨ Covered G b (G.od l))) :
    Matching G (Function.update b l true) := by
  push Not at hl
  have key (k : E) (hk : Function.update b l true k = true) (h : k ≠ l) : b k = true := by
    rwa [Function.update_of_ne h] at hk
  have h1 (k : E) (hk : b k = true) : G.ev k ≠ G.ev l ∧ G.od k ≠ G.od l :=
    ⟨fun h ↦ hl.1 ⟨k, hk, Or.inl h⟩, fun h ↦ hl.2 ⟨k, hk, Or.inr h⟩⟩
  intro k k' hk hk' h
  by_cases e : k = l <;> by_cases e' : k' = l
  · rw [e, e']
  · subst e
    have := h1 k' (key k' hk' e')
    exact absurd h (not_or.2 ⟨this.1.symm, this.2.symm⟩)
  · subst e'
    exact absurd h (not_or.2 (h1 k (key k hk e)))
  · exact hb k k' (key k hk e) (key k' hk' e') h

omit [Fintype E] in
lemma turn_apply (b : E → Bool) (p : P) (l : E) (h : turn G b p l = true) :
    l = G.side p 0 ∨ l = G.side p 2 ∨ (b l = true ∧ l ≠ G.side p 1 ∧ l ≠ G.side p 3) := by
  by_cases h0 : l = G.side p 0
  · exact Or.inl h0
  by_cases h2 : l = G.side p 2
  · exact Or.inr (Or.inl h2)
  by_cases h1 : l = G.side p 1
  · simp [turn, h1, (side_ne (G := G) p).1.symm] at h
  by_cases h3 : l = G.side p 3
  · obtain ⟨-, -, h03, -, h13, h23⟩ := side_ne (G := G) p
    simp [turn, h3, h03.symm, h13.symm, h23.symm] at h
  · simp only [turn, Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3] at h
    exact Or.inr (Or.inr ⟨h, h1, h3⟩)

omit [Fintype E] in
lemma turnBack_apply (b : E → Bool) (p : P) (l : E) (h : turnBack G b p l = true) :
    l = G.side p 1 ∨ l = G.side p 3 ∨ (b l = true ∧ l ≠ G.side p 0 ∧ l ≠ G.side p 2) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := side_ne (G := G) p
  by_cases h1 : l = G.side p 1
  · exact Or.inl h1
  by_cases h3 : l = G.side p 3
  · exact Or.inr (Or.inl h3)
  by_cases h0 : l = G.side p 0
  · simp [turnBack, h0, h01, h02, h03] at h
  by_cases h2 : l = G.side p 2
  · simp [turnBack, h2, h23] at h
  · simp only [turnBack, Function.update_of_ne h0, Function.update_of_ne h1,
      Function.update_of_ne h2, Function.update_of_ne h3] at h
    exact Or.inr (Or.inr ⟨h, h0, h2⟩)

omit [Fintype E] in
lemma Matching.turn {b : E → Bool} (hb : Matching G b) {p : P} (hp : Turnable G b p) :
    Matching G (turn G b p) := by
  have h01 := G.side₀₁ p
  have h12 := G.side₁₂ p
  have h23 := G.side₂₃ p
  have h30 := G.side₃₀ p
  have he := G.ev_ne p
  have ho := G.od_ne p
  -- a remaining dimer does not meet the new ones
  have key (l : E) (hl : b l = true) (h1 : l ≠ G.side p 1) (h3 : l ≠ G.side p 3) :
      (G.ev l ≠ G.ev (G.side p 0) ∧ G.od l ≠ G.od (G.side p 0)) ∧
        G.ev l ≠ G.ev (G.side p 2) ∧ G.od l ≠ G.od (G.side p 2) :=
    ⟨⟨fun h ↦ h3 (hb _ _ hl hp.2.2.2 (Or.inl (h.trans h30.symm))),
      fun h ↦ h1 (hb _ _ hl hp.2.1 (Or.inr (h.trans h01)))⟩,
      fun h ↦ h1 (hb _ _ hl hp.2.1 (Or.inl (h.trans h12.symm))),
      fun h ↦ h3 (hb _ _ hl hp.2.2.2 (Or.inr (h.trans h23)))⟩
  intro l l' hl hl' h
  rcases turn_apply b p l hl with rfl | rfl | ⟨a1, a2, a3⟩ <;>
    rcases turn_apply b p l' hl' with rfl | rfl | ⟨c1, c2, c3⟩
  · rfl
  · exact absurd h (not_or.2 ⟨he, ho⟩)
  · have := (key l' c1 c2 c3).1; exact absurd h (not_or.2 ⟨this.1.symm, this.2.symm⟩)
  · exact absurd h (not_or.2 ⟨he.symm, ho.symm⟩)
  · rfl
  · have := (key l' c1 c2 c3).2; exact absurd h (not_or.2 ⟨this.1.symm, this.2.symm⟩)
  · exact absurd h (not_or.2 (key l a1 a2 a3).1)
  · exact absurd h (not_or.2 (key l a1 a2 a3).2)
  · exact hb _ _ a1 c1 h

omit [Fintype E] in
lemma Matching.turnBack {b : E → Bool} (hb : Matching G b) {p : P} (hp : Returnable G b p) :
    Matching G (turnBack G b p) := by
  have h01 := G.side₀₁ p
  have h12 := G.side₁₂ p
  have h23 := G.side₂₃ p
  have h30 := G.side₃₀ p
  have he : G.ev (G.side p 1) ≠ G.ev (G.side p 3) := by rw [h12, h30]; exact (G.ev_ne p).symm
  have ho : G.od (G.side p 1) ≠ G.od (G.side p 3) := by rw [← h01, ← h23]; exact G.od_ne p
  have key (l : E) (hl : b l = true) (h0 : l ≠ G.side p 0) (h2 : l ≠ G.side p 2) :
      (G.ev l ≠ G.ev (G.side p 1) ∧ G.od l ≠ G.od (G.side p 1)) ∧
        G.ev l ≠ G.ev (G.side p 3) ∧ G.od l ≠ G.od (G.side p 3) :=
    ⟨⟨fun h ↦ h2 (hb _ _ hl hp.2.2.1 (Or.inl (h.trans h12))),
      fun h ↦ h0 (hb _ _ hl hp.1 (Or.inr (h.trans h01.symm)))⟩,
      fun h ↦ h0 (hb _ _ hl hp.1 (Or.inl (h.trans h30))),
      fun h ↦ h2 (hb _ _ hl hp.2.2.1 (Or.inr (h.trans h23.symm)))⟩
  intro l l' hl hl' h
  rcases turnBack_apply b p l hl with rfl | rfl | ⟨a1, a2, a3⟩ <;>
    rcases turnBack_apply b p l' hl' with rfl | rfl | ⟨c1, c2, c3⟩
  · rfl
  · exact absurd h (not_or.2 ⟨he, ho⟩)
  · have := (key l' c1 c2 c3).1; exact absurd h (not_or.2 ⟨this.1.symm, this.2.symm⟩)
  · exact absurd h (not_or.2 ⟨he.symm, ho.symm⟩)
  · rfl
  · have := (key l' c1 c2 c3).2; exact absurd h (not_or.2 ⟨this.1.symm, this.2.symm⟩)
  · exact absurd h (not_or.2 (key l a1 a2 a3).1)
  · exact absurd h (not_or.2 (key l a1 a2 a3).2)
  · exact hb _ _ a1 c1 h

/-! ### The Gauss law -/

open Classical in
variable (G) in
/-- The number of dimers at a site. -/
def dimers (b : E → Bool) (x : V) : ℕ := #{l | b l = true ∧ (G.ev l = x ∨ G.od l = x)}

open Classical in
omit [DecidableEq E] in
/-- The Gauss law in terms of the number of dimers. -/
lemma mem_gaussSector {Φ : Space E M} : Φ ∈ gaussSector G cr an ↔ ∀ b x,
    cr x (an x (Φ b)) = (if G.even x then (dimers G b x : ℂ) else 1 - dimers G b x) • Φ b := by
  have hflux (f : E → Prop) [DecidablePred f] (b : E → Bool) :
      ∑ l, (if f l then flux l b else 0) + ∑ l, (if f l then (1 / 2 : ℂ) else 0) =
        #{l | b l = true ∧ f l} := by
    rw [← sum_add_distrib, card_filter]
    push_cast
    refine sum_congr rfl fun l _ ↦ ?_
    by_cases h : f l <;> cases h' : b l <;> simp [flux, h, h'] <;> norm_num
  have hdim (b : E → Bool) (x : V) : dimers G b x =
      if G.even x then #{l | b l = true ∧ G.ev l = x} else #{l | b l = true ∧ G.od l = x} := by
    split_ifs with hx
    · exact congrArg card (filter_congr fun l _ ↦ and_congr_right fun _ ↦
        or_iff_left fun h ↦ G.odd_od l (h ▸ hx))
    · exact congrArg card (filter_congr fun l _ ↦ and_congr_right fun _ ↦
        or_iff_right fun h ↦ hx (h ▸ G.even_ev l))
  have happ (x : V) (z : ℂ) (b : E → Bool) : ((gauss G cr an x - z • 1) Φ) b =
      cr x (an x (Φ b)) - ((∑ l, ((if G.ev l = x then flux l b else 0) -
        if G.od l = x then flux l b else 0)) + z) • Φ b := by
    have h1 (f : (E → Bool) → ℂ) : (onFlux f Φ) b = f b • Φ b := by
      induction Φ using Finsupp.induction_linear with
      | zero => simp
      | add φ ψ h1 h2 => rw [map_add, Finsupp.add_apply, h1, h2, Finsupp.add_apply, smul_add]
      | single c v =>
        rw [onFlux_single, Finsupp.smul_apply]
        by_cases h : c = b
        · rw [h]
        · simp [Finsupp.single_eq_of_ne' h]
    simp only [gauss, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, h1]
    simp only [onMatter, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      Module.End.mul_apply]
    rw [add_smul, sub_sub]
  have hval (b : E → Bool) (x : V) : (∑ l, ((if G.ev l = x then flux l b else 0) -
      if G.od l = x then flux l b else 0)) +
        (if G.even x then halfDegree G x else 1 - halfDegree G x) =
      if G.even x then (dimers G b x : ℂ) else 1 - dimers G b x := by
    have he (hx : G.even x) (l : E) : ¬ G.od l = x := fun h ↦ G.odd_od l (h ▸ hx)
    have ho (hx : ¬ G.even x) (l : E) : ¬ G.ev l = x := fun h ↦ hx (h ▸ G.even_ev l)
    rw [hdim, halfDegree]
    split_ifs with hx
    · simp only [he hx, ite_false, sub_zero, add_zero]
      exact hflux _ b
    · simp only [ho hx, ite_false, zero_sub, zero_add, sum_neg_distrib]
      rw [← hflux]; ring
  simp only [gaussSector, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h b x
    have := DFunLike.congr_fun (h x) b
    rw [happ, hval, Finsupp.zero_apply] at this
    exact sub_eq_zero.1 this
  · intro h x
    ext b
    rw [happ, hval, Finsupp.zero_apply, h b x, sub_self]

omit [DecidableEq E] in
lemma dimers_of_matching {b : E → Bool} (hb : Matching G b) (x : V) : open Classical in
    dimers G b x = if Covered G b x then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨l, hl, hlx⟩ := h
    refine card_eq_one.2 ⟨l, ?_⟩
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hk, hkx⟩
      refine hb k l hk hl ?_
      rcases hlx with h1 | h1 <;> rcases hkx with h2 | h2
      · exact Or.inl (h2.trans h1.symm)
      · exact absurd (h1 ▸ G.even_ev l) (h2 ▸ G.odd_od k)
      · exact absurd (h2 ▸ G.even_ev k) (h1 ▸ G.odd_od l)
      · exact Or.inr (h2.trans h1.symm)
    · rintro rfl; exact ⟨hl, hlx⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ hl ↦ h ⟨l, hl⟩)

omit [DecidableEq E] in
lemma occN_of_matching {b : E → Bool} (hb : Matching G b) (x : V) : open Classical in
    occN G b x = if G.even x then (dimers G b x : ℂ) else 1 - dimers G b x := by
  classical
  rw [dimers_of_matching hb, occN, occ]
  split_ifs <;> simp_all

omit [DecidableEq E] in
lemma matching_of_dimers {b : E → Bool} (h : ∀ x, dimers G b x ≤ 1) : Matching G b := by
  classical
  intro l l' hl hl' hll
  rcases hll with e | e
  · exact card_le_one.1 (h (G.ev l)) l (by simp [hl]) l' (by simp [hl', e])
  · exact card_le_one.1 (h (G.od l)) l (by simp [hl]) l' (by simp [hl', e])

/-- **The sector `(d, -d)` is spanned by the states of the matchings.** -/
theorem Matter.gaussSector_eq_span (A : Matter G cr an s) :
    gaussSector G cr an = Submodule.span ℂ (Set.range fun b : {b // Matching G b} ↦ A.state b) := by
  classical
  refine le_antisymm (fun Φ hΦ ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [← Finsupp.sum_single Φ]
    refine Submodule.sum_mem _ fun b hb ↦ ?_
    have hne : Φ b ≠ 0 := Finsupp.mem_support_iff.1 hb
    have h := mem_gaussSector.1 hΦ b
    -- the occupation numbers are zero or one
    have h1 (x : V) : dimers G b x ≤ 1 := by
      have h2 := A.number_sq x (Φ b)
      rw [h x, map_smul, map_smul, h x, smul_smul] at h2
      have h3 := smul_left_injective ℂ hne h2
      by_cases hx : G.even x
      · simp only [hx, ite_true] at h3
        have h4 : dimers G b x * dimers G b x = dimers G b x := by exact_mod_cast h3
        rcases Nat.eq_zero_or_pos (dimers G b x) with h5 | h5
        · omega
        · exact (Nat.eq_of_mul_eq_mul_left h5 (h4.trans (mul_one _).symm)).le
      · simp only [hx, ite_false] at h3
        have h4 : (dimers G b x : ℂ) * dimers G b x = dimers G b x := by linear_combination h3
        have h4 : dimers G b x * dimers G b x = dimers G b x := by exact_mod_cast h4
        rcases Nat.eq_zero_or_pos (dimers G b x) with h5 | h5
        · omega
        · exact (Nat.eq_of_mul_eq_mul_left h5 (h4.trans (mul_one _).symm)).le
    have hm := matching_of_dimers h1
    obtain ⟨z, hz⟩ := A.eq_smul_ket b hm (Φ b) fun x ↦ by
      rw [h x, ← occN_of_matching hm, occN]; split_ifs <;> simp
    rw [hz, ← Finsupp.smul_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, hm⟩, rfl⟩)
  · rintro _ ⟨⟨b, hb⟩, rfl⟩
    refine mem_gaussSector.2 fun c x ↦ ?_
    by_cases h : b = c
    · subst h
      simp only [Matter.state, Finsupp.single_eq_same]
      rw [A.number hb, occN_of_matching hb]
    · simp [Matter.state, Finsupp.single_eq_of_ne' h]

omit [Fintype E] in
lemma Matter.linearIndependent (A : Matter G cr an s) :
    LinearIndependent ℂ fun b : {b // Matching G b} ↦ A.state b := by
  have h : LinearIndependent ℂ fun b : {b // Matching G b} ↦
      (Finsupp.single b.1 (A.ket b.1) : Space E M) := by
    rw [linearIndependent_iff']
    intro t g hg b hb
    have h1 := DFunLike.congr_fun hg b.1
    rw [Finsupp.finsetSum_apply, sum_eq_single b, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.zero_apply] at h1
    · exact (smul_eq_zero.1 h1).resolve_right (A.ket_ne_zero b.1 b.2)
    · intro c _ hc
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne' (fun h ↦ hc (Subtype.ext h)), smul_zero]
    · exact fun h ↦ absurd hb h
  exact h

/-- The basis of the sector given by the matchings. -/
def Matter.basis (A : Matter G cr an s) :
    Module.Basis {b // Matching G b} ℂ (gaussSector G cr an) :=
  (Module.Basis.span A.linearIndependent).map (LinearEquiv.ofEq _ _ A.gaussSector_eq_span.symm)

lemma Matter.coe_basis (A : Matter G cr an s) (b : {b // Matching G b}) :
    (A.basis b : Space E M) = A.state b := by
  simp [Matter.basis, Module.Basis.span_apply]

lemma Matter.state_mem (A : Matter G cr an s) {b : E → Bool} (hb : Matching G b) :
    A.state b ∈ gaussSector G cr an := A.coe_basis ⟨b, hb⟩ ▸ (A.basis ⟨b, hb⟩).2

lemma Matter.hamiltonian_mem [Fintype P] (A : Matter G cr an s) (t W J : ℂ) :
    ∀ Φ ∈ gaussSector G cr an, hamiltonian G cr an t W J Φ ∈ gaussSector G cr an := by
  classical
  intro Φ hΦ
  rw [A.gaussSector_eq_span] at hΦ
  induction hΦ using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨⟨b, hb⟩, rfl⟩ := hx
    rw [A.hamiltonian_state t W J hb]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun l _ ↦ ?_)) (Submodule.smul_mem _ _ (A.state_mem hb)))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ ↦ Submodule.add_mem _ ?_ ?_))
    · split_ifs with h h'
      exacts [A.state_mem (hb.remove l), Submodule.zero_mem _, A.state_mem (hb.add h')]
    · split_ifs with h
      exacts [A.state_mem (hb.turn h), Submodule.zero_mem _]
    · split_ifs with h
      exacts [A.state_mem (hb.turnBack h), Submodule.zero_mem _]

/-- The Hamiltonian in the sector `(d, -d)`. -/
def Matter.sectorHamiltonian [Fintype P] (A : Matter G cr an s) (t W J : ℂ) :
    Module.End ℂ (gaussSector G cr an) :=
  (hamiltonian G cr an t W J).restrict (A.hamiltonian_mem t W J)

variable {M' : Type*} [AddCommGroup M'] [Module ℂ M'] {cr' an' : V → Module.End ℂ M'} {s' : ℂ}

/-- The map between the sectors which sends the states of the matchings to each other. -/
def Matter.equiv (A : Matter G cr an s) (B : Matter G cr' an' s') :
    gaussSector G cr an ≃ₗ[ℂ] gaussSector G cr' an' := A.basis.equiv B.basis (Equiv.refl _)

lemma Matter.equiv_state (A : Matter G cr an s) (B : Matter G cr' an' s') {b : E → Bool}
    (hb : Matching G b) :
    (A.equiv B ⟨A.state b, A.state_mem hb⟩ : Space E M') = B.state b := by
  have h : (⟨A.state b, A.state_mem hb⟩ : gaussSector G cr an) = A.basis ⟨b, hb⟩ :=
    Subtype.ext (A.coe_basis ⟨b, hb⟩).symm
  rw [h, Matter.equiv, Module.Basis.equiv_apply]
  exact B.coe_basis ⟨b, hb⟩

/-- **The matter enters only through the sign of a turned pair of dimers.** -/
theorem Matter.equiv_sectorHamiltonian [Fintype P] (A : Matter G cr an s) (B : Matter G cr' an' s')
    (t W : ℂ) {J J' : ℂ} (hJ : J * s = J' * s') (Φ : gaussSector G cr an) :
    A.equiv B (A.sectorHamiltonian t W J Φ) = B.sectorHamiltonian t W J' (A.equiv B Φ) := by
  classical
  suffices h : (A.equiv B).toLinearMap ∘ₗ A.sectorHamiltonian t W J =
      B.sectorHamiltonian t W J' ∘ₗ (A.equiv B).toLinearMap from LinearMap.congr_fun h Φ
  refine A.basis.ext fun ⟨b, hb⟩ ↦ ?_
  -- a linear map on the whole space which extends the equivalence
  obtain ⟨F, hF⟩ := LinearMap.exists_extend
    ((gaussSector G cr' an').subtype ∘ₗ (A.equiv B).toLinearMap)
  have hF' (Ψ : gaussSector G cr an) : F Ψ = (A.equiv B Ψ : Space E M') := LinearMap.congr_fun hF Ψ
  have hs {c : E → Bool} (hc : Matching G c) : F (A.state c) = B.state c := by
    rw [← A.equiv_state B hc, ← hF']
  refine Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hF']
  have e : (B.sectorHamiltonian t W J' (A.equiv B (A.basis ⟨b, hb⟩)) : Space E M') =
      hamiltonian G cr' an' t W J' (B.state b) := by
    change hamiltonian G cr' an' t W J' (A.equiv B (A.basis ⟨b, hb⟩)) = _
    rw [← hF', A.coe_basis, hs hb]
  have e' : (A.sectorHamiltonian t W J (A.basis ⟨b, hb⟩) : Space E M) =
      hamiltonian G cr an t W J (A.state b) := by
    change hamiltonian G cr an t W J (A.basis ⟨b, hb⟩) = _
    rw [A.coe_basis]
  rw [e, e', A.hamiltonian_state t W J hb, B.hamiltonian_state t W J' hb, hJ]
  simp only [map_sub, map_add, map_smul, map_sum, hs hb]
  have h1 : ∀ l, F (if b l then A.state (Function.update b l false) else
      if Covered G b (G.ev l) ∨ Covered G b (G.od l) then 0 else
        A.state (Function.update b l true)) =
      if b l then B.state (Function.update b l false) else
        if Covered G b (G.ev l) ∨ Covered G b (G.od l) then 0 else
          B.state (Function.update b l true) := fun l ↦ by
    split_ifs with h h'
    exacts [hs (hb.remove l), map_zero _, hs (hb.add h')]
  have h2 : ∀ p, F (if Turnable G b p then A.state (turn G b p) else 0) =
      if Turnable G b p then B.state (turn G b p) else 0 := fun p ↦ by
    split_ifs with h
    exacts [hs (hb.turn h), map_zero _]
  have h3 : ∀ p, F (if Returnable G b p then A.state (turnBack G b p) else 0) =
      if Returnable G b p then B.state (turnBack G b p) else 0 := fun p ↦ by
    split_ifs with h
    exacts [hs (hb.turnBack h), map_zero _]
  simp only [h1, h2, h3]

end LGT.QuantumLinkDimers
