/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternTerms
import LGTLean.Examples.PatternWalls
import LGTLean.Models.YangMills.EvenReordering
import LGTLean.Models.YangMills.FluxReach
import LGTLean.Models.YangMills.IrrepLinkBasis
import LGTLean.Models.YangMills.StringColumn
import LGTLean.Models.YangMills.StringReference

/-!
# The hopping terms of staggered quarks above a string of flux

One species of staggered fermions with `SU(N)` colours lives on an open chain with static charges at
`x < y`. In the state without quarks the vertices of one sublattice are empty and the others are
full; the number of quarks at a vertex is the deviation from this filling
(`LGT.YangMills.MatterSites.quarkDefect`).

The support of the hopping term of a link is enlarged by at most two links on each side, so that no
end of it is at a static charge, unless it is an end of the chain
(`LGT.YangMills.MatterSites.hopSupport`). With these supports the hopping terms are in the spaces
of local operators above the string, with column bounds of the order of the hopping amplitude
(`LGT.YangMills.MatterSites.hasColumn_hop`).
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.PatternGap LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

/-! ### The supports -/

/-- The left end of the support of the hopping term of the link `e`. -/
def hopLeft (x y e : ℕ) : ℕ :=
  if e ≠ x ∧ e ≠ y then e else if e - 1 ≠ x ∧ e - 1 ≠ y then e - 1 else e - 2

/-- The right end of the support of the hopping term of the link `e`. -/
def hopRight (L x y e : ℕ) : ℕ :=
  if e + 1 ≠ x ∧ e + 1 ≠ y then e + 1 else if e + 2 ≠ x ∧ e + 2 ≠ y then min (e + 2) L
    else min (e + 3) L

/-- **The support of the hopping term of a link.** -/
def hopSupport (L x y : ℕ) (e : Fin L) : Finset (Fin L ⊕ Fin (L + 1)) :=
  intervalSites L (hopLeft x y e) (hopRight L x y e)

theorem hopLeft_bounds (x y e : ℕ) : hopLeft x y e ≤ e ∧ e ≤ hopLeft x y e + 2 ∧
    (hopLeft x y e = 0 ∨ hopLeft x y e ≠ x ∧ hopLeft x y e ≠ y) := by
  unfold hopLeft
  split_ifs <;> omega

theorem hopRight_bounds {L e : ℕ} (x y : ℕ) (he : e < L) :
    e + 1 ≤ hopRight L x y e ∧ hopRight L x y e ≤ e + 3 ∧ hopRight L x y e ≤ L ∧
      (hopRight L x y e = L ∨ hopRight L x y e ≠ x ∧ hopRight L x y e ≠ y) := by
  unfold hopRight
  split_ifs <;> omega

theorem hopSupport_mem_stringSupports {L : ℕ} (x y : ℕ) (e : Fin L) :
    hopSupport L x y e ∈ stringSupports L x y := by
  obtain ⟨h1, -, h2⟩ := hopLeft_bounds x y e
  obtain ⟨h3, -, h4, h5⟩ := hopRight_bounds x y e.isLt
  exact ⟨_, _, by omega, h4, h2, h5, rfl⟩

theorem hopSites_subset_hopSupport {L : ℕ} (x y : ℕ) (e : Fin L) :
    hopSites (chain L) e ⊆ hopSupport L x y e := by
  obtain ⟨h1, -, -⟩ := hopLeft_bounds x y e
  obtain ⟨h3, -, -, -⟩ := hopRight_bounds x y e.isLt
  intro s hs
  rcases s with e' | v
  · obtain rfl := inl_mem_hopSites.1 hs
    exact inl_mem_intervalSites.2 ⟨h1, by omega⟩
  · refine inr_mem_intervalSites.2 ?_
    rcases inr_mem_hopSites.1 hs with h | h
    · rw [h]
      change _ ≤ ((Fin.castSucc e : Fin (L + 1)) : ℕ) ∧ ((Fin.castSucc e : Fin (L + 1)) : ℕ) ≤ _
      rw [Fin.val_castSucc]
      omega
    · rw [h]
      change _ ≤ ((Fin.succ e : Fin (L + 1)) : ℕ) ∧ ((Fin.succ e : Fin (L + 1)) : ℕ) ≤ _
      rw [Fin.val_succ]
      omega

/-- An interval has at most `2 (j - i) + 1` sites. -/
theorem card_intervalSites_le (L i j : ℕ) : (intervalSites L i j).card ≤ 2 * (j - i) + 1 := by
  rw [intervalSites, Finset.card_disjSum]
  have h1 : (Finset.univ.filter fun e : Fin L ↦ i ≤ (e : ℕ) ∧ (e : ℕ) < j).card ≤ j - i := by
    rw [← Nat.card_Ico]
    exact Finset.card_le_card_of_injOn Fin.val (fun e he ↦ Finset.mem_Ico.2 (by simpa using he))
      Fin.val_injective.injOn
  have h2 : (Finset.univ.filter fun v : Fin (L + 1) ↦ i ≤ (v : ℕ) ∧ (v : ℕ) ≤ j).card ≤
      j + 1 - i := by
    rw [← Nat.card_Icc]
    exact Finset.card_le_card_of_injOn Fin.val (fun e he ↦ Finset.mem_Icc.2 (by simpa using he))
      Fin.val_injective.injOn
  omega

theorem card_hopSupport_le {L : ℕ} (x y : ℕ) (e : Fin L) : (hopSupport L x y e).card ≤ 11 := by
  obtain ⟨-, h1, -⟩ := hopLeft_bounds x y e
  obtain ⟨-, h3, -, -⟩ := hopRight_bounds x y e.isLt
  exact (card_intervalSites_le _ _ _).trans (by omega)

/-- A site is in the supports of at most seven hopping terms. -/
theorem card_filter_mem_hopSupport_le {L : ℕ} (x y : ℕ) (s : Fin L ⊕ Fin (L + 1)) :
    (Finset.univ.filter fun e ↦ s ∈ hopSupport L x y e).card ≤ 7 := by
  let k : ℕ := Sum.elim (fun e : Fin L ↦ (e : ℕ)) (fun v : Fin (L + 1) ↦ (v : ℕ)) s
  have h : ∀ e : Fin L, s ∈ hopSupport L x y e → k - 3 ≤ (e : ℕ) ∧ (e : ℕ) < k + 3 := fun e he ↦ by
    obtain ⟨h1, h2, -⟩ := hopLeft_bounds x y e
    obtain ⟨h3, h4, -, -⟩ := hopRight_bounds x y e.isLt
    rcases s with e' | v
    · have h5 := inl_mem_intervalSites.1 he
      simp only [k, Sum.elim_inl]
      omega
    · have h5 := inr_mem_intervalSites.1 he
      simp only [k, Sum.elim_inr]
      omega
  calc _ ≤ (Finset.Ico (k - 3) (k + 3)).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun e he ↦ Finset.mem_Ico.2 (h e (Finset.mem_filter.1 he).2)) Fin.val_injective.injOn
    _ ≤ 7 := by rw [Nat.card_Ico]; omega

/-! ### The quarks -/

section Quarks

variable {n : Type*} [Fintype n] {L : ℕ}

/-- The filling without quarks: `σ v` tells the vertices that are full. -/
def quarkVacuum (n : Type*) [Fintype n] (σ : Fin (L + 1) → Bool) (v : Fin (L + 1)) : Finset n :=
  if σ v then Finset.univ else ∅

/-- **The number of quarks at a vertex**: the deviation from this filling. -/
def quarkDefect (σ : Fin (L + 1) → Bool) (v : Fin (L + 1)) (ν : Finset n) : ℝ :=
  if σ v then (Fintype.card n : ℝ) - ν.card else ν.card

variable {σ : Fin (L + 1) → Bool}

theorem quarkDefect_quarkVacuum (v : Fin (L + 1)) :
    quarkDefect σ v (quarkVacuum n σ v) = 0 := by
  rw [quarkDefect, quarkVacuum]
  split_ifs <;> simp

theorem quarkDefect_nonneg (v : Fin (L + 1)) (ν : Finset n) : 0 ≤ quarkDefect σ v ν := by
  rw [quarkDefect]
  split_ifs
  · exact sub_nonneg.2 (by exact_mod_cast Finset.card_le_univ ν)
  · exact Nat.cast_nonneg _

theorem eq_quarkVacuum (v : Fin (L + 1)) (ν : Finset n) (h : quarkDefect σ v ν = 0) :
    ν = quarkVacuum n σ v := by
  rw [quarkDefect] at h
  rw [quarkVacuum]
  split_ifs at h ⊢
  · refine Finset.card_eq_iff_eq_univ ν |>.1 ?_
    exact_mod_cast (sub_eq_zero.1 h).symm
  · exact Finset.card_eq_zero.1 (by exact_mod_cast h)

theorem one_le_quarkDefect (v : Fin (L + 1)) (ν : Finset n) (h : quarkDefect σ v ν ≠ 0) :
    1 ≤ quarkDefect σ v ν := by
  rw [quarkDefect] at h ⊢
  split_ifs at h ⊢
  · have h1 : ν.card ≠ Fintype.card n := fun h1 ↦ h (by rw [h1, sub_self])
    have h2 : ν.card + 1 ≤ Fintype.card n := lt_of_le_of_ne (Finset.card_le_univ ν) h1
    have h3 : ((ν.card : ℝ) + 1) ≤ Fintype.card n := by exact_mod_cast h2
    linarith
  · have h1 : ν.card ≠ 0 := fun h1 ↦ h (by rw [h1, Nat.cast_zero])
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h1

end Quarks

/-! ### The terms -/

section Terms

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}

theorem isOddOrder_rankRel {V E κ m : Type*} [DecidableEq V] (r : V ↪ ℕ) (t : V → m → ℂ) (μ₀ : m) :
    IsOddOrder (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity t μ₀) (rankRel E r) :=
  letI := rankOrder r
  isOddOrder_vertexParity t μ₀

/-- A term of the Hamiltonian is an even operator on its links and vertices. -/
theorem quarkTerm_mem_fermionRegion {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] [Nonempty κ] {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E}
    {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ}
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (r : V ↪ ℕ) (i : P ⊕ E) :
    quarkTerm b Λ plaq β t r i ∈ fermionRegion (vertexParity (E := E) (κ := κ) (fockSign V n) ∅)
      (rankRel E r) (fermionSites plaq i) := by
  classical
  let _ := rankOrder r
  exact (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).fermionCoupling_mem_evenNet r hUl i

/-- A term of the Hamiltonian commutes with the gauge transformations and the idle signs. -/
theorem commute_quarkTerm {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E}
    {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ}
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (r : V ↪ ℕ) (i : P ⊕ E) :
    (∀ g, Commute (gaugeL2 b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D) g)
      (quarkTerm b Λ plaq β t r i)) ∧ ∀ (o : κ) s, Commute (idleOp b o s)
        (quarkTerm b Λ plaq β t r i) := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  exact ⟨fun g ↦ hF.commute_gaugeL2 hUl r hl hr g i, fun o s ↦ hF.commute_idleSign hUl r o ∅ s i⟩

/-- The norm and the labels that a hopping term reaches. -/
theorem norm_le_and_exists_finset_label {κ V E : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] [Nonempty n] {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E}
    {t : E → ℂ} {f : κ → ℕ} (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) {θ : ℝ} (hθ : ∀ e, ‖t e‖ ≤ θ)
    {ev u : κ → ℝ} {o : κ} {c : ℝ} {M : ℕ} (hu : IsFluxLabel b ev o c M u) :
    (∀ e, ‖quarkTerm b Λ (P := Empty) (fun p ↦ p.elim) (fun p ↦ p.elim) t r (.inr e)‖ ≤
      2 * (Fintype.card n : ℝ) ^ 2 * θ) ∧ ∀ w : ℝ, ∃ S : Finset ℝ, S.card ≤ (M + 1) ^ 4 ∧
        ∀ (e : E) (x y : E ⊕ V → κ × Finset n) (s : E ⊕ V), u (y s).1 = w →
          quarkTerm b Λ (P := Empty) (fun p ↦ p.elim) (fun p ↦ p.elim) t r (.inr e) (ketL2 y) x ≠
            0 → u (x s).1 ∈ S := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  refine ⟨fun e ↦ hF.norm_fermionCoupling_le hUl r (fun p ↦ p.elim) hθ _, fun w ↦ ?_⟩
  obtain ⟨S, hS, h1⟩ := hF.exists_finset_label (Λ := Λ) (plaq := fun p : Empty ↦ p.elim)
    (β := fun p ↦ p.elim) (t := t) hUl r hu (fun p ↦ p.elim) w
  exact ⟨S, hS, fun e x y s ↦ h1 (.inr e) x y s⟩

/-- The gauge group preserves the number of quarks. -/
theorem quarkDefect_eq_of_charge {L : ℕ} (σ : Fin (L + 1) → Bool) (v : Fin (L + 1)) (g : G)
    (ν ν' : Finset n) (h : (FermionFock.basis n).repr
      (((FermionFock.matter D).charge g).val (FermionFock.basis n ν)) ν' ≠ 0) :
    quarkDefect σ v ν' = quarkDefect σ v ν := by
  have h1 : (ν'.card : ℂ) = ν.card := by
    have h2 := LinearMap.congr_fun (FermionFock.commute_totalNumber_secondQ (D g)).eq
      (FermionFock.basis n ν)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, FermionFock.totalNumber_basis, map_smul] at h2
    have h3 : ∀ f, (FermionFock.basis n).repr (FermionFock.totalNumber n f) ν' =
        ν'.card * (FermionFock.basis n).repr f ν' := fun f ↦ by
      have h4 : (FermionFock.basis n).coord ν' ∘ₗ FermionFock.totalNumber n =
          (ν'.card : ℂ) • (FermionFock.basis n).coord ν' := (FermionFock.basis n).ext fun s ↦ by
        rw [LinearMap.comp_apply, FermionFock.totalNumber_basis, map_smul, LinearMap.smul_apply,
          Module.Basis.coord_apply, Module.Basis.repr_self]
        by_cases hs : s = ν'
        · rw [hs]
        · simp [Finsupp.single_eq_of_ne' hs]
      exact LinearMap.congr_fun h4 f
    have h5 := congrArg (fun f ↦ (FermionFock.basis n).repr f ν') h2
    simp only [h3, map_smul, Finsupp.smul_apply, smul_eq_mul] at h5
    exact mul_right_cancel₀ h h5
  have h2 : ν'.card = ν.card := by exact_mod_cast h1
  rw [quarkDefect, quarkDefect, h2]

/-- The filling without quarks is invariant, for matrices of determinant one. -/
theorem charge_quarkVacuum (hdet : ∀ g, (D g).det = 1) {L : ℕ} (σ : Fin (L + 1) → Bool)
    (v : Fin (L + 1)) (g : G) :
    ((FermionFock.matter D).charge g).val (FermionFock.basis n (quarkVacuum n σ v)) =
      FermionFock.basis n (quarkVacuum n σ v) := by
  rw [quarkVacuum]
  change FermionFock.secondQ (D g) _ = _
  split_ifs
  · rw [FermionFock.secondQ_basis_univ, hdet, one_smul]
  · have h2 : FermionFock.basis n ∅ = 1 := FermionFock.basis_empty
    rw [h2, FermionFock.secondQ_apply_one]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {L : ℕ} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}
  {t : Fin L → ℂ} {f : (Σ J, d J × d J) → ℕ} {o : Σ J, d J × d J}

variable (b t) in
/-- **The hopping term of a link**, `t_e ψ†_v U_e ψ_{v+1} + h.c.` -/
def stringHop (r : Fin (L + 1) ↪ ℕ) (e : Fin L) :
    ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) :=
  quarkTerm b (chain L) (P := Empty) (fun p ↦ p.elim) (fun p ↦ p.elim) t r (.inr e)

variable (b) in
/-- **The symmetries of the energies above the string**: the gauge transformations and the signs of
the idle factors. -/
def stringSymmetries (L : ℕ) (o : Σ J, d J × d J) :
    Set (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)) :=
  Set.range (gaugeL2 b (FermionFock.basis n) (chain L) fun _ ↦ FermionFock.matter D) ∪
    Set.range (idleOp b o)

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : Fin (L + 1) ↪ ℕ)

include hU hUl in
/-- The hopping term is an even operator on the link and its two ends. -/
theorem stringHop_mem_fermionRegion [Nonempty (Σ J, d J × d J)] (e : Fin L) :
    stringHop b t r e ∈ fermionRegion (vertexParity (E := Fin L) (κ := Σ J, d J × d J)
      (fockSign (Fin (L + 1)) n) ∅) (rankRel (Fin L) r) (hopSites (chain L) e) :=
  quarkTerm_mem_fermionRegion (Λ := chain L) (P := Empty) (plaq := fun p ↦ p.elim)
    (β := fun p ↦ p.elim) (t := t) hU hUl r (.inr e)

include hU hUl in
/-- The sum of the hopping terms is self-adjoint. -/
theorem isSelfAdjoint_sum_stringHop :
    IsSelfAdjoint (∑ e, stringHop b t r e) :=
  isSelfAdjoint_sum _ fun _ _ ↦
    (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).isSelfAdjoint hUl r _

variable {C ℓ : ι → ℝ} {σ : Fin (L + 1) → Bool} {A : ι} {x y : ℕ} {a M J W θ : ℝ}

include hU hUl in
/-- **The hopping terms are in the spaces of the string**, with the enlarged supports. -/
theorem stringHop_mem_symmetricSpace [Nonempty (Σ J, d J × d J)]
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (e : Fin L) :
    stringHop b t r e ∈ symmetricSpace
      (stringEnergy C ℓ (quarkDefect σ) o (∅ : Finset n) A x y a M J W) stringSupport
      (vertexParity (E := Fin L) (κ := Σ J, d J × d J) (fockSign (Fin (L + 1)) n) ∅)
      (rankRel (Fin L) r)
      (stringSupports L x y) (stringSymmetries b L o) (hopSupport L x y e) := by
  have h1 := stringHop_mem_fermionRegion (t := t) hU hUl r e
  have h2 := commute_quarkTerm (Λ := chain L) (P := Empty) (plaq := fun p ↦ p.elim)
    (β := fun p ↦ p.elim) (t := t) hU hUl hl hr r (.inr e)
  refine (mem_symmetricSpace (hopSupport_mem_stringSupports x y e)).2
    ⟨(fermionNet (isOddOrder_rankRel r _ _)).mono (hopSites_subset_hopSupport x y e) h1,
      fun c hc z w hzw ↦ ?_, ?_⟩
  · have h3 : ∀ s, stringSupport c = {s} → z s = w s := fun s hs ↦ by
      by_contra hne
      refine hzw (apply_eq_zero_of_mem_fermionRegion h1 ⟨s, fun h4 ↦ hc ?_, hne⟩)
      rw [hs]
      exact Finset.singleton_subset_iff.2 (hopSites_subset_hopSupport x y e h4)
    refine stringEnergy_congr c (fun e t he ↦ ?_) (fun v hv ↦ ?_) (fun e he ↦ ?_) fun v hv ↦ ?_
    · rw [h3 (.inl e) (by rw [he]; rfl)]
    · rw [h3 (.inr v) (by rw [hv]; rfl)]
    · rw [h3 (.inl e) (by rw [he]; rfl)]
    · rw [h3 (.inr v) (by rw [hv]; rfl)]
  · rintro _ (⟨g, rfl⟩ | ⟨s, rfl⟩)
    exacts [h2.1 g, h2.2 o s]

/-- The number of the values of the energies that a hop can reach. -/
def hopReach (N : ℕ) : ℕ :=
  (2 * N ^ 2 + 1) ^ 4 * (2 * ((2 ^ N * 2) * (2 ^ N * 2)))

include hU hUl in
/-- **The column bound of a hopping term** is of the order of the hopping amplitude, uniformly in
the representations of the links. -/
theorem hasColumn_hop [Nonempty n] {c : ℝ} (hO : IsIrrepLabel b C ℓ o.1 c (2 * Fintype.card n ^ 2))
    (hOs : Subsingleton (d o.1)) (hc : 0 < c) (hθ : ∀ e, ‖t e‖ ≤ θ) (ha : 0 < a)
    (hCA : 0 < a * C A) (hW : 0 < W) (e : Fin L) {X : Finset (Fin L ⊕ Fin (L + 1))}
    (hX : hopSites (chain L) e ⊆ X) :
    ‖stringHop b t r e‖ ≤ 2 * (Fintype.card n : ℝ) ^ 2 * θ ∧
    HasColumn (energyLabel (stringEnergy C ℓ (quarkDefect σ) o (∅ : Finset n) A x y a M J W)
      stringSupport X) 1 (stringHop b t r e)
        fun _ ↦ hopReach (Fintype.card n) * (2 * (Fintype.card n : ℝ) ^ 2 * θ) := by
  classical
  have : Nonempty (Σ J, d J × d J) := ⟨o⟩
  obtain ⟨h1, h2⟩ := norm_le_and_exists_finset_label (Λ := chain L) hU hUl r hθ
    (hO.isFluxLabel hOs)
  refine ⟨h1 e, ?_⟩
  have h3 := hasColumn_of_link (C := C) (ℓ := ℓ) (δ := quarkDefect σ) (o := o)
    (μ₀ := (∅ : Finset n)) (A := A) (x := x) (y := y) (a := a) (M := M) (J := J) (W := W) (X := X)
    (M' := (2 * Fintype.card n ^ 2 + 1) ^ 4) hO.injective ha hCA hW (h1 e) e e.castSucc e.succ
    (hX (inl_mem_hopSites.2 rfl)) (fun w z hzw s hs hs' hs'' ↦ ?_) fun K ↦ ?_
  · rw [Fintype.card_finset] at h3
    exact h3
  · by_contra hne
    refine hzw (apply_eq_zero_of_mem_fermionRegion
      (stringHop_mem_fermionRegion (t := t) hU hUl r e) ⟨s, fun h4 ↦ ?_, hne⟩)
    rcases s with e' | v
    · exact hs (congrArg _ (inl_mem_hopSites.1 h4))
    · rcases inr_mem_hopSites.1 h4 with h5 | h5
      exacts [hs' (congrArg _ h5), hs'' (congrArg _ h5)]
  · obtain ⟨S, hS, hS'⟩ := h2 (ℓ K)
    refine ⟨S.preimage ℓ hO.injective.injOn, ?_, fun w z hw hzw ↦ ?_⟩
    · exact (Finset.card_le_card_of_injOn ℓ (fun K hK ↦ Finset.mem_preimage.1 hK)
        hO.injective.injOn).trans hS
    exact Finset.mem_preimage.2 (hS' e z w (.inl e) (by rw [hw]) hzw)

end Terms

end MatterSites

end YangMills

end LGT

end
