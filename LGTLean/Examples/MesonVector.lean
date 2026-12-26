/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonGap

/-!
# The bare meson on a chain

On an open chain with staggered fermions let `y₁ < y₂` be vertices such that the representation `A`
fits to a quark at `y₁` and to one at `y₂`. The gauge-invariant states with the labels of a meson
(`LGT.YangMills.MatterSites.IsMesonOn`) on the whole chain are the multiples of one state:

* `LGT.YangMills.MatterSites.meson_unique`: two such states are proportional;
* `LGT.YangMills.MatterSites.exists_mesonVector`: there is a unit vector of this kind.

A configuration with the labels of a meson has two colour indices at each vertex from `y₁` to `y₂`.
As a function of the two indices at one vertex the values of an invariant state are a multiple of a
fixed intertwiner, by Schur's lemma. So for two invariant states `ψ` and `φ` the product
`ψ(x) φ(x')` does not change if the indices of `x` and `x'` at a vertex are exchanged. After the
exchange at all vertices it is `ψ(x') φ(x)`. The product of the intertwiners of all vertices is an
invariant state.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {o : Σ J, d J × d J} {A : ι}
  {L y₁ y₂ : ℕ} {f : Fin (L + 1) → Bool}
  {x : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n}

/-! ### The configurations -/

variable (o y₁ y₂ f) in
/-- **The configuration of a meson** with the colours `α` and `ρ` of the links and `i`, `j` of the
quarks. -/
def mesonConfig (α ρ : Fin L → d A) (i j : n) :
    Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n
  | .inl e => if y₁ ≤ e ∧ (e : ℕ) < y₂ then (⟨A, α e, ρ e⟩, ∅) else (o, ∅)
  | .inr v => (o, if (v : ℕ) = y₁ then quarkState (f v) i else
      if (v : ℕ) = y₂ then quarkState (f v) j else quarkVacuum n f v)

local notation "𝐜" => mesonConfig (A := A) (L := L) o y₁ y₂ f

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem mesonConfig_link (α ρ : Fin L → d A) (i j : n) {e : Fin L} (he : y₁ ≤ e ∧ (e : ℕ) < y₂) :
    𝐜 α ρ i j (.inl e) = (⟨A, α e, ρ e⟩, ∅) := ite_eq_left he

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem mesonConfig_congr {α ρ α' ρ' : Fin L → d A} {i j i' j' : n}
    (hα : ∀ e : Fin L, y₁ ≤ e → (e : ℕ) < y₂ → α e = α' e)
    (hρ : ∀ e : Fin L, y₁ ≤ e → (e : ℕ) < y₂ → ρ e = ρ' e) (hi : i = i') (hj : j = j') :
    𝐜 α ρ i j = 𝐜 α' ρ' i' j' := by
  subst hi hj
  funext s
  rcases s with e | v
  · change (if _ then _ else _) = if _ then _ else _
    split_ifs with h
    · rw [hα e h.1 h.2, hρ e h.1 h.2]
    · rfl
  · rfl

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem update_out (α ρ : Fin L → d A) (i j : n) {e : Fin L} (he : y₁ ≤ e ∧ (e : ℕ) < y₂)
    (c : d A) : Function.update (𝐜 α ρ i j) (.inl e) (⟨A, c, ρ e⟩, ∅) =
      𝐜 (Function.update α e c) ρ i j := by
  funext s
  by_cases hs : s = .inl e
  · rw [hs, Function.update_self, mesonConfig_link _ _ _ _ he, Function.update_self]
  · rw [Function.update_of_ne hs]
    rcases s with e' | v
    · have h1 : e' ≠ e := fun h ↦ hs (by rw [h])
      change (if _ then _ else _) = if _ then _ else _
      rw [Function.update_of_ne h1]
    · rfl

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem update_in (α ρ : Fin L → d A) (i j : n) {e : Fin L} (he : y₁ ≤ e ∧ (e : ℕ) < y₂)
    (c : d A) : Function.update (𝐜 α ρ i j) (.inl e) (⟨A, α e, c⟩, ∅) =
      𝐜 α (Function.update ρ e c) i j := by
  funext s
  by_cases hs : s = .inl e
  · rw [hs, Function.update_self, mesonConfig_link _ _ _ _ he, Function.update_self]
  · rw [Function.update_of_ne hs]
    rcases s with e' | v
    · have h1 : e' ≠ e := fun h ↦ hs (by rw [h])
      change (if _ then _ else _) = if _ then _ else _
      rw [Function.update_of_ne h1]
    · rfl

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem update_left (α ρ : Fin L → d A) (i j : n) {v : Fin (L + 1)} (hv : (v : ℕ) = y₁) (i' : n) :
    Function.update (𝐜 α ρ i j) (.inr v) (o, quarkState (f v) i') = 𝐜 α ρ i' j := by
  funext s
  by_cases hs : s = .inr v
  · rw [hs, Function.update_self]
    exact Prod.ext rfl (ite_eq_left hv).symm
  · rw [Function.update_of_ne hs]
    rcases s with e | w
    · rfl
    · have h1 : (w : ℕ) ≠ y₁ := fun h ↦ hs (by rw [Fin.ext (h.trans hv.symm)])
      change (o, if _ then _ else _) = (o, if _ then _ else _)
      rw [ite_eq_right h1, ite_eq_right h1]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem update_right (hy : y₁ < y₂) (α ρ : Fin L → d A) (i j : n) {v : Fin (L + 1)}
    (hv : (v : ℕ) = y₂) (j' : n) :
    Function.update (𝐜 α ρ i j) (.inr v) (o, quarkState (f v) j') = 𝐜 α ρ i j' := by
  funext s
  by_cases hs : s = .inr v
  · rw [hs, Function.update_self]
    refine Prod.ext rfl ?_
    change _ = if _ then _ else if _ then _ else _
    rw [ite_eq_right (by omega), ite_eq_left hv]
  · rw [Function.update_of_ne hs]
    rcases s with e | w
    · rfl
    · have h1 : (w : ℕ) ≠ y₂ := fun h ↦ hs (by rw [Fin.ext (h.trans hv.symm)])
      change (o, if _ then _ else if _ then _ else _) = (o, if _ then _ else if _ then _ else _)
      rw [ite_eq_right h1, ite_eq_right h1]

/-- The configurations with the labels of a meson. -/
theorem exists_mesonConfig (hO : IsTrivialIrrep R o.1) (hy : y₁ < y₂) (hyL : y₂ ≤ L)
    (hx : IsMesonOn o A y₁ y₂ f Finset.univ x) : ∃ α ρ i j, x = 𝐜 α ρ i j := by
  have h1 : ∀ e : Fin L, y₁ ≤ e ∧ (e : ℕ) < y₂ → ∃ a c : d A, x (.inl e) = (⟨A, a, c⟩, ∅) :=
    fun e he ↦ by
      have h2 := hx.link e (Finset.mem_univ _)
      rw [refLabel_of_mem he] at h2
      have h3 := hx.idle e (Finset.mem_univ _)
      obtain ⟨⟨⟨J, a, c⟩, ν⟩, hJ⟩ : ∃ z, z = x (.inl e) := ⟨_, rfl⟩
      rw [← hJ] at h2 h3 ⊢
      obtain rfl : J = A := h2
      obtain rfl : ν = ∅ := h3
      exact ⟨a, c, rfl⟩
  have hq : ∀ v, quarkNat f v (x (.inr v)).2 = if (v : ℕ) = y₁ ∨ (v : ℕ) = y₂ then 1 else 0 :=
    fun v ↦ by
      have h2 := hx.matter v (Finset.mem_univ _)
      rw [quarkDefect_eq_quarkNat] at h2
      split_ifs at h2 ⊢ <;> exact_mod_cast h2
  obtain ⟨a₀, -, -⟩ := h1 ⟨y₁, by omega⟩ ⟨le_rfl, hy⟩
  have : Nonempty (d A) := ⟨a₀⟩
  choose! α ρ hαρ using h1
  obtain ⟨i, hi⟩ := exists_quarkState ((hq ⟨y₁, by omega⟩).trans (ite_eq_left (.inl rfl)))
  obtain ⟨j, hj⟩ := exists_quarkState ((hq ⟨y₂, by omega⟩).trans (ite_eq_left (.inr rfl)))
  refine ⟨α, ρ, i, j, funext fun s ↦ ?_⟩
  rcases s with e | v
  · by_cases he : y₁ ≤ e ∧ (e : ℕ) < y₂
    · rw [mesonConfig_link _ _ _ _ he, hαρ e he]
    · change _ = if _ then _ else _
      rw [ite_eq_right he]
      have h2 := hx.link e (Finset.mem_univ _)
      rw [refLabel, ite_eq_right he] at h2
      have h3 := hx.idle e (Finset.mem_univ _)
      have := hO.subsingleton
      obtain ⟨⟨⟨J, a, c⟩, ν⟩, hJ⟩ : ∃ z, z = x (.inl e) := ⟨_, rfl⟩
      rw [← hJ] at h2 h3 ⊢
      obtain ⟨O, a', c'⟩ := o
      obtain rfl : J = O := h2
      obtain rfl : ν = ∅ := h3
      rw [Subsingleton.elim a a', Subsingleton.elim c c']
  · refine Prod.ext (hx.site v (Finset.mem_univ _)) ?_
    change _ = if _ then _ else if _ then _ else _
    split_ifs with h2 h3
    · have h4 : v = ⟨y₁, by omega⟩ := Fin.ext h2
      rw [h4]
      exact hi
    · have h4 : v = ⟨y₂, by omega⟩ := Fin.ext h3
      rw [h4]
      exact hj
    · exact eq_quarkVacuum v _ (by
        rw [quarkDefect_eq_quarkNat, hq, ite_eq_right (by tauto), Nat.cast_zero])

/-- The other sites are neutral. -/
theorem isNeutralAt_mesonConfig (hdet : ∀ g, (D g).det = 1) (hO : IsTrivialIrrep R o.1)
    (α ρ : Fin L → d A) (i j : n) {v : Fin (L + 1)} {Z : Finset (Fin L ⊕ Fin (L + 1))}
    (h1 : ∀ e : Fin L, .inl e ∈ Z → e.castSucc = v ∨ e.succ = v → ¬(y₁ ≤ e ∧ (e : ℕ) < y₂))
    (h2 : .inr v ∈ Z → (v : ℕ) ≠ y₁ ∧ (v : ℕ) ≠ y₂) :
    IsNeutralAt R (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) v Z ∅
      (𝐜 α ρ i j) where
  link e he _ hv := by
    change IsTrivialIrrep R (if _ then _ else _ : (Σ J, d J × d J) × Finset n).1.1
    rw [ite_eq_right (h1 e he hv)]
    exact hO
  matter hv h := by
    have h3 : (𝐜 α ρ i j (.inr v)).2 = quarkVacuum n f v := by
      change (if _ then _ else if _ then _ else _) = _
      rw [ite_eq_right (h2 hv).1, ite_eq_right (h2 hv).2]
    rw [h3]
    exact charge_quarkVacuum hdet f v h

/-! ### Uniqueness -/

variable (b L) in
/-- The rotation at the vertex `v` of the chain by `h`. -/
abbrev chainRotation (v : Fin (L + 1)) (h : G) :
    ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) :=
  partialL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) Finset.univ
    (Pi.mulSingle v h)

section Neutral

variable (hdet : ∀ g, (D g).det = 1) (hO : IsTrivialIrrep R o.1)
include hdet hO

/-- At `y₁` the two indices are those of the quark and of the first link. -/
theorem isNeutralAt_left (α ρ : Fin L → d A) (i j : n) {v : Fin (L + 1)} (hv : (v : ℕ) = y₁)
    {e : Fin L} (he : (e : ℕ) = y₁) :
    IsNeutralAt R (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) v
      ((Finset.univ.erase (.inr v)).erase (.inl e)) ∅ (𝐜 α ρ i j) := by
  refine isNeutralAt_mesonConfig hdet hO α ρ i j (fun e' he' h ↦ ?_) fun h ↦
    (Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)).elim
  have h1 : (e' : ℕ) ≠ e := fun h ↦ (Finset.mem_erase.1 he').1 (by rw [Fin.ext h])
  rcases h with h | h
  · have h2 : (e' : ℕ) = v := congrArg (Fin.val (n := L + 1)) h
    omega
  · have h2 : (e' : ℕ) + 1 = v := congrArg (Fin.val (n := L + 1)) h
    omega

/-- Between `y₁` and `y₂` the two indices are those of the links. -/
theorem isNeutralAt_mid (α ρ : Fin L → d A) (i j : n) {v : Fin (L + 1)} (hv : y₁ < v)
    (hv' : (v : ℕ) < y₂) {e e' : Fin L} (he : e.succ = v) (he' : e'.castSucc = v) :
    IsNeutralAt R (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) v
      ((Finset.univ.erase (.inl e)).erase (.inl e')) ∅ (𝐜 α ρ i j) := by
  refine isNeutralAt_mesonConfig hdet hO α ρ i j (fun k hk h ↦ ?_) fun _ ↦ by omega
  have h1 := Finset.mem_erase.1 hk
  rcases h with h | h
  · exact (h1.1 (by rw [Fin.castSucc_injective _ (h.trans he'.symm)])).elim
  · exact ((Finset.mem_erase.1 h1.2).1 (by rw [Fin.succ_injective _ (h.trans he.symm)])).elim

/-- At `y₂` the two indices are those of the last link and of the quark. -/
theorem isNeutralAt_right (α ρ : Fin L → d A) (i j : n) {v : Fin (L + 1)}
    (hv : (v : ℕ) = y₂) {e : Fin L} (he : e.succ = v) :
    IsNeutralAt R (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) v
      ((Finset.univ.erase (.inl e)).erase (.inr v)) ∅ (𝐜 α ρ i j) := by
  refine isNeutralAt_mesonConfig hdet hO α ρ i j (fun k hk h ↦ ?_) fun h ↦
    (Finset.notMem_erase _ _ h).elim
  have h1 := Finset.mem_erase.1 (Finset.mem_of_mem_erase hk)
  rcases h with h | h
  · have h2 : (k : ℕ) = v := congrArg (Fin.val (n := L + 1)) h
    omega
  · exact (h1.1 (by rw [Fin.succ_injective _ (h.trans he.symm)])).elim

end Neutral

section Unique

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hdet : ∀ g, (D g).det = 1)
  (hD : (mulVecRepresentation D).IsIrreducible)
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1) (hy : y₁ < y₂) (hyL : y₂ ≤ L)

include hl hr hU hdet hD hb hO hy hyL

section Cross

variable {ψ φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
  (hψ : ∀ v h, chainRotation b L v h ψ = ψ) (hφ : ∀ v h, chainRotation b L v h φ = φ)
  (α ρ α' ρ' : Fin L → d A) (i j i' j' : n)
include hψ hφ

omit hyL in
private theorem cross_left {e : Fin L} (he : (e : ℕ) = y₁) :
    ψ (𝐜 α ρ i j) * φ (𝐜 α' ρ' i' j') =
      ψ (𝐜 (Function.update α e (α' e)) ρ i' j) *
        φ (𝐜 (Function.update α' e (α e)) ρ' i j') := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  have : Nonempty n := ⟨i⟩
  have he' : y₁ ≤ e ∧ (e : ℕ) < y₂ := by omega
  have h1 := legs_cross (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D)
    (v := e.castSucc) hl hr hM (hψ _) (hφ _) hb (Finset.mem_univ (.inr e.castSucc))
    (Finset.mem_univ (.inl e)) Sum.inr_ne_inl (quarkRep_mem_unitaryGroup hU (f e.castSucc))
    (R.unitary A) (isIrreducible_quarkRep hU hD _) (R.irreducible A)
    (isLeg_matter hl hr hM (isMatterClass_quarkState hU hdet _) o)
    (isLeg_out hl hr hM hb rfl (ne_of_castSucc rfl) (ρ e) ∅)
    (isLeg_matter hl hr hM (isMatterClass_quarkState hU hdet _) o)
    (isLeg_out hl hr hM hb rfl (ne_of_castSucc rfl) (ρ' e) ∅)
    (isNeutralAt_left (y₂ := y₂) (f := f) hdet hO α ρ i j he he)
    (isNeutralAt_left (y₂ := y₂) (f := f) hdet hO α' ρ' i' j' he he)
    i i' (α e) (α' e)
  simpa only [update_out _ _ _ _ he', update_left _ _ _ _ (v := e.castSucc) he,
    Function.update_eq_self] using h1

omit hD hy hyL in
private theorem cross_mid {v : Fin (L + 1)} (hv : y₁ < v) (hv' : (v : ℕ) < y₂) {e e' : Fin L}
    (he : e.succ = v) (he' : e'.castSucc = v) :
    ψ (𝐜 α ρ i j) * φ (𝐜 α' ρ' i' j') =
      ψ (𝐜 (Function.update α e' (α' e')) (Function.update ρ e (ρ' e)) i j) *
        φ (𝐜 (Function.update α' e' (α e')) (Function.update ρ' e (ρ e)) i' j') := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  have h2 : (e : ℕ) + 1 = v := congrArg (Fin.val (n := L + 1)) he
  have h3 : (e' : ℕ) = v := congrArg (Fin.val (n := L + 1)) he'
  have h4 : y₁ ≤ e ∧ (e : ℕ) < y₂ := by omega
  have h5 : y₁ ≤ e' ∧ (e' : ℕ) < y₂ := by omega
  have h6 : e ≠ e' := fun h ↦ by rw [h] at h2; omega
  have h1 := legs_cross (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D)
    (v := v) hl hr hM (hψ _) (hφ _) hb (Finset.mem_univ (.inl e))
    (Finset.mem_univ (.inl e')) (fun h ↦ h6 (Sum.inl_injective h))
    (conjRep_mem_unitaryGroup (R.unitary A)) (R.unitary A)
    (isIrreducible_conjRep (R.unitary A) (R.irreducible A)) (R.irreducible A)
    (isLeg_in hl hr hM hb he (ne_of_succ he) (α e) ∅)
    (isLeg_out hl hr hM hb he' (ne_of_castSucc he') (ρ e') ∅)
    (isLeg_in hl hr hM hb he (ne_of_succ he) (α' e) ∅)
    (isLeg_out hl hr hM hb he' (ne_of_castSucc he') (ρ' e') ∅)
    (isNeutralAt_mid (f := f) hdet hO α ρ i j hv hv' he he')
    (isNeutralAt_mid (f := f) hdet hO α' ρ' i' j' hv hv' he he') (ρ e) (ρ' e) (α e') (α' e')
  have h7 : ∀ (α ρ : Fin L → d A) (i j : n) (a c : d A),
      Function.update (Function.update (𝐜 α ρ i j) (.inl e') (⟨A, c, ρ e'⟩, ∅)) (.inl e)
        (⟨A, α e, a⟩, ∅) = 𝐜 (Function.update α e' c) (Function.update ρ e a) i j :=
    fun α ρ i j a c ↦ by
      rw [update_out _ _ _ _ h5]
      have h8 := update_in (o := o) (f := f) (Function.update α e' c) ρ i j h4 a
      rwa [Function.update_of_ne h6] at h8
  simpa only [h7, Function.update_eq_self] using h1

omit hyL in
private theorem cross_right {v : Fin (L + 1)} (hv : (v : ℕ) = y₂) {e : Fin L} (he : e.succ = v) :
    ψ (𝐜 α ρ i j) * φ (𝐜 α' ρ' i' j') =
      ψ (𝐜 α (Function.update ρ e (ρ' e)) i j') *
        φ (𝐜 α' (Function.update ρ' e (ρ e)) i' j) := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  have : Nonempty n := ⟨i⟩
  have h2 : (e : ℕ) + 1 = v := congrArg (Fin.val (n := L + 1)) he
  have h4 : y₁ ≤ e ∧ (e : ℕ) < y₂ := by omega
  have h1 := legs_cross (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D)
    (v := v) hl hr hM (hψ _) (hφ _) hb (Finset.mem_univ (.inl e))
    (Finset.mem_univ (.inr v)) Sum.inl_ne_inr
    (conjRep_mem_unitaryGroup (R.unitary A)) (quarkRep_mem_unitaryGroup hU (f v))
    (isIrreducible_conjRep (R.unitary A) (R.irreducible A)) (isIrreducible_quarkRep hU hD _)
    (isLeg_in hl hr hM hb he (ne_of_succ he) (α e) ∅)
    (isLeg_matter hl hr hM (isMatterClass_quarkState hU hdet _) o)
    (isLeg_in hl hr hM hb he (ne_of_succ he) (α' e) ∅)
    (isLeg_matter hl hr hM (isMatterClass_quarkState hU hdet _) o)
    (isNeutralAt_right (y₁ := y₁) (f := f) hdet hO α ρ i j hv he)
    (isNeutralAt_right (y₁ := y₁) (f := f) hdet hO α' ρ' i' j' hv he) (ρ e) (ρ' e) j j'
  simpa only [update_right hy _ _ _ _ hv, update_in _ _ _ _ h4, Function.update_eq_self] using h1

/-- **The exchange of all indices.** -/
theorem meson_cross : ψ (𝐜 α ρ i j) * φ (𝐜 α' ρ' i' j') =
    ψ (𝐜 α' ρ' i' j') * φ (𝐜 α ρ i j) := by
  -- the exchange of the indices at the vertices before `k`
  let mix : ℕ → (Fin L → d A) → (Fin L → d A) → (Fin L → d A) → (Fin L → d A) → n → n → n → n →
      (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n) := fun k α ρ α' ρ' i j i' j' ↦
    𝐜 (fun e ↦ if (e : ℕ) < k then α' e else α e) (fun e ↦ if (e : ℕ) + 1 < k then ρ' e else ρ e)
      (if y₁ < k then i' else i) (if y₂ < k then j' else j)
  have key : ∀ k, y₁ ≤ k → k ≤ y₂ + 1 →
      ψ (mix k α ρ α' ρ' i j i' j') * φ (mix k α' ρ' α ρ i' j' i j) =
        ψ (𝐜 α ρ i j) * φ (𝐜 α' ρ' i' j') := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      have h1 : ∀ (α ρ α' ρ' : Fin L → d A) (i j i' j' : n),
          mix y₁ α ρ α' ρ' i j i' j' = 𝐜 α ρ i j := fun α ρ α' ρ' i j i' j' ↦
        mesonConfig_congr (fun e h _ ↦ ite_eq_right (by omega))
          (fun e h _ ↦ ite_eq_right (by omega)) (ite_eq_right (by omega))
          (ite_eq_right (by omega))
      rw [h1, h1]
    | succ k hk ih =>
      intro hk'
      rw [← ih (by omega)]
      symm
      rcases Nat.eq_or_lt_of_le hk with h | h
      · -- the first vertex
        have h1 := cross_left hl hr hU hdet hD hb hO hy hψ hφ (o := o) (f := f)
          (fun e ↦ if (e : ℕ) < k then α' e else α e)
          (fun e ↦ if (e : ℕ) + 1 < k then ρ' e else ρ e)
          (fun e ↦ if (e : ℕ) < k then α e else α' e)
          (fun e ↦ if (e : ℕ) + 1 < k then ρ e else ρ' e)
          (if y₁ < k then i' else i) (if y₂ < k then j' else j)
          (if y₁ < k then i else i') (if y₂ < k then j else j') (e := ⟨y₁, by omega⟩) rfl
        refine h1.trans (congrArg₂ (fun z w ↦ ψ z * φ w) ?_ ?_)
        all_goals
          refine mesonConfig_congr (fun e h3 _ ↦ ?_) (fun e h3 _ ↦ ?_) ?_ ?_
          · by_cases h4 : e = ⟨y₁, by omega⟩
            · rw [h4, Function.update_self, ite_eq_right (by simp only; omega),
                ite_eq_left (by simp only; omega)]
            · have h5 : (e : ℕ) ≠ y₁ := fun h5 ↦ h4 (Fin.ext h5)
              rw [Function.update_of_ne h4, ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rcases Nat.lt_or_ge k y₂ with h' | h'
      · -- an inner vertex
        have h1 := cross_mid hl hr hU hdet hb hO hψ hφ (o := o) (f := f)
          (fun e ↦ if (e : ℕ) < k then α' e else α e)
          (fun e ↦ if (e : ℕ) + 1 < k then ρ' e else ρ e)
          (fun e ↦ if (e : ℕ) < k then α e else α' e)
          (fun e ↦ if (e : ℕ) + 1 < k then ρ e else ρ' e)
          (if y₁ < k then i' else i) (if y₂ < k then j' else j)
          (if y₁ < k then i else i') (if y₂ < k then j else j') (v := ⟨k, by omega⟩) h h'
          (e := ⟨k - 1, by omega⟩) (e' := ⟨k, by omega⟩)
          (Fin.ext (by simp only [Fin.val_succ]; omega)) rfl
        refine h1.trans (congrArg₂ (fun z w ↦ ψ z * φ w) ?_ ?_)
        all_goals
          refine mesonConfig_congr (fun e h3 _ ↦ ?_) (fun e h3 _ ↦ ?_) ?_ ?_
          · by_cases h4 : e = ⟨k, by omega⟩
            · rw [h4, Function.update_self, ite_eq_right (by simp only; omega),
                ite_eq_left (by simp only; omega)]
            · have h5 : (e : ℕ) ≠ k := fun h5 ↦ h4 (Fin.ext h5)
              rw [Function.update_of_ne h4]
              exact if_congr (by omega) rfl rfl
          · by_cases h4 : e = ⟨k - 1, by omega⟩
            · rw [h4, Function.update_self, ite_eq_right (by simp only; omega),
                ite_eq_left (by simp only; omega)]
            · have h5 : (e : ℕ) ≠ k - 1 := fun h5 ↦ h4 (Fin.ext h5)
              rw [Function.update_of_ne h4]
              exact if_congr (by omega) rfl rfl
          · exact if_congr (by omega) rfl rfl
          · exact if_congr (by omega) rfl rfl
      · -- the last vertex
        have h1 := cross_right hl hr hU hdet hD hb hO hy hψ hφ (o := o) (f := f)
          (fun e ↦ if (e : ℕ) < k then α' e else α e)
          (fun e ↦ if (e : ℕ) + 1 < k then ρ' e else ρ e)
          (fun e ↦ if (e : ℕ) < k then α e else α' e)
          (fun e ↦ if (e : ℕ) + 1 < k then ρ e else ρ' e)
          (if y₁ < k then i' else i) (if y₂ < k then j' else j)
          (if y₁ < k then i else i') (if y₂ < k then j else j') (v := ⟨y₂, by omega⟩) rfl
          (e := ⟨y₂ - 1, by omega⟩) (Fin.ext (by simp only [Fin.val_succ]; omega))
        refine h1.trans (congrArg₂ (fun z w ↦ ψ z * φ w) ?_ ?_)
        all_goals
          refine mesonConfig_congr (fun e h3 _ ↦ ?_) (fun e h3 _ ↦ ?_) ?_ ?_
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          · by_cases h4 : e = ⟨y₂ - 1, by omega⟩
            · rw [h4, Function.update_self, ite_eq_right (by simp only; omega),
                ite_eq_left (by simp only; omega)]
            · have h5 : (e : ℕ) ≠ y₂ - 1 := fun h5 ↦ h4 (Fin.ext h5)
              rw [Function.update_of_ne h4]
              exact if_congr (by omega) rfl rfl
          · exact if_congr (by omega) rfl rfl
          · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have h1 : ∀ (α ρ α' ρ' : Fin L → d A) (i j i' j' : n),
      mix (y₂ + 1) α ρ α' ρ' i j i' j' = 𝐜 α' ρ' i' j' := fun α ρ α' ρ' i j i' j' ↦
    mesonConfig_congr (fun e h _ ↦ ite_eq_left (by omega))
      (fun e h _ ↦ ite_eq_left (by omega)) (ite_eq_left (by omega))
      (ite_eq_left (by omega))
  rw [← key (y₂ + 1) (by omega) le_rfl, h1, h1]

end Cross

/-- **The gauge-invariant meson is unique** up to a factor. -/
theorem meson_unique {ψ φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
    (hψ : ∀ v h, chainRotation b L v h ψ = ψ) (hφ : ∀ v h, chainRotation b L v h φ = φ)
    (hψx : ∀ x, ψ x ≠ 0 → IsMesonOn o A y₁ y₂ f Finset.univ x)
    (hφx : ∀ x, φ x ≠ 0 → IsMesonOn o A y₁ y₂ f Finset.univ x) (hφ0 : φ ≠ 0) :
    ∃ c : ℂ, ψ = c • φ := by
  obtain ⟨z, hz⟩ : ∃ z, φ z ≠ 0 := by
    by_contra! h
    exact hφ0 (lp.ext (funext h))
  obtain ⟨α', ρ', i', j', hz'⟩ := exists_mesonConfig hO hy hyL (hφx z hz)
  refine ⟨ψ z / φ z, lp.ext (funext fun x ↦ ?_)⟩
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hx : IsMesonOn o A y₁ y₂ f Finset.univ x
  · obtain ⟨α, ρ, i, j, hx'⟩ := exists_mesonConfig hO hy hyL hx
    have h1 := meson_cross hl hr hU hdet hD hb hO hy hyL hψ hφ (o := o) (f := f)
      α ρ α' ρ' i j i' j'
    rw [← hx', ← hz'] at h1
    field_simp
    linear_combination h1
  · rw [not_ne_iff.1 fun h ↦ hx (hψx x h), not_ne_iff.1 fun h ↦ hx (hφx x h), mul_zero]

end Unique

/-! ### Existence -/

section Exists

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem isMesonOn_mesonConfig (α ρ : Fin L → d A) (i j : n) :
    IsMesonOn o A y₁ y₂ f Finset.univ (𝐜 α ρ i j) where
  link e _ := by
    change (if _ then _ else _ : (Σ J, d J × d J) × Finset n).1.1 = _
    rw [refLabel]
    split_ifs <;> rfl
  idle e _ := by
    change (if _ then _ else _ : (Σ J, d J × d J) × Finset n).2 = _
    split_ifs <;> rfl
  site v _ := rfl
  matter v _ := by
    have h1 : ∀ i : n, quarkDefect f v (quarkState (f v) i) = 1 := fun i ↦ by
      rw [quarkDefect, quarkState]
      split_ifs with h
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩)]
        push_cast
        ring
      · simp
    change quarkDefect f v (if _ then _ else if _ then _ else _) = _
    by_cases h2 : (v : ℕ) = y₁
    · rw [ite_eq_left h2, ite_eq_left (.inl h2), h1]
    · by_cases h3 : (v : ℕ) = y₂
      · rw [ite_eq_right h2, ite_eq_left h3, ite_eq_left (.inr h3), h1]
      · rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right (by tauto), quarkDefect_quarkVacuum]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The colours can be read off from the configuration. -/
theorem mesonConfig_injective (hy : y₁ < y₂) (hyL : y₂ ≤ L) {α ρ α' ρ' : Fin L → d A}
    {i j i' j' : n} (h : 𝐜 α ρ i j = 𝐜 α' ρ' i' j') :
    (∀ e : Fin L, y₁ ≤ e → (e : ℕ) < y₂ → α e = α' e ∧ ρ e = ρ' e) ∧ i = i' ∧ j = j' := by
  refine ⟨fun e h1 h2 ↦ ?_, ?_, ?_⟩
  · have h3 := congrFun h (.inl e)
    rw [mesonConfig_link _ _ _ _ ⟨h1, h2⟩, mesonConfig_link _ _ _ _ ⟨h1, h2⟩] at h3
    exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Prod.mk.inj h3).1).2)
  · have h3 := congrArg Prod.snd (congrFun h (.inr ⟨y₁, by omega⟩))
    change (if _ then _ else _) = if _ then _ else _ at h3
    rw [ite_eq_left rfl, ite_eq_left rfl] at h3
    exact quarkState_injective _ h3
  · have h3 := congrArg Prod.snd (congrFun h (.inr ⟨y₂, by omega⟩))
    change (if _ then _ else if _ then _ else _) = if _ then _ else if _ then _ else _ at h3
    rw [ite_eq_right hy.ne', ite_eq_left rfl, ite_eq_right hy.ne', ite_eq_left rfl] at h3
    exact quarkState_injective _ h3

omit [LinearOrder n] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The labels of a meson are those of a sector. -/
theorem IsMesonOn.of_sameSector {X : Finset (Fin L ⊕ Fin (L + 1))}
    {x y : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n}
    (h : SameSector (quarkDefect f) x y) (hy : IsMesonOn o A y₁ y₂ f X y) :
    IsMesonOn o A y₁ y₂ f X x where
  link e he := (h.link e).trans (hy.link e he)
  idle e he := (h.idle e).trans (hy.idle e he)
  site v hv := (h.site v).trans (hy.site v hv)
  matter v hv := (h.matter v).trans (hy.matter v hv)

open Classical in
/-- The product of the intertwiners at the vertices. -/
private def mesonWeight (F₁ : Matrix n (d A) ℂ) (F₂ : Matrix (d A) n ℂ) (e₁ e₂ : Fin L)
    (y₁ y₂ : ℕ) (α ρ : Fin L → d A) (i j : n) : ℂ :=
  if ∀ e e' : Fin L, y₁ ≤ e → (e' : ℕ) < y₂ → (e : ℕ) + 1 = e' → ρ e = α e' then
    F₁ i (α e₁) * F₂ (ρ e₂) j else 0

/-- A finitely supported vector with given values. -/
private theorem exists_vector_of_finset {Z : Type*} (S : Finset Z) (w : Z → ℂ)
    (hw : ∀ z ∉ S, w z = 0) : ∃ Ω : ℓ²(Z, ℂ), ∀ z, Ω z = w z := by
  classical
  refine ⟨∑ z ∈ S, w z • ketL2 z, fun z ↦ ?_⟩
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hz : z ∈ S
  · rw [Finset.sum_eq_single_of_mem z hz fun z' _ hne ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply, ite_eq_right hne.symm, smul_zero],
      lp.coeFn_smul, Pi.smul_apply, ketL2_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  · rw [hw z hz]
    refine Finset.sum_eq_zero fun z' hz' ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply, ite_eq_right fun h ↦ hz (by rwa [h]),
      smul_zero]

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hdet : ∀ g, (D g).det = 1)
  (hD : (mulVecRepresentation D).IsIrreducible)
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1) (hy : y₁ < y₂) (hyL : y₂ ≤ L)
  (hA₁ : ∀ v : Fin (L + 1), (v : ℕ) = y₁ →
    Nonempty ((mulVecRepresentation (conjRep (quarkRep D (f v)))).Equiv
      (mulVecRepresentation (R.rep A))))
  (hA₂ : ∀ v : Fin (L + 1), (v : ℕ) = y₂ →
    Nonempty ((mulVecRepresentation (R.rep A)).Equiv (mulVecRepresentation (quarkRep D (f v)))))
include hl hr hU hdet hD hb hO hy hyL hA₁ hA₂

/-- **The bare meson exists**: a gauge-invariant unit vector with the labels of a meson. -/
theorem exists_mesonVector [Nonempty n] :
    ∃ Ω : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n), ‖Ω‖ = 1 ∧
      (∀ v h, chainRotation b L v h Ω = Ω) ∧
      ∀ x, Ω x ≠ 0 → IsMesonOn o A y₁ y₂ f Finset.univ x := by
  classical
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  have : Nonempty (d A) := nonempty_of_isIrreducible _ (R.irreducible A)
  let v₁ : Fin (L + 1) := ⟨y₁, by omega⟩
  let v₂ : Fin (L + 1) := ⟨y₂, by omega⟩
  let e₁ : Fin L := ⟨y₁, by omega⟩
  let e₂ : Fin L := ⟨y₂ - 1, by omega⟩
  have hBu := fun v : Fin (L + 1) ↦ quarkRep_mem_unitaryGroup hU (f v)
  have hBi := fun v : Fin (L + 1) ↦ isIrreducible_quarkRep hU hD (f v)
  -- the intertwiners at the ends
  obtain ⟨F₁, hF₁0, hF₁⟩ : ∃ F : Matrix n (d A) ℂ, F ≠ 0 ∧
      ∀ g, quarkRep D (f v₁) g * F = F * conjRep (R.rep A) g := by
    obtain ⟨χ⟩ := nonempty_equiv_conjRep (conjRep_mem_unitaryGroup (hBu v₁)) (R.unitary A)
      (isIrreducible_conjRep (hBu v₁) (hBi v₁)) (R.irreducible A) (hA₁ v₁ rfl)
    rw [conjRep_conjRep] at χ
    exact exists_mul_eq_of_equiv ⟨χ.symm⟩
  obtain ⟨F₂, hF₂0, hF₂⟩ : ∃ F : Matrix (d A) n ℂ, F ≠ 0 ∧
      ∀ g, conjRep (R.rep A) g * F = F * conjRep (quarkRep D (f v₂)) g := by
    obtain ⟨χ⟩ := nonempty_equiv_conjRep (R.unitary A) (hBu v₂) (R.irreducible A) (hBi v₂)
      (hA₂ v₂ rfl)
    exact exists_mul_eq_of_equiv ⟨χ.symm⟩
  let w := mesonWeight F₁ F₂ e₁ e₂ y₁ y₂
  -- the vector
  let S : Finset (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n) :=
    Finset.univ.image fun c : (Fin L → d A) × (Fin L → d A) × n × n ↦ 𝐜 c.1 c.2.1 c.2.2.1 c.2.2.2
  have hS : ∀ {z}, z ∈ S ↔ ∃ α ρ i j, z = 𝐜 α ρ i j := fun {z} ↦ by
    refine Finset.mem_image.trans ⟨?_, ?_⟩
    · rintro ⟨c, -, rfl⟩
      exact ⟨_, _, _, _, rfl⟩
    · rintro ⟨α, ρ, i, j, rfl⟩
      exact ⟨(α, ρ, i, j), Finset.mem_univ _, rfl⟩
  let ω : (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n) → ℂ := fun z ↦
    if h : ∃ α ρ i j, z = 𝐜 α ρ i j then
      w h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
        h.choose_spec.choose_spec.choose_spec.choose else 0
  have hwc : ∀ (α ρ α' ρ' : Fin L → d A) (i j i' j' : n), 𝐜 α ρ i j = 𝐜 α' ρ' i' j' →
      w α ρ i j = w α' ρ' i' j' := fun α ρ α' ρ' i j i' j' h ↦ by
    obtain ⟨h1, rfl, rfl⟩ := mesonConfig_injective hy hyL h
    refine if_congr (forall₂_congr fun e e' ↦ forall₃_congr fun h4 h5 h6 ↦ ?_) ?_ rfl
    · rw [(h1 e h4 (by omega)).2, (h1 e' (by omega) h5).1]
    · rw [(h1 e₁ le_rfl hy).1, (h1 e₂ (by simp only [e₂]; omega) (by simp only [e₂]; omega)).2]
  obtain ⟨Ω, hΩ⟩ := exists_vector_of_finset S ω fun z hz ↦ dite_eq_right fun h ↦ hz (hS.2 h)
  have hΩc : ∀ α ρ i j, Ω (𝐜 α ρ i j) = w α ρ i j := fun α ρ i j ↦ by
    have h : ∃ α' ρ' i' j', 𝐜 α ρ i j = 𝐜 α' ρ' i' j' := ⟨_, _, _, _, rfl⟩
    rw [hΩ]
    exact (dite_eq_left h).trans
      (hwc _ _ _ _ _ _ _ _ h.choose_spec.choose_spec.choose_spec.choose_spec).symm
  have hΩm : ∀ z, Ω z ≠ 0 → IsMesonOn o A y₁ y₂ f Finset.univ z := fun z hz ↦ by
    by_cases h : ∃ α ρ i j, z = 𝐜 α ρ i j
    · obtain ⟨α, ρ, i, j, rfl⟩ := h
      exact isMesonOn_mesonConfig α ρ i j
    · exact (hz ((hΩ z).trans (dite_eq_right h))).elim
  have hfix : ∀ v h, chainRotation b L v h Ω = Ω := fun v h ↦ lp.ext (funext fun z ↦ ?_)
  · have hΩ0 : Ω ≠ 0 := by
      obtain ⟨i, a, hia⟩ : ∃ i a, F₁ i a ≠ 0 := by
        by_contra! h
        exact hF₁0 (Matrix.ext h)
      obtain ⟨c, j, hcj⟩ : ∃ c j, F₂ c j ≠ 0 := by
        by_contra! h
        exact hF₂0 (Matrix.ext h)
      intro h
      have h1 := hΩc (fun e ↦ if (e : ℕ) = y₁ then a else c) (fun _ ↦ c) i j
      rw [h] at h1
      have h2 : w (fun e ↦ if (e : ℕ) = y₁ then a else c) (fun _ ↦ c) i j = F₁ i a * F₂ c j := by
        refine (ite_eq_left fun e e' h3 h4 h5 ↦ ?_).trans ?_
        · exact (ite_eq_right (by omega)).symm
        · simp [e₁]
      exact mul_ne_zero hia hcj (h2.symm.trans h1.symm)
    have h0 : ‖Ω‖ ≠ 0 := norm_ne_zero_iff.2 hΩ0
    refine ⟨((‖Ω‖⁻¹ : ℝ) : ℂ) • Ω, ?_, fun v h ↦ by rw [map_smul, hfix], fun x hx ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hx
      exact hΩm x (right_ne_zero_of_mul hx)
  -- the invariance
  by_cases hz : ∃ α ρ i j, z = 𝐜 α ρ i j
  swap
  · have h1 : Ω z = 0 := (hΩ z).trans (dite_eq_right hz)
    rw [h1]
    by_contra h2
    obtain ⟨y, hy1, hy2⟩ := exists_ne_zero_of_apply_ne_zero h2
    have h3 := sameSector_of_partialL2_ne_zero (δ := quarkDefect f) (Λ := chain L)
      (matter := fun _ ↦ FermionFock.matter D) hl hr hM hb
      (fun v g ν ν' h ↦ quarkDefect_eq_of_charge f v g ν ν' h) _ hy2
    exact hz (exists_mesonConfig hO hy hyL ((hΩm y hy1).of_sameSector h3))
  obtain ⟨α, ρ, i, j, rfl⟩ := hz
  by_cases h1 : (v : ℕ) = y₁
  · -- the first vertex
    obtain rfl : v = v₁ := Fin.ext h1
    have he : y₁ ≤ e₁ ∧ (e₁ : ℕ) < y₂ := ⟨le_rfl, hy⟩
    have h2 := partialL2_apply_eq_of_legs (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D)
      (v := v₁) (x := 𝐜 α ρ i j) (ψ := Ω) hl hr hM hb (Finset.mem_univ (.inr v₁))
      (Finset.mem_univ (.inl e₁)) Sum.inr_ne_inl (hBu v₁) (R.unitary A)
      (isLeg_matter hl hr hM (isMatterClass_quarkState hU hdet _) o)
      (isLeg_out (Λ := chain L) (v := v₁) (f := e₁) hl hr hM hb rfl
        (ne_of_castSucc (v := v₁) (e := e₁) rfl) (ρ e₁) ∅)
      (isNeutralAt_left hdet hO α ρ i j rfl rfl) hF₁
      (k := if ∀ e e' : Fin L, y₁ ≤ e → (e' : ℕ) < y₂ → (e : ℕ) + 1 = e' → ρ e = α e' then
        F₂ (ρ e₂) j else 0) (fun a c ↦ by
          rw [update_out _ _ _ _ he, update_left _ _ _ _ (v := v₁) rfl, hΩc]
          have h3 : (∀ e e' : Fin L, y₁ ≤ e → (e' : ℕ) < y₂ → (e : ℕ) + 1 = e' →
              ρ e = Function.update α e₁ c e') ↔ ∀ e e' : Fin L, y₁ ≤ e → (e' : ℕ) < y₂ →
                (e : ℕ) + 1 = e' → ρ e = α e' :=
            forall₂_congr fun e e' ↦ forall₃_congr fun h4 h5 h6 ↦ by
              rw [Function.update_of_ne fun h7 ↦ by
                have h8 : (e' : ℕ) = y₁ := by rw [h7]
                omega]
          refine (if_congr h3 rfl rfl).trans ?_
          rw [Function.update_self]
          split_ifs <;> ring) h i (α e₁)
    rw [update_out _ _ _ _ he, update_left _ _ _ _ (v := v₁) rfl, Function.update_eq_self] at h2
    exact h2
  by_cases h1' : (v : ℕ) = y₂
  · -- the last vertex
    obtain rfl : v = v₂ := Fin.ext h1'
    have he : y₁ ≤ e₂ ∧ (e₂ : ℕ) < y₂ := by simp only [e₂]; omega
    have he' : e₂.succ = v₂ := Fin.ext (by simp only [Fin.val_succ, e₂, v₂]; omega)
    have h2 := partialL2_apply_eq_of_legs (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D)
      (v := v₂) (x := 𝐜 α ρ i j) (ψ := Ω) hl hr hM hb (Finset.mem_univ (.inl e₂))
      (Finset.mem_univ (.inr v₂)) Sum.inl_ne_inr (conjRep_mem_unitaryGroup (R.unitary A)) (hBu v₂)
      (isLeg_in hl hr hM hb he' (ne_of_succ he') (α e₂) ∅)
      (isLeg_matter hl hr hM (isMatterClass_quarkState hU hdet _) o)
      (isNeutralAt_right hdet hO α ρ i j rfl he') hF₂
      (k := if ∀ e e' : Fin L, y₁ ≤ e → (e' : ℕ) < y₂ → (e : ℕ) + 1 = e' → ρ e = α e' then
        F₁ i (α e₁) else 0) (fun a c ↦ by
          rw [update_right hy _ _ _ _ (v := v₂) rfl, update_in _ _ _ _ he, hΩc]
          have h3 : (∀ e e' : Fin L, y₁ ≤ e → (e' : ℕ) < y₂ → (e : ℕ) + 1 = e' →
              Function.update ρ e₂ a e = α e') ↔ ∀ e e' : Fin L, y₁ ≤ e → (e' : ℕ) < y₂ →
                (e : ℕ) + 1 = e' → ρ e = α e' :=
            forall₂_congr fun e e' ↦ forall₃_congr fun h4 h5 h6 ↦ by
              rw [Function.update_of_ne fun h7 ↦ by
                have h8 : (e : ℕ) = y₂ - 1 := by rw [h7]
                omega]
          refine (if_congr h3 rfl rfl).trans ?_
          rw [Function.update_self]
          split_ifs <;> ring) h (ρ e₂) j
    simpa only [update_right hy _ _ _ _ (v := v₂) rfl, update_in _ _ _ _ he,
      Function.update_eq_self] using h2
  by_cases h3 : y₁ < v ∧ (v : ℕ) < y₂
  · -- a vertex between the ends
    obtain ⟨h3, h4⟩ := h3
    let e : Fin L := ⟨v - 1, by omega⟩
    let e' : Fin L := ⟨v, by omega⟩
    have he : e.succ = v := Fin.ext (by simp only [Fin.val_succ, e]; omega)
    have he' : e'.castSucc = v := rfl
    have h5 : y₁ ≤ e ∧ (e : ℕ) < y₂ := by simp only [e]; omega
    have h6 : y₁ ≤ e' ∧ (e' : ℕ) < y₂ := by simp only [e']; omega
    have h7 : e ≠ e' := fun h ↦ by
      have h8 : (v : ℕ) - 1 = v := congrArg Fin.val h
      omega
    have hupd : ∀ a c : d A,
        Function.update (Function.update (𝐜 α ρ i j) (.inl e') (⟨A, c, ρ e'⟩, ∅)) (.inl e)
          (⟨A, α e, a⟩, ∅) = 𝐜 (Function.update α e' c) (Function.update ρ e a) i j :=
      fun a c ↦ by
        rw [update_out _ _ _ _ h6]
        have h8 := update_in (o := o) (f := f) (Function.update α e' c) ρ i j h5 a
        rwa [Function.update_of_ne h7] at h8
    have h2 := partialL2_apply_eq_of_legs (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D)
      (v := v) (x := 𝐜 α ρ i j) (ψ := Ω) hl hr hM hb (Finset.mem_univ (.inl e))
      (Finset.mem_univ (.inl e')) (fun h ↦ h7 (Sum.inl_injective h))
      (conjRep_mem_unitaryGroup (R.unitary A)) (R.unitary A)
      (isLeg_in hl hr hM hb he (ne_of_succ he) (α e) ∅)
      (isLeg_out hl hr hM hb he' (ne_of_castSucc he') (ρ e') ∅)
      (isNeutralAt_mid hdet hO α ρ i j h3 h4 he he') (F := 1)
      (fun g ↦ by rw [Matrix.mul_one, Matrix.one_mul])
      (k := if ∀ k k' : Fin L, k ≠ e → y₁ ≤ k → (k' : ℕ) < y₂ → (k : ℕ) + 1 = k' → ρ k = α k' then
        F₁ i (α e₁) * F₂ (ρ e₂) j else 0) (fun a c ↦ by
          rw [hupd, hΩc]
          have h8 : (∀ k k' : Fin L, y₁ ≤ k → (k' : ℕ) < y₂ → (k : ℕ) + 1 = k' →
              Function.update ρ e a k = Function.update α e' c k') ↔ a = c ∧
                ∀ k k' : Fin L, k ≠ e → y₁ ≤ k → (k' : ℕ) < y₂ → (k : ℕ) + 1 = k' →
                  ρ k = α k' := by
            have h9 : ∀ k k' : Fin L, k ≠ e → (k : ℕ) + 1 = k' → k' ≠ e' := fun k k' h h' h'' ↦
              h (Fin.ext (by
                have h9 : (k' : ℕ) = v := congrArg Fin.val h''
                simp only [e]; omega))
            constructor
            · intro h
              refine ⟨?_, fun k k' h1 h2 h3 h4 ↦ ?_⟩
              · have h10 := h e e' h5.1 h6.2 (by simp only [e, e']; omega)
                rwa [Function.update_self, Function.update_self] at h10
              · have h10 := h k k' h2 h3 h4
                rwa [Function.update_of_ne h1, Function.update_of_ne (h9 k k' h1 h4)] at h10
            · rintro ⟨rfl, h⟩ k k' h2 h3 h4
              by_cases h1 : k = e
              · have h10 : k' = e' := Fin.ext (by
                  rw [h1] at h4
                  simp only [e] at h4
                  simp only [e']; omega)
                rw [h1, h10, Function.update_self, Function.update_self]
              · rw [Function.update_of_ne h1, Function.update_of_ne (h9 k k' h1 h4)]
                exact h k k' h1 h2 h3 h4
          have h10 : e₁ ≠ e' := fun h ↦ by
            have h11 : y₁ = v := congrArg Fin.val h
            omega
          have h12 : e₂ ≠ e := fun h ↦ by
            have h13 : y₂ - 1 = v - 1 := congrArg Fin.val h
            omega
          refine (if_congr h8 rfl rfl).trans ?_
          rw [Function.update_of_ne h10, Function.update_of_ne h12, ite_and, Matrix.one_apply]
          split_ifs <;> ring) h (ρ e) (α e')
    simpa only [hupd, Function.update_eq_self] using h2
  · -- a vertex outside
    refine partialL2_apply_eq_of_neutral hl hr hM Ω hb (isNeutralAt_mesonConfig hdet hO α ρ i j
      (fun e _ h ↦ ?_) fun _ ↦ ⟨h1, h1'⟩) h
    rcases h with h | h
    · have h2 : (e : ℕ) = v := congrArg (Fin.val (n := L + 1)) h
      omega
    · have h2 : (e : ℕ) + 1 = v := congrArg (Fin.val (n := L + 1)) h
      omega

end Exists


end MatterSites

end YangMills

end LGT

end
