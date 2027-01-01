/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionNetworkSites
import LGTLean.Models.YangMills.RepresentationLabels

/-!
# The labels of the electric flux that a term of the Hamiltonian reaches

Let `u` be labels of the states of a link such that a link variable or its inverse reaches at most
`M` labels from a given one (`LGT.YangMills.IsFluxLabel`). A hopping term or a plaquette, a product
of at most four link variables, reaches at every link at most `(M + 1)⁴` labels
(`LGT.YangMills.MatterSites.IsFermionMatter.exists_finset_label`).
-/

open ManyBody Matrix LGT.ProductVacuum LGT.LocalCutoff
open scoped lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {M : ℕ} {u : κ → ℝ}

/-- **The labels within `j` steps**: for every label `r` a function `f` of the states with
`f k = 0` if `u k = r`, which every link variable raises by at most one, and which is at most `j`
for at most `(M + 1)^j` labels. -/
theorem IsFluxLabel.exists_height (hu : IsFluxLabel b ev o c M u) (r : ℝ) (j : ℕ) :
    ∃ (f : κ → ℕ) (S : Finset ℝ), S.card ≤ (M + 1) ^ j ∧ (∀ k, u k = r → f k = 0) ∧
      (∀ k, f k ≤ j → u k ∈ S) ∧ (∀ a a', RaisesBy b f 1 (linkU D a a')) ∧
      ∀ a a', RaisesBy b f 1 (linkUrev D a a') := by
  classical
  choose R hR hRr using hu.reach
  let S : ℕ → Finset ℝ := fun i ↦
    Nat.rec (motive := fun _ ↦ Finset ℝ) {r} (fun _ A ↦ A ∪ A.biUnion R) i
  have hS1 : ∀ i, S (i + 1) = S i ∪ (S i).biUnion R := fun _ ↦ rfl
  have hcard : ∀ i, (S i).card ≤ (M + 1) ^ i := fun i ↦ by
    induction i with
    | zero => exact (Finset.card_singleton r).le
    | succ i ih =>
      rw [hS1]
      calc _ ≤ (S i).card + (S i).card * M := (Finset.card_union_le _ _).trans
            (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ fun s _ ↦ hR s) _)
        _ = (S i).card * (M + 1) := by ring
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih
  have hmono : Monotone S := monotone_nat_of_le_succ fun i ↦ Finset.subset_union_left
  let f : κ → ℕ := fun k ↦
    if h : ∃ i, u k ∈ S i then min (Nat.find h) (j + 1) else j + 1
  have hfle : ∀ k, f k ≤ j + 1 := fun k ↦ by
    simp only [f]
    split_ifs
    exacts [min_le_right _ _, le_rfl]
  have hf : ∀ k i, u k ∈ S i → f k ≤ i := fun k i hk ↦ by
    have h : ∃ i, u k ∈ S i := ⟨i, hk⟩
    simp only [f, dite_eq_left h]
    exact (min_le_left _ _).trans (Nat.find_le hk)
  have hf' : ∀ k, f k ≤ j → u k ∈ S (f k) := fun k hk ↦ by
    by_cases h : ∃ i, u k ∈ S i
    · have h1 : f k = min (Nat.find h) (j + 1) := by simp only [f, dite_eq_left h]
      have h2 : f k = Nat.find h := by omega
      rw [h2]
      exact Nat.find_spec h
    · have h1 : f k = j + 1 := by simp only [f, dite_eq_right h]
      omega
  have hstep : ∀ a a' k l, (b.repr (linkU D a a' (b l)) k ≠ 0 ∨
      b.repr (linkUrev D a a' (b l)) k ≠ 0) → f k ≤ f l + 1 := fun a a' k l hkl ↦ by
    by_cases hl : f l ≤ j
    · refine hf k _ ?_
      rw [hS1]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hf' l hl, hRr _ a a' k l rfl hkl⟩)
    · exact (hfle k).trans (by omega)
  exact ⟨f, S j, hcard j, fun k hk ↦ Nat.le_zero.1 (hf k 0 (hk ▸ Finset.mem_singleton_self r)),
    fun k hk ↦ hmono hk (hf' k hk), fun a a' l k h ↦ hstep a a' k l (Or.inl h),
    fun a a' l k h ↦ hstep a a' k l (Or.inr h)⟩

namespace MatterSites

variable {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

section Height

variable (hf : ∀ a a', RaisesBy b f 1 (linkU D a a'))
  (hf' : ∀ a a', RaisesBy b f 1 (linkUrev D a a')) (s : E ⊕ V)

omit [Fintype V] [Fintype E] in
include hf hf' in
/-- A Wilson line raises the height of one link at most by its length. -/
theorem raisesBy_site_wilsonLine {x y : V} (p : Λ.Path x y) : ∀ i j,
    RaisesBy 𝐁 (fun k ↦ f (k s).1) p.steps.length ((𝐒).wilsonLine p i j) := by
  induction p with
  | nil v =>
    intro i j
    change RaisesBy _ _ 0 ((1 : Matrix n n _) i j)
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq]; exact .one
    · rw [Matrix.one_apply_ne hij]; exact .zero
  | forward e p ih =>
    rw [Lattice.Path.steps, List.length_cons, add_comm]
    exact RaisesBy.matrix_mul (fun i j ↦ (raisesBy_linkAlg e (hf i j) s).mono
      (by split_ifs <;> omega)) ih
  | backward e p ih =>
    rw [Lattice.Path.steps, List.length_cons, add_comm]
    exact RaisesBy.matrix_mul (fun i j ↦ (raisesBy_linkAlg e (hf' i j) s).mono
      (by split_ifs <;> omega)) ih

omit [Fintype V] [Fintype E] in
/-- The strings raise no height. -/
theorem raisesBy_site_jwStringOn (A : Finset V) :
    RaisesBy 𝐁 (fun k ↦ f (k s).1) 0 ((𝐒).jwStringOn τ A) := by
  induction A using Finset.induction_on with
  | empty => rw [jwStringOn_empty]; exact RaisesBy.one
  | insert a A ha ih =>
    rw [Finset.insert_eq, (𝐒).jwStringOn_union τ (Finset.disjoint_singleton_left.mpr ha),
      jwStringOn_singleton]
    exact (raisesBy_matterAlg a _ s).mul ih

omit [Fintype E] in
include hf hf' in
theorem raisesBy_site_fermionHopping [LinearOrder V] {x y : V} (p : Λ.Path x y) :
    RaisesBy 𝐁 (fun k ↦ f (k s).1) p.steps.length ((𝐒).fermionHopping τ p) := by
  simp only [fermionHopping, dotProduct, mulVec]
  refine RaisesBy.sum _ fun i _ ↦ ((((raisesBy_site_jwStringOn s _).mul
    (raisesBy_matterAlg x _ s)).mul (RaisesBy.sum _ fun j _ ↦
      (raisesBy_site_wilsonLine hf hf' s p i j).mul ((raisesBy_site_jwStringOn s _).mul
        (raisesBy_matterAlg y _ s))))).mono (by omega)

end Height

namespace IsFermionMatter

variable (h : IsFermionMatter bm matter τ q) {f₀ : κ → ℕ}
  (hf₀ : IsUnitaryLink b f₀ (linkU D) (linkUrev D)) (r : V ↪ ℕ)

include h hf₀

/-- **A term of the Hamiltonian reaches at most `(M + 1)⁴` labels at every link.** -/
theorem exists_finset_label (hu : IsFluxLabel b ev o c M u)
    (hp : ∀ p, (plaq p).2.steps.length = 4) (w : ℝ) :
    ∃ S : Finset ℝ, S.card ≤ (M + 1) ^ 4 ∧ ∀ (i : P ⊕ E) (x y : E ⊕ V → κ × m) (s : E ⊕ V),
      u (y s).1 = w → fermionCoupling b bm Λ matter τ r plaq β t i (ketL2 y) x ≠ 0 →
        u (x s).1 ∈ S := by
  obtain ⟨f, S, hS, h0, hj, hf, hf'⟩ := hu.exists_height w 4
  refine ⟨S, hS, fun i x y s hy hxy ↦ hj _ ?_⟩
  rw [fermionCoupling, hermitianTerm, extendL2_ketL2_apply (h.isL2Bounded_smul_add hf₀ r _ i)]
    at hxy
  have key : RaisesBy 𝐁 (fun k ↦ f (k s).1) 4 (fermionTerm b bm Λ matter τ r plaq i) ∧
      RaisesBy 𝐁 (fun k ↦ f (k s).1) 4 (fermionTermAdjoint b bm Λ matter τ r plaq i) := by
    let _ := rankOrder r
    rcases i with p | e
    · refine ⟨RaisesBy.sum _ fun i _ ↦ (raisesBy_site_wilsonLine hf hf' s _ i i).mono (hp p).le,
        RaisesBy.sum _ fun i _ ↦ (raisesBy_site_wilsonLine hf hf' s _ i i).mono ?_⟩
      rw [Lattice.Path.steps_reverse, List.length_reverse, List.length_map]
      exact (hp p).le
    · exact ⟨(raisesBy_site_fermionHopping hf hf' s _).mono (by simp [Lattice.Path.steps]),
        (raisesBy_site_fermionHopping hf hf' s _).mono (by simp [Lattice.Path.steps])⟩
  have h1 := ((key.1.smul (Sum.elim β t i)).add (key.2.smul (star (Sum.elim β t i)))) y x hxy
  simpa only [h0 _ hy, zero_add] using h1

end IsFermionMatter

end MatterSites

end YangMills

end LGT

end
