/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ColumnSchurTest
import LGTLean.Net.MinMaxProjection
import LGTLean.Reduction.ClusterGroundState
import LGTLean.Reduction.EnergyDensityProduct

/-!
# The energy of charges for weakly coupled sites with infinitely many labels

Let `E` be a finite set of sites, each with a set `Z` of labels, which may be infinite, and let
`H = d + Σ_i A_i` on the space with the basis `|y, l⟩`, `l : E → Z`. The diagonal part is
`d(y, l) = w(y) + Σ_e φ(l_e)`, where `φ` vanishes at the vacuum label `z₀` and is at least `Δ` at
all other labels. The operators `A_i` act on the at most `k` sites of a set `S_i`, every site is in
at most `n` of these sets, and the sums of the absolute values of the entries in the columns of
`A_i` are at most `v`. The further label `y`, and a charge `σ(l)` that is additive over the
excitations, are conserved (`LGT.IsWeaklyCoupled`).

The expansion around the vacuum (`LGTLean/Reduction/ClusterEquation.lean`) needs finite sets of
labels. A vector `y` of the algebraic direct sum has finitely many labels in its support; let `F` be
this set together with the vacuum. The expansion for `F` gives an eigenvector `Ω` of the compression
of `H` to `F`, which has charge zero, and the bound `E₀ + κ` for the energy of `y` when `y` has
charge `q ≠ 0`, where `E₀` is the eigenvalue of `Ω`. The vector `Ω` is a trial vector for the
energy of `H` among the vectors of charge zero, so that `E₀` is at least the ground state energy of
the sector of charge zero. This gives the main result, `LGT.IsWeaklyCoupled.add_mul_le`:

`⟨y, H y⟩ ≥ (E₀ + κ) ‖y‖²`, `κ = min_{σ(l) = q} (Σ_e φ(l_e) - 2 e n v |l|)`,

with Euler's number `e` and the number `|l|` of excited sites. No constant depends on the number of
sites or on the set of labels.

The statements mention no gauge theory; the file moves to QICLean with
`LGTLean/Reduction/ClusterEquation.lean`.

## Main definitions

* `LGT.IsWeaklyCoupled`.
* `LGT.fiberPart` — the part of a vector with a given value of a label.

## Main results

* `LGT.IsWeaklyCoupled.exists_groundState` — the ground state on a finite set of labels.
* `LGT.IsWeaklyCoupled.add_mul_le` — **the energy of charges**.
* `LGT.IsWeaklyCoupled.mul_le` — the lowest energy has charge zero.
-/

noncomputable section

namespace LGT

open Finset ManyBody FluxTail

variable {Y E Z M 𝒬 ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq Z] [AddCommGroup M]
  [Module ℂ M] [AddCommGroup 𝒬] [Fintype ι]

/-! ### Vectors with coordinates in the range of a map -/

section Range

variable {X L : Type*} [Fintype L] {b : Module.Basis X ℂ M} (j : L ↪ X)

theorem basisInner_eq_sum_of_range {y : M} (hy : ∀ x, b.repr y x ≠ 0 → x ∈ Set.range j) (y' : M) :
    basisInner b y y' = ∑ l, star (b.repr y (j l)) * b.repr y' (j l) := by
  rw [basisInner_eq_sum b (s := univ.map j), sum_map]
  intro x hx
  obtain ⟨l, rfl⟩ := hy x (Finsupp.mem_support_iff.1 hx)
  exact mem_map_of_mem j (mem_univ l)

theorem repr_map_of_range {y : M} (hy : ∀ x, b.repr y x ≠ 0 → x ∈ Set.range j)
    (A : Module.End ℂ M) (x : X) :
    b.repr (A y) x = ∑ l, b.repr (A (b (j l))) x * b.repr y (j l) := by
  have h1 : y = ∑ l, b.repr y (j l) • b (j l) := by
    conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset (s := univ.map j), sum_map]
    · intro x hx
      obtain ⟨l, rfl⟩ := hy x (Finsupp.mem_support_iff.1 hx)
      exact mem_map_of_mem j (mem_univ l)
    · exact fun x _ ↦ zero_smul _ _
  conv_lhs => rw [h1]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  exact sum_congr rfl fun l _ ↦ by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

end Range

/-! ### Conserved labels -/

section Fiber

variable {X C : Type*} {b : Module.Basis X ℂ M}

variable (b) in
open Classical in
/-- The part of a vector on the basis vectors with the label `c₀`. -/
def fiberPart (c : X → C) (c₀ : C) (y : M) : M :=
  b.repr.symm ((b.repr y).filter fun x ↦ c x = c₀)

open Classical in
theorem repr_fiberPart (c : X → C) (c₀ : C) (y : M) (x : X) :
    b.repr (fiberPart b c c₀ y) x = if c x = c₀ then b.repr y x else 0 := by
  rw [fiberPart, LinearEquiv.apply_symm_apply, Finsupp.filter_apply]

open Classical in
/-- **The expectation value of an operator that conserves a label** is the sum over the values of
the label. -/
theorem basisInner_eq_sum_fiberPart (c : X → C) {H : Module.End ℂ M}
    (hH : ∀ x x', b.repr (H (b x')) x ≠ 0 → c x = c x') (y : M) :
    basisInner b y (H y) = ∑ c₀ ∈ (b.repr y).support.image c,
      basisInner b (fiberPart b c c₀ y) (H (fiberPart b c c₀ y)) := by
  -- the matrix elements of `H y`
  have h1 : ∀ c₀ x, c x = c₀ → b.repr (H (fiberPart b c c₀ y)) x = b.repr (H y) x :=
    fun c₀ x hx ↦ by
      have h2 : y = fiberPart b c c₀ y + (y - fiberPart b c c₀ y) := by abel
      conv_rhs => rw [h2, map_add, map_add, Finsupp.add_apply]
      rw [left_eq_add]
      by_contra h3
      set u := y - fiberPart b c c₀ y with hu
      rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
        map_sum, Finsupp.finsetSum_apply] at h3
      obtain ⟨x', hx', h4⟩ := exists_ne_zero_of_sum_ne_zero h3
      rw [map_smul, map_smul, Finsupp.smul_apply] at h4
      have h5 := (hH x x' (right_ne_zero_of_smul h4)).symm.trans hx
      refine Finsupp.mem_support_iff.1 hx' ?_
      rw [hu, map_sub, Finsupp.sub_apply, repr_fiberPart, ite_eq_left h5, sub_self]
  have h2 : ∀ c₀, basisInner b (fiberPart b c c₀ y) (H (fiberPart b c c₀ y)) =
      ∑ x ∈ (b.repr y).support, if c x = c₀ then star (b.repr y x) * b.repr (H y) x else 0 :=
    fun c₀ ↦ by
      rw [basisInner_eq_sum b (s := (b.repr y).support)]
      · refine sum_congr rfl fun x _ ↦ ?_
        rw [repr_fiberPart]
        split_ifs with hx
        · rw [h1 c₀ x hx]
        · rw [star_zero, zero_mul]
      · intro x hx
        rw [Finsupp.mem_support_iff, repr_fiberPart] at hx
        rw [Finsupp.mem_support_iff]
        exact fun h3 ↦ hx (by rw [h3, ite_self])
  rw [sum_congr rfl fun c₀ _ ↦ h2 c₀, sum_comm, basisInner_eq_sum b subset_rfl]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_ite_eq, ite_eq_left (mem_image_of_mem c hx)]

/-- **A bound of the energy for every value of a conserved label** is a bound of the energy. -/
theorem mul_le_of_fiber (c : X → C) {H : Module.End ℂ M}
    (hH : ∀ x x', b.repr (H (b x')) x ≠ 0 → c x = c x') {p : X → Prop} {a : ℝ}
    (h : ∀ c₀ y, (∀ x, b.repr y x ≠ 0 → p x ∧ c x = c₀) →
      a * (basisInner b y y).re ≤ (basisInner b y (H y)).re) {y : M}
    (hy : ∀ x, b.repr y x ≠ 0 → p x) :
    a * (basisInner b y y).re ≤ (basisInner b y (H y)).re := by
  classical
  have h1 := basisInner_eq_sum_fiberPart (b := b) c (H := 1) (fun x x' hx ↦ by
    by_contra h2
    rw [one_apply_eq_self, b.repr_self, Finsupp.single_eq_of_ne] at hx
    · exact hx rfl
    · exact fun h3 ↦ h2 (congrArg c h3)) y
  simp only [one_apply_eq_self] at h1
  rw [h1, basisInner_eq_sum_fiberPart c hH y, Complex.re_sum, Complex.re_sum, mul_sum]
  refine sum_le_sum fun c₀ _ ↦ h c₀ _ fun x hx ↦ ?_
  rw [repr_fiberPart] at hx
  by_cases h2 : c x = c₀
  · rw [ite_eq_left h2] at hx
    exact ⟨hy x hx, h2⟩
  · exact absurd (ite_eq_right h2) hx

end Fiber

/-! ### Weakly coupled sites -/

/-- **Weakly coupled sites.** The space has the basis `|y, l⟩`, `l` a configuration of labels `Z` of
the sites `E` and `y` a further label. The operators `A_i` keep `y`, act on the at most `k` sites of
`S_i`, are symmetric and have columns with sums of absolute values at most `v`; every site is in at
most `n` of the sets `S_i`. The energy `φ` of a label is zero for the vacuum `z₀` and at least `Δ`
for all other labels. The charge `σ` of the configurations is additive over the excitations and
conserved by the `A_i`. The coupling is weak in the sense that `2 (k + 2) e n v < Δ`, with Euler's
number `e`. The labels may be infinite in number. -/
structure IsWeaklyCoupled (b : Module.Basis (Y × (E → Z)) ℂ M) (A : ι → Module.End ℂ M)
    (S : ι → Finset E) (φ : Z → ℝ) (σ : (E → Z) → 𝒬) (z₀ : Z) (v Δ : ℝ) (n k : ℕ) : Prop where
  commute : ∀ i, ∀ e ∉ S i, ∀ z z', Commute (A i) (indexUnit b e z z')
  fst_eq : ∀ i x x', b.repr (A i (b x')) x ≠ 0 → x.1 = x'.1
  charge_eq : ∀ i x x', b.repr (A i (b x')) x ≠ 0 → σ x.2 = σ x'.2
  charge_add : ∀ l (C : Finset E),
    σ l = σ (C.piecewise l fun _ ↦ z₀) + σ (C.piecewise (fun _ ↦ z₀) l)
  isAdjoint : ∀ i, IsAdjoint b (A i) (A i)
  isColumnBounded : ∀ i, IsColumnBounded b (A i) v
  energy_zero : φ z₀ = 0
  le_energy : ∀ z ≠ z₀, Δ ≤ φ z
  card_le : ∀ i, (S i).card ≤ k
  card_filter_le : ∀ e, (univ.filter fun i ↦ e ∈ S i).card ≤ n
  gap_pos : 0 < Δ
  card_pos : 0 < k
  zero_le : 0 ≤ v
  small : 2 * (k + 2) * Real.exp 1 * n * v < Δ

namespace IsWeaklyCoupled

variable {b : Module.Basis (Y × (E → Z)) ℂ M} {A : ι → Module.End ℂ M} {S : ι → Finset E}
  {φ : Z → ℝ} {σ : (E → Z) → 𝒬} {z₀ : Z} {v Δ : ℝ} {n k : ℕ}

omit [Fintype E] in
/-- The charge of the vacuum is zero. -/
theorem charge_vacuum (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k) : σ (fun _ ↦ z₀) = 0 := by
  have h1 := h.charge_add (fun _ ↦ z₀) ∅
  simpa using h1

/-- **The ground state and the energies of the sectors** on the configurations with labels in a
finite set `F` containing the vacuum, for one value of `y`: there are a vector `Ω` of charge zero
and a real `E₀` such that `Ω` is an eigenvector of the compression of `H = d + Σ_i A_i` with the
eigenvalue `E₀`, and the energy of the vectors of charge `q` orthogonal to `Ω` is at least `E₀ + κ`
for every lower bound `κ` of `Σ_e φ(l_e) - 2 e n v |l|` over the configurations of charge `q` other
than the vacuum. -/
theorem exists_groundState (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k) {d : Y × (E → Z) → ℝ}
    {w : Y → ℝ} (hd : ∀ x, d x = w x.1 + ∑ e, φ (x.2 e)) (y₀ : Y) {F : Finset Z} (hF : z₀ ∈ F) :
    ∃ (Ω : M) (E₀ : ℝ), b.repr Ω (y₀, fun _ ↦ z₀) = 1 ∧
      (∀ x, b.repr Ω x ≠ 0 → x.1 = y₀ ∧ (∀ e, x.2 e ∈ F) ∧ σ x.2 = 0) ∧
      (∀ y, (∀ x, b.repr y x ≠ 0 → x.1 = y₀ ∧ ∀ e, x.2 e ∈ F) →
        basisInner b y ((diagOp b d + ∑ i, A i) Ω) = E₀ * basisInner b y Ω) ∧
      ∀ (q : 𝒬) (κ : ℝ), (∀ l : E → Z, (∀ e, l e ∈ F) → l ≠ (fun _ ↦ z₀) → σ l = q →
          κ ≤ ∑ e, φ (l e) - 2 * Real.exp 1 * n * v * (univ.filter fun e ↦ l e ≠ z₀).card) →
        ∀ y, (∀ x, b.repr y x ≠ 0 → x.1 = y₀ ∧ (∀ e, x.2 e ∈ F) ∧ σ x.2 = q) →
          basisInner b Ω y = 0 → (E₀ + κ) * (basisInner b y y).re ≤
            (basisInner b y ((diagOp b d + ∑ i, A i) y)).re := by
  let _ : Zero F := ⟨⟨z₀, hF⟩⟩
  have h0 : ((0 : F) : Z) = z₀ := rfl
  -- the embedding of the configurations
  let j : (E → F) ↪ Y × (E → Z) := ⟨fun l ↦ (y₀, fun e ↦ (l e : Z)), fun l l' hl ↦ by
    funext e
    exact Subtype.ext (congrFun (congrArg Prod.snd hl) e)⟩
  have hj : ∀ l, j l = (y₀, fun e ↦ (l e : Z)) := fun l ↦ rfl
  have hj1 : ∀ x, x.1 = y₀ ∧ (∀ e, x.2 e ∈ F) → x ∈ Set.range j := fun x hx ↦
    ⟨fun e ↦ ⟨x.2 e, hx.2 e⟩, Prod.ext hx.1.symm rfl⟩
  have hju : ∀ l e (z : F), j (Function.update l e z) =
      ((j l).1, Function.update (j l).2 e (z : Z)) := fun l e z ↦ by
    rw [hj, hj]
    congr 1
    funext e'
    by_cases he : e' = e
    · subst he
      simp
    · simp [Function.update_of_ne he]
  set K : ι → (E → F) → (E → F) → ℂ := fun i l l' ↦ b.repr (A i (b (j l'))) (j l) with hK
  have hex : ∀ l : E → F, ClusterAlgebra.size l =
      ((univ.filter fun e ↦ (l e : Z) ≠ z₀).card : ℝ) := fun l ↦ by
    rw [ClusterAlgebra.size, excited]
    congr 2
    ext e
    simp only [mem_filter, mem_univ, true_and, Ne, ← h0, Subtype.ext_iff]
  have hpw : ∀ (C : Finset E) (l : E → F), (fun e ↦ ((restrict C l e : F) : Z)) =
      C.piecewise (fun e ↦ (l e : Z)) fun _ ↦ z₀ := fun C l ↦ by
    funext e
    rw [restrict_apply, Finset.piecewise]
    split_ifs <;> rfl
  have hpw' : ∀ (C : Finset E) (l : E → F), (fun e ↦ ((restrict Cᶜ l e : F) : Z)) =
      C.piecewise (fun _ ↦ z₀) fun e ↦ (l e : Z) := fun C l ↦ by
    funext e
    rw [restrict_apply, Finset.piecewise]
    simp only [mem_compl, ite_not]
    split_ifs <;> rfl
  have hKl : ∀ i, ClusterAlgebra.IsLocalKernel (K i) (S i) v := fun i ↦
    { eq_of_ne_zero := fun l l' hl e he ↦
        Subtype.ext (eq_of_commute_indexUnit (h.commute i e he) hl)
      update := fun l l' e he hl z ↦ by
        simp only [hK, hju]
        exact repr_update_of_commute_indexUnit (h.commute i e he)
          (x := j l) (x' := j l') (congrArg Subtype.val hl) z
      sum_le := fun l' ↦ by
        refine le_trans (le_of_eq ?_) ((h.isColumnBounded i).sum_norm_repr_le (j l') (univ.map j))
        rw [sum_map] }
  have hKσ : ∀ i l l', K i l l' ≠ 0 → σ (j l).2 = σ (j l').2 := fun i l l' hl ↦
    h.charge_eq i _ _ hl
  have hcs : ClusterAlgebra.IsClusterSystem (fun l : E → F ↦ ∑ e, φ (l e))
      (fun i ↦ ClusterAlgebra.ofKernel (K i)) S (fun l ↦ σ (j l).2 = 0) v Δ n k :=
    { add := fun l C _ ↦ by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun e _ ↦ ?_
        by_cases he : e ∈ C <;> simp [restrict_apply, he, h0, h.energy_zero]
      isLocalTerm := fun i ↦ (hKl i).isLocalTerm
      card_le := h.card_le
      card_filter_le := h.card_filter_le
      neutral_zero := h.charge_vacuum
      neutral_add := fun l C _ h1 h2 ↦ by
        rw [hj] at h1 h2 ⊢
        dsimp only at h1 h2 ⊢
        rw [hpw] at h1
        rw [hpw'] at h2
        rw [h.charge_add _ C, h1, h2, add_zero]
      neutral_map := fun i φ hφ l hl ↦ by
        rw [ClusterAlgebra.ofKernel_apply] at hl
        obtain ⟨l', _, h1⟩ := exists_ne_zero_of_sum_ne_zero hl
        rw [hKσ i l l' (left_ne_zero_of_mul h1)]
        exact hφ l' (right_ne_zero_of_mul h1)
      mul_size_le := fun l _ ↦ by
        rw [ClusterAlgebra.size_eq_sum, mul_sum]
        refine sum_le_sum fun e _ ↦ ?_
        rw [ClusterAlgebra.atSite]
        split_ifs with he
        · rw [he, h0, h.energy_zero, mul_zero]
        · rw [mul_one]
          exact h.le_energy _ fun h1 ↦ he (Subtype.ext h1)
      gap_pos := h.gap_pos
      card_pos := h.card_pos
      zero_le := h.zero_le
      small := h.small }
  obtain ⟨Ω, E₁, hΩ0, hΩσ, hΩe, hgap⟩ := hcs.exists_groundState (σ := fun l ↦ σ (j l).2)
    (fun i l l' ↦ (isAdjoint_iff.1 (h.isAdjoint i) _ _).symm) (fun l C _ ↦ by
      rw [hj, hj, hj]
      dsimp only
      rw [hpw, hpw']
      exact h.charge_add _ C) hKσ
  -- the Hamiltonian on the vectors with coordinates in the range of the embedding
  have hH : ∀ y, (∀ x, b.repr y x ≠ 0 → x ∈ Set.range j) → ∀ l,
      b.repr ((diagOp b d + ∑ i, A i) y) (j l) = w y₀ * b.repr y (j l) +
        ((∑ e, φ (l e) : ℝ) * b.repr y (j l) + ∑ i, ∑ l', K i l l' * b.repr y (j l')) :=
    fun y hy l ↦ by
      rw [LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, Finsupp.add_apply,
        Finsupp.finsetSum_apply, repr_diagOp, hd, Complex.ofReal_add, add_mul, add_assoc]
      congr 2
      exact sum_congr rfl fun i _ ↦ repr_map_of_range j hy (A i) (j l)
  have hinner := fun y (hy : ∀ x, b.repr y x ≠ 0 → x ∈ Set.range j) ↦
    basisInner_eq_sum_of_range (b := b) j hy
  set Ω' : M := ∑ l, Ω l • b (j l) with hΩ'
  have hΩr : ∀ l, b.repr Ω' (j l) = Ω l := fun l ↦ by
    rw [hΩ', map_sum, Finsupp.finsetSum_apply, sum_eq_single l]
    · simp
    · intro l' _ hl
      rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
      exact fun h1 ↦ hl (j.injective h1).symm
    · exact fun h1 ↦ absurd (mem_univ _) h1
  have hΩx : ∀ x, b.repr Ω' x ≠ 0 → x ∈ Set.range j := fun x hx ↦ by
    rw [hΩ', map_sum, Finsupp.finsetSum_apply] at hx
    obtain ⟨l, _, h1⟩ := exists_ne_zero_of_sum_ne_zero hx
    refine ⟨l, ?_⟩
    by_contra h2
    refine h1 ?_
    rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm h2), smul_zero]
  refine ⟨Ω', w y₀ + E₁, ?_, fun x hx ↦ ?_, fun y hy ↦ ?_, fun q κ hκ y hy hy0 ↦ ?_⟩
  · exact (hΩr 0).trans hΩ0
  · obtain ⟨l, rfl⟩ := hΩx x hx
    rw [hΩr] at hx
    exact ⟨rfl, fun e ↦ (l e).2, hΩσ l hx⟩
  · have hy' := fun x hx ↦ hj1 x (hy x hx)
    rw [hinner y hy', hinner y hy', mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [hH _ hΩx]
    simp only [hΩr]
    rw [hΩe]
    push_cast
    ring
  · have hy' := fun x hx ↦ hj1 x ⟨(hy x hx).1, (hy x hx).2.1⟩
    have h1 := hgap q κ (fun l hl hq ↦ by
      rw [hex]
      exact hκ (fun e ↦ (l e : Z)) (fun e ↦ (l e).2)
        (fun h2 ↦ hl (funext fun e ↦ Subtype.ext (congrFun h2 e))) hq)
      (fun l ↦ b.repr y (j l)) (fun l hl ↦ (hy _ hl).2.2) (by
        rw [hinner _ hΩx] at hy0
        simpa only [hΩr] using hy0)
    have h2 : (basisInner b y y).re = ∑ l, ‖b.repr y (j l)‖ ^ 2 := by
      rw [hinner y hy', Complex.re_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h3 : (basisInner b y ((diagOp b d + ∑ i, A i) y)).re = w y₀ * (basisInner b y y).re +
        (∑ l, star (b.repr y (j l)) * (((∑ e, φ (l e) : ℝ) : ℂ) * b.repr y (j l) +
          ∑ i, ∑ l', K i l l' * b.repr y (j l'))).re := by
      rw [← Complex.re_ofReal_mul, ← Complex.add_re, hinner y hy', hinner y hy', mul_sum,
        ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun l _ ↦ ?_
      rw [hH y hy']
      ring
    rw [h3, h2]
    linarith

omit [Fintype E] in
/-- The Hamiltonian keeps the label `y` and the charge. -/
theorem eq_of_ne_zero (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k) (d : Y × (E → Z) → ℝ)
    (x x' : Y × (E → Z)) (hx : b.repr ((diagOp b d + ∑ i, A i) (b x')) x ≠ 0) :
    x.1 = x'.1 ∧ σ x.2 = σ x'.2 := by
  by_contra h1
  refine hx ?_
  rw [LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, Finsupp.add_apply,
    Finsupp.finsetSum_apply, repr_diagOp, b.repr_self, Finsupp.single_eq_of_ne, mul_zero, zero_add]
  · refine sum_eq_zero fun i _ ↦ ?_
    by_contra h2
    exact h1 ⟨h.fst_eq i x x' h2, h.charge_eq i x x' h2⟩
  · exact fun h2 ↦ h1 (h2 ▸ ⟨rfl, rfl⟩)

/-- **The energy of charges.** Let `E₀` be a lower bound of the energy of `H = d + Σ_i A_i` on the
vectors of charge zero with labels in a set `R` containing the vacuum. The energy of the vectors of
charge `q ≠ 0` with labels in `R` is at least `E₀ + κ`, for every lower bound `κ` of
`Σ_e φ(l_e) - 2 e n v |l|` over the configurations of charge `q`; here `|l|` is the number of
excited sites and `e` is Euler's number. Neither the number of sites nor the set `R` enters. -/
theorem add_mul_le (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k) {d : Y × (E → Z) → ℝ}
    {w : Y → ℝ} (hd : ∀ x, d x = w x.1 + ∑ e, φ (x.2 e)) {R : Set Z} (hR : z₀ ∈ R) {E₀ : ℝ}
    (hE₀ : ∀ y, (∀ x, b.repr y x ≠ 0 → (∀ e, x.2 e ∈ R) ∧ σ x.2 = 0) →
      E₀ * (basisInner b y y).re ≤ (basisInner b y ((diagOp b d + ∑ i, A i) y)).re)
    {q : 𝒬} (hq : q ≠ 0) {κ : ℝ} (hκ : ∀ l : E → Z, (∀ e, l e ∈ R) → σ l = q →
      κ ≤ ∑ e, φ (l e) - 2 * Real.exp 1 * n * v * (univ.filter fun e ↦ l e ≠ z₀).card) {y : M}
    (hy : ∀ x, b.repr y x ≠ 0 → (∀ e, x.2 e ∈ R) ∧ σ x.2 = q) :
    (E₀ + κ) * (basisInner b y y).re ≤ (basisInner b y ((diagOp b d + ∑ i, A i) y)).re := by
  classical
  refine mul_le_of_fiber Prod.fst (fun x x' hx ↦ (h.eq_of_ne_zero d x x' hx).1)
    (fun y₀ y hy ↦ ?_) hy
  -- the labels that occur in `y`
  set F : Finset Z := insert z₀ ((b.repr y).support.biUnion fun x ↦ univ.image x.2) with hF
  have hFR : ∀ z ∈ F, z ∈ R := fun z hz ↦ by
    rw [hF, mem_insert, mem_biUnion] at hz
    rcases hz with rfl | ⟨x, hx, hz⟩
    · exact hR
    · obtain ⟨e, _, rfl⟩ := mem_image.1 hz
      exact (hy x (Finsupp.mem_support_iff.1 hx)).1.1 e
  have hyF : ∀ x, b.repr y x ≠ 0 → ∀ e, x.2 e ∈ F := fun x hx e ↦ mem_insert_of_mem
    (mem_biUnion.2 ⟨x, Finsupp.mem_support_iff.2 hx, mem_image_of_mem _ (mem_univ e)⟩)
  obtain ⟨Ω, E₁, hΩ0, hΩ, hΩe, hgap⟩ := h.exists_groundState hd y₀ (mem_insert_self z₀ _)
  have hΩy : basisInner b Ω y = 0 := by
    rw [basisInner_eq_sum b subset_rfl]
    refine sum_eq_zero fun x hx ↦ ?_
    by_cases h1 : b.repr y x = 0
    · rw [h1, mul_zero]
    · exact absurd ((hy x h1).1.2.symm.trans (hΩ x (Finsupp.mem_support_iff.1 hx)).2.2) hq
  have hN : 0 < (basisInner b Ω Ω).re := by
    refine lt_of_le_of_ne (re_basisInner_self_nonneg (b := b) Ω) fun h1 ↦ ?_
    have h2 : basisInner b Ω Ω = 0 := by rw [← ofReal_re_basisInner_self, ← h1, Complex.ofReal_zero]
    rw [basisInner_self_eq_zero_iff] at h2
    rw [h2] at hΩ0
    simp at hΩ0
  have hE : E₀ ≤ E₁ := by
    have h1 := hE₀ Ω fun x hx ↦ ⟨fun e ↦ hFR _ ((hΩ x hx).2.1 e), (hΩ x hx).2.2⟩
    rw [hΩe Ω fun x hx ↦ ⟨(hΩ x hx).1, (hΩ x hx).2.1⟩, Complex.re_ofReal_mul] at h1
    exact le_of_mul_le_mul_right h1 hN
  refine (mul_le_mul_of_nonneg_right (add_le_add_left hE κ)
    (re_basisInner_self_nonneg (b := b) y)).trans
    (hgap q κ (fun l hl _ hσ ↦ hκ l (fun e ↦ hFR _ (hl e)) hσ) y
      (fun x hx ↦ ⟨(hy x hx).2, hyF x hx, (hy x hx).1.2⟩) hΩy)

/-- **The lowest energy has charge zero**: a lower bound of the energy of the vectors of charge
zero with labels in `R` is a lower bound for all vectors with labels in `R`. -/
theorem mul_le (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k) {d : Y × (E → Z) → ℝ}
    {w : Y → ℝ} (hd : ∀ x, d x = w x.1 + ∑ e, φ (x.2 e)) {R : Set Z} (hR : z₀ ∈ R) {E₀ : ℝ}
    (hE₀ : ∀ y, (∀ x, b.repr y x ≠ 0 → (∀ e, x.2 e ∈ R) ∧ σ x.2 = 0) →
      E₀ * (basisInner b y y).re ≤ (basisInner b y ((diagOp b d + ∑ i, A i) y)).re) {y : M}
    (hy : ∀ x, b.repr y x ≠ 0 → ∀ e, x.2 e ∈ R) :
    E₀ * (basisInner b y y).re ≤ (basisInner b y ((diagOp b d + ∑ i, A i) y)).re := by
  refine mul_le_of_fiber (fun x : Y × (E → Z) ↦ σ x.2)
    (fun x x' hx ↦ (h.eq_of_ne_zero d x x' hx).2) (fun q y hy ↦ ?_) hy
  by_cases hq : q = 0
  · exact hE₀ y fun x hx ↦ ⟨(hy x hx).1, (hy x hx).2.trans hq⟩
  · have h1 := h.add_mul_le hd hR hE₀ hq (κ := 0) (fun l _ _ ↦ ?_) hy
    · rwa [add_zero] at h1
    · rw [_root_.sub_nonneg, mul_comm, ← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ (fun e ↦ φ (l e)) _ fun e he ↦ ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ ↦ ?_)
      · refine le_trans ?_ (h.le_energy _ (mem_filter.1 he).2)
        have h3 : 0 ≤ Real.exp 1 * n * v := mul_nonneg (by positivity) h.zero_le
        have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [h.small, mul_nonneg h4 h3]
      · by_cases he : l e = z₀
        · rw [he, h.energy_zero]
        · exact h.gap_pos.le.trans (h.le_energy _ he)

end IsWeaklyCoupled

end LGT
