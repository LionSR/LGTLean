/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterRemoval
import LGTLean.Reduction.LocalShiftSystem

/-!
# Local excitations of the ground state, and the energy of charges, at weak coupling

Let a Hamiltonian be a system of local shifts of variables `l_i`, `i ∈ I`
(`LGT.FluxTail.IsLocalShiftSystem`): the energy `c₀ + Σ_i φ_i(l_i)`, `φ_i(0) = 0`, plus terms `k`
that act on the variables of a set `p_k`, with columns bounded by `v`. Let the sites `i` be the
vertices of a graph, and let the configurations that occur be closed under the restriction to a set
of sites that no excited neighbours connect with its complement; for a gauge theory this holds for
Gauss' law if two links with a common vertex are neighbours. Let every site have at most `z - 1`
neighbours and occur in at most `n` of the `p_k`.

**The ground state.** Let the energy of the configurations that occur be at least
`Δ |{i | l_i ≠ 0}|`. If `2 n z v < Δ`, every ground state `Ω` satisfies, for every site `i`,

`Σ_{l, l_i ≠ 0} |Ω(l)|² ≤ ε²` and `Σ_l φ_i(l_i) |Ω(l)|² ≤ Δ ε²`, `ε = 2 n v / (Δ - 2 n z v)`

(`LGT.FluxTail.IsLocalShiftSystem.norm_sq_cut_excited_le`,
`LGT.FluxTail.IsLocalShiftSystem.tsum_energy_site_le`). The bounds do not depend on the number of
variables. Neither a gap nor the uniqueness of the ground state is assumed.

**Charges.** Let the same Hamiltonian be given on another set `S₁` of configurations, such that
every configuration there has a cluster `A(l) ≠ ∅` whose removal leaves a configuration of the first
set `S₀`. Then the least energies satisfy

`E(S₁) ≥ E(S₀) + min_l (Σ_{i ∈ A(l)} φ_i(l_i) - 2 n z v |A(l)|)`

(`LGT.FluxTail.IsLocalShiftSystem.add_le_groundEnergy_of_removal`).

*The argument.* The cluster of excited sites at `i`, or at the charges, is removed from the state,
and the energy of the remaining states is at least the least energy
(`LGTLean/Reduction/ClusterRemoval.lean`). No expansion is used.

The statements are the library's own and mention no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.FluxTail.clusterAt` — the excited sites that are connected with a set of sites.

## Main results

* `LGT.FluxTail.isClusterChoice_clusterAt` — it is determined by the sites next to it.
* `LGT.FluxTail.IsShiftChart.form_shiftData_eq` — the energy in the variables.
* `LGT.FluxTail.IsLocalShiftSystem.tsum_weight_le_energy` — the energy of a cluster, for states.
* `LGT.FluxTail.IsLocalShiftSystem.add_le_groundEnergy_of_removal` — **the energy of charges**.
* `LGT.FluxTail.IsLocalShiftSystem.norm_sq_cut_excited_le`,
  `LGT.FluxTail.IsLocalShiftSystem.tsum_energy_site_le` — **the probability and the energy of a
  local excitation in the ground state**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open Finset ClusterAlgebra

/-! ### The cluster of excited sites at a set of sites -/

section Cluster

variable {I G : Type*} [Fintype I] [Zero G]

open Classical in
/-- **The cluster at the set `F` of sites**: the excited sites that are connected with an excited
site of `F` by excited sites, where `r i j` means that `i` and `j` are neighbours. -/
def clusterAt (r : I → I → Prop) (F : Finset I) (l : I → G) : Finset I :=
  univ.filter fun i ↦ ∃ x ∈ F, l x ≠ 0 ∧ Relation.ReflTransGen (fun i j ↦ r i j ∧ l j ≠ 0) x i

open Classical in
/-- The cluster at `F` together with `F` and the neighbours of the cluster. -/
def clusterHull (r : I → I → Prop) (F : Finset I) (l : I → G) : Finset I :=
  F ∪ (clusterAt r F l ∪ univ.filter fun i ↦ ∃ j ∈ clusterAt r F l, r j i)

variable {r : I → I → Prop} {F : Finset I} {l l' : I → G}

theorem mem_clusterAt {i : I} : i ∈ clusterAt r F l ↔
    ∃ x ∈ F, l x ≠ 0 ∧ Relation.ReflTransGen (fun i j ↦ r i j ∧ l j ≠ 0) x i := by
  simp [clusterAt]

theorem mem_clusterHull {i : I} : i ∈ clusterHull r F l ↔
    i ∈ F ∨ i ∈ clusterAt r F l ∨ ∃ j ∈ clusterAt r F l, r j i := by
  simp [clusterHull]

/-- An excited site of `F` belongs to the cluster. -/
theorem mem_clusterAt_of_mem {i : I} (hi : i ∈ F) (hl : l i ≠ 0) : i ∈ clusterAt r F l :=
  mem_clusterAt.2 ⟨i, hi, hl, .refl⟩

/-- The sites of the cluster are excited. -/
theorem ne_zero_of_mem_clusterAt {i : I} (hi : i ∈ clusterAt r F l) : l i ≠ 0 := by
  obtain ⟨x, -, h1, h2⟩ := mem_clusterAt.1 hi
  rcases h2.cases_tail with rfl | ⟨j, _, h3⟩
  · exact h1
  · exact h3.2

theorem clusterAt_eq_empty_iff : clusterAt r F l = ∅ ↔ ∀ i ∈ F, l i = 0 := by
  constructor
  · intro h i hi
    by_contra h1
    exact notMem_empty i (h ▸ mem_clusterAt_of_mem hi h1)
  · exact fun h ↦ eq_empty_of_forall_notMem fun i hi ↦ by
      obtain ⟨x, hx, h1, -⟩ := mem_clusterAt.1 hi
      exact h1 (h x hx)

/-- An excited neighbour of the cluster belongs to it. -/
theorem mem_clusterAt_of_adj {i j : I} (hi : i ∈ clusterAt r F l) (hij : r i j) (hj : l j ≠ 0) :
    j ∈ clusterAt r F l := by
  obtain ⟨x, hx, h1, h2⟩ := mem_clusterAt.1 hi
  exact mem_clusterAt.2 ⟨x, hx, h1, h2.tail ⟨hij, hj⟩⟩

/-- No excited sites in and outside the cluster are neighbours. -/
theorem eq_zero_or_of_clusterAt {i j : I} (hi : i ∈ clusterAt r F l) (hj : j ∉ clusterAt r F l)
    (hij : r i j) : l i = 0 ∨ l j = 0 :=
  Or.inr (by_contra fun h ↦ hj (mem_clusterAt_of_adj hi hij h))

/-- **The cluster at a set of sites is determined by the sites next to it.** -/
theorem isClusterChoice_clusterAt {G : Type*} [AddCommGroup G] (r : I → I → Prop) (F : Finset I) :
    IsClusterChoice (clusterAt (G := G) r F) (clusterHull r F) F where
  subset l i hi := mem_clusterHull.2 (Or.inr (Or.inl hi))
  congr l l' h := by
    have hF : ∀ x ∈ F, l' x = l x := fun x hx ↦ h x (mem_clusterHull.2 (Or.inl hx))
    have hmem : ∀ i j, i ∈ clusterAt r F l → r i j → l' j = l j := fun i j hi hij ↦
      h j (mem_clusterHull.2 (Or.inr (Or.inr ⟨i, hi, hij⟩)))
    ext i
    constructor
    · intro hi
      obtain ⟨x, hx, h0, h1⟩ := mem_clusterAt.1 hi
      clear hi
      induction h1 with
      | refl => exact mem_clusterAt_of_mem hx (by rwa [← hF x hx])
      | tail h1 h2 ih => exact mem_clusterAt_of_adj ih h2.1 (by rw [← hmem _ _ ih h2.1]; exact h2.2)
    · intro hi
      obtain ⟨x, hx, h0, h1⟩ := mem_clusterAt.1 hi
      clear hi
      induction h1 with
      | refl => exact mem_clusterAt_of_mem hx (by rwa [hF x hx])
      | tail h1 h2 ih =>
        exact mem_clusterAt_of_adj ih h2.1 (by
          rw [hmem _ _ (mem_clusterAt.2 ⟨x, hx, h0, h1⟩) h2.1]
          exact h2.2)
  subset_seed l hl i hi := by
    rcases mem_clusterHull.1 hi with h | h | ⟨j, h, -⟩
    · exact h
    · exact absurd (hl ▸ h) (notMem_empty i)
    · exact absurd (hl ▸ h) (notMem_empty j)

/-- The number of sites next to the cluster, if every site of `F` belongs to the cluster or is next
to it. -/
theorem card_clusterHull_le {z : ℕ}
    (hz : ∀ i, ∃ N : Finset I, N.card ≤ z ∧ i ∈ N ∧ ∀ j, r i j → j ∈ N)
    (hF : ∀ i ∈ F, i ∈ clusterAt r F l ∨ ∃ j ∈ clusterAt r F l, r j i) :
    (clusterHull r F l).card ≤ z * (clusterAt r F l).card := by
  classical
  choose N hN1 hN2 hN3 using hz
  rw [mul_comm]
  refine (card_le_card (t := (clusterAt r F l).biUnion N) fun i hi ↦ ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun i _ ↦ hN1 i)
  have h1 : i ∈ clusterAt r F l ∨ ∃ j ∈ clusterAt r F l, r j i := by
    rcases mem_clusterHull.1 hi with h | h | h
    · exact hF i h
    · exact Or.inl h
    · exact Or.inr h
  rcases h1 with h | ⟨j, hj, hij⟩
  · exact mem_biUnion.2 ⟨i, h, hN2 i⟩
  · exact mem_biUnion.2 ⟨j, hj, hN3 j i hij⟩

end Cluster

/-! ### The energy in the variables -/

namespace IsShiftChart

variable {X K I G : Type*} [Fintype I] [AddCommGroup G] {𝓗 : HopData X K} {S : Set X}
  {j : X → I → G} {θ : X → ℂ} {φ : I → G → ℝ} {c₀ : ℝ} {Q : (I → G) → Prop}
  {a : K → (I → G) → ℂ} {w : K → I → G} {v : ℝ}

/-- A sum over the values of the variables that occur is one over the configurations. -/
theorem tsum_eq {β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    (h : IsShiftChart 𝓗 S j θ φ c₀ Q a w v) {u : (I → G) → β} {u' : X → β}
    (h1 : ∀ x ∈ S, u (j x) = u' x) (h2 : ∀ x ∉ S, u' x = 0) (h3 : ∀ l, ¬Q l → u l = 0) :
    ∑' l, u l = ∑' x, u' x := by
  have h4 : ∀ x : Function.support u', (x : X) ∈ S := fun x ↦ by_contra fun h5 ↦ x.2 (h2 _ h5)
  refine tsum_eq_tsum_of_ne_zero_bij (fun x : Function.support u' ↦ j x)
    (fun x x' hx ↦ Subtype.ext (h.injOn (h4 x) (h4 x') hx)) (fun l hl ↦ ?_) fun x ↦ h1 _ (h4 x)
  obtain ⟨x, hx, rfl⟩ := (h.mem_iff l).1 (by_contra fun h5 ↦ hl (h3 l h5))
  exact ⟨⟨x, fun h5 ↦ hl ((h1 x hx).trans h5)⟩, rfl⟩

variable [Fintype K]

/-- **The energy in the variables**: `f(j(x)) = θ(x) y(x)` has the same energy as `y`. -/
theorem form_shiftData_eq (h : IsShiftChart 𝓗 S j θ φ c₀ Q a w v) {y : X → ℂ}
    {f : (I → G) → ℂ} (hy : ∀ x ∉ S, y x = 0) (hf1 : ∀ x ∈ S, f (j x) = θ x * y x)
    (hf2 : ∀ l, ¬Q l → f l = 0) : (shiftData φ c₀ a w v h.norm_le).form f = 𝓗.form y := by
  have hθ0 : ∀ x, θ x ≠ 0 := fun x ↦ norm_ne_zero_iff.1 (by rw [h.norm_phase]; exact one_ne_zero)
  have hθc : ∀ x, conj (θ x) * θ x = 1 := fun x ↦ by
    rw [Complex.conj_mul', h.norm_phase, Complex.ofReal_one, one_pow]
  rw [HopData.form, HopData.form]
  congr 1
  · refine h.tsum_eq (fun x hx ↦ ?_) (fun x hx ↦ by simp [hy x hx]) fun l hl ↦ by simp [hf2 l hl]
    rw [hf1 x hx, norm_mul, h.norm_phase, one_mul, h.diag x hx]
    rfl
  · congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine h.tsum_eq (fun x hx ↦ ?_) (fun x hx ↦ by simp [hy x hx]) fun l hl ↦ by simp [hf2 l hl]
    change conj (f (j x)) * (a k (j x) * f (j x + w k)) = _
    have h1 := h.coeff k x hx
    by_cases h2 : 𝓗.coeff k x = 0
    · rw [h2, mul_zero] at h1
      rw [(mul_eq_zero.1 h1.symm).resolve_right (hθ0 _), h2, zero_mul, zero_mul, mul_zero, mul_zero]
    · rw [← h.perm k x hx h2, hf1 x hx, hf1 _ ((h.perm_mem k x).2 hx), map_mul]
      linear_combination (-(conj (θ x) * conj (y x) * y (𝓗.perm k x))) * h1 +
        (conj (y x) * 𝓗.coeff k x * y (𝓗.perm k x)) * hθc x

omit [Fintype K] in
/-- The sum of a function of the variables with the weights `|f|²`. -/
theorem tsum_norm_sq_eq (h : IsShiftChart 𝓗 S j θ φ c₀ Q a w v) {y : X → ℂ}
    {f : (I → G) → ℂ} (hy : ∀ x ∉ S, y x = 0) (hf1 : ∀ x ∈ S, f (j x) = θ x * y x)
    (hf2 : ∀ l, ¬Q l → f l = 0) (u : (I → G) → ℝ) :
    ∑' l, u l * ‖f l‖ ^ 2 = ∑' x, u (j x) * ‖y x‖ ^ 2 :=
  h.tsum_eq (fun x hx ↦ by rw [hf1 x hx, norm_mul, h.norm_phase, one_mul])
    (fun x hx ↦ by simp [hy x hx]) fun l hl ↦ by simp [hf2 l hl]

/-- **A lower bound of the energy in the variables**: the least energy on `S`. -/
theorem groundEnergy_mul_le_form (h : IsShiftChart 𝓗 S j θ φ c₀ Q a w v) {d₀ : ℝ}
    (hd : ∀ x, d₀ ≤ 𝓗.diag x) {g : (I → G) → ℂ} (hg : (Function.support g).Finite)
    (hgQ : ∀ l, g l ≠ 0 → Q l) :
    𝓗.groundEnergy S * ∑' l, ‖g l‖ ^ 2 ≤ (shiftData φ c₀ a w v h.norm_le).form g := by
  classical
  have hθc : ∀ x, θ x * conj (θ x) = 1 := fun x ↦ by
    rw [Complex.mul_conj', h.norm_phase, Complex.ofReal_one, one_pow]
  set y₀ : X → ℂ := fun x ↦ if x ∈ S then conj (θ x) * g (j x) else 0 with hy₀
  have hfin : (Function.support y₀).Finite := by
    refine Set.Finite.of_finite_image (f := j) (hg.subset ?_) fun x hx x' hx' ↦ h.injOn ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩ h1
      exact hx (by simp only [hy₀]; rw [h1, mul_zero, ite_self])
    · exact by_contra fun h1 ↦ hx (ite_eq_right h1)
    · exact by_contra fun h1 ↦ hx' (ite_eq_right h1)
  set y : ℓ²(X, ℂ) := ⟨y₀, memℓp_two_iff.2 (summable_of_hasFiniteSupport
    (hfin.subset fun l hl h ↦ hl (by simp [h])))⟩ with hy
  have hyS : ∀ x ∉ S, y x = 0 := fun x hx ↦ ite_eq_right hx
  have hy1 : ∀ x ∈ S, g (j x) = θ x * y x := fun x hx ↦ by
    rw [show y x = conj (θ x) * g (j x) from ite_eq_left hx, ← mul_assoc, hθc, one_mul]
  have hg0 : ∀ l, ¬Q l → g l = 0 := fun l hl ↦ by_contra fun h1 ↦ hl (hgQ l h1)
  have h1 := FluxTail.groundEnergy_mul_le hd (hoppingPart 𝓗) (S := S) (y := y)
    ⟨hfin, fun x hx ↦ by_contra fun h2 ↦ hx (hyS x h2)⟩
  have h2 := h.tsum_norm_sq_eq hyS hy1 hg0 fun _ ↦ 1
  simp only [one_mul] at h2
  rw [h.form_shiftData_eq hyS hy1 hg0, h2, tsum_norm_sq, form_eq]
  exact h1

omit [Fintype K] in
/-- The function of the variables that belongs to a state on `S`. -/
theorem exists_eq (h : IsShiftChart 𝓗 S j θ φ c₀ Q a w v) (y : X → ℂ) :
    ∃ f : (I → G) → ℂ, (∀ x ∈ S, f (j x) = θ x * y x) ∧ ∀ l, ¬Q l → f l = 0 := by
  classical
  refine ⟨fun l ↦ if hl : ∃ x ∈ S, j x = l then θ hl.choose * y hl.choose else 0, fun x hx ↦ ?_,
    fun l hl ↦ dite_eq_right fun h1 ↦ hl ((h.mem_iff l).2 h1)⟩
  have h1 : ∃ x' ∈ S, j x' = j x := ⟨x, hx, rfl⟩
  have h2 := h.injOn h1.choose_spec.1 hx h1.choose_spec.2
  refine (dite_eq_left h1).trans ?_
  rw [h2]

end IsShiftChart

/-- **From trial states to the ground state**: if `⟨y, H y⟩ ≥ Σ_x (E + W(x)) |y(x)|²` for the states
of finite support in `S`, and `Ω` is a normalized eigenvector in `S` with the eigenvalue `E`, then
`Σ_x W(x) |Ω(x)|² ≤ 0`. -/
theorem tsum_mul_norm_sq_nonpos {X : Type*} {d W : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {S : Set X} {E : ℝ} (h : ∀ y ∈ trialStates S, ∑' x, (E + W x) * ‖y x‖ ^ 2 ≤ energy d T y)
    {Ω : ℓ²(X, ℂ)} (hΩ1 : ‖Ω‖ = 1) (hΩS : ∀ x ∉ S, Ω x = 0)
    (hΩ : ∀ x, d x * Ω x + T Ω x = E * Ω x) (hW : Summable fun x ↦ W x * ‖Ω x‖ ^ 2) :
    ∑' x, W x * ‖Ω x‖ ^ 2 ≤ 0 := by
  have hds := summable_diag_of_apply_eq (d := d) (T := T) (z := (E : ℂ)) hΩ
  have h1 := add_mul_norm_sq_le_energy_of_trialStates (d := fun x ↦ d x - W x)
    (T := T) (S := S) (χ := 0) (E := E) (m := 0) (fun y hy ↦ by
      have h2 := h y hy
      have h3 : ∀ {u : X → ℝ}, Summable fun x ↦ u x * ‖y x‖ ^ 2 :=
        summable_of_mem_trialStates hy fun x hx ↦ by simp [hx]
      simp only [add_mul] at h2
      rw [h3.tsum_add h3, tsum_mul_left, tsum_norm_sq] at h2
      rw [zero_mul, add_zero]
      rw [energy] at h2 ⊢
      simp only [sub_mul]
      rw [h3.tsum_sub h3]
      linarith) hΩS (by simpa only [sub_mul] using hds.sub hW)
  have h2 : energy d T Ω = E := by
    rw [energy_eq_of_apply_eq hΩ, hΩ1, Complex.ofReal_re, one_pow, mul_one]
  rw [zero_mul, add_zero, hΩ1, one_pow, mul_one, energy] at h1
  rw [energy] at h2
  simp only [sub_mul] at h1
  rw [hds.tsum_sub hW] at h1
  linarith

/-- **The probability of the complement of a union** is at least one minus the sum of the
probabilities. -/
theorem one_sub_sum_le_norm_sq_cut {X J : Type*} {ψ : ℓ²(X, ℂ)} (hψ : ‖ψ‖ = 1) (F : Finset J)
    (B : J → Set X) {W : Set X} (hW : ∀ x, (∀ i ∈ F, x ∉ B i) → x ∈ W) :
    1 - ∑ i ∈ F, ‖cut (B i) ψ‖ ^ 2 ≤ ‖cut W ψ‖ ^ 2 := by
  classical
  have hs := summable_norm_sq ψ
  simp only [norm_cut_sq]
  rw [← one_pow 2, ← hψ, ← tsum_norm_sq, sub_le_iff_le_add,
    ← Summable.tsum_finsetSum fun i _ ↦ hs.indicator (B i),
    ← (hs.indicator W).tsum_add (summable_sum fun i _ ↦ hs.indicator (B i))]
  refine Summable.tsum_le_tsum (fun x ↦ ?_) hs
    ((hs.indicator W).add (summable_sum fun i _ ↦ hs.indicator (B i)))
  have h0 : ∀ i ∈ F, 0 ≤ (B i).indicator (fun x ↦ ‖ψ x‖ ^ 2) x := fun i _ ↦
    Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
  by_cases hx : x ∈ W
  · rw [Set.indicator_of_mem hx]
    exact le_add_of_nonneg_right (sum_nonneg h0)
  · obtain ⟨i, hi, h1⟩ : ∃ i ∈ F, x ∈ B i := by
      by_contra h2
      push Not at h2
      exact hx (hW x h2)
    rw [Set.indicator_of_notMem hx, zero_add]
    refine le_trans (le_of_eq ?_) (single_le_sum h0 hi)
    rw [Set.indicator_of_mem h1]

/-! ### Removing a cluster from a state -/

namespace IsLocalShiftSystem

variable {X K I G : Type*} [Fintype I] [AddCommGroup G] [Fintype K] [DecidableEq I]
  {𝓗 : HopData X K} {S S₁ : Set X} {j j₁ : X → I → G} {θ θ₁ : X → ℂ} {φ : I → G → ℝ} {c₀ : ℝ}
  {Q Q₁ : (I → G) → Prop} {a : K → (I → G) → ℂ} {w : K → I → G} {p : K → Finset I} {v : ℝ}
  {n z : ℕ} {A M : (I → G) → Finset I} {F : Finset I}

/-- **The energy of a cluster**, for the states on a set `S₁` of configurations: if the removal of
the cluster `A(l)` leads from `S₁` to `S`, the energy of a state `y` on `S₁` is at least
`Σ_x (E(S) + e(j(x))) |y(x)|²`, `E(S)` the least energy on `S` and `e` as in
`LGT.FluxTail.sum_weight_le_form_shiftData`. -/
theorem tsum_weight_le_energy (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (h₁ : IsShiftChart 𝓗 S₁ j₁ θ₁ φ c₀ Q₁ a w v) {d₀ : ℝ} (hd : ∀ x, d₀ ≤ 𝓗.diag x) (hv : 0 ≤ v)
    (hn : ∀ i, (univ.filter fun k ↦ i ∈ p k).card ≤ n) (hA : IsClusterChoice A M F)
    (hQ : ∀ l, Q₁ l → Q (l - restrict (A l) l))
    (hM : ∀ l, Q₁ l → A l ≠ ∅ → (M l).card ≤ z * (A l).card) {t : ℝ} (ht : 0 < t) {y : ℓ²(X, ℂ)}
    (hy : y ∈ trialStates S₁) :
    ∑' x, (𝓗.groundEnergy S + if A (j₁ x) = ∅ then -(n * F.card * v * t) else
      ∑ i ∈ A (j₁ x), φ i (j₁ x i) - 2 * n * z * v * (A (j₁ x)).card - n * F.card * v / t) *
        ‖y x‖ ^ 2 ≤ energy 𝓗.diag (hoppingPart 𝓗) y := by
  classical
  have hyS : ∀ x ∉ S₁, y x = 0 := fun x hx ↦ apply_eq_zero_of_mem_trialStates hy hx
  obtain ⟨f, hf1, hf2⟩ := h₁.exists_eq y
  have hffin : (Function.support f).Finite := by
    refine (hy.1.image j₁).subset fun l hl ↦ ?_
    obtain ⟨x, hx, rfl⟩ := (h₁.mem_iff l).1 (by_contra fun h1 ↦ hl (hf2 l h1))
    exact ⟨x, fun h1 ↦ hl (by rw [hf1 x hx, h1, mul_zero]), rfl⟩
  have h1 := sum_weight_le_form_shiftData hA h.isLocal h.support h.norm_le hv h.map_zero hn
    (Q₀ := Q) (Q₁ := Q₁) hQ (fun g hg hgQ ↦ h.groundEnergy_mul_le_form hd hg hgQ) hM ht hffin
    fun l hl ↦ by_contra fun h1 ↦ hl (hf2 l h1)
  rw [h₁.form_shiftData_eq hyS hf1 hf2, h₁.tsum_norm_sq_eq hyS hf1 hf2, form_eq] at h1
  exact h1

/-- **The energy of charges.** Let every configuration of `S₁` have a cluster `A(l) ≠ ∅` whose
removal leads to `S`, with an energy `Σ_{i ∈ A(l)} φ_i(l_i) - 2 n z v |A(l)| ≥ m`. Then the least
energy on `S₁` is at least `E(S) + m`. -/
theorem add_le_groundEnergy_of_removal (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (h₁ : IsShiftChart 𝓗 S₁ j₁ θ₁ φ c₀ Q₁ a w v) {d₀ : ℝ} (hd : ∀ x, d₀ ≤ 𝓗.diag x) (hv : 0 ≤ v)
    (hn : ∀ i, (univ.filter fun k ↦ i ∈ p k).card ≤ n) (hA : IsClusterChoice A M F)
    (hQ : ∀ l, Q₁ l → Q (l - restrict (A l) l)) (hne : ∀ l, Q₁ l → A l ≠ ∅)
    (hM : ∀ l, Q₁ l → (M l).card ≤ z * (A l).card) (hS₁ : S₁.Nonempty) {m : ℝ}
    (hm : ∀ l, Q₁ l → m ≤ ∑ i ∈ A l, φ i (l i) - 2 * n * z * v * (A l).card) :
    𝓗.groundEnergy S + m ≤ 𝓗.groundEnergy S₁ := by
  have h1 : ∀ t : ℝ, 0 < t →
      𝓗.groundEnergy S + m - n * F.card * v / t ≤ 𝓗.groundEnergy S₁ := fun t ht ↦ by
    refine le_groundEnergy hS₁ fun y hy ↦ ?_
    refine le_trans ?_ (h.tsum_weight_le_energy h₁ hd hv hn hA hQ (fun l hl _ ↦ hM l hl) ht hy)
    rw [← tsum_norm_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun x ↦ ?_)
      (summable_of_mem_trialStates hy fun x hx ↦ by simp [hx])
      (summable_of_mem_trialStates hy fun x hx ↦ by simp [hx])
    by_cases hx : x ∈ S₁
    · have h2 : Q₁ (j₁ x) := (h₁.mem_iff _).2 ⟨x, hx, rfl⟩
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [ite_eq_right (hne _ h2)]
      linarith [hm _ h2]
    · rw [apply_eq_zero_of_mem_trialStates hy hx]
      simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hC : 0 ≤ (n : ℝ) * F.card * v := by positivity
  have h2 := h1 ((n * F.card * v + 1) / ε) (by positivity)
  have h3 : n * F.card * v / ((n * F.card * v + 1) / ε) ≤ ε := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Local excitations of the ground state -/

section GroundState

variable {r : I → I → Prop} {Δ d₀ : ℝ} {Ω : ℓ²(X, ℂ)}

/-- The estimate for the states of finite support, for the cluster at one site. -/
private theorem site_weight_le_energy (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (hd : ∀ x, d₀ ≤ 𝓗.diag x) (hv : 0 ≤ v) (hr : ∀ i i', r i i' → r i' i)
    (hz : ∀ i, ∃ N : Finset I, N.card ≤ z ∧ i ∈ N ∧ ∀ i', r i i' → i' ∈ N)
    (hn : ∀ i, (univ.filter fun k ↦ i ∈ p k).card ≤ n)
    (hQ : ∀ l B, Q l → (∀ i ∈ B, ∀ i' ∉ B, r i i' → l i = 0 ∨ l i' = 0) → Q (restrict B l))
    [DecidableEq G] (i : I) {u : G → ℝ} (hu : ∀ l, Q l → l i ≠ 0 → u (l i) ≤
      ∑ i' ∈ clusterAt r {i} l, φ i' (l i') - 2 * n * z * v * (clusterAt r {i} l).card)
    {t : ℝ} (ht : 0 < t) {y : ℓ²(X, ℂ)} (hy : y ∈ trialStates S) :
    ∑' x, (𝓗.groundEnergy S + if j x i = 0 then -(n * v * t) else u (j x i) - n * v / t) *
      ‖y x‖ ^ 2 ≤ energy 𝓗.diag (hoppingPart 𝓗) y := by
  classical
  have hempty : ∀ l : I → G, clusterAt r {i} l = ∅ ↔ l i = 0 := fun l ↦ by
    rw [clusterAt_eq_empty_iff]
    simp
  have hsub : ∀ (l : I → G) (B : Finset I), l - restrict B l = restrict Bᶜ l := fun l B ↦ by
    funext i'
    rw [Pi.sub_apply, restrict_apply, restrict_apply]
    by_cases h1 : i' ∈ B <;> simp [h1]
  have h1 := h.tsum_weight_le_energy h.toIsShiftChart hd hv hn (isClusterChoice_clusterAt r {i})
    (fun l hl ↦ by
      rw [hsub]
      refine hQ l _ hl fun i' h1 i'' h2 h3 ↦ ?_
      rw [mem_compl] at h1
      rw [mem_compl, not_not] at h2
      exact (eq_zero_or_of_clusterAt h2 h1 (hr _ _ h3)).symm)
    (fun l hl h1 ↦ card_clusterHull_le hz fun i' h2 ↦ Or.inl (by
      rw [mem_singleton] at h2
      exact mem_clusterAt_of_mem (mem_singleton.2 h2) (by
        rw [h2]
        exact fun h3 ↦ h1 ((hempty l).2 h3)))) ht hy
  refine le_trans ?_ h1
  refine Summable.tsum_le_tsum (fun x ↦ ?_)
    (summable_of_mem_trialStates hy fun x hx ↦ by simp [hx])
    (summable_of_mem_trialStates hy fun x hx ↦ by simp [hx])
  by_cases hx : x ∈ S
  · refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (sq_nonneg _)
    simp only [hempty, card_singleton, Nat.cast_one, mul_one]
    split_ifs with h2
    · exact le_rfl
    · exact sub_le_sub_right (hu _ ((h.mem_iff _).2 ⟨x, hx, rfl⟩) h2) _
  · rw [apply_eq_zero_of_mem_trialStates hy hx]
    simp

omit [Fintype K] in
/-- The energy of the cluster at a site. -/
private theorem mul_card_le_sum (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (hQ : ∀ l B, Q l → (∀ i ∈ B, ∀ i' ∉ B, r i i' → l i = 0 ∨ l i' = 0) → Q (restrict B l))
    [DecidableEq G]
    (hsize : ∀ l, Q l → Δ * (univ.filter fun i ↦ l i ≠ 0).card ≤ ∑ i, φ i (l i)) {F : Finset I}
    {l : I → G} (hl : Q l) :
    Δ * (clusterAt r F l).card ≤ ∑ i ∈ clusterAt r F l, φ i (l i) := by
  have h1 := hsize _ (hQ l (clusterAt r F l) hl fun i hi i' hi' h2 ↦
    eq_zero_or_of_clusterAt hi hi' h2)
  have h2 : (univ.filter fun i ↦ restrict (clusterAt r F l) l i ≠ 0) = clusterAt r F l := by
    ext i
    rw [mem_filter, restrict_apply]
    by_cases hi : i ∈ clusterAt r F l
    · simp [hi, ne_zero_of_mem_clusterAt hi]
    · simp [hi]
  have h3 : ∑ i, φ i (restrict (clusterAt r F l) l i) = ∑ i ∈ clusterAt r F l, φ i (l i) := by
    rw [← sum_subset (subset_univ (clusterAt r F l)) fun i _ hi ↦ by
      rw [restrict_apply, ite_eq_right hi, h.map_zero]]
    exact sum_congr rfl fun i hi ↦ by rw [restrict_apply, ite_eq_left hi]
  rwa [h2, h3] at h1

/-- **The probability of a local excitation in the ground state.** Let `Ω` be a normalized ground
state on `S`. Let `r` be a symmetric relation between neighbouring sites, every site with at most
`z - 1` neighbours, such that the configurations that occur are closed under the restriction to a
set of sites `B` with no excited neighbours in and outside `B`. Let the energy of a configuration
be at least `Δ` times the number of excited sites, and let every site occur in at most `n` terms.
If `2 n z v < Δ`, the probability that the site `i` is excited is at most
`(2 n v / (Δ - 2 n z v))²`, whatever the number of sites. -/
theorem norm_sq_cut_excited_le (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (hd : ∀ x, d₀ ≤ 𝓗.diag x) (hv : 0 ≤ v) (hr : ∀ i i', r i i' → r i' i)
    (hz : ∀ i, ∃ N : Finset I, N.card ≤ z ∧ i ∈ N ∧ ∀ i', r i i' → i' ∈ N)
    (hn : ∀ i, (univ.filter fun k ↦ i ∈ p k).card ≤ n)
    (hQ : ∀ l B, Q l → (∀ i ∈ B, ∀ i' ∉ B, r i i' → l i = 0 ∨ l i' = 0) → Q (restrict B l))
    [DecidableEq G]
    (hsize : ∀ l, Q l → Δ * (univ.filter fun i ↦ l i ≠ 0).card ≤ ∑ i, φ i (l i))
    (hsmall : 2 * n * z * v < Δ) (hΩ1 : ‖Ω‖ = 1) (hΩS : ∀ x ∉ S, Ω x = 0)
    (hΩ : ∀ x, 𝓗.diag x * Ω x + hoppingPart 𝓗 Ω x = 𝓗.groundEnergy S * Ω x) (i : I) :
    ‖cut {x | j x i ≠ 0} Ω‖ ^ 2 ≤ (2 * n * v / (Δ - 2 * n * z * v)) ^ 2 := by
  set δ := Δ - 2 * n * z * v with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set P := ‖cut {x | j x i ≠ 0} Ω‖ ^ 2 with hP
  have hsΩ := summable_norm_sq Ω
  have key : ∀ t : ℝ, 0 < t → P * (δ - n * v / t) ≤ n * v * t * (1 - P) := fun t ht ↦ by
    set W : X → ℝ := fun x ↦ if j x i = 0 then -(n * v * t) else δ - n * v / t with hW
    have hWs : Summable fun x ↦ W x * ‖Ω x‖ ^ 2 := by
      refine Summable.of_norm_bounded (hsΩ.mul_left (|-(n * v * t)| + |δ - n * v / t|)) fun x ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simp only [hW]
      split_ifs
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    have h1 := tsum_mul_norm_sq_nonpos (W := W) (fun y hy ↦
      h.site_weight_le_energy hd hv hr hz hn hQ i (u := fun _ ↦ δ) (fun l hl hl0 ↦ by
        have h2 := h.mul_card_le_sum (r := r) (F := {i}) hQ hsize hl
        have h3 : (1 : ℝ) ≤ (clusterAt r {i} l).card := by
          exact_mod_cast card_pos.2 ⟨i, mem_clusterAt_of_mem (mem_singleton_self i) hl0⟩
        rw [hδ] at hδ0 ⊢
        nlinarith) ht hy) hΩ1 hΩS hΩ hWs
    have h3 : ∑' x, W x * ‖Ω x‖ ^ 2 = P * (δ - n * v / t) - n * v * t * (1 - P) := by
      have h4 : ∀ x, W x * ‖Ω x‖ ^ 2 = -(n * v * t) * ‖Ω x‖ ^ 2 + (δ - n * v / t + n * v * t) *
          {x | j x i ≠ 0}.indicator (fun x ↦ ‖Ω x‖ ^ 2) x := fun x ↦ by
        by_cases hx : j x i = 0
        · rw [Set.indicator_of_notMem (by simpa using hx), mul_zero, add_zero]
          simp only [hW, ite_eq_left hx]
        · rw [Set.indicator_of_mem (by simpa using hx)]
          simp only [hW, ite_eq_right hx]
          ring
      rw [tsum_congr h4, (hsΩ.mul_left _).tsum_add ((hsΩ.indicator _).mul_left _), tsum_mul_left,
        tsum_mul_left, tsum_norm_sq, hΩ1, ← norm_cut_sq]
      ring
    linarith
  have hP0 : 0 ≤ P := sq_nonneg _
  have hn0 : 0 ≤ n * v := by positivity
  rcases hn0.eq_or_lt with h1 | h1
  · have h2 := key 1 one_pos
    rw [← h1, zero_div, sub_zero, zero_mul, zero_mul] at h2
    have h3 : P ≤ 0 := by nlinarith
    exact h3.trans (sq_nonneg _)
  · set ε := 2 * n * v / δ with hε
    have hε0 : 0 < ε := div_pos (by linarith) hδ0
    have h2 := key ε hε0
    have h4 : n * v = ε * δ / 2 := by
      rw [hε]
      field_simp
    have h3 : n * v / ε = δ / 2 := by
      rw [div_eq_iff hε0.ne', h4]
      ring
    rw [h3, h4] at h2
    have h5 : P * (δ / 2) ≤ ε ^ 2 * (δ / 2) := by nlinarith [mul_nonneg (sq_nonneg ε) hP0]
    exact le_of_mul_le_mul_right h5 (by linarith)

/-- **The energy of a local excitation in the ground state**: under the conditions of
`LGT.FluxTail.IsLocalShiftSystem.norm_sq_cut_excited_le`, and if the energies `φ_i` are nonnegative,
the mean value of `φ_i(l_i)` is at most `Δ (2 n v / (Δ - 2 n z v))²`. -/
theorem tsum_energy_site_le (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (hd : ∀ x, d₀ ≤ 𝓗.diag x) (hv : 0 ≤ v) (hr : ∀ i i', r i i' → r i' i)
    (hz : ∀ i, ∃ N : Finset I, N.card ≤ z ∧ i ∈ N ∧ ∀ i', r i i' → i' ∈ N)
    (hn : ∀ i, (univ.filter fun k ↦ i ∈ p k).card ≤ n)
    (hQ : ∀ l B, Q l → (∀ i ∈ B, ∀ i' ∉ B, r i i' → l i = 0 ∨ l i' = 0) → Q (restrict B l))
    [DecidableEq G]
    (hsize : ∀ l, Q l → Δ * (univ.filter fun i ↦ l i ≠ 0).card ≤ ∑ i, φ i (l i))
    (hφ : ∀ i z, 0 ≤ φ i z) (hsmall : 2 * n * z * v < Δ) (hΩ1 : ‖Ω‖ = 1)
    (hΩS : ∀ x ∉ S, Ω x = 0)
    (hΩ : ∀ x, 𝓗.diag x * Ω x + hoppingPart 𝓗 Ω x = 𝓗.groundEnergy S * Ω x) (i : I) :
    (Summable fun x ↦ φ i (j x i) * ‖Ω x‖ ^ 2) ∧
      ∑' x, φ i (j x i) * ‖Ω x‖ ^ 2 ≤ Δ * (2 * n * v / (Δ - 2 * n * z * v)) ^ 2 := by
  have hP := h.norm_sq_cut_excited_le hd hv hr hz hn hQ hsize hsmall hΩ1 hΩS hΩ i
  set δ := Δ - 2 * n * z * v with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hΔ : 0 < Δ := lt_of_le_of_lt (by positivity) hsmall
  set P := ‖cut {x | j x i ≠ 0} Ω‖ ^ 2 with hP'
  have hP0 : 0 ≤ P := sq_nonneg _
  have hsΩ := summable_norm_sq Ω
  have hds := summable_diag_of_apply_eq (d := 𝓗.diag) (T := hoppingPart 𝓗)
    (z := (𝓗.groundEnergy S : ℂ)) hΩ
  have hφs : Summable fun x ↦ φ i (j x i) * ‖Ω x‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hφ _ _) (sq_nonneg _)) (fun x ↦ ?_)
      (hds.sub (hsΩ.mul_left c₀))
    by_cases hx : x ∈ S
    · rw [← sub_mul, h.diag x hx, add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun i ↦ φ i (j x i))
        (fun i _ ↦ hφ i _) (mem_univ i)) (sq_nonneg _)
    · simp [hΩS x hx]
  refine ⟨hφs, ?_⟩
  set ρ := δ / Δ with hρ
  have hρ0 : 0 < ρ := div_pos hδ0 hΔ
  have key : ∀ t : ℝ, 0 < t →
      ρ * ∑' x, φ i (j x i) * ‖Ω x‖ ^ 2 ≤ n * v / t * P + n * v * t := fun t ht ↦ by
    set W : X → ℝ := fun x ↦ if j x i = 0 then -(n * v * t) else ρ * φ i (j x i) - n * v / t with hW
    have h4 : ∀ x, W x * ‖Ω x‖ ^ 2 = ρ * (φ i (j x i) * ‖Ω x‖ ^ 2) - n * v * t * ‖Ω x‖ ^ 2 +
        (n * v * t - n * v / t) * {x | j x i ≠ 0}.indicator (fun x ↦ ‖Ω x‖ ^ 2) x := fun x ↦ by
      by_cases hx : j x i = 0
      · rw [Set.indicator_of_notMem (by simpa using hx), hx, h.map_zero]
        simp only [hW, ite_eq_left hx]
        ring
      · rw [Set.indicator_of_mem (by simpa using hx)]
        simp only [hW, ite_eq_right hx]
        ring
    have hs1 := hφs.mul_left ρ
    have hs2 := hsΩ.mul_left (n * v * t)
    have hs3 := (hsΩ.indicator {x | j x i ≠ 0}).mul_left (n * v * t - n * v / t)
    have h1 := tsum_mul_norm_sq_nonpos (W := W) (fun y hy ↦
      h.site_weight_le_energy hd hv hr hz hn hQ i (u := fun g ↦ ρ * φ i g) (fun l hl hl0 ↦ by
        have h2 := h.mul_card_le_sum (r := r) (F := {i}) hQ hsize hl
        have h3 := single_le_sum (f := fun i ↦ φ i (l i)) (fun i _ ↦ hφ i _)
          (mem_clusterAt_of_mem (r := r) (mem_singleton_self i) hl0)
        have h5 := mul_le_mul_of_nonneg_left h3 hρ0.le
        refine h5.trans ?_
        have h6 : ρ = 1 - 2 * n * z * v / Δ := by
          rw [hρ, hδ]
          field_simp
        have h7 : 2 * n * z * v * (clusterAt r {i} l).card ≤
            2 * n * z * v / Δ * ∑ i ∈ clusterAt r {i} l, φ i (l i) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hΔ]
          have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * n * z * v)
          linarith
        rw [h6]
        linarith) ht hy) hΩ1 hΩS hΩ (((hs1.sub hs2).add hs3).congr fun x ↦ (h4 x).symm)
    rw [tsum_congr h4, (hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left,
      tsum_mul_left, tsum_norm_sq, hΩ1, ← norm_cut_sq, ← hP'] at h1
    have h5 : 0 ≤ n * v * t * P := by positivity
    linarith
  have hn0 : 0 ≤ n * v := by positivity
  have hfin : ρ * ∑' x, φ i (j x i) * ‖Ω x‖ ^ 2 ≤ ρ * (Δ * (2 * n * v / δ) ^ 2) := by
    rcases hn0.eq_or_lt with h1 | h1
    · have h2 := key 1 one_pos
      rw [← h1, zero_div, zero_mul, zero_mul, add_zero] at h2
      exact h2.trans (by positivity)
    · set ε := 2 * n * v / δ with hε
      have hε0 : 0 < ε := div_pos (by linarith) hδ0
      have h4 : n * v = ε * δ / 2 := by
        rw [hε]
        field_simp
      have h3 : n * v / ε = δ / 2 := by
        rw [div_eq_iff hε0.ne', h4]
        ring
      have h2 := key ε hε0
      rw [h3, h4] at h2
      have h5 : ρ * (Δ * ε ^ 2) = δ * ε ^ 2 := by
        rw [hρ]
        field_simp
      rw [h5]
      nlinarith
  exact le_of_mul_le_mul_left hfin hρ0

end GroundState

end IsLocalShiftSystem

end FluxTail

end LGT
