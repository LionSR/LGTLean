/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Gauge.FluxTube
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Divergence-free integer fluxes

An integer flux `l : E → ℤ` on the links of a lattice is divergence free when at every vertex the
flux leaving it equals the flux entering it: the Gauss law of a `U(1)` theory without charges, in
the flux basis. In the strong-coupling limit the energy of such a flux is proportional to
`Σ_e l_e²`, and this file proves the combinatorial facts that bound it from below.

* `Σ_e l_e² ≥ Σ_e |l_e| ≥` the number of links carrying flux.
* No cut is crossed by exactly one link carrying flux: the net flux through a cut vanishes. In
  the language of graphs, the links carrying flux form a bridgeless subgraph. This holds for
  fluxes with values in any additive commutative group, such as `ZMod N` for `ℤ_N`, and the
  predicate `LGT.Lattice.IsDivergenceFree` is stated in that generality.
* A nonzero divergence-free flux contains a cycle: a closed path of positive length that follows
  no link twice and only links carrying flux. Following the flux from a link that carries it
  never stops, since the flux entering a vertex leaves it, and returns to a vertex already
  visited.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 1095–1135: the
strong-coupling vacuum carries no electric field, and every excited link raises the energy by the
Casimir, `g²/2` for compact QED; "in order to respect Gauss's law … the eigenstates of `H_E` …
will contain a flux line" (lines 1133–1135). The combinatorial statements here, which turn the
Gauss law into a lower bound on the number of excited links, are not spelled out there.

## Main definitions

* `LGT.Lattice.IsDivergenceFree` — the flux leaving every vertex equals the flux entering it.
* `LGT.Lattice.IsBridgeless` — every cut crossed by one link of a set is crossed by another.

## Main results

* `LGT.Lattice.card_support_le_sum_abs` — the number of links carrying flux is at most
  `Σ_e |l_e|`.
* `LGT.Lattice.Path.isDivergenceFree_flow` — the flow of a closed path is divergence free.
* `LGT.Lattice.IsDivergenceFree.isBridgeless` — the links carrying a divergence-free flux form a
  bridgeless set.
* `LGT.Lattice.IsDivergenceFree.exists_closed_path` — a nonzero divergence-free flux contains a
  cycle.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E)

/-- **A divergence-free flux**, with values in an additive commutative group `X`: at every
vertex the flux leaving it equals the flux entering it. For integer fluxes this is the Gauss law
without charges in the flux basis, arXiv:1503.02312v2, lines 1095–1104; for `X = ZMod N` it is
the `ℤ_N` Gauss law `G_n = 1` of lines 871–884. -/
def IsDivergenceFree [DecidableEq V] [Fintype E] {X : Type*} [AddCommGroup X] (l : E → X) :
    Prop :=
  ∀ v, Λ.divergence l v = 0

/-- **A bridgeless set of links**: every cut, the links with exactly one end in a set `A` of
vertices, that is crossed by one link of the set is crossed by another. This is the cut form of
the statement that no link of the set is a bridge of the subgraph the set forms. -/
def IsBridgeless (c : E → Prop) : Prop :=
  ∀ (A : V → Prop) (e : E), c e → ¬ (A (Λ.src e) ↔ A (Λ.dst e)) →
    ∃ e', e' ≠ e ∧ c e' ∧ ¬ (A (Λ.src e') ↔ A (Λ.dst e'))

open Finset

/-- **The number of links carrying flux is at most `Σ_e |l_e|`.** -/
theorem card_support_le_sum_abs [Fintype E] (l : E → ℤ) [DecidablePred fun e ↦ l e ≠ 0] :
    (#{e | l e ≠ 0} : ℤ) ≤ ∑ e, |l e| := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs with h
  · exact_mod_cast Int.one_le_abs h
  · simp

/-- The links carrying flux number at most `Σ_e l_e²`. -/
theorem card_support_le_sum_sq [Fintype E] (l : E → ℤ) [DecidablePred fun e ↦ l e ≠ 0] :
    (#{e | l e ≠ 0} : ℤ) ≤ ∑ e, l e ^ 2 :=
  (card_support_le_sum_abs l).trans (sum_abs_le_sum_sq l)

variable {Λ} [DecidableEq V] [Fintype E]

/-- A divergence-free flux paired with the gradient of any potential vanishes. -/
theorem IsDivergenceFree.sum_mul_sub_eq_zero [Finite V] {l : E → ℤ} (hl : Λ.IsDivergenceFree l)
    (φ : V → ℤ) : ∑ e, l e * (φ (Λ.src e) - φ (Λ.dst e)) = 0 := by
  have := Fintype.ofFinite V
  rw [← sum_potential_mul_div]
  exact Finset.sum_eq_zero fun v _ ↦ mul_eq_zero_of_right _ (hl v)

/-- **The links carrying a divergence-free flux form a bridgeless set**: the net flux through a
cut vanishes, so a cut crossed by one link carrying flux is crossed by another. -/
theorem IsDivergenceFree.isBridgeless [Finite V] {X : Type*} [AddCommGroup X] {l : E → X}
    (hl : Λ.IsDivergenceFree l) : Λ.IsBridgeless fun e ↦ l e ≠ 0 := by
  classical
  have := Fintype.ofFinite V
  intro A e he hA
  by_contra! h
  have hsum := sum_zsmul_divergence (Λ := Λ) l fun v ↦ if A v then 1 else 0
  rw [Finset.sum_eq_zero fun v _ ↦ by rw [hl v, smul_zero],
    Finset.sum_eq_single e (fun e' _ he' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ e) h)] at hsum
  · by_cases hs : A (Λ.src e) <;> by_cases hd : A (Λ.dst e) <;>
      simp only [hs, hd, ite_true, ite_false, not_true, not_false_eq_true, iff_true, true_iff,
        iff_self, sub_zero, zero_sub, one_smul, neg_smul] at hA hsum <;>
      first | exact he hsum.symm | exact he (neg_eq_zero.mp hsum.symm)
  · by_cases hl' : l e' = 0
    · rw [hl', smul_zero]
    · have hc := h e' he' hl'
      by_cases hs : A (Λ.src e') <;> by_cases hd : A (Λ.dst e') <;> simp_all

variable (Λ) in
/-- The link `e` goes from `v` to `w` in the direction of the flux `l`: forwards if the flux on
`e` is positive, backwards if it is negative. -/
def IsFluxStep (l : E → ℤ) (v w : V) (e : E) : Prop :=
  (Λ.src e = v ∧ Λ.dst e = w ∧ 0 < l e) ∨ (Λ.dst e = v ∧ Λ.src e = w ∧ l e < 0)

omit [DecidableEq V] [Fintype E] in
theorem IsFluxStep.ne_zero {l : E → ℤ} {v w : V} {e : E} (h : Λ.IsFluxStep l v w e) :
    l e ≠ 0 := by
  rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> omega

omit [DecidableEq V] [Fintype E] in
/-- Two flux steps along the same link start at the same vertex. -/
theorem IsFluxStep.eq_of_isFluxStep {l : E → ℤ} {v w v' w' : V} {e : E}
    (h : Λ.IsFluxStep l v w e) (h' : Λ.IsFluxStep l v' w' e) : v = v' := by
  rcases h with ⟨rfl, -, h⟩ | ⟨rfl, -, h⟩ <;> rcases h' with ⟨rfl, -, h'⟩ | ⟨rfl, -, h'⟩ <;>
    first | rfl | omega

/-- **The flux entering a vertex leaves it**: for a divergence-free flux, a vertex reached by a
flux step is left by a flux step. -/
theorem IsDivergenceFree.exists_isFluxStep {l : E → ℤ} (hl : Λ.IsDivergenceFree l) {u v : V}
    {e : E} (he : Λ.IsFluxStep l u v e) : ∃ w e', Λ.IsFluxStep l v w e' := by
  by_contra! h
  have hs : ∀ e', Λ.src e' = v → l e' ≤ 0 := fun e' h1 ↦
    not_lt.mp fun h2 ↦ h _ e' (Or.inl ⟨h1, rfl, h2⟩)
  have hd : ∀ e', Λ.dst e' = v → 0 ≤ l e' := fun e' h1 ↦
    not_lt.mp fun h2 ↦ h _ e' (Or.inr ⟨h1, rfl, h2⟩)
  have hS : (∑ e', if Λ.src e' = v then l e' else 0) ≤ 0 :=
    Finset.sum_nonpos fun e' _ ↦ by split_ifs with h1 <;> simp [hs e', h1]
  have hD : 0 ≤ ∑ e', if Λ.dst e' = v then l e' else 0 :=
    Finset.sum_nonneg fun e' _ ↦ by split_ifs with h1 <;> simp [hd e', h1]
  have hv := hl v
  rw [divergence] at hv
  rcases he with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · have : l e ≤ ∑ e', if Λ.dst e' = v then l e' else 0 := by
      have := Finset.single_le_sum (f := fun e' ↦ if Λ.dst e' = v then l e' else 0)
        (fun e' _ ↦ by split_ifs with h3 <;> simp [hd e', h3]) (Finset.mem_univ e)
      simpa [h1] using this
    omega
  · have : (∑ e', if Λ.src e' = v then l e' else 0) ≤ l e := by
      have := Finset.single_le_sum (f := fun e' ↦ -(if Λ.src e' = v then l e' else 0))
        (fun e' _ ↦ by split_ifs with h3 <;> simp [hs e', h3]) (Finset.mem_univ e)
      rw [Finset.sum_neg_distrib] at this
      simp only [h1, ite_true] at this
      omega
    omega

variable [DecidableEq E]

/-- **The flow of a closed path is divergence free.** -/
theorem Path.isDivergenceFree_flow {x : V} (p : Λ.Path x x) : Λ.IsDivergenceFree p.flow :=
  p.div_flow_loop

/-- One flux step out of every vertex reached by one, as a way of prepending the step to paths
from its end. -/
theorem IsDivergenceFree.exists_prepend {l : E → ℤ} (hl : Λ.IsDivergenceFree l) (v : V) :
    ∃ (w : V) (f : ∀ y, Λ.Path w y → Λ.Path v y), (∃ u e, Λ.IsFluxStep l u v e) →
      ∃ e, Λ.IsFluxStep l v w e ∧
        ∀ y (q : Λ.Path w y), (f y q).links = insert e q.links ∧ (f y q).length = q.length + 1 := by
  by_cases h : ∃ u e, Λ.IsFluxStep l u v e
  · obtain ⟨u, e, he⟩ := h
    obtain ⟨w, e', he'⟩ := hl.exists_isFluxStep he
    rcases he' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · subst h1 h2
      exact ⟨_, fun _ q ↦ .forward e' q, fun _ ↦
        ⟨e', Or.inl ⟨rfl, rfl, h3⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩
    · subst h1 h2
      exact ⟨_, fun _ q ↦ .backward e' q, fun _ ↦
        ⟨e', Or.inr ⟨rfl, rfl, h3⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩
  · exact ⟨v, fun _ q ↦ q, fun h' ↦ absurd h' h⟩

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- The path that follows `n` steps from `x`, each given by `pre` from the vertex `next` assigns
to its start. -/
def Path.iterateWalk (next : V → V) (pre : ∀ v y, Λ.Path (next v) y → Λ.Path v y) :
    (n : ℕ) → (x : V) → Λ.Path x (next^[n] x)
  | 0, x => .nil x
  | n + 1, x => pre x _ (Path.iterateWalk next pre n (next x))

omit [DecidableEq V] [Fintype E] in
theorem exists_eq_path {x z : V} (p : Λ.Path x z) (h : z = x) :
    ∃ q : Λ.Path x x, q.links = p.links ∧ q.length = p.length := by
  subst h
  exact ⟨p, rfl, rfl⟩

/-- **A nonzero divergence-free flux contains a cycle**: a closed path of positive length that
follows no link twice and only links carrying flux, each in the direction of its flux. -/
theorem IsDivergenceFree.exists_closed_path [Finite V] {l : E → ℤ} (hl : Λ.IsDivergenceFree l)
    (hne : ∃ e, l e ≠ 0) :
    ∃ (x : V) (p : Λ.Path x x), 0 < p.length ∧ p.links.card = p.length ∧
      ∀ e ∈ p.links, l e ≠ 0 := by
  choose next pre hpre using hl.exists_prepend
  -- A vertex reached by a flux step.
  let In : V → Prop := fun v ↦ ∃ u e, Λ.IsFluxStep l u v e
  have hnext : ∀ v, In v → In (next v) := fun v hv ↦ by
    obtain ⟨e, he, -⟩ := hpre v hv
    exact ⟨v, e, he⟩
  have hiter : ∀ k x, In x → In (next^[k] x) := fun k ↦ by
    induction k with
    | zero => exact fun _ hx ↦ hx
    | succ k ih => exact fun x hx ↦ ih (next x) (hnext x hx)
  -- The walk of `n` steps from a vertex whose first `n` iterates are distinct.
  have hwalk : ∀ n x, In x → (∀ i j, i < n → j < n → next^[i] x = next^[j] x → i = j) →
      (Path.iterateWalk next pre n x).length = n ∧
        (Path.iterateWalk next pre n x).links.card = n ∧
        ∀ e ∈ (Path.iterateWalk next pre n x).links, ∃ k < n, ∃ w,
          Λ.IsFluxStep l (next^[k] x) w e := by
    intro n
    induction n with
    | zero => exact fun x _ _ ↦ ⟨rfl, rfl, by simp [Path.iterateWalk, Path.links]⟩
    | succ n ih =>
      intro x hx hinj
      obtain ⟨e, he, hf⟩ := hpre x hx
      obtain ⟨h1, h2, h3⟩ := ih (next x) (hnext x hx) fun i j hi hj h ↦ by
        have := hinj (i + 1) (j + 1) (by omega) (by omega) h
        omega
      obtain ⟨hlinks, hlen⟩ := hf _ (Path.iterateWalk next pre n (next x))
      have hmem : e ∉ (Path.iterateWalk next pre n (next x)).links := fun hm ↦ by
        obtain ⟨k, hk, w, hw⟩ := h3 e hm
        have := hinj 0 (k + 1) (by omega) (by omega) (he.eq_of_isFluxStep hw)
        omega
      refine ⟨?_, ?_, ?_⟩
      · change (pre x _ (Path.iterateWalk next pre n (next x))).length = n + 1
        rw [hlen, h1]
      · change (pre x _ (Path.iterateWalk next pre n (next x))).links.card = n + 1
        rw [hlinks, Finset.card_insert_of_notMem hmem, h2]
      · change ∀ e' ∈ (pre x _ (Path.iterateWalk next pre n (next x))).links, _
        rw [hlinks]
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact ⟨0, by omega, _, he⟩
        · obtain ⟨k, hk, w, hw⟩ := h3 e' he'
          exact ⟨k + 1, by omega, w, hw⟩
  -- A vertex reached by a flux step, and a periodic point among its iterates.
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, In x₀ := by
    rcases lt_or_gt_of_ne he₀ with h | h
    · exact ⟨Λ.src e₀, Λ.dst e₀, e₀, Or.inr ⟨rfl, rfl, h⟩⟩
    · exact ⟨Λ.dst e₀, Λ.src e₀, e₀, Or.inl ⟨rfl, rfl, h⟩⟩
  obtain ⟨i, j, hij, hij'⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦ next^[k] x₀
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hij'.symm (by omega)
  set y := next^[i] x₀
  have hper : Function.IsPeriodicPt next (j - i) y := by
    change next^[j - i] (next^[i] x₀) = next^[i] x₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact hij'.symm
  have hm := hper.minimalPeriod_pos (by omega)
  obtain ⟨h1, h2, h3⟩ := hwalk (Function.minimalPeriod next y) y (hiter i x₀ hx₀)
    fun a b ha hb h ↦ Function.iterate_injOn_Iio_minimalPeriod ha hb h
  obtain ⟨q, hq1, hq2⟩ := exists_eq_path (Path.iterateWalk next pre _ y)
    (Function.iterate_minimalPeriod (f := next) (x := y))
  refine ⟨y, q, by omega, by rw [hq1, hq2, h1, h2], fun e he ↦ ?_⟩
  rw [hq1] at he
  obtain ⟨_, _, _, hw⟩ := h3 e he
  exact IsFluxStep.ne_zero hw

end Lattice

end LGT
