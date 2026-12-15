/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DivergenceFree
import Mathlib.Tactic.Abel

/-!
# Decomposition of an integer flux into closed paths and strings

Every integer flux `l : E → ℤ` on the links of a finite lattice is a sum of flows of paths that
follow it: closed paths, and open paths (strings) from a vertex where the divergence of `l` is
positive to one where it is negative. The decomposition is conformal: every path follows each of
its links once and in the direction of the flux on it, so no cancellation occurs and
`Σ_paths |flow_e| = |l_e|` on every link. A divergence-free flux is a sum of flows of closed
paths only.

The proof extracts one path at a time. Following the flux from a vertex of positive divergence
(or from any link carrying flux, when there is none) either returns to a vertex already visited,
closing a cycle, or stops at a vertex that no flux leaves, which has negative divergence.
Subtracting the flow of the path lowers `Σ_e |l_e|` by its length.

In the flux basis of a `U(1)` gauge theory, the divergence of the flux is the electric part of
the Gauss law. A gauge-invariant operator changes the flux by a divergence-free amount (without
matter), or by one whose divergence is the change of the charges (with matter); this file shows
that such a change is made by Wilson loops and by strings whose ends carry the charges.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 749–760 (Gauss law
`G_n = div_n L - Q_n` in the flux basis) and lines 807–812: "the only two possibilities of
contracting gauge invariant operators are traces of products of group elements along closed
loops, or along open loops, bounded by two fermionic operators on the edges". The source asserts
this; the flow decomposition proving it is the classical one of network flows and is ours here.

## Main definitions

* `LGT.Lattice.divergence` — the flux leaving a vertex minus the flux entering it.
* `LGT.Lattice.Path.FollowsFlux` — a path following each of its links once, in the direction of
  the flux on it.

## Main results

* `LGT.Lattice.exists_followsFlux` — a nonzero flux contains a closed path following it, or a
  string following it from a vertex of positive divergence to one of negative divergence.
* `LGT.Lattice.flow_induction` — induction on fluxes by subtracting such paths.
* `LGT.Lattice.exists_eq_sum_flow` — **every integer flux is a conformal sum of flows of closed
  paths and of strings between vertices of opposite divergence**.
* `LGT.Lattice.IsDivergenceFree.exists_eq_sum_flow` — **every divergence-free integer flux is a
  conformal sum of flows of closed paths**.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E)

section Divergence

variable [DecidableEq V] [Fintype E]

/-- The divergence of an integer flux at a vertex: the flux leaving it minus the flux entering
it. In the flux basis it is the electric part of the Gauss law, `div_n L` of arXiv:1503.02312v2,
lines 749–752. -/
def divergence (l : E → ℤ) (v : V) : ℤ :=
  (∑ e, if Λ.src e = v then l e else 0) - ∑ e, if Λ.dst e = v then l e else 0

variable {Λ}

theorem isDivergenceFree_iff_divergence_eq_zero {l : E → ℤ} :
    Λ.IsDivergenceFree l ↔ ∀ v, Λ.divergence l v = 0 :=
  Iff.rfl

theorem sum_ite_add (P : E → Prop) [DecidablePred P] (l k : E → ℤ) :
    (∑ e, if P e then (l + k) e else 0) =
      (∑ e, if P e then l e else 0) + ∑ e, if P e then k e else 0 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

theorem sum_ite_sub (P : E → Prop) [DecidablePred P] (l k : E → ℤ) :
    (∑ e, if P e then (l - k) e else 0) =
      (∑ e, if P e then l e else 0) - ∑ e, if P e then k e else 0 := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

/-- The divergence is additive. -/
theorem divergence_add (l k : E → ℤ) (v : V) :
    Λ.divergence (l + k) v = Λ.divergence l v + Λ.divergence k v := by
  simp only [divergence, sum_ite_add]
  ring

theorem divergence_sub (l k : E → ℤ) (v : V) :
    Λ.divergence (l - k) v = Λ.divergence l v - Λ.divergence k v := by
  simp only [divergence, sum_ite_sub]
  ring

@[simp]
theorem divergence_zero (v : V) : Λ.divergence 0 v = 0 := by
  simp [divergence]

/-- The divergence of the flow of a path: one at its start, minus one at its end. -/
theorem Path.divergence_flow [DecidableEq E] {x y : V} (p : Λ.Path x y) (v : V) :
    Λ.divergence p.flow v = (if x = v then 1 else 0) - if y = v then 1 else 0 :=
  p.div_flow v

/-- The divergences of a flux sum to zero over all vertices. -/
theorem sum_divergence [Fintype V] (l : E → ℤ) : ∑ v, Λ.divergence l v = 0 := by
  simp only [divergence, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun v e ↦ if Λ.dst e = v then l e else 0)]
  simp

/-- A vertex that no flux step leaves has nonpositive divergence. -/
theorem divergence_nonpos_of_forall_not_isFluxStep {l : E → ℤ} {v : V}
    (h : ∀ w e, ¬ Λ.IsFluxStep l v w e) : Λ.divergence l v ≤ 0 := by
  have hS : (∑ e', if Λ.src e' = v then l e' else 0) ≤ 0 :=
    Finset.sum_nonpos fun e' _ ↦ by
      split_ifs with h1
      · exact not_lt.mp fun h2 ↦ h _ e' (Or.inl ⟨h1, rfl, h2⟩)
      · exact le_rfl
  have hD : 0 ≤ ∑ e', if Λ.dst e' = v then l e' else 0 :=
    Finset.sum_nonneg fun e' _ ↦ by
      split_ifs with h1
      · exact not_lt.mp fun h2 ↦ h _ e' (Or.inr ⟨h1, rfl, h2⟩)
      · exact le_rfl
  rw [divergence]
  omega

/-- A vertex reached by a flux step and left by none has negative divergence. -/
theorem divergence_neg_of_forall_not_isFluxStep {l : E → ℤ} {u v : V} {e : E}
    (he : Λ.IsFluxStep l u v e) (h : ∀ w e, ¬ Λ.IsFluxStep l v w e) :
    Λ.divergence l v < 0 := by
  have hs : ∀ e', Λ.src e' = v → l e' ≤ 0 := fun e' h1 ↦
    not_lt.mp fun h2 ↦ h _ e' (Or.inl ⟨h1, rfl, h2⟩)
  have hd : ∀ e', Λ.dst e' = v → 0 ≤ l e' := fun e' h1 ↦
    not_lt.mp fun h2 ↦ h _ e' (Or.inr ⟨h1, rfl, h2⟩)
  have hS : (∑ e', if Λ.src e' = v then l e' else 0) ≤ 0 :=
    Finset.sum_nonpos fun e' _ ↦ by split_ifs with h1 <;> simp [hs e', h1]
  have hD : 0 ≤ ∑ e', if Λ.dst e' = v then l e' else 0 :=
    Finset.sum_nonneg fun e' _ ↦ by split_ifs with h1 <;> simp [hd e', h1]
  rw [divergence]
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

end Divergence

section Follow

variable {Λ} [DecidableEq E]

/-- **A path following the flux `l`**: it uses no link twice, only links carrying flux, and each
in the direction of the flux on it, so that its flow is the sign of `l` on the links it uses and
zero elsewhere. -/
structure Path.FollowsFlux (l : E → ℤ) {x y : V} (p : Λ.Path x y) : Prop where
  card_links : p.links.card = p.length
  ne_zero : ∀ e ∈ p.links, l e ≠ 0
  flow_eq : ∀ e, p.flow e = if e ∈ p.links then (l e).sign else 0

/-- On every link, `|l_e| = |flow_e| + |l_e - flow_e|` for the flow of a path following `l`: the
path takes one unit of flux off every link it uses. -/
theorem Path.FollowsFlux.abs_eq {l : E → ℤ} {x y : V} {p : Λ.Path x y} (hp : p.FollowsFlux l)
    (e : E) : |l e| = |p.flow e| + |(l - p.flow) e| := by
  rw [Pi.sub_apply, hp.flow_eq e]
  split_ifs with he
  · rcases lt_or_gt_of_ne (hp.ne_zero e he) with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      simp only [abs_eq_max_neg]
      omega
    · rw [Int.sign_eq_one_of_pos h]
      simp only [abs_eq_max_neg]
      omega
  · simp

/-- After the flow of a path following `l` is subtracted, the remaining flux has, on every link
where it is nonzero, the sign of `l`. -/
theorem Path.FollowsFlux.sign_sub {l : E → ℤ} {x y : V} {p : Λ.Path x y} (hp : p.FollowsFlux l)
    {e : E} (he : (l - p.flow) e ≠ 0) : ((l - p.flow) e).sign = (l e).sign ∧ l e ≠ 0 := by
  rw [Pi.sub_apply, hp.flow_eq e] at he ⊢
  rcases lt_trichotomy (l e) 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h] at he ⊢
    split_ifs at he ⊢ <;>
      exact ⟨Int.sign_eq_neg_one_of_neg (by omega), h.ne⟩
  · rw [h, Int.sign_zero] at he ⊢
    split_ifs at he ⊢ <;> simp at he
  · rw [Int.sign_eq_one_of_pos h] at he ⊢
    split_ifs at he ⊢ <;>
      exact ⟨Int.sign_eq_one_of_pos (by omega), h.ne'⟩

/-- A path following what remains of `l` after the flow of a path following `l` is subtracted
follows `l`. -/
theorem Path.FollowsFlux.of_sub {l : E → ℤ} {x y : V} {p : Λ.Path x y} (hp : p.FollowsFlux l)
    {a b : V} {c : Λ.Path a b} (hc : c.FollowsFlux (l - p.flow)) : c.FollowsFlux l where
  card_links := hc.card_links
  ne_zero e he := (hp.sign_sub (hc.ne_zero e he)).2
  flow_eq e := by
    rw [hc.flow_eq e]
    split_ifs with he
    · exact (hp.sign_sub (hc.ne_zero e he)).1
    · rfl

/-- A path of positive length following `l` lowers `Σ_e |l_e|`. -/
theorem Path.FollowsFlux.sum_natAbs_lt [Fintype E] {l : E → ℤ} {x y : V} {p : Λ.Path x y}
    (hp : p.FollowsFlux l) (hlen : 0 < p.length) :
    ∑ e, ((l - p.flow) e).natAbs < ∑ e, (l e).natAbs := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (hp.card_links ▸ hlen)
  have h : ∑ e, |(l - p.flow) e| < ∑ e, |l e| := by
    refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e, Finset.mem_univ e, ?_⟩
    · rw [hp.abs_eq e]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [hp.abs_eq e, hp.flow_eq e]
      simp only [he, ↓reduceIte]
      have := hp.ne_zero e he
      rcases lt_or_gt_of_ne this with h | h
      · rw [Int.sign_eq_neg_one_of_neg h]
        simp
      · rw [Int.sign_eq_one_of_pos h]
        simp
  simp only [← Int.natCast_natAbs, ← Nat.cast_sum] at h
  exact_mod_cast h

variable (Λ) [DecidableEq V]

omit [DecidableEq V] in
/-- One flux step out of every vertex left by one, as a way of prepending the step to paths
from its end. -/
theorem exists_prependStep (l : E → ℤ) (v : V) :
    ∃ (w : V) (f : ∀ y, Λ.Path w y → Λ.Path v y), (∃ w' e, Λ.IsFluxStep l v w' e) →
      ∃ e, Λ.IsFluxStep l v w e ∧ ∀ y (q : Λ.Path w y), (f y q).links = insert e q.links ∧
        (f y q).length = q.length + 1 ∧ (f y q).flow = Pi.single e (l e).sign + q.flow := by
  by_cases h : ∃ w' e, Λ.IsFluxStep l v w' e
  · obtain ⟨w, e', he'⟩ := h
    rcases he' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · subst h1 h2
      refine ⟨_, fun _ q ↦ .forward e' q, fun _ ↦
        ⟨e', Or.inl ⟨rfl, rfl, h3⟩, fun _ _ ↦ ⟨rfl, rfl, ?_⟩⟩⟩
      rw [Int.sign_eq_one_of_pos h3]
      rfl
    · subst h1 h2
      refine ⟨_, fun _ q ↦ .backward e' q, fun _ ↦
        ⟨e', Or.inr ⟨rfl, rfl, h3⟩, fun _ _ ↦ ⟨rfl, rfl, ?_⟩⟩⟩
      rw [Int.sign_eq_neg_one_of_neg h3, Pi.single_neg]
      rfl
  · exact ⟨v, fun _ q ↦ q, fun h' ↦ absurd h' h⟩

variable {Λ}

omit [DecidableEq V] in
/-- The walk along chosen flux steps through `n` distinct vertices, each left by a flux step,
follows the flux. -/
theorem iterateWalk_followsFlux {l : E → ℤ} (next : V → V)
    (pre : ∀ v y, Λ.Path (next v) y → Λ.Path v y)
    (hpre : ∀ v, (∃ w e, Λ.IsFluxStep l v w e) → ∃ e, Λ.IsFluxStep l v (next v) e ∧
      ∀ y (q : Λ.Path (next v) y), (pre v y q).links = insert e q.links ∧
        (pre v y q).length = q.length + 1 ∧ (pre v y q).flow = Pi.single e (l e).sign + q.flow) :
    ∀ n x, (∀ i < n, ∃ w e, Λ.IsFluxStep l (next^[i] x) w e) →
      (∀ i j, i < n → j < n → next^[i] x = next^[j] x → i = j) →
      (Path.iterateWalk next pre n x).length = n ∧
        (Path.iterateWalk next pre n x).FollowsFlux l ∧
        ∀ e ∈ (Path.iterateWalk next pre n x).links, ∃ k < n, ∃ w,
          Λ.IsFluxStep l (next^[k] x) w e := by
  intro n
  induction n with
  | zero =>
    intro x _ _
    refine ⟨rfl, ⟨rfl, by simp [Path.iterateWalk, Path.links], fun e ↦ ?_⟩, ?_⟩
    · simp [Path.iterateWalk, Path.links, Path.flow]
    · simp [Path.iterateWalk, Path.links]
  | succ n ih =>
    intro x hout hinj
    obtain ⟨e, he, hf⟩ := hpre x (hout 0 (by omega))
    obtain ⟨h1, hF, h3⟩ := ih (next x) (fun i hi ↦ hout (i + 1) (by omega)) fun i j hi hj h ↦ by
      have := hinj (i + 1) (j + 1) (by omega) (by omega) h
      omega
    set q := Path.iterateWalk next pre n (next x)
    obtain ⟨hlinks, hlen, hflow⟩ := hf _ q
    have hmem : e ∉ q.links := fun hm ↦ by
      obtain ⟨k, hk, w, hw⟩ := h3 e hm
      have := hinj 0 (k + 1) (by omega) (by omega) (he.eq_of_isFluxStep hw)
      omega
    have hF' : (pre x _ q).FollowsFlux l := by
      refine ⟨?_, ?_, fun e' ↦ ?_⟩
      · rw [hlinks, Finset.card_insert_of_notMem hmem, hF.card_links, hlen]
      · rw [hlinks]
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact he.ne_zero
        · exact hF.ne_zero e' he'
      · rw [hflow, Pi.add_apply, hF.flow_eq e', hlinks]
        by_cases h : e' = e
        · subst h
          simp [hmem]
        · simp [Finset.mem_insert, h]
    refine ⟨?_, hF', ?_⟩
    · change (pre x _ q).length = n + 1
      rw [hlen, h1]
    · change ∀ e' ∈ (pre x _ q).links, _
      rw [hlinks]
      intro e' he'
      rcases Finset.mem_insert.mp he' with rfl | he'
      · exact ⟨0, by omega, _, he⟩
      · obtain ⟨k, hk, w, hw⟩ := h3 e' he'
        exact ⟨k + 1, by omega, w, hw⟩

omit [DecidableEq E] [DecidableEq V] in
theorem exists_closed_of_eq {x z : V} (p : Λ.Path x z) (h : z = x)
    {P : ∀ {a b : V}, Λ.Path a b → Prop} (hp : P p) : ∃ q : Λ.Path x x, P q := by
  subst h
  exact ⟨p, hp⟩

variable [Fintype E]

/-- **Following the flux from a vertex it leaves** either closes a cycle following the flux, or
reaches a vertex of negative divergence along a path following the flux. -/
theorem exists_followsFlux_of_isFluxStep [Finite V] {l : E → ℤ} {x₀ w₀ : V} {e₀ : E}
    (h₀ : Λ.IsFluxStep l x₀ w₀ e₀) :
    (∃ (x : V) (p : Λ.Path x x), 0 < p.length ∧ p.FollowsFlux l) ∨
      ∃ (y : V) (p : Λ.Path x₀ y), 0 < p.length ∧ p.FollowsFlux l ∧ Λ.divergence l y < 0 := by
  classical
  choose next pre hpre using fun v ↦ Λ.exists_prependStep l v
  have hP : ∃ k, (∃ i < k, next^[i] x₀ = next^[k] x₀) ∨
      ¬ ∃ w e, Λ.IsFluxStep l (next^[k] x₀) w e := by
    obtain ⟨i, j, hij, hij'⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦ next^[k] x₀
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨j, Or.inl ⟨i, h, hij'⟩⟩
    · exact ⟨i, Or.inl ⟨j, h, hij'.symm⟩⟩
  obtain ⟨N, hN, hmin⟩ : ∃ N, ((∃ i < N, next^[i] x₀ = next^[N] x₀) ∨
      ¬ ∃ w e, Λ.IsFluxStep l (next^[N] x₀) w e) ∧
      ∀ k < N, ¬ ((∃ i < k, next^[i] x₀ = next^[k] x₀) ∨
        ¬ ∃ w e, Λ.IsFluxStep l (next^[k] x₀) w e) :=
    ⟨Nat.find hP, Nat.find_spec hP, fun k hk ↦ Nat.find_min hP hk⟩
  have hlt : ∀ k < N, (∃ w e, Λ.IsFluxStep l (next^[k] x₀) w e) ∧
      ∀ i < k, next^[i] x₀ ≠ next^[k] x₀ := fun k hk ↦ by
    have := hmin k hk
    rw [not_or, not_not] at this
    exact ⟨this.2, fun i hi h ↦ this.1 ⟨i, hi, h⟩⟩
  have hinj : ∀ i j, i < N → j < N → next^[i] x₀ = next^[j] x₀ → i = j := by
    intro i j hi hj h
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact absurd h ((hlt j hj).2 i hij)
    · rfl
    · exact absurd h.symm ((hlt i hi).2 j hij)
  have hN0 : N ≠ 0 := by
    rintro rfl
    rcases hN with ⟨i, hi, -⟩ | h
    · omega
    · exact h ⟨w₀, e₀, h₀⟩
  by_cases hrep : ∃ i < N, next^[i] x₀ = next^[N] x₀
  · obtain ⟨i, hi, heq⟩ := hrep
    left
    have hiter : ∀ m, next^[m] (next^[i] x₀) = next^[m + i] x₀ := fun m ↦
      (Function.iterate_add_apply next m i x₀).symm
    obtain ⟨h1, hF, -⟩ := iterateWalk_followsFlux next pre hpre (N - i) (next^[i] x₀)
      (fun j hj ↦ by rw [hiter]; exact (hlt _ (by omega)).1)
      (fun a b ha hb h ↦ by
        rw [hiter, hiter] at h
        have := hinj _ _ (by omega) (by omega) h
        omega)
    have hend : next^[N - i] (next^[i] x₀) = next^[i] x₀ := by
      rw [hiter, Nat.sub_add_cancel hi.le]
      exact heq.symm
    obtain ⟨q, hq⟩ := exists_closed_of_eq (Path.iterateWalk next pre (N - i) (next^[i] x₀)) hend
      (P := fun p ↦ 0 < p.length ∧ p.FollowsFlux l) ⟨by omega, hF⟩
    exact ⟨_, q, hq⟩
  · right
    have hout : ¬ ∃ w e, Λ.IsFluxStep l (next^[N] x₀) w e := hN.resolve_left hrep
    obtain ⟨h1, hF, -⟩ := iterateWalk_followsFlux next pre hpre N x₀
      (fun k hk ↦ (hlt k hk).1) hinj
    refine ⟨_, Path.iterateWalk next pre N x₀, by omega, hF, ?_⟩
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
    obtain ⟨e, he, -⟩ := hpre _ (hlt M (by omega)).1
    rw [← Function.iterate_succ_apply' next M x₀] at he
    exact divergence_neg_of_forall_not_isFluxStep he fun w e h ↦ hout ⟨w, e, h⟩

/-- **A nonzero flux contains a path following it** that is closed, or that runs from a vertex
of positive divergence to a vertex of negative divergence. -/
theorem exists_followsFlux [Finite V] {l : E → ℤ} (hl : l ≠ 0) :
    ∃ (x y : V) (p : Λ.Path x y), 0 < p.length ∧ p.FollowsFlux l ∧
      (x = y ∨ 0 < Λ.divergence l x ∧ Λ.divergence l y < 0) := by
  have := Fintype.ofFinite V
  by_cases hpos : ∃ v, 0 < Λ.divergence l v
  · obtain ⟨x₀, hx₀⟩ := hpos
    obtain ⟨w₀, e₀, h₀⟩ : ∃ w e, Λ.IsFluxStep l x₀ w e := by
      by_contra h
      push Not at h
      have := divergence_nonpos_of_forall_not_isFluxStep h
      omega
    rcases exists_followsFlux_of_isFluxStep h₀ with ⟨x, p, hp, hF⟩ | ⟨y, p, hp, hF, hy⟩
    · exact ⟨x, x, p, hp, hF, Or.inl rfl⟩
    · exact ⟨x₀, y, p, hp, hF, Or.inr ⟨hx₀, hy⟩⟩
  · push Not at hpos
    obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hl
    obtain ⟨x₀, w₀, h₀⟩ : ∃ x w, Λ.IsFluxStep l x w e₀ := by
      rcases lt_or_gt_of_ne he₀ with h | h
      · exact ⟨Λ.dst e₀, Λ.src e₀, Or.inr ⟨rfl, rfl, h⟩⟩
      · exact ⟨Λ.src e₀, Λ.dst e₀, Or.inl ⟨rfl, rfl, h⟩⟩
    rcases exists_followsFlux_of_isFluxStep h₀ with ⟨x, p, hp, hF⟩ | ⟨y, p, hp, hF, hy⟩
    · exact ⟨x, x, p, hp, hF, Or.inl rfl⟩
    · have hlt : ∑ v, Λ.divergence l v < ∑ _v : V, (0 : ℤ) :=
        Finset.sum_lt_sum (fun v _ ↦ hpos v) ⟨y, Finset.mem_univ y, hy⟩
      rw [sum_divergence, Finset.sum_const_zero] at hlt
      exact absurd hlt (lt_irrefl 0)

/-- **Induction on integer fluxes along paths following them.** A property of fluxes that holds
for zero, and holds for a flux `l` whenever it holds for `l` minus the flow of a closed path
following `l`, or of a string following `l` from a vertex of positive divergence to one of
negative divergence, holds for every flux. -/
theorem flow_induction [Finite V] {P : (E → ℤ) → Prop} (zero : P 0)
    (cycle : ∀ (l : E → ℤ) (x : V) (p : Λ.Path x x), 0 < p.length → p.FollowsFlux l →
      P (l - p.flow) → P l)
    (string : ∀ (l : E → ℤ) (x y : V) (p : Λ.Path x y), 0 < p.length → p.FollowsFlux l →
      0 < Λ.divergence l x → Λ.divergence l y < 0 → P (l - p.flow) → P l)
    (l : E → ℤ) : P l := by
  suffices h : ∀ n (l : E → ℤ), ∑ e, (l e).natAbs = n → P l from h _ l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn
    by_cases hl : l = 0
    · subst hl
      exact zero
    obtain ⟨x, y, p, hp, hF, hxy⟩ := exists_followsFlux (Λ := Λ) hl
    have hrec := ih _ (hn ▸ hF.sum_natAbs_lt hp) (l - p.flow) rfl
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact cycle l x p hp hF hrec
    · exact string l x y p hp hF hx hy hrec

variable (Λ)

/-- **Flow decomposition of an integer flux** on a finite lattice: the flux is the sum of the
flows of closed paths and of strings, each path following the flux. Every string runs from a
vertex of positive divergence to a vertex of negative divergence, and the decomposition has no
cancellation: `Σ_paths |flow_e| = |l_e|` on every link. -/
theorem exists_eq_sum_flow [Finite V] (l : E → ℤ) :
    ∃ (cs : List (Σ x : V, Λ.Path x x)) (ss : List (Σ x y : V, Λ.Path x y)),
      l = (cs.map fun c ↦ c.2.flow).sum + (ss.map fun s ↦ s.2.2.flow).sum ∧
      (∀ c ∈ cs, 0 < c.2.length ∧ c.2.FollowsFlux l) ∧
      (∀ s ∈ ss, 0 < s.2.2.length ∧ s.2.2.FollowsFlux l ∧
        0 < Λ.divergence l s.1 ∧ Λ.divergence l s.2.1 < 0) ∧
      ∀ e, (cs.map fun c ↦ |c.2.flow e|).sum + (ss.map fun s ↦ |s.2.2.flow e|).sum = |l e| := by
  refine flow_induction (Λ := Λ) (P := fun l ↦ ∃ (cs : List (Σ x : V, Λ.Path x x))
      (ss : List (Σ x y : V, Λ.Path x y)),
      l = (cs.map fun c ↦ c.2.flow).sum + (ss.map fun s ↦ s.2.2.flow).sum ∧
      (∀ c ∈ cs, 0 < c.2.length ∧ c.2.FollowsFlux l) ∧
      (∀ s ∈ ss, 0 < s.2.2.length ∧ s.2.2.FollowsFlux l ∧
        0 < Λ.divergence l s.1 ∧ Λ.divergence l s.2.1 < 0) ∧
      ∀ e, (cs.map fun c ↦ |c.2.flow e|).sum + (ss.map fun s ↦ |s.2.2.flow e|).sum = |l e|)
    ⟨[], [], by simp, by simp, by simp, by simp⟩ ?_ ?_ l
  · intro l x p hp hF ih
    obtain ⟨cs, ss, h1, h2, h3, h4⟩ := ih
    have hd : ∀ v, Λ.divergence (l - p.flow) v = Λ.divergence l v := fun v ↦ by
      rw [divergence_sub, p.divergence_flow]
      simp
    refine ⟨⟨x, p⟩ :: cs, ss, ?_, ?_, ?_, ?_⟩
    · calc l = p.flow + (l - p.flow) := by abel
        _ = _ := by rw [h1]; simp only [List.map_cons, List.sum_cons]; abel
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨hp, hF⟩
      · exact ⟨(h2 c hc).1, hF.of_sub (h2 c hc).2⟩
    · intro s hs
      obtain ⟨hs0, hs1, hs2, hs3⟩ := h3 s hs
      exact ⟨hs0, hF.of_sub hs1, by rw [← hd]; exact hs2, by rw [← hd]; exact hs3⟩
    · intro e
      simp only [List.map_cons, List.sum_cons]
      linarith [h4 e, hF.abs_eq e]
  · intro l x y p hp hF hx hy ih
    obtain ⟨cs, ss, h1, h2, h3, h4⟩ := ih
    have hxy : x ≠ y := by
      rintro rfl
      omega
    have key : ∀ v, (0 < Λ.divergence (l - p.flow) v → 0 < Λ.divergence l v) ∧
        (Λ.divergence (l - p.flow) v < 0 → Λ.divergence l v < 0) := by
      intro v
      rw [divergence_sub, p.divergence_flow]
      by_cases h1 : x = v
      · subst h1
        simp only [hxy.symm, ↓reduceIte]
        omega
      · by_cases h2 : y = v
        · subst h2
          simp only [h1, ↓reduceIte]
          omega
        · simp only [h1, h2, ↓reduceIte]
          omega
    refine ⟨cs, ⟨x, y, p⟩ :: ss, ?_, ?_, ?_, ?_⟩
    · calc l = p.flow + (l - p.flow) := by abel
        _ = _ := by rw [h1]; simp only [List.map_cons, List.sum_cons]; abel
    · intro c hc
      exact ⟨(h2 c hc).1, hF.of_sub (h2 c hc).2⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨hp, hF, hx, hy⟩
      · obtain ⟨hs0, hs1, hs2, hs3⟩ := h3 s hs
        exact ⟨hs0, hF.of_sub hs1, (key _).1 hs2, (key _).2 hs3⟩
    · intro e
      simp only [List.map_cons, List.sum_cons]
      linarith [h4 e, hF.abs_eq e]

/-- **Every divergence-free integer flux is a sum of flows of closed paths** following it, on a
finite lattice, with no cancellation: `Σ_paths |flow_e| = |l_e|` on every link. -/
theorem IsDivergenceFree.exists_eq_sum_flow [Finite V] {l : E → ℤ}
    (hl : Λ.IsDivergenceFree l) :
    ∃ cs : List (Σ x : V, Λ.Path x x), l = (cs.map fun c ↦ c.2.flow).sum ∧
      (∀ c ∈ cs, 0 < c.2.length ∧ c.2.FollowsFlux l) ∧
      ∀ e, (cs.map fun c ↦ |c.2.flow e|).sum = |l e| := by
  obtain ⟨cs, ss, h1, h2, h3, h4⟩ := Λ.exists_eq_sum_flow l
  cases ss with
  | nil => exact ⟨cs, by simpa using h1, h2, fun e ↦ by simpa using h4 e⟩
  | cons s ss =>
    have := (h3 s List.mem_cons_self).2.2.1
    rw [show Λ.divergence l s.1 = 0 from hl s.1] at this
    exact absurd this (lt_irrefl 0)

end Follow

end Lattice

end LGT
