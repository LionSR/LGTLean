/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LinkSupport
import LGTLean.Gauge.WilsonAdjoint
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin

/-!
# Short routes through a connected lattice

The cube of a connected graph admits a spanning order. We need actual
routes, with a bound on how many updates can involve each physical link.
The construction opens two rooted tours, reverses the second, joins their
loose ends across the connecting link, and closes via that same link.

See M. Sekanina, *On an algorithm for ordering of graphs*, Canad. Math.
Bull. 14 (1971), pp. 221–224, DOI 10.4153/CMB-1971-037-7. The tree version
with edge counts is also stated in Balogh, Clemen and Dumitrescu,
*On a Traveling Salesman Problem for Points in the Unit Cube*, Lemma 2.2,
DOI 10.1007/s00453-024-01257-w.

**Scope restriction (routing corollary):** we prescribe only the starting
vertex. We bound the number of consecutive pairs using each link, without
counting directions separately. The lattice may have loops and parallel
links and need not have a given spanning tree. See
`docs/paper-gaps/phase_routing.tex`.
-/

noncomputable section

open Finset

namespace LGT.Lattice

variable {V E : Type*} {Λ : Lattice V E} {r t : V}
  {S T : Finset V}

section Construction

variable [DecidableEq V]

/-- Two rooted pieces are joined at their roots. -/
private inductive Built (Λ : Lattice V E) : Finset V → V → Prop
  | single (x : V) : Built Λ {x} x
  | join {S T : Finset V} {r t : V} (e : E) (he : Λ.Joins e r t)
      (hd : Disjoint S T) (a : Built Λ S r) (b : Built Λ T t) : Built Λ (S ∪ T) r

private theorem Built.root (h : Built Λ S r) : r ∈ S := by
  induction h with
  | single => simp
  | join _ _ _ _ _ ih _ => exact mem_union_left _ ih

private theorem Built.grow (h : Built Λ S r) {x y : V} {e : E}
    (hx : x ∈ S) (hy : y ∉ S) (he : Λ.Joins e x y) : Built Λ (insert y S) r := by
  induction h with
  | single v =>
    obtain rfl := mem_singleton.mp hx
    rw [← singleton_union, union_comm]
    exact Built.join e he (disjoint_singleton_right.mpr hy)
      (.single x) (.single y)
  | @join A B a b f hf hd hA hB ihA ihB =>
    rw [mem_union, not_or] at hy
    rcases mem_union.mp hx with hx | hx
    · rw [← insert_union]
      exact .join f hf (disjoint_insert_left.mpr ⟨hy.2, hd⟩) (ihA hx hy.1) hB
    · rw [← union_insert]
      exact .join f hf (disjoint_insert_right.mpr ⟨hy.1, hd⟩) hA (ihB hx hy.2)

omit [DecidableEq V] in
private theorem boundary {x y : V} (p : Λ.Path x y) (hx : x ∉ S) (hy : y ∈ S) :
    ∃ u ∈ S, ∃ v ∉ S, ∃ e, Λ.Joins e u v := by
  induction p with
  | nil => exact (hx hy).elim
  | forward e _ ih =>
    by_cases h : Λ.dst e ∈ S
    · exact ⟨_, h, _, hx, e, Or.inr ⟨rfl, rfl⟩⟩
    · exact ih h hy
  | backward e _ ih =>
    by_cases h : Λ.src e ∈ S
    · exact ⟨_, h, _, hx, e, Or.inl ⟨rfl, rfl⟩⟩
    · exact ih h hy

private theorem built_univ [Fintype V] (p : ∀ v, Λ.Path v r) : Built Λ univ r := by
  classical
  let s := (univ : Finset (Finset V)).filter fun A ↦ Built Λ A r
  obtain ⟨S, hS, hm⟩ := exists_max_image s card
    ⟨{r}, mem_filter.mpr ⟨mem_univ _, .single _⟩⟩
  have h := (mem_filter.mp hS).2
  suffices S = univ from this ▸ h
  apply eq_univ_of_forall
  intro x
  by_contra hx
  obtain ⟨u, hu, v, hv, e, he⟩ := boundary (p x) hx h.root
  have hi := hm (insert v S) (mem_filter.mpr ⟨mem_univ _, h.grow hu hv he⟩)
  rw [card_insert_of_notMem hv] at hi
  exact (Nat.not_succ_le_self _) hi

end Construction

section Tours

variable [DecidableEq E]

/-- A short route with a pointwise budget for the links it uses. -/
private def Route (Λ : Lattice V E) (x y : V) (n : ℕ) (c : E → ℕ) : Prop :=
  ∃ p : Λ.Path x y, p.length ≤ n ∧ ∀ e ∈ p.links, 0 < c e

private theorem Route.reverse {n : ℕ} {c : E → ℕ} (h : Route Λ r t n c) :
    Route Λ t r n c := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p.reverse, by rwa [Path.length_reverse], by rwa [Path.links_reverse]⟩

private theorem Route.append {n m : ℕ} {c d : E → ℕ} {u : V}
    (h : Route Λ r t n c) (g : Route Λ t u m d) : Route Λ r u (n + m) (fun e ↦ c e + d e) := by
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨q, hq, hq'⟩ := g
  refine ⟨p.append q, by rw [Path.length_append]; omega, fun e he ↦ ?_⟩
  rw [Path.links_append] at he
  rcases mem_union.mp he with he | he
  · exact Nat.add_pos_left (hp' e he) _
  · exact Nat.add_pos_right _ (hq' e he)

private theorem route_link {e : E} (he : Λ.Joins e r t) :
    Route Λ r t 1 (fun f ↦ if f = e then 1 else 0) := by
  obtain ⟨p, hp, hl⟩ := Path.exists_prepend he (.nil t)
  exact ⟨p, by simp [hl, Path.length], by simp [hp, Path.links]⟩

private structure Tour (Λ : Lattice V E) (S : Finset V) (r : V) where
  vertex : ℕ → V
  first : vertex 0 = r
  mem : ∀ i, i < #S → vertex i ∈ S
  inj : ∀ i j, i < #S → j < #S → vertex i = vertex j → i = j
  cost : ℕ → E → ℕ
  back : E → ℕ
  goes : ∀ i, i + 1 < #S → Route Λ (vertex i) (vertex (i + 1)) 3 (cost i)
  closes : Route Λ (vertex (#S - 1)) r 1 back
  usage : ∀ e, (∑ i ∈ range (#S - 1), cost i e) + back e ≤ 2
  inside : ∀ e, 0 < (∑ i ∈ range (#S - 1), cost i e) + back e → Λ.src e ∈ S ∧ Λ.dst e ∈ S

private def trivialTour (Λ : Lattice V E) (x : V) : Tour Λ {x} x where
  vertex _ := x
  first := rfl
  mem := by simp
  inj := by simp
  cost _ _ := 0
  back _ := 0
  goes := by simp
  closes := ⟨.nil _, by simp [Path.length], by simp [Path.links]⟩
  usage := by simp
  inside := by simp

private def splice (s t : ℕ) (a b : ℕ → ℕ) (c k : ℕ) :=
  if k < s then a k else if k = s then c else b (s + t - k)

private theorem sum_splice (s t : ℕ) (a b : ℕ → ℕ) (c : ℕ) :
    ∑ k ∈ range (s + t + 1), splice s t a b c k =
      (∑ k ∈ range s, a k) + c + ∑ k ∈ range t, b k := by
  rw [show s + t + 1 = s + 1 + t by omega, sum_range_add, sum_range_succ]
  congr 1
  · congr 1
    · exact sum_congr rfl fun k hk ↦ ite_eq_left (mem_range.mp hk)
    · simp [splice]
  · refine Eq.trans ?_ (sum_range_reflect b t)
    refine sum_congr rfl fun k _ ↦ ?_
    unfold splice
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    omega

variable [DecidableEq V]

private theorem join_usage (a : Tour Λ S r) (b : Tour Λ T t) {f : E} (hf : Λ.Joins f r t)
    (hs : r ∈ S) (ht : t ∈ T) (hd : Disjoint S T) (e : E) :
    let tot := (∑ i ∈ range (#S - 1), a.cost i e) + a.back e +
      ((∑ i ∈ range (#T - 1), b.cost i e) + b.back e) + 2 * (if e = f then 1 else 0)
    tot ≤ 2 ∧ (0 < tot → Λ.src e ∈ S ∪ T ∧ Λ.dst e ∈ S ∪ T) := by
  let A := (∑ i ∈ range (#S - 1), a.cost i e) + a.back e
  let B := (∑ i ∈ range (#T - 1), b.cost i e) + b.back e
  have hu : A ≤ 2 := a.usage e
  have hv : B ≤ 2 := b.usage e
  have ha : 0 < A → Λ.src e ∈ S ∧ Λ.dst e ∈ S := a.inside e
  have hb : 0 < B → Λ.src e ∈ T ∧ Λ.dst e ∈ T := b.inside e
  change A + B + 2 * (if e = f then 1 else 0) ≤ _ ∧
    (0 < A + B + 2 * (if e = f then 1 else 0) → _)
  by_cases he : e = f
  · subst f
    have hA : ¬0 < A := by
      intro h
      rcases hf with h' | h'
      · exact disjoint_left.mp hd (h'.2 ▸ (ha h).2) ht
      · exact disjoint_left.mp hd (h'.2 ▸ (ha h).1) ht
    have hB : ¬0 < B := by
      intro h
      rcases hf with h' | h'
      · exact disjoint_left.mp hd hs (h'.1 ▸ (hb h).1)
      · exact disjoint_left.mp hd hs (h'.1 ▸ (hb h).2)
    refine ⟨by split <;> omega, fun _ ↦ ?_⟩
    rcases hf with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩ <;> simp [h₁, h₂, hs, ht]
  · have hdis : ¬(0 < A ∧ 0 < B) := fun h ↦
      disjoint_left.mp hd (ha h.1).1 (hb h.2).1
    rw [ite_eq_right he]
    refine ⟨by omega, fun h ↦ ?_⟩
    by_cases h' : 0 < A
    · exact ⟨mem_union_left _ (ha h').1, mem_union_left _ (ha h').2⟩
    · have g : 0 < B := by omega
      exact ⟨mem_union_right _ (hb g).1, mem_union_right _ (hb g).2⟩

private theorem Tour.join (a : Tour Λ S r) (b : Tour Λ T t) {f : E} (hf : Λ.Joins f r t)
    (hs : r ∈ S) (ht : t ∈ T) (hd : Disjoint S T) : Nonempty (Tour Λ (S ∪ T) r) := by
  let s := #S - 1
  let u := #T - 1
  have hs' : #S = s + 1 := (Nat.sub_add_cancel (card_pos.mpr ⟨r, hs⟩)).symm
  have ht' : #T = u + 1 := (Nat.sub_add_cancel (card_pos.mpr ⟨t, ht⟩)).symm
  have hcard : #(S ∪ T) = s + u + 2 := by rw [card_union_of_disjoint hd]; omega
  let v (k : ℕ) := if k ≤ s then a.vertex k else b.vertex (s + u + 1 - k)
  let c (e : E) := if e = f then 1 else 0
  let w (k : ℕ) (e : E) :=
    splice s u (fun i ↦ a.cost i e) (fun i ↦ b.cost i e) (a.back e + c e + b.back e) k
  have hcost (e : E) :
      (∑ k ∈ range (#(S ∪ T) - 1), w k e) + c e ≤ 2 ∧
      (0 < (∑ k ∈ range (#(S ∪ T) - 1), w k e) + c e →
        Λ.src e ∈ S ∪ T ∧ Λ.dst e ∈ S ∪ T) := by
    have h := join_usage a b hf hs ht hd e
    unfold w
    rw [hcard, show s + u + 2 - 1 = s + u + 1 by omega, sum_splice]
    have heq : (∑ k ∈ range s, a.cost k e) + (a.back e + c e + b.back e) +
        (∑ k ∈ range u, b.cost k e) + c e =
        (∑ k ∈ range s, a.cost k e) + a.back e + ((∑ k ∈ range u, b.cost k e) + b.back e) +
          2 * c e := by omega
    rw [heq]
    exact h
  refine ⟨⟨v, by simp [v, a.first], ?_, ?_, w, c, ?_, ?_,
    fun e ↦ (hcost e).1, fun e ↦ (hcost e).2⟩⟩
  · intro i hi
    unfold v
    split
    · exact mem_union_left _ (a.mem i (by omega))
    · exact mem_union_right _ (b.mem _ (by omega))
  · intro i j hi hj he
    unfold v at he
    split at he <;> split at he
    · exact a.inj i j (by omega) (by omega) he
    · have hx := a.mem i (by omega)
      rw [he] at hx
      exact (disjoint_left.mp hd hx (b.mem _ (by omega))).elim
    · have hx := a.mem j (by omega)
      rw [← he] at hx
      exact (disjoint_left.mp hd hx (b.mem _ (by omega))).elim
    · have he' := b.inj _ _ (by omega) (by omega) he
      omega
  · intro k hk
    rcases lt_trichotomy k s with h | h | h
    · simpa only [v, w, splice, ite_eq_left h, ite_eq_left h.le,
        ite_eq_left (show k + 1 ≤ s from h)] using a.goes k (by omega)
    · subst k
      have he := (a.closes.append (route_link hf)).append b.closes.reverse
      simpa only [v, w, splice, lt_self_iff_false, ↓reduceIte, le_refl, Nat.not_succ_le_self,
        show s + u + 1 - (s + 1) = u by omega, c] using he
    · have he := (b.goes (s + u - k) (by omega)).reverse
      rw [show s + u - k + 1 = s + u + 1 - k by omega] at he
      simpa only [v, w, splice, ite_eq_right h.not_ge, ite_eq_right h.not_gt,
        ite_eq_right h.ne', ite_eq_right (show ¬ k + 1 ≤ s by omega), Nat.add_sub_add_right]
        using he
  · have he : v (#(S ∪ T) - 1) = t := by
      unfold v
      rw [ite_eq_right (by omega), show s + u + 1 - (#(S ∪ T) - 1) = 0 by omega, b.first]
    rw [he]
    exact (route_link hf).reverse

private theorem Built.tour (h : Built Λ S r) : Nonempty (Tour Λ S r) := by
  induction h with
  | single x => exact ⟨trivialTour _ x⟩
  | join _ he hd ha hb ia ib =>
    obtain ⟨a⟩ := ia
    obtain ⟨b⟩ := ib
    exact a.join b he ha.root hb.root hd

end Tours

variable [Fintype V] [DecidableEq E]

/-- An order of the vertices with a short physical path between each
successive pair. The last vertex is a neighbour of the first (or they
coincide in a one-vertex lattice). No link occurs in more than two paths,
including the closing path. -/
structure SpanningOrder (Λ : Lattice V E) where
  vertex : ℕ → V
  rank : V → ℕ
  lt : ∀ v, rank v < Fintype.card V
  vertex_rank : ∀ v, vertex (rank v) = v
  rank_vertex : ∀ k, k < Fintype.card V → rank (vertex k) = k
  step : ∀ k : Fin (Fintype.card V - 1), Λ.Path (vertex k.val) (vertex (k.val + 1))
  close : Λ.Path (vertex (Fintype.card V - 1)) (vertex 0)
  length : ∀ k, (step k).length ≤ 3
  close_length : close.length ≤ 1
  load : ∀ e, #{k | e ∈ (step k).links} + (if e ∈ close.links then 1 else 0) ≤ 2

namespace SpanningOrder

theorem injective (O : Λ.SpanningOrder) : Function.Injective O.rank :=
  Function.LeftInverse.injective O.vertex_rank

theorem congestion (O : Λ.SpanningOrder) (e : E) : #{k | e ∈ (O.step k).links} ≤ 2 :=
  le_trans (Nat.le_add_right _ _) (O.load e)

/-- Rooted routing version of the cube-of-a-tree lemma. The connectedness
witness has no length or congestion hypothesis. -/
theorem exists_of_paths (p : ∀ v, Λ.Path v r) :
    ∃ O : Λ.SpanningOrder, O.vertex 0 = r := by
  classical
  obtain ⟨a⟩ := (built_univ p).tour
  have hinj : Set.InjOn a.vertex (range (Fintype.card V)) := by
    intro i hi j hj he
    exact a.inj i j (by simpa using hi) (by simpa using hj) he
  have he : (range (Fintype.card V)).image a.vertex = univ :=
    eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_image_of_injOn hinj, card_range, card_univ])
  have hall (v : V) : ∃ k, k < Fintype.card V ∧ a.vertex k = v := by
    have hm : v ∈ (range (Fintype.card V)).image a.vertex := he.symm ▸ mem_univ v
    simpa using mem_image.mp hm
  choose rank hlt hvr using hall
  choose q hq hq' using fun k : Fin (Fintype.card V - 1) ↦
    a.goes k.val (by rw [card_univ]; omega)
  have hclose : Route Λ (a.vertex (Fintype.card V - 1)) (a.vertex 0) 1 a.back := by
    rw [a.first]
    simpa only [card_univ] using a.closes
  obtain ⟨c, hc, hc'⟩ := hclose
  refine ⟨⟨a.vertex, rank, hlt, hvr, ?_, q, c, hq, hc, ?_⟩, a.first⟩
  · exact fun k hk ↦ hinj (mem_range.mpr (hlt _)) (mem_range.mpr hk) (hvr _)
  · intro e
    have h := a.usage e
    rw [card_univ, ← Fin.sum_univ_eq_sum_range] at h
    rw [card_filter]
    refine le_trans (add_le_add (sum_le_sum fun k _ ↦ ?_) ?_) h
    · split
      · exact hq' k e ‹_›
      · exact Nat.zero_le _
    · split
      · exact hc' e ‹_›
      · exact Nat.zero_le _

end SpanningOrder

end LGT.Lattice
