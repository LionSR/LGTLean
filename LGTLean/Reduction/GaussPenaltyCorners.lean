/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GaussPenaltySquareTorus

/-!
# Pairs of links that share a vertex, and corners of plaquettes

On a finite lattice without loops and parallel links, two distinct links share at most one vertex.
Sums over the ordered pairs of links that share a vertex are sums over the vertices, and sums over
the ordered pairs of links at a corner of a plaquette are sums over the plaquettes and their
corners. On the square lattice every link shares a vertex with six other links, and forms corners
with four of them.

Source: the connections of the links in Zohar, Cirac and Reznik, arXiv:1204.6574, lines 110–114
and 154–155.

## Main definitions

* `LGT.PenaltyLinks.Touch` — two distinct links share a vertex.
* `LGT.PenaltyLinks.Corner` — two links form a corner of a plaquette.
* `LGT.PenaltyLinks.IsSquareLattice` — the degrees of the square lattice.

## Main results

* `LGT.PenaltyLinks.sum_ends_mul_ends`, `LGT.PenaltyLinks.sum_corner`,
  `LGT.PenaltyLinks.sum_touch`, `LGT.PenaltyLinks.isSquareLattice_squareTorus`.
-/

namespace LGT

namespace PenaltyLinks

variable {V E S : Type*} [DecidableEq V] {Λ : Lattice V E}

/-- Two distinct links share a vertex. -/
def Touch (Λ : Lattice V E) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, ends Λ e v ≠ 0 ∧ ends Λ f v ≠ 0

theorem touch_comm {e f : E} : Touch Λ e f ↔ Touch Λ f e :=
  and_congr ne_comm (exists_congr fun _ ↦ and_comm)

/-- Two links form a corner of a plaquette. -/
def Corner (link : S → Fin 4 → E) (e f : E) : Prop :=
  ∃ p i, (e = link p i ∧ f = link p (i + 1)) ∨ (e = link p (i + 1) ∧ f = link p i)

omit [DecidableEq V] in
theorem corner_comm {link : S → Fin 4 → E} {e f : E} : Corner link e f ↔ Corner link f e :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ or_comm.trans (or_congr and_comm and_comm)

theorem ends_eq_ite (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (e : E) (v : V) :
    ends Λ e v = if v = Λ.src e ∨ v = Λ.dst e then 1 else 0 := by
  rw [ends, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h1 : v = Λ.src e
  · subst h1
    simp [hΛ e]
  · simp [h1]

theorem sum_ends_mul [Fintype V] (e : E) (g : V → ℂ) :
    ∑ v, ends Λ e v * g v = g (Λ.src e) + g (Λ.dst e) := by
  simp [ends, add_mul, Finset.sum_add_distrib, Pi.single_apply]

/-- **The number of common vertices of two links.** -/
theorem sum_ends_mul_ends [Fintype V] [DecidableEq E] [∀ e f, Decidable (Touch Λ e f)]
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (hinj : Function.Injective (ends Λ)) (e f : E) :
    ∑ v, ends Λ e v * ends Λ f v =
      (if e = f then 2 else 0) + if Touch Λ e f then 1 else 0 := by
  rw [sum_ends_mul]
  by_cases h : e = f
  · subst h
    have h1 : ¬Touch Λ e e := fun h ↦ h.1 rfl
    rw [ends_eq_ite hΛ, ends_eq_ite hΛ]
    simp [h1]
    norm_num
  · rw [ite_eq_right h, zero_add]
    have key : ∀ v, ends Λ f v = if v = Λ.src f ∨ v = Λ.dst f then 1 else 0 := ends_eq_ite hΛ f
    have hv : ∀ v, ends Λ e v ≠ 0 ↔ v = Λ.src e ∨ v = Λ.dst e := fun v ↦ by
      rw [ends_eq_ite hΛ]
      exact ⟨fun h ↦ by_contra fun h' ↦ h (ite_eq_right h'), fun h ↦ by
        rw [ite_eq_left h]; exact one_ne_zero⟩
    have hw : ∀ v, ends Λ f v ≠ 0 ↔ v = Λ.src f ∨ v = Λ.dst f := fun v ↦ by
      rw [ends_eq_ite hΛ]
      exact ⟨fun h ↦ by_contra fun h' ↦ h (ite_eq_right h'), fun h ↦ by
        rw [ite_eq_left h]; exact one_ne_zero⟩
    by_cases h1 : Λ.src e = Λ.src f ∨ Λ.src e = Λ.dst f <;>
      by_cases h2 : Λ.dst e = Λ.src f ∨ Λ.dst e = Λ.dst f
    · refine absurd ((ends_injective_iff.mp hinj) e f ?_) h
      have := hΛ e
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) this
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
      · exact absurd (h1.trans h2.symm) this
    · have ht : Touch Λ e f := ⟨h, _, (hv _).mpr (Or.inl rfl), (hw _).mpr h1⟩
      rw [key, key, ite_eq_left h1, ite_eq_right h2, ite_eq_left ht, add_zero]
    · have ht : Touch Λ e f := ⟨h, _, (hv _).mpr (Or.inr rfl), (hw _).mpr h2⟩
      rw [key, key, ite_eq_right h1, ite_eq_left h2, ite_eq_left ht, zero_add]
    · have ht : ¬Touch Λ e f := by
        rintro ⟨_, v, h3, h4⟩
        rcases (hv v).mp h3 with rfl | rfl
        exacts [h1 ((hw _).mp h4), h2 ((hw _).mp h4)]
      rw [key, key, ite_eq_right h1, ite_eq_right h2, ite_eq_right ht, add_zero]

variable {link : S → Fin 4 → E} {vert : S → Fin 4 → V}

theorem corner_ne (h : IsPlaquettes Λ link vert) {e f : E} (hc : Corner link e f) : e ≠ f := by
  have h1 : ∀ i : Fin 4, i ≠ i + 1 := by decide
  obtain ⟨p, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hc
  exacts [(h.link_injective p).ne (h1 i), (h.link_injective p).ne (h1 i).symm]

/-- The links of a corner share a vertex. -/
theorem Corner.touch (h : IsPlaquettes Λ link vert) {e f : E} (hc : Corner link e f) :
    Touch Λ e f := by
  refine ⟨corner_ne h hc, ?_⟩
  have key : ∀ a b : V, (Pi.single a 1 + Pi.single b 1 : V → ℂ) a ≠ 0 ∧
      (Pi.single a 1 + Pi.single b 1 : V → ℂ) b ≠ 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      norm_num
    · simp [hab, Ne.symm hab]
  obtain ⟨p, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hc
  · refine ⟨vert p (i + 1), ?_, ?_⟩ <;> rw [h.ends_link]
    exacts [(key _ _).2, (key _ _).1]
  · refine ⟨vert p (i + 1), ?_, ?_⟩ <;> rw [h.ends_link]
    exacts [(key _ _).1, (key _ _).2]

/-- The ordered pair of links of a corner, in one of the two orders. -/
def cornerPair (link : S → Fin 4 → E) (k : (S × Fin 4) × Bool) : E × E :=
  if k.2 then (link k.1.1 (k.1.2 + 1), link k.1.1 k.1.2) else
    (link k.1.1 k.1.2, link k.1.1 (k.1.2 + 1))

theorem vert_ne (h : IsPlaquettes Λ link vert) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (p : S) (i : Fin 4) :
    vert p i ≠ vert p (i + 1) := by
  intro h1
  have h2 := h.ends_link p i
  rw [← h1] at h2
  have h3 := congrFun h2 (vert p i)
  rw [ends_eq_ite hΛ] at h3
  simp only [Pi.add_apply, Pi.single_eq_same] at h3
  split_ifs at h3 <;> norm_num at h3

/-- **A corner is determined by its ordered pair of links.** -/
theorem cornerPair_injective (h : IsPlaquettes Λ link vert) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hinj : Function.Injective (ends Λ)) : Function.Injective (cornerPair link) := by
  have hone : (1 : ℂ) ≠ 0 := one_ne_zero
  have htwo : ¬(1 + 1 : ℂ) = 0 := by norm_num
  have hsym : ∀ {a b c d : V}, (Pi.single a 1 + Pi.single b 1 : V → ℂ) =
      Pi.single c 1 + Pi.single d 1 → s(a, b) = s(c, d) := fun {a b c d} h1 ↦ by
    rw [Pi.single_add_single_eq_single_add_single hone hone] at h1
    simpa only [htwo, false_and, or_false, true_and, ← Sym2.eq_iff] using h1
  -- the ends of the two links determine the outer vertices
  have key : ∀ {a m b a' m' b' : V}, a ≠ m → s(a, m) ≠ s(m, b) → s(a, m) = s(a', m') →
      s(m, b) = s(m', b') → a = a' ∧ b = b' := by
    intro a m b a' m' b' h1 h2 h3 h4
    simp only [Sym2.eq_iff] at h2 h3 h4
    grind
  have hout : ∀ k : (S × Fin 4) × Bool, ∃ a m b, a ≠ m ∧ s(a, m) ≠ s(m, b) ∧
      ends Λ (cornerPair link k).1 = Pi.single a 1 + Pi.single m 1 ∧
      ends Λ (cornerPair link k).2 = Pi.single m 1 + Pi.single b 1 ∧
      a = vert k.1.1 (if k.2 then k.1.2 + 2 else k.1.2) ∧
      b = vert k.1.1 ((if k.2 then k.1.2 + 2 else k.1.2) + 2) := by
    rintro ⟨⟨p, i⟩, b⟩
    have h1 := h.ends_link p i
    have h2 := h.ends_link p (i + 1)
    have h3 := corner_ne h ⟨p, i, Or.inl ⟨rfl, rfl⟩⟩
    have h5 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
    have h6 : i + 2 + 2 = i := by rw [add_assoc]; exact add_zero i
    rw [h5] at h2
    have h4 : s(vert p i, vert p (i + 1)) ≠ s(vert p (i + 1), vert p (i + 2)) := fun h' ↦ h3 <|
      hinj <| by
        rw [h1, h2]
        rcases Sym2.eq_iff.mp h' with ⟨h7, h8⟩ | ⟨h7, h8⟩
        · rw [h7, ← h8]
        · rw [h7, add_comm]
    cases b
    · exact ⟨_, _, _, vert_ne h hΛ p i, h4, h1, h2, rfl, rfl⟩
    · refine ⟨vert p (i + 2), vert p (i + 1), vert p i, ?_, ?_, ?_, ?_, rfl, ?_⟩
      · exact h5 ▸ (vert_ne h hΛ p (i + 1)).symm
      · rw [Sym2.eq_swap, Sym2.eq_swap (a := vert p (i + 1)) (b := vert p i)]
        exact h4.symm
      · exact h2.trans (add_comm _ _)
      · exact h1.trans (add_comm _ _)
      · exact congrArg (vert p) h6.symm
  intro k k' hk
  obtain ⟨a, m, b, h1, h2, h3, h4, rfl, rfl⟩ := hout k
  obtain ⟨a', m', b', _, _, h3', h4', rfl, rfl⟩ := hout k'
  rw [hk] at h3 h4
  have h5 := key h1 h2 (hsym (h3.symm.trans h3')) (hsym (h4.symm.trans h4'))
  have h6 := h.diagonal_injective (a₁ := (k.1.1, if k.2 then k.1.2 + 2 else k.1.2))
    (a₂ := (k'.1.1, if k'.2 then k'.1.2 + 2 else k'.1.2)) (Prod.ext h5.1 h5.2)
  obtain ⟨⟨p, i⟩, c⟩ := k
  obtain ⟨⟨q, j⟩, d⟩ := k'
  obtain ⟨h7, h8⟩ := Prod.ext_iff.mp h6
  dsimp only at h7 h8
  subst h7
  have h9 : (if c then i + 1 else i) = if d then j + 1 else j :=
    h.link_injective p (by cases c <;> cases d <;> exact (Prod.ext_iff.mp hk).1)
  have h10 : ∀ (i j : Fin 4) (c d : Bool), (if c then i + 2 else i) = (if d then j + 2 else j) →
      (if c then i + 1 else i) = (if d then j + 1 else j) → i = j ∧ c = d := by decide
  obtain ⟨rfl, rfl⟩ := h10 i j c d h8 h9
  rfl

/-- **Sums over the ordered pairs of links at corners.** -/
theorem sum_corner [Fintype E] [Fintype S] [∀ e f, Decidable (Corner link e f)]
    (h : IsPlaquettes Λ link vert) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hinj : Function.Injective (ends Λ)) {M : Type*} [AddCommMonoid M] (F : E → E → M) :
    ∑ e, ∑ f, (if Corner link e f then F e f else 0) =
      ∑ p, ∑ i, (F (link p i) (link p (i + 1)) + F (link p (i + 1)) (link p i)) := by
  classical
  have h1 : (Finset.univ.filter fun x : E × E ↦ Corner link x.1 x.2) =
      Finset.univ.image (cornerPair link) := by
    ext ⟨e, f⟩
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, p, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      exacts [⟨((p, i), false), Finset.mem_univ _, (Prod.ext h1 h2).symm⟩,
        ⟨((p, i), true), Finset.mem_univ _, (Prod.ext h1 h2).symm⟩]
    · rintro ⟨⟨⟨p, i⟩, b⟩, _, hb⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      cases b
      · exact ⟨p, i, Or.inl ⟨(Prod.ext_iff.mp hb).1.symm, (Prod.ext_iff.mp hb).2.symm⟩⟩
      · exact ⟨p, i, Or.inr ⟨(Prod.ext_iff.mp hb).1.symm, (Prod.ext_iff.mp hb).2.symm⟩⟩
  rw [← Fintype.sum_prod_type' (f := fun e f ↦ if Corner link e f then F e f else 0),
    ← Finset.sum_filter, h1,
    Finset.sum_image fun _ _ _ _ h' ↦ cornerPair_injective h hΛ hinj h', Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- **The degrees of the square lattice**: four links at every vertex, two plaquettes at every
link. -/
structure IsSquareLattice [Fintype E] [Fintype S] (Λ : Lattice V E) (link : S → Fin 4 → E) :
    Prop where
  sum_ends : ∀ v, ∑ e, ends Λ e v = 4
  sum_link : ∀ g : E → ℕ, ∑ p, ∑ i, g (link p i) = 2 * ∑ e, g e

/-- Every link lies in two plaquettes. -/
theorem IsSquareLattice.sum_link_eq [Fintype E] [Fintype S] (hs : IsSquareLattice Λ link)
    {M : Type*} [AddCommMonoid M] (g : E → M) :
    ∑ p, ∑ i, g (link p i) = 2 • ∑ e, g e := by
  classical
  have h1 : ∀ e, ∑ p, ∑ i, (if link p i = e then 1 else 0) = 2 := fun e ↦ by
    rw [hs.sum_link fun f ↦ if f = e then 1 else 0]
    simp
  have h2 : ∀ p i, g (link p i) = ∑ e, (if link p i = e then 1 else 0) • g e := fun p i ↦ by
    simp
  simp only [h2]
  rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [← Finset.sum_smul, h1]

/-- Every link shares a vertex with six others. -/
theorem sum_touch [Finite V] [Fintype E] [Fintype S] [∀ e f, Decidable (Touch Λ e f)]
    (hs : IsSquareLattice Λ link) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hinj : Function.Injective (ends Λ)) (e : E) :
    ∑ f, (if Touch Λ e f then 1 else 0 : ℂ) = 6 := by
  classical
  have := Fintype.ofFinite V
  have h1 : ∑ f, ∑ v, ends Λ e v * ends Λ f v = 8 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hs.sum_ends]
    rw [sum_ends_mul e fun _ ↦ 4]
    norm_num
  simp only [sum_ends_mul_ends hΛ hinj, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h1
  linear_combination h1

theorem shift_fst {L : ℕ} (x : ZMod L × ZMod L) : (x.1 + 1, x.2) = x + (1, 0) :=
  Prod.ext rfl (add_zero _).symm

theorem shift_snd {L : ℕ} (x : ZMod L × ZMod L) : (x.1, x.2 + 1) = x + (0, 1) :=
  Prod.ext (add_zero _).symm rfl

/-- **The torus is a square lattice.** -/
theorem isSquareLattice_squareTorus {L : ℕ} [NeZero L] :
    IsSquareLattice (squareTorus L) squareLink where
  sum_ends v := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h0 : ∑ x : ZMod L × ZMod L, (Pi.single x 1 : ZMod L × ZMod L → ℂ) v = 1 := by
      simp [Pi.single_apply]
    have h1 : ∀ e : ZMod L × ZMod L, ∑ x : ZMod L × ZMod L, (Pi.single (x + e) 1 :
        ZMod L × ZMod L → ℂ) v = 1 := fun e ↦
      (Fintype.sum_equiv (Equiv.addRight e) _ (fun x ↦ (Pi.single x 1 :
        ZMod L × ZMod L → ℂ) v) fun _ ↦ rfl).trans h0
    have h2 : ∀ b, ∑ x : ZMod L × ZMod L, ends (squareTorus L) (x, b) v = 1 + 1 := fun b ↦ by
      simp only [ends, Pi.add_apply, Finset.sum_add_distrib]
      refine congrArg₂ _ h0 ?_
      cases b
      · exact (Finset.sum_congr rfl fun x _ ↦ by rw [shift_fst]).trans (h1 (1, 0))
      · exact (Finset.sum_congr rfl fun x _ ↦ by rw [shift_snd]).trans (h1 (0, 1))
    rw [Fintype.sum_bool, h2, h2]
    norm_num
  sum_link g := by
    have h1 : ∀ (e : ZMod L × ZMod L) (b : Bool),
        ∑ x : ZMod L × ZMod L, g (x + e, b) = ∑ x, g (x, b) := fun e b ↦
      Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ ↦ rfl
    have h2 : ∑ p : ZMod L × ZMod L, g ((p.1 + 1, p.2), true) = ∑ x, g (x, true) := by
      simp only [shift_fst, h1]
    have h3 : ∑ p : ZMod L × ZMod L, g ((p.1, p.2 + 1), false) = ∑ x, g (x, false) := by
      simp only [shift_snd, h1]
    have h4 : ∑ e, g e = ∑ x, g (x, true) + ∑ x, g (x, false) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      simp only [Fintype.sum_bool]
    simp only [Fin.sum_univ_four, Finset.sum_add_distrib, squareLink, Matrix.cons_val]
    rw [h2, h3, h4]
    ring

end PenaltyLinks

end LGT
