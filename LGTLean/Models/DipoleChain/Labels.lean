/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DipoleChain.Classification

/-!
# The statistically localized quantities label the fragments of the dipole-conserving chain

For the open spin-1 chain with the three-site terms `S⁺ (S⁻)² S⁺ + h.c.` (`H_3`), which connect
exactly the configurations of `Move`, arXiv:1910.06341v2 (`sliom_0220.tex`) calls a charge with the same sign as the next charge on its
left a **defect**, and finds these conserved quantities (line 730): the total charge and dipole
moment, the signs of the leftmost and the rightmost charge, the number and the signs of the
defects, and the dipole moment of every region between two successive defects, which includes the
defect on its left. It continues (line 732): "We have numerically confirmed that these integrals of
motion together *uniquely* label *all* the connected sectors of `H_3` in the local `S^z` basis."

This is proved here for every length (`mem_fragment_iff_label`): two configurations are in the same
fragment if and only if they have the same `label`. The label has the signs of the leftmost and
the rightmost charge, for each defect its sign and the dipole moment of the region on its left, and
the dipole moment of the last region. The other quantities of the list are functions of these. The
dipole moment is `∑ j s_j` with the sites counted from one; another origin changes the moment of a
region by a multiple of its charge, which the signs determine.

That every fragment has one canonical configuration, fixed by the charges and the dipole moments of
the regions, was argued before in arXiv:2108.10324v2 (`draft_fragmentation.tex`, lines 2670-2747),
which also counts the fragments. The proof here is a different one.

**Proof.** A move does not change the label, since it only acts on three successive sites
(`Move.label_eq`). For the other direction, the field takes two values in each region. Collect the
equal values of the field that are not separated by a value with which they do not commute into
groups. The signs in the label determine the values of the groups and their order, and the
dipole moments determine their sizes, one after the other (`groups`, `exists_openGroups`). So the
label determines the order of all values that do not commute, and `mem_fragment_iff` applies.
-/

open Finset Relation

namespace LGT.DipoleChain

variable {L : ℕ}

/-! ### The label -/

/-- The conserved quantities of a part of the chain that begins at the left end. -/
@[ext]
structure Label where
  /-- The sign of the leftmost charge, `0` if there is none. -/
  first : ℤ
  /-- The sign of the rightmost charge. -/
  last : ℤ
  /-- The sign of each defect, with the dipole moment of the region on its left. -/
  defects : List (ℤ × ℤ)
  /-- The dipole moment of the last region. -/
  moment : ℤ

/-- The label after one more site with the number `j` and the charge `q`. -/
def Label.next (S : Label) (j q : ℤ) : Label :=
  if q = 0 then S
  else if S.last = 0 then ⟨q, q, [], j * q⟩
  else if S.last = q then ⟨S.first, q, S.defects ++ [(q, S.moment)], j * q⟩
  else ⟨S.first, q, S.defects, S.moment + j * q⟩

/-- The label of the first `n` sites. -/
def labelUpTo (s : Fin L → SignType) : ℕ → Label
  | 0 => ⟨0, 0, [], 0⟩
  | n + 1 => (labelUpTo s n).next (n + 1) (charge s n)

/-- **The label of a configuration.** -/
def label (s : Fin L → SignType) : Label := labelUpTo s L

theorem Label.next_zero (S : Label) (j : ℤ) : S.next j 0 = S := by simp [Label.next]

/-- The four moves do not change the label. -/
theorem Label.next_move (S : Label) (j a c : ℤ) (ha : a = -1 ∨ a = 0) (hc : c = -1 ∨ c = 0) :
    ((S.next j a).next (j + 1) 1).next (j + 2) c =
      ((S.next j (a + 1)).next (j + 1) (-1)).next (j + 2) (c + 1) := by
  obtain ⟨f, l, D, m⟩ := S
  by_cases h0 : l = 0
  · subst h0
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> simp [Label.next] <;> ring
  by_cases h1 : l = 1
  · subst h1
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> simp [Label.next] <;> ring
  by_cases h2 : l = -1
  · subst h2
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> simp [Label.next] <;> ring
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> simp [Label.next, h0, h1, h2] <;> ring

theorem labelUpTo_eq_of_triple {s t : Fin L → SignType} {i : ℕ}
    (hout : ∀ j, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → charge t j = charge s j)
    (h0 : charge t i = charge s i + 1) (h1 : charge t (i + 1) = charge s (i + 1) - 2)
    (h2 : charge t (i + 2) = charge s (i + 2) + 1) (n : ℕ) (hn : i + 3 ≤ n) :
    labelUpTo t n = labelUpTo s n := by
  have hlow : ∀ j ≤ i, labelUpTo t j = labelUpTo s j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => rw [labelUpTo, labelUpTo, ih (by omega), hout j (by omega) (by omega) (by omega)]
  induction n, hn using Nat.le_induction with
  | base =>
    have b0 := charge_mem s i
    have b1 := charge_mem s (i + 1)
    have b2 := charge_mem s (i + 2)
    have c0 := charge_mem t i
    have c1 := charge_mem t (i + 1)
    have c2 := charge_mem t (i + 2)
    have h3 := Label.next_move (labelUpTo s i) (i + 1) (charge s i) (charge s (i + 2))
      (by omega) (by omega)
    simp only [labelUpTo, hlow i le_rfl, h0, h2, show charge s (i + 1) = 1 by omega,
      show charge t (i + 1) = -1 by omega]
    push_cast
    convert h3.symm using 2 <;> ring_nf
  | succ n hn ih => rw [labelUpTo, labelUpTo, ih, hout n (by omega) (by omega) (by omega)]

/-- **A move does not change the label.** -/
theorem Move.label_eq {s t : Fin L → SignType} (h : Move s t) : label t = label s := by
  obtain ⟨i, hi, hout, hc, hd⟩ := h
  have hd' : charge t (i + 1) + 2 * charge t (i + 2) =
      charge s (i + 1) + 2 * charge s (i + 2) := by linear_combination hd - i * hc
  have b0 := charge_mem s i
  have b1 := charge_mem s (i + 1)
  have c0 := charge_mem t i
  have c1 := charge_mem t (i + 1)
  have h3 : charge t i = charge s i ∨ charge t i = charge s i + 1 ∨
      charge s i = charge t i + 1 := by omega
  rcases h3 with h3 | h3 | h3
  · have : t = s := charge_injective (funext fun j ↦ by
      by_cases h1 : j = i
      · rw [h1, h3]
      by_cases h2 : j = i + 1
      · rw [h2]; omega
      by_cases h4 : j = i + 2
      · rw [h4]; omega
      exact hout j h1 h2 h4)
    rw [this]
  · exact labelUpTo_eq_of_triple hout h3 (by omega) (by omega) L hi
  · exact (labelUpTo_eq_of_triple (fun j a b c ↦ (hout j a b c).symm) h3 (by omega) (by omega)
      L hi).symm

/-! ### The groups of equal values -/

/-- The groups of equal values of the field that are complete at the beginning of a region, and the
data of this region. -/
structure Groups where
  /-- The sign of the charge at the beginning of the region. -/
  sign : ℤ
  /-- The value of the field before this charge. -/
  value : ℤ
  /-- The number of values in the complete groups. -/
  total : ℤ
  /-- The value and the size of each complete group. -/
  closed : List (ℤ × ℤ)

/-- The groups after one more defect with the sign `d.1`, where `d.2` is the dipole moment of the
region on its left. -/
def Groups.next (K : Groups) (d : ℤ × ℤ) : Groups :=
  if d.1 = K.sign then
    ⟨d.1, K.value + K.sign, K.sign * d.2, K.closed ++ [(K.value, K.sign * d.2 - K.total)]⟩
  else ⟨d.1, K.value, K.total - K.sign * d.2,
    K.closed ++ [(K.value + K.sign, -(K.sign * d.2))]⟩

/-- **The groups determined by a label.** -/
def groups (S : Label) : Groups := S.defects.foldl Groups.next ⟨S.first, 0, 0, []⟩

/-- The values of the field in the complete groups, one group after the other. -/
def Groups.values (K : Groups) : List ℤ :=
  K.closed.flatMap fun g ↦ List.replicate g.2.toNat g.1

theorem SameOrders.append {l m l' m' : List ℤ} (h : SameOrders l m) (h' : SameOrders l' m') :
    SameOrders (l ++ l') (m ++ m') := fun a b hab ↦ by
  rw [List.filter_append, List.filter_append, h a b hab, h' a b hab]

theorem sameOrders_refl (l : List ℤ) : SameOrders l l := fun _ _ _ ↦ rfl

/-- Copies of two values that commute can be exchanged. -/
theorem sameOrders_replicate {c d : ℤ} (hcd : |c - d| = 1) (n : ℕ) : ∀ k : ℕ,
    SameOrders (List.replicate n d ++ List.replicate k c)
      (List.replicate k c ++ List.replicate n d)
  | 0 => by simpa using sameOrders_refl _
  | k + 1 => by
    rw [List.replicate_succ]
    refine (sameOrders_front hcd (List.replicate k c) n).trans ?_
    exact (sameOrders_refl [c]).append (sameOrders_replicate hcd n k)

/-- The values of the field in the word `l`, with `n + 1` values and the last value `e`, have the
same orders as the complete groups of the label `S` followed by two open groups, whose sizes `a` and `b`
are determined by `S` and `n`. -/
def OpenGroups (S : Label) (n : ℕ) (e : ℤ) (l : List ℤ) (a b : ℕ) : Prop :=
  ((groups S).sign = 1 ∨ (groups S).sign = -1) ∧ (groups S).total + a + b = n + 1 ∧
    (S.last = (groups S).sign ∧ e = (groups S).value + (groups S).sign ∧
        (groups S).sign * S.moment = (groups S).total + a ∨
      S.last = -(groups S).sign ∧ e = (groups S).value ∧ (groups S).sign * S.moment = -b) ∧
    SameOrders l ((groups S).values ++ (List.replicate a (groups S).value ++
      List.replicate b ((groups S).value + (groups S).sign)))

theorem groups_defect (f l l' m m' : ℤ) (D : List (ℤ × ℤ)) (d : ℤ × ℤ) :
    groups ⟨f, l, D ++ [d], m⟩ = (groups ⟨f, l', D, m'⟩).next d := by
  simp [groups, List.foldl_append]

theorem Groups.values_append (σ v T : ℤ) (C : List (ℤ × ℤ)) (w : ℤ) (n : ℕ) :
    Groups.values ⟨σ, v, T, C ++ [(w, (n : ℤ))]⟩ =
      C.flatMap (fun g ↦ List.replicate g.2.toNat g.1) ++ List.replicate n w := by
  simp [Groups.values]

/-- One more site. -/
theorem OpenGroups.next {S : Label} {n : ℕ} {e : ℤ} {l : List ℤ} {a b : ℕ}
    (h : OpenGroups S n e l a b) {q : ℤ} (hq : q = 0 ∨ q = 1 ∨ q = -1) :
    ∃ a' b', OpenGroups (S.next (n + 1) q) (n + 1) (e + q) (l ++ [e + q]) a' b' := by
  obtain ⟨f, la, D, m⟩ := S
  have hg (x y : ℤ) : groups ⟨f, x, D, y⟩ = groups ⟨f, la, D, m⟩ := rfl
  have hdef (x y : ℤ) (d : ℤ × ℤ) : groups ⟨f, x, D ++ [d], y⟩ = (groups ⟨f, la, D, m⟩).next d :=
    groups_defect ..
  unfold OpenGroups at h ⊢
  generalize groups ⟨f, la, D, m⟩ = K at h hg hdef
  obtain ⟨σ, v, T, C⟩ := K
  dsimp only at h
  obtain ⟨hσ, hT, hlast, ho⟩ := h
  have hσ0 : σ ≠ 0 := by omega
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> rfl
  have hcomm : |v - (v + σ)| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hl0 : la ≠ 0 := by omega
  -- a further copy of the first or of the second open value
  have hsecond : SameOrders (l ++ [v + σ]) (Groups.values ⟨σ, v, T, C⟩ ++ (List.replicate a v ++
      List.replicate (b + 1) (v + σ))) := by
    rw [List.replicate_succ']
    simpa [List.append_assoc] using ho.append (sameOrders_refl [v + σ])
  have hfirst : SameOrders (l ++ [v]) (Groups.values ⟨σ, v, T, C⟩ ++ (List.replicate (a + 1) v ++
      List.replicate b (v + σ))) := by
    refine (ho.append (sameOrders_refl [v])).trans ?_
    have h1 := (sameOrders_refl (Groups.values ⟨σ, v, T, C⟩ ++ List.replicate a v)).append
      (sameOrders_replicate hcomm b 1)
    rw [List.replicate_succ']
    simpa [List.append_assoc] using h1
  by_cases hq0 : q = 0
  · subst hq0
    rw [Label.next_zero, hg, add_zero]
    rcases hlast with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨a, b + 1, hσ, by push_cast; omega, .inl ⟨h1, h2, h3⟩, h2 ▸ hsecond⟩
    · exact ⟨a + 1, b, hσ, by push_cast; omega, .inr ⟨h1, h2, h3⟩, h2 ▸ hfirst⟩
  have hqσ : q = σ ∨ q = -σ := by omega
  simp only [Label.next, hq0, hl0, ite_false]
  rcases hlast with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩ <;> rcases hqσ with rfl | rfl
  · -- a defect; the group of the value `v` is complete
    rw [ite_eq_left rfl, hdef]
    simp only [Groups.next, ite_true, h3, add_sub_cancel_left, Groups.values_append]
    refine ⟨b, 1, hσ, by push_cast; omega, .inl ⟨by simp, by simp,
      by linear_combination (n + 1) * hσσ - hT⟩, ?_⟩
    simpa [Groups.values, List.append_assoc] using ho.append (sameOrders_refl [v + q + q])
  · rw [ite_eq_right (by omega), hg]
    refine ⟨a + 1, b, hσ, by push_cast; omega, .inr ⟨rfl, by ring, ?_⟩, ?_⟩
    · linear_combination h3 - (n + 1) * hσσ + hT
    · simpa using hfirst
  · rw [ite_eq_right (by omega), hg]
    refine ⟨a, b + 1, hσ, by push_cast; omega, .inl ⟨rfl, rfl, ?_⟩, hsecond⟩
    linear_combination h3 + (n + 1) * hσσ - hT
  · -- a defect; the group of the value `v + σ` is complete
    rw [ite_eq_left rfl, hdef]
    simp only [Groups.next, ite_eq_right (show ¬-σ = σ by omega), h3, neg_neg,
      Groups.values_append]
    refine ⟨a, 1, by omega, by push_cast; omega,
      .inl ⟨by simp, by simp, by linear_combination (n + 1) * hσσ - hT⟩, ?_⟩
    have h1 := ((sameOrders_refl (Groups.values ⟨σ, e, T, C⟩)).append
      (sameOrders_replicate (by rw [abs_sub_comm]; exact hcomm) a b)).append
        (sameOrders_refl [e + -σ])
    have h2 := (ho.append (sameOrders_refl [e + -σ])).trans h1
    simpa [Groups.values, List.append_assoc] using h2

/-- **The sizes of the groups**: as soon as there is a charge, the values of the field are given up
to their order by the label. -/
theorem exists_openGroups (s : Fin L → SignType) (n : ℕ) :
    (labelUpTo s n = ⟨0, 0, [], 0⟩ ∧ ∀ i ≤ n, field s i = 0) ∨
    ∃ a b, OpenGroups (labelUpTo s n) n (field s n) ((List.range (n + 1)).map (field s)) a b := by
  induction n with
  | zero => exact .inl ⟨rfl, fun i hi ↦ by simp [field, Nat.le_zero.1 hi]⟩
  | succ n ih =>
    have hq : charge s n = 0 ∨ charge s n = 1 ∨ charge s n = -1 := by
      have := charge_mem s n
      omega
    rcases ih with ⟨h1, h2⟩ | ⟨a, b, h⟩
    · by_cases h0 : charge s n = 0
      · refine .inl ⟨by rw [labelUpTo, h1, h0, Label.next_zero], fun i hi ↦ ?_⟩
        rcases Nat.lt_or_ge n i with h | h
        · rw [show i = n + 1 by omega, field_succ, h0, h2 n le_rfl, add_zero]
        · exact h2 i h
      · refine .inr ⟨n + 1, 1, ?_⟩
        have h3 : (List.range (n + 1)).map (field s) = List.replicate (n + 1) 0 := by
          refine List.eq_replicate_iff.2 ⟨by simp, fun x hx ↦ ?_⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
          exact h2 i (Nat.lt_succ_iff.1 (List.mem_range.1 hi))
        rw [List.range_succ, List.map_append, h3, labelUpTo, h1, field_succ, h2 n le_rfl]
        simp only [Label.next, h0, ite_false, ite_true, OpenGroups, groups, List.foldl_nil,
          Groups.values, List.flatMap_nil, List.nil_append, zero_add]
        refine ⟨by omega, by push_cast; ring, .inl ⟨by simp, by simp, ?_⟩, ?_⟩
        · push_cast
          rcases hq with h | h | h
          · exact absurd h h0
          · rw [h]; ring
          · rw [h]; ring
        · simpa [field_succ, h2 n le_rfl] using sameOrders_refl _
    · obtain ⟨a', b', h'⟩ := h.next hq
      refine .inr ⟨a', b', ?_⟩
      rw [List.range_succ, List.map_append, labelUpTo, field_succ]
      simpa [field_succ] using h'

/-- Configurations with the same label have the same charge and the same orders. -/
theorem sameOrders_of_label_eq {s t : Fin L → SignType} (h : label s = label t) :
    field t L = field s L ∧ SameOrders (fieldList s) (fieldList t) := by
  have key : field t L = field s L ∧ SameOrders ((List.range (L + 1)).map (field s))
      ((List.range (L + 1)).map (field t)) := by
    unfold label at h
    rcases exists_openGroups s L with ⟨h1, h2⟩ | ⟨a, b, hs⟩ <;>
      rcases exists_openGroups t L with ⟨k1, k2⟩ | ⟨a', b', ht⟩
    · refine ⟨by rw [h2 L le_rfl, k2 L le_rfl], ?_⟩
      rw [List.map_congr_left (g := field t) fun i hi ↦ ?_]
      · exact sameOrders_refl _
      · have := List.mem_range.1 hi
        rw [h2 i (by omega), k2 i (by omega)]
    · rw [← h, h1] at ht
      simp [OpenGroups, groups] at ht
    · rw [h, k1] at hs
      simp [OpenGroups, groups] at hs
    · rw [← h] at ht
      obtain ⟨hσ, hT, hlast, ho⟩ := hs
      obtain ⟨-, kT, klast, ko⟩ := ht
      have hab : a = a' ∧ b = b' := by omega
      obtain ⟨rfl, rfl⟩ := hab
      exact ⟨by omega, ho.trans ko.symm⟩
  refine ⟨key.1, fun a b hab ↦ ?_⟩
  have h1 := key.2 a b hab
  rw [List.range_succ, List.map_append, List.map_append, List.filter_append, List.filter_append,
    List.map_singleton, List.map_singleton, key.1] at h1
  exact List.append_cancel_right h1

theorem label_eq_of_mem {s t : Fin L → SignType} (h : t ∈ fragment s) : label t = label s := by
  induction (show ReflTransGen Move s t from h) with
  | refl => rfl
  | tail h1 h2 ih => exact h2.label_eq.trans (ih h1)

/-- **The conserved quantities of the source label the fragments uniquely**: two configurations are
connected if and only if they have the same label. -/
theorem mem_fragment_iff_label {s t : Fin L → SignType} :
    t ∈ fragment s ↔ label t = label s :=
  ⟨label_eq_of_mem, fun h ↦ mem_fragment_iff.2 (sameOrders_of_label_eq h.symm)⟩

end LGT.DipoleChain
