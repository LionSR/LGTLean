/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PauliVector
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# The Pauli strings of two circuits for the `ℤ₂` gauge theory on an open chain

An open chain has the sites `0, …, m` and the links `0, …, m - 1`, with a qubit on each. The
circuit "GI" of arXiv:2507.19203v4 has the generators `Z` on the sites, `X` on the links, and `X Z
Y` and `Y Z X` on every link with its two sites. The circuit "ZZ" has `X, Y, Z` on the sites, `X`
on the links and `Z Z Z` on every link with its two sites.

Up to phases, the Pauli strings in the generated Lie algebras are determined here:

* for GI the strings of odd weight that commute with the Gauss operators and are not products of
  Gauss operators (`LGT.Z2Chain.generated_gi_iff`);
* for ZZ all strings of odd weight (`LGT.Z2Chain.generated_zz_iff`).
-/

open ManyBody ManyBody.PauliVector ManyBody.FormTwo

namespace LGT.Z2Chain

/-- The qubits of the chain: the sites `0, …, m` and the links `0, …, m - 1`. -/
abbrev ChainQubit (m : ℕ) : Type := Fin (m + 1) ⊕ Fin m

variable {m : ℕ}

/-- The form of the strings on the chain. -/
abbrev chainForm (m : ℕ) : FormTwo (PauliVector (ChainQubit m)) := PauliVector.form (ChainQubit m)

/-- The Pauli matrix `p` on the site `s`. -/
def onSite (p : ZMod 2 × ZMod 2) (s : Fin (m + 1)) : PauliVector (ChainQubit m) :=
  Pi.single (Sum.inl s) p

/-- The Pauli matrix `X` on the link `l`. -/
def linkX (l : Fin m) : PauliVector (ChainQubit m) := Pi.single (Sum.inr l) pX

/-- The string `p Z q` on the link `l` and its two sites. -/
def bond (p q : ZMod 2 × ZMod 2) (l : Fin m) : PauliVector (ChainQubit m) :=
  Pi.single (Sum.inl l.castSucc) p + Pi.single (Sum.inr l) pZ + Pi.single (Sum.inl l.succ) q

theorem B_onSite (v : PauliVector (ChainQubit m)) (p : ZMod 2 × ZMod 2) (s : Fin (m + 1)) :
    (chainForm m).B v (onSite p s) = form₁ (v (Sum.inl s)) p :=
  B_single _ _ _

theorem B_linkX (v : PauliVector (ChainQubit m)) (l : Fin m) :
    (chainForm m).B v (linkX l) = (v (Sum.inr l)).2 := by
  rw [linkX, B_single, form₁]
  simp

theorem B_bond (v : PauliVector (ChainQubit m)) (p q : ZMod 2 × ZMod 2) (l : Fin m) :
    (chainForm m).B v (bond p q l) = form₁ (v (Sum.inl l.castSucc)) p + (v (Sum.inr l)).1 +
      form₁ (v (Sum.inl l.succ)) q := by
  rw [bond, FormTwo.B_add, FormTwo.B_add, B_single, B_single, B_single]
  simp [form₁]

theorem onSite_site (p : ZMod 2 × ZMod 2) (s i : Fin (m + 1)) :
    onSite p s (Sum.inl i) = if i.val = s.val then p else 0 := by
  rw [onSite, Pi.single_apply]
  simp [Fin.ext_iff]

theorem onSite_link (p : ZMod 2 × ZMod 2) (s : Fin (m + 1)) (l : Fin m) :
    onSite p s (Sum.inr l) = 0 := by
  rw [onSite, Pi.single_apply]
  simp

theorem linkX_site (l : Fin m) (i : Fin (m + 1)) : linkX l (Sum.inl i) = 0 := by
  rw [linkX, Pi.single_apply]
  simp

theorem linkX_link (l i : Fin m) : linkX l (Sum.inr i) = if i.val = l.val then pX else 0 := by
  rw [linkX, Pi.single_apply]
  simp [Fin.ext_iff]

theorem bond_site (p q : ZMod 2 × ZMod 2) (l : Fin m) (i : Fin (m + 1)) :
    bond p q l (Sum.inl i) =
      (if i.val = l.val then p else 0) + if i.val = l.val + 1 then q else 0 := by
  simp [bond, Pi.single_apply, Fin.ext_iff]

theorem bond_link (p q : ZMod 2 × ZMod 2) (l i : Fin m) :
    bond p q l (Sum.inr i) = if i.val = l.val then pZ else 0 := by
  simp [bond, Pi.single_apply, Fin.ext_iff]

theorem Q_onSite (p : ZMod 2 × ZMod 2) (s : Fin (m + 1)) :
    (chainForm m).Q (onSite p s) = weight₁ p :=
  Q_single _ _

theorem Q_linkX (l : Fin m) : (chainForm m).Q (linkX l) = 1 := by
  rw [linkX, Q_single]; decide

theorem Q_bond (p q : ZMod 2 × ZMod 2) (l : Fin m) :
    (chainForm m).Q (bond p q l) = weight₁ p + 1 + weight₁ q := by
  have h1 : (chainForm m).B (Pi.single (Sum.inl l.castSucc) p) (Pi.single (Sum.inr l) pZ) = 0 := by
    rw [B_single, Pi.single_apply]; simp [form₁]
  have h2 : (chainForm m).B (Pi.single (Sum.inl l.castSucc) p + Pi.single (Sum.inr l) pZ)
      (Pi.single (Sum.inl l.succ) q) = 0 := by
    rw [B_single]
    simp [form₁, Fin.ext_iff]
  rw [bond, FormTwo.Q_add, FormTwo.Q_add, h1, h2, Q_single, Q_single, Q_single]
  simp [weight₁]

/-- `lia` for the positions of sites and links. -/
local macro "fin_lia" : tactic =>
  `(tactic| first | lia | (simp only [Fin.val_succ]; lia) | (simp only [Fin.val_castSucc]; lia) |
    (simp only [Fin.val_succ, Fin.val_castSucc]; lia))

/-! ### The circuit GI -/

/-- The strings `Z` on the sites `0, …, k`, and `X` and `X Z Y` on the links `0, …, k - 1`. -/
def giSet (m k : ℕ) : Set (PauliVector (ChainQubit m)) :=
  {v | (∃ s : Fin (m + 1), s.val ≤ k ∧ v = onSite pZ s) ∨
    ∃ l : Fin m, l.val < k ∧ (v = linkX l ∨ v = bond pX pY l)}

theorem giSet_zero : giSet m 0 = {onSite pZ 0} := by
  ext v
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨l, hl, -⟩)
    · rw [show s = 0 from Fin.ext (by simpa using hs)]; rfl
    · exact absurd hl (Nat.not_lt_zero _)
  · rintro rfl
    exact Or.inl ⟨0, le_rfl, rfl⟩

theorem giSet_succ (l : Fin m) : giSet m (l.val + 1) = insert (onSite pZ l.succ)
    (insert (linkX l) (insert (bond pX pY l) (giSet m l.val))) := by
  ext v
  simp only [giSet, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨i, hi, h⟩)
    · rcases Nat.lt_or_ge l.val s.val with h1 | h1
      · rw [show s = l.succ from Fin.ext (by rw [Fin.val_succ]; lia)]
        exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, h1, rfl⟩)))
    · rcases Nat.lt_or_ge i.val l.val with h1 | h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, h1, h⟩)))
      · rw [show i = l from Fin.ext (by lia)] at h
        rcases h with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
  · rintro (rfl | rfl | rfl | ⟨s, hs, rfl⟩ | ⟨i, hi, h⟩)
    · exact Or.inl ⟨l.succ, by simp, rfl⟩
    · exact Or.inr ⟨l, by simp, Or.inl rfl⟩
    · exact Or.inr ⟨l, by simp, Or.inr rfl⟩
    · exact Or.inl ⟨s, by lia, rfl⟩
    · exact Or.inr ⟨i, by lia, h⟩

/-- The Gauss operator at the site `s`: `Z` on the site and `X` on the links at it. -/
def gauss (s : Fin (m + 1)) : PauliVector (ChainQubit m) :=
  onSite pZ s + (∑ l : Fin m, if l.val + 1 = s.val then linkX l else 0) +
    ∑ l : Fin m, if l.val = s.val then linkX l else 0

theorem B_sum (F : FormTwo (PauliVector (ChainQubit m))) (v : PauliVector (ChainQubit m))
    {ι : Type*} (S : Finset ι) (f : ι → PauliVector (ChainQubit m)) :
    F.B v (∑ i ∈ S, f i) = ∑ i ∈ S, F.B v (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, F.B_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, F.B_add, ih]

/-- The form with a Gauss operator. -/
theorem B_gauss (v : PauliVector (ChainQubit m)) (s : Fin (m + 1)) :
    (chainForm m).B v (gauss s) = (v (Sum.inl s)).1 +
      (∑ l : Fin m, if l.val + 1 = s.val then (v (Sum.inr l)).2 else 0) +
        ∑ l : Fin m, if l.val = s.val then (v (Sum.inr l)).2 else 0 := by
  have h : ∀ (p : Prop) [Decidable p] (l : Fin m),
      (chainForm m).B v (if p then linkX l else 0) = if p then (v (Sum.inr l)).2 else 0 := by
    intro p _ l
    split_ifs
    · exact B_linkX v l
    · exact FormTwo.B_zero _ v
  rw [gauss, FormTwo.B_add, FormTwo.B_add, B_sum, B_sum, B_onSite]
  simp only [h]
  simp [form₁]

theorem apply_eq_zero_of_closure {T : Set (PauliVector (ChainQubit m))} {j : ChainQubit m}
    (h : ∀ b ∈ T, b j = 0) {v : PauliVector (ChainQubit m)} (hv : v ∈ AddSubgroup.closure T) :
    v j = 0 := by
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact h x hx
  | zero => rfl
  | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
  | neg x _ hx => rw [Pi.neg_apply, hx, neg_zero]

theorem giSet_mono {k k' : ℕ} (h : k ≤ k') : giSet m k ⊆ giSet m k' := by
  rintro v (⟨s, hs, rfl⟩ | ⟨l, hl, h'⟩)
  · exact Or.inl ⟨s, hs.trans h, rfl⟩
  · exact Or.inr ⟨l, hl.trans_le h, h'⟩

/-- **The generators commute with the Gauss operators.** -/
theorem B_gauss_of_mem {k : ℕ} {v : PauliVector (ChainQubit m)}
    (hv : v ∈ AddSubgroup.closure (giSet m k)) (s : Fin (m + 1)) :
    (chainForm m).B v (gauss s) = 0 := by
  refine B_eq_zero_of_closure ?_ hv
  rintro b (⟨i, -, rfl⟩ | ⟨l, -, rfl | rfl⟩)
  · rw [B_gauss]
    simp only [onSite_site, onSite_link]
    split_ifs <;> simp
  · rw [B_gauss]
    simp only [linkX_site, linkX_link]
    simp [apply_ite Prod.snd]
  · rw [B_gauss]
    simp only [bond_site, bond_link, apply_ite Prod.snd, Prod.snd_zero]
    have h1 : ∀ a : ℕ → ℕ, (∑ i : Fin m, if a i.val = s.val then
        (if i.val = l.val then (1 : ZMod 2) else 0) else 0) = if a l.val = s.val then 1 else 0 := by
      intro a
      rw [Finset.sum_eq_single l (fun i _ hi ↦ by
        have : i.val ≠ l.val := fun h ↦ hi (Fin.ext h)
        simp [this]) (by simp)]
      simp
    have h2 := h1 (· + 1)
    have h3 := h1 id
    simp only [id] at h3
    rw [h2, h3]
    by_cases h4 : s.val = l.val
    · simp [h4]; decide
    · by_cases h5 : s.val = l.val + 1
      · simp [h5]; decide
      · simp [h4, h5, Ne.symm h4, Ne.symm h5]

/-- A string that commutes with the operators on the sites and on all links before `l` commutes with
`X` on the link `l`. -/
theorem link_eq_zero {k : ℕ} {r : PauliVector (ChainQubit m)}
    (hr : r ∈ AddSubgroup.closure (giSet m k)) (l : Fin m)
    (h1 : (chainForm m).B r (onSite pZ l.castSucc) = 0)
    (h2 : ∀ i : Fin m, i.val < l.val → (chainForm m).B r (linkX i) = 0) :
    (chainForm m).B r (linkX l) = 0 := by
  have h := B_gauss_of_mem hr l.castSucc
  rw [B_gauss] at h
  rw [B_onSite] at h1
  rw [B_linkX]
  have h3 : (r (Sum.inl l.castSucc)).1 = 0 := by simpa [form₁] using h1
  have h4 : (∑ i : Fin m, if i.val + 1 = l.castSucc.val then (r (Sum.inr i)).2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h5
    · have := h2 i (by rw [Fin.val_castSucc] at h5; lia)
      rwa [B_linkX] at this
    · rfl
  have h5 : (∑ i : Fin m, if i.val = l.castSucc.val then (r (Sum.inr i)).2 else 0) =
      (r (Sum.inr l)).2 := by
    rw [Finset.sum_eq_single l (fun i _ hi ↦ by
      have : i.val ≠ l.val := fun h ↦ hi (Fin.ext h)
      simp [this]) (by simp)]
    simp
  rw [h3, h4, h5, zero_add, zero_add] at h
  exact h

/-- The condition on the elements that commute with the generators, for the bond `l ≥ 1`. -/
theorem gi_radical {l : Fin m} (hl : 0 < l.val) {r : PauliVector (ChainQubit m)}
    (hr : r ∈ AddSubgroup.closure (giSet m l.val))
    (h0 : ∀ u ∈ giSet m l.val, (chainForm m).B r u = 0) (hQ : (chainForm m).Q r = 1)
    {w : PauliVector (ChainQubit m)} (hwV : w ∈ AddSubgroup.closure (giSet m l.val)) :
    ∃ y ∈ AddSubgroup.closure (giSet m l.val), (chainForm m).Q y = 0 ∧
      (chainForm m).B y (bond pX pY l) = 0 ∧ (chainForm m).B y w = 0 ∧
        (∃ u ∈ AddSubgroup.closure (giSet m l.val), (chainForm m).B y u = 1) ∧
          ∃ u ∈ AddSubgroup.closure (giSet m l.val), (chainForm m).B y u ≠ (chainForm m).B w u := by
  set V := AddSubgroup.closure (giSet m l.val) with hV
  have hm := l.isLt
  rcases Nat.lt_or_ge l.val 2 with h1 | h2
  · -- on two sites and one link every such string has even weight
    exfalso
    have hl1 : l.val = 1 := by lia
    set i : Fin m := ⟨0, by lia⟩
    have e1 := h0 _ (Or.inl ⟨i.castSucc, by simp [i], rfl⟩)
    have e2 := h0 _ (Or.inl ⟨i.succ, by simp [i, hl1], rfl⟩)
    have e3 := h0 _ (Or.inr ⟨i, by simp [i, hl1], Or.inl rfl⟩)
    have e4 := h0 _ (Or.inr ⟨i, by simp [i, hl1], Or.inr rfl⟩)
    rw [B_onSite] at e1 e2
    rw [B_linkX] at e3
    rw [B_bond] at e4
    have hs : ∀ s : Fin (m + 1), s ≠ i.castSucc ∧ s ≠ i.succ → weight₁ (r (Sum.inl s)) = 0 := by
      rintro s ⟨h3, h4⟩
      rw [apply_eq_zero_of_closure (T := giSet m l.val) ?_ hr]
      · decide
      · have h5 : s.val ≠ 0 := fun h ↦ h3 (Fin.ext h)
        have h6 : s.val ≠ 1 := fun h ↦ h4 (Fin.ext (by simp [i, h]))
        rintro b (⟨j, hj, rfl⟩ | ⟨j, hj, rfl | rfl⟩)
        · rw [onSite_site, ite_eq_right (by lia)]
        · rw [linkX_site]
        · rw [bond_site, ite_eq_right (by lia), ite_eq_right (by lia), add_zero]
    have hk : ∀ j : Fin m, j ≠ i → weight₁ (r (Sum.inr j)) = 0 := by
      intro j h3
      rw [apply_eq_zero_of_closure (T := giSet m l.val) ?_ hr]
      · decide
      · have h5 : j.val ≠ 0 := fun h ↦ h3 (Fin.ext h)
        rintro b (⟨n, hn, rfl⟩ | ⟨n, hn, rfl | rfl⟩)
        · rw [onSite_link]
        · rw [linkX_link, ite_eq_right (by lia)]
        · rw [bond_link, ite_eq_right (by lia)]
    rw [Q_apply, Fintype.sum_sum_type, Fintype.sum_eq_add i.castSucc i.succ
      (by simp [Fin.ext_iff]) hs, Fintype.sum_eq_single i hk] at hQ
    revert e1 e2 e3 e4 hQ
    generalize r (Sum.inl i.castSucc) = p
    generalize r (Sum.inl i.succ) = q
    generalize r (Sum.inr i) = t
    revert p q t
    decide
  · set i : Fin m := ⟨0, by lia⟩ with hi
    set j : Fin m := ⟨1, by lia⟩ with hj
    set c : PauliVector (ChainQubit m) := onSite pZ i.succ + linkX i + linkX j with hc
    have hx0 : linkX i ∈ V := AddSubgroup.subset_closure (Or.inr ⟨i, by simp [i]; lia, Or.inl rfl⟩)
    have hx1 : linkX j ∈ V := AddSubgroup.subset_closure (Or.inr ⟨j, by simp [j]; lia, Or.inl rfl⟩)
    have hb0 : bond pX pY i ∈ V :=
      AddSubgroup.subset_closure (Or.inr ⟨i, by simp [i]; lia, Or.inr rfl⟩)
    have hb1 : bond pX pY j ∈ V :=
      AddSubgroup.subset_closure (Or.inr ⟨j, by simp [j]; lia, Or.inr rfl⟩)
    have hcV : c ∈ V := V.add_mem (V.add_mem (AddSubgroup.subset_closure
      (Or.inl ⟨i.succ, by simp [i]; lia, rfl⟩)) hx0) hx1
    have hBc : ∀ v, (chainForm m).B v c =
        (v (Sum.inl i.succ)).1 + (v (Sum.inr i)).2 + (v (Sum.inr j)).2 := by
      intro v
      rw [hc, FormTwo.B_add, FormTwo.B_add, B_onSite, B_linkX, B_linkX]
      simp [form₁]
    -- `c` commutes with everything
    have hcomm : ∀ v ∈ V, (chainForm m).B c v = 0 := by
      intro v hv
      rw [FormTwo.B_comm]
      refine B_eq_zero_of_closure ?_ hv
      rintro b (⟨n, hn, rfl⟩ | ⟨n, hn, rfl | rfl⟩)
      · rw [hBc, onSite_site, onSite_link, onSite_link]
        split_ifs <;> rfl
      · rw [hBc, linkX_site, linkX_link, linkX_link]
        split_ifs <;> rfl
      · rw [hBc, bond_site, bond_link, bond_link]
        rcases Nat.lt_or_ge n.val 2 with h3 | h3
        · rcases Nat.lt_or_ge n.val 1 with h4 | h4
          · have h5 : n.val = 0 := by lia
            simp [i, j, h5]
            decide
          · have h5 : n.val = 1 := by lia
            simp [i, j, h5]
            decide
        · have h5 : (1 : ℕ) ≠ n.val := by lia
          have h6 : (0 : ℕ) ≠ n.val := by lia
          simp [i, j, h5, h6, h6.symm]
    have hcl : (chainForm m).B c (bond pX pY l) = 0 := by
      have h5 : (1 : ℕ) ≠ l.val := by lia
      have h6 : (0 : ℕ) ≠ l.val := by lia
      rw [FormTwo.B_comm, hBc, bond_site, bond_link, bond_link]
      simp [i, j, h5, h6, h6.symm]
    have hxl : ∀ n : Fin m, n.val < l.val → (chainForm m).B (linkX n) (bond pX pY l) = 0 := by
      intro n hn
      rw [B_bond, linkX_site, linkX_site, linkX_link, ite_eq_right (by lia)]
      decide
    have hxb : ∀ n k : Fin m, (chainForm m).B (linkX n) (bond pX pY k) =
        if k.val = n.val then 1 else 0 := by
      intro n k
      rw [B_bond, linkX_site, linkX_site, linkX_link]
      split_ifs <;> decide
    have hxx : ∀ n k : Fin m, (chainForm m).B (linkX n) (linkX k) = 0 := by
      intro n k
      rw [B_linkX, linkX_link]
      split_ifs <;> rfl
    have hQc : (chainForm m).Q c = 1 := by
      rw [hc, FormTwo.Q_add, FormTwo.Q_add, FormTwo.add_B, hxx, B_linkX, B_linkX, onSite_link,
        onSite_link, Q_onSite, Q_linkX, Q_linkX]
      decide
    have hli : i.val < l.val := by simp [i]; lia
    have hlj : j.val < l.val := by simp [j]; lia
    -- the element `X_n + c`
    have key : ∀ n : Fin m, n.val < l.val → linkX n ∈ V → bond pX pY n ∈ V →
        (chainForm m).B (linkX n) w = 0 → w ∈ V →
        (∃ u ∈ V, (chainForm m).B (linkX n) u ≠ (chainForm m).B w u) →
        ∃ y ∈ V, (chainForm m).Q y = 0 ∧
          (chainForm m).B y (bond pX pY l) = 0 ∧ (chainForm m).B y w = 0 ∧
            (∃ u ∈ V, (chainForm m).B y u = 1) ∧
              ∃ u ∈ V, (chainForm m).B y u ≠ (chainForm m).B w u := by
      rintro n hn hnV hbV hw hwV ⟨u, hu, hne⟩
      refine ⟨linkX n + c, V.add_mem hnV hcV, ?_, ?_, ?_, ⟨_, hbV, ?_⟩, u, hu, ?_⟩
      · rw [FormTwo.Q_add, Q_linkX, hQc, FormTwo.B_comm, hcomm _ hnV]; decide
      · rw [FormTwo.add_B, hxl n hn, hcl, add_zero]
      · rw [FormTwo.add_B, hw, hcomm _ hwV, add_zero]
      · rw [FormTwo.add_B, hxb, ite_eq_left rfl, hcomm _ hbV, add_zero]
      · rwa [FormTwo.add_B, hcomm _ hu, add_zero]
    rcases Hypercube.zmod_two_eq_zero_or_one ((chainForm m).B (linkX i) w) with a0 | a0 <;>
      rcases Hypercube.zmod_two_eq_zero_or_one ((chainForm m).B (linkX j) w) with b0 | b0
    · by_cases hsame : ∃ u ∈ V, (chainForm m).B (linkX i) u ≠ (chainForm m).B w u
      · exact key i hli hx0 hb0 a0 hwV hsame
      · push Not at hsame
        refine key j hlj hx1 hb1 b0 hwV ⟨_, hb0, ?_⟩
        rw [← hsame _ hb0, hxb, hxb]
        simp [i, j]
    · refine key i hli hx0 hb0 a0 hwV ⟨_, hx1, ?_⟩
      rw [hxx, FormTwo.B_comm, b0]
      decide
    · refine key j hlj hx1 hb1 b0 hwV ⟨_, hx0, ?_⟩
      rw [hxx, FormTwo.B_comm, a0]
      decide
    · refine ⟨linkX i + linkX j, V.add_mem hx0 hx1, ?_, ?_, ?_, ⟨_, hb0, ?_⟩, _, hx0, ?_⟩
      · rw [FormTwo.Q_add, Q_linkX, Q_linkX, hxx]; decide
      · rw [FormTwo.add_B, hxl i hli, hxl j hlj, add_zero]
      · rw [FormTwo.add_B, a0, b0]; decide
      · rw [FormTwo.add_B, hxb, hxb]
        simp [i, j]
      · rw [FormTwo.add_B, hxx, hxx, FormTwo.B_comm, a0]; decide

/-- **One step along the chain.** If a set of strings closed under sums of anticommuting strings
contains the target of the strings on the sites `0, …, l`, and `X Z Y` and `X` on the link `l` and
`Z` on the site `l + 1`, it contains the target of the strings on the sites `0, …, l + 1`. -/
theorem gi_step {S : PauliVector (ChainQubit m) → Prop}
    (hadd : ∀ a b, S a → S b → (chainForm m).B a b = 1 → S (a + b)) (l : Fin m)
    (hg : S (bond pX pY l)) (hx : S (linkX l)) (hz : S (onSite pZ l.succ))
    (hz0 : S (onSite pZ l.castSucc))
    (hS : ∀ v, (chainForm m).Target (AddSubgroup.closure (giSet m l.val)) v → S v)
    (hC : l.val = 0 ∨ (chainForm m).Core (giSet m l.val) (bond pX pY l)) :
    (∀ v, (chainForm m).Target (AddSubgroup.closure (giSet m (l.val + 1))) v → S v) ∧
      ∀ l' : Fin m, l'.val = l.val + 1 →
        (chainForm m).Core (giSet m (l.val + 1)) (bond pX pY l') := by
  have hQg : (chainForm m).Q (bond pX pY l) = 1 := by rw [Q_bond]; decide
  have hQz : ∀ s, (chainForm m).Q (onSite pZ s : PauliVector (ChainQubit m)) = 1 := fun s ↦ by
    rw [Q_onSite]; decide
  have hzg : (chainForm m).B (onSite pZ l.castSucc) (bond pX pY l) = 1 := by
    rw [B_bond, onSite_site, onSite_site, onSite_link]
    simp [form₁]
  have hzg' : (chainForm m).B (onSite pZ l.succ) (bond pX pY l) = 1 := by
    rw [B_bond, onSite_site, onSite_site, onSite_link]
    simp [form₁]
  have hxg : (chainForm m).B (linkX l) (bond pX pY l) = 1 := by
    rw [B_bond, linkX_site, linkX_site, linkX_link]
    simp [form₁]
  have hzmem : onSite pZ l.castSucc ∈ giSet m l.val := Or.inl ⟨l.castSucc, by simp, rfl⟩
  -- the older generators commute with the new ones
  have hTx : ∀ b ∈ giSet m l.val, (chainForm m).B b (linkX l) = 0 := by
    rintro b (⟨n, hn, rfl⟩ | ⟨n, hn, rfl | rfl⟩)
    · rw [B_linkX, onSite_link]; rfl
    · rw [B_linkX, linkX_link, ite_eq_right (by lia)]; rfl
    · rw [B_linkX, bond_link, ite_eq_right (by lia)]; rfl
  have hTz : ∀ b ∈ giSet m l.val, (chainForm m).B b (onSite pZ l.succ) = 0 := by
    rintro b (⟨n, hn, rfl⟩ | ⟨n, hn, rfl | rfl⟩)
    · rw [B_onSite, onSite_site]
      split_ifs <;> decide
    · rw [B_onSite, linkX_site]; decide
    · rw [B_onSite, bond_site, ite_eq_right (by fin_lia), ite_eq_right (by fin_lia)]; decide
  have hTg : ∀ l' : Fin m, l'.val = l.val + 1 → ∀ b ∈ giSet m l.val,
      (chainForm m).B b (bond pX pY l') = 0 := by
    rintro l' hl' b (⟨n, hn, rfl⟩ | ⟨n, hn, rfl | rfl⟩)
    · rw [B_bond, onSite_site, onSite_site, onSite_link, ite_eq_right (by fin_lia),
        ite_eq_right (by fin_lia)]
      decide
    · rw [B_bond, linkX_site, linkX_site, linkX_link, ite_eq_right (by lia)]; decide
    · rw [B_bond, bond_site, bond_site, bond_link, ite_eq_right (by fin_lia),
        ite_eq_right (by fin_lia), ite_eq_right (by fin_lia), ite_eq_right (by fin_lia),
        ite_eq_right (by lia)]
      decide
  -- the older generators, with those that are not yet linked in `X₀`
  obtain ⟨T, X₀, hTX, hT, hX₀⟩ : ∃ T X₀ : Set (PauliVector (ChainQubit m)),
      T ∪ X₀ = giSet m l.val ∧ (chainForm m).Core T (bond pX pY l) ∧
        ∀ e ∈ X₀, (chainForm m).Q e = 1 ∧ (chainForm m).B e (bond pX pY l) = 1 := by
    rcases hC with h0 | hC
    · refine ⟨∅, giSet m l.val, Set.empty_union _, Core.empty _, ?_⟩
      rw [h0, giSet_zero]
      rintro e rfl
      refine ⟨hQz 0, ?_⟩
      rwa [show (0 : Fin (m + 1)) = l.castSucc from Fin.ext (by simp [h0])]
    · exact ⟨giSet m l.val, ∅, Set.union_empty _, hC, fun e he ↦ absurd he (Set.notMem_empty e)⟩
  have hTsub : T ⊆ giSet m l.val := hTX ▸ Set.subset_union_left
  have hgu : ∀ X : Set (PauliVector (ChainQubit m)), X₀ ⊆ X →
      ∃ u ∈ T ∪ X, (chainForm m).B (bond pX pY l) u = 1 := fun X hX ↦ by
    refine ⟨onSite pZ l.castSucc, ?_, by rwa [FormTwo.B_comm]⟩
    rw [← hTX] at hzmem
    exact hzmem.imp_right (@hX _)
  -- the three intermediate sets
  have c1 := hT.next (X := X₀) (T' := insert (bond pX pY l) (giSet m l.val)) hQg hX₀
    (hgu _ subset_rfl) (by rwa [FormTwo.B_comm]) (fun b hb ↦ hTx b (hTsub hb)) (by rw [hTX])
  have c2 := hT.next (X := insert (linkX l) X₀)
    (T' := insert (linkX l) (insert (bond pX pY l) (giSet m l.val))) hQg
    (by
      rintro e (rfl | he)
      · exact ⟨Q_linkX l, hxg⟩
      · exact hX₀ e he) (hgu _ (Set.subset_insert _ _)) (by rwa [FormTwo.B_comm])
    (fun b hb ↦ hTz b (hTsub hb)) (by
      rw [← hTX]
      ext v
      simp only [Set.mem_insert_iff, Set.mem_union]
      tauto)
  have c3 : ∀ l' : Fin m, l'.val = l.val + 1 →
      (chainForm m).Core (giSet m (l.val + 1)) (bond pX pY l') := fun l' hl' ↦
    (hT.next (X := insert (onSite pZ l.succ) (insert (linkX l) X₀)) hQg
      (by
        rintro e (rfl | rfl | he)
        · exact ⟨hQz _, hzg'⟩
        · exact ⟨Q_linkX l, hxg⟩
        · exact hX₀ e he)
      (hgu _ ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
      (by
        rw [B_bond, bond_site, bond_site, bond_link, ite_eq_right (by fin_lia),
          ite_eq_left (by fin_lia), ite_eq_right (by fin_lia), ite_eq_right (by fin_lia),
          ite_eq_right (by lia)]
        decide)
      (fun b hb ↦ hTg l' hl' b (hTsub hb)) (by
        rw [giSet_succ, ← hTX]
        ext v
        simp only [Set.mem_insert_iff, Set.mem_union]
        tauto)).1
  refine ⟨?_, c3⟩
  have hsub1 : insert (bond pX pY l) (giSet m l.val) ⊆ giSet m (l.val + 1) := by
    rw [giSet_succ]
    exact (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  have hsub2 : insert (linkX l) (insert (bond pX pY l) (giSet m l.val)) ⊆
      giSet m (l.val + 1) := by
    rw [giSet_succ]
    exact Set.subset_insert _ _
  -- the first set
  have s1 : ∀ v, (chainForm m).Target
      (AddSubgroup.closure (insert (bond pX pY l) (giSet m l.val))) v → S v := by
    rcases hC with h0 | hC
    · rw [h0, giSet_zero, show (0 : Fin (m + 1)) = l.castSucc from Fin.ext (by simp [h0])]
      exact target_pair (by rwa [FormTwo.B_comm]) hadd hg hz0
    · by_cases h0 : l.val = 0
      · rw [h0, giSet_zero, show (0 : Fin (m + 1)) = l.castSucc from Fin.ext (by simp [h0])]
        exact target_pair (by rwa [FormTwo.B_comm]) hadd hg hz0
      · refine Linked.target_insert (hC.linked ⟨_, (hC _ hzmem).1, hzg⟩ ?_) hQg hadd hg hS
        intro r hr h1 hQ _ w hw _
        exact gi_radical (Nat.pos_of_ne_zero h0) hr h1 hQ hw.1
  -- the second set
  have s2 : ∀ v, (chainForm m).Target (AddSubgroup.closure
      (insert (linkX l) (insert (bond pX pY l) (giSet m l.val)))) v → S v := by
    refine Linked.target_insert (c1.1.linked ⟨_, c1.2, by rwa [FormTwo.B_comm]⟩ ?_)
      (Q_linkX l) hadd hx s1
    intro r hr h1 _ h2
    exfalso
    rw [link_eq_zero (AddSubgroup.closure_mono hsub1 hr) l (h1 _ (Or.inr hzmem))
      fun i hi ↦ h1 _ (Or.inr (Or.inr ⟨i, hi, Or.inl rfl⟩))] at h2
    exact absurd h2 (by decide)
  -- the third set
  rw [giSet_succ]
  refine Linked.target_insert (c2.1.linked ⟨_, c2.2, by rwa [FormTwo.B_comm]⟩ ?_)
    (hQz _) hadd hz s2
  intro r hr h1 _ h2
  exfalso
  have h3 : (chainForm m).B r (onSite pZ l.succ + linkX l) = 0 := by
    refine B_eq_zero_of_closure ?_ hr
    rintro b (rfl | rfl | hb)
    · rw [FormTwo.B_add, B_onSite, B_linkX, linkX_site, linkX_link]
      simp [form₁]
    · rw [FormTwo.B_add, FormTwo.B_comm, hzg', FormTwo.B_comm, hxg]; decide
    · rw [FormTwo.B_add, hTz b hb, hTx b hb, add_zero]
  rw [FormTwo.B_add, h2, h1 _ (Or.inl rfl)] at h3
  exact absurd h3 (by decide)

/-- **The strings of the circuit GI**: a set of strings that is closed under sums of anticommuting
strings and contains the generators contains every string of odd weight in their span that does not
commute with all generators. -/
theorem gi_target {S : PauliVector (ChainQubit m) → Prop}
    (hadd : ∀ a b, S a → S b → (chainForm m).B a b = 1 → S (a + b))
    (hz : ∀ s, S (onSite pZ s)) (hx : ∀ l, S (linkX l)) (hg : ∀ l, S (bond pX pY l)) :
    ∀ v, (chainForm m).Target (AddSubgroup.closure (giSet m m)) v → S v := by
  have key : ∀ k ≤ m, (∀ v, (chainForm m).Target (AddSubgroup.closure (giSet m k)) v → S v) ∧
      ∀ l : Fin m, l.val = k → k = 0 ∨ (chainForm m).Core (giSet m k) (bond pX pY l) := by
    intro k
    induction k with
    | zero =>
      refine fun _ ↦ ⟨?_, fun _ _ ↦ Or.inl rfl⟩
      rintro v ⟨hv, -, u, hu, h⟩
      exfalso
      rw [giSet_zero] at hv hu
      have h1 : (chainForm m).B v u = 0 := by
        refine B_eq_zero_of_closure ?_ hv
        rintro b rfl
        rw [FormTwo.B_comm]
        refine B_eq_zero_of_closure ?_ hu
        rintro b rfl
        exact FormTwo.B_self _ _
      rw [h1] at h
      exact absurd h (by decide)
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by lia)
      have h3 := gi_step hadd (⟨k, by lia⟩ : Fin m) (hg _) (hx _) (hz _) (hz _) h1 (h2 _ rfl)
      exact ⟨h3.1, fun l hl ↦ Or.inr (h3.2 l hl)⟩
  exact (key m le_rfl).1

/-! ### The circuit ZZ -/

/-- The strings `X` and `Z` on the sites `0, …, k`, and `X` and `Z Z Z` on the links `0, …, k -
1`. -/
def zzSet (m k : ℕ) : Set (PauliVector (ChainQubit m)) :=
  {v | (∃ s : Fin (m + 1), s.val ≤ k ∧ (v = onSite pX s ∨ v = onSite pZ s)) ∨
    ∃ l : Fin m, l.val < k ∧ (v = linkX l ∨ v = bond pZ pZ l)}

theorem zzSet_zero : zzSet m 0 = {onSite pX 0, onSite pZ 0} := by
  ext v
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨l, hl, -⟩)
    · rwa [show s = 0 from Fin.ext (by simpa using hs)] at h
    · exact absurd hl (Nat.not_lt_zero _)
  · exact fun h ↦ Or.inl ⟨0, le_rfl, h⟩

theorem zzSet_succ (l : Fin m) : zzSet m (l.val + 1) = insert (onSite pZ l.succ)
    (insert (onSite pX l.succ) (insert (linkX l) (insert (bond pZ pZ l) (zzSet m l.val)))) := by
  ext v
  simp only [zzSet, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨i, hi, h⟩)
    · rcases Nat.lt_or_ge l.val s.val with h1 | h1
      · rw [show s = l.succ from Fin.ext (by rw [Fin.val_succ]; lia)] at h
        tauto
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, h1, h⟩))))
    · rcases Nat.lt_or_ge i.val l.val with h1 | h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, h1, h⟩))))
      · rw [show i = l from Fin.ext (by lia)] at h
        tauto
  · rintro (h | h | h | h | ⟨s, hs, h⟩ | ⟨i, hi, h⟩)
    · exact Or.inl ⟨l.succ, by simp, Or.inr h⟩
    · exact Or.inl ⟨l.succ, by simp, Or.inl h⟩
    · exact Or.inr ⟨l, by simp, Or.inl h⟩
    · exact Or.inr ⟨l, by simp, Or.inr h⟩
    · exact Or.inl ⟨s, by lia, h⟩
    · exact Or.inr ⟨i, by lia, h⟩

theorem eq_zero_of_B {p : ZMod 2 × ZMod 2} (h1 : form₁ p pX = 0) (h2 : form₁ p pZ = 0) :
    p = 0 := by
  revert p
  decide

/-- A string that commutes with the generators on the sites `0, …, k` is the identity on these sites
and on the links between them. -/
theorem zz_apply_eq_zero {k : ℕ} {r : PauliVector (ChainQubit m)}
    (h : ∀ u ∈ zzSet m k, (chainForm m).B r u = 0) :
    (∀ s : Fin (m + 1), s.val ≤ k → r (Sum.inl s) = 0) ∧
      ∀ i : Fin m, i.val < k → r (Sum.inr i) = 0 := by
  have h1 : ∀ s : Fin (m + 1), s.val ≤ k → r (Sum.inl s) = 0 := fun s hs ↦ by
    refine eq_zero_of_B ?_ ?_
    · rw [← B_onSite]; exact h _ (Or.inl ⟨s, hs, Or.inl rfl⟩)
    · rw [← B_onSite]; exact h _ (Or.inl ⟨s, hs, Or.inr rfl⟩)
  refine ⟨h1, fun i hi ↦ ?_⟩
  have h2 := h _ (Or.inr ⟨i, hi, Or.inl rfl⟩)
  have h3 := h _ (Or.inr ⟨i, hi, Or.inr rfl⟩)
  rw [B_linkX] at h2
  rw [B_bond, h1 _ (by fin_lia), h1 _ (by fin_lia)] at h3
  exact Prod.ext (by simpa [form₁] using h3) h2

/-- The strings of the sites `0, …, k` are the identity on the other qubits. -/
theorem zz_support {k : ℕ} {r : PauliVector (ChainQubit m)}
    (hr : r ∈ AddSubgroup.closure (zzSet m k)) :
    (∀ s : Fin (m + 1), k < s.val → r (Sum.inl s) = 0) ∧
      ∀ i : Fin m, k ≤ i.val → r (Sum.inr i) = 0 := by
  constructor
  · intro s hs
    refine apply_eq_zero_of_closure ?_ hr
    rintro b (⟨n, hn, rfl | rfl⟩ | ⟨n, hn, rfl | rfl⟩)
    · rw [onSite_site, ite_eq_right (by lia)]
    · rw [onSite_site, ite_eq_right (by lia)]
    · rw [linkX_site]
    · rw [bond_site, ite_eq_right (by lia), ite_eq_right (by lia), add_zero]
  · intro i hi
    refine apply_eq_zero_of_closure ?_ hr
    rintro b (⟨n, hn, rfl | rfl⟩ | ⟨n, hn, rfl | rfl⟩)
    · rw [onSite_link]
    · rw [onSite_link]
    · rw [linkX_link, ite_eq_right (by lia)]
    · rw [bond_link, ite_eq_right (by lia)]

/-- The weight of a string that is the identity except on the link `l` and the site after it. -/
theorem Q_of_support (l : Fin m) {r : PauliVector (ChainQubit m)}
    (h1 : ∀ s : Fin (m + 1), s ≠ l.succ → r (Sum.inl s) = 0)
    (h2 : ∀ i : Fin m, i ≠ l → r (Sum.inr i) = 0) :
    (chainForm m).Q r = weight₁ (r (Sum.inl l.succ)) + weight₁ (r (Sum.inr l)) := by
  have h0 : weight₁ 0 = 0 := by decide
  rw [Q_apply, Fintype.sum_sum_type, Fintype.sum_eq_single l.succ fun s hs ↦ by rw [h1 s hs, h0],
    Fintype.sum_eq_single l fun i hi ↦ by rw [h2 i hi, h0]]

/-- **One step along the chain** for the circuit ZZ. -/
theorem zz_step {S : PauliVector (ChainQubit m) → Prop}
    (hadd : ∀ a b, S a → S b → (chainForm m).B a b = 1 → S (a + b)) (l : Fin m)
    (hg : S (bond pZ pZ l)) (hx : S (linkX l)) (hsx : S (onSite pX l.succ))
    (hsz : S (onSite pZ l.succ))
    (hS : ∀ v, (chainForm m).Target (AddSubgroup.closure (zzSet m l.val)) v → S v)
    (hC : (chainForm m).Core (zzSet m l.val) (bond pZ pZ l)) :
    (∀ v, (chainForm m).Target (AddSubgroup.closure (zzSet m (l.val + 1))) v → S v) ∧
      ∀ l' : Fin m, l'.val = l.val + 1 →
        (chainForm m).Core (zzSet m (l.val + 1)) (bond pZ pZ l') := by
  set F := chainForm m with hF
  set V0 := zzSet m l.val with hV0
  set G : PauliVector (ChainQubit m) := bond pZ pZ l with hG
  have hQg : F.Q G = 1 := by rw [Q_bond]; decide
  have hQx : F.Q (onSite pX l.succ : PauliVector (ChainQubit m)) = 1 := by rw [Q_onSite]; decide
  have hQz : F.Q (onSite pZ l.succ : PauliVector (ChainQubit m)) = 1 := by rw [Q_onSite]; decide
  have g0 : F.B G (onSite pX l.castSucc) = 1 := by
    rw [B_onSite, hG, bond_site]; simp [form₁]
  have g1 : F.B G (linkX l) = 1 := by
    rw [B_linkX, hG, bond_link]; simp
  have g2 : F.B G (onSite pX l.succ) = 1 := by
    rw [B_onSite, hG, bond_site]; simp [form₁]
  have g3 : F.B G (onSite pZ l.succ) = 0 := by
    rw [B_onSite, hG, bond_site]; simp [form₁]
  have x1 : F.B (linkX l) (onSite pX l.succ) = 0 := by rw [B_onSite, linkX_site]; decide
  have x2 : F.B (linkX l) (onSite pZ l.succ) = 0 := by rw [B_onSite, linkX_site]; decide
  have z1 : F.B (onSite pX l.succ) (onSite pZ l.succ) = 1 := by
    rw [B_onSite, onSite_site, ite_eq_left rfl]; decide
  have hmem : onSite pX l.castSucc ∈ V0 := Or.inl ⟨l.castSucc, by simp, Or.inl rfl⟩
  -- the older generators commute with the new ones
  have old : ∀ b ∈ V0, b (Sum.inr l) = 0 ∧ b (Sum.inl l.succ) = 0 ∧
      ∀ i : Fin m, i.val = l.val + 1 → b (Sum.inr i) = 0 ∧ b (Sum.inl i.castSucc) = 0 ∧
        b (Sum.inl i.succ) = 0 := by
    intro b hb
    have h := zz_support (AddSubgroup.subset_closure hb)
    exact ⟨h.2 l le_rfl, h.1 _ (by fin_lia), fun i hi ↦ ⟨h.2 i (by lia), h.1 _ (by fin_lia),
      h.1 _ (by fin_lia)⟩⟩
  have t1 : ∀ b ∈ V0, F.B b (linkX l) = 0 := fun b hb ↦ by rw [B_linkX, (old b hb).1]; rfl
  have t2 : ∀ p, ∀ b ∈ V0, F.B b (onSite p l.succ) = 0 := fun p b hb ↦ by
    rw [B_onSite, (old b hb).2.1]; simp [form₁]
  have t3 : ∀ l' : Fin m, l'.val = l.val + 1 → ∀ b ∈ V0, F.B b (bond pZ pZ l') = 0 := by
    intro l' hl' b hb
    obtain ⟨e1, e2, e3⟩ := (old b hb).2.2 l' hl'
    rw [B_bond, e1, e2, e3]; decide
  -- the intermediate sets
  have c1 := hC.next (X := ∅) (T' := insert G V0) hQg (fun e he ↦ absurd he (Set.notMem_empty e))
    ⟨_, Or.inl hmem, g0⟩ g1 t1 (by rw [Set.union_empty])
  have c2 := hC.next (X := {linkX l}) (T' := insert (linkX l) (insert G V0)) hQg
    (by rintro e rfl; exact ⟨Q_linkX l, by rwa [FormTwo.B_comm]⟩)
    ⟨_, Or.inl hmem, g0⟩ g2 (t2 pX) (by
      ext v
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
      tauto)
  have hxG : F.B (onSite pX l.succ) G = 1 := by rwa [FormTwo.B_comm]
  have c3 := c2.1.next (X := ∅)
    (T' := insert (onSite pX l.succ) (insert (linkX l) (insert G V0))) hQx
    (fun e he ↦ absurd he (Set.notMem_empty e))
    ⟨G, Or.inl (Or.inr (Or.inl rfl)), hxG⟩ z1 (by
      rintro b (rfl | rfl | hb)
      · exact x2
      · exact g3
      · exact t2 pZ b hb) (by rw [Set.union_empty])
  have c4 : ∀ l' : Fin m, l'.val = l.val + 1 → F.Core (zzSet m (l.val + 1)) (bond pZ pZ l') :=
    fun l' hl' ↦ (c2.1.next (X := {onSite pZ l.succ}) hQx
      (by rintro e rfl; exact ⟨hQz, by rwa [FormTwo.B_comm]⟩)
      ⟨G, Or.inl (Or.inr (Or.inl rfl)), hxG⟩
      (by
        rw [B_bond, onSite_site, onSite_site, onSite_link, ite_eq_left (by fin_lia),
          ite_eq_right (by fin_lia)]
        decide)
      (by
        rintro b (rfl | rfl | hb)
        · rw [B_bond, linkX_site, linkX_site, linkX_link, ite_eq_right (by lia)]; decide
        · rw [B_bond, hG, bond_site, bond_site, bond_link, ite_eq_right (by fin_lia),
            ite_eq_left (by fin_lia), ite_eq_right (by fin_lia), ite_eq_right (by fin_lia),
            ite_eq_right (by lia)]
          decide
        · exact t3 l' hl' b hb) (by
        rw [zzSet_succ]
        ext v
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
        tauto)).1
  refine ⟨?_, c4⟩
  -- strings of the larger sets that commute with the older generators
  have supp : ∀ r ∈ AddSubgroup.closure (zzSet m (l.val + 1)), (∀ u ∈ V0, F.B r u = 0) →
      F.Q r = weight₁ (r (Sum.inl l.succ)) + weight₁ (r (Sum.inr l)) ∧
        r (Sum.inl l.castSucc) = 0 := by
    intro r hr h
    have h1 := zz_support hr
    have h2 := zz_apply_eq_zero h
    refine ⟨Q_of_support l (fun s hs ↦ ?_) fun i hi ↦ ?_, h2.1 _ (by fin_lia)⟩
    · have h3 : s.val ≠ l.val + 1 := fun h ↦ hs (Fin.ext (by rw [h, Fin.val_succ]))
      rcases Nat.lt_or_ge (l.val + 1) s.val with h4 | h4
      · exact h1.1 s h4
      · exact h2.1 s (by lia)
    · have h3 : i.val ≠ l.val := fun h ↦ hi (Fin.ext h)
      rcases Nat.lt_or_ge i.val l.val with h4 | h4
      · exact h2.2 i h4
      · exact h1.2 i (by lia)
  have sub1 : insert G V0 ⊆ zzSet m (l.val + 1) := by
    rw [zzSet_succ]
    exact (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  have sub3 : insert (onSite pX l.succ) (insert (linkX l) (insert G V0)) ⊆
      zzSet m (l.val + 1) := by
    rw [zzSet_succ]
    exact Set.subset_insert _ _
  have s1 : ∀ v, F.Target (AddSubgroup.closure (insert G V0)) v → S v := by
    refine Linked.target_insert (hC.linked ⟨_, (hC _ hmem).1, by rwa [FormTwo.B_comm]⟩ ?_)
      hQg hadd hg hS
    intro r hr h1 hQ
    exfalso
    have h2 := supp r (AddSubgroup.closure_mono ((Set.subset_insert _ _).trans sub1) hr) h1
    have h3 := zz_support hr
    rw [h2.1, h3.1 _ (by fin_lia), h3.2 l le_rfl] at hQ
    exact absurd hQ (by decide)
  have s2 : ∀ v, F.Target (AddSubgroup.closure (insert (linkX l) (insert G V0))) v → S v := by
    refine Linked.target_insert (c1.1.linked ⟨_, c1.2, g1⟩ ?_) (Q_linkX l) hadd hx s1
    intro r hr h1 hQ
    exfalso
    have h2 := supp r (AddSubgroup.closure_mono sub1 hr) fun u hu ↦ h1 u (Or.inr hu)
    have h3 : F.B r (onSite pZ l.succ) = 0 := by
      refine B_eq_zero_of_closure ?_ hr
      rintro b (rfl | hb)
      · exact g3
      · exact t2 pZ b hb
    have h4 : F.B r (Pi.single (Sum.inr l) pZ) = 0 := by
      refine B_eq_zero_of_closure ?_ hr
      rintro b (rfl | hb)
      · rw [B_single, hG, bond_link, ite_eq_left rfl]; decide
      · rw [B_single, (old b hb).1]; decide
    have h5 : F.B r (onSite pX l.succ + linkX l) = 0 := by
      refine B_eq_zero_of_closure ?_ hr
      rintro b (rfl | hb)
      · rw [FormTwo.B_add, g1, g2]; decide
      · rw [FormTwo.B_add, t1 b hb, t2 pX b hb, add_zero]
    rw [B_onSite] at h3
    rw [B_single] at h4
    rw [FormTwo.B_add, B_onSite, B_linkX] at h5
    rw [h2.1] at hQ
    revert h3 h4 h5 hQ
    generalize r (Sum.inl l.succ) = p
    generalize r (Sum.inr l) = q
    revert p q
    decide
  have s3 : ∀ v, F.Target (AddSubgroup.closure
      (insert (onSite pX l.succ) (insert (linkX l) (insert G V0)))) v → S v := by
    refine Linked.target_insert (c2.1.linked ⟨_, c2.2, g2⟩ ?_) hQx hadd hsx s2
    intro r hr h1 _ h2
    exfalso
    have h5 : F.B r (onSite pX l.succ + linkX l) = 0 := by
      refine B_eq_zero_of_closure ?_ hr
      rintro b (rfl | rfl | hb)
      · rw [FormTwo.B_add, x1, FormTwo.B_self, add_zero]
      · rw [FormTwo.B_add, g1, g2]; decide
      · rw [FormTwo.B_add, t1 b hb, t2 pX b hb, add_zero]
    rw [FormTwo.B_add, h2, h1 _ (Or.inl rfl)] at h5
    exact absurd h5 (by decide)
  rw [zzSet_succ]
  refine Linked.target_insert (c3.1.linked ⟨_, c3.2, z1⟩ ?_) hQz hadd hsz s3
  intro r hr h1 hQ h2
  exfalso
  have h3 := supp r (AddSubgroup.closure_mono sub3 hr) fun u hu ↦
    h1 u (Or.inr (Or.inr (Or.inr hu)))
  have h4 := h1 _ (Or.inl rfl)
  have h5 := h1 _ (Or.inr (Or.inl rfl))
  have h6 := h1 G (Or.inr (Or.inr (Or.inl rfl)))
  rw [B_onSite] at h2 h4
  rw [B_linkX] at h5
  rw [B_bond, h3.2] at h6
  rw [h3.1] at hQ
  revert h2 h4 h5 h6 hQ
  generalize r (Sum.inl l.succ) = p
  generalize r (Sum.inr l) = q
  revert p q
  decide

/-- **The strings of the circuit ZZ**: a set of strings that is closed under sums of anticommuting
strings and contains the generators contains every string of odd weight in their span that does not
commute with all generators. -/
theorem zz_target {S : PauliVector (ChainQubit m) → Prop}
    (hadd : ∀ a b, S a → S b → (chainForm m).B a b = 1 → S (a + b))
    (hsx : ∀ s, S (onSite pX s)) (hsz : ∀ s, S (onSite pZ s)) (hx : ∀ l, S (linkX l))
    (hg : ∀ l, S (bond pZ pZ l)) :
    ∀ v, (chainForm m).Target (AddSubgroup.closure (zzSet m m)) v → S v := by
  have h01 : (chainForm m).B (onSite pX 0) (onSite pZ 0) = 1 := by
    rw [B_onSite, onSite_site, ite_eq_left rfl]; decide
  have key : ∀ k ≤ m, (∀ v, (chainForm m).Target (AddSubgroup.closure (zzSet m k)) v → S v) ∧
      ∀ l : Fin m, l.val = k → (chainForm m).Core (zzSet m k) (bond pZ pZ l) := by
    intro k
    induction k with
    | zero =>
      refine fun _ ↦ ⟨?_, fun l hl ↦ ?_⟩
      · rw [zzSet_zero]
        exact target_pair h01 hadd (hsx 0) (hsz 0)
      · rw [zzSet_zero]
        refine ((Core.empty (F := chainForm m) (onSite pX 0)).next (X := {onSite pZ 0})
          (by rw [Q_onSite]; decide)
          (by rintro e rfl; exact ⟨by rw [Q_onSite]; decide, by rwa [FormTwo.B_comm]⟩)
          ⟨onSite pZ 0, Or.inr rfl, h01⟩ ?_ (fun b hb ↦ absurd hb (Set.notMem_empty b))
          (by rw [Set.empty_union])).1
        rw [B_bond, onSite_site, onSite_site, onSite_link, ite_eq_left (by simp [hl]),
          ite_eq_right (by simp)]
        decide
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by lia)
      exact zz_step hadd (⟨k, by lia⟩ : Fin m) (hg _) (hx _) (hsx _) (hsz _) h1 (h2 _ rfl)
  exact (key m le_rfl).1

end LGT.Z2Chain
