/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Chain.Strings
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# The generated Pauli strings of the circuits GI and ZZ

With the generators of arXiv:2507.19203v4 (see `LGT.Z2Chain.giGenerators` and
`LGT.Z2Chain.zzGenerators`), the strings that are obtained from the generators by products of
anticommuting strings are, up to phases,

* for ZZ all strings of odd weight (`LGT.Z2Chain.generated_zz_iff`);
* for GI the strings of odd weight that commute with the Gauss operators and are not products of
  Gauss operators (`LGT.Z2Chain.generated_gi_iff`).
-/

open ManyBody ManyBody.PauliVector ManyBody.FormTwo

namespace LGT.Z2Chain

variable {m : ℕ}

/-- **The generators of the circuit GI**: `Z` on the sites, `X` on the links, and the two hopping
strings `X Z Y` and `Y Z X` on every link with its two sites. These are the terms of the Hamiltonian
after the Jordan–Wigner transformation on an open chain (arXiv:2507.19203v4, lines 215 and
347–348). -/
def giGenerators (m : ℕ) : Set (PauliVector (ChainQubit m)) :=
  giSet m m ∪ {v | ∃ l : Fin m, v = bond pY pX l}

/-- **The generators of the circuit ZZ**: `X`, `Y`, `Z` on the sites, `X` on the links, and `Z Z Z`
on every link with its two sites (arXiv:2507.19203v4, lines 352–353). -/
def zzGenerators (m : ℕ) : Set (PauliVector (ChainQubit m)) :=
  zzSet m m ∪ {v | ∃ s : Fin (m + 1), v = onSite pY s}

/-- The product of the Gauss operators at the sites with `c s = 1`. -/
def gaussHom (m : ℕ) : (Fin (m + 1) → ZMod 2) →+ PauliVector (ChainQubit m) where
  toFun c := Sum.elim (fun s ↦ (0, c s)) fun l ↦ (c l.castSucc + c l.succ, 0)
  map_zero' := by
    funext j
    rcases j with s | l <;> simp
  map_add' c d := by
    funext j
    rcases j with s | l
    · simp
    · simp [add_add_add_comm]

theorem gaussHom_site (c : Fin (m + 1) → ZMod 2) (s : Fin (m + 1)) :
    gaussHom m c (Sum.inl s) = (0, c s) := rfl

theorem gaussHom_link (c : Fin (m + 1) → ZMod 2) (l : Fin m) :
    gaussHom m c (Sum.inr l) = (c l.castSucc + c l.succ, 0) := rfl

theorem gaussHom_injective : Function.Injective (gaussHom m) := fun c d h ↦ funext fun s ↦ by
  simpa [gaussHom_site] using congrFun h (Sum.inl s)

theorem sum_ite_link (s : Fin (m + 1)) (f : Fin m → Fin (m + 1)) (j : Fin m)
    (hf : ∀ l, f l = s ↔ (f l).val = s.val) :
    (∑ l : Fin m, if (f l).val = s.val then linkX l else 0) (Sum.inr j) =
      if f j = s then pX else 0 := by
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · by_cases h : f j = s
    · rw [ite_eq_left ((hf j).1 h), ite_eq_left h, linkX_link, ite_eq_left rfl]
    · rw [ite_eq_right fun h' ↦ h ((hf j).2 h'), ite_eq_right h]; rfl
  · intro l _ hl
    split_ifs
    · rw [linkX_link, ite_eq_right fun h ↦ hl (Fin.ext h.symm)]
    · rfl
  · simp

theorem gaussHom_single (s : Fin (m + 1)) : gaussHom m (Pi.single s 1) = gauss s := by
  funext j
  rcases j with i | j
  · rw [gaussHom_site, gauss, Pi.add_apply, Pi.add_apply, onSite_site, Finset.sum_apply,
      Finset.sum_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, Pi.single_apply]
    · by_cases h : i = s
      · simp [h]
      · simp [h, Fin.val_ne_of_ne h]
    all_goals
      intro l _
      split_ifs
      · exact linkX_site l i
      · rfl
  · rw [gaussHom_link, gauss, Pi.add_apply, Pi.add_apply, onSite_link]
    have h1 := sum_ite_link s Fin.succ j fun l ↦ Fin.ext_iff
    have h2 := sum_ite_link s Fin.castSucc j fun l ↦ Fin.ext_iff
    simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
    rw [h1, h2, Pi.single_apply, Pi.single_apply]
    split_ifs <;> decide

/-- A string that commutes with the Gauss operators commutes with their products. -/
theorem commutes_gauss_iff (v : PauliVector (ChainQubit m)) :
    (∀ s, (chainForm m).B v (gauss s) = 0) ↔ ∀ c, (chainForm m).B v (gaussHom m c) = 0 := by
  refine ⟨fun h c ↦ ?_, fun h s ↦ by rw [← gaussHom_single]; exact h _⟩
  have hc : c = ∑ s, if c s = 1 then Pi.single s 1 else 0 := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rcases Hypercube.zmod_two_eq_zero_or_one (c i) with h | h <;> simp [h]
    · intro j _ hj
      split_ifs
      · exact Pi.single_eq_of_ne hj.symm _
      · rfl
    · simp
  rw [hc, map_sum, B_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  split_ifs
  · rw [gaussHom_single, h s]
  · rw [map_zero, FormTwo.B_zero]

/-! ### The circuit ZZ -/

theorem eq_sum_single {J : Type*} [Fintype J] [DecidableEq J] (v : PauliVector J) :
    v = ∑ j, Pi.single j (v j) := (Finset.univ_sum_single v).symm

theorem pauli_cases : ∀ p : ZMod 2 × ZMod 2, p = 0 ∨ p = pX ∨ p = pZ ∨ p = pX + pZ := by decide

theorem closure_zzSet : AddSubgroup.closure (zzSet m m) = ⊤ := by
  set V := AddSubgroup.closure (zzSet m m)
  have hX : ∀ s, onSite pX s ∈ V := fun s ↦
    AddSubgroup.subset_closure (Or.inl ⟨s, by lia, Or.inl rfl⟩)
  have hZ : ∀ s, onSite pZ s ∈ V := fun s ↦
    AddSubgroup.subset_closure (Or.inl ⟨s, by lia, Or.inr rfl⟩)
  have hL : ∀ l, linkX l ∈ V := fun l ↦
    AddSubgroup.subset_closure (Or.inr ⟨l, l.isLt, Or.inl rfl⟩)
  have hG : ∀ l, bond pZ pZ l ∈ V := fun l ↦
    AddSubgroup.subset_closure (Or.inr ⟨l, l.isLt, Or.inr rfl⟩)
  have hK : ∀ l : Fin m, (Pi.single (Sum.inr l) pZ : PauliVector (ChainQubit m)) ∈ V := by
    intro l
    have h := V.sub_mem (V.sub_mem (hG l) (hZ l.succ)) (hZ l.castSucc)
    rwa [bond, onSite, onSite, add_sub_cancel_right, add_sub_cancel_left] at h
  refine eq_top_iff.2 fun v _ ↦ ?_
  rw [eq_sum_single v]
  refine V.sum_mem fun j _ ↦ ?_
  rcases pauli_cases (v j) with h | h | h | h <;> rw [h]
  · rw [Pi.single_zero]; exact V.zero_mem
  · rcases j with s | l
    exacts [hX s, hL l]
  · rcases j with s | l
    exacts [hZ s, hK l]
  · rw [Pi.single_add]
    rcases j with s | l
    exacts [V.add_mem (hX s) (hZ s), V.add_mem (hL l) (hK l)]

/-- The form is nondegenerate. -/
theorem exists_B_eq_one {J : Type*} [Fintype J] {v : PauliVector J} (hv : v ≠ 0) :
    ∃ u, (form J).B v u = 1 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have h : ∀ p : ZMod 2 × ZMod 2, p ≠ 0 → ∃ q, form₁ p q = 1 := by decide
  obtain ⟨q, hq⟩ := h (v j) hj
  exact ⟨Pi.single j q, by rwa [B_single]⟩

/-- **The strings of the circuit ZZ**: the strings of odd weight. -/
theorem generated_zz_iff (v : PauliVector (ChainQubit m)) :
    (chainForm m).Generated (zzGenerators m) v ↔ (chainForm m).Q v = 1 := by
  constructor
  · intro h
    refine (Generated.target (F := chainForm m) ?_ ?_ h).2.1
    · rintro g ((⟨s, -, rfl | rfl⟩ | ⟨l, -, rfl | rfl⟩) | ⟨s, rfl⟩)
      · rw [Q_onSite]; decide
      · rw [Q_onSite]; decide
      · exact Q_linkX l
      · rw [Q_bond]; decide
      · rw [Q_onSite]; decide
    · intro g hg
      have hne : g ≠ 0 := by
        rintro rfl
        rcases hg with (⟨s, -, h | h⟩ | ⟨l, -, h | h⟩) | ⟨s, h⟩
        · have := congrFun h (Sum.inl s); rw [onSite_site, ite_eq_left rfl] at this
          rw [Pi.zero_apply] at this; exact absurd this (by decide)
        · have := congrFun h (Sum.inl s); rw [onSite_site, ite_eq_left rfl] at this
          rw [Pi.zero_apply] at this; exact absurd this (by decide)
        · have := congrFun h (Sum.inr l); rw [linkX_link, ite_eq_left rfl] at this
          rw [Pi.zero_apply] at this; exact absurd this (by decide)
        · have := congrFun h (Sum.inr l); rw [bond_link, ite_eq_left rfl] at this
          rw [Pi.zero_apply] at this; exact absurd this (by decide)
        · have := congrFun h (Sum.inl s); rw [onSite_site, ite_eq_left rfl] at this
          rw [Pi.zero_apply] at this; exact absurd this (by decide)
      obtain ⟨u, hu⟩ := exists_B_eq_one hne
      refine ⟨u, ?_, hu⟩
      rw [zzGenerators, AddSubgroup.closure_union, closure_zzSet, top_sup_eq]
      exact AddSubgroup.mem_top u
  · intro h
    refine zz_target (S := (chainForm m).Generated (zzGenerators m)) (fun a b ↦ Generated.add)
      (fun s ↦ .base (Or.inl (Or.inl ⟨s, by lia, Or.inl rfl⟩)))
      (fun s ↦ .base (Or.inl (Or.inl ⟨s, by lia, Or.inr rfl⟩)))
      (fun l ↦ .base (Or.inl (Or.inr ⟨l, l.isLt, Or.inl rfl⟩)))
      (fun l ↦ .base (Or.inl (Or.inr ⟨l, l.isLt, Or.inr rfl⟩))) v ?_
    have hne : v ≠ 0 := by
      rintro rfl
      rw [FormTwo.Q_zero] at h
      exact absurd h (by decide)
    obtain ⟨u, hu⟩ := exists_B_eq_one hne
    rw [closure_zzSet]
    exact ⟨AddSubgroup.mem_top _, h, u, AddSubgroup.mem_top _, hu⟩

/-! ### The circuit GI -/

/-- The products of the Gauss operators have the symplectic form of the charges. -/
theorem B_gaussHom (c d : Fin (m + 1) → ZMod 2) :
    (chainForm m).B (gaussHom m c) (gaussHom m d) = 0 := by
  rw [B_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases j with s | l
  · simp [gaussHom_site, form₁]
  · simp [gaussHom_link, form₁]

theorem B_bond_gaussHom (p q : ZMod 2 × ZMod 2) (hp : p.1 = 1) (hq : q.1 = 1) (l : Fin m)
    (c : Fin (m + 1) → ZMod 2) : (chainForm m).B (gaussHom m c) (bond p q l) = 0 := by
  rw [B_bond, gaussHom_site, gaussHom_site, gaussHom_link]
  simp only [form₁, hp, hq, mul_one, zero_mul, zero_add]
  generalize c l.castSucc = x
  generalize c l.succ = y
  revert x y
  decide

/-- The generators commute with the Gauss operators. -/
theorem commutes_of_mem_giGenerators {g : PauliVector (ChainQubit m)} (hg : g ∈ giGenerators m)
    (c : Fin (m + 1) → ZMod 2) : (chainForm m).B (gaussHom m c) g = 0 := by
  rcases hg with (⟨s, -, rfl⟩ | ⟨l, -, rfl | rfl⟩) | ⟨l, rfl⟩
  · rw [B_onSite, gaussHom_site]; simp [form₁]
  · rw [B_linkX, gaussHom_link]
  · exact B_bond_gaussHom _ _ rfl rfl l c
  · exact B_bond_gaussHom _ _ rfl rfl l c

/-- **The span of the generators** consists of the strings that commute with the Gauss
operators. -/
theorem mem_closure_giSet_iff (v : PauliVector (ChainQubit m)) :
    v ∈ AddSubgroup.closure (giSet m m) ↔ ∀ s, (chainForm m).B v (gauss s) = 0 := by
  constructor
  · intro hv s
    refine B_eq_zero_of_closure (fun b hb ↦ ?_) hv
    rw [← gaussHom_single, FormTwo.B_comm]
    exact commutes_of_mem_giGenerators (Or.inl hb) _
  · intro hv
    set V := AddSubgroup.closure (giSet m m)
    have hZ : ∀ s, onSite pZ s ∈ V := fun s ↦ AddSubgroup.subset_closure (Or.inl ⟨s, by lia, rfl⟩)
    have hL : ∀ l, linkX l ∈ V := fun l ↦
      AddSubgroup.subset_closure (Or.inr ⟨l, l.isLt, Or.inl rfl⟩)
    have hG : ∀ l, bond pX pY l ∈ V := fun l ↦
      AddSubgroup.subset_closure (Or.inr ⟨l, l.isLt, Or.inr rfl⟩)
    set y := ∑ l : Fin m, if (v (Sum.inr l)).2 = 1 then bond pX pY l else 0 with hy
    have hyV : y ∈ V := V.sum_mem fun l _ ↦ by
      split_ifs
      exacts [hG l, V.zero_mem]
    have hyG : ∀ s, (chainForm m).B y (gauss s) = 0 := fun s ↦ by
      refine B_eq_zero_of_closure (fun b hb ↦ ?_) hyV
      rw [← gaussHom_single, FormTwo.B_comm]
      exact commutes_of_mem_giGenerators (Or.inl hb) _
    have hw2 : ∀ l : Fin m, ((v + y) (Sum.inr l)).2 = 0 := by
      intro l
      have h1 : y (Sum.inr l) = if (v (Sum.inr l)).2 = 1 then pZ else 0 := by
        rw [hy, Finset.sum_apply, Finset.sum_eq_single l]
        · split_ifs
          · rw [bond_link, ite_eq_left rfl]
          · rfl
        · intro i _ hi
          split_ifs
          · rw [bond_link, ite_eq_right fun h ↦ hi (Fin.ext h.symm)]
          · rfl
        · simp
      rw [Pi.add_apply, h1]
      generalize v (Sum.inr l) = p
      revert p
      decide
    have hw1 : ∀ s, ((v + y) (Sum.inl s)).1 = 0 := by
      intro s
      have h1 : (chainForm m).B (v + y) (gauss s) = 0 := by
        rw [FormTwo.add_B, hv s, hyG s, add_zero]
      rw [B_gauss, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero, add_zero] at h1
      · exact h1
      all_goals
        intro l _
        rw [hw2, ite_self]
    have hw : v + y ∈ V := by
      rw [eq_sum_single (v + y)]
      refine V.sum_mem fun j _ ↦ ?_
      rcases j with s | l
      · have h : ∀ p : ZMod 2 × ZMod 2, p.1 = 0 → p = 0 ∨ p = pZ := by decide
        rcases h _ (hw1 s) with h | h <;> rw [h]
        · rw [Pi.single_zero]; exact V.zero_mem
        · exact hZ s
      · have h : ∀ p : ZMod 2 × ZMod 2, p.2 = 0 → p = 0 ∨ p = pX := by decide
        rcases h _ (hw2 l) with h | h <;> rw [h]
        · rw [Pi.single_zero]; exact V.zero_mem
        · exact hL l
    have h := V.sub_mem hw hyV
    rwa [add_sub_cancel_right] at h

/-- **The centre**: a string that commutes with the generators is a product of Gauss operators. -/
theorem mem_range_gaussHom {v : PauliVector (ChainQubit m)}
    (hv : ∀ u ∈ giSet m m, (chainForm m).B v u = 0) : v ∈ Set.range (gaussHom m) := by
  have h1 : ∀ s, (v (Sum.inl s)).1 = 0 := fun s ↦ by
    have h := hv _ (Or.inl ⟨s, by lia, rfl⟩)
    rwa [B_onSite, form₁, mul_one, mul_zero, add_zero] at h
  have h2 : ∀ l, (v (Sum.inr l)).2 = 0 := fun l ↦ by
    have h := hv _ (Or.inr ⟨l, l.isLt, Or.inl rfl⟩)
    rwa [B_linkX] at h
  refine ⟨fun s ↦ (v (Sum.inl s)).2, funext fun j ↦ ?_⟩
  rcases j with s | l
  · rw [gaussHom_site, ← h1 s]
  · rw [gaussHom_link]
    have h := hv _ (Or.inr ⟨l, l.isLt, Or.inr rfl⟩)
    rw [B_bond] at h
    have h3 := h1 l.castSucc
    have h4 := h1 l.succ
    have h5 := h2 l
    revert h h3 h4 h5
    generalize v (Sum.inl l.castSucc) = p
    generalize v (Sum.inl l.succ) = q
    generalize v (Sum.inr l) = r
    revert p q r
    decide

/-- On a chain with a link, no generator is a product of Gauss operators. -/
theorem notMem_range_of_mem_giGenerators (hm : 0 < m) {g : PauliVector (ChainQubit m)}
    (hg : g ∈ giGenerators m) : g ∉ Set.range (gaussHom m) := by
  rintro ⟨c, hc⟩
  have hs := fun s ↦ congrFun hc (Sum.inl s)
  have hl := fun l ↦ congrFun hc (Sum.inr l)
  simp only [gaussHom_site] at hs
  simp only [gaussHom_link] at hl
  rcases hg with (⟨s, -, rfl⟩ | ⟨l, -, rfl | rfl⟩) | ⟨l, rfl⟩
  · simp only [onSite_site] at hs
    simp only [onSite_link] at hl
    have h1 : ∀ i, c i = if i.val = s.val then 1 else 0 := fun i ↦ by
      have h := congrArg Prod.snd (hs i)
      simp only at h
      rw [h]
      split_ifs <;> rfl
    have h2 : ∀ l : Fin m, c l.castSucc + c l.succ = 0 := fun l ↦ congrArg Prod.fst (hl l)
    by_cases h : s.val < m
    · have h3 := h2 ⟨s.val, h⟩
      rw [h1, h1, ite_eq_left (by simp), ite_eq_right (by simp)] at h3
      exact absurd h3 (by decide)
    · have h3 := h2 ⟨m - 1, by lia⟩
      rw [h1, h1, ite_eq_right (by simp only [Fin.val_castSucc]; lia),
        ite_eq_left (by simp only [Fin.val_succ]; lia)] at h3
      exact absurd h3 (by decide)
  · have h1 : ∀ i, c i = 0 := fun i ↦ by
      have h := hs i
      rw [linkX_site] at h
      exact congrArg Prod.snd h
    have h2 := hl l
    rw [h1, h1, linkX_link, ite_eq_left rfl] at h2
    exact absurd h2 (by decide)
  all_goals
    have h1 := congrArg Prod.fst (hs l.castSucc)
    rw [bond_site, ite_eq_left (by simp), ite_eq_right (by simp)] at h1
    exact absurd h1 (by simp)

/-- **The strings of the circuit GI**: on a chain with a link, the strings of odd weight that
commute with the Gauss operators and are not products of Gauss operators. -/
theorem generated_gi_iff (hm : 0 < m) (v : PauliVector (ChainQubit m)) :
    (chainForm m).Generated (giGenerators m) v ↔
      (∀ c, (chainForm m).B v (gaussHom m c) = 0) ∧ (chainForm m).Q v = 1 ∧
        v ∉ Set.range (gaussHom m) := by
  have hcl : AddSubgroup.closure (giGenerators m) = AddSubgroup.closure (giSet m m) := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 fun g hg ↦ ?_)
      (AddSubgroup.closure_mono Set.subset_union_left)
    rw [SetLike.mem_coe, mem_closure_giSet_iff, commutes_gauss_iff]
    intro c
    rw [FormTwo.B_comm]
    exact commutes_of_mem_giGenerators hg c
  constructor
  · intro h
    have ht := Generated.target (F := chainForm m) ?_ ?_ h
    · rw [hcl] at ht
      refine ⟨(commutes_gauss_iff v).1 ((mem_closure_giSet_iff v).1 ht.1), ht.2.1, ?_⟩
      rintro ⟨c, rfl⟩
      obtain ⟨u, hu, h1⟩ := ht.2.2
      rw [FormTwo.B_comm, (commutes_gauss_iff u).1 ((mem_closure_giSet_iff u).1 hu)] at h1
      exact absurd h1 (by decide)
    · rintro g ((⟨s, -, rfl⟩ | ⟨l, -, rfl | rfl⟩) | ⟨l, rfl⟩)
      · rw [Q_onSite]; decide
      · exact Q_linkX l
      · rw [Q_bond]; decide
      · rw [Q_bond]; decide
    · intro g hg
      by_contra hcon
      push Not at hcon
      rw [hcl] at hcon
      obtain ⟨c, hc⟩ := mem_range_gaussHom (v := g) fun u hu ↦
        (Hypercube.zmod_two_eq_zero_or_one _).resolve_right (hcon u (AddSubgroup.subset_closure hu))
      exact notMem_range_of_mem_giGenerators hm hg ⟨c, hc⟩
  · rintro ⟨h1, h2, h3⟩
    refine gi_target (S := (chainForm m).Generated (giGenerators m)) (fun a b ↦ Generated.add)
      (fun s ↦ .base (Or.inl (Or.inl ⟨s, by lia, rfl⟩)))
      (fun l ↦ .base (Or.inl (Or.inr ⟨l, l.isLt, Or.inl rfl⟩)))
      (fun l ↦ .base (Or.inl (Or.inr ⟨l, l.isLt, Or.inr rfl⟩))) v
      ⟨(mem_closure_giSet_iff v).2 ((commutes_gauss_iff v).2 h1), h2, ?_⟩
    by_contra hcon
    push Not at hcon
    exact h3 (mem_range_gaussHom fun u hu ↦
      (Hypercube.zmod_two_eq_zero_or_one _).resolve_right (hcon u (AddSubgroup.subset_closure hu)))

end LGT.Z2Chain
