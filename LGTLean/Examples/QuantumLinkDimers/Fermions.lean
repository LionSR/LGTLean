/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuantumLinkDimers.Sector
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Fermions and hard-core bosons in the sector `(d, -d)`

arXiv:2512.14833, `letterV3_noblue.tex`, lines 259–262: "Our key result shows the absence of the
sign problem in the Gauss Law sector `(d,-d)` and its shift partner `(-d+1,d-1)`. Stated
differently, the partition functions in these sectors are identical if the fermions are replaced
by (hardcore) bosons." The argument there moves two fermions in local configurations.
arXiv:2602.22332, `meron.tex`, line 36: "It can be analytically proven that this sector is free of
the fermion sign problem."

**Result.** On every finite bipartite graph the Hamiltonians for fermions with the plaquette
coupling `J` and for hard-core bosons with `-J` are unitarily equivalent in this sector
(`fermionEquiv_sectorHamiltonian`): the equivalence sends the state of a configuration to plus or
minus the state of the same configuration (`fermionEquiv_state`). In particular they have the same
characteristic polynomial (`charpoly_sectorHamiltonian`), so the same spectrum with
multiplicities. For the Hamiltonian of the source, where `J = 0`, this is its claim
(`charpoly_sectorHamiltonian_zero`).

**Proof.** The fermion of an odd site `v` stays at `v` or is at the other end of the dimer of `v`
(`place`). The fermion operators are ordered by these odd sites, not by the places. Then a hop has
no sign, and turning two parallel dimers exchanges two fermions.

With the plaquette term, which the source adds for fermions, `J` and `-J` have in general different
spectra: on the `2 × 2` and `4 × 2` tori the spectra of fermions and bosons differ
(`scripts/check_quantum_link_sectors.py`; not formalized).
-/

open Finset

noncomputable section

namespace LGT.QuantumLinkDimers

variable {V E P : Type*} [Fintype V] [LinearOrder V] [DecidableEq E] (G : Graph V E P)

/-! ### The places of the fermions -/

open Classical in
/-- The place of the fermion of an odd site: the other end of its dimer, or the site. -/
def place (b : E → Bool) (v : V) : V :=
  if h : ∃ l, b l = true ∧ G.od l = v then G.ev h.choose else v

variable {G}

omit [Fintype V] [LinearOrder V] [DecidableEq E] in
lemma place_of_dimer {b : E → Bool} (hb : Matching G b) {l : E} (hl : b l = true) :
    place G b (G.od l) = G.ev l := by
  have h : ∃ k, b k = true ∧ G.od k = G.od l := ⟨l, hl, rfl⟩
  rw [place, dite_eq_left h]
  congr 1
  exact hb _ _ h.choose_spec.1 hl (Or.inr h.choose_spec.2)

omit [Fintype V] [LinearOrder V] [DecidableEq E] in
lemma place_of_not_covered {b : E → Bool} {v : V} (hv : ¬ Covered G b v) : place G b v = v := by
  rw [place, dite_eq_right]
  rintro ⟨l, hl, h⟩
  exact hv ⟨l, hl, Or.inr h⟩

omit [Fintype V] [LinearOrder V] [DecidableEq E] in
/-- The places of odd sites are the occupied sites. -/
lemma occ_iff {b : E → Bool} (hb : Matching G b) (x : V) :
    occ G b x ↔ ∃ v, ¬ G.even v ∧ place G b v = x := by
  classical
  rw [occ]
  constructor
  · split_ifs with hx
    · rintro ⟨l, hl, h | h⟩
      · exact ⟨G.od l, G.odd_od l, by rw [place_of_dimer hb hl, h]⟩
      · exact absurd (h ▸ hx) (G.odd_od l)
    · exact fun h ↦ ⟨x, hx, place_of_not_covered h⟩
  · rintro ⟨v, hv, rfl⟩
    by_cases h : ∃ l, b l = true ∧ G.od l = v
    · obtain ⟨l, hl, rfl⟩ := h
      rw [place_of_dimer hb hl, ite_eq_left (G.even_ev l)]
      exact ⟨l, hl, Or.inl rfl⟩
    · have h' : ¬ Covered G b v := by
        rintro ⟨l, hl, h1 | h1⟩
        · exact hv (h1 ▸ G.even_ev l)
        · exact h ⟨l, hl, h1⟩
      rw [place_of_not_covered h', ite_eq_right hv]
      exact h'

omit [Fintype V] [LinearOrder V] [DecidableEq E] in
lemma place_injOn {b : E → Bool} (hb : Matching G b) {v w : V} (hv : ¬ G.even v)
    (hw : ¬ G.even w) (h : place G b v = place G b w) : v = w := by
  have key (v : V) : (∃ l, b l = true ∧ G.od l = v) ∨ place G b v = v := by
    by_cases h : ∃ l, b l = true ∧ G.od l = v
    · exact Or.inl h
    · exact Or.inr (by rw [place, dite_eq_right h])
  rcases key v with ⟨l, hl, rfl⟩ | h1 <;> rcases key w with ⟨k, hk, rfl⟩ | h2
  · rw [place_of_dimer hb hl, place_of_dimer hb hk] at h
    rw [hb l k hl hk (Or.inl h)]
  · rw [place_of_dimer hb hl, h2] at h
    exact absurd (h ▸ G.even_ev l) hw
  · rw [place_of_dimer hb hk, h1] at h
    exact absurd (h ▸ G.even_ev k) hv
  · rw [← h1, h, h2]

/-! ### Products of creation operators -/

open FermionFock in
/-- The product `c†_{a₁} ⋯ c†_{a_k} |Ω⟩`. -/
def fermions (l : List V) : Fock V :=
  (l.map fun a ↦ ExteriorAlgebra.ι ℂ (Pi.single a 1 : V → ℂ)).prod

open FermionFock

omit [Fintype V] in
lemma fermions_cons (a : V) (l : List V) : fermions (a :: l) = cdag a (fermions l) := by
  simp [fermions, cdag_apply]

omit [Fintype V] in
lemma c_fermions_of_notMem {a : V} {l : List V} (h : a ∉ l) : c a (fermions l) = 0 := by
  induction l with
  | nil => simpa [fermions] using c_list_prod a [] (by simp)
  | cons y l ih =>
    rw [List.mem_cons, not_or] at h
    rw [fermions_cons, cdag_apply, c_ι_mul, ih h.2, mul_zero, sub_zero,
      Pi.single_eq_of_ne h.1, zero_smul]

omit [Fintype V] in
/-- **A hop acts on an ordered product without a sign.** -/
lemma hop_fermions (e : V) {a : V} {l : List V} (hl : l.Nodup) (ha : a ∈ l) :
    cdag e (c a (fermions l)) = fermions (l.map fun x ↦ if x = a then e else x) := by
  induction l with
  | nil => simp at ha
  | cons y l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, fermions_cons, fermions_cons, cdag_apply y, c_ι_mul]
    by_cases h : y = a
    · subst h
      have : (l.map fun x ↦ if x = y then e else x) = l :=
        (List.map_congr_left fun x hx ↦ ite_eq_right fun h' : x = y ↦ hl.1 (h' ▸ hx)).trans l.map_id
      rw [c_fermions_of_notMem hl.1, this]
      simp
    · have h' : a ∈ l := (List.mem_cons.1 ha).resolve_left (Ne.symm h)
      rw [ite_eq_right h, ← ih hl.2 h', Pi.single_eq_of_ne (Ne.symm h), zero_smul, zero_sub,
        map_neg, ← cdag_apply]
      have := LinearMap.congr_fun (cdag_cdag e y) (c a (fermions l))
      simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at this
      rw [neg_eq_iff_add_eq_zero, this]

/-- An ordered product of different modes is, up to a sign, a vector of the occupation basis. -/
lemma fermions_eq {l : List V} (hl : l.Nodup) :
    ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ fermions l = z • FermionFock.basis V l.toFinset := by
  induction l with
  | nil => exact ⟨1, Or.inl rfl, by rw [one_smul, basis_eq]; simp [fermions]⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨z, hz, h⟩ := ih hl.2
    have ha : a ∉ l.toFinset := by simpa using hl.1
    refine ⟨z * insertSign a l.toFinset, ?_, ?_⟩
    · rcases hz with rfl | rfl <;> rcases (insertSign_spec ha).2 with h1 | h1 <;> simp [h1]
    · rw [fermions_cons, h, map_smul, cdag_basis_of_notMem ha, smul_smul, List.toFinset_cons]

omit [Fintype V] in
/-- Exchanging two factors changes the sign. -/
lemma fermions_swap {l : List V} (hl : l.Nodup) (f : V → V) {v w : V} (hv : v ∈ l)
    (hw : w ∈ l) (hvw : v ≠ w) :
    fermions (l.map (f ∘ Equiv.swap v w)) = -fermions (l.map f) := by
  have key (g : V → V) : fermions (l.map g) = ExteriorAlgebra.ιMulti ℂ l.length
      fun i ↦ (Pi.single (g (l.get i)) 1 : V → ℂ) := by
    rw [fermions, ExteriorAlgebra.ιMulti_apply, List.map_map]
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  obtain ⟨i, rfl⟩ := List.get_of_mem hv
  obtain ⟨j, rfl⟩ := List.get_of_mem hw
  have hij : i ≠ j := fun h ↦ hvw (by rw [h])
  rw [key, key, ← AlternatingMap.map_swap _ _ hij]
  congr 1
  funext k
  have hinj := List.nodup_iff_injective_get.1 hl
  have : Equiv.swap (l.get i) (l.get j) (l.get k) = l.get (Equiv.swap i j k) :=
    hinj.swap_apply i j k
  simp only [Function.comp_apply, this]

/-! ### The matter of the two models -/

variable (G) in
open Classical in
/-- The odd sites, in some order. -/
def oddSites : List V := (univ.filter fun v ↦ ¬ G.even v).toList

omit [LinearOrder V] [DecidableEq E] in
lemma mem_oddSites {v : V} : v ∈ oddSites G ↔ ¬ G.even v := by simp [oddSites]

omit [LinearOrder V] [DecidableEq E] in
lemma nodup_places {b : E → Bool} (hb : Matching G b) : ((oddSites G).map (place G b)).Nodup :=
  (Finset.nodup_toList _).map_on fun _ hv _ hw h ↦
    place_injOn hb (mem_oddSites.1 hv) (mem_oddSites.1 hw) h

variable (G) in
open Classical in
/-- The occupied sites. -/
def occupied (b : E → Bool) : Finset V := univ.filter (occ G b)

omit [DecidableEq E] in
lemma toFinset_places {b : E → Bool} (hb : Matching G b) :
    ((oddSites G).map (place G b)).toFinset = occupied G b := by
  ext x
  simp [occupied, occ_iff hb, mem_oddSites]

omit [Fintype V] in
/-- Adding and removing a dimer moves one fermion. -/
lemma place_add {b : E → Bool} (hb : Matching G b) {l : E}
    (hl : ¬ (Covered G b (G.ev l) ∨ Covered G b (G.od l))) (v : V) (hv : ¬ G.even v) :
    place G (Function.update b l true) v = if v = G.od l then G.ev l else place G b v := by
  have hb' := hb.add hl
  split_ifs with h
  · rw [h]; exact place_of_dimer hb' (by simp)
  · by_cases hc : ∃ k, b k = true ∧ G.od k = v
    · obtain ⟨k, hk, rfl⟩ := hc
      have hkl : k ≠ l := fun h' ↦ h (by rw [h'])
      rw [place_of_dimer hb hk, place_of_dimer hb' (by rw [Function.update_of_ne hkl, hk])]
    · have h1 : ¬ Covered G b v := by
        rintro ⟨k, hk, h' | h'⟩
        exacts [hv (h' ▸ G.even_ev k), hc ⟨k, hk, h'⟩]
      rw [place_of_not_covered h1, place_of_not_covered]
      rintro ⟨k, hk, h'⟩
      by_cases hkl : k = l
      · subst hkl
        rcases h' with h' | h'
        exacts [hv (h' ▸ G.even_ev k), h h'.symm]
      · rw [Function.update_of_ne hkl] at hk
        exact h1 ⟨k, hk, h'⟩

omit [Fintype V] [LinearOrder V] in
lemma not_covered_remove {b : E → Bool} (hb : Matching G b) {l : E} (hl : b l = true) :
    ¬ (Covered G (Function.update b l false) (G.ev l) ∨
      Covered G (Function.update b l false) (G.od l)) := by
  have key (k : E) (hk : Function.update b l false k = true)
      (h : G.ev k = G.ev l ∨ G.od k = G.od l) : False := by
    by_cases hkl : k = l
    · subst hkl; simp at hk
    · rw [Function.update_of_ne hkl] at hk
      exact hkl (hb k l hk hl h)
  rintro (⟨k, hk, h | h⟩ | ⟨k, hk, h | h⟩)
  · exact key k hk (Or.inl h)
  · exact G.odd_od k (h ▸ G.even_ev l)
  · exact G.odd_od l (h ▸ G.even_ev k)
  · exact key k hk (Or.inr h)

omit [Fintype V] [DecidableEq E] in
/-- Turning two dimers exchanges the fermions of the two odd sites. -/
lemma place_turn {b b' : E → Bool} (hb : Matching G b) (hb' : Matching G b') {k l k' l' : E}
    (hk : b k = true) (hl : b l = true) (hk' : b' k' = true) (hl' : b' l' = true)
    (h1 : G.od k' = G.od k) (h2 : G.od l' = G.od l) (h3 : G.ev k' = G.ev l)
    (h4 : G.ev l' = G.ev k)
    (hrest : ∀ i, G.od i ≠ G.od k → G.od i ≠ G.od l → b i = b' i) (v : V) :
    place G b' v = place G b (Equiv.swap (G.od k) (G.od l) v) := by
  by_cases hv : v = G.od k
  · rw [hv, Equiv.swap_apply_left, place_of_dimer hb hl, ← h1, place_of_dimer hb' hk', h3]
  by_cases hw : v = G.od l
  · rw [hw, Equiv.swap_apply_right, place_of_dimer hb hk, ← h2, place_of_dimer hb' hl', h4]
  rw [Equiv.swap_apply_of_ne_of_ne hv hw]
  by_cases hc : ∃ i, b i = true ∧ G.od i = v
  · obtain ⟨i, hi, rfl⟩ := hc
    rw [place_of_dimer hb hi, place_of_dimer hb' ((hrest i hv hw).symm.trans hi)]
  · have hc' : ¬ ∃ i, b' i = true ∧ G.od i = v := by
      rintro ⟨i, hi, rfl⟩
      exact hc ⟨i, (hrest i hv hw).trans hi, rfl⟩
    rw [place, place, dite_eq_right hc, dite_eq_right hc']

omit [Fintype V] in
/-- The state of the fermions after a turn. -/
lemma turn_places {b b' : E → Bool} (hb : Matching G b) (hb' : Matching G b') (p : P)
    (h : (Turnable G b p ∧ b' = turn G b p) ∨ (Returnable G b p ∧ b' = turnBack G b p)) (v : V) :
    place G b' v = place G b (Equiv.swap (G.od (G.side p 0)) (G.od (G.side p 2)) v) := by
  have h01 := G.side₀₁ p
  have h12 := G.side₁₂ p
  have h23 := G.side₂₃ p
  have h30 := G.side₃₀ p
  obtain ⟨n01, n02, n03, n12, n13, n23⟩ := side_ne (G := G) p
  have hi (i : E) (h0 : G.od i ≠ G.od (G.side p 0)) (h2 : G.od i ≠ G.od (G.side p 2)) :
      i ≠ G.side p 0 ∧ i ≠ G.side p 1 ∧ i ≠ G.side p 2 ∧ i ≠ G.side p 3 :=
    ⟨fun h ↦ h0 (by rw [h]), fun h ↦ h0 (by rw [h, h01]), fun h ↦ h2 (by rw [h]),
      fun h ↦ h2 (by rw [h, h23])⟩
  rcases h with ⟨⟨e0, e1, e2, e3⟩, rfl⟩ | ⟨⟨e0, e1, e2, e3⟩, rfl⟩
  · rw [h01, h23]
    refine place_turn hb hb' (k' := G.side p 0) (l' := G.side p 2) e1 e3 (by simp [turn])
      (by simp [turn, n02.symm, n12.symm]) h01 h23 h30.symm h12.symm (fun i h h' ↦ ?_) v
    obtain ⟨m0, m1, m2, m3⟩ := hi i (h01 ▸ h) (h23 ▸ h')
    simp [turn, m0, m1, m2, m3]
  · refine place_turn hb hb' (k' := G.side p 1) (l' := G.side p 3) e0 e2
      (by simp [turnBack, n13, n12]) (by simp [turnBack]) h01.symm h23.symm h12 h30
      (fun i h h' ↦ ?_) v
    obtain ⟨m0, m1, m2, m3⟩ := hi i h h'
    simp [turnBack, m0, m1, m2, m3]

omit [DecidableEq E] in
/-- A vector with given occupation numbers is a multiple of a vector of the occupation basis. -/
lemma eq_smul_of_number {M : Type*} [AddCommGroup M] [Module ℂ M]
    (β : Module.Basis (Finset V) ℂ M) (n : V → Module.End ℂ M)
    (hn : ∀ x S, n x (β S) = if x ∈ S then β S else 0) (S₀ : Finset V) (v : M)
    (hv : ∀ x, n x v = if x ∈ S₀ then v else 0) : v = β.repr v S₀ • β S₀ := by
  have key (x : V) (S : Finset V) : β.repr (n x v) S = if x ∈ S then β.repr v S else 0 := by
    have h : (Finsupp.lapply S ∘ₗ β.repr.toLinearMap ∘ₗ n x : M →ₗ[ℂ] ℂ) =
        (if x ∈ S then (1 : ℂ) else 0) • (Finsupp.lapply S ∘ₗ β.repr.toLinearMap) := by
      refine β.ext fun T ↦ ?_
      simp only [LinearMap.comp_apply, hn, LinearMap.smul_apply, LinearEquiv.coe_coe,
        Finsupp.lapply_apply, smul_eq_mul]
      by_cases hT : T = S
      · subst hT; split_ifs <;> simp
      · split_ifs <;> simp [Finsupp.single_eq_of_ne' hT]
    have h' := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, smul_eq_mul, ite_mul, one_mul, zero_mul] at h'
    exact h'
  refine β.ext_elem fun S ↦ ?_
  rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
  by_cases hS : S₀ = S
  · subst hS; simp
  · rw [Finsupp.single_eq_of_ne' hS, mul_zero]
    obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ S₀ ↔ x ∈ S) := by
      by_contra! h; exact hS (Finset.ext h)
    have h1 := key x S
    rw [hv] at h1
    by_cases h : x ∈ S₀
    · have h' : x ∉ S := fun h' ↦ hx ⟨fun _ ↦ h', fun _ ↦ h⟩
      simpa [h, h'] using h1
    · have h' : x ∈ S := by by_contra h'; exact hx ⟨fun h2 ↦ absurd h2 h, fun h2 ↦ absurd h2 h'⟩
      simpa [h, h'] using h1.symm

omit [LinearOrder V] [DecidableEq E] in
lemma mem_occupied {b : E → Bool} {x : V} : x ∈ occupied G b ↔ occ G b x := by
  simp [occupied]

variable (G) in
/-- The state of the fermions, ordered by their odd sites. -/
def fermionKet (b : E → Bool) : Fock V := fermions ((oddSites G).map (place G b))

omit [DecidableEq E] in
/-- The state of the fermions is plus or minus the state of the occupied sites. -/
lemma fermionKet_eq {b : E → Bool} (hb : Matching G b) :
    ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ fermionKet G b = z • FermionFock.basis V (occupied G b) := by
  rw [← toFinset_places hb]; exact fermions_eq (nodup_places hb)

lemma fermionKet_add {b : E → Bool} (hb : Matching G b) {l : E}
    (hl : ¬ (Covered G b (G.ev l) ∨ Covered G b (G.od l))) :
    cdag (G.ev l) (c (G.od l) (fermionKet G b)) = fermionKet G (Function.update b l true) ∧
      cdag (G.od l) (c (G.ev l) (fermionKet G (Function.update b l true))) = fermionKet G b := by
  have hp := place_add hb hl
  have ho : place G b (G.od l) = G.od l := place_of_not_covered (not_or.1 hl).2
  have hmem : G.od l ∈ oddSites G := mem_oddSites.2 (G.odd_od l)
  have hb' := hb.add hl
  have hp' : place G (Function.update b l true) (G.od l) = G.ev l := place_of_dimer hb' (by simp)
  constructor
  · rw [fermionKet, hop_fermions _ (nodup_places hb) (List.mem_map.2 ⟨_, hmem, ho⟩), List.map_map,
      fermionKet]
    refine congrArg _ (List.map_congr_left fun v hv ↦ ?_)
    have hv' := mem_oddSites.1 hv
    rw [hp v hv', Function.comp_apply]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h, ho]⟩ rfl rfl
    exact place_injOn hb hv' (G.odd_od l) (h.trans ho.symm)
  · rw [fermionKet, hop_fermions _ (nodup_places hb') (List.mem_map.2 ⟨_, hmem, hp'⟩),
      List.map_map, fermionKet]
    refine congrArg _ (List.map_congr_left fun v hv ↦ ?_)
    have hv' := mem_oddSites.1 hv
    rw [Function.comp_apply]
    by_cases h : v = G.od l
    · rw [h, hp', ho, ite_eq_left rfl]
    · rw [ite_eq_right fun h' ↦ h (place_injOn hb' hv' (G.odd_od l) (h'.trans hp'.symm)),
        hp v hv', ite_eq_right h]

lemma fermionKet_turn {b b' : E → Bool} (hb : Matching G b) (hb' : Matching G b') (p : P)
    (h : (Turnable G b p ∧ b' = turn G b p) ∨ (Returnable G b p ∧ b' = turnBack G b p)) :
    fermionKet G b' = (-1 : ℂ) • fermionKet G b := by
  have hs := fermions_swap (l := oddSites G) (Finset.nodup_toList _) (place G b)
    (mem_oddSites.2 (G.odd_od (G.side p 0))) (mem_oddSites.2 (G.odd_od (G.side p 2)))
    (G.od_ne p)
  rw [neg_one_smul, fermionKet, fermionKet, ← hs]
  exact congrArg _ (List.map_congr_left fun v _ ↦ turn_places hb hb' p h v)

omit [Fintype V] [LinearOrder V] in
lemma update_remove {b : E → Bool} {l : E} (hl : b l = true) :
    Function.update (Function.update b l false) l true = b := by
  rw [Function.update_idem, ← hl, Function.update_eq_self]

variable (G) in
open Classical in
/-- **The fermions.** A turned pair of dimers has the sign `-1`. -/
def fermionMatter : Matter G (cdag (n := V)) c (-1) where
  ket := fermionKet G
  sq := by norm_num
  number_sq x v := LinearMap.congr_fun (number_mul_self x) v
  number_ket b x hb := by
    obtain ⟨z, -, h⟩ := fermionKet_eq hb
    have := number_basis x (occupied G b)
    rw [number, Module.End.mul_apply] at this
    rw [h, map_smul, map_smul, this, smul_ite, smul_zero]
    exact if_congr mem_occupied rfl rfl
  create b l hb hl := by
    split_ifs with h
    · by_cases ho : Covered G b (G.od l)
      · obtain ⟨z, -, hz⟩ := fermionKet_eq hb
        rw [hz, map_smul, c_basis_of_notMem, smul_zero, map_zero]
        rw [mem_occupied, occ, ite_eq_right (G.odd_od l)]
        exact not_not.2 ho
      · obtain ⟨z, -, hz⟩ := fermionKet_eq hb
        have he : G.ev l ∈ occupied G b := by
          rw [mem_occupied, occ, ite_eq_left (G.even_ev l)]; exact h.resolve_right ho
        have hne : G.od l ≠ G.ev l := fun h' ↦ G.odd_od l (h' ▸ G.even_ev l)
        have h1 := LinearMap.congr_fun (c_cdag (G.od l) (G.ev l)) (fermionKet G b)
        rw [ite_eq_right hne, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply] at h1
        have h2 : cdag (G.ev l) (fermionKet G b) = 0 := by
          rw [hz, map_smul, cdag_basis_of_mem he, smul_zero]
        rw [h2, map_zero, zero_add] at h1
        exact h1
    · exact (fermionKet_add hb h).1
  remove b l hb hl := by
    have := (fermionKet_add (hb.remove l) (not_covered_remove hb hl)).2
    rwa [update_remove hl] at this
  ket_turn b p hb hp := fermionKet_turn hb (hb.turn hp) p (Or.inl ⟨hp, rfl⟩)
  ket_turnBack b p hb hp := fermionKet_turn hb (hb.turnBack hp) p (Or.inr ⟨hp, rfl⟩)
  eq_smul_ket b hb v hv := by
    obtain ⟨z, hz, h⟩ := fermionKet_eq hb
    have h1 := eq_smul_of_number (FermionFock.basis V) (fun x ↦ number x)
      (fun x S ↦ by rw [number_basis]) (occupied G b) v
      (fun x ↦ (hv x).trans (if_congr mem_occupied.symm rfl rfl))
    refine ⟨(FermionFock.basis V).repr v (occupied G b) * z, ?_⟩
    rw [h, smul_smul, mul_assoc, show z * z = 1 by rcases hz with rfl | rfl <;> norm_num, mul_one]
    exact h1
  ket_ne_zero b hb := by
    obtain ⟨z, hz, h⟩ := fermionKet_eq hb
    rw [h]
    exact smul_ne_zero (by rcases hz with rfl | rfl <;> norm_num) (Module.Basis.ne_zero _ _)

/-! ### Hard-core bosons -/

lemma occupied_add {b : E → Bool} (hb : Matching G b) {l : E}
    (hl : ¬ (Covered G b (G.ev l) ∨ Covered G b (G.od l))) :
    G.od l ∈ occupied G b ∧ G.ev l ∉ occupied G b ∧
      occupied G (Function.update b l true) = insert (G.ev l) ((occupied G b).erase (G.od l)) := by
  have h1 : G.od l ∈ occupied G b := by
    rw [mem_occupied, occ, ite_eq_right (G.odd_od l)]; exact (not_or.1 hl).2
  have h2 : G.ev l ∉ occupied G b := by
    rw [mem_occupied, occ, ite_eq_left (G.even_ev l)]; exact (not_or.1 hl).1
  refine ⟨h1, h2, ?_⟩
  have ho : place G b (G.od l) = G.od l := place_of_not_covered (not_or.1 hl).2
  ext x
  rw [mem_occupied, occ_iff (hb.add hl), mem_insert, mem_erase, mem_occupied, occ_iff hb]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [place_add hb hl v hv]
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr ⟨fun h' ↦ h (place_injOn hb hv (G.odd_od l) (h'.trans ho.symm)), v, hv, rfl⟩
  · rintro (rfl | ⟨hx, v, hv, rfl⟩)
    · exact ⟨G.od l, G.odd_od l, by rw [place_add hb hl _ (G.odd_od l), ite_eq_left rfl]⟩
    · refine ⟨v, hv, ?_⟩
      rw [place_add hb hl v hv, ite_eq_right fun h ↦ hx (by rw [h, ho])]

lemma occupied_turn {b b' : E → Bool} (hb : Matching G b) (hb' : Matching G b') (p : P)
    (h : (Turnable G b p ∧ b' = turn G b p) ∨ (Returnable G b p ∧ b' = turnBack G b p)) :
    occupied G b' = occupied G b := by
  have ho (v : V) (hv : ¬ G.even v) :
      ¬ G.even (Equiv.swap (G.od (G.side p 0)) (G.od (G.side p 2)) v) := by
    rw [Equiv.swap_apply_def]; split_ifs
    exacts [G.odd_od _, G.odd_od _, hv]
  ext x
  rw [mem_occupied, mem_occupied, occ_iff hb, occ_iff hb']
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, ho v hv, (turn_places hb hb' p h v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, ho v hv, by rw [turn_places hb hb' p h, Equiv.swap_apply_self]⟩

omit [Fintype V] in
lemma bosonNumber_single (x : V) (S : Finset V) (z : ℂ) :
    bosonCr x (bosonAn x (Finsupp.single S z)) = if x ∈ S then Finsupp.single S z else 0 := by
  rw [bosonAn_single]
  split_ifs with h
  · rw [bosonCr_single, ite_eq_right (notMem_erase x S), insert_erase h]
  · exact map_zero _

variable (G) in
open Classical in
/-- **The hard-core bosons.** A turned pair of dimers has the sign `1`. -/
def bosonMatter : Matter G (bosonCr (V := V)) bosonAn 1 where
  ket b := Finsupp.single (occupied G b) 1
  sq := one_mul 1
  number_sq x v := by
    have h : bosonCr x * bosonAn x * (bosonCr x * bosonAn x) = bosonCr x * bosonAn x := by
      refine Finsupp.lhom_ext fun S z ↦ ?_
      simp only [Module.End.mul_apply, bosonNumber_single]
      split_ifs with h
      · rw [bosonNumber_single, ite_eq_left h]
      · simp
    exact LinearMap.congr_fun h v
  number_ket b x _ := by
    rw [bosonNumber_single]; exact if_congr mem_occupied rfl rfl
  create b l hb _ := by
    split_ifs with h
    · rw [bosonAn_single]
      split_ifs with h'
      · rw [mem_occupied, occ, ite_eq_right (G.odd_od l)] at h'
        have he : G.ev l ∈ occupied G b := by
          rw [mem_occupied, occ, ite_eq_left (G.even_ev l)]; exact h.resolve_right h'
        have hne : G.ev l ≠ G.od l := fun h' ↦ G.odd_od l (h' ▸ G.even_ev l)
        rw [bosonCr_single, ite_eq_left (mem_erase.2 ⟨hne, he⟩)]
      · exact map_zero _
    · obtain ⟨h1, h2, h3⟩ := occupied_add hb h
      rw [bosonAn_single, ite_eq_left h1, bosonCr_single,
        ite_eq_right fun h ↦ h2 (mem_of_mem_erase h), h3]
  remove b l hb hl := by
    obtain ⟨h1, h2, h3⟩ := occupied_add (hb.remove l) (not_covered_remove hb hl)
    rw [update_remove hl] at h3
    have h4 : G.ev l ∉ (occupied G (Function.update b l false)).erase (G.od l) :=
      fun h ↦ h2 (mem_of_mem_erase h)
    rw [h3, bosonAn_single, ite_eq_left (mem_insert_self _ _), erase_insert h4, bosonCr_single,
      ite_eq_right (notMem_erase _ _), insert_erase h1]
  ket_turn b p hb hp := by
    rw [one_smul, occupied_turn hb (hb.turn hp) p (Or.inl ⟨hp, rfl⟩)]
  ket_turnBack b p hb hp := by
    rw [one_smul, occupied_turn hb (hb.turnBack hp) p (Or.inr ⟨hp, rfl⟩)]
  eq_smul_ket b _ v hv := by
    refine ⟨_, eq_smul_of_number Finsupp.basisSingleOne (fun x ↦ bosonCr x * bosonAn x)
      (fun x S ↦ ?_) (occupied G b) v fun x ↦ ?_⟩
    · rw [Finsupp.coe_basisSingleOne, Module.End.mul_apply, bosonNumber_single]
    · exact (hv x).trans (if_congr mem_occupied.symm rfl rfl)
  ket_ne_zero b _ := by simp

/-! ### The equivalence -/

variable [Fintype E]

variable (G) in
/-- The equivalence of the sectors `(d, -d)` of the bosons and of the fermions. -/
def fermionEquiv : gaussSector G (bosonCr (V := V)) bosonAn ≃ₗ[ℂ]
    gaussSector G (cdag (n := V)) c := (bosonMatter G).equiv (fermionMatter G)

/-- The sector of the bosons is spanned by the states of the configurations which satisfy the Gauss
law, and the equivalence sends each of them to plus or minus the same configuration. -/
theorem fermionEquiv_state {b : E → Bool} (hb : Matching G b) :
    ∃ z : ℂ, (z = 1 ∨ z = -1) ∧
      (fermionEquiv G ⟨Finsupp.single b (Finsupp.single (occupied G b) 1),
        (bosonMatter G).state_mem hb⟩ : Space E (Fock V)) =
        z • Finsupp.single b (FermionFock.basis V (occupied G b)) := by
  obtain ⟨z, hz, h⟩ := fermionKet_eq hb
  refine ⟨z, hz, ((bosonMatter G).equiv_state (fermionMatter G) hb).trans ?_⟩
  rw [Finsupp.smul_single, ← h]; rfl

instance : Module.Finite ℂ (gaussSector G (cdag (n := V)) c) :=
  Module.Finite.of_basis (fermionMatter G).basis

instance : Module.Finite ℂ (gaussSector G (bosonCr (V := V)) bosonAn) :=
  Module.Finite.of_basis (bosonMatter G).basis

variable [Fintype P]

/-- **Fermions at `J` are hard-core bosons at `-J`** in the sector `(d, -d)`. -/
theorem fermionEquiv_sectorHamiltonian (t W J : ℂ) (Φ : gaussSector G (bosonCr (V := V)) bosonAn) :
    fermionEquiv G ((bosonMatter G).sectorHamiltonian t W (-J) Φ) =
      (fermionMatter G).sectorHamiltonian t W J (fermionEquiv G Φ) :=
  (bosonMatter G).equiv_sectorHamiltonian (fermionMatter G) t W (by ring) Φ

/-- The spectra agree, with multiplicities. -/
theorem charpoly_sectorHamiltonian (t W J : ℂ) :
    ((fermionMatter G).sectorHamiltonian t W J).charpoly =
      ((bosonMatter G).sectorHamiltonian t W (-J)).charpoly := by
  rw [← LinearEquiv.charpoly_conj (fermionEquiv G) ((bosonMatter G).sectorHamiltonian t W (-J))]
  congr 1
  refine LinearMap.ext fun Φ ↦ ?_
  rw [LinearEquiv.conj_apply_apply, fermionEquiv_sectorHamiltonian, LinearEquiv.apply_symm_apply]

/-- **The claim of arXiv:2512.14833**, for its Hamiltonian without the plaquette term, on every
finite bipartite graph: the spectra for fermions and for hard-core bosons agree in the sector
`(d, -d)`, with multiplicities. So the partition functions agree. -/
theorem charpoly_sectorHamiltonian_zero (t W : ℂ) :
    ((fermionMatter G).sectorHamiltonian t W 0).charpoly =
      ((bosonMatter G).sectorHamiltonian t W 0).charpoly := by
  rw [charpoly_sectorHamiltonian, neg_zero]

end LGT.QuantumLinkDimers
