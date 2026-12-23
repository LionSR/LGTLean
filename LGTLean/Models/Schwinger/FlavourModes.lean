/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Flavours
import LGTLean.Realization.FermionFockSign
import Mathlib.Order.Prod.Lex.Basic

/-!
# The Jordan–Wigner transformation of fermions with several flavours

A site with fermions of the flavours `Φ` is a set of `|Φ|` spins one half, one for each flavour,
the spin up standing for an occupied mode. With the modes `(v, a)` of all sites in lexicographic
order, first the site and then the flavour, the fermions of the matter alone become

`ψ_{v,a} = ∏_{k < (v,a)} (-σᶻ_k) σ⁻_{v,a}`, `ψ†_{v,a} = ∏_{k < (v,a)} (-σᶻ_k) σ⁺_{v,a}`:

the parities of the preceding sites, which the lattice gauge theory uses, and the signs of the
Fock space of one site together are the Jordan–Wigner string of the chain of spins. A bilinear of
two modes keeps the string strictly between them. This holds for any finite ordered set of sites
and any finite ordered set of flavours.

Source: Bañuls, Cichy, Cirac, Jansen and Kühn, arXiv:1611.00705, section on the spin formulation,
`φ_k = ∏_{l<k} (iσᶻ_l) σ⁻_k` with `φ_{n,f} = φ_{nF+f}`. The factors `iσᶻ` in place of `-σᶻ` multiply
`φ_k` by the phase `(-i)^k`.

## Main definitions

* `LGT.Schwinger.spinUp`, `LGT.Schwinger.spinDown`, `LGT.Schwinger.spinZ` — `σ⁺_k`, `σ⁻_k`,
  `σᶻ_k`.
* `LGT.Schwinger.spinString` — `∏_{k ∈ J} (ζ σᶻ_k)`.

## Main results

* `LGT.Schwinger.jwCreation_eq_spin`, `LGT.Schwinger.jwAnnihilation_eq_spin` — the
  Jordan–Wigner transformation.
* `LGT.Schwinger.jwCreation_mul_jwAnnihilation_of_lt`,
  `LGT.Schwinger.jwCreation_mul_jwAnnihilation_of_gt` — hopping between two modes.
* `LGT.Schwinger.flavourBilinear_diagonal_eq_spin` — the mass terms `Σ_a m_a (1 + σᶻ_{v,a})/2`.
-/

open ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open FermionFock AbelianFlux

variable {G : Type*} [Group G] {V : Type*} [Fintype V] [LinearOrder V] {Φ : Type*} [Fintype Φ]
  [LinearOrder Φ]

/-! ### The spins -/

/-- The mode `k` with its spin up, the other modes as in `s`. -/
def fillMode (k : V ×ₗ Φ) (s : V → Finset Φ) : V → Finset Φ :=
  Function.update s (ofLex k).1 (insert (ofLex k).2 (s (ofLex k).1))

/-- The mode `k` with its spin down, the other modes as in `s`. -/
def emptyMode (k : V ×ₗ Φ) (s : V → Finset Φ) : V → Finset Φ :=
  Function.update s (ofLex k).1 ((s (ofLex k).1).erase (ofLex k).2)

/-- The mode `k` is occupied, its spin is up. -/
def Occupied (s : V → Finset Φ) (k : V ×ₗ Φ) : Prop :=
  (ofLex k).2 ∈ s (ofLex k).1

instance (s : V → Finset Φ) (k : V ×ₗ Φ) : Decidable (Occupied s k) :=
  inferInstanceAs (Decidable ((ofLex k).2 ∈ s (ofLex k).1))

omit [Fintype V] [Fintype Φ] in
theorem occupied_fillMode_of_ne {k l : V ×ₗ Φ} (h : l ≠ k) (s : V → Finset Φ) :
    Occupied (fillMode k s) l ↔ Occupied s l := by
  rw [Occupied, Occupied, fillMode]
  by_cases h1 : (ofLex l).1 = (ofLex k).1
  · have h2 : (ofLex l).2 ≠ (ofLex k).2 := fun h2 ↦ h (ofLex.injective (Prod.ext h1 h2))
    rw [h1, Function.update_self, Finset.mem_insert, or_iff_right h2]
  · rw [Function.update_of_ne h1]

omit [Fintype V] [Fintype Φ] in
theorem occupied_emptyMode_of_ne {k l : V ×ₗ Φ} (h : l ≠ k) (s : V → Finset Φ) :
    Occupied (emptyMode k s) l ↔ Occupied s l := by
  rw [Occupied, Occupied, emptyMode]
  by_cases h1 : (ofLex l).1 = (ofLex k).1
  · have h2 : (ofLex l).2 ≠ (ofLex k).2 := fun h2 ↦ h (ofLex.injective (Prod.ext h1 h2))
    rw [h1, Function.update_self, Finset.mem_erase, and_iff_right h2]
  · rw [Function.update_of_ne h1]

omit [Fintype V] [Fintype Φ] in
theorem not_occupied_emptyMode (k : V ×ₗ Φ) (s : V → Finset Φ) : ¬Occupied (emptyMode k s) k := by
  simp [Occupied, emptyMode]

/-- The value of `σᶻ_k`: `1` when the mode is occupied and `-1` when it is empty. -/
def spinValue (s : V → Finset Φ) (k : V ×ₗ Φ) : ℂ :=
  if Occupied s k then 1 else -1

/-- The operator `σᶻ_k`. -/
def spinZ (k : V ×ₗ Φ) : Module.End ℂ ((V → Finset Φ) →₀ ℂ) :=
  diagEnd fun s ↦ spinValue s k

/-- The operator `σ⁺_k`. -/
def spinUp (k : V ×ₗ Φ) : Module.End ℂ ((V → Finset Φ) →₀ ℂ) :=
  shiftEnd ℂ (fillMode k) * diagEnd fun s ↦ if Occupied s k then 0 else 1

/-- The operator `σ⁻_k`. -/
def spinDown (k : V ×ₗ Φ) : Module.End ℂ ((V → Finset Φ) →₀ ℂ) :=
  shiftEnd ℂ (emptyMode k) * diagEnd fun s ↦ if Occupied s k then 1 else 0

/-- The string `∏_{k ∈ J} (ζ σᶻ_k)` of commuting operators. -/
def spinString (ζ : ℂ) (J : Finset (V ×ₗ Φ)) : Module.End ℂ ((V → Finset Φ) →₀ ℂ) :=
  diagEnd fun s ↦ ∏ k ∈ J, ζ * spinValue s k

omit [Fintype V] [Fintype Φ] in
theorem spinUp_single (k : V ×ₗ Φ) (s : V → Finset Φ) (r : ℂ) :
    spinUp k (Finsupp.single s r) =
      if Occupied s k then 0 else Finsupp.single (fillMode k s) r := by
  rw [spinUp, Module.End.mul_apply, diagEnd_single, shiftEnd_single]
  split_ifs <;> simp

omit [Fintype V] [Fintype Φ] in
theorem spinDown_single (k : V ×ₗ Φ) (s : V → Finset Φ) (r : ℂ) :
    spinDown k (Finsupp.single s r) =
      if Occupied s k then Finsupp.single (emptyMode k s) r else 0 := by
  rw [spinDown, Module.End.mul_apply, diagEnd_single, shiftEnd_single]
  split_ifs <;> simp

omit [Fintype V] [LinearOrder V] [Fintype Φ] in
/-- A string of the factors `ζ σᶻ` is the string of the factors `σᶻ` times `ζ ^ |J|`. -/
theorem spinString_eq_smul (ζ ξ : ℂ) (J : Finset (V ×ₗ Φ)) :
    spinString (ζ * ξ) J = ζ ^ J.card • spinString ξ J := by
  rw [spinString, spinString, ← diagEnd_const_mul]
  congr 1
  funext s
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ mul_assoc _ _ _

omit [Fintype V] [Fintype Φ] in
/-- The string over a union of disjoint sets of modes. -/
theorem spinString_insert (ζ : ℂ) {J : Finset (V ×ₗ Φ)} {k : V ×ₗ Φ} (hk : k ∉ J) :
    spinString ζ (insert k J) = ζ • spinZ k * spinString ζ J := by
  rw [spinString, spinZ, spinString, ← diagEnd_const_mul, diagEnd_mul]
  congr 1
  funext s
  rw [Finset.prod_insert hk, Pi.mul_apply]

/-! ### The signs of the string -/

/-- The sign of the string `∏_{k ∈ J} (-σᶻ_k)`. -/
def stringSign (J : Finset (V ×ₗ Φ)) (s : V → Finset Φ) : ℂ :=
  ∏ k ∈ J, -1 * spinValue s k

omit [Fintype V] [LinearOrder V] [Fintype Φ] in
theorem stringSign_congr {J : Finset (V ×ₗ Φ)} {s s' : V → Finset Φ}
    (h : ∀ k ∈ J, (Occupied s k ↔ Occupied s' k)) : stringSign J s = stringSign J s' :=
  Finset.prod_congr rfl fun k hk ↦ by rw [spinValue, spinValue, ite_congr (propext (h k hk))]
                                      · exact fun _ ↦ rfl
                                      · exact fun _ ↦ rfl

omit [Fintype V] [LinearOrder V] [Fintype Φ] in
theorem stringSign_mul_self (J : Finset (V ×ₗ Φ)) (s : V → Finset Φ) :
    stringSign J s * stringSign J s = 1 := by
  rw [stringSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [spinValue]
  split_ifs <;> norm_num

/-- **The string of the modes before `(v, a)`** consists of the parities of the sites before `v`
and the sign of the modes of the site `v` before `a`. -/
theorem stringSign_lt (v : V) (a : Φ) (s : V → Finset Φ) :
    stringSign (Finset.univ.filter (· < toLex (v, a))) s =
      (∏ w ∈ Finset.univ.filter (· < v), (-1 : ℂ) ^ (s w).card) *
        (-1) ^ ((s v).filter (· < a)).card := by
  have hval : ∀ w b, -1 * spinValue s (toLex (w, b)) = if b ∈ s w then (-1 : ℂ) else 1 :=
    fun w b ↦ by
      change -1 * (if b ∈ s w then (1 : ℂ) else -1) = _
      split_ifs <;> norm_num
  have hall : ∀ (t : Finset Φ), ∏ b, (if b ∈ t then (-1 : ℂ) else 1) = (-1) ^ t.card := fun t ↦ by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [stringSign, Finset.prod_filter, ← toLex.prod_comp, Fintype.prod_prod_type]
  simp only [hval, Prod.Lex.toLex_lt_toLex]
  have hrow : ∀ w, (∏ b, if w < v ∨ w = v ∧ b < a then (if b ∈ s w then (-1 : ℂ) else 1) else 1) =
      (if w < v then (-1 : ℂ) ^ (s w).card else 1) *
        if w = v then (-1 : ℂ) ^ ((s v).filter (· < a)).card else 1 := fun w ↦ by
    rcases lt_trichotomy w v with h | rfl | h
    · simp only [h, true_or, h.ne, ↓reduceIte, mul_one, hall]
    · simp only [lt_irrefl, true_and, false_or, ↓reduceIte, one_mul]
      rw [← hall]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      simp only [Finset.mem_filter]
      split_ifs <;> tauto
    · simp [h.not_gt, h.ne']
  rw [Finset.prod_congr rfl fun w _ ↦ hrow w, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    ite_eq_left (Finset.mem_univ v), Finset.prod_filter]

/-! ### The Jordan–Wigner transformation -/

variable (c : G →* ℂˣ) (bg : V → ℤ)

/-- The fermions of the matter alone, with the parities of the sites as strings. -/
abbrev flavourMatter : GaugeSystem (Lattice.noLinks V) (scalarRep c Φ) (fun _ ↦ ℂ)
    (fun _ ↦ Module.End ℂ (Finset Φ →₀ ℂ)) (Module.End ℂ ((V → Finset Φ) →₀ ℂ)) :=
  matterAlone fun v ↦ flavourSite c (bg v)

theorem jwStringOn_flavour_single (J : Finset V) (s : V → Finset Φ) (r : ℂ) :
    (flavourMatter c bg).jwStringOn (fun _ ↦ flavourParity Φ) J (Finsupp.single s r) =
      Finsupp.single s ((∏ v ∈ J, (-1 : ℂ) ^ (s v).card) * r) := by
  have hsite : ∀ (v : V) (r : ℂ), siteOp (X := fun _ : V ↦ Finset Φ) v (flavourParity Φ)
      (Finsupp.single s r) = Finsupp.single s ((-1 : ℂ) ^ (s v).card * r) := fun v r ↦ by
    have hr : Finsupp.single s r = r • Finsupp.single s (1 : ℂ) := by simp
    rw [hr, map_smul, siteOp_single, flavourParity, diagEnd_single, Finsupp.mapDomain_single,
      Function.update_eq_self, mul_one, Finsupp.smul_single, smul_eq_mul, mul_comm]
  induction J using Finset.induction_on generalizing r with
  | empty => simp [GaugeSystem.jwStringOn_empty]
  | insert v J hv ih =>
    have hd := Finset.disjoint_singleton_left.mpr hv
    rw [Finset.insert_eq, GaugeSystem.jwStringOn_union _ _ hd,
      GaugeSystem.jwStringOn_singleton, Module.End.mul_apply, ih, ← Finset.insert_eq,
      Finset.prod_insert hv, mul_assoc]
    exact hsite v _

theorem jwAnnihilation_flavour_single (v : V) (a : Φ) (s : V → Finset Φ) :
    (flavourMatter c bg).jwAnnihilation (fun _ ↦ flavourParity Φ) v a (Finsupp.single s 1) =
      if Occupied s (toLex (v, a)) then
        Finsupp.single (emptyMode (toLex (v, a)) s)
          (stringSign (Finset.univ.filter (· < toLex (v, a))) s) else 0 := by
  change ((flavourMatter c bg).jwStringOn _ _) (siteOp v (basisConj Φ (FermionFock.c a)) _) = _
  rw [siteOp_single, basisConj_c_single]
  change _ = if a ∈ s v then _ else _
  split_ifs with ha
  · rw [Finsupp.mapDomain_single, jwStringOn_flavour_single,
      insertSign_eq (Finset.notMem_erase _ _), mul_one, stringSign_lt]
    congr 2
    · refine Finset.prod_congr rfl fun w hw ↦ ?_
      rw [Function.update_of_ne (Finset.mem_filter.mp hw).2.ne]
    · congr 2
      ext b
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
  · rw [Finsupp.mapDomain_zero, map_zero]

theorem jwCreation_flavour_single (v : V) (a : Φ) (s : V → Finset Φ) :
    (flavourMatter c bg).jwCreation (fun _ ↦ flavourParity Φ) v a (Finsupp.single s 1) =
      if Occupied s (toLex (v, a)) then 0 else
        Finsupp.single (fillMode (toLex (v, a)) s)
          (stringSign (Finset.univ.filter (· < toLex (v, a))) s) := by
  change ((flavourMatter c bg).jwStringOn _ _) (siteOp v (basisConj Φ (cdag a)) _) = _
  rw [siteOp_single, basisConj_cdag_single]
  change _ = if a ∈ s v then _ else _
  split_ifs with ha
  · rw [Finsupp.mapDomain_zero, map_zero]
  · rw [Finsupp.mapDomain_single, jwStringOn_flavour_single, insertSign_eq ha, mul_one,
      stringSign_lt]
    congr 2
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    rw [Function.update_of_ne (Finset.mem_filter.mp hw).2.ne]

/-- **The Jordan–Wigner transformation**, `ψ_{v,a} = ∏_{k < (v,a)} (-σᶻ_k) σ⁻_{v,a}`. -/
theorem jwAnnihilation_eq_spin (v : V) (a : Φ) :
    (flavourMatter c bg).jwAnnihilation (fun _ ↦ flavourParity Φ) v a =
      spinString (-1) (Finset.univ.filter (· < toLex (v, a))) * spinDown (toLex (v, a)) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    jwAnnihilation_flavour_single, Module.End.mul_apply, spinDown_single]
  split_ifs with h
  · rw [spinString, diagEnd_single, mul_one]
    congr 1
    exact stringSign_congr fun k hk ↦
      (occupied_emptyMode_of_ne (Finset.mem_filter.mp hk).2.ne s).symm
  · rw [map_zero]

/-- **The Jordan–Wigner transformation**, `ψ†_{v,a} = ∏_{k < (v,a)} (-σᶻ_k) σ⁺_{v,a}`. -/
theorem jwCreation_eq_spin (v : V) (a : Φ) :
    (flavourMatter c bg).jwCreation (fun _ ↦ flavourParity Φ) v a =
      spinString (-1) (Finset.univ.filter (· < toLex (v, a))) * spinUp (toLex (v, a)) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    jwCreation_flavour_single, Module.End.mul_apply, spinUp_single]
  split_ifs with h
  · rw [map_zero]
  · rw [spinString, diagEnd_single, mul_one]
    congr 1
    exact stringSign_congr fun k hk ↦
      (occupied_fillMode_of_ne (Finset.mem_filter.mp hk).2.ne s).symm

/-! ### Bilinears of two modes -/

/-- The modes strictly between `k` and `l`. -/
def modesBetween (k l : V ×ₗ Φ) : Finset (V ×ₗ Φ) :=
  Finset.univ.filter fun j ↦ k < j ∧ j < l

/-- The string up to `l` is the string up to `k`, the mode `k` and the string between. -/
theorem stringSign_lt_eq_mul {k l : V ×ₗ Φ} (h : k < l) {s : V → Finset Φ}
    (hk : ¬Occupied s k) :
    stringSign (Finset.univ.filter (· < l)) s =
      stringSign (Finset.univ.filter (· < k)) s * stringSign (modesBetween k l) s := by
  have hU : (Finset.univ.filter (· < l) : Finset (V ×ₗ Φ)) =
      insert k (Finset.univ.filter (· < k) ∪ modesBetween k l) := by
    ext j
    simp only [modesBetween, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_union]
    rcases lt_trichotomy j k with h' | rfl | h'
    · simp [h', h'.trans h]
    · simp [h]
    · simp [h', h'.not_gt, h'.ne']
  have hd : Disjoint (Finset.univ.filter (· < k) : Finset (V ×ₗ Φ)) (modesBetween k l) :=
    Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ h1.not_gt h2.1
  rw [stringSign, hU, Finset.prod_insert (by simp [modesBetween]), Finset.prod_union hd, spinValue,
    ite_eq_right hk, ← stringSign, ← stringSign]
  norm_num

/-- **Hopping to an earlier mode**: for `(v, a) < (w, b)`,
`ψ†_{v,a} ψ_{w,b} = σ⁺_{v,a} ∏_{(v,a) < k < (w,b)} (-σᶻ_k) σ⁻_{w,b}`. Source: arXiv:1611.00705, the
hopping term of `spin_hamiltonian_raw`. -/
theorem jwCreation_mul_jwAnnihilation_of_lt {v w : V} {a b : Φ} (h : toLex (v, a) < toLex (w, b)) :
    (flavourMatter c bg).jwCreation (fun _ ↦ flavourParity Φ) v a *
        (flavourMatter c bg).jwAnnihilation (fun _ ↦ flavourParity Φ) w b =
      spinUp (toLex (v, a)) * spinString (-1) (modesBetween (toLex (v, a)) (toLex (w, b))) *
        spinDown (toLex (w, b)) := by
  rw [jwCreation_eq_spin, jwAnnihilation_eq_spin]
  generalize toLex (v, a) = k at h ⊢
  generalize toLex (w, b) = l at h ⊢
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply]
  rw [spinDown_single]
  split_ifs with hl
  swap
  · simp only [map_zero]
  generalize emptyMode l s = s'
  rw [spinString, spinString, spinString, diagEnd_single, diagEnd_single, spinUp_single,
    spinUp_single]
  split_ifs with hk
  · rw [map_zero]
  rw [diagEnd_single]
  congr 1
  change stringSign _ _ * (stringSign _ _ * 1) = stringSign _ _ * 1
  rw [stringSign_congr (s' := s') fun j hj ↦
    occupied_fillMode_of_ne (Finset.mem_filter.mp hj).2.ne s', stringSign_lt_eq_mul h hk, mul_one,
    mul_one, ← mul_assoc, stringSign_mul_self, one_mul]

/-- **Hopping to a later mode**: for `(v, a) < (w, b)`,
`ψ†_{w,b} ψ_{v,a} = σ⁺_{w,b} ∏_{(v,a) < k < (w,b)} (-σᶻ_k) σ⁻_{v,a}`. -/
theorem jwCreation_mul_jwAnnihilation_of_gt {v w : V} {a b : Φ} (h : toLex (v, a) < toLex (w, b)) :
    (flavourMatter c bg).jwCreation (fun _ ↦ flavourParity Φ) w b *
        (flavourMatter c bg).jwAnnihilation (fun _ ↦ flavourParity Φ) v a =
      spinUp (toLex (w, b)) * spinString (-1) (modesBetween (toLex (v, a)) (toLex (w, b))) *
        spinDown (toLex (v, a)) := by
  rw [jwCreation_eq_spin, jwAnnihilation_eq_spin]
  generalize toLex (v, a) = k at h ⊢
  generalize toLex (w, b) = l at h ⊢
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply]
  rw [spinDown_single]
  split_ifs with hl
  swap
  · simp only [map_zero]
  have hk := not_occupied_emptyMode k s
  generalize emptyMode k s = s' at hk ⊢
  rw [spinString, spinString, spinString, diagEnd_single, diagEnd_single, spinUp_single,
    spinUp_single]
  split_ifs with hl'
  · rw [map_zero]
  rw [diagEnd_single]
  congr 1
  change stringSign _ _ * (stringSign _ _ * 1) = stringSign _ _ * 1
  rw [stringSign_congr (s' := s') fun j hj ↦
    occupied_fillMode_of_ne (Finset.mem_filter.mp hj).2.ne s', stringSign_lt_eq_mul h hk, mul_one,
    mul_one, mul_right_comm, stringSign_mul_self, one_mul]

/-! ### Neighbouring sites and diagonal terms -/

omit [Fintype V] in
/-- A diagonal bilinear of a site in terms of the spins: `Σ_a m_a (1 + σᶻ_{v,a})/2`. -/
theorem flavourBilinear_diagonal_eq_spin [Finite V] (v : V) (m : Φ → ℂ) :
    siteOp (X := fun _ : V ↦ Finset Φ) v (flavourBilinear (Matrix.diagonal m)) =
      ∑ a, (m a / 2) • (1 + spinZ (toLex (v, a))) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, siteOp_single,
    flavourBilinear_diagonal, diagEnd_single, Finsupp.mapDomain_single, Function.update_eq_self,
    mul_one, LinearMap.sum_apply]
  have h : ∀ a, ((m a / 2) • (1 + spinZ (toLex (v, a)))) (Finsupp.single s 1) =
      Finsupp.single s (if a ∈ s v then m a else 0) := fun a ↦ by
    rw [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, spinZ, diagEnd_single,
      ← Finsupp.single_add, Finsupp.smul_single]
    congr 1
    change m a / 2 * (1 + (if a ∈ s v then 1 else -1) * 1) = _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ ↦ h a, ← Finsupp.single_finsetSum, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- **The modes between the same flavour of neighbouring sites**: there are `F - 1` of them. -/
theorem card_modesBetween {v w : V} (h : v ⋖ w) (a : Φ) :
    (modesBetween (toLex (v, a)) (toLex (w, a))).card + 1 = Fintype.card Φ := by
  have hb : modesBetween (toLex (v, a)) (toLex (w, a)) =
      (Finset.univ.erase a).image fun b ↦ if a < b then toLex (v, b) else toLex (w, b) := by
    ext j
    obtain ⟨⟨u, b⟩, rfl⟩ := toLex.surjective j
    simp only [modesBetween, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase, and_true, Prod.Lex.toLex_lt_toLex]
    constructor
    · rintro ⟨h1 | ⟨rfl, h1⟩, h2 | ⟨rfl, h2⟩⟩
      · exact absurd h2 (h.2 h1)
      · exact ⟨b, h2.ne, by rw [ite_eq_right h2.not_gt]⟩
      · exact ⟨b, h1.ne', by rw [ite_eq_left h1]⟩
      · exact absurd h1 h2.not_gt
    · rintro ⟨b', hb', hj⟩
      split_ifs at hj with hab
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (toLex.injective hj)
        exact ⟨Or.inr ⟨rfl, hab⟩, Or.inl h.1⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (toLex.injective hj)
        exact ⟨Or.inl h.1, Or.inr ⟨rfl, lt_of_le_of_ne (not_lt.mp hab) hb'⟩⟩
  have hinj : Function.Injective fun b ↦ if a < b then toLex (v, b) else toLex (w, b) :=
    fun b b' hbb ↦ by
      dsimp only at hbb
      split_ifs at hbb <;> simp_all
  rw [hb, Finset.card_image_of_injective _ hinj, Finset.card_erase_add_one (Finset.mem_univ a),
    Finset.card_univ]

end Schwinger

end LGT

end
