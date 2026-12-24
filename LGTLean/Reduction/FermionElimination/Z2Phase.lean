/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Net.CubeCocycle
import LGTLean.Reduction.FermionElimination.AuxiliaryModes
import Mathlib.Analysis.Complex.Basic
import QICLean.Algebra.Combinatorics.BinaryCharacterSum
import QICLean.Algebra.Combinatorics.GeneralizeDecide

/-!
# The phases of the fermion elimination for the group `ℤ₂`

In a `ℤ₂` gauge theory the fluxes `l : E → ZMod 2` determine the occupations of the vertices, and
the sign factors `ξ` of Zohar and Cirac, arXiv:1805.05347, lines 222–302, are signs of the fluxes.
On the gauge-invariant states the unitary that turns the fermions into hard-core bosons is then
the multiplication by a phase `φ(l)`. This file constructs `φ` for any finite lattice, any order
of the links at the vertices and any order of the vertices: flipping the flux of a link `e`
changes `φ` by `i` times the sign of the parities to the left of its ends and of `ξ_e`
(`LGT.FermionElimination.stepPhase`). The changes for two links are compatible, since each of two
links occurs in the sign factor of the other exactly when they share one end
(`LGT.FermionElimination.LinkOrder.count_xiLinks_add_count_xiLinks`), so `φ` exists by
`ManyBody.exists_phase_of_cubeCocycle`.

Used for Irmejs, Bañuls and Cirac, arXiv:2206.08909, lines 193–216.

## Main definitions

* `LGT.FermionElimination.z2Sign`, `LGT.FermionElimination.linkSign` — the sign `(-1)^x` and the
  product of the signs of a list of links.
* `LGT.FermionElimination.z2Charge`, `LGT.FermionElimination.z2CumCharge` — the Gauss charge
  modulo two, and its sum over the vertices up to a given one.
* `LGT.FermionElimination.z2Phase` — the phases `φ`.

## Main results

* `LGT.FermionElimination.z2Phase_add_single` — the change of `φ` at one link.
* `LGT.FermionElimination.z2Phase_add_flow` — the change of `φ` along a path: the coefficient of
  the path, its sign factor, and the sign of the parities at its ends.
-/

open ManyBody

noncomputable section

namespace LGT

namespace FermionElimination

namespace LinkOrder

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} (O : LinkOrder Λ)

theorem count_after_self (x : V) (e : E) : (O.after x e).count e = 0 := by
  by_cases he : e ∈ O.links x
  · obtain ⟨B, hB⟩ := O.exists_eq_append_after he
    exact List.count_eq_zero_of_not_mem fun hf ↦
      notMem_of_eq_append (O.nodup_links x) hB (List.mem_append_right _ hf)
  · exact O.count_after_eq_zero he

/-- Of two different links at a vertex exactly one comes after the other. -/
theorem count_after_add_count_after {x : V} {e f : E} (hef : e ≠ f) (he : e ∈ O.links x)
    (hf : f ∈ O.links x) : (O.after x e).count f + (O.after x f).count e = 1 := by
  suffices h : ∀ {e f : E}, e ∈ O.links x → f ∈ O.after x e →
      (O.after x e).count f + (O.after x f).count e = 1 by
    obtain ⟨B, hB⟩ := O.exists_eq_append_after he
    have hf' := hf
    rw [hB, List.mem_append, List.mem_cons] at hf'
    rcases hf' with hfB | rfl | hfA
    · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hfB
      have hfe : e ∈ O.after x f := by
        rw [O.after_eq (B := B₁) (A := B₂ ++ e :: O.after x e) (by rw [hB]; simp)]
        simp
      rw [add_comm]
      exact h hf hfe
    · exact absurd rfl hef
    · exact h he hfA
  intro e f he' hfe
  obtain ⟨B, hB⟩ := O.exists_eq_append_after he'
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hfe
  have hf2 : O.after x f = A₂ := O.after_eq (B := B ++ e :: A₁) (by rw [hB, hA]; simp)
  have hnd := O.nodup_links x
  rw [hB, hA] at hnd
  have hsub : (e :: (A₁ ++ f :: A₂)).Nodup := (List.nodup_append.mp hnd).2.1
  rw [List.nodup_cons] at hsub
  have h1 : (O.after x e).count f = 1 := by
    rw [hA]
    exact List.count_eq_one_of_mem hsub.2 (by simp)
  have h2 : (O.after x f).count e = 0 := by
    rw [hf2]
    exact List.count_eq_zero_of_not_mem fun h ↦ hsub.1 (by simp [h])
  rw [h1, h2]

theorem count_xiLinks_self (e : E) : (O.xiLinks e).count e = 0 := by
  rw [xiLinks, List.count_append, count_after_self, count_after_self]

/-- **Two links occur in the sign factors of one another as often as they share ends**, modulo
two. -/
theorem count_xiLinks_add_count_xiLinks [DecidableEq V] {e f : E} (hef : e ≠ f) :
    ((O.xiLinks e).count f : ZMod 2) + (O.xiLinks f).count e =
      (if Λ.src e = Λ.src f then 1 else 0) + (if Λ.src e = Λ.dst f then 1 else 0) +
        (if Λ.dst e = Λ.src f then 1 else 0) + (if Λ.dst e = Λ.dst f then 1 else 0) := by
  have key : ∀ {a b c d : V} (g h : V → ZMod 2), a ≠ b → c ≠ d →
      (∀ x, x ≠ c → x ≠ d → g x = 0) → (∀ x, x ≠ a → x ≠ b → h x = 0) →
      (∀ x, (x = a ∨ x = b) → (x = c ∨ x = d) → g x + h x = 1) →
      g a + g b + (h c + h d) = (if a = c then 1 else 0) + (if a = d then 1 else 0) +
        (if b = c then 1 else 0) + (if b = d then 1 else 0) := by
    intro a b c d g h hab hcd hg hh hgh
    by_cases hac : a = c
    · subst hac
      have h1 := hgh a (.inl rfl) (.inl rfl)
      by_cases hbd : b = d
      · subst hbd
        have h2 := hgh b (.inr rfl) (.inr rfl)
        simp only [ite_true, hab, Ne.symm hab, ite_false]
        linear_combination h1 + h2
      · simp only [ite_true, hcd, Ne.symm hab, hbd, ite_false]
        linear_combination h1 + hg b (Ne.symm hab) hbd + hh d (Ne.symm hcd) (Ne.symm hbd)
    · by_cases had : a = d
      · subst had
        have h1 := hgh a (.inl rfl) (.inr rfl)
        by_cases hbc : b = c
        · subst hbc
          have h2 := hgh b (.inr rfl) (.inl rfl)
          simp only [ite_true, hac, Ne.symm hab, ite_false]
          linear_combination h1 + h2
        · simp only [ite_true, hac, Ne.symm hab, hbc, ite_false]
          linear_combination h1 + hg b hbc (Ne.symm hab) + hh c hcd (Ne.symm hbc)
      · by_cases hbc : b = c
        · subst hbc
          have h2 := hgh b (.inr rfl) (.inl rfl)
          simp only [ite_true, hac, had, hcd, ite_false]
          linear_combination h2 + hg a hac had + hh d (Ne.symm had) (Ne.symm hcd)
        · by_cases hbd : b = d
          · subst hbd
            have h2 := hgh b (.inr rfl) (.inr rfl)
            simp only [ite_true, hac, had, hbc, ite_false]
            linear_combination h2 + hg a hac had + hh c (Ne.symm hac) (Ne.symm hbc)
          · simp only [hac, had, hbc, hbd, ite_false]
            linear_combination hg a hac had + hg b hbc hbd + hh c (Ne.symm hac) (Ne.symm hbc) +
              hh d (Ne.symm had) (Ne.symm hbd)
  have h := key (a := Λ.src e) (b := Λ.dst e) (c := Λ.src f) (d := Λ.dst f)
    (fun x ↦ ((O.after x e).count f : ZMod 2)) (fun x ↦ ((O.after x f).count e : ZMod 2))
    (O.src_ne_dst e) (O.src_ne_dst f)
    (fun x hx hy ↦ by simp only [O.count_after_eq_zero (O.notMem_links hx hy), Nat.cast_zero])
    (fun x hx hy ↦ by simp only [O.count_after_eq_zero (O.notMem_links hx hy), Nat.cast_zero])
    (fun x hx hy ↦ by
      rw [← Nat.cast_add, O.count_after_add_count_after hef ((O.mem_links_iff x e).2
        (hx.imp Eq.symm Eq.symm)) ((O.mem_links_iff x f).2 (hy.imp Eq.symm Eq.symm)),
        Nat.cast_one])
  rw [← h, xiLinks, xiLinks, List.count_append, List.count_append]
  push_cast
  ring

end LinkOrder

/-! ### Signs and charges modulo two -/

/-- The sign `(-1)^x` of a residue modulo two: the eigenvalue of `P = e^{iπE}` on the flux `x`. -/
def z2Sign (x : ZMod 2) : ℂ :=
  (-1) ^ x.val

@[simp] theorem z2Sign_zero : z2Sign 0 = 1 := by simp [z2Sign]

@[simp] theorem z2Sign_one : z2Sign 1 = -1 := by simp [z2Sign, ZMod.val_one]

theorem z2Sign_add (x y : ZMod 2) : z2Sign (x + y) = z2Sign x * z2Sign y :=
  ZMod.neg_one_pow_val_add x y

theorem z2Sign_mul_self (x : ZMod 2) : z2Sign x * z2Sign x = 1 := by
  rw [← z2Sign_add, CharTwo.add_self_eq_zero, z2Sign_zero]

theorem z2Sign_natCast (n : ℕ) : z2Sign n = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, z2Sign_add, ih, z2Sign_one, pow_succ]

theorem star_z2Sign (x : ZMod 2) : star (z2Sign x) = z2Sign x := by
  simp [z2Sign]

section Phase

variable {V E : Type*}

/-- **The sign factor of a list of links**: the product of `P_ℓ = (-1)^{E_ℓ}` over the list, a
function of the fluxes. Source: arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
def linkSign (L : List E) (l : E → ZMod 2) : ℂ :=
  (L.map fun e ↦ z2Sign (l e)).prod

theorem linkSign_eq (L : List E) (l : E → ZMod 2) :
    linkSign L l = z2Sign (L.map l).sum := by
  induction L with
  | nil => simp [linkSign]
  | cons e L ih => rw [List.map_cons, List.sum_cons, z2Sign_add, ← ih]; simp [linkSign]

theorem sum_map_add_single [DecidableEq E] (L : List E) (l : E → ZMod 2) (e : E) :
    (L.map (l + Pi.single e 1 : E → ZMod 2)).sum = (L.map l).sum + L.count e := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.count_cons]
    by_cases h : a = e
    · subst h
      simp only [Pi.add_apply, Pi.single_eq_same, beq_self_eq_true, ite_true]
      push_cast
      ring
    · simp only [Pi.add_apply, Pi.single_eq_of_ne h, beq_iff_eq, h, ite_false]
      push_cast
      ring

variable [DecidableEq V] [Fintype E] (Λ : Lattice V E) (s : V → ℤ)

/-- **The Gauss charge modulo two** of a vertex: the flux leaving it minus the flux entering it
plus the background charge. The Gauss law of the `ℤ₂` theory says that it is the occupation. -/
def z2Charge (l : E → ZMod 2) (v : V) : ZMod 2 :=
  Λ.divergence l v + s v

theorem z2Charge_add_single [DecidableEq E] (l : E → ZMod 2) (e : E) (v : V) :
    z2Charge Λ s (l + Pi.single e 1) v =
      z2Charge Λ s l v + (if Λ.src e = v then 1 else 0) + (if Λ.dst e = v then 1 else 0) := by
  have h : ∀ (P : E → Prop) [DecidablePred P],
      ∑ e', (if P e' then (Pi.single e 1 : E → ZMod 2) e' else 0) = if P e then 1 else 0 := by
    intro P _
    rw [Finset.sum_eq_single e (fun e' _ he' ↦ by simp [he'])
      (fun h ↦ absurd (Finset.mem_univ e) h)]
    simp
  rw [z2Charge, Lattice.divergence_add, z2Charge]
  simp only [Lattice.divergence, h fun e ↦ Λ.src e = v, h fun e ↦ Λ.dst e = v, CharTwo.sub_eq_add]
  ring

variable [LinearOrder V] [Fintype V]

/-- The Gauss charges modulo two of the vertices up to `x`, added up. -/
def z2CumCharge (l : E → ZMod 2) (x : V) : ZMod 2 :=
  ∑ w, if w ≤ x then z2Charge Λ s l w else 0

theorem z2CumCharge_add_single [DecidableEq E] (l : E → ZMod 2) (e : E) (x : V) :
    z2CumCharge Λ s (l + Pi.single e 1) x =
      z2CumCharge Λ s l x + (if Λ.src e ≤ x then 1 else 0) + (if Λ.dst e ≤ x then 1 else 0) := by
  have h : ∀ v : V, ∑ w, (if w ≤ x then (if v = w then 1 else 0 : ZMod 2) else 0) =
      if v ≤ x then 1 else 0 := fun v ↦ by
    rw [Finset.sum_eq_single v (fun w _ hw ↦ by simp [Ne.symm hw])
      (fun h ↦ absurd (Finset.mem_univ v) h)]
    simp
  rw [z2CumCharge, z2CumCharge, ← h (Λ.src e), ← h (Λ.dst e), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [z2Charge_add_single]
  split_ifs <;> simp

omit [Fintype V] in
theorem ite_le_add_ite_le (x y : V) :
    (if x ≤ y then 1 else 0 : ZMod 2) + (if y ≤ x then 1 else 0) =
      1 + if x = y then 1 else 0 := by
  rcases lt_trichotomy x y with h | h | h
  · simp [h.le, not_le.mpr h, h.ne]
  · simp [h]
  · simp [h.le, not_le.mpr h, h.ne']

variable {Λ} [DecidableEq E] (O : LinkOrder Λ)

/-- The exponent of the sign by which the phase of the elimination changes when the flux on `e`
flips. -/
def stepExponent (e : E) (l : E → ZMod 2) : ZMod 2 :=
  z2CumCharge Λ s l (Λ.src e) + z2CumCharge Λ s l (Λ.dst e) +
    (if Λ.dst e ≤ Λ.src e then 1 else 0) + 1 + ((O.xiLinks e).map l).sum

theorem stepExponent_add_single (e f : E) (l : E → ZMod 2) :
    stepExponent s O e (l + Pi.single f 1) = stepExponent s O e l +
      (((if Λ.src f ≤ Λ.src e then 1 else 0) + (if Λ.dst f ≤ Λ.src e then 1 else 0)) +
        ((if Λ.src f ≤ Λ.dst e then 1 else 0) + (if Λ.dst f ≤ Λ.dst e then 1 else 0)) +
        (O.xiLinks e).count f) := by
  rw [stepExponent, z2CumCharge_add_single, z2CumCharge_add_single, sum_map_add_single,
    stepExponent]
  ring

/-- The changes `i (-1)^{q_e}` of the phase are involutive. -/
theorem stepExponent_self (e : E) (l : E → ZMod 2) :
    stepExponent s O e (l + Pi.single e 1) + stepExponent s O e l = 1 := by
  have h := ite_le_add_ite_le (Λ.src e) (Λ.dst e)
  rw [ite_eq_right (O.src_ne_dst e), add_zero] at h
  rw [stepExponent_add_single, O.count_xiLinks_self, ite_eq_left le_rfl, ite_eq_left le_rfl,
    Nat.cast_zero]
  have h2 := CharTwo.add_self_eq_zero (stepExponent s O e l)
  have h3 : (1 : ZMod 2) + 1 = 0 := rfl
  linear_combination h + h2 + h3

/-- The changes of the phase commute. -/
theorem stepExponent_comm (e f : E) (l : E → ZMod 2) :
    stepExponent s O e (l + Pi.single f 1) + stepExponent s O f l =
      stepExponent s O f (l + Pi.single e 1) + stepExponent s O e l := by
  by_cases hef : e = f
  · rw [hef]
  have h := O.count_xiLinks_add_count_xiLinks hef
  have h1 := ite_le_add_ite_le (Λ.src e) (Λ.src f)
  have h2 := ite_le_add_ite_le (Λ.src e) (Λ.dst f)
  have h3 := ite_le_add_ite_le (Λ.dst e) (Λ.src f)
  have h4 := ite_le_add_ite_le (Λ.dst e) (Λ.dst f)
  rw [stepExponent_add_single, stepExponent_add_single, ← sub_eq_zero, CharTwo.sub_eq_add]
  have hA := CharTwo.add_self_eq_zero (stepExponent s O e l)
  have hB := CharTwo.add_self_eq_zero (stepExponent s O f l)
  have h5 : (4 : ZMod 2) = 0 := rfl
  have h6 : (2 : ZMod 2) = 0 := rfl
  linear_combination h + h1 + h2 + h3 + h4 + hA + hB + h5 +
    ((if Λ.src e = Λ.src f then 1 else 0) + (if Λ.src e = Λ.dst f then 1 else 0) +
        (if Λ.dst e = Λ.src f then 1 else 0) + (if Λ.dst e = Λ.dst f then 1 else 0)) * h6

/-- The factor by which the phase of the elimination changes when the flux on `e` flips. -/
def stepPhase (e : E) (l : E → ZMod 2) : ℂ :=
  Complex.I * z2Sign (stepExponent s O e l)

theorem star_stepPhase_mul_self (e : E) (l : E → ZMod 2) :
    star (stepPhase s O e l) * stepPhase s O e l = 1 := by
  rw [stepPhase, star_mul', star_z2Sign, Complex.star_def, Complex.conj_I]
  linear_combination -(z2Sign (stepExponent s O e l) ^ 2) * Complex.I_sq +
    z2Sign_mul_self (stepExponent s O e l)

theorem exists_z2Phase : ∃ φ : (E → ZMod 2) → ℂ, (∀ l, φ l ∈ unitary ℂ) ∧
    ∀ e l, φ (l + Pi.single e 1) = stepPhase s O e l * φ l := by
  have hinv (e : E) (l : E → ZMod 2) :
      stepPhase s O e (l + Pi.single e 1) * stepPhase s O e l = 1 := by
    have h := congrArg z2Sign (stepExponent_self s O e l)
    rw [z2Sign_add, z2Sign_one] at h
    rw [stepPhase, stepPhase]
    linear_combination Complex.I ^ 2 * h - Complex.I_sq
  have hcomm (e f : E) (l : E → ZMod 2) : stepPhase s O e (l + Pi.single f 1) * stepPhase s O f l =
      stepPhase s O f (l + Pi.single e 1) * stepPhase s O e l := by
    have h := congrArg z2Sign (stepExponent_comm s O e f l)
    rw [z2Sign_add, z2Sign_add] at h
    rw [stepPhase, stepPhase, stepPhase, stepPhase]
    linear_combination Complex.I ^ 2 * h
  obtain ⟨φ, hφ⟩ := exists_phase_of_cubeCocycle
    (fun e l ↦ (⟨stepPhase s O e l, Unitary.mem_iff_star_mul_self.mpr
      (star_stepPhase_mul_self s O e l)⟩ : unitary ℂ))
    (fun e l ↦ Subtype.ext (hinv e l)) fun e f l ↦ Subtype.ext (hcomm e f l)
  exact ⟨fun l ↦ φ l, fun l ↦ (φ l).property, fun e l ↦ congrArg Subtype.val (hφ e l)⟩

/-- **The phase of the elimination of the fermions** of the `ℤ₂` theory. -/
def z2Phase : (E → ZMod 2) → ℂ :=
  (exists_z2Phase s O).choose

theorem star_z2Phase_mul_self (l : E → ZMod 2) : star (z2Phase s O l) * z2Phase s O l = 1 :=
  (Unitary.mem_iff.mp ((exists_z2Phase s O).choose_spec.1 l)).1

theorem z2Phase_ne_zero (l : E → ZMod 2) : z2Phase s O l ≠ 0 := fun h ↦ by
  simpa [h] using star_z2Phase_mul_self s O l

theorem z2Phase_add_single (e : E) (l : E → ZMod 2) :
    z2Phase s O (l + Pi.single e 1) = stepPhase s O e l * z2Phase s O l :=
  (exists_z2Phase s O).choose_spec.2 e l

omit [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder V] in
/-- The flow of a path modulo two. -/
theorem flow_forward_smul (e : E) {w : V} (p : Λ.Path (Λ.dst e) w) :
    (fun a ↦ (Lattice.Path.forward e p).flow a • (1 : ZMod 2)) =
      Pi.single e 1 + fun a ↦ p.flow a • (1 : ZMod 2) := by
  funext a
  by_cases h : a = e
  · subst h; simp [Lattice.Path.flow, add_smul]
  · simp [Lattice.Path.flow, h]

omit [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder V] in
theorem flow_backward_smul (e : E) {w : V} (p : Λ.Path (Λ.src e) w) :
    (fun a ↦ (Lattice.Path.backward e p).flow a • (1 : ZMod 2)) =
      Pi.single e 1 + fun a ↦ p.flow a • (1 : ZMod 2) := by
  have h2 : (-1 : ZMod 2) = 1 := rfl
  funext a
  by_cases h : a = e
  · subst h; simp [Lattice.Path.flow, add_smul, h2]
  · simp [Lattice.Path.flow, h]

omit [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder V] in
theorem pathCoeff_forward_cons (e : E) {w : V} (p : Λ.Path (Λ.dst e) w) :
    O.pathCoeff (.forward e p) =
      z2Sign ((p.linkList.flatMap O.xiLinks).count e : ℕ) * -Complex.I * O.pathCoeff p := by
  simp only [LinkOrder.pathCoeff, Lattice.Path.linkList_forward, listCrossings,
    Lattice.Path.length, Lattice.Path.backwardCount, Lattice.Path.steps_forward, pow_add, pow_one,
    z2Sign_natCast, List.countP_cons, Bool.false_eq_true, ite_false, add_zero]
  ring

omit [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder V] in
theorem pathCoeff_backward_cons (e : E) {w : V} (p : Λ.Path (Λ.src e) w) :
    O.pathCoeff (.backward e p) =
      z2Sign ((p.linkList.flatMap O.xiLinks).count e : ℕ) * Complex.I * O.pathCoeff p := by
  simp only [LinkOrder.pathCoeff, Lattice.Path.linkList_backward, listCrossings,
    Lattice.Path.length, Lattice.Path.backwardCount, Lattice.Path.steps_backward, pow_add,
    pow_one, z2Sign_natCast, List.countP_cons, ite_true]
  ring

/-- **The change of the phase along a path**: the coefficient and the sign factor of the
transformed string, and a sign from the ordering of the vertices, trivial for a closed path. -/
theorem z2Phase_add_flow : ∀ {x y : V} (p : Λ.Path x y) (l : E → ZMod 2),
    z2Phase s O (l + fun e ↦ p.flow e • (1 : ZMod 2)) =
      O.pathCoeff p * linkSign (p.linkList.flatMap O.xiLinks) l *
        z2Sign (1 + z2CumCharge Λ s l x + z2CumCharge Λ s l y + if x ≤ y then 1 else 0) *
        z2Phase s O l
  | _, _, .nil v, l => by
    have h0 : (l + fun e ↦ (Lattice.Path.nil v : Λ.Path v v).flow e • (1 : ZMod 2)) = l := by
      funext e
      simp [Lattice.Path.flow]
    have h1 : (1 + z2CumCharge Λ s l v + z2CumCharge Λ s l v + 1 : ZMod 2) = 0 := by
      generalize_decide z2CumCharge Λ s l v
    rw [h0, ite_eq_left le_rfl, h1]
    simp [LinkOrder.pathCoeff, listCrossings, Lattice.Path.length, Lattice.Path.backwardCount,
      Lattice.Path.steps, linkSign]
  | _, y, .forward e p, l => by
    have hle := ite_le_add_ite_le (Λ.src e) (Λ.dst e)
    rw [ite_eq_right (O.src_ne_dst e), add_zero] at hle
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [flow_forward_smul, ← add_assoc, z2Phase_add_flow p, z2Phase_add_single,
      pathCoeff_forward_cons]
    simp only [List.flatMap_cons, linkSign_eq, List.map_append, List.sum_append,
      sum_map_add_single, z2CumCharge_add_single, stepPhase, stepExponent, le_refl, ite_true,
      Lattice.Path.linkList_forward]
    generalize (List.count e (p.linkList.flatMap O.xiLinks) : ZMod 2) = c
    generalize (List.map l (p.linkList.flatMap O.xiLinks)).sum = b
    generalize (List.map l (O.xiLinks e)).sum = a
    have hexp : b + c + (1 + (z2CumCharge Λ s l (Λ.dst e) +
          (if Λ.src e ≤ Λ.dst e then 1 else 0) + 1) +
        (z2CumCharge Λ s l y + (if Λ.src e ≤ y then 1 else 0) + (if Λ.dst e ≤ y then 1 else 0)) +
        (if (Λ.dst e) ≤ y then 1 else 0)) +
        (z2CumCharge Λ s l (Λ.src e) + z2CumCharge Λ s l (Λ.dst e) +
          (if Λ.dst e ≤ Λ.src e then 1 else 0) + 1 + a) =
        1 + c + (a + b) + (1 + z2CumCharge Λ s l (Λ.src e) + z2CumCharge Λ s l y +
          if (Λ.src e) ≤ y then 1 else 0) := by
      linear_combination hle + (z2CumCharge Λ s l (Λ.dst e) +
        (if Λ.dst e ≤ y then 1 else 0) + 1) * h2
    have h := congrArg z2Sign hexp
    simp only [z2Sign_add, z2Sign_one] at h ⊢
    linear_combination Complex.I * O.pathCoeff p * z2Phase s O l * h
  | _, y, .backward e p, l => by
    have hle := ite_le_add_ite_le (Λ.src e) (Λ.dst e)
    rw [ite_eq_right (O.src_ne_dst e), add_zero] at hle
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [flow_backward_smul, ← add_assoc, z2Phase_add_flow p, z2Phase_add_single,
      pathCoeff_backward_cons]
    simp only [List.flatMap_cons, linkSign_eq, List.map_append, List.sum_append,
      sum_map_add_single, z2CumCharge_add_single, stepPhase, stepExponent, le_refl, ite_true,
      Lattice.Path.linkList_backward]
    generalize (List.count e (p.linkList.flatMap O.xiLinks) : ZMod 2) = c
    generalize (List.map l (p.linkList.flatMap O.xiLinks)).sum = b
    generalize (List.map l (O.xiLinks e)).sum = a
    have hexp : b + c + (1 + (z2CumCharge Λ s l (Λ.src e) +
          1 + (if Λ.dst e ≤ Λ.src e then 1 else 0)) +
        (z2CumCharge Λ s l y + (if Λ.src e ≤ y then 1 else 0) + (if Λ.dst e ≤ y then 1 else 0)) +
        (if (Λ.src e) ≤ y then 1 else 0)) +
        (z2CumCharge Λ s l (Λ.src e) + z2CumCharge Λ s l (Λ.dst e) +
          (if Λ.dst e ≤ Λ.src e then 1 else 0) + 1 + a) =
        c + (a + b) + (1 + z2CumCharge Λ s l (Λ.dst e) + z2CumCharge Λ s l y +
          if (Λ.dst e) ≤ y then 1 else 0) := by
      linear_combination (z2CumCharge Λ s l (Λ.src e) + (if Λ.dst e ≤ Λ.src e then 1 else 0) +
        (if Λ.src e ≤ y then 1 else 0) + 1) * h2
    have h := congrArg z2Sign hexp
    simp only [z2Sign_add, z2Sign_one] at h ⊢
    linear_combination Complex.I * O.pathCoeff p * z2Phase s O l * h

end Phase

end FermionElimination

end LGT
