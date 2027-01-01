/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ClusterDuality.TwistedAlgebra
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# The self-dual stabilizers for the cluster `Z_j Z_{j+1} Z_{j+4}`: labels

Finite sets of sites of the chain `ℤ` are elements of `ℤ →₀ ℤ/2`. This file contains the
combinatorics of the stabilizers

`K_j = (phase) X_j ∏_{d ∈ offsets (j mod 6)} O_{j+d}`,  `O_j = Z_j Z_{j+1} Z_{j+4}`,

and of the reflection `j ↦ -j-1`: the map `stab` of `Z`-parts is symmetric (`stab_symm`), so the
`K_j` commute; the map `cols` satisfies `cols ∘ refl ∘ cols = refl` (`cols_refl_cols`), which is
self-duality up to signs; and the phases, collected in the quadratic function `phase`, are invariant
(`phase_dual`), which is self-duality with signs.
-/

open Finsupp

namespace LGT.ClusterDuality

/-- Finite sets of sites. -/
abbrev Lat : Type := ℤ →₀ ZMod 2

/-- The finite set of the entries of a list, with multiplicities modulo `2`. -/
noncomputable def pts (l : List ℤ) : Lat := (l.map fun j ↦ single j 1).sum

@[simp] lemma pts_nil : pts [] = 0 := rfl

@[simp] lemma pts_cons (j : ℤ) (l : List ℤ) : pts (j :: l) = single j 1 + pts l := by simp [pts]

lemma pts_singleton (j : ℤ) : pts [j] = single j 1 := by simp

lemma pts_append (l l' : List ℤ) : pts (l ++ l') = pts l + pts l' := by simp [pts]

lemma pts_apply (l : List ℤ) (i : ℤ) : pts l i = (l.count i : ZMod 2) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [pts_cons, Finsupp.add_apply, ih, single_apply, List.count_cons]
    rcases eq_or_ne j i with rfl | h
    · simp [add_comm]
    · simp [h, Ne.symm h]

/-- The additive map with the columns `f j`. -/
noncomputable def lin (f : ℤ → List ℤ) : Lat →+ Lat :=
  liftAddHom fun j ↦ (smulAddHom (ZMod 2) Lat).flip (pts (f j))

@[simp] lemma lin_single (f : ℤ → List ℤ) (j : ℤ) : lin f (single j 1) = pts (f j) := by
  simp [lin]

lemma lin_pts (f : ℤ → List ℤ) (l : List ℤ) : lin f (pts l) = pts (l.flatMap f) := by
  induction l with
  | nil => simp
  | cons j l ih => rw [pts_cons, map_add, ih, lin_single, List.flatMap_cons, pts_append]

/-- Additive maps are determined by the single sites. -/
lemma hom_ext_single {M : Type*} [AddCommMonoid M] {f g : Lat →+ M}
    (h : ∀ j, f (single j 1) = g (single j 1)) : f = g := by
  refine Finsupp.addHom_ext fun j x ↦ ?_
  rcases ZMod.eq_zero_or_one x with rfl | rfl
  · simp
  · exact h j

/-- The pairing `∑_j a_j b_j`. -/
noncomputable def dot : Lat →+ Lat →+ ZMod 2 :=
  liftAddHom fun j ↦
    { toFun x := (AddMonoidHom.mulLeft x).comp (FunLike.evalAddMonoidHom Lat j)
      map_zero' := by ext; simp
      map_add' x y := by ext; simp [add_mul] }

@[simp] lemma dot_single (j : ℤ) (b : Lat) : dot (single j 1) b = b j := by simp [dot]

lemma dot_comm (a b : Lat) : dot a b = dot b a := by
  have h : dot = dot.flip := hom_ext_single fun j ↦ hom_ext_single fun l ↦ by
    simp [single_apply, eq_comm]
  exact congrArg (fun f : Lat →+ Lat →+ ZMod 2 ↦ f a b) h

@[simp] lemma dot_single_right (j : ℤ) (a : Lat) : dot a (single j 1) = a j := by
  rw [dot_comm, dot_single]

/-! ### The cluster and the stabilizers -/

/-- The cluster `O_j = Z_j Z_{j+1} Z_{j+4}`, that is `η = 1 + x + x⁴`. -/
def clusterL (j : ℤ) : List ℤ := [j, j + 1, j + 4]

/-- The offsets of the clusters in `K_j`, for `ρ = j mod 6`. -/
def offsets (ρ : ℤ) : List ℤ :=
  if ρ = 0 then [-3, -2, -1] else if ρ = 1 then [-4, -3, -1] else if ρ = 2 then [-2] else
  if ρ = 3 then [-3, -2, -1, 0] else if ρ = 4 then [-3] else [-2]

/-- The clusters in `K_j`. -/
def colsL (j : ℤ) : List ℤ := (offsets (j % 6)).map (· + j)

/-- The exponent of `i` in `K_j`. -/
def unitExp (j : ℤ) : ZMod 4 := if j % 6 = 0 then 1 else if j % 6 = 4 then 2 else 0

/-- The reflection of the sites. -/
def reflL (j : ℤ) : List ℤ := [-j - 1]

/-- The `Z`-part of `K_j`, as a list. -/
def stabL (j : ℤ) : List ℤ := (colsL j).flatMap clusterL

noncomputable def cluster : Lat →+ Lat := lin clusterL

noncomputable def cols : Lat →+ Lat := lin colsL

noncomputable def refl : Lat →+ Lat := lin reflL

/-- The `Z`-part of a product of the `K_j`. -/
noncomputable def stab : Lat →+ Lat := cluster.comp cols

lemma stab_single (j : ℤ) : stab (single j 1) = pts (stabL j) := by
  simp [stab, cols, cluster, lin_pts, stabL]

/-- The offsets of the `Z`-part of `K_j`. -/
def stabOff (ρ : ℤ) : List ℤ := (offsets ρ).flatMap clusterL

lemma stabL_eq (j : ℤ) : stabL j = (stabOff (j % 6)).map (· + j) := by
  simp only [stabL, colsL, stabOff, List.flatMap_map, List.map_flatMap]
  refine congrArg (List.flatMap · _) (funext fun d ↦ ?_)
  simp [clusterL]; constructor <;> ring

lemma count_map_add (l : List ℤ) (j i : ℤ) : (l.map (· + j)).count i = l.count (i - j) := by
  conv_lhs => rw [show i = (i - j) + j by ring]
  exact List.count_map_of_injective l (· + j) (add_left_injective j) (i - j)

lemma stab_apply (j l : ℤ) : stab (single j 1) l = ((stabOff (j % 6)).count (l - j) : ZMod 2) := by
  rw [stab_single, pts_apply, stabL_eq, count_map_add]

lemma mod_six (j : ℤ) : j % 6 ∈ Finset.Icc (0 : ℤ) 5 := by
  rw [Finset.mem_Icc]; omega

lemma stabOff_symm_aux : ∀ ρ ∈ Finset.Icc (0 : ℤ) 5, ∀ t ∈ Finset.Icc (-8 : ℤ) 8,
    ((stabOff ρ).count t : ZMod 2) = ((stabOff ((ρ + t) % 6)).count (-t) : ZMod 2) := by
  decide +kernel

lemma stabOff_bound : ∀ ρ ∈ Finset.Icc (0 : ℤ) 5, ∀ t ∈ stabOff ρ, -8 ≤ t ∧ t ≤ 8 := by
  decide +kernel

lemma stab_single_symm (j l : ℤ) : stab (single j 1) l = stab (single l 1) j := by
  rw [stab_apply, stab_apply]
  by_cases h : l - j ∈ Finset.Icc (-8 : ℤ) 8
  · have := stabOff_symm_aux _ (mod_six j) _ h
    rwa [show (j % 6 + (l - j)) % 6 = l % 6 by omega, neg_sub] at this
  · rw [Finset.mem_Icc] at h
    rw [List.count_eq_zero_of_not_mem fun h' ↦ h (stabOff_bound _ (mod_six j) _ h'),
      List.count_eq_zero_of_not_mem fun h' ↦ h (by
        have := stabOff_bound _ (mod_six l) _ h'; omega)]

/-- **The stabilizers commute**: the map of `Z`-parts is symmetric. -/
lemma stab_symm (a b : Lat) : dot (stab a) b = dot (stab b) a := by
  have h : dot.comp stab = (dot.comp stab).flip := hom_ext_single fun j ↦ hom_ext_single fun l ↦ by
    simpa using stab_single_symm j l
  exact congrArg (fun f : Lat →+ Lat →+ ZMod 2 ↦ f a b) h

lemma refl_refl (a : Lat) : refl (refl a) = a := by
  have h : refl.comp refl = AddMonoidHom.id Lat := hom_ext_single fun j ↦ by
    simp [refl, reflL]
  exact congrArg (· a) h

/-- The reflection exchanges the cluster map with its transpose. -/
lemma dot_cluster_refl (a b : Lat) : dot (cluster (refl a)) (refl b) = dot (cluster b) a := by
  have h : ((dot.comp (cluster.comp refl)).compl₂ refl) = (dot.comp cluster).flip :=
    hom_ext_single fun j ↦ hom_ext_single fun l ↦ by
      simp only [cluster, refl, reflL, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.flip_apply, lin_single, pts_singleton, dot_single_right,
        pts_apply, clusterL, List.count_cons, List.count_nil, beq_iff_eq]
      congr 1
      split_ifs <;> omega
  exact congrArg (fun f : Lat →+ Lat →+ ZMod 2 ↦ f a b) h

/-- Two lists with the same multiplicities modulo `2` give the same set. -/
lemma pts_eq {l l' : List ℤ} (h : ∀ i ∈ l ++ l', (l.count i : ZMod 2) = (l'.count i : ZMod 2)) :
    pts l = pts l' := by
  ext i
  rw [pts_apply, pts_apply]
  by_cases hi : i ∈ l ++ l'
  · exact h i hi
  · rw [List.mem_append, not_or] at hi
    rw [List.count_eq_zero_of_not_mem hi.1, List.count_eq_zero_of_not_mem hi.2]

lemma colsL_add (j m : ℤ) : colsL (j + 6 * m) = (colsL j).map (· + 6 * m) := by
  rw [colsL, colsL, Int.add_mul_emod_self_left, List.map_map]
  exact congrArg (List.map · _) (funext fun d ↦ by simp [add_assoc])

lemma pts_map_add (l l' : List ℤ) (s : ℤ) (h : pts l = pts l') :
    pts (l.map (· + s)) = pts (l'.map (· + s)) := by
  ext i
  have := DFunLike.congr_fun h (i - s)
  rwa [pts_apply, pts_apply, ← count_map_add, ← count_map_add, ← pts_apply, ← pts_apply] at this

lemma cols_refl_aux : ∀ ρ ∈ Finset.Icc (0 : ℤ) 5,
    ∀ i ∈ ((colsL ρ).flatMap reflL).flatMap colsL ++ reflL ρ,
      ((((colsL ρ).flatMap reflL).flatMap colsL).count i : ZMod 2) =
        ((reflL ρ).count i : ZMod 2) := by
  decide +kernel

lemma flatMap_refl_add (l : List ℤ) (m : ℤ) :
    (l.map (· + 6 * m)).flatMap reflL = (l.flatMap reflL).map (· + 6 * (-m)) := by
  rw [List.flatMap_map, List.map_flatMap]
  exact congrArg (List.flatMap · _) (funext fun d ↦ by simp [reflL]; ring)

/-- **Self-duality up to signs.** -/
lemma cols_refl_cols (a : Lat) : cols (refl (cols a)) = refl a := by
  have h : cols.comp (refl.comp cols) = refl := hom_ext_single fun j ↦ by
    have h1 := pts_eq (cols_refl_aux _ (mod_six j))
    have h2 := pts_map_add _ _ (6 * (-(j / 6))) h1
    have e : j = j % 6 + 6 * (j / 6) := (Int.emod_add_mul_ediv j 6).symm
    simp only [AddMonoidHom.comp_apply, cols, refl, lin_single, lin_pts]
    rw [e, colsL_add, flatMap_refl_add, List.flatMap_map]
    have e2 : (fun d ↦ colsL (d + 6 * (-(j / 6)))) = fun d ↦ (colsL d).map (· + 6 * (-(j / 6))) :=
      funext fun d ↦ colsL_add d _
    rw [e2, ← List.map_flatMap, h2]
    congr 1
    simp [reflL]; ring
  exact congrArg (· a) h

lemma cluster_injective : Function.Injective cluster := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  by_contra hne
  have hs : a.support.Nonempty := support_nonempty_iff.2 hne
  set m := a.support.min' hs with hm
  have hlow (i : ℤ) (hi : i < m) : a i = 0 := by
    by_contra h
    exact absurd (a.support.min'_le i (mem_support_iff.2 h)) (not_le.2 hi)
  have key : ∀ (b : Lat) (i : ℤ), cluster b i = b i + b (i - 1) + b (i - 4) := by
    intro b i
    have h : (FunLike.evalAddMonoidHom Lat i).comp cluster =
        FunLike.evalAddMonoidHom Lat i + FunLike.evalAddMonoidHom Lat (i - 1) + FunLike.evalAddMonoidHom Lat (i - 4) := hom_ext_single fun j ↦ by
      simp only [cluster, AddMonoidHom.comp_apply, lin_single, FunLike.evalAddMonoidHom_apply,
        AddMonoidHom.add_apply, pts_apply, clusterL, single_apply, List.count_cons,
        List.count_nil, beq_iff_eq]
      have e1 : (j + 1 = i) ↔ (j = i - 1) := by omega
      have e2 : (j + 4 = i) ↔ (j = i - 4) := by omega
      simp only [e1, e2, eq_comm (a := i) (b := j), eq_comm (a := i - 1) (b := j),
        eq_comm (a := i - 4) (b := j)]
      push_cast
      split_ifs <;> simp
    exact congrArg (· b) h
  have h1 := key a m
  rw [ha, hlow (m - 1) (by omega), hlow (m - 4) (by omega)] at h1
  have h2 : a m ≠ 0 := mem_support_iff.1 (a.support.min'_mem hs)
  exact h2 (by simpa using h1.symm)

/-! ### The phases -/

/-- The map `x ↦ 2x` from `ℤ/2` to `ℤ/4`. -/
def dbl : ZMod 2 →+ ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

/-- Functions with the same defect of additivity, equal on single sites, are equal. -/
lemma quad_ext {f g : Lat → ZMod 4} {B : Lat → Lat → ZMod 4} (hB : B 0 0 = 0)
    (hf : ∀ a b, f (a + b) = f a + f b + B a b) (hg : ∀ a b, g (a + b) = g a + g b + B a b)
    (h : ∀ j, f (single j 1) = g (single j 1)) (a : Lat) : f a = g a := by
  have hf0 : f 0 = 0 := by have := hf 0 0; rw [add_zero, hB] at this; simpa using this
  have hg0 : g 0 = 0 := by have := hg 0 0; rw [add_zero, hB] at this; simpa using this
  refine Finsupp.induction_linear (motive := fun a ↦ f a = g a) a (by rw [hf0, hg0])
    (fun a b ha hb ↦ by rw [hf, hg, ha, hb]) fun j x ↦ ?_
  rcases ZMod.eq_zero_or_one x with rfl | rfl
  · rw [single_zero, hf0, hg0]
  · exact h j

/-- The part of `stab` above the diagonal. -/
noncomputable def upper : Lat →+ Lat := lin fun j ↦ (stabL j).filter (j < ·)

/-- The exponent of `i` in the product of the `K_j` over a set of sites. -/
noncomputable def phase (a : Lat) : ZMod 4 :=
  (a.sum fun j x ↦ if x = 0 then 0 else unitExp j) + dbl (dot (upper a) a)

lemma phase_single (j : ℤ) : phase (single j 1) = unitExp j := by
  rw [phase, sum_single_index (by simp), dot_single_right, upper, lin_single, pts_apply,
    List.count_eq_zero_of_not_mem (by simp)]
  simp

lemma diag_aux : ∀ ρ ∈ Finset.Icc (0 : ℤ) 5,
    unitExp ρ + unitExp ρ + dbl ((stabOff ρ).count 0 : ZMod 2) = 0 := by decide +kernel

lemma unitExp_mod (j : ℤ) : unitExp (j % 6) = unitExp j := by simp [unitExp]

/-- The number modulo `2` of the clusters of `K_j` containing `j`. -/
def diagCount (j : ℤ) : ZMod 2 := (stabOff (j % 6)).count 0

lemma upper_apply (j l : ℤ) :
    upper (single j 1) l = if j < l then stab (single j 1) l else 0 := by
  rw [upper, lin_single, stab_single, pts_apply, pts_apply]
  split_ifs with h
  · rw [List.count_filter (by simpa using h)]
  · rw [List.count_eq_zero_of_not_mem (by simp [h])]; rfl

lemma stab_eq_upper (a b : Lat) :
    dot (stab a) b = dot (upper a) b + dot (upper b) a +
      a.sum fun j x ↦ x * (diagCount j * b j) := by
  let dg : Lat →+ Lat →+ ZMod 2 := liftAddHom fun j ↦
    { toFun x := (AddMonoidHom.mulLeft (x * diagCount j)).comp (FunLike.evalAddMonoidHom Lat j)
      map_zero' := by ext; simp
      map_add' x y := by ext; simp [add_mul] }
  have hdg (a b : Lat) : dg a b = a.sum fun j x ↦ x * (diagCount j * b j) := by
    have : dg a = a.sum fun j x ↦ (AddMonoidHom.mulLeft (x * diagCount j)).comp (FunLike.evalAddMonoidHom Lat j) :=
      rfl
    rw [this, Finsupp.sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
  have h : dot.comp stab = dot.comp upper + (dot.comp upper).flip + dg :=
    hom_ext_single fun j ↦ hom_ext_single fun l ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.flip_apply,
        dot_single_right, upper_apply, hdg]
      rw [sum_single_index (by simp), single_apply]
      rcases lt_trichotomy j l with h | rfl | h
      · simp [h, h.not_gt, h.ne]
      · simp [stab_apply, diagCount]
      · simp [h, h.not_gt, h.ne', stab_single_symm j l]
  rw [← hdg]
  exact congrArg (fun f : Lat →+ Lat →+ ZMod 2 ↦ f a b) h

lemma unitExp_add (j : ℤ) (x y : ZMod 2) :
    (if x + y = 0 then 0 else unitExp j) = (if x = 0 then 0 else unitExp j) +
      (if y = 0 then 0 else unitExp j) + dbl (x * (diagCount j * y)) := by
  have h := diag_aux _ (mod_six j)
  rw [unitExp_mod] at h
  change _ + dbl (diagCount j) = 0 at h
  rcases ZMod.eq_zero_or_one x with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one y with rfl | rfl <;>
      simp [CharTwo.add_self_eq_zero, h]

/-- **The phases** are a quadratic function with the pairing of the stabilizers. -/
lemma phase_add (a b : Lat) : phase (a + b) = phase a + phase b + dbl (dot (stab a) b) := by
  classical
  set S := a.support ∪ b.support with hS
  have e (c : Lat) (hc : c.support ⊆ S) : (c.sum fun j x ↦ if x = 0 then 0 else unitExp j) =
      ∑ j ∈ S, if c j = 0 then 0 else unitExp j :=
    sum_of_support_subset c hc _ (by simp)
  have e' : (a.sum fun j x ↦ x * (diagCount j * b j)) = ∑ j ∈ S, a j * (diagCount j * b j) :=
    sum_of_support_subset a Finset.subset_union_left _ (by simp)
  rw [phase, phase, phase, stab_eq_upper, e _ support_add, e a Finset.subset_union_left,
    e b Finset.subset_union_right, e', map_add dbl, map_add dbl, map_sum dbl]
  rw [Finset.sum_congr rfl fun j _ ↦ show (if (a + b) j = 0 then 0 else unitExp j) = _ from
    unitExp_add j (a j) (b j), Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [map_add, AddMonoidHom.add_apply]
  rw [dot_comm (upper b) a, dot_comm a (upper b)]
  ring

/-- The exponent of a list, computed from the generators. -/
def phaseL : List ℤ → ZMod 4
  | [] => 0
  | j :: l => unitExp j + phaseL l + dbl ((l.map fun i ↦ ((stabL j).count i : ZMod 2)).sum)

lemma dot_pts (a : Lat) (l : List ℤ) : dot a (pts l) = (l.map fun i ↦ a i).sum := by
  induction l with
  | nil => simp
  | cons j l ih => simp [ih]

lemma phase_zero : phase 0 = 0 := by simp [phase]

lemma phase_pts (l : List ℤ) : phase (pts l) = phaseL l := by
  induction l with
  | nil => simp [phaseL, phase_zero]
  | cons j l ih =>
    rw [pts_cons, phase_add, ih, phase_single, dot_pts, phaseL]
    simp only [stab_single, pts_apply]

lemma stabL_count_add (j i m : ℤ) :
    (stabL (j + 6 * m)).count (i + 6 * m) = (stabL j).count i := by
  rw [stabL_eq, stabL_eq, count_map_add, count_map_add, Int.add_mul_emod_self_left]
  congr 1; ring

lemma unitExp_add_mul (j m : ℤ) : unitExp (j + 6 * m) = unitExp j := by
  rw [← unitExp_mod, Int.add_mul_emod_self_left, unitExp_mod]

lemma phaseL_add (l : List ℤ) (m : ℤ) : phaseL (l.map (· + 6 * m)) = phaseL l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, phaseL, phaseL, ih, unitExp_add_mul, List.map_map]
    congr 4
    exact funext fun i ↦ by simp [stabL_count_add]

lemma phase_dual_aux : ∀ ρ ∈ Finset.Icc (0 : ℤ) 5,
    phaseL ((colsL ρ).flatMap reflL) + dbl ((((colsL ρ).flatMap reflL).map
      fun i ↦ (((reflL ρ).flatMap clusterL).count i : ZMod 2)).sum) = unitExp ρ := by
  decide +kernel

/-- **Self-duality with signs**: the phases are invariant under the duality. -/
lemma phase_dual (a : Lat) :
    phase (refl (cols a)) + dbl (dot (cluster (refl a)) (refl (cols a))) = phase a := by
  refine quad_ext (f := fun a ↦ phase (refl (cols a)) +
    dbl (dot (cluster (refl a)) (refl (cols a)))) (B := fun a b ↦ dbl (dot (stab a) b))
    (by simp) (fun a b ↦ ?_) phase_add (fun j ↦ ?_) a
  · have h1 : dot (stab (refl (cols a))) (refl (cols b)) =
        dot (cluster (refl a)) (refl (cols b)) := by
      rw [stab, AddMonoidHom.comp_apply, cols_refl_cols]
    have h2 : dot (cluster (refl b)) (refl (cols a)) = dot (stab a) b := by
      rw [dot_cluster_refl]; rfl
    simp only [map_add, phase_add, AddMonoidHom.add_apply, h1, h2]
    have h3 (x : ZMod 2) : dbl x + dbl x = 0 := by
      rw [← map_add, CharTwo.add_self_eq_zero, map_zero]
    linear_combination h3 (dot (cluster (refl a)) (refl (cols b)))
  · have h := phase_dual_aux _ (mod_six j)
    have e : j = j % 6 + 6 * (j / 6) := (Int.emod_add_mul_ediv j 6).symm
    have e1 : (colsL j).flatMap reflL =
        ((colsL (j % 6)).flatMap reflL).map (· + 6 * (-(j / 6))) := by
      conv_lhs => rw [e, colsL_add, flatMap_refl_add]
    have e2 : (reflL j).flatMap clusterL =
        ((reflL (j % 6)).flatMap clusterL).map (· + 6 * (-(j / 6))) := by
      conv_lhs => rw [e]
      simp [reflL, clusterL]; refine ⟨?_, ?_, ?_⟩ <;> ring
    simp only [cols, refl, cluster, lin_single, lin_pts, phase_pts, dot_pts, phase_single,
      pts_apply]
    rw [e1, e2, phaseL_add, List.map_map]
    simp only [Function.comp_def, count_map_add, add_sub_cancel_right]
    rw [h, unitExp_mod]

end LGT.ClusterDuality
