/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianPottsDuality
import LGTLean.Examples.HistoryChains
import LGTLean.Net.WiredShell

/-!
# Histories of an abelian gauge theory as cycles

Let `G` be a finite abelian group with `q` elements.

* `LGT.HistoryCells.card_cycles`: on a finite graph with vertices `V`, let `ω` be a set of bonds.
  **The number of the `G`-valued cycles on `ω`, times `q ^ |V|`, is `q ^ |ω|` times the number of
  the spins `V → Ĝ` that are equal at the ends of the bonds in `ω`**, that is the weight of the
  random clusters.
* `LGT.HistoryCells.historyCycle`: a closed history of the values of the links on the `L × L` torus
  defines a cycle on the torus in space and time of `LGTLean/Examples/HistoryChains.lean`: the
  change of a link on a bond in space, and the flux of a plaquette on a bond in time.
* `LGT.HistoryCells.card_cycles_le`: **the cycles of histories are a subgroup of all cycles of the
  index at most `q ^ (3 L²)`**, whatever the length of the time.

The gauge theory here has no Gauss law, so the law of the histories is not that of the random
clusters: it has fewer cycles. The last statement is what is needed to compare the two.
-/

open Finset Function LGT.Clusters

noncomputable section

namespace LGT.HistoryCells

open GroupElement AbelianPotts

/-! ### Cycles and clusters -/

section Graph

variable {G : Type*} [CommGroup G] [Fintype G] {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] (src dst : E → V)

/-- What flows out of a vertex. -/
def outflow (m : E → G) (v : V) : G :=
  (∏ e with src e = v, m e) * (∏ e with dst e = v, m e)⁻¹

open scoped Classical in
theorem sum_dual_outflow (m : E → G) :
    ∑ s : V → Dual G, ∏ e, (chr (s (src e)) (m e) * chr (s (dst e)) (m e)⁻¹) =
      if ∀ v, outflow src dst m v = 1 then (Fintype.card G : ℂ) ^ Fintype.card V else 0 := by
  have h1 : ∀ s : V → Dual G, ∏ e, (chr (s (src e)) (m e) * chr (s (dst e)) (m e)⁻¹) =
      ∏ v, chr (s v) (outflow src dst m v) := fun s ↦ by
    rw [prod_mul_distrib, ← prod_fiberwise univ src, ← prod_fiberwise univ dst, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ ↦ ?_
    rw [outflow, chr_mul, ← prod_inv_distrib, chr_prod, chr_prod]
    congr 1 <;> refine prod_congr rfl fun e he ↦ ?_ <;> rw [(mem_filter.1 he).2]
  simp only [h1]
  have h2 := (prod_univ_sum (fun _ : V ↦ (univ : Finset (Dual G)))
    fun v χ ↦ chr χ (outflow src dst m v)).symm
  rw [Fintype.piFinset_univ] at h2
  rw [h2]
  simp only [sum_dual_chr]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨v, hv⟩ := h
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)

open scoped Classical in
/-- **Cycles and spins.** -/
theorem card_cycles (ω : Finset E) :
    #(univ.filter fun m : E → G ↦ (∀ v, outflow src dst m v = 1) ∧ ∀ e ∉ ω, m e = 1) *
        Fintype.card G ^ Fintype.card V =
      Fintype.card G ^ #ω *
        #(univ.filter fun s : V → Dual G ↦ ∀ e ∈ ω, s (src e) = s (dst e)) := by
  set q : ℂ := (Fintype.card G : ℂ) with hq
  set P : (E → G) → Prop := fun m ↦ ∀ e ∉ ω, m e = 1 with hP
  -- first the sum over the spins
  have h1 : ∑ m : E → G, ∑ s : V → Dual G, (if P m then
      ∏ e, (chr (s (src e)) (m e) * chr (s (dst e)) (m e)⁻¹) else 0) =
      #(univ.filter fun m : E → G ↦ (∀ v, outflow src dst m v = 1) ∧ P m) *
        q ^ Fintype.card V := by
    rw [card_filter]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases h : P m
    · simp only [h, ite_true, and_true]
      rw [sum_dual_outflow]
      split_ifs <;> simp [hq]
    · simp [h]
  -- first the sum over the cycles
  have h2 : ∀ s : V → Dual G, ∑ m : E → G, (if P m then
      ∏ e, (chr (s (src e)) (m e) * chr (s (dst e)) (m e)⁻¹) else 0) =
        if ∀ e ∈ ω, s (src e) = s (dst e) then q ^ #ω else 0 := fun s ↦ by
    have h3 : ∀ m : E → G, (if P m then
        ∏ e, (chr (s (src e)) (m e) * chr (s (dst e)) (m e)⁻¹) else 0) =
          ∏ e, if e ∈ ω ∨ m e = 1 then chr (s (src e) * (s (dst e))⁻¹) (m e) else 0 := fun m ↦ by
      by_cases h : P m
      · rw [ite_eq_left h]
        refine prod_congr rfl fun e _ ↦ ?_
        rw [ite_eq_left (by by_contra! h4; exact h4.2 (h e h4.1)), mul_chr, inv_chr]
      · rw [ite_eq_right h]
        obtain ⟨e, he, hm⟩ : ∃ e, e ∉ ω ∧ m e ≠ 1 := by simpa [hP] using h
        exact (prod_eq_zero (mem_univ e) (ite_eq_right (by tauto))).symm
    simp only [h3]
    have h4 := (prod_univ_sum (fun _ : E ↦ (univ : Finset G)) fun e a ↦
      if e ∈ ω ∨ a = 1 then chr (s (src e) * (s (dst e))⁻¹) a else 0).symm
    rw [Fintype.piFinset_univ] at h4
    rw [h4]
    have h5 : ∀ e, ∑ a : G, (if e ∈ ω ∨ a = 1 then chr (s (src e) * (s (dst e))⁻¹) a else 0) =
        if e ∈ ω then (if s (src e) = s (dst e) then q else 0) else 1 := fun e ↦ by
      by_cases he : e ∈ ω
      · simp only [he, true_or, ite_true, sum_chr, mul_inv_eq_one, hq]
      · simp [he]
    simp only [h5]
    rw [prod_ite_mem, univ_inter]
    split_ifs with h6
    · rw [prod_congr rfl fun e he ↦ ite_eq_left (h6 e he), prod_const]
    · push Not at h6
      obtain ⟨e, he, h7⟩ := h6
      exact prod_eq_zero he (ite_eq_right h7)
  have h3 : ∑ s : V → Dual G, (if ∀ e ∈ ω, s (src e) = s (dst e) then q ^ #ω else 0) =
      q ^ #ω * #(univ.filter fun s : V → Dual G ↦ ∀ e ∈ ω, s (src e) = s (dst e)) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have h4 := h1.symm.trans (sum_comm.trans ((sum_congr rfl fun s _ ↦ h2 s).trans h3))
  simp only [hP, hq] at h4
  exact_mod_cast h4

/-- The same for the cardinalities of types. -/
theorem natCard_cycles (ω : Finset E) :
    Nat.card {m : E → G // (∀ v, outflow src dst m v = 1) ∧ ∀ e ∉ ω, m e = 1} *
        Fintype.card G ^ Fintype.card V =
      Fintype.card G ^ #ω * Nat.card {s : V → Dual G // ∀ e ∈ ω, s (src e) = s (dst e)} := by
  classical
  have h := card_cycles (G := G) src dst ω
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  convert h

end Graph

/-! ### The cycles of the histories -/

section History

variable {G : Type*} [CommGroup G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The bonds of the torus in space and time. -/
abbrev TBond (ℓ r : ℕ) : Type := SpaceTime.Bond 2 (2 * ℓ) (2 * ℓ * r)

/-- The flux of a plaquette. -/
def flux (p : ZMod (2 * ℓ) × ZMod (2 * ℓ)) (h : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G) : G :=
  h (p, false) * h ((p.1 + 1, p.2), true) * (h (p, true) * h ((p.1, p.2 + 1), false))⁻¹

theorem flux_eq_one_iff (p : ZMod (2 * ℓ) × ZMod (2 * ℓ))
    (h : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G) : flux p h = 1 ↔ Flat p h := by
  rw [flux, mul_inv_eq_one, flat_iff]

/-- The change of a link in a step. -/
def change (g : Site ℓ r → G) (e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) (t : ZMod (2 * ℓ * r)) :
    G := g (e, t + 1) * (g (e, t))⁻¹

/-- **The cycle of a history**: the flux of a plaquette on a bond in time, and the change of a link
on a bond in space. -/
def historyCycle (G : Type*) [CommGroup G] (ℓ r : ℕ) [NeZero ℓ] [NeZero r] :
    (Site ℓ r → G) →* (TBond ℓ r → G) where
  toFun g e := match e with
    | (v, none) => flux (v.1 0, v.1 1) (conf g (v.2 + 1))
    | (v, some i) => if i = 0 then (change g (dualLink v.1 i) v.2)⁻¹ else
        change g (dualLink v.1 i) v.2
  map_one' := by
    funext ⟨v, o⟩
    rcases o with - | i
    · simp [flux, conf]
    · simp [change]
  map_mul' g g' := by
    funext ⟨v, o⟩
    rcases o with - | i
    · simp only [flux, conf, Pi.mul_apply, mul_inv]
      ac_rfl
    · simp only [change, Pi.mul_apply, mul_inv]
      split_ifs
      · simp only [inv_inv]
        ac_rfl
      · ac_rfl

theorem historyCycle_time (g : Site ℓ r → G) (v : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) :
    historyCycle G ℓ r g (v, none) = 1 ↔ Flat (v.1 0, v.1 1) (conf g (v.2 + 1)) :=
  flux_eq_one_iff _ _

theorem historyCycle_space (g : Site ℓ r → G) (v : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r))
    (i : Fin 2) : historyCycle G ℓ r g (v, some i) = 1 ↔
      conf g (v.2 + 1) (dualLink v.1 i) = conf g v.2 (dualLink v.1 i) := by
  have h1 : historyCycle G ℓ r g (v, some i) = if i = 0 then (change g (dualLink v.1 i) v.2)⁻¹ else
        change g (dualLink v.1 i) v.2 := rfl
  have h2 : change g (dualLink v.1 i) v.2 = 1 ↔
      conf g (v.2 + 1) (dualLink v.1 i) = conf g v.2 (dualLink v.1 i) := mul_inv_eq_one
  rw [h1, ← h2]
  split_ifs
  · exact inv_eq_one
  · exact Iff.rfl

/-- The end of a bond. -/
def bondEnd (e : TBond ℓ r) : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) := e.1 + SpaceTime.step e.2

open scoped Classical in
theorem outflow_eq (m : TBond ℓ r → G) (v : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) :
    outflow Prod.fst bondEnd m v = (∏ o, m (v, o)) * (∏ o, m (v - SpaceTime.step o, o))⁻¹ := by
  rw [outflow]
  refine congrArg₂ (fun a b ↦ a * b⁻¹) ?_ ?_
  · refine prod_nbij' (fun e ↦ e.2) (fun o ↦ (v, o)) ?_ ?_ ?_ ?_ ?_
    · exact fun _ _ ↦ mem_univ _
    · exact fun o _ ↦ mem_filter.2 ⟨mem_univ _, rfl⟩
    · rintro ⟨u, o⟩ he
      exact Prod.ext (mem_filter.1 he).2.symm rfl
    · exact fun _ _ ↦ rfl
    · rintro ⟨u, o⟩ he
      rw [← (mem_filter.1 he).2]
  · refine prod_nbij' (fun e ↦ e.2) (fun o ↦ (v - SpaceTime.step o, o)) ?_ ?_ ?_ ?_ ?_
    · exact fun _ _ ↦ mem_univ _
    · exact fun o _ ↦ mem_filter.2 ⟨mem_univ _, sub_add_cancel _ _⟩
    · rintro ⟨u, o⟩ he
      have h : u + SpaceTime.step o = v := (mem_filter.1 he).2
      exact Prod.ext (by rw [← h, add_sub_cancel_right]) rfl
    · exact fun _ _ ↦ rfl
    · rintro ⟨u, o⟩ he
      have h : u + SpaceTime.step o = v := (mem_filter.1 he).2
      dsimp only
      rw [← h, add_sub_cancel_right]

/-- **The histories define cycles**: the flux of a plaquette changes by the changes of its links. -/
theorem outflow_historyCycle (g : Site ℓ r → G) (v : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) :
    outflow Prod.fst bondEnd (historyCycle G ℓ r g) v = 1 := by
  obtain ⟨y, s⟩ := v
  rw [outflow_eq, mul_inv_eq_one, Fintype.prod_option, Fintype.prod_option, Fin.prod_univ_two,
    Fin.prod_univ_two]
  simp only [historyCycle, MonoidHom.coe_mk, OneHom.coe_mk, SpaceTime.step, Prod.mk_sub_mk,
    sub_zero, ite_true, one_ne_zero, ite_false, dualLink, flux, change, conf, sub_add_cancel,
    Pi.sub_apply, Pi.single_eq_same, Pi.single_apply, zero_ne_one]
  simp only [mul_inv, inv_inv]
  have h : ∀ a b c d a' b' c' d' : G, a * b * (c⁻¹ * d⁻¹) * (b⁻¹ * b' * (d * d'⁻¹)) =
      a' * b' * (c'⁻¹ * d'⁻¹) * (c⁻¹ * c' * (a * a'⁻¹)) := fun a b c d a' b' c' d' ↦ by
    have h1 : a * b * (c⁻¹ * d⁻¹) * (b⁻¹ * b' * (d * d'⁻¹)) =
        a * c⁻¹ * b' * d'⁻¹ * (b * b⁻¹) * (d * d⁻¹) := by ac_rfl
    have h2 : a' * b' * (c'⁻¹ * d'⁻¹) * (c⁻¹ * c' * (a * a'⁻¹)) =
        a * c⁻¹ * b' * d'⁻¹ * (a' * a'⁻¹) * (c' * c'⁻¹) := by ac_rfl
    rw [h1, h2]
    simp
  exact h _ _ _ _ _ _ _ _

/-- The group of all cycles. -/
def cycles (G : Type*) [CommGroup G] (ℓ r : ℕ) [NeZero ℓ] [NeZero r] :
    Subgroup (TBond ℓ r → G) where
  carrier := {m | ∀ v, outflow Prod.fst bondEnd m v = 1}
  one_mem' v := by simp [outflow]
  mul_mem' {m m'} h h' v := by
    have h1 : outflow Prod.fst bondEnd (m * m') v = outflow Prod.fst bondEnd m v *
        outflow Prod.fst bondEnd m' v := by
      simp only [outflow, Pi.mul_apply, prod_mul_distrib, mul_inv]
      ac_rfl
    rw [h1, h v, h' v, one_mul]
  inv_mem' {m} h v := by
    have h1 : outflow Prod.fst bondEnd m⁻¹ v = (outflow Prod.fst bondEnd m v)⁻¹ := by
      simp only [outflow, Pi.inv_apply, prod_inv_distrib, mul_inv]
    rw [h1, h v, inv_one]

theorem range_historyCycle_le : (historyCycle G ℓ r).range ≤ cycles G ℓ r := by
  rintro _ ⟨g, rfl⟩
  exact outflow_historyCycle g

/-- A function that does not change in time is given by its values at the time `0`. -/
theorem eq_of_step {X : Type*} {T : ℕ} [NeZero T] {f : ZMod T → X} (h : ∀ s, f (s + 1) = f s)
    (s : ZMod T) : f s = f 0 := by
  have h1 : ∀ k : ℕ, f (k : ZMod T) = f 0 := fun k ↦ by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ, h, ih]
  have h2 := h1 s.val
  rwa [ZMod.natCast_zmod_val] at h2

variable [Fintype G]

/-- Spins constant on all bonds are fixed by their value at a single point. -/
theorem card_constant_spins_le_card {X : Type*} [Finite X] :
    Nat.card {s : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) → X //
      ∀ e ∈ (univ : Finset (TBond ℓ r)), s e.1 = s (bondEnd e)} ≤ Nat.card X := by
  have h5 : ∀ s : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) → X,
      (∀ e ∈ (univ : Finset (TBond ℓ r)), s e.1 = s (bondEnd e)) → ∀ y t, s (y, t) = s (y, 0) :=
    fun s hs y ↦ eq_of_step (f := fun t ↦ s (y, t)) fun t ↦ by
      have h6 := hs ((y, t), none) (mem_univ _)
      simp only [bondEnd, SpaceTime.step, Prod.mk_add_mk, add_zero] at h6
      exact h6.symm
  have h6 : ∀ s : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) → X,
      (∀ e ∈ (univ : Finset (TBond ℓ r)), s e.1 = s (bondEnd e)) → ∀ y, s (y, 0) = s 0 := by
    intro s hs y
    have h : ∀ z i, s (z + Pi.single i 1, 0) = s (z, 0) := fun z i ↦ by
      simpa [bondEnd, SpaceTime.step] using (hs ((z, 0), some i) (mem_univ _)).symm
    have hx : ∀ x, s (![x, y 1], 0) = s (![0, y 1], 0) :=
      eq_of_step (f := fun x ↦ s (![x, y 1], 0)) fun x ↦ by
        rw [← h ![x, y 1] 0]
        congr 2
        funext i
        fin_cases i <;> simp
    have hy : ∀ z, s (![0, z], 0) = s (![0, 0], 0) :=
      eq_of_step (f := fun z ↦ s (![0, z], 0)) fun z ↦ by
        rw [← h ![0, z] 1]
        congr 2
        funext i
        fin_cases i <;> simp
    have h0 : (![0, 0] : Fin 2 → ZMod (2 * ℓ)) = 0 := by funext i; fin_cases i <;> rfl
    have h1 : ![y 0, y 1] = y := by funext i; fin_cases i <;> rfl
    exact (congrArg (fun z ↦ s (z, 0)) h1.symm).trans
      ((hx _).trans ((hy _).trans (congrArg (fun z ↦ s (z, 0)) h0)))
  refine Nat.card_le_card_of_injective (fun s ↦ s.val 0) fun s s' h ↦ ?_
  refine Subtype.ext (funext fun ⟨y, t⟩ ↦ ?_)
  rw [h5 s.val s.property, h5 s'.val s'.property, h6 s.val s.property, h6 s'.val s'.property]
  exact h

/-- Spins that are equal at the ends of all bonds in time. -/
theorem card_constant_spins_le {X : Type*} [Finite X] :
    Nat.card {s : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) → X //
      ∀ e ∈ (univ : Finset (TBond ℓ r)), s e.1 = s (bondEnd e)} ≤ Nat.card X ^ (2 * ℓ) ^ 2 := by
  exact card_constant_spins_le_card.trans
    (Nat.le_self_pow (by have := NeZero.pos ℓ; positivity) _)

/-- The histories without a change and without flux. -/
theorem card_ker_historyCycle_le :
    Nat.card (historyCycle G ℓ r).ker ≤ Fintype.card G ^ (2 * (2 * ℓ) ^ 2) := by
  have h5 : Nat.card ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G) =
      Fintype.card G ^ (2 * (2 * ℓ) ^ 2) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_prod, ZMod.card, Fintype.card_bool]
    congr 1
    ring
  rw [← h5]
  refine Nat.card_le_card_of_injective (fun g e ↦ g.val (e, 0)) fun g g' h ↦ ?_
  have h6 : ∀ g ∈ (historyCycle G ℓ r).ker, ∀ e t, g (e, t) = g (e, 0) := fun g hg e ↦
    eq_of_step (f := fun t ↦ g (e, t)) fun t ↦ by
      have hlink : ∃ y i, dualLink (ℓ := ℓ) y i = e := by
        obtain ⟨⟨a, b⟩, _ | _⟩ := e
        · exact ⟨![a, b - 1], 1, by simp [dualLink]⟩
        · exact ⟨![a - 1, b], 0, by simp [dualLink]⟩
      obtain ⟨y, i, rfl⟩ := hlink
      exact (historyCycle_space g (y, t) i).1 (congrFun (MonoidHom.mem_ker.1 hg) _)
  refine Subtype.ext (funext fun ⟨e, t⟩ ↦ ?_)
  rw [h6 g.val g.property, h6 g'.val g'.property]
  exact congrFun h e

/-- The number of all cycles. -/
theorem card_all_cycles_le_card_mul : Nat.card (cycles G ℓ r) *
    Fintype.card G ^ Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) ≤
      Fintype.card G ^ (3 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r))) *
        Fintype.card G := by
  have h2 := natCard_cycles (G := G) (Prod.fst : TBond ℓ r → _) bondEnd univ
  have h3 : Nat.card (cycles G ℓ r) = Nat.card {m : TBond ℓ r → G //
      (∀ v, outflow Prod.fst bondEnd m v = 1) ∧ ∀ e ∉ (univ : Finset (TBond ℓ r)), m e = 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun m ↦
      ⟨fun h ↦ ⟨h, fun e he ↦ absurd (mem_univ e) he⟩, fun h ↦ h.1⟩)
  have h4 : #(univ : Finset (TBond ℓ r)) =
      3 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, mul_comm]
  have h5 := card_constant_spins_le_card (ℓ := ℓ) (r := r) (X := Dual G)
  rw [Nat.card_eq_fintype_card (α := Dual G), card_dual] at h5
  rw [h4] at h2
  rw [h3]
  have key : ∀ A X s t : ℕ, A = X * s → s ≤ t → A ≤ X * t := fun A X s t h h' ↦
    h.le.trans (Nat.mul_le_mul_left X h')
  exact key _ _ _ _ h2 h5

/-- The number of all cycles. -/
theorem card_all_cycles_le : Nat.card (cycles G ℓ r) *
    Fintype.card G ^ Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) ≤
      Fintype.card G ^ (3 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r))) *
        Fintype.card G ^ (2 * ℓ) ^ 2 := by
  exact card_all_cycles_le_card_mul.trans (Nat.mul_le_mul_left _
    (Nat.le_self_pow (by have := NeZero.pos ℓ; positivity) _))

/-- The factor left over after summing the kernel of the history map is at most `q`,
independently of the spatial volume. -/
theorem card_cycles_le_ker_mul_range : Nat.card (cycles G ℓ r) ≤
    Fintype.card G * Nat.card (historyCycle G ℓ r).ker * Nat.card (historyCycle G ℓ r).range := by
  have h1 := card_all_cycles_le_card_mul (G := G) (ℓ := ℓ) (r := r)
  have h3 : Nat.card (Site ℓ r → G) =
      Fintype.card G ^ (2 * Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r))) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    congr 1
    simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_fun, Fintype.card_fin]
    ring
  have h4 := (historyCycle G ℓ r).ker.card_mul_index
  rw [Subgroup.index_ker, h3] at h4
  have hq0 : 0 < Fintype.card G := Fintype.card_pos
  generalize Fintype.card G = q at *
  generalize Fintype.card (SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) = W at *
  rw [mul_assoc, h4]
  refine Nat.le_of_mul_le_mul_right (h1.trans ?_) (pow_pos hq0 W)
  exact le_of_eq (by ring)

/-- **The cycles of the histories have a small index in all cycles.** -/
theorem card_cycles_le : Nat.card (cycles G ℓ r) ≤
    Fintype.card G ^ (3 * (2 * ℓ) ^ 2) * Nat.card (historyCycle G ℓ r).range := by
  refine card_cycles_le_ker_mul_range.trans (Nat.mul_le_mul_right _ ?_)
  rw [show 3 * (2 * ℓ) ^ 2 = (2 * ℓ) ^ 2 + 2 * (2 * ℓ) ^ 2 by ring, pow_add]
  exact Nat.mul_le_mul (Nat.le_self_pow (by have := NeZero.pos ℓ; positivity) _)
    card_ker_historyCycle_le

end History

end LGT.HistoryCells

end
