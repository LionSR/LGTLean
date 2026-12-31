/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugeMagnetic
import LGTLean.Net.SpinChains
import Mathlib.Algebra.CharP.Two

/-!
# The dual spins of the `ℤ₂` gauge theory in space and time

The partition functions of the `ℤ₂` gauge theory with `n + 1` time steps are sums over spins at the
vertices and at the links at every time (`LGT.GroupElement.pathSets`,
`LGTLean/Examples/IsingGaugeMagnetic.lean`), with the coupling `t` of the electric and of the
magnetic term. Here they are compared with those of dual spins `σ_{p,i} = ±1`, one for every
plaquette and every time (`LGT.GroupElement.dualSets`). The electric term of a link `e` at the time
`i` couples the spins of the plaquettes that contain `e`, the magnetic term of a plaquette couples
its spins at successive times, and the dual coupling is `(1 - t)/(1 + t)`.

Let `h` be a set of links and `k` one of plaquettes, as functions with values in `ℤ/2`, and let
`Z*(h, k)` be the dual partition function with reversed signs on the links in `h` at all times and,
between the last time and the first, on the plaquettes in `k`. The set `h` is the electric field at
the last time without the dual spins. Let `Z_α` be the sum over the original spins with the
charges `α`. With a constant `K > 0` that does not depend on `α`:

* `Z_α ≤ K Σ_{∂h = α} Σ_k Z*(h, k)` (`LGT.GroupElement.pathSum_le`);
* `K Z*(h, 0) ≤ 2^{|P|} Z_α` for every `h` with `∂h = α` (`LGT.GroupElement.dualSum_le`).

The number of terms and `2^{|P|}` do not depend on `n`, so they do not matter for the lowest
energies. No statement on the homology of the lattice is needed. The lattice, the dimension and the
closed sets of links of the plaquettes are arbitrary.

*Proof.* The sums over the original spins are sums over chains
(`LGTLean/Net/SpinChains.lean`), the electric field and the plaquettes that change it. The dual
spin `σ_{p,i}` is the parity of the changes at `p` up to the time `i`.

The duality of the two theories is well known; it is used here as inequalities only.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace GroupElement

open Ising

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  [DecidableEq P] {Λ : Lattice V E}

/-- The incidence of links and plaquettes modulo two. -/
def incidence (A : P → Finset E) (e : E) (p : P) : ZMod 2 := if e ∈ A p then 1 else 0

variable (Λ) in
/-- The boundary of a set of links. -/
def linkBoundary (h : E → ZMod 2) : V → ZMod 2 :=
  ∑ e, h e • (Pi.single (Λ.src e) 1 + Pi.single (Λ.dst e) 1)

theorem mem_pathSets_inr (A : P → Finset E) (n : ℕ) (e : E) (i j : Fin (n + 1)) (p : P) :
    (.inr (e, i) : V ⊕ (E × Fin (n + 1))) ∈ pathSets Λ A n (.inr (p, j)) ↔ j = i ∧ e ∈ A p := by
  change _ ∈ (A p).map _ ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact ⟨h2, h1 ▸ ha⟩
  · rintro ⟨rfl, h⟩
    exact ⟨e, h, rfl⟩

/-- The boundary of a chain at a link at a time. -/
theorem chainBoundary_pathSets_inr (A : P → Finset E) (n : ℕ)
    (f : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ZMod 2) (e : E) (i : Fin (n + 1)) :
    chainBoundary (pathSets Λ A n) f (.inr (e, i)) =
      f (.inl (e, i)) + f (.inl (e, i - 1)) + ∑ p, incidence A e p * f (.inr (p, i)) := by
  rw [chainBoundary, Finset.sum_apply, Fintype.sum_sum_type]
  congr 1
  · have h1 : ∀ q : E × Fin (n + 1), (f (.inl q) • indicatorTwo (pathSets Λ A n (.inl q)))
        (.inr (e, i)) = (if q = (e, i) then f (.inl q) else 0) +
          if q = (e, i - 1) then f (.inl q) else 0 := fun q ↦ by
      have h2 : indicatorTwo (if q.2 = Fin.last n then
          symmDiff {(.inl (Λ.src q.1) : V ⊕ (E × Fin (n + 1)))} {.inl (Λ.dst q.1)} else ∅)
            (.inr (e, i)) = 0 := by
        split_ifs <;> simp [indicatorTwo, mem_symmDiff]
      rw [Pi.smul_apply, pathSets, indicatorTwo_symmDiff, indicatorTwo_symmDiff, Pi.add_apply, h2,
        add_zero, Pi.add_apply, indicatorTwo_singleton, indicatorTwo_singleton, Pi.single_apply,
        Pi.single_apply, smul_eq_mul, mul_add]
      congr 1
      · by_cases h : q = (e, i)
        · simp [h]
        · simp [h, Ne.symm h]
      · have h3 : (Sum.inr (e, i) : V ⊕ (E × Fin (n + 1))) = .inr (q.1, q.2 + 1) ↔
            q = (e, i - 1) := by
          rw [Sum.inr.injEq, Prod.ext_iff, Prod.ext_iff]
          constructor
          · rintro ⟨h4, h5⟩
            exact ⟨h4.symm, eq_sub_of_add_eq h5.symm⟩
          · rintro ⟨h4, h5⟩
            exact ⟨h4.symm, (add_eq_of_eq_sub h5).symm⟩
        by_cases h : q = (e, i - 1)
        · rw [ite_eq_left (h3.2 h), ite_eq_left h, mul_one]
        · rw [ite_eq_right (mt h3.1 h), ite_eq_right h, mul_zero]
    rw [sum_congr rfl fun q _ ↦ h1 q, sum_add_distrib]
    simp
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_eq_single i]
    · rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      simp [indicatorTwo, incidence, mem_pathSets_inr]
    · intro j _ hj
      have h1 : indicatorTwo (pathSets Λ A n (.inr (p, j))) (.inr (e, i)) = 0 := by
        simp [indicatorTwo, mem_pathSets_inr, hj]
      rw [Pi.smul_apply, h1, smul_zero]
    · exact fun h ↦ (h (mem_univ i)).elim

/-- The boundary of a chain at a vertex is that of the electric field at the last time. -/
theorem chainBoundary_pathSets_inl (A : P → Finset E) (n : ℕ)
    (f : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ZMod 2) (v : V) :
    chainBoundary (pathSets Λ A n) f (.inl v) =
      linkBoundary Λ (fun e ↦ f (.inl (e, Fin.last n))) v := by
  rw [chainBoundary, Finset.sum_apply, Fintype.sum_sum_type, linkBoundary, Finset.sum_apply]
  have h0 : ∀ q : P × Fin (n + 1), (f (.inr q) • indicatorTwo (pathSets Λ A n (.inr q)))
      (.inl v) = 0 := fun q ↦ by
    have h1 : indicatorTwo (pathSets Λ A n (.inr q)) (.inl v) = 0 := by
      simp [indicatorTwo, pathSets]
    rw [Pi.smul_apply, h1, smul_zero]
  rw [sum_eq_zero (s := univ (α := P × Fin (n + 1))) fun q _ ↦ h0 q, add_zero,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ ↦ ?_
  have h1 : ∀ j, indicatorTwo (symmDiff {(.inr (e, j) : V ⊕ (E × Fin (n + 1)))}
      {.inr (e, j + 1)}) (.inl v) = 0 := fun j ↦ by simp [indicatorTwo, mem_symmDiff]
  rw [sum_eq_single (Fin.last n)]
  · rw [Pi.smul_apply, Pi.smul_apply, pathSets, indicatorTwo_symmDiff, Pi.add_apply, h1, zero_add,
      ite_eq_left rfl, indicatorTwo_symmDiff, indicatorTwo_singleton, indicatorTwo_singleton,
      Pi.add_apply, Pi.add_apply]
    simp only [Pi.single_apply, Sum.inl.injEq]
  · intro j _ hj
    rw [Pi.smul_apply, pathSets, indicatorTwo_symmDiff, Pi.add_apply, h1, zero_add,
      ite_eq_right hj]
    simp [indicatorTwo]
  · exact fun h ↦ (h (mem_univ _)).elim

/-! ### The dual spins -/

/-- The sets of dual spins that are coupled: the plaquettes that contain a link, at one time, and
one plaquette at successive times. -/
def dualSets (A : P → Finset E) (n : ℕ) :
    (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → Finset (P × Fin (n + 1))
  | .inl q => univ.filter fun r ↦ r.2 = q.2 ∧ q.1 ∈ A r.1
  | .inr q => symmDiff {q} {(q.1, q.2 - 1)}

/-- The signs of the dual couplings. -/
def dualSign (n : ℕ) (h : E → ZMod 2) (k : P → ZMod 2) :
    (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ℤˣ
  | .inl q => signTwo (h q.1)
  | .inr q => if q.2 = 0 then signTwo (k q.1) else 1

/-- The dual couplings. -/
def dualCoupling {I : Type*} (t : I → ℝ) (x : I) : ℝ := (1 - t x) / (1 + t x)

/-- The dual partition function with reversed signs. -/
def dualSum (A : P → Finset E) (n : ℕ) (t : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ℝ)
    (h : E → ZMod 2) (k : P → ZMod 2) : ℝ :=
  ∑ σ, coupledWeight (dualSets A n) (fun x ↦ sgnR (dualSign n h k x) * dualCoupling t x) σ

/-- The chain of the dual spins: the electric field and its changes. -/
def dualChain (A : P → Finset E) (n : ℕ) (h : E → ZMod 2) (k : P → ZMod 2)
    (s : P × Fin (n + 1) → ZMod 2) : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ZMod 2
  | .inl q => h q.1 + ∑ p, incidence A q.1 p * s (p, q.2)
  | .inr q => s q + s (q.1, q.2 - 1) + if q.2 = 0 then k q.1 else 0

/-- The signs of functions with values in `ℤ/2`. -/
def signsEquiv (W : Type*) : (W → ZMod 2) ≃ (W → ℤˣ) :=
  Equiv.piCongrRight fun _ ↦
    { toFun := signTwo
      invFun := fun u ↦ if u = 1 then 0 else 1
      left_inv := by decide
      right_inv := by decide }

theorem signsEquiv_apply {W : Type*} (s : W → ZMod 2) (w : W) :
    signsEquiv W s w = signTwo (s w) := rfl

omit [DecidableEq E] [DecidableEq P] [Fintype E] in
theorem sgnR_signTwo_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgnR (signTwo (∑ i ∈ s, f i)) = ∏ i ∈ s, sgnR (signTwo (f i)) := by
  rw [signTwo_sum]
  simp only [sgnR, Units.coe_prod, Int.cast_prod]

theorem sgnR_signTwo_dualChain (A : P → Finset E) (n : ℕ) (h : E → ZMod 2) (k : P → ZMod 2)
    (s : P × Fin (n + 1) → ZMod 2) (x : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1))) :
    sgnR (signTwo (dualChain A n h k s x)) =
      sgnR (dualSign n h k x) * spin (dualSets A n x) (signsEquiv _ s) := by
  have hmul : ∀ a b, sgnR (a * b) = sgnR a * sgnR b := fun a b ↦ by
    simp only [sgnR, Units.val_mul, Int.cast_mul]
  rcases x with ⟨e, i⟩ | ⟨p, i⟩
  · rw [dualChain, signTwo_add, hmul, dualSign, sgnR_signTwo_sum]
    congr 1
    rw [dualSets, spin, prod_filter, Fintype.prod_prod_type]
    refine prod_congr rfl fun p _ ↦ ?_
    rw [prod_eq_single i]
    · by_cases hp : e ∈ A p
      · simp [incidence, hp, signsEquiv_apply, sgnR]
      · simp [incidence, hp, signTwo, sgnR]
    · exact fun j _ hj ↦ ite_eq_right fun h ↦ hj h.1
    · exact fun h ↦ (h (mem_univ i)).elim
  · rw [dualChain, signTwo_add, signTwo_add, hmul, hmul, dualSign, dualSets, ← spin_mul_spin,
      mul_comm]
    congr 1
    · split_ifs <;> rfl
    · simp only [spin, prod_singleton, signsEquiv_apply, sgnR]

/-- The factor between the weights of the chains and of the dual spins. -/
def dualFactor {I : Type*} [Fintype I] (t : I → ℝ) : ℝ := ∏ x, (1 + t x) / 2

theorem dualFactor_pos {I : Type*} [Fintype I] {t : I → ℝ} (ht : ∀ x, 0 ≤ t x) :
    0 < dualFactor t := prod_pos fun x _ ↦ by
  have := ht x
  positivity

theorem sum_prod_dualChain (A : P → Finset E) (n : ℕ)
    {t : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ℝ} (ht : ∀ x, 0 ≤ t x) (h : E → ZMod 2)
    (k : P → ZMod 2) : ∑ s, ∏ x, chainWeight (t x) (dualChain A n h k s x) =
      dualFactor t * dualSum A n t h k := by
  rw [dualSum, ← Equiv.sum_comp (signsEquiv (P × Fin (n + 1))), mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [dualFactor, coupledWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ ↦ ?_
  rw [chainWeight_eq (ht x), sgnR_signTwo_dualChain, dualCoupling]
  ring

theorem fin_zero_sub_one (n : ℕ) : (0 : Fin (n + 1)) - 1 = Fin.last n := by
  rw [sub_eq_iff_eq_add, Fin.last_add_one]

theorem linkBoundary_add (h h' : E → ZMod 2) :
    linkBoundary Λ (h + h') = linkBoundary Λ h + linkBoundary Λ h' := by
  simp only [linkBoundary, Pi.add_apply, add_smul, sum_add_distrib]

theorem linkBoundary_sum {ι : Type*} (s : Finset ι) (h : ι → E → ZMod 2) :
    linkBoundary Λ (∑ i ∈ s, h i) = ∑ i ∈ s, linkBoundary Λ (h i) := by
  simp only [linkBoundary, Finset.sum_apply, sum_smul]
  rw [sum_comm]

theorem linkBoundary_smul (c : ZMod 2) (h : E → ZMod 2) :
    linkBoundary Λ (c • h) = c • linkBoundary Λ h := by
  simp only [linkBoundary, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]

/-- The spins of the charges. -/
def chargeChain (n : ℕ) (α : V → ZMod 2) : V ⊕ (E × Fin (n + 1)) → ZMod 2 := Sum.elim α fun _ ↦ 0

/-- The chains of dual spins have the boundary of the electric field. -/
theorem chainBoundary_dualChain {A : P → Finset E}
    (hA : ∀ p, linkBoundary Λ (fun e ↦ incidence A e p) = 0) (n : ℕ) (h : E → ZMod 2)
    (s : P × Fin (n + 1) → ZMod 2) :
    chainBoundary (pathSets Λ A n) (dualChain A n h 0 s) =
      chargeChain n (linkBoundary Λ h) := by
  funext w
  rcases w with v | ⟨e, i⟩
  · rw [chainBoundary_pathSets_inl, chargeChain, Sum.elim_inl]
    have h1 : (fun e ↦ dualChain A n h 0 s (.inl (e, Fin.last n))) =
        h + ∑ p, s (p, Fin.last n) • fun e ↦ incidence A e p := by
      funext e
      simp only [dualChain, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h1, linkBoundary_add, linkBoundary_sum]
    simp only [linkBoundary_smul, hA, smul_zero, sum_const_zero, add_zero]
  · rw [chainBoundary_pathSets_inr, chargeChain, Sum.elim_inr]
    simp only [dualChain, Pi.zero_apply, ite_self, add_zero, mul_add, sum_add_distrib]
    set a := ∑ p, incidence A e p * s (p, i)
    set b := ∑ p, incidence A e p * s (p, i - 1)
    calc _ = (h e + h e) + (a + a) + (b + b) := by ring
      _ = 0 := by simp only [CharTwo.add_self_eq_zero, add_zero]

variable {A : P → Finset E} {n : ℕ} {t : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ℝ}

/-- **The lower bound**: every electric field with the given charges gives one term. -/
theorem dualSum_le (hA : ∀ p, linkBoundary Λ (fun e ↦ incidence A e p) = 0) (ht : ∀ x, 0 ≤ t x)
    (h : E → ZMod 2) : dualFactor t * dualSum A n t h 0 ≤
      2 ^ Fintype.card P * chainSum (pathSets Λ A n) t (chargeChain n (linkBoundary Λ h)) := by
  classical
  rw [← sum_prod_dualChain A n ht, chainSum]
  -- the spins are known from the chain and the spins at the first time
  set Φ : (P × Fin (n + 1) → ZMod 2) →
      (P → ZMod 2) × ((E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ZMod 2) := fun s ↦
    (fun p ↦ s (p, 0), dualChain A n h 0 s) with hΦ
  have hinj : Function.Injective Φ := fun s s' hs ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hs
    funext ⟨p, i⟩
    induction i using Fin.induction with
    | zero => exact congrFun h1 p
    | succ j ih =>
      have h3 := congrFun h2 (.inr (p, j.succ))
      have h4 : j.succ - 1 = j.castSucc := by
        rw [sub_eq_iff_eq_add, Fin.coeSucc_eq_succ]
      simp only [dualChain, Pi.zero_apply, ite_self, add_zero, h4, ih] at h3
      exact add_right_cancel h3
  have hnn : ∀ f : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ZMod 2,
      0 ≤ ∏ x, chainWeight (t x) (f x) := fun f ↦ prod_nonneg fun x _ ↦ chainWeight_nonneg (ht x) _
  have h1 : ∑ s, ∏ x, chainWeight (t x) (dualChain A n h 0 s x) =
      ∑ q ∈ univ.image Φ, ∏ x, chainWeight (t x) (q.2 x) :=
    (sum_image (f := fun q : (P → ZMod 2) × ((E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ZMod 2) ↦
      ∏ x, chainWeight (t x) (q.2 x)) fun s _ s' _ hs ↦ hinj hs).symm
  have h2 : univ.image Φ ⊆ (univ : Finset (P → ZMod 2)) ×ˢ (univ.filter fun f ↦
      chainBoundary (pathSets Λ A n) f = chargeChain n (linkBoundary Λ h)) := fun q hq ↦ by
    obtain ⟨s, -, rfl⟩ := mem_image.1 hq
    exact mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, chainBoundary_dualChain hA n h s⟩⟩
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg h2 fun q _ _ ↦ hnn q.2).trans_eq ?_
  rw [sum_product]
  dsimp only
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- The dual spins of a chain. -/
def spinsOf (f : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ZMod 2) (q : P × Fin (n + 1)) : ZMod 2 :=
  ∑ j ∈ univ.filter fun j ↦ j ≤ q.2, f (.inr (q.1, j))

omit [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P] in
theorem spinsOf_zero (f : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ZMod 2) (p : P) :
    spinsOf f (p, 0) = f (.inr (p, 0)) := by
  rw [spinsOf, sum_eq_single 0]
  · intro j hj h0
    exact (h0 (Fin.le_zero_iff.1 (mem_filter.1 hj).2)).elim
  · intro h
    exact (h (by simp)).elim

omit [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P] in
theorem spinsOf_succ (f : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ZMod 2) (p : P) (j : Fin n) :
    spinsOf f (p, j.succ) = f (.inr (p, j.succ)) + spinsOf f (p, j.castSucc) := by
  have h1 : (univ.filter fun i : Fin (n + 1) ↦ i ≤ j.succ) =
      insert j.succ (univ.filter fun i : Fin (n + 1) ↦ i ≤ j.castSucc) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [spinsOf, spinsOf, h1, sum_insert]
  simp [Fin.le_def]

/-- A chain whose boundary is a set of charges is that of dual spins. -/
theorem eq_dualChain {f : (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ZMod 2} {α : V → ZMod 2}
    (hf : chainBoundary (pathSets Λ A n) f = chargeChain n α) :
    linkBoundary Λ (fun e ↦ f (.inl (e, Fin.last n))) = α ∧
      f = dualChain A n (fun e ↦ f (.inl (e, Fin.last n)))
        (fun p ↦ spinsOf f (p, Fin.last n)) (spinsOf f) := by
  constructor
  · funext v
    rw [← chainBoundary_pathSets_inl A n f v, hf, chargeChain, Sum.elim_inl]
  have h1 : ∀ e i, f (.inl (e, i)) =
      f (.inl (e, i - 1)) + ∑ p, incidence A e p * f (.inr (p, i)) := fun e i ↦ by
    have h2 := congrFun hf (.inr (e, i))
    rw [chainBoundary_pathSets_inr, chargeChain, Sum.elim_inr] at h2
    set a := f (.inl (e, i))
    set b := f (.inl (e, i - 1))
    set c := ∑ p, incidence A e p * f (.inr (p, i))
    revert h2
    generalize a = a
    generalize b = b
    generalize c = c
    revert a b c
    decide
  have hpred : ∀ j : Fin n, j.succ - 1 = j.castSucc := fun j ↦ by
    rw [sub_eq_iff_eq_add, Fin.coeSucc_eq_succ]
  funext x
  rcases x with ⟨e, i⟩ | ⟨p, i⟩
  · change _ = f (.inl (e, Fin.last n)) + ∑ p, incidence A e p * spinsOf f (p, i)
    induction i using Fin.induction with
    | zero => simp only [spinsOf_zero, h1 e 0, fin_zero_sub_one]
    | succ j ih =>
      rw [h1 e j.succ, hpred, ih]
      simp only [spinsOf_succ, mul_add, sum_add_distrib]
      ring
  · change _ = spinsOf f (p, i) + spinsOf f (p, i - 1) +
      if i = 0 then spinsOf f (p, Fin.last n) else 0
    induction i using Fin.cases with
    | zero => rw [spinsOf_zero, fin_zero_sub_one, ite_eq_left rfl, add_assoc,
      CharTwo.add_self_eq_zero,
        add_zero]
    | succ j => rw [spinsOf_succ, hpred, ite_eq_right (Fin.succ_ne_zero j), add_zero, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]

/-- **The upper bound**: every chain is that of an electric field at the last time, of the parity
of the changes of every plaquette, and of dual spins. -/
theorem pathSum_le (ht : ∀ x, 0 ≤ t x) (α : V → ZMod 2) :
    chainSum (pathSets Λ A n) t (chargeChain n α) ≤
      dualFactor t * ∑ h with linkBoundary Λ h = α, ∑ k, dualSum A n t h k := by
  classical
  simp only [mul_sum, ← sum_prod_dualChain A n ht]
  rw [chainSum]
  set Φ : ((E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ZMod 2) →
      (E → ZMod 2) × (P → ZMod 2) × (P × Fin (n + 1) → ZMod 2) := fun f ↦
    (fun e ↦ f (.inl (e, Fin.last n)), fun p ↦ spinsOf f (p, Fin.last n), spinsOf f) with hΦ
  set S := univ.filter fun f ↦ chainBoundary (pathSets Λ A n) f = chargeChain n α with hS
  have hrec : ∀ f ∈ S, dualChain A n (Φ f).1 (Φ f).2.1 (Φ f).2.2 = f := fun f hf ↦
    (eq_dualChain (mem_filter.1 hf).2).2.symm
  have h1 : ∑ f ∈ S, ∏ x, chainWeight (t x) (f x) = ∑ q ∈ S.image Φ,
      ∏ x, chainWeight (t x) (dualChain A n q.1 q.2.1 q.2.2 x) := by
    rw [sum_image fun f hf f' hf' h ↦ by rw [← hrec f hf, ← hrec f' hf', h]]
    exact sum_congr rfl fun f hf ↦ by rw [hrec f hf]
  have h2 : S.image Φ ⊆ (univ.filter fun h ↦ linkBoundary Λ h = α) ×ˢ
      ((univ : Finset (P → ZMod 2)) ×ˢ univ) := fun q hq ↦ by
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hq
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (eq_dualChain (mem_filter.1 hf).2).1⟩,
      mem_univ _⟩
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg h2 fun q _ _ ↦
    prod_nonneg fun x _ ↦ chainWeight_nonneg (ht x) _).trans_eq ?_
  rw [sum_product]
  exact sum_congr rfl fun h _ ↦ by rw [sum_product]

end GroupElement

end LGT

end
