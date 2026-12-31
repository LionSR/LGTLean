/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Prepotential.Defs
import QICLean.Algebra.SpinCover.Basic

/-!
# The flux of a gauge-invariant state of the prepotential formulation

In the prepotential formulation of `SU(2)` lattice gauge theory
(`LGTLean/Models/SU2Prepotential/Defs.lean`) the flux of a link is `2j = N_L = N_R`, the number of
bosons at either end. The Gauss law at a vertex couples the spins `j` of the links there with the
spin of the matter, at most `1/2`, and the static charge to a singlet. This gives a triangle
inequality: `2j` is at most `1 + K` plus the sum of `2j'` over the other ends of links there,
for a static charge of spin at most `K / 2`. It bounds the flux by the distance to a free end of a
tree, and not by `1/2`.

As long as the flux is at most `1/2`, a hopping term `p(N_L) W_L W_R p(N_R)` depends on the function
`p` only through `p(0) p(1)`; so the functions `p = 1` and `p(N) = 1/√(N+1)` give then the same
Hamiltonian up to a factor.

The lattice is an arbitrary finite one, with loops and parallel links allowed.

## Main definitions

* `LGT.PrepotentialLattice.IsReachable` — equal occupations of the two ends of each link and at
  most `k` units of flux.
* `LGT.PrepotentialLattice.FluxLeHalf` — the flux of every link is at most `1/2`.
* `LGT.PrepotentialLattice.IsStaticCharge` — the components of a static charge at a vertex.

## Main results

* `LGT.PrepotentialLattice.comp_pow_eq_zero` — `k` hops create at most `k` units of flux.
* `LGT.PrepotentialLattice.hopping_congr` — as long as the flux is at most `1/2` the hopping
  depends only on `p(0) p(1)`.
* `LGT.PrepotentialLattice.endNumber_le` — **the triangle inequality at a vertex**.
* `LGT.PrepotentialLattice.endNumber_le_of_singlet` — without the matter where it has no colour.
* `LGT.PrepotentialLattice.endNumber_le_rank` — the flux on a tree.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace PrepotentialLattice

open Boson FermionFock

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-! ### Components of the hopping terms -/

omit [DecidableEq V] in
/-- The component of `p(N_L) W_{ij} p(N_R) Φ`: one term raises, one lowers the flux. -/
theorem comp_link (n : Mode E → ℕ) (p : ℕ → ℂ) (f : E) (i j : Fin 2) (Φ : State V E) :
    comp V n (bos V E (link p f i j) Φ) =
      (p (endNumber f false n) * (Boson.sq (n (f, false, i)) * Boson.sq (n (f, true, j))) *
          p (endNumber f true (n - e (f, false, i) - e (f, true, j)))) •
        comp V (n - e (f, false, i) - e (f, true, j)) Φ +
      ((if i = j then 1 else -1) * (p (endNumber f false n) *
          (Boson.sq (n (f, false, 1 - i) + 1) * Boson.sq (n (f, true, 1 - j) + 1)) *
          p (endNumber f true (n + e (f, false, 1 - i) + e (f, true, 1 - j))))) •
        comp V (n + e (f, false, 1 - i) + e (f, true, 1 - j)) Φ := by
  rw [link_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  simp only [map_mul, mul_apply_eq_comp, weight, comp_bos_diagEnd, comp_bos_cr, comp_bos_an]
  rw [sub_e_apply_of_ne (by simp), add_e_apply_of_ne (by simp)]
  module

omit [DecidableEq V] in
/-- The component of the adjoint link operator: one term lowers, one raises the flux. -/
theorem comp_linkDag (n : Mode E → ℕ) (p : ℕ → ℂ) (f : E) (i j : Fin 2) (Φ : State V E) :
    comp V n (bos V E (linkDag p f i j) Φ) =
      (p (endNumber f true n) * (Boson.sq (n (f, false, j) + 1) * Boson.sq (n (f, true, i) + 1)) *
          p (endNumber f false (n + e (f, false, j) + e (f, true, i)))) •
        comp V (n + e (f, false, j) + e (f, true, i)) Φ +
      ((if i = j then 1 else -1) * (p (endNumber f true n) *
          (Boson.sq (n (f, false, 1 - j)) * Boson.sq (n (f, true, 1 - i))) *
          p (endNumber f false (n - e (f, false, 1 - j) - e (f, true, 1 - i))))) •
        comp V (n - e (f, false, 1 - j) - e (f, true, 1 - i)) Φ := by
  rw [linkDag_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul]
  simp only [map_mul, mul_apply_eq_comp, weight, comp_bos_diagEnd, comp_bos_cr, comp_bos_an]
  rw [sub_e_apply_of_ne (by simp), add_e_apply_of_ne (by simp),
    add_right_comm n (e (f, true, i)),
    show n - e (f, true, 1 - i) - e (f, false, 1 - j) = n - e (f, false, 1 - j) - e (f, true, 1 - i)
      from funext fun _ ↦ Nat.sub_right_comm _ _ _]
  module

/-- The component of a hopping term. -/
theorem comp_hop (n : Mode E → ℕ) (p : ℕ → ℂ) (f : E) (Φ : State V E) :
    comp V n (hop Λ p f Φ) = ∑ i, ∑ j,
      (cdag (Λ.src f, i) (comp V n (bos V E (link p f i j) (fer V E (c (Λ.dst f, j)) Φ))) +
        cdag (Λ.dst f, i) (comp V n (bos V E (linkDag p f i j) (fer V E (c (Λ.src f, j)) Φ)))) := by
  simp only [hop, LinearMap.sum_apply, LinearMap.add_apply, mul_apply_eq_comp, map_sum, map_add,
    comp_fer]

/-! ### The occupation numbers reached after `k` hops -/

omit [DecidableEq V] in
theorem endNumber_sub (n : Mode E → ℕ) (f g : E) (s : Bool) (i j : Fin 2)
    (hi : n (f, false, i) ≠ 0) (hj : n (f, true, j) ≠ 0) :
    endNumber g s n = endNumber g s (n - e (f, false, i) - e (f, true, j)) +
      if g = f then 1 else 0 := by
  simp only [endNumber, Pi.sub_apply, e, Pi.single_apply, Prod.mk.injEq]
  by_cases h : g = f
  · subst h
    cases s <;> fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> omega
  · simp [h]

omit [DecidableEq V] in
theorem endNumber_add (n : Mode E → ℕ) (f g : E) (s : Bool) (i j : Fin 2) :
    endNumber g s (n + e (f, false, i) + e (f, true, j)) = endNumber g s n +
      if g = f then 1 else 0 := by
  simp only [endNumber, Pi.add_apply, e, Pi.single_apply, Prod.mk.injEq]
  by_cases h : g = f
  · subst h
    cases s <;> fin_cases i <;> fin_cases j <;> simp <;> omega
  · simp [h]

/-- The occupation numbers with equal numbers of bosons at the two ends of every link and at most
`k` units of flux. -/
def IsReachable [Fintype E] (k : ℕ) (n : Mode E → ℕ) : Prop :=
  (∀ f, endNumber f false n = endNumber f true n) ∧ ∑ f, endNumber f false n ≤ k

variable [Fintype E]

omit [DecidableEq V] in
/-- A hop reaches at most one further unit of flux. -/
theorem comp_bos_link_eq_zero {k : ℕ} {Φ : State V E}
    (h : ∀ n, ¬ IsReachable k n → comp V n Φ = 0) {n : Mode E → ℕ} (hn : ¬ IsReachable (k + 1) n)
    (p : ℕ → ℂ) (f : E) (i j : Fin 2) :
    comp V n (bos V E (link p f i j) Φ) = 0 ∧ comp V n (bos V E (linkDag p f i j) Φ) = 0 := by
  have hup (i j : Fin 2) : comp V (n + e (f, false, i) + e (f, true, j)) Φ = 0 := by
    refine h _ fun ⟨h1, h2⟩ ↦ hn ⟨fun g ↦ ?_, ?_⟩
    · have := h1 g
      rw [endNumber_add, endNumber_add] at this
      exact Nat.add_right_cancel this
    · refine le_trans (Finset.sum_le_sum fun g _ ↦ ?_) (h2.trans (Nat.le_succ k))
      rw [endNumber_add]
      exact Nat.le_add_right _ _
  have hdown (i j : Fin 2) : (Boson.sq (n (f, false, i)) * Boson.sq (n (f, true, j)) = 0) ∨
      comp V (n - e (f, false, i) - e (f, true, j)) Φ = 0 := by
    by_cases hi : n (f, false, i) = 0
    · simp [hi]
    by_cases hj : n (f, true, j) = 0
    · simp [hj]
    refine Or.inr (h _ fun ⟨h1, h2⟩ ↦ hn ⟨fun g ↦ ?_, ?_⟩)
    · rw [endNumber_sub n f g false i j hi hj, endNumber_sub n f g true i j hi hj, h1]
    · rw [Finset.sum_congr rfl fun g _ ↦ endNumber_sub n f g false i j hi hj,
        Finset.sum_add_distrib]
      simpa using h2
  rw [comp_link, comp_linkDag, hup, hup]
  constructor
  · rcases hdown i j with h | h <;> simp [h]
  · rcases hdown (1 - j) (1 - i) with h | h <;> simp [h]

theorem comp_hopping_eq_zero {k : ℕ} {Φ : State V E}
    (h : ∀ n, ¬ IsReachable k n → comp V n Φ = 0) (p : ℕ → ℂ) {n : Mode E → ℕ}
    (hn : ¬ IsReachable (k + 1) n) : comp V n (hopping Λ p Φ) = 0 := by
  rw [hopping, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  rw [comp_hop]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [(comp_bos_link_eq_zero (fun m hm ↦ by rw [comp_fer, h m hm, map_zero]) hn p f i j).1,
    (comp_bos_link_eq_zero (fun m hm ↦ by rw [comp_fer, h m hm, map_zero]) hn p f i j).2,
    map_zero, map_zero, add_zero]

variable (E) in
/-- The state without bosons, that is without flux, times a state of the fermions. -/
def noFluxState (F : FermionFock.Fock (V × Fin 2)) : State V E :=
  Finsupp.single 0 1 ⊗ₜ F

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem comp_noFluxState_zero (F : FermionFock.Fock (V × Fin 2)) :
    comp V 0 (noFluxState E F) = F := by
  simp [noFluxState]

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem comp_noFluxState_of_ne (F : FermionFock.Fock (V × Fin 2)) {n : Mode E → ℕ} (hn : n ≠ 0) :
    comp V n (noFluxState E F) = 0 := by
  simp [noFluxState, Finsupp.single_eq_of_ne hn]

theorem comp_pow_eq_zero (F : FermionFock.Fock (V × Fin 2)) (p : ℕ → ℂ) (k : ℕ) :
    ∀ n, ¬ IsReachable k n → comp V n ((hopping Λ p ^ k) (noFluxState E F)) = 0 := by
  induction k with
  | zero =>
    intro n hn
    rw [pow_zero, one_apply_eq_self, comp_noFluxState_of_ne]
    rintro rfl
    exact hn ⟨fun f ↦ rfl, by simp [endNumber]⟩
  | succ k ih =>
    intro n hn
    rw [pow_succ', mul_apply_eq_comp]
    exact comp_hopping_eq_zero Λ ih p hn

/-! ### Two weights agree as long as the flux stays at most `1/2` -/

/-- Every link carries at most the flux `j = 1/2` in the state `Φ`. -/
def FluxLeHalf (Φ : State V E) : Prop :=
  ∀ n f s, 2 ≤ endNumber f s n → comp V n Φ = 0

omit [DecidableEq V] in
theorem comp_bos_link_congr {k : ℕ} {Φ : State V E}
    (h : ∀ n, ¬ IsReachable k n → comp V n Φ = 0) (hΦ : FluxLeHalf Φ) {p q : ℕ → ℂ} {z : ℂ}
    (hpq : p 0 * p 1 = z * (q 0 * q 1)) {n : Mode E → ℕ} (hn : ∀ f s, endNumber f s n < 2)
    (f : E) (i j : Fin 2) :
    comp V n (bos V E (link p f i j) Φ) = z • comp V n (bos V E (link q f i j) Φ) ∧
      comp V n (bos V E (linkDag p f i j) Φ) =
        z • comp V n (bos V E (linkDag q f i j) Φ) := by
  have hup (s : Bool) (i j : Fin 2) :
      comp V (n + e (f, false, i) + e (f, true, j)) Φ = 0 ∨
      ∀ p : ℕ → ℂ, p (endNumber f s n) *
        p (endNumber f (!s) (n + e (f, false, i) + e (f, true, j))) = p 0 * p 1 := by
    by_cases h0 : comp V (n + e (f, false, i) + e (f, true, j)) Φ = 0
    · exact Or.inl h0
    refine Or.inr fun p ↦ ?_
    have h1 : IsReachable k (n + e (f, false, i) + e (f, true, j)) := by
      by_contra hc
      exact h0 (h _ hc)
    have h2 := h1.1 f
    have h3 (s : Bool) : ¬ 2 ≤ endNumber f s (n + e (f, false, i) + e (f, true, j)) :=
      fun hc ↦ h0 (hΦ _ f s hc)
    have h4 := h3 false
    have h5 := h3 true
    simp only [endNumber_add, ↓reduceIte] at h2 h4 h5 ⊢
    have h6 : ∀ s, endNumber f s n = 0 := by rintro (_ | _) <;> omega
    rw [h6, h6]
  have hdown (s : Bool) (i j : Fin 2) :
      (Boson.sq (n (f, false, i)) * Boson.sq (n (f, true, j)) = 0) ∨
      ∀ p : ℕ → ℂ, p (endNumber f s n) *
        p (endNumber f (!s) (n - e (f, false, i) - e (f, true, j))) = p 0 * p 1 := by
    by_cases hi : n (f, false, i) = 0
    · simp [hi]
    by_cases hj : n (f, true, j) = 0
    · simp [hj]
    refine Or.inr fun p ↦ ?_
    have h1 (s : Bool) := endNumber_sub n f f s i j hi hj
    simp only [↓reduceIte] at h1
    have h2 (s : Bool) := hn f s
    have h3 : ∀ s, endNumber f s (n - e (f, false, i) - e (f, true, j)) = 0 := fun s ↦ by
      have := h1 s
      have := h2 s
      omega
    rw [h1 s, h3, h3, mul_comm]
  rw [comp_link, comp_link, comp_linkDag, comp_linkDag]
  constructor
  · rw [smul_add, smul_smul, smul_smul]
    congr 1
    · rcases hdown false i j with h | h
      · simp [h]
      · simp only [Bool.not_false] at h
        congr 1
        linear_combination (Boson.sq (n (f, false, i)) * Boson.sq (n (f, true, j))) *
          (h p + hpq - z * h q)
    · rcases hup false (1 - i) (1 - j) with h | h
      · simp [h]
      · simp only [Bool.not_false] at h
        congr 1
        linear_combination ((if i = j then 1 else -1) * (Boson.sq (n (f, false, 1 - i) + 1) *
          Boson.sq (n (f, true, 1 - j) + 1))) * (h p + hpq - z * h q)
  · rw [smul_add, smul_smul, smul_smul]
    congr 1
    · rcases hup true j i with h | h
      · simp [h]
      · simp only [Bool.not_true] at h
        congr 1
        linear_combination (Boson.sq (n (f, false, j) + 1) *
          Boson.sq (n (f, true, i) + 1)) * (h p + hpq - z * h q)
    · rcases hdown true (1 - j) (1 - i) with h | h
      · simp [h]
      · simp only [Bool.not_true] at h
        congr 1
        linear_combination ((if i = j then 1 else -1) * (Boson.sq (n (f, false, 1 - j)) *
          Boson.sq (n (f, true, 1 - i)))) * (h p + hpq - z * h q)

/-- **As long as the flux stays at most `1/2` the hopping depends only on `p(0) p(1)`.** -/
theorem hopping_congr {k : ℕ} {Φ : State V E}
    (h : ∀ n, ¬ IsReachable k n → comp V n Φ = 0) (hΦ : FluxLeHalf Φ) {p q : ℕ → ℂ} {z : ℂ}
    (hpq : p 0 * p 1 = z * (q 0 * q 1)) {n : Mode E → ℕ} (hn : ∀ f s, endNumber f s n < 2) :
    comp V n (hopping Λ p Φ) = z • comp V n (hopping Λ q Φ) := by
  simp only [hopping, LinearMap.sum_apply, map_sum, comp_hop, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  have hc (a : V × Fin 2) := comp_bos_link_congr (k := k) (Φ := fer V E (c a) Φ)
    (fun m hm ↦ by rw [comp_fer, h m hm, map_zero])
    (fun m f s hm ↦ by rw [comp_fer, hΦ m f s hm, map_zero]) hpq hn f i j
  rw [(hc _).1, (hc _).2, map_smul, map_smul, smul_add]

/-! ### The triangle inequality at a vertex -/

/-- The matrix by which the bosons at an end of a link transform: `M` at the right end and `-Mᵀ`
at the left end. -/
def endMatrix (s : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if s then M else -Mᵀ

theorem gaussBos_eq (v : V) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    gaussBos Λ v M = ∑ x : E × Bool, if Lattice.endVertex Λ x = v then
      bilin (fun i ↦ (x.1, x.2, i)) (endMatrix x.2 M) else 0 := by
  rw [gaussBos, Fintype.sum_prod_type]
  simp [Lattice.endVertex, endMatrix]

omit [DecidableEq V] [Fintype E] in
theorem comp_bilin (x : Fin 2 → Mode E) (N : Matrix (Fin 2) (Fin 2) ℂ) (n : Mode E → ℕ)
    (Φ : State V E) : comp V n (bos V E (bilin x N) Φ) =
      ∑ i, ∑ j, N i j • (Boson.sq (n (x i)) * Boson.sq ((n - e (x i)) (x j) + 1)) •
        comp V (n - e (x i) + e (x j)) Φ := by
  simp only [bilin, map_sum, map_smul, map_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, comp_bos_cr, comp_bos_an, smul_smul]

variable [Fintype V]

theorem comp_gauss (v : V) (M : Matrix (Fin 2) (Fin 2) ℂ) (n : Mode E → ℕ) (Φ : State V E) :
    comp V n (gauss Λ v M Φ) = oneBody (siteMat v M) (comp V n Φ) +
      ∑ x : E × Bool, if Lattice.endVertex Λ x = v then
        comp V n (bos V E (bilin (fun i ↦ (x.1, x.2, i)) (endMatrix x.2 M)) Φ) else 0 := by
  rw [gauss, LinearMap.add_apply, map_add, comp_fer, gaussBos_eq, map_sum, LinearMap.sum_apply,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

omit [Fintype E] in
theorem oneBody_siteMat (v : V) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    oneBody (siteMat v M) = ∑ i, ∑ j, M i j • (cdag (v, i) * c (v, j)) := by
  rw [oneBody_apply, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · simp [siteMat]
    · intro w _ hw
      simp [siteMat, hw]
    · simp
  · intro w _ hw
    simp [siteMat, hw]
  · simp

omit [Fintype E] in
theorem oneBody_sigmaZ (v : V) (F : FermionFock.Fock (V × Fin 2)) :
    oneBody (siteMat v (SpinCover.pauli 2)) F = number (v, 0) F - number (v, 1) F := by
  simp [oneBody_siteMat, SpinCover.pauli_two, number, Fin.sum_univ_two, sub_eq_add_neg]

omit [Fintype E] in
/-- The third component of the colour of a site has the eigenvalues `0, 1, -1`. -/
theorem eq_zero_of_oneBody_sigmaZ {v : V} {F : FermionFock.Fock (V × Fin 2)} {t : ℤ}
    (ht : 1 < |t|) (h : oneBody (siteMat v (SpinCover.pauli 2)) F = (t : ℂ) • F) : F = 0 := by
  have h00 (x : FermionFock.Fock (V × Fin 2)) (i : Fin 2) :
      number (v, i) (number (v, i) x) = number (v, i) x :=
    LinearMap.congr_fun (number_mul_self (v, i)) x
  have h10 (x : FermionFock.Fock (V × Fin 2)) :
      number (v, 1) (number (v, 0) x) = number (v, 0) (number (v, 1) x) := by
    have hc : Commute (number (v, (1 : Fin 2))) (number (v, 0)) :=
      (commute_number_cdag (by simp)).mul_right (commute_number_c (by simp))
    exact LinearMap.congr_fun hc.eq x
  have h3 : oneBody (siteMat v (SpinCover.pauli 2)) (oneBody (siteMat v (SpinCover.pauli 2))
      (oneBody (siteMat v (SpinCover.pauli 2)) F)) = oneBody (siteMat v (SpinCover.pauli 2)) F := by
    simp only [oneBody_sigmaZ, map_sub, h00, h10]
    abel
  rw [h, map_smul, h, map_smul, map_smul, h, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at h3
  refine (smul_eq_zero.mp h3).resolve_left ?_
  have h4 : (t : ℂ) * t * t - t = ((t * (t * t) - t : ℤ) : ℂ) := by push_cast; ring
  rw [h4, Int.cast_eq_zero]
  intro h5
  have h6 : t * (t * t - 1) = 0 := by linear_combination h5
  have h7 : 1 < t * t := by nlinarith [abs_mul_abs_self t]
  rcases mul_eq_zero.mp h6 with h8 | h8
  · simp [h8] at ht
  · omega

omit [DecidableEq V] [Fintype E] [Fintype V] in
/-- The third component of the bosons at an end of a link. -/
theorem comp_bos_sigmaZ (n : Mode E → ℕ) (y : E × Bool) (Φ : State V E) :
    comp V n (bos V E (bilin (fun i ↦ (y.1, y.2, i)) (endMatrix y.2 (SpinCover.pauli 2))) Φ) =
      (((if y.2 then 1 else -1 : ℤ) * ((n (y.1, y.2, 0) : ℤ) - n (y.1, y.2, 1)) : ℤ) : ℂ) •
        comp V n Φ := by
  have h3 (i : Fin 2) : (Boson.sq (n (y.1, y.2, i)) *
      Boson.sq ((n - e (y.1, y.2, i)) (y.1, y.2, i) + 1)) •
      comp V (n - e (y.1, y.2, i) + e (y.1, y.2, i)) Φ = (n (y.1, y.2, i) : ℂ) • comp V n Φ := by
    by_cases h : n (y.1, y.2, i) = 0
    · simp [h]
    · rw [sub_e_add_e h, show (n - e (y.1, y.2, i)) (y.1, y.2, i) + 1 = n (y.1, y.2, i) by
        simp only [Pi.sub_apply, e_self]; omega, Boson.sq_mul_sq]
  rw [comp_bilin]
  simp only [Fin.sum_univ_two, h3]
  cases y.2 <;> simp [endMatrix, SpinCover.pauli_two] <;> module

/-- The ends of links at the vertex of the end `x`, without `x` itself. -/
def otherEnds (x : E × Bool) : Finset (E × Bool) :=
  Finset.univ.filter fun y ↦ y ≠ x ∧ Lattice.endVertex Λ y = Lattice.endVertex Λ x

/-- The states `Φ_a` are the components of a static charge at the vertex `v`, with `2 J ≤ K`: the
generators of the gauge transformations of `v` map them to one another, and the third component
has integer eigenvalues of absolute value at most `K`. A gauge-invariant state is the case `K = 0`
with one component. -/
def IsStaticCharge {ι : Type*} (v : V) (K : ℕ) (Φ : ι → State V E) : Prop :=
  (∀ a, ∃ w : ℤ, |w| ≤ K ∧ gauss Λ v (SpinCover.pauli 2) (Φ a) = (w : ℂ) • Φ a) ∧
    ∀ i j, i ≠ j → ∀ a, gauss Λ v (Matrix.single i j 1) (Φ a) ∈ Submodule.span ℂ (Set.range Φ)

variable {Λ}

/-- The core of the triangle inequality, with `z = 0` when the matter of the vertex has no colour
and `z = 1` in general. -/
theorem comp_eq_zero_of_lt {ι : Type*} {Φ : ι → State V E} {K z : ℕ} {x : E × Bool}
    (hΦ : IsStaticCharge Λ (Lattice.endVertex Λ x) K Φ)
    (hm : z = 0 → ∀ a n, oneBody (siteMat (Lattice.endVertex Λ x) (SpinCover.pauli 2)) (comp V n (Φ
        a)) = 0) (q :
        ℕ) :
    ∀ a n, n (x.1, x.2, 0) = q →
      z + K + ∑ y ∈ otherEnds Λ x, endNumber y.1 y.2 n < endNumber x.1 x.2 n →
        comp V n (Φ a) = 0 := by
  induction q with
  | zero =>
    intro a n h0 hn
    obtain ⟨w, hw, h1⟩ := hΦ.1 a
    have hsgn (s : Bool) : |(if s then 1 else -1 : ℤ)| = 1 := by cases s <;> rfl
    have h4 := congrArg (comp V n) h1
    rw [comp_gauss, map_smul] at h4
    simp only [comp_bos_sigmaZ] at h4
    set t : E × Bool → ℤ := fun y ↦ (if y.2 then 1 else -1 : ℤ) *
      ((n (y.1, y.2, 0) : ℤ) - n (y.1, y.2, 1)) with ht
    have h5 : (∑ y : E × Bool, if Lattice.endVertex Λ y = Lattice.endVertex Λ x then
        ((t y : ℤ) : ℂ) • comp V n (Φ a) else 0) =
          ((t x + ∑ y ∈ otherEnds Λ x, t y : ℤ) : ℂ) • comp V n (Φ a) := by
      rw [← Finset.sum_filter, ← Finset.sum_smul]
      congr 1
      have h6 : (Finset.univ.filter fun y ↦ Lattice.endVertex Λ y = Lattice.endVertex Λ x) =
          insert x (otherEnds Λ x) := by
        ext y
        by_cases hy : y = x <;> simp [otherEnds, hy]
      rw [h6, Finset.sum_insert (by simp [otherEnds])]
      push_cast
      rfl
    rw [h5] at h4
    have h7 : oneBody (siteMat (Lattice.endVertex Λ x) (SpinCover.pauli 2)) (comp V n (Φ a)) =
        ((w - (t x + ∑ y ∈ otherEnds Λ x, t y) : ℤ) : ℂ) • comp V n (Φ a) := by
      rw [eq_sub_of_add_eq h4]
      push_cast
      module
    have h8 : |∑ y ∈ otherEnds Λ x, t y| ≤ ∑ y ∈ otherEnds Λ x, (endNumber y.1 y.2 n : ℤ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      rw [ht, abs_mul, hsgn, one_mul, abs_le, endNumber]
      push_cast
      constructor <;> linarith
    have h9 : |t x| = endNumber x.1 x.2 n := by
      rw [ht, abs_mul, hsgn, one_mul, endNumber, h0]
      simp
    have h10 : (z + K + ∑ y ∈ otherEnds Λ x, (endNumber y.1 y.2 n : ℤ)) < |t x| := by
      rw [h9]
      exact_mod_cast hn
    have h11 : (z : ℤ) < |w - (t x + ∑ y ∈ otherEnds Λ x, t y)| := by
      have h12 : t x = -(w - (t x + ∑ y ∈ otherEnds Λ x, t y)) +
        (w - ∑ y ∈ otherEnds Λ x, t y) := by ring
      have h13 := abs_add_le (-(w - (t x + ∑ y ∈ otherEnds Λ x, t y)))
        (w - ∑ y ∈ otherEnds Λ x, t y)
      rw [← h12, abs_neg] at h13
      have h14 := abs_sub w (∑ y ∈ otherEnds Λ x, t y)
      linarith
    rcases Nat.eq_zero_or_pos z with rfl | hzp
    · rw [hm rfl] at h7
      refine (smul_eq_zero.mp h7.symm).resolve_left ?_
      rw [Int.cast_eq_zero]
      intro h
      simp [h] at h11
    · exact eq_zero_of_oneBody_sigmaZ (by omega) h7
  | succ q ih =>
    intro a n h0 hn
    have hne : n (x.1, x.2, 0) ≠ 0 := by omega
    set m := n - e (x.1, x.2, 0) + e (x.1, x.2, 1) with hmdef
    have hm0 : m (x.1, x.2, 0) = q := by simp [hmdef, h0]
    have hm1 : m (x.1, x.2, 1) ≠ 0 := by simp [hmdef]
    have hend (g : E) (s : Bool) : endNumber g s m = endNumber g s n :=
      endNumber_move g x.1 s x.2 1 0 n hne
    have hlt : z + K + ∑ y ∈ otherEnds Λ x, endNumber y.1 y.2 m < endNumber x.1 x.2 m := by
      simpa only [hend] using hn
    -- the ladder operator that moves one boson from the first to the second mode of `x`
    obtain ⟨i, j, u, hu, hij, hM⟩ : ∃ i j : Fin 2, ∃ u : ℂ, u ≠ 0 ∧ i ≠ j ∧
        endMatrix x.2 (Matrix.single i j 1) = u • Matrix.single 1 0 1 := by
      cases x.2
      · exact ⟨0, 1, -1, by simp, by simp, by simp [endMatrix]⟩
      · exact ⟨1, 0, 1, by simp, by simp, by simp [endMatrix]⟩
    have h1 : comp V m (gauss Λ (Lattice.endVertex Λ x) (Matrix.single i j 1) (Φ a)) = 0 := by
      have : Submodule.span ℂ (Set.range Φ) ≤ LinearMap.ker (comp V m) := by
        rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        exact ih b m hm0 hlt
      exact this (hΦ.2 i j hij a)
    rw [comp_gauss, ih a m hm0 hlt, map_zero, zero_add, Finset.sum_eq_single x] at h1
    · rw [ite_eq_left rfl, hM, comp_bilin] at h1
      have hback : m - e (x.1, x.2, 1) + e (x.1, x.2, 0) = n := by
        rw [hmdef, add_e_sub_e, sub_e_add_e hne]
      simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.single_apply, hback] at h1
      simp only [Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ite_true,
        mul_zero, zero_mul, ite_false, zero_smul, add_zero, zero_add, smul_eq_mul, mul_one,
        smul_smul] at h1
      exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero hu
        (mul_ne_zero (sq_ne_zero hm1) (sq_ne_zero (Nat.succ_ne_zero _))))
    · intro y _ hy
      split_ifs with hyv
      · rw [comp_bilin]
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hk : m (y.1, y.2, k) = 0
        · simp [hk]
        have hmode (k : Fin 2) : ((x.1, x.2, 0) : Mode E) ≠ (y.1, y.2, k) := by
          intro h
          simp only [Prod.mk.injEq] at h
          exact hy (Prod.ext h.1.symm h.2.1.symm)
        rw [ih a, smul_zero, smul_zero]
        · rw [add_e_apply_of_ne (hmode l), sub_e_apply_of_ne (hmode k), hm0]
        · simpa only [endNumber_move _ _ _ _ _ _ _ hk] using hlt
      · rfl
    · simp

/-- **The flux of a link is bounded by the matter, the static charge and the other links of a
vertex.** For the components `Φ_a` of a static charge of spin at most `K / 2` at the vertex of the
end `x` of a link, `2j ≤ 1 + K + Σ 2j'` with the sum over the other ends of links at the vertex, on
every finite lattice. -/
theorem endNumber_le {ι : Type*} {Φ : ι → State V E} {K : ℕ} {x : E × Bool}
    (hΦ : IsStaticCharge Λ (Lattice.endVertex Λ x) K Φ) {a : ι} {n : Mode E → ℕ} (hn : comp V n (Φ
        a) ≠ 0) :
    endNumber x.1 x.2 n ≤ 1 + K + ∑ y ∈ otherEnds Λ x, endNumber y.1 y.2 n := by
  by_contra! h
  exact hn (comp_eq_zero_of_lt (z := 1) hΦ (by simp) _ a n rfl h)

/-- Where the matter has no colour, that is on a vertex that is empty or doubly occupied, the flux
is bounded by the static charge and the other links alone. -/
theorem endNumber_le_of_singlet {ι : Type*} {Φ : ι → State V E} {K : ℕ} {x : E × Bool}
    (hΦ : IsStaticCharge Λ (Lattice.endVertex Λ x) K Φ)
    (hm : ∀ a n, oneBody (siteMat (Lattice.endVertex Λ x) (SpinCover.pauli 2)) (comp V n (Φ a)) = 0)
    {a : ι} {n : Mode E → ℕ} (hn : comp V n (Φ a) ≠ 0) :
    endNumber x.1 x.2 n ≤ K + ∑ y ∈ otherEnds Λ x, endNumber y.1 y.2 n := by
  by_contra! h
  exact hn (comp_eq_zero_of_lt (z := 0) hΦ (fun _ ↦ hm) _ a n rfl (by simpa using h))

/-- **The flux on a tree.** Let `r` assign to every link a number that is at least the sum of
`1 + K` for one of its two vertices and of the numbers of the other links there. Then `2j ≤ r`. On a
tree with gauge-invariant states, `r` may be the number of the vertices on one side of the link; for
a link that ends at a vertex without other links, `r = 1`. -/
theorem endNumber_le_rank {ι : Type*} {Φ : ι → State V E} {K : V → ℕ} {r : E → ℕ}
    (hΦ : ∀ v, IsStaticCharge Λ v (K v) Φ)
    (hr : ∀ f, ∃ s, 1 + K (Lattice.endVertex Λ (f, s)) + ∑ y ∈ otherEnds Λ (f, s), r y.1 ≤ r f)
    {a : ι} {n : Mode E → ℕ} (hn : comp V n (Φ a) ≠ 0)
    (hLR : ∀ f, endNumber f false n = endNumber f true n) (f : E) (s : Bool) :
    endNumber f s n ≤ r f := by
  have hs (f : E) (s t : Bool) : endNumber f s n = endNumber f t n := by
    cases s <;> cases t <;> simp [hLR f]
  induction h : r f using Nat.strong_induction_on generalizing f s with
  | _ k ih =>
    subst h
    obtain ⟨t, ht⟩ := hr f
    rw [hs f s t]
    refine (endNumber_le (x := (f, t)) (hΦ _) hn).trans (le_trans ?_ ht)
    refine Nat.add_le_add_left (Finset.sum_le_sum fun y hy ↦ ih _ ?_ _ _ rfl) _
    have := Finset.single_le_sum (f := fun y : E × Bool ↦ r y.1) (fun _ _ ↦ Nat.zero_le _) hy
    omega

end PrepotentialLattice

end LGT

end
