/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Prepotential.FluxBound

/-!
# Hopping from the state without flux in the prepotential formulation

Let `H_p = Σ_e (ψ† p(N_L) W_L W_R p(N_R) ψ + h.c.)` be the hopping Hamiltonian with weights `p` on
an arbitrary finite lattice (`LGT.PrepotentialLattice.hopping`), and let the initial state have no
flux and every vertex empty or doubly occupied. The states `H_p^k |0⟩` are gauge invariant, so the
triangle inequality of `LGTLean/Models/SU2Prepotential/FluxBound.lean` applies to them. If
`p(0) p(1) = z q(0) q(1)`, then `H_p^k |0⟩ = z^k H_q^k |0⟩`

* for all `k ≤ 3`, on every lattice without loops and parallel links;
* for all `k`, if every link ends at a vertex without other links.

The component of `H_p^k |0⟩` with the largest flux that `k` hops can create, in the state of highest
weight, is given by a recursion in which `p` enters only through scalar factors; it decides
whether the two hoppings differ in a higher order.

## Main definitions

* `LGT.PrepotentialLattice.IsGaugeInvariant` — invariance under `SU(2)` at every vertex.
* `LGT.PrepotentialLattice.IsSea` — every vertex is empty or doubly occupied.
* `LGT.PrepotentialLattice.top`, `LGT.PrepotentialLattice.raise` — the occupation numbers of highest
  weight, and the fermion factor of a hop that raises the flux.

## Main results

* `LGT.PrepotentialLattice.IsGaugeInvariant.pow_hopping`,
  `LGT.PrepotentialLattice.isGaugeInvariant_noFluxState`.
* `LGT.PrepotentialLattice.pow_hopping_congr` — two hoppings agree up to the order to which the flux
  is at most `1/2`.
* `LGT.PrepotentialLattice.fluxLeHalf_of_le_three`, `LGT.PrepotentialLattice.fluxLeHalf_of_leaf` —
  the flux is at most `1/2` up to the third order, and to all orders if every link ends at a vertex
  without other links.
* `LGT.PrepotentialLattice.comp_top_hopping` — the recursion for the component of highest weight.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace PrepotentialLattice

open Boson FermionFock

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}

/-! ### Gauge-invariant states -/

section Invariant

variable [Fintype V] [Fintype E]

variable (Λ) in
/-- The state is annihilated by the generators of the `SU(2)` gauge transformations of every
vertex. -/
def IsGaugeInvariant (Φ : State V E) : Prop :=
  ∀ v M, M 1 1 = -M 0 0 → gauss Λ v M Φ = 0

theorem IsGaugeInvariant.isStaticCharge {Φ : State V E} (h : IsGaugeInvariant Λ Φ) (v : V) :
    IsStaticCharge Λ v 0 fun _ : Unit ↦ Φ :=
  ⟨fun _ ↦ ⟨0, by simp, by simpa using h v (SpinCover.pauli 2) (by simp [SpinCover.pauli_two])⟩,
                    fun i j hij _ ↦ by
    rw [h v _ (by fin_cases i <;> fin_cases j <;> simp at hij ⊢)]
    exact zero_mem _⟩

theorem IsGaugeInvariant.pow_hopping {Φ : State V E} (h : IsGaugeInvariant Λ Φ) (p : ℕ → ℂ)
    (k : ℕ) : IsGaugeInvariant Λ ((hopping Λ p ^ k) Φ) := fun v M hM ↦ by
  rw [← mul_apply_eq_comp, ((commute_gauss_hopping Λ v hM p).pow_right k).eq,
    mul_apply_eq_comp, h v M hM, map_zero]

end Invariant

/-- Every vertex is doubly occupied, if it lies in `O`, or empty. -/
def IsSea (O : Set V) (F : FermionFock.Fock (V × Fin 2)) : Prop :=
  ∀ v i, (v ∈ O → cdag (v, i) F = 0) ∧ (v ∉ O → c (v, i) F = 0)

/-- **Every set of vertices has a nonzero state in which exactly these are doubly occupied.** -/
theorem exists_isSea [Finite V] (O : Set V) :
    ∃ F : FermionFock.Fock (V × Fin 2), F ≠ 0 ∧ IsSea O F := by
  classical
  have := Fintype.ofFinite V
  let _ : LinearOrder (V × Fin 2) := LinearOrder.lift' (Finite.equivFin _) (Equiv.injective _)
  let S : Finset (V × Fin 2) := Finset.univ.filter fun a ↦ a.1 ∈ O
  refine ⟨basis _ S, (basis _).ne_zero S, fun v i ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩⟩
  · convert cdag_basis_of_mem (t := S) (a := (v, i)) (by simpa [S] using hv)
  · convert c_basis_of_notMem (t := S) (a := (v, i)) (by simpa [S] using hv)

omit [DecidableEq E] in
theorem oneBody_siteMat_isSea [Fintype V] {O : Set V} {F : FermionFock.Fock (V × Fin 2)}
    (hF : IsSea O F) (v : V) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M 1 1 = -M 0 0) :
    oneBody (siteMat v M) F = 0 := by
  rw [oneBody_siteMat]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  by_cases hv : v ∈ O
  · have h (i j : Fin 2) : cdag (v, i) (c (v, j) F) = (if i = j then (1 : ℂ) else 0) • F := by
      have h1 := LinearMap.congr_fun (c_cdag (v, j) (v, i)) F
      rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, (hF v i).1 hv, map_zero,
        zero_add] at h1
      rw [h1]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    simp [h, Fin.sum_univ_two, hM]
  · simp [(hF v _).2 hv]

/-- The state without flux in which every vertex is empty or doubly occupied is gauge invariant. -/
theorem isGaugeInvariant_noFluxState [Fintype V] [Fintype E] {O : Set V}
    {F : FermionFock.Fock (V × Fin 2)} (hF : IsSea O F) :
    IsGaugeInvariant Λ (noFluxState E F) := fun v M hM ↦ by
  refine ext_comp fun n ↦ ?_
  rw [comp_gauss, map_zero]
  have h : oneBody (siteMat v M) (comp V n (noFluxState E F)) = 0 := by
    by_cases hn : n = 0
    · rw [hn, comp_noFluxState_zero, oneBody_siteMat_isSea hF v hM]
    · rw [comp_noFluxState_of_ne F hn, map_zero]
  rw [h, zero_add]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs
  · rw [comp_bilin]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hn : n (x.1, x.2, i) = 0
    · simp [hn]
    · rw [comp_noFluxState_of_ne, smul_zero, smul_zero]
      intro h0
      have := congrFun h0 (x.1, x.2, j)
      simp at this
  · rfl

/-! ### Two hoppings agree as long as the flux is at most `1/2` -/

variable [Fintype E]

/-- **Two hoppings with `p(0) p(1) = z q(0) q(1)` agree up to a factor to every order to which the
flux is at most `1/2`.** -/
theorem pow_hopping_congr {F : FermionFock.Fock (V × Fin 2)} {m : ℕ} {p q : ℕ → ℂ} {z : ℂ}
    (hpq : p 0 * p 1 = z * (q 0 * q 1))
    (hp : ∀ k ≤ m, FluxLeHalf ((hopping Λ p ^ k) (noFluxState E F)))
    (hq : ∀ k ≤ m, FluxLeHalf ((hopping Λ q ^ k) (noFluxState E F))) :
    ∀ k ≤ m, (hopping Λ p ^ k) (noFluxState E F) = z ^ k • (hopping Λ q ^ k) (noFluxState E F) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    refine ext_comp fun n ↦ ?_
    by_cases hn : ∀ f s, endNumber f s n < 2
    · rw [pow_succ' (hopping Λ p), mul_apply_eq_comp, ih (Nat.le_of_succ_le hk), map_smul,
        map_smul, hopping_congr Λ (comp_pow_eq_zero Λ F q k) (hq k (Nat.le_of_succ_le hk)) hpq hn,
        map_smul, pow_succ' (hopping Λ q), mul_apply_eq_comp, smul_smul, pow_succ]
    · push Not at hn
      obtain ⟨f, s, hfs⟩ := hn
      rw [hp _ hk n f s hfs, map_smul, hq _ hk n f s hfs, smul_zero]

variable [Finite V]

/-- If every link ends at a vertex without other links, the flux is at most `1/2` to all
orders. -/
theorem fluxLeHalf_of_leaf (hΛ : ∀ f, ∃ s, otherEnds Λ (f, s) = ∅) {O : Set V}
    {F : FermionFock.Fock (V × Fin 2)} (hF : IsSea O F) (p : ℕ → ℂ) (k : ℕ) :
    FluxLeHalf ((hopping Λ p ^ k) (noFluxState E F)) := by
  have := Fintype.ofFinite V
  intro n f s hn
  by_contra hc
  have h1 : IsReachable k n := by
    by_contra h
    exact hc (comp_pow_eq_zero Λ F p k n h)
  have h2 := endNumber_le_rank (K := 0) (r := fun _ ↦ 1)
    (((isGaugeInvariant_noFluxState (Λ := Λ) hF).pow_hopping p k).isStaticCharge)
    (fun f ↦ (hΛ f).imp fun s hs ↦ by simp [hs]) (a := ()) hc h1.1 f s
  omega

/-- **Up to the third order the flux is at most `1/2`**, on every lattice without loops and parallel
links. -/
theorem fluxLeHalf_of_le_three (hloop : ∀ f, Λ.src f ≠ Λ.dst f)
    (hpar : ∀ f g, s(Λ.src f, Λ.dst f) = s(Λ.src g, Λ.dst g) → f = g) {O : Set V}
    {F : FermionFock.Fock (V × Fin 2)} (hF : IsSea O F) (p : ℕ → ℂ) {k : ℕ} (hk : k ≤ 3) :
    FluxLeHalf ((hopping Λ p ^ k) (noFluxState E F)) := by
  have := Fintype.ofFinite V
  intro n f s hn
  by_contra hc
  obtain ⟨hLR, hsum⟩ : IsReachable k n := by
    by_contra h
    exact hc (comp_pow_eq_zero Λ F p k n h)
  have hs (f : E) (s t : Bool) : endNumber f s n = endNumber f t n := by
    cases s <;> cases t <;> simp [hLR f]
  have h1 (t : Bool) : ∃ y ∈ otherEnds Λ (f, t), 1 ≤ endNumber y.1 false n := by
    by_contra! h
    have h2 := endNumber_le (x := (f, t))
      (((isGaugeInvariant_noFluxState (Λ := Λ) hF).pow_hopping p k).isStaticCharge _) (a := ()) hc
    rw [Finset.sum_eq_zero fun y hy ↦ by rw [hs _ _ false]; exact Nat.lt_one_iff.mp (h y hy),
      hs f _ s] at h2
    omega
  obtain ⟨y, hy, hy1⟩ := h1 false
  obtain ⟨z, hz, hz1⟩ := h1 true
  simp only [otherEnds, Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
  have hne (t : Bool) (y : E × Bool) (h : y ≠ (f, t) ∧ Lattice.endVertex Λ y = Lattice.endVertex Λ
      (f, t)) :
      y.1 ≠ f := by
    rintro rfl
    obtain ⟨g, u⟩ := y
    obtain ⟨h1, h2⟩ := h
    cases u <;> cases t
    · exact h1 rfl
    · exact hloop g h2
    · exact hloop g h2.symm
    · exact h1 rfl
  have hyf := hne _ _ hy
  have hzf := hne _ _ hz
  have hyz : y.1 ≠ z.1 := by
    intro h
    refine hyf (hpar _ _ ?_)
    obtain ⟨g, u⟩ := y
    obtain ⟨g', u'⟩ := z
    obtain rfl : g = g' := h
    have h3 : Lattice.endVertex Λ (g, u) = Λ.src f := hy.2
    have h4 : Lattice.endVertex Λ (g, u') = Λ.dst f := hz.2
    cases u <;> cases u'
    · exact absurd (h3.symm.trans h4) (hloop f)
    · rw [← h3, ← h4]
      rfl
    · rw [← h3, ← h4, Sym2.eq_swap]
      rfl
    · exact absurd (h3.symm.trans h4) (hloop f)
  have h5 := (Finset.sum_le_sum_of_subset (f := fun g ↦ endNumber g false n)
    (Finset.subset_univ {f, y.1, z.1})).trans (hsum.trans hk)
  rw [Finset.sum_insert (by simp [hyf.symm, hzf.symm]), Finset.sum_pair hyz] at h5
  have h6 := hs f s false
  omega

/-! ### The component of highest weight -/

/-- The occupation numbers of highest weight with `m f` units of flux on the link `f`. -/
def top (m : E → ℕ) : Mode E → ℕ :=
  fun x ↦ if x.2.2 = 0 then m x.1 else 0

variable (Λ) in
/-- The fermion factor of a hop that raises the flux of a link in the state of highest weight. -/
def raise (f : E) : Module.End ℂ (FermionFock.Fock (V × Fin 2)) :=
  cdag (Λ.src f, 0) * c (Λ.dst f, 0) + cdag (Λ.dst f, 1) * c (Λ.src f, 1)

omit [Finite V] in
/-- **The recursion for the component of highest weight.** Of the hops that reach `k + 1` units of
flux from at most `k`, each raises the flux of one link; the weights enter only through
`p(m) m p(m - 1)`. -/
theorem comp_top_hopping {k : ℕ} {Φ : State V E} (h : ∀ n, ¬ IsReachable k n → comp V n Φ = 0)
    (p : ℕ → ℂ) {m : E → ℕ} (hm : ∑ f, m f = k + 1) :
    comp V (top m) (hopping Λ p Φ) = ∑ f, (p (m f) * m f * p (m f - 1)) •
      raise Λ f (comp V (top (m - Pi.single f 1)) Φ) := by
  have hend (g : E) (s : Bool) : endNumber g s (top m) = m g := by simp [endNumber, top]
  rw [hopping, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have ht0 (s : Bool) : top m (f, s, 0) = m f := by simp [top]
  have ht1 (s : Bool) : top m (f, s, 1) = 0 := by simp [top]
  have hup (Y : Module.End ℂ (FermionFock.Fock (V × Fin 2))) (i j : Fin 2) :
      comp V (top m + e (f, false, i) + e (f, true, j)) (fer V E Y Φ) = 0 := by
    have h1 : ¬ IsReachable k (top m + e (f, false, i) + e (f, true, j)) := fun ⟨_, h2⟩ ↦ by
      simp only [endNumber_add, hend, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, hm] at h2
      omega
    rw [comp_fer, h _ h1, map_zero]
  by_cases hf : m f = 0
  · rw [comp_hop]
    simp only [comp_link, comp_linkDag, hup, smul_zero, add_zero, zero_add]
    simp [top, hf]
  have hdown : top m - e (f, false, 0) - e (f, true, 0) = top (m - Pi.single f 1) := by
    funext x
    obtain ⟨g, s, i⟩ := x
    simp only [top, Pi.sub_apply, e, Pi.single_apply, Prod.mk.injEq]
    by_cases hg : g = f
    · subst hg
      cases s <;> fin_cases i <;> simp
    · simp [hg]
  have hend' (s : Bool) : endNumber f s (top (m - Pi.single f 1)) = m f - 1 := by
    simp [endNumber, top]
  rw [comp_hop]
  simp only [comp_link, comp_linkDag, hup, smul_zero, add_zero, zero_add, Fin.sum_univ_two, hend]
  simp only [ht0, ht1, Fin.isValue, one_ne_zero, zero_ne_one, ite_false, Boson.sq_zero, zero_mul,
    mul_zero, zero_smul, map_zero, add_zero, zero_add, ite_true, sub_self, sub_zero, hdown,
    hend', comp_fer, map_smul, Boson.sq_mul_sq, raise, LinearMap.add_apply, mul_apply_eq_comp]
  module

end PrepotentialLattice

end LGT

end
