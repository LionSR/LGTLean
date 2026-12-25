/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredQEDStrongCoupling
import LGTLean.Models.SU2Lattice.StrongCouplingGap
import LGTLean.Reduction.ExternalCharge

/-!
# Static charges in `SU(2)` lattice gauge theory are screened by fermions at every coupling

The Hamiltonian is that of Kogut and Susskind on an arbitrary finite lattice, with two-component
fermions at the vertices,

`H = (g²/2) Σ_e j_e (j_e + 1) + Σ_p (β_p tr W_p + h.c.) + Σ_v m_v n_v +
  Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`,

with arbitrary masses `m_v` and hopping amplitudes `t_e`, at every coupling `g² ≥ 0`, `β`, and with
all spins on the links or with `2 j_e ≤ M` only. No link joins a vertex to itself.

**The charge of the centre.** The fermions hop, and the charge that `H` conserves at a vertex is

`q_v = Σ_e 2 j_e + n_v mod 2`,

the sum over the links at `v`: the element `-1` of the centre at `v` acts by `(-1)^{q_v}`. By Gauss'
law it is zero in the gauge-invariant states, and one at the vertices with a static charge of
half-integer spin (`LGT.SU2Lattice.Untruncated.mem_staticSector_of_isCovariant`). Let `E(q)` be the
least energy of the states with the charge `q`
(`LGT.SU2Lattice.Untruncated.staticSector`), which include states with static charges of integer
spin. Then

`|E(q) - E(q')| ≤ Σ_{v : q_v ≠ q'_v} (|m_v| + Σ_{e at v} |t_e|)`

(`LGT.SU2Lattice.Untruncated.abs_groundEnergy_staticSector_sub_le`), for all `q`, `q'`. For two
charges at `x` and `y` in addition to `q`

`E(q + δ_x + δ_y) ≤ E(q) + |m_x| + |m_y| + Σ_{e at x} |t_e| + Σ_{e at y} |t_e|`,

for **all** pairs `x`, `y`; on the open hypercubic lattice `(Fin L)^d` with `|m_v| ≤ μ` and
`|t_e| ≤ κ` this is `E(q) + 2 μ + 4 d κ`, for every `L` and every distance of `x` and `y`
(`LGT.SU2Lattice.Untruncated.groundEnergy_staticSector_pair_le_hypercubic`): **there is no linear
potential between static charges, at any coupling**.

**External charges.** The same is proved for the states that are gauge invariant together with two
external spins one half at `x` and `y`, that is for the quadruples `Φ_{ab}` of states with
`Θ(g) Φ_{ab} = Σ_{cd} D(g_x)_{ca} D(g_y)_{db} Φ_{cd}`, with the energy `Σ_{ab} ⟨Φ_{ab}, H Φ_{ab}⟩`
and the norm squared `Σ_{ab} ‖Φ_{ab}‖²` (`LGTLean/Reduction/ExternalCharge.lean`): their least
energy is at most `2 μ + 4 d κ` larger than that of the gauge-invariant states
(`LGT.SU2Lattice.Untruncated.externalEnergy_pair_le_hypercubic`). In contrast, without hopping and
without unpaired fermions, so that no matter can screen the charges, the least energy of the same
states is at least that of the gauge-invariant states plus

`(3 g²/8 - 512 e (d - 1) |β|) Σ_i |x_i - y_i|` for `8192 e (d - 1) |β| < g²`

(`LGT.SU2Lattice.Untruncated.externalEnergy_add_mul_sumDist_le`), by
`LGTLean/Models/SU2Lattice/Confinement.lean`.

*The proof.* For every state `Ψ` with charge `q` the four states `ψ†_{x,a} Ψ`, `ψ_{x,a} Ψ`, `a = 1,
2`, have the charge `q + δ_x`. The electric and magnetic terms and the terms of the fermions away
from `x` commute with `ψ†_{x,a}` and `ψ_{x,a}` up to signs that cancel, so that only the mass of `x`
and the hopping terms of the links at `x` change the energy: the norms squared of the four states
add up to `2 ‖Ψ‖²` and their energies to at most
`2 (⟨Ψ, H Ψ⟩ + (|m_x| + Σ_{e at x} |t_e|) ‖Ψ‖²)` (`LGTLean/Reduction/FermionScreening.lean`), so
that one of them has an energy within the bound.
One uses the creation and the annihilation operators together since nothing is known about the
occupation of `x` in the state `Ψ`.

**Consistency with confinement.** In `LGTLean/Models/SU2Lattice/Confinement.lean` the fermions do
not hop, `t = 0`, and the charge that is fixed there is that of the links alone, `Σ_e 2 j_e mod 2`:
the occupations are conserved and the fermions are static charges themselves. Two unpaired fermions
at `x` and `y` in a gauge-invariant state have a string between them and an energy that grows with
the distance. Here `q` is the only static datum, and for `t = 0` the bound
`E(q + δ_x + δ_y) ≤ E(q) + |m_x| + |m_y|` is the energy of a state with one more or one less fermion
at each of the vertices `x` and `y`, which binds to the static charge there without a string. For
the states without unpaired fermions both charges agree
(`LGT.SU2Lattice.Untruncated.mem_centreSector_iff`).

**Not claimed.** `E(q)` is the least energy over all numbers of fermions: a state with two more
static charges and an energy within the bound may have another number of fermions than the ground
state. Since the masses are arbitrary, a chemical potential is included, but nothing is proved for
a fixed number of fermions. The bound is an upper bound of the potential between two charges; it
says nothing about whether the potential is linear at intermediate distances, about the value at
large distances, or about static charges of integer spin.

Confinement and screening of static charges by dynamical fermions are discussed for `SU(2)` in
`1 + 1` dimensions in arXiv:1505.04441, and for the Schwinger model in arXiv:1509.00246. The
statements and constants are the library's own.

## Main definitions

* `LGT.SU2Lattice.Untruncated.staticSector` — the configurations with a given static charge of the
  centre and a bound on the spins.
* `LGT.SU2Lattice.Untruncated.externalEnergy` — the least energy with external charges.
* `LGT.SU2Lattice.Untruncated.inertSector` — the configurations without unpaired fermions.

## Main results

* `LGT.SU2Lattice.Untruncated.groundEnergy_staticSector_add_single_le`,
  `LGT.SU2Lattice.Untruncated.abs_groundEnergy_staticSector_sub_le`,
  `LGT.SU2Lattice.Untruncated.groundEnergy_staticSector_pair_le` — **static charges are screened at
  every coupling**: one charge, any two charges `q` and `q'`, and a pair of charges.
* `LGT.SU2Lattice.Untruncated.externalEnergy_pair_le` — **two external spins one half are screened
  at every coupling**.
* `LGT.SU2Lattice.Untruncated.groundEnergy_staticSector_pair_le_hypercubic`,
  `LGT.SU2Lattice.Untruncated.externalEnergy_pair_le_hypercubic` — the same on the hypercubic
  lattice, uniformly in its size and in the distance.
* `LGT.SU2Lattice.Untruncated.externalEnergy_add_mul_sumDist_le` — **the linear potential of the
  same external charges at strong coupling without hopping and without unpaired fermions**.
-/

open Finset ManyBody Matrix
open scoped Kronecker

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps FluxTail GaugeSystem

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}

/-! ### The static charge of the centre with dynamical fermions -/

variable (Λ) in
/-- **The configurations with the static charge `q` of the centre**, and with the spins `2 j_e ≤ M`
on every link: at every vertex the parity of the number of fermions and of the sum of `2 j_e` over
the links at the vertex add up to `q`. -/
def staticSector (q : V → ZMod 2) (M : ℕ∞) :
    Set ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :=
  {s | s ∈ spinCutoff V E M ∧ ∀ v, centreCharge Λ s.2 v + siteOccupation (s.1 v) = q v}

omit [DecidableEq E] [Fintype V] in
/-- Every static charge of the centre occurs: for instance with one fermion at every vertex with
`q_v = 1` and no flux. -/
theorem staticSector_nonempty (q : V → ZMod 2) (M : ℕ∞) : (staticSector Λ q M).Nonempty := by
  refine ⟨(fun v ↦ if q v = 0 then .inl () else .inr (.inl 0), fun _ ↦ ⟨0, 0, 0⟩),
    fun e ↦ by simp, fun v ↦ ?_⟩
  have h1 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h2 : centreCharge Λ (fun _ : E ↦ (⟨0, 0, 0⟩ : Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) v = 0 :=
    by simp only [centreCharge, Nat.cast_zero]; exact Lattice.divergence_zero v
  rw [h2, zero_add]
  rcases h1 (q v) with h | h <;> simp [h, siteOccupation]

omit [DecidableEq E] [Fintype V] in
/-- With empty and doubly occupied vertices the static charge is that of the links. -/
theorem mem_centreSector_iff {q : V → ZMod 2} {M : ℕ∞}
    {s : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (hs : ∀ v, IsSinglet (s.1 v)) : s ∈ staticSector Λ q M ↔ s ∈ centreSector Λ q M := by
  have h1 : ∀ v, (siteOccupation (s.1 v) : ZMod 2) = 0 := fun v ↦ by
    have h2 := hs v
    revert h2
    rcases s.1 v with _ | i | _ <;> intro h2
    · simp [siteOccupation]
    · exact absurd rfl (h2 i)
    · simp only [siteOccupation, Sum.elim_inr]
      rfl
  simp only [staticSector, centreSector, Set.mem_ofPred_eq, h1, add_zero, funext_iff]

/-! ### Selection rules -/

theorem siteSign_eq (y : Unit ⊕ Fin 2 ⊕ Unit) : siteSign y = (-1 : ℂ) ^ siteOccupation y := by
  rcases y with _ | _ | _ <;> simp [siteSign, siteOccupation]

omit [Fintype V] [Fintype E] in
/-- The parity of a vertex on a basis state. -/
theorem matterEmb_parity_orthoBasis [Finite V] [Finite E] (v : V)
    (s : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    (RepBasis.system D (normCoupling D hD) Λ).matterEmb v SU2Fermion.parity (orthoBasis V E s) =
      siteSign (s.1 v) • orthoBasis V E s := by
  rw [orthoBasis_apply]
  exact GaugeSystem.tensor_matterEmb_tprod_of_eq_smul Λ _ _ v _ _ _ (parity_siteBasis _)

variable [LinearOrder V]

/-- The relation between the configurations that differ by one fermion at `x`. -/
def FermionStep (x : V)
    (s s' : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) : Prop :=
  (∀ e, (s.2 e).1 = (s'.2 e).1) ∧
    ∀ v, (siteOccupation (s.1 v) : ZMod 2) = siteOccupation (s'.1 v) + if v = x then 1 else 0

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
theorem FermionStep.mem_spinCutoff {x : V} {M : ℕ∞}
    {s s' : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (h : FermionStep x s s') (hs : s' ∈ spinCutoff V E M) : s ∈ spinCutoff V E M := fun e ↦ by
  rw [h.1 e]
  exact hs e

omit [DecidableEq E] [LinearOrder V] [Fintype V] in
theorem FermionStep.mem_staticSector {x : V} {M : ℕ∞} {q : V → ZMod 2}
    {s s' : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (h : FermionStep x s s') (hs : s' ∈ staticSector Λ q M) :
    s ∈ staticSector Λ (q + Pi.single x 1) M := by
  refine ⟨h.mem_spinCutoff hs.1, fun v ↦ ?_⟩
  have h1 : centreCharge Λ s.2 = centreCharge Λ s'.2 := by simp only [centreCharge, h.1]
  rw [h1, h.2 v, ← add_assoc, hs.2 v, Pi.add_apply, Pi.single_apply]

omit [LinearOrder V] [Fintype V] [Fintype E] in
/-- An operator that commutes with the operators of the links and with the parities of the vertices
`v ≠ x`, and anticommutes with the parity of `x`, changes the parity of the number of fermions at
`x` and no spin. -/
theorem elementsIn_fermionStep [Finite V] [Finite E] {x : V}
    {A : Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)}
    (h1 : ∀ e a, Commute ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e a) A)
    (h2 : ∀ v, v ≠ x →
      Commute ((RepBasis.system D (normCoupling D hD) Λ).matterEmb v SU2Fermion.parity) A)
    (h3 : (RepBasis.system D (normCoupling D hD) Λ).matterEmb x SU2Fermion.parity * A =
      -(A * (RepBasis.system D (normCoupling D hD) Λ).matterEmb x SU2Fermion.parity)) :
    ElementsIn (orthoBasis V E) (FermionStep x) A := fun s s' hs ↦ by
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · have h4 : ∀ s : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)),
        (RepBasis.system D (normCoupling D hD) Λ).linkEmb e
          (LGT.RepBasis.electric fun k : ℕ ↦ (k : ℂ)) (orthoBasis V E s) =
            ((s.2 e).1 : ℂ) • orthoBasis V E s := fun s ↦ by
      rw [orthoBasis_apply]
      refine GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
        (fun _ ↦ SU2Fermion.matter D) e _ _ _ ?_
      obtain ⟨K, i, j⟩ := s.2 e
      rw [linkBasis_apply, LGT.RepBasis.electric_single, DFinsupp.single_smul]
    have h5 : ((s.2 e).1 : ℂ) = 1 * (s'.2 e).1 :=
      elementsIn_of_diagonal h4 (by rw [one_smul]; exact h1 e _) s s' hs
    rw [one_mul] at h5
    exact_mod_cast h5
  · have h4 : ∀ {c : ℂ} {k k' : ℕ} {i : ℕ}, c = (-1) ^ i → (-1 : ℂ) ^ k = c * (-1) ^ k' →
        (k : ZMod 2) = k' + i := fun {c k k' i} hc h ↦ by
      rw [hc, ← pow_add] at h
      have h5 : (-1 : ℂ) ^ (k + (i + k')) = 1 := by
        rw [pow_add, h, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have h6 := (ZMod.natCast_eq_zero_iff_even).2
        ((neg_one_pow_eq_one_iff_even (by norm_num)).1 h5)
      push_cast at h6
      have h7 : ∀ a b c : ZMod 2, a + (b + c) = 0 → a = c + b := by decide
      exact h7 _ _ _ h6
    by_cases hv : v = x
    · subst hv
      have h5 : siteSign (s.1 v) = -1 * siteSign (s'.1 v) :=
        elementsIn_of_diagonal (matterEmb_parity_orthoBasis (D := D) (hD := hD) (Λ := Λ) v)
          (h3.trans (neg_one_smul ℂ _).symm) s s' hs
      rw [siteSign_eq, siteSign_eq] at h5
      rw [ite_eq_left rfl]
      exact_mod_cast h4 (i := 1) (by simp) h5
    · have h5 : siteSign (s.1 v) = 1 * siteSign (s'.1 v) :=
        elementsIn_of_diagonal (matterEmb_parity_orthoBasis (D := D) (hD := hD) (Λ := Λ) v)
          (by rw [one_smul]; exact h2 v hv) s s' hs
      rw [siteSign_eq, siteSign_eq] at h5
      rw [ite_eq_right hv]
      exact_mod_cast h4 (i := 0) (by simp) h5

omit [Fintype E] in
private theorem parity_mul_jw [Finite E] {x : V} {X : Module.End ℂ SU2Fermion.Site}
    (hX : SU2Fermion.parity * X = -(X * SU2Fermion.parity)) :
    (RepBasis.system D (normCoupling D hD) Λ).matterEmb x SU2Fermion.parity *
        ((RepBasis.system D (normCoupling D hD) Λ).jwString (fun _ ↦ SU2Fermion.parity) x *
          (RepBasis.system D (normCoupling D hD) Λ).matterEmb x X) =
      -((RepBasis.system D (normCoupling D hD) Λ).jwString (fun _ ↦ SU2Fermion.parity) x *
          (RepBasis.system D (normCoupling D hD) Λ).matterEmb x X *
        (RepBasis.system D (normCoupling D hD) Λ).matterEmb x SU2Fermion.parity) := by
  have h1 : Commute ((RepBasis.system D (normCoupling D hD) Λ).matterEmb x SU2Fermion.parity)
      ((RepBasis.system D (normCoupling D hD) Λ).jwString (fun _ ↦ SU2Fermion.parity) x) :=
    (RepBasis.system D (normCoupling D hD) Λ).commute_matterEmb_jwStringOn
      (fun _ ↦ SU2Fermion.parity) (fun _ ↦ SU2Fermion.parity) (fun _ ↦ Commute.refl _) x _
  rw [← mul_assoc, h1.eq, mul_assoc, mul_assoc, ← map_mul, ← map_mul, hX, map_neg]
  exact _root_.mul_neg ((RepBasis.system D (normCoupling D hD) Λ).jwString _ x) _

omit [Fintype E] in
/-- `ψ†_{x,a}` changes the parity of the number of fermions at `x` and no spin. -/
theorem elementsIn_jwCreation [Finite E] (x : V) (a : Fin 2) :
    ElementsIn (orthoBasis V E) (FermionStep x)
      ((RepBasis.system D (normCoupling D hD) Λ).jwCreation (fun _ ↦ SU2Fermion.parity) x a) :=
  elementsIn_fermionStep
    (fun e b ↦ (RepBasis.system D (normCoupling D hD) Λ).commute_linkEmb_jwCreation e b x a)
    (fun _ hv ↦ GaugeSystem.commute_matterEmb_jwCreation _ (fun _ ↦ SU2Fermion.parity)
      (N := fun _ ↦ SU2Fermion.parity) (fun _ ↦ Commute.refl _) hv a)
    (parity_mul_jw ((SU2Fermion.isJWString_parity D).anticomm_ψdag a))

omit [Fintype E] in
/-- `ψ_{x,a}` changes the parity of the number of fermions at `x` and no spin. -/
theorem elementsIn_jwAnnihilation [Finite E] (x : V) (a : Fin 2) :
    ElementsIn (orthoBasis V E) (FermionStep x)
      ((RepBasis.system D (normCoupling D hD) Λ).jwAnnihilation (fun _ ↦ SU2Fermion.parity) x a) :=
  elementsIn_fermionStep
    (fun e b ↦ (RepBasis.system D (normCoupling D hD) Λ).commute_linkEmb_jwAnnihilation e b x a)
    (fun _ hv ↦ GaugeSystem.commute_matterEmb_jwAnnihilation _ (fun _ ↦ SU2Fermion.parity)
      (N := fun _ ↦ SU2Fermion.parity) (fun _ ↦ Commute.refl _) hv a)
    (parity_mul_jw ((SU2Fermion.isJWString_parity D).anticomm_ψ a))

/-! ### The Hamiltonian -/

variable {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {g2 : ℝ}
  {m : V → ℝ} {t : E → ℂ}

variable (D hD Λ) in
/-- The electric and the magnetic terms of the Hamiltonian. -/
def pureGaugeTerm (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℝ) :
    Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  ∑ e, (RepBasis.system D (normCoupling D hD) Λ).linkEmb e (LGT.RepBasis.electric (casimir g2)) +
    ∑ p, Sum.elim β (star β) p • (RepBasis.system D (normCoupling D hD) Λ).wilsonLoop
      (PureFlux.withReverse Λ plaq p).2

theorem hermitianHamiltonian_eq_fermionHamiltonian :
    hermitianHamiltonian D hD Λ plaq β g2 m t =
      (RepBasis.system D (normCoupling D hD) Λ).fermionHamiltonian (fun _ ↦ SU2Fermion.parity)
        (pureGaugeTerm D hD Λ plaq β g2) m t := by
  have h1 : ∀ v, (RepBasis.system D (normCoupling D hD) Λ).matterEmb v ((m v : ℂ) • siteNumber) =
      (m v : ℂ) • (RepBasis.system D (normCoupling D hD) Λ).matterEmb v
        ((RepBasis.system D (normCoupling D hD) Λ).matter v).number := fun v ↦ by
    rw [map_smul, siteNumber_eq]
    rfl
  rw [hermitianHamiltonian, hamiltonian, RepBasis.hamiltonian_eq, sum_congr rfl fun v _ ↦ h1 v,
    GaugeSystem.fermionHamiltonian, pureGaugeTerm, ← sum_add_distrib (f := fun e ↦ t e • _)]
  simp only [GaugeSystem.hopTerm]
  rw [← add_assoc, ← add_assoc, add_right_comm (∑ e, _) (∑ p, _)]
  rfl

omit [LinearOrder V] [Fintype V] in
theorem commute_pureGaugeTerm [Finite V]
    {A : Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)}
    (h1 : ∀ e a, Commute ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e a) A)
    (h2 : ∀ {x y : V} (p : Λ.Path x y) i j,
      Commute ((RepBasis.system D (normCoupling D hD) Λ).wilsonLine p i j) A) :
    Commute (pureGaugeTerm D hD Λ plaq β g2) A :=
  (Commute.sum_left _ _ _ fun e _ ↦ h1 e _).add_left (Commute.sum_left _ _ _ fun p _ ↦
    (show Commute ((RepBasis.system D (normCoupling D hD) Λ).wilsonLoop
      (PureFlux.withReverse Λ plaq p).2) A from
        Commute.sum_left _ _ _ fun i _ ↦ h2 _ i i).smul_left _)

/-- The electric and magnetic terms commute with the fermions. -/
theorem commute_pureGaugeTerm_jwCreation (x : V) (a : Fin 2) :
    Commute (pureGaugeTerm D hD Λ plaq β g2)
      ((RepBasis.system D (normCoupling D hD) Λ).jwCreation (fun _ ↦ SU2Fermion.parity) x a) :=
  commute_pureGaugeTerm
    (fun e b ↦ (RepBasis.system D (normCoupling D hD) Λ).commute_linkEmb_jwCreation e b x a)
    fun p i j ↦
      (RepBasis.system D (normCoupling D hD) Λ).commute_wilsonLine_jwCreation _ p i j x a

/-- The electric and magnetic terms commute with the fermions. -/
theorem commute_pureGaugeTerm_jwAnnihilation (x : V) (a : Fin 2) :
    Commute (pureGaugeTerm D hD Λ plaq β g2)
      ((RepBasis.system D (normCoupling D hD) Λ).jwAnnihilation (fun _ ↦ SU2Fermion.parity) x a) :=
  commute_pureGaugeTerm
    (fun e b ↦ (RepBasis.system D (normCoupling D hD) Λ).commute_linkEmb_jwAnnihilation e b x a)
    fun p i j ↦
      (RepBasis.system D (normCoupling D hD) Λ).commute_wilsonLine_jwAnnihilation _ p i j x a

/-! ### Screening of the charge of the centre -/

/-- **A static charge at one vertex is screened** by the fermions: at every coupling the least
energy of the states with one more charge of the centre at `x` is at most `|m_x| + Σ_{e at x} |t_e|`
larger, for every static charge `q`, with the spins `2 j_e ≤ M`, `M ≤ ∞`. -/
theorem groundEnergy_staticSector_add_single_le (hg : 0 ≤ g2) {x : V}
    (hloop : ∀ e, Λ.src e = x → Λ.dst e ≠ x) (q : V → ZMod 2) (M : ℕ∞) :
    groundEnergy D hD Λ plaq β g2 m t (staticSector Λ (q + Pi.single x 1) M) ≤
      groundEnergy D hD Λ plaq β g2 m t (staticSector Λ q M) + screeningCost Λ m t x := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg plaq β m t
  rw [groundEnergy, groundEnergy, hermitianHamiltonian_eq_fermionHamiltonian]
  rw [hermitianHamiltonian_eq_fermionHamiltonian] at hb
  convert GaugeSystem.groundEnergyOn_le_add _ (fun _ ↦ SU2Fermion.isJWString_parity D)
    (fun _ ↦ SU2Fermion.isCAR D) (fun v ↦ isAdjoint_matterEmb isAdjoint_parity v)
    (fun v a ↦ isAdjoint_matterEmb (isAdjoint_cdag a) v) isAdjoint_Urev
    (fun _ ↦ normCoupling_isInvertible hD) linkEntriesCommute m t
    (commute_pureGaugeTerm_jwAnnihilation x) (commute_pureGaugeTerm_jwCreation x) hloop hb
    (staticSector_nonempty q M)
    (fun a _ h _ ↦ (elementsIn_jwCreation x a).mem_of_repr_ne_zero
      (fun _ _ h1 ↦ h1.mem_staticSector) h)
    fun a _ h _ ↦ (elementsIn_jwAnnihilation x a).mem_of_repr_ne_zero
      (fun _ _ h1 ↦ h1.mem_staticSector) h

/-- **Any two static charges of the centre** `q` and `q'` have least energies that differ at most by
`Σ_v (|m_v| + Σ_{e at v} |t_e|)`, the sum over the vertices at which `q` and `q'` differ. -/
theorem abs_groundEnergy_staticSector_sub_le (hg : 0 ≤ g2) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (q q' : V → ZMod 2) (M : ℕ∞) :
    |groundEnergy D hD Λ plaq β g2 m t (staticSector Λ q M) -
        groundEnergy D hD Λ plaq β g2 m t (staticSector Λ q' M)| ≤
      ∑ v with q v ≠ q' v, screeningCost Λ m t v := by
  have h1 : ∀ (q : V → ZMod 2) (s : Finset V),
      groundEnergy D hD Λ plaq β g2 m t
          (staticSector Λ (q + fun v ↦ if v ∈ s then 1 else 0) M) ≤
        groundEnergy D hD Λ plaq β g2 m t (staticSector Λ q M) +
          ∑ v ∈ s, screeningCost Λ m t v := by
    intro q s
    induction s using Finset.induction_on with
    | empty => simp [← Pi.zero_def]
    | insert x s hx ih =>
      have h2 : (q + fun v ↦ if v ∈ insert x s then (1 : ZMod 2) else 0) =
          (q + fun v ↦ if v ∈ s then 1 else 0) + Pi.single x 1 := by
        rw [add_assoc]
        congr 1
        funext v
        by_cases hv : v = x
        · subst hv
          simp [hx]
        · simp [hv]
      rw [h2, sum_insert hx]
      have h3 := groundEnergy_staticSector_add_single_le (D := D) (hD := hD) (Λ := Λ)
        (plaq := plaq) (β := β) (m := m) (t := t) hg (x := x)
        (fun e he h ↦ hloop e (he.trans h.symm))
        (q + fun v ↦ if v ∈ s then 1 else 0) M
      linarith
  have h2 : ∀ q q' : V → ZMod 2,
      (q + fun v ↦ if v ∈ univ.filter (fun v ↦ q v ≠ q' v) then 1 else 0) = q' := fun q q' ↦ by
    funext v
    have h3 : ∀ a b : ZMod 2, (a + if a ≠ b then 1 else 0) = b := by decide
    simpa using h3 (q v) (q' v)
  have h3 := h1 q (univ.filter fun v ↦ q v ≠ q' v)
  have h4 := h1 q' (univ.filter fun v ↦ q' v ≠ q v)
  rw [h2] at h3 h4
  simp only [ne_comm (a := q' _)] at h4
  rw [abs_le]
  constructor <;> linarith

/-- **Two static charges of half-integer spin are screened** by the fermions, at every coupling and
at every distance: adding one charge of the centre at `x` and one at `y` costs at most the energy
`|m_x| + Σ_{e at x} |t_e| + |m_y| + Σ_{e at y} |t_e|`. -/
theorem groundEnergy_staticSector_pair_le (hg : 0 ≤ g2) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (q : V → ZMod 2) (x y : V) (M : ℕ∞) :
    groundEnergy D hD Λ plaq β g2 m t (staticSector Λ (q + Pi.single x 1 + Pi.single y 1) M) ≤
      groundEnergy D hD Λ plaq β g2 m t (staticSector Λ q M) +
        (screeningCost Λ m t x + screeningCost Λ m t y) := by
  have h1 := groundEnergy_staticSector_add_single_le (D := D) (hD := hD) (Λ := Λ)
    (plaq := plaq) (β := β) (m := m) (t := t) hg (x := x)
    (fun e he h ↦ hloop e (he.trans h.symm)) q M
  have h2 := groundEnergy_staticSector_add_single_le (D := D) (hD := hD) (Λ := Λ)
    (plaq := plaq) (β := β) (m := m) (t := t) hg (x := y)
    (fun e he h ↦ hloop e (he.trans h.symm)) (q + Pi.single x 1) M
  linarith

/-! ### External charges in the fundamental representation -/

section External

variable {I : Type*} [Fintype I]

variable (D hD Λ plaq β g2 m t) in
/-- **The least energy with external charges** in the representation `R` of the group of gauge
transformations: the infimum of `Σ_i ⟨Φ_i, H Φ_i⟩` over the families of states of finite support in
`T` with `Θ(g) Φ_i = Σ_j R(g)_{ji} Φ_j` and `Σ_i ‖Φ_i‖² = 1`. -/
def externalEnergy (T : Set ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))))
    (R : (V → G) → Matrix I I ℂ) : ℝ :=
  (RepBasis.system D (normCoupling D hD) Λ).staticEnergy (orthoBasis V E)
    (hermitianHamiltonian D hD Λ plaq β g2 m t) T R

private theorem ε_mul_conjTranspose : SU2Half.ε * SU2Half.εᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SU2Half.ε, Matrix.mul_apply, Fin.sum_univ_two]

private theorem ε_conjTranspose_mul : SU2Half.εᴴ * SU2Half.ε = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SU2Half.ε, Matrix.mul_apply, Fin.sum_univ_two]

omit [LinearOrder V] in
/-- **The state with spin zero on all links** and with empty and doubly occupied vertices is gauge
invariant. -/
theorem gauge_orthoBasis_vacuum (g : V → G) {y₀ : V → Unit ⊕ Fin 2 ⊕ Unit}
    (hy₀ : ∀ v, IsSinglet (y₀ v)) :
    ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
      Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
        (orthoBasis V E (y₀, fun _ ↦ ⟨0, 0, 0⟩)) = orthoBasis V E (y₀, fun _ ↦ ⟨0, 0, 0⟩) := by
  rw [orthoBasis_apply, RepBasis.system, GaugeSystem.tensor_gauge_tprod]
  congr 2
  · exact funext fun v ↦ secondQ_siteBasis (hD _) (hy₀ v)
  · exact funext fun e ↦ leftRight_linkBasis_zero _ _

omit [LinearOrder V] in
/-- There are gauge-invariant states. -/
theorem hasStates_one
    {T : Set ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)))}
    (hT : (fun _ ↦ .inl (), fun _ ↦ ⟨0, 0, 0⟩) ∈ T) :
    (RepBasis.system D (normCoupling D hD) Λ).HasStates (orthoBasis V E)
      (fun _ ↦ (1 : Matrix Unit Unit ℂ)) T := by
  refine ⟨fun _ ↦ orthoBasis V E (fun _ ↦ .inl (), fun _ ↦ ⟨0, 0, 0⟩), fun g i ↦ ?_,
    fun i s hs ↦ ?_, fun h ↦ (orthoBasis V E).ne_zero _ (congrFun h ())⟩
  · rw [gauge_orthoBasis_vacuum g fun _ _ ↦ Sum.inl_ne_inr]
    simp
  · rw [(orthoBasis V E).repr_self, Finsupp.single_apply_ne_zero] at hs
    exact hs.1 ▸ hT

/-- **External charges of spin one half are screened** by the fermions, at every coupling and at
every distance. Let `E(R)` be the least energy of the states with the spins `2 j_e ≤ M` that are
gauge invariant together with external charges in the representation `R`. With an external spin one
half at `x` and one at `y`, `R(g) = D(g_x) ⊗ D(g_y)`, it is at most
`|m_x| + Σ_{e at x} |t_e| + |m_y| + Σ_{e at y} |t_e|` larger than without external charges. -/
theorem externalEnergy_pair_le (hg : 0 ≤ g2) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (x y : V)
    (M : ℕ∞) :
    (RepBasis.system D (normCoupling D hD) Λ).HasStates (orthoBasis V E) (pairCharge D x y)
        (spinCutoff V E M) ∧
      externalEnergy D hD Λ plaq β g2 m t (spinCutoff V E M) (pairCharge D x y) ≤
        externalEnergy D hD Λ plaq β g2 m t (spinCutoff V E M)
          (fun _ ↦ (1 : Matrix Unit Unit ℂ)) + (screeningCost Λ m t x + screeningCost Λ m t y) := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg plaq β m t
  rw [externalEnergy, externalEnergy, hermitianHamiltonian_eq_fermionHamiltonian]
  rw [hermitianHamiltonian_eq_fermionHamiltonian] at hb
  convert GaugeSystem.staticEnergy_pair_le (S := RepBasis.system D (normCoupling D hD) Λ)
    (τ := fun _ ↦ SU2Fermion.parity) (fun _ ↦ SU2Fermion.parity_mem_invariants D)
    (fun _ ↦ SU2Fermion.isJWString_parity D)
    (fun _ ↦ SU2Fermion.isCAR D) (fun v ↦ isAdjoint_matterEmb isAdjoint_parity v)
    (fun v a ↦ isAdjoint_matterEmb (isAdjoint_cdag a) v) isAdjoint_Urev
    (fun _ ↦ normCoupling_isInvertible hD) linkEntriesCommute
    commute_pureGaugeTerm_jwAnnihilation commute_pureGaugeTerm_jwCreation hloop hb
    (fun x a _ h _ ↦ (elementsIn_jwCreation x a).mem_of_repr_ne_zero
      (fun _ _ h1 ↦ h1.mem_spinCutoff) h)
    (fun x a _ h _ ↦ (elementsIn_jwAnnihilation x a).mem_of_repr_ne_zero
      (fun _ _ h1 ↦ h1.mem_spinCutoff) h)
    ε_mul_conjTranspose ε_conjTranspose_mul (SU2Half.inv_transpose_mul_ε D hD)
    (hasStates_one (D := D) (hD := hD) (Λ := Λ) (fun e ↦ by simp)) x y

/-! ### The charge of the centre of a state with external charges -/

omit [LinearOrder V] in
/-- **Gauss' law for the centre with external charges.** Let `z` be an element with `D z = -1` and
let the gauge transformation by `z` at the vertex `v` act on the external charges by `(-1)^{q_v}`.
Then the states with these external charges lie in the sector of the static charge `q` of the
centre. -/
theorem mem_staticSector_of_isCovariant {z : G} (hz : D z = -1) [DecidableEq I]
    {R : (V → G) → Matrix I I ℂ} {q : V → ZMod 2}
    (hR : ∀ v, R (Function.update 1 v z) = ((-1 : ℂ) ^ (q v).val) • (1 : Matrix I I ℂ))
    {Φ : I → RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hΦ : (RepBasis.system D (normCoupling D hD) Λ).IsCovariant R Φ) {i : I}
    {s : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (hs : (orthoBasis V E).repr (Φ i) s ≠ 0) {M : ℕ∞} (hM : s ∈ spinCutoff V E M) :
    s ∈ staticSector Λ q M := by
  refine ⟨hM, fun v ↦ ?_⟩
  have h := repr_of_diagonal (gauge_orthoBasis (hD := hD) (Λ := Λ) hz v) (Φ i) s
  have h1 : ∑ j, R (Function.update 1 v z) j i • Φ j = (-1 : ℂ) ^ (q v).val • Φ i := by
    simp [hR, Matrix.one_apply]
  rw [hΦ, h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  have h2 := mul_right_cancel₀ hs h
  set k := siteOccupation (s.1 v) +
    ∑ e, (s.2 e).1 * ((if Λ.src e = v then 1 else 0) + if Λ.dst e = v then 1 else 0) with hk
  have h3 : (-1 : ℂ) ^ (k + (q v).val) = 1 := by
    rw [pow_add, h2, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h4 := (ZMod.natCast_eq_zero_iff_even).2 ((neg_one_pow_eq_one_iff_even (by norm_num)).1 h3)
  rw [Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id] at h4
  have h5 : centreCharge Λ s.2 v + siteOccupation (s.1 v) = (k : ZMod 2) := by
    have h6 : ∀ a b : ZMod 2, a - b = a + b := by decide
    rw [centreCharge, Lattice.divergence, h6, ← sum_add_distrib, hk]
    push_cast
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun e _ ↦ ?_
    simp [mul_add]
  have h6 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  rw [h5, h6 _ _ h4]

/-- **The least energy of a static charge of the centre is a lower bound of the least energy with
external charges** on which the centre acts by this charge. -/
theorem groundEnergy_staticSector_le_externalEnergy (hg : 0 ≤ g2) {z : G} (hz : D z = -1)
    [DecidableEq I] {R : (V → G) → Matrix I I ℂ} {q : V → ZMod 2}
    (hR : ∀ v, R (Function.update 1 v z) = ((-1 : ℂ) ^ (q v).val) • (1 : Matrix I I ℂ)) {M : ℕ∞}
    (hΦ : (RepBasis.system D (normCoupling D hD) Λ).HasStates (orthoBasis V E) R
      (spinCutoff V E M)) :
    groundEnergy D hD Λ plaq β g2 m t (staticSector Λ q M) ≤
      externalEnergy D hD Λ plaq β g2 m t (spinCutoff V E M) R := by
  refine GaugeSystem.le_staticEnergy hΦ fun Φ h1 h2 ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ groundEnergyOn_mul_le (isEnergyBound_neg hg _ _ _ _) fun s hs ↦
    by_contra fun h ↦ hs (mem_staticSector_of_isCovariant hz hR h1 h (h2 i s h))

omit [Fintype V] [DecidableEq E] [Fintype E] [LinearOrder V] in
/-- The element `-1` of the centre at the vertex `v` acts on two external spins one half at `x` and
`y` by `(-1)^{q_v}`, `q = δ_x + δ_y`. -/
theorem pairCharge_update {z : G} (hz : D z = -1) (x y v : V) :
    pairCharge D x y (Function.update 1 v z) =
      ((-1 : ℂ) ^ ((Pi.single x 1 + Pi.single y 1 : V → ZMod 2) v).val) •
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  have h1 : ∀ w, D (Function.update (1 : V → G) v z w) =
      (-1 : ℂ) ^ (Pi.single (M := fun _ ↦ ZMod 2) w 1 v).val • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun w ↦ by
      by_cases h : v = w
      · subst h
        rw [Function.update_self, hz, Pi.single_eq_same, ZMod.val_one, pow_one, neg_one_smul]
      · rw [Function.update_of_ne (Ne.symm h), Pi.one_apply, map_one, Pi.single_eq_of_ne h,
          ZMod.val_zero, pow_zero, one_smul]
  rw [pairCharge, h1, h1, smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul, ← pow_add,
    Pi.add_apply, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two]

end External

/-! ### The hypercubic lattice -/

section Hypercubic

variable {d L : ℕ} [LinearOrder (Fin d → Fin L)] {P : Type*} [Fintype P]
  {plaq : P → Σ x : Fin d → Fin L, (hypercubicOpen L d).Path x x} {β : P → ℂ} {g2 : ℝ}
  {m : (Fin d → Fin L) → ℝ} {t : HypercubicOpenLink L d → ℂ} {μ κ : ℝ}

omit [LinearOrder (Fin d → Fin L)] in
theorem screeningCost_hypercubicOpen_le (hμ : ∀ v, |m v| ≤ μ) (hκ : ∀ e, ‖t e‖ ≤ κ)
    (hκ0 : 0 ≤ κ) (v : Fin d → Fin L) :
    screeningCost (hypercubicOpen L d) m t v ≤ μ + 2 * d * κ := by
  refine add_le_add (hμ v) ((sum_le_card_nsmul _ _ κ fun e _ ↦ hκ e).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hκ0
  exact (Nat.cast_le.2 (card_star_hypercubicOpen_le v)).trans_eq (by push_cast; ring)

/-- **`SU(2)` lattice gauge theory with fermions has no linear potential between static charges, at
any coupling**: on the open hypercubic lattice `(Fin L)^d` with `|m_v| ≤ μ` and `|t_e| ≤ κ` two
further charges of the centre at `x` and `y` cost at most the energy `2 μ + 4 d κ`, for every `L`
and all `x`, `y`. The closed paths of the magnetic terms and their couplings are arbitrary. -/
theorem groundEnergy_staticSector_pair_le_hypercubic (hg : 0 ≤ g2) (hμ : ∀ v, |m v| ≤ μ)
    (hκ : ∀ e, ‖t e‖ ≤ κ) (hκ0 : 0 ≤ κ) (q : (Fin d → Fin L) → ZMod 2) (x y : Fin d → Fin L)
    (M : ℕ∞) :
    groundEnergy D hD (hypercubicOpen L d) plaq β g2 m t
        (staticSector (hypercubicOpen L d) (q + Pi.single x 1 + Pi.single y 1) M) ≤
      groundEnergy D hD (hypercubicOpen L d) plaq β g2 m t
        (staticSector (hypercubicOpen L d) q M) + (2 * μ + 4 * d * κ) := by
  have h1 := groundEnergy_staticSector_pair_le (D := D) (hD := hD) (Λ := hypercubicOpen L d)
    (plaq := plaq) (β := β) (m := m) (t := t) hg hypercubicOpen_src_ne_dst q x y M
  have h2 := screeningCost_hypercubicOpen_le hμ hκ hκ0
  linarith [h2 x, h2 y]

/-- **Two external spins one half on the hypercubic lattice** cost at most the energy
`2 μ + 4 d κ`, for every size `L` of the lattice, at every distance and at every coupling. -/
theorem externalEnergy_pair_le_hypercubic (hg : 0 ≤ g2) (hμ : ∀ v, |m v| ≤ μ)
    (hκ : ∀ e, ‖t e‖ ≤ κ) (hκ0 : 0 ≤ κ) (x y : Fin d → Fin L) (M : ℕ∞) :
    externalEnergy D hD (hypercubicOpen L d) plaq β g2 m t (spinCutoff _ _ M)
        (pairCharge D x y) ≤
      externalEnergy D hD (hypercubicOpen L d) plaq β g2 m t (spinCutoff _ _ M)
        (fun _ ↦ (1 : Matrix Unit Unit ℂ)) + (2 * μ + 4 * d * κ) := by
  have h1 := (externalEnergy_pair_le (D := D) (hD := hD) (Λ := hypercubicOpen L d)
    (plaq := plaq) (β := β) (m := m) (t := t) hg hypercubicOpen_src_ne_dst x y M).2
  have h2 := screeningCost_hypercubicOpen_le hμ hκ hκ0
  linarith [h2 x, h2 y]

omit [LinearOrder (Fin d → Fin L)] in
/-- Any two vertices of the open hypercubic lattice are joined by a path. -/
theorem nonempty_path_hypercubicOpen (x y : Fin d → Fin L) :
    Nonempty ((hypercubicOpen L d).Path x y) := by
  induction hn : sumDist x y generalizing x with
  | zero =>
    rw [sumDist_eq_zero_iff.1 hn]
    exact ⟨.nil y⟩
  | succ n ih =>
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_link_sumDist (x := x) (y := y) fun h ↦ by
      rw [h, sumDist_self] at hn
      omega
    · subst h1
      exact (ih _ (by omega)).map fun p ↦ .forward e p
    · subst h1
      exact (ih _ (by omega)).map fun p ↦ .backward e p

end Hypercubic

/-! ### Without hopping: confinement of the external charges -/

section Inert

variable {d L : ℕ} [LinearOrder (Fin d → Fin L)] {μ : ℝ} {β : ℂ} {x y : Fin d → Fin L}

variable (V E) in
/-- The configurations with the spins `2 j_e ≤ M` on every link and without unpaired fermions: every
vertex is empty or doubly occupied. -/
def inertSector (M : ℕ∞) :
    Set ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :=
  {s | s ∈ spinCutoff V E M ∧ ∀ v, IsSinglet (s.1 v)}

/-- **Confinement of two external charges of spin one half** in `SU(2)` lattice gauge theory at
strong coupling, on the hypercubic lattice in any dimension `d`, if there are no unpaired fermions
and no hopping: with `D z = -1` for some `z` and `8192 e (d - 1) |β| < g²` the energy of the states
that are gauge invariant together with the external charges is at least
`E₀ + (3 g²/8 - 512 e (d - 1) |β|) Σ_i |x_i - y_i|`, with or without a bound on the spins. -/
theorem add_mul_sumDist_le_energy_of_isCovariant {z : G} (hz : D z = -1) (hg : 0 < g2)
    (hβ : 8192 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖ < g2) {M : ℕ∞}
    {Φ : Fin 2 × Fin 2 →
      RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) (Fin d → Fin L) (HypercubicOpenLink L d)}
    (hΦ : (RepBasis.system D (normCoupling D hD) (hypercubicOpen L d)).IsCovariant
      (pairCharge D x y) Φ)
    (hT : ∀ i s, (orthoBasis _ _).repr (Φ i) s ≠ 0 → s ∈ inertSector _ _ M) :
    (cubeEnergy D hD d g2 μ β 0 L M +
        (3 * g2 / 8 - 512 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖) * sumDist x y) *
          ∑ i, (basisInner (orthoBasis _ _) (Φ i) (Φ i)).re ≤
      ∑ i, (basisInner (orthoBasis _ _) (Φ i) (hermitianHamiltonian D hD (hypercubicOpen L d)
        hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ) (fun _ ↦ 0) (Φ i))).re := by
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    rw [sumDist_self, Nat.cast_zero, mul_zero, add_zero]
    exact groundEnergyOn_mul_le (isEnergyBound_neg hg.le _ _ _ _) fun s hs ↦
      by_contra fun h ↦ hs (hT i s h).1
  · refine add_mul_sumDist_le_energy hg hβ (q := Pi.single x 1 + Pi.single y 1) (by simp [hxy])
      (fun v h1 h2 ↦ by simp [h1, h2]) fun s hs ↦ ?_
    exact (mem_centreSector_iff (hT i s hs).2).1
      (mem_staticSector_of_isCovariant hz (pairCharge_update hz x y) hΦ hs (hT i s hs).1)

/-- **The linear potential between two external charges of spin one half**, if there are no unpaired
fermions and no hopping: for `8192 e (d - 1) |β| < g²` the least energy with an external spin one
half at `x` and one at `y` is at least `(3 g²/8 - 512 e (d - 1) |β|) Σ_i |x_i - y_i|` larger than
without external charges. With fermions that hop it is bounded
(`LGT.SU2Lattice.Untruncated.externalEnergy_pair_le_hypercubic`). -/
theorem externalEnergy_add_mul_sumDist_le {z : G} (hz : D z = -1) (hg : 0 < g2)
    (hβ : 8192 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖ < g2) (x y : Fin d → Fin L) :
    externalEnergy D hD (hypercubicOpen L d) hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ)
        (fun _ ↦ 0) (inertSector _ _ ⊤) (fun _ ↦ (1 : Matrix Unit Unit ℂ)) +
          (3 * g2 / 8 - 512 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖) * sumDist x y ≤
      externalEnergy D hD (hypercubicOpen L d) hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ)
        (fun _ ↦ 0) (inertSector _ _ ⊤) (pairCharge D x y) := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) (Λ := hypercubicOpen L d) hg.le
    hypercubicOpenSquare (fun _ ↦ β) (fun _ ↦ μ) fun _ ↦ 0
  -- the least energy without external charges
  have h1 : externalEnergy D hD (hypercubicOpen L d) hypercubicOpenSquare (fun _ ↦ β) g2
      (fun _ ↦ μ) (fun _ ↦ 0) (inertSector _ _ ⊤) (fun _ ↦ (1 : Matrix Unit Unit ℂ)) ≤
        cubeEnergy D hD d g2 μ β 0 L ⊤ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨Ω, hΩ0, hΩ, hΩT, hΩe⟩ := exists_gaugeInvariant_le (D := D) (hD := hD)
      (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (β := fun _ ↦ β) (m := fun _ ↦ μ) hg
      (k := 4) (n := 2 * (d - 1)) (by norm_num)
      (fun p ↦ by rw [length_hypercubicOpenSquare]; norm_num)
      (fun p ↦ (length_hypercubicOpenSquare p).le) card_filter_mem_links_hypercubicOpenSquare_le
      (norm_nonneg β) (fun _ ↦ le_rfl) (by rw [sqrt_eight_pow_four]; push_cast; linarith) hε
    have h2 := GaugeSystem.staticEnergy_mul_le
      (S := RepBasis.system D (normCoupling D hD) (hypercubicOpen L d))
      (R := fun _ ↦ (1 : Matrix Unit Unit ℂ)) (Φ := fun _ ↦ Ω) (T := inertSector _ _ ⊤) hb
      (fun g i ↦ by rw [hΩ g]; simp)
      fun i s hs ↦ ⟨by rw [spinCutoff_top]; exact Set.mem_univ s, hΩT s hs⟩
    rw [Fintype.sum_unique, Fintype.sum_unique] at h2
    have h3 : 0 < (basisInner (orthoBasis _ _) Ω Ω).re := by
      have h4 := sum_re_basisInner_pos (b := orthoBasis (Fin d → Fin L) (HypercubicOpenLink L d))
        (Φ := fun _ : Unit ↦ Ω) fun h ↦ hΩ0 (congrFun h ())
      rwa [Fintype.sum_unique] at h4
    rw [cubeEnergy, spinCutoff_top]
    exact le_of_mul_le_mul_right (h2.trans hΩe) h3
  refine (add_le_add_left h1 _).trans (GaugeSystem.le_staticEnergy ?_ fun Φ hΦ hT ↦
    add_mul_sumDist_le_energy_of_isCovariant hz hg hβ hΦ hT)
  -- the Wilson line of a path from `x` to `y`
  obtain ⟨p⟩ := nonempty_path_hypercubicOpen x y
  have h2 : ∀ (v : Fin d → Fin L)
      (s : ((Fin d → Fin L) → Unit ⊕ Fin 2 ⊕ Unit) ×
        (HypercubicOpenLink L d → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))),
      IsSinglet (s.1 v) ↔ siteSign (s.1 v) = 1 := fun v s ↦ by
    rcases s.1 v with _ | i | _
    · simp [IsSinglet, siteSign]
    · simp only [IsSinglet, siteSign, Sum.elim_inr, Sum.elim_inl]
      exact iff_of_false (fun h ↦ h i rfl) (by norm_num)
    · simp [IsSinglet, siteSign]
  have h3 := hasStates_wilsonLine
    (S := RepBasis.system D (normCoupling D hD) (hypercubicOpen L d)) (b := orthoBasis _ _)
    (T := inertSector _ _ ⊤) (fun _ ↦ normCoupling_isInvertible hD)
    (Module.Basis.ne_zero (orthoBasis (Fin d → Fin L) (HypercubicOpenLink L d))
      (fun _ ↦ .inl (), fun _ ↦ ⟨0, 0, 0⟩))
    (fun g ↦ gauge_orthoBasis_vacuum g fun _ _ ↦ Sum.inl_ne_inr) p fun i j s hs ↦
      ⟨by rw [spinCutoff_top]; exact Set.mem_univ s, fun v ↦ (h2 v s).2 ?_⟩
  · refine h3.intertwine (C := SU2Half.ε ⊗ₖ 1) ?_ fun g ↦ ?_
    · rw [conjTranspose_kronecker, ← mul_kronecker_mul, ε_mul_conjTranspose, conjTranspose_one,
        Matrix.one_mul, one_kronecker_one]
    · rw [pairCharge, ← mul_kronecker_mul, ← mul_kronecker_mul, SU2Half.inv_transpose_mul_ε D hD,
        Matrix.one_mul, Matrix.mul_one]
  · have h4 : siteSign (s.1 v) = 1 * siteSign (Sum.inl ()) := elementsIn_of_diagonal
      (matterEmb_parity_orthoBasis (D := D) (hD := hD) (Λ := hypercubicOpen L d) v)
      (by rw [one_smul]; exact ((RepBasis.system D (normCoupling D hD)
        (hypercubicOpen L d)).commute_matterEmb_wilsonLine v _ p i j)) s _ hs
    rw [h4]
    simp [siteSign]

end Inert

end Untruncated

end SU2Lattice

end LGT
