/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TouchingCount
import LGTLean.Models.Schwinger.Defs
import LGTLean.Models.SU2Lattice.Screening
import LGTLean.Models.SU2Lattice.StrongCouplingGap
import LGTLean.Reduction.ClusterMatterSector
import LGTLean.Reduction.HoppingMatter

/-!
# The mass gap of `SU(2)` lattice gauge theory with hopping staggered fermions

The Hamiltonian is that of Kogut and Susskind with fermions in the fundamental representation,
`H = (g²/2) Σ_e j_e (j_e + 1) + Σ_p (β_p tr W_p + h.c.) + Σ_v m_v n_v + Σ_e (t_e ψ† U_e ψ + h.c.)`,
with all spins on the links. The masses satisfy `|m_v| ≥ M > 0`, for instance the staggered masses
`m_v = ± M`, and `Δ = min(M, 3 g²/8)`. For `t = β = 0` the ground state has no spin on the links,
the vertices of negative mass are doubly occupied and all others are empty; one fermion on a vertex
costs at least `M` and one spin `1/2` on a link `3 g²/8`. If the hopping amplitudes and the magnetic
couplings are small compared with `Δ`, there is a unique ground state `ψ`, with a gap that does not
depend on the volume, and `ψ` is gauge invariant.

**An arbitrary finite graph** without loops of one link. Let every vertex be an end of at most `z`
links, let every plaquette have at most `k₀` links and every link lie in at most `q` plaquettes, let
`2 √8^{k₀} |β_p| ≤ v`, `8 √2 |t_e| ≤ v`, `k = max(k₀ z, 2 z + 2)` and
`4 (k + 2) z (q + 1) e v < Δ`, with Euler's number `e`. The gap over all static charges is at least
`Δ - 4 z (q + 1) e v`, and the gap among the states without static charge of the centre of `SU(2)`,
which include all gauge-invariant states, is at least twice as large
(`LGT.SU2Lattice.Untruncated.exists_gapped_groundState_hopping`). The numbers for the hypercubic
lattice in any dimension are in `LGTLean/Examples/StaggeredSU2StrongCoupling.lean`.

**The open chain.** Let `|t_e| ≤ t₀` and `160 √2 e t₀ < Δ`. The two gaps are at least
`Δ - 32 √2 e t₀` and `2 (Δ - 32 √2 e t₀)`, for every length of the chain
(`LGT.SU2Lattice.Untruncated.exists_gapped_groundState_chain`).

**The condition `M > 0`.** For `M = 0` and `t = β = 0` every configuration of empty and doubly
occupied vertices without spin on the links has the least energy, so that there is no gap and no
unique state to expand around. Nothing is said about `M = 0` and `t ≠ 0`.

*The proof.* In the product basis the Jordan–Wigner strings are signs. Since the link variable
changes the parity of `2 j_e`, the parity of the fermion number of a vertex is given, up to a
conserved charge, by the spins of the links at the vertex; the signs are absorbed into the basis
vectors (`LGTLean/Gauge/LocalParitySign.lean`), and what remains is a system of weakly coupled
matter and links with a convergent expansion (`LGTLean/Reduction/HoppingMatter.lean`,
`LGTLean/Reduction/ClusterMatter.lean`). On the chain with the vertices in their natural order there
is no sign. Without static charge a single excitation is a vertex in the wrong singlet, with the
energy `2 |m_v| ≥ 2 Δ`, or a link of integer spin, with an energy of at least `g² ≥ 2 Δ`; this gives
the factor two.

That the fermions of an `SU(2)` gauge theory can be eliminated by signs that depend on the fluxes is
due to E. Zohar and J. I. Cirac, arXiv:1805.05347. The spectrum of the theory on the chain was
computed with matrix product states by M. C. Bañuls, K. Cichy, J. I. Cirac, K. Jansen and S. Kühn,
arXiv:1707.06434. The theorems on the gap are the library's own; they are not stated in these
sources, and the constants are not optimal.

**Not claimed.** Nothing is said about hopping amplitudes of the order of `M` or `g²`, about weak
coupling or about the continuum limit. The gap among the gauge-invariant states is bounded below,
not computed; for example it is `2 M` for `t = 0` on the chain with masses `± M`.

## Main definitions

* `LGT.SU2Lattice.Untruncated.seaState` — the state of least mass energy.
* `LGT.SU2Lattice.Untruncated.chainHamiltonian` — the Hamiltonian on the open chain.

## Main results

* `LGT.SU2Lattice.Untruncated.isWeaklyCoupledMatter` — the theory is weakly coupled matter and
  links.
* `LGT.SU2Lattice.Untruncated.exists_gapped_groundState_of_isLocalSign` — the ground state and its
  gap on a finite graph, for given local signs.
* `LGT.SU2Lattice.Untruncated.exists_gapped_groundState_hopping` — **the gap on an arbitrary graph,
  uniformly in the volume**.
* `LGT.SU2Lattice.Untruncated.exists_gapped_groundState_chain` — **the gap on the open chain,
  uniformly in its length**.
* `LGT.SU2Lattice.Untruncated.le_energy_of_gauge` — the gap among the gauge-invariant states.
* `LGT.SU2Lattice.Untruncated.mem_staticSector_of_gauge` — the gauge-invariant states have no static
  charge of the centre.
-/

open ManyBody Matrix
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps FluxTail GaugeSystem
open SU2Fermion (siteBasis siteOccupation)

/-! ### The columns of the fermion operators -/

section Matter

theorem sum_norm_repr_c_le (i : Fin 2) (y : Unit ⊕ Fin 2 ⊕ Unit) :
    ∑ y' ∈ (siteBasis.repr (FermionFock.c i (siteBasis y))).support,
      ‖siteBasis.repr (FermionFock.c i (siteBasis y)) y'‖ ≤ 1 := by
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases y with _ | j | _
  · simp [Finsupp.single_apply]
  · fin_cases i <;> fin_cases j <;> simp [Finsupp.single_apply]
  · fin_cases i <;> simp [Fin.sum_univ_two, SU2Half.ε, Finsupp.single_apply]

theorem sum_norm_repr_cdag_le (i : Fin 2) (y : Unit ⊕ Fin 2 ⊕ Unit) :
    ∑ y' ∈ (siteBasis.repr (FermionFock.cdag i (siteBasis y))).support,
      ‖siteBasis.repr (FermionFock.cdag i (siteBasis y)) y'‖ ≤ 1 := by
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases y with _ | j | _
  · fin_cases i <;> simp [Finsupp.single_apply]
  · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, SU2Half.ε, Finsupp.single_apply]
  · fin_cases i <;> simp [Finsupp.single_apply]

variable {V : Type*}

/-- **The state of least mass energy**: every vertex of negative mass is doubly occupied, every
other vertex is empty. For staggered masses `m_v = ± M` this is the filled Dirac sea. -/
def seaState (m : V → ℝ) : V → Unit ⊕ Fin 2 ⊕ Unit :=
  fun v ↦ if m v < 0 then .inr (.inr ()) else .inl ()

theorem isSinglet_seaState (m : V → ℝ) (v : V) : IsSinglet (seaState m v) := fun i ↦ by
  rw [seaState]
  split_ifs <;> simp

/-- The mass energy of a vertex above its least value. -/
def excessMass (m : V → ℝ) (v : V) (y : Unit ⊕ Fin 2 ⊕ Unit) : ℝ :=
  m v * siteOccupation y - m v * siteOccupation (seaState m v)

theorem excessMass_eq (m : V → ℝ) (v : V) (y : Unit ⊕ Fin 2 ⊕ Unit) :
    excessMass m v y = |m v| * |(siteOccupation y : ℝ) - siteOccupation (seaState m v)| := by
  rw [excessMass, seaState]
  split_ifs with h
  · rw [abs_of_neg h]
    rcases y with _ | _ | _ <;> norm_num [siteOccupation]
    ring
  · rw [abs_of_nonneg (not_lt.1 h)]
    rcases y with _ | _ | _ <;> norm_num [siteOccupation]

theorem excessMass_nonneg (m : V → ℝ) (v : V) (y : Unit ⊕ Fin 2 ⊕ Unit) : 0 ≤ excessMass m v y := by
  rw [excessMass_eq]
  positivity

/-- A vertex that is not in its state of least mass energy costs at least the mass. -/
theorem abs_le_excessMass (m : V → ℝ) {v : V} {y : Unit ⊕ Fin 2 ⊕ Unit} (hy : y ≠ seaState m v) :
    |m v| ≤ excessMass m v y := by
  rw [excessMass_eq]
  refine le_mul_of_one_le_right (abs_nonneg _) ?_
  revert hy
  rw [seaState]
  split_ifs <;> rcases y with _ | _ | _ <;> norm_num [siteOccupation]

/-- A vertex in the wrong singlet costs at least twice the mass. -/
theorem two_mul_abs_le_excessMass (m : V → ℝ) {v : V} {y : Unit ⊕ Fin 2 ⊕ Unit}
    (hy : y ≠ seaState m v) (hy' : (siteOccupation y : ZMod 2) = 0) :
    2 * |m v| ≤ excessMass m v y := by
  rw [excessMass_eq, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  revert hy hy'
  rw [seaState]
  split_ifs <;> rcases y with _ | _ | _ <;> norm_num [siteOccupation]

end Matter

/-! ### The electric energy of a link -/

theorem one_le_fst_of_ne {z : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)} (hz : z ≠ ⟨0, 0, 0⟩) :
    1 ≤ z.1 := by
  by_contra h2
  refine hz ?_
  obtain ⟨K, a, a'⟩ := z
  obtain rfl : K = 0 := by
    dsimp only at h2
    omega
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero a']

/-- A link of spin `1/2` or more costs at least `3 g²/8`. -/
theorem le_electric {g2 : ℝ} (hg : 0 < g2) {z : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)}
    (hz : 1 ≤ z.1) : 3 * g2 / 8 ≤ g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1)) := by
  have h2 : (1 : ℝ) ≤ z.1 := by exact_mod_cast hz
  have h3 : (3 : ℝ) / 4 ≤ (z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1) := by nlinarith
  nlinarith

/-- A link of spin one or more costs at least `g²`. -/
theorem le_electric_of_two_le {g2 : ℝ} (hg : 0 < g2) {z : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)}
    (hz : 2 ≤ z.1) : g2 ≤ g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1)) := by
  have h2 : (2 : ℝ) ≤ z.1 := by exact_mod_cast hz
  have h3 : (2 : ℝ) ≤ (z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1) := by nlinarith
  nlinarith

/-- Every finite set of states of a link is contained in one of the sets `2 j ≤ K₀`. -/
theorem exists_subset_spin_le (F : Finset (Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    ∃ F', F ⊆ F' ∧ ∃ K₀ : ℕ, ∀ z, z ∈ F' ↔ z.1 ≤ K₀ := by
  refine ⟨(Finset.range (F.sup (fun z ↦ z.1) + 1)).sigma fun K ↦ Finset.univ, fun z hz ↦ ?_,
    F.sup fun z ↦ z.1, fun z ↦ ?_⟩
  · rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨Finset.le_sup (f := fun z : Σ K : ℕ, Fin (K + 1) × Fin (K + 1) ↦ z.1) hz,
      Finset.mem_univ _⟩
  · rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, and_iff_left (Finset.mem_univ _)]

/-- The link variable changes the parity of `2 j`. -/
theorem odd_sub_of_repr_U_ne_zero {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
    {hD : ∀ g, (D g).det = 1} {i i' : Fin 2} {z z' : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)}
    (h : linkBasis.repr ((normCoupling D hD).U i i' (linkBasis z)) z' ≠ 0) :
    Odd ((z'.1 : ℤ) - z.1) := by
  rw [← ZMod.intCast_eq_one_iff_odd]
  push_cast
  rw [cast_eq_of_repr_U_ne_zero h, add_sub_cancel_left]

/-! ### The static charge -/

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}

omit [DecidableEq E] in
/-- The configurations whose charge of the centre is that of the state of least mass energy are
those without static charge of the centre. -/
theorem parityCharge_eq_zero_iff [Fintype V] {m : V → ℝ}
    {x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))} :
    parityCharge Λ (fun y ↦ (siteOccupation y : ℤ)) (fun z ↦ (z.1 : ℤ)) (seaState m) x = 0 ↔
      x ∈ staticSector Λ 0 ⊤ := by
  have h1 : ∀ v, (siteOccupation (seaState m v) : ZMod 2) = 0 := fun v ↦ by
    rw [seaState]
    split_ifs
    · simp only [siteOccupation, Sum.elim_inr]
      rfl
    · simp [siteOccupation]
  have h2 : ∀ a b : ZMod 2, a - 0 - b = b + a := by decide
  have h3 : ∀ v, parityCharge Λ (fun y ↦ (siteOccupation y : ℤ)) (fun z ↦ (z.1 : ℤ)) (seaState m) x
      v = centreCharge Λ x.2 v + siteOccupation (x.1 v) := fun v ↦ by
    rw [parityCharge, centreCharge]
    simp only [Lattice.divergence]
    push_cast
    rw [h1, h2]
  rw [staticSector, Set.mem_ofPred_eq, spinCutoff_top, and_iff_right (Set.mem_univ x), funext_iff]
  exact forall_congr' fun v ↦ by rw [h3]

variable [LinearOrder V] [Fintype V] {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}
  {β : P → ℂ} {g2 M : ℝ} {m : V → ℝ} {t : E → ℂ}

omit [LinearOrder V] in
/-- **A single excitation without static charge costs twice the least energy**: one vertex in the
wrong singlet costs twice its mass, and one link has at least spin one. -/
theorem two_mul_min_le_of_excitationNumber_eq_one (hg : 0 < g2) (hm : ∀ v, M ≤ |m v|)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    {x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (hx : x ∈ staticSector Λ 0 ⊤) (hN : excitationNumber (seaState m) ⟨0, 0, 0⟩ x = 1) :
    2 * min M (3 * g2 / 8) ≤ ∑ v, excessMass m v (x.1 v) +
      ∑ e, g2 / 2 * (((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1)) := by
  have h1 : 0 ≤ ∑ v, excessMass m v (x.1 v) := Finset.sum_nonneg fun v _ ↦ excessMass_nonneg m v _
  have h2 : ∀ e, 0 ≤ g2 / 2 * (((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1)) := fun e ↦ by
    positivity
  have h2' := Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) ↦ h2 e
  rw [excitationNumber, Nat.add_eq_one_iff] at hN
  rcases hN with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · -- one link is excited
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 h4
    have he' : x.2 e ≠ ⟨0, 0, 0⟩ := by
      have h5 := Finset.mem_singleton_self e
      rw [← he, Finset.mem_filter] at h5
      exact h5.2
    have h5 : (fun f ↦ ((x.2 f).1 : ZMod 2)) = Pi.single e ((x.2 e).1 : ZMod 2) := by
      funext f
      by_cases hf : f = e
      · rw [hf, Pi.single_eq_same]
      · have h6 : x.2 f = ⟨0, 0, 0⟩ := by
          by_contra h6
          exact hf (Finset.mem_singleton.1 (he ▸ Finset.mem_filter.2 ⟨Finset.mem_univ f, h6⟩))
        rw [Pi.single_eq_of_ne hf, h6, Nat.cast_zero]
    have h6 := hx.2 (Λ.src e)
    have h7 : x.1 (Λ.src e) = seaState m (Λ.src e) := by
      by_contra h7
      exact Finset.notMem_empty _ (Finset.card_eq_zero.1 h3 ▸
        Finset.mem_filter.2 ⟨Finset.mem_univ (Λ.src e), h7⟩)
    have h8 : (siteOccupation (x.1 (Λ.src e)) : ZMod 2) = 0 := by
      rw [h7, seaState]
      split_ifs
      · simp only [siteOccupation, Sum.elim_inr]
        rfl
      · simp [siteOccupation]
    rw [centreCharge, h5, Lattice.divergence_single, ite_eq_left rfl,
      ite_eq_right (hloop e).symm, sub_zero, h8, add_zero, Pi.zero_apply,
      ZMod.natCast_eq_zero_iff_even] at h6
    have h9 : 2 ≤ (x.2 e).1 := by
      have := one_le_fst_of_ne he'
      obtain ⟨r, hr⟩ := h6
      omega
    have h10 := Finset.single_le_sum (f := fun e ↦
      g2 / 2 * (((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1))) (fun e _ ↦ h2 e)
        (Finset.mem_univ e)
    have h11 := le_electric_of_two_le hg h9
    have h12 := min_le_right M (3 * g2 / 8)
    linarith
  · -- one vertex is excited
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h3
    have hw' : x.1 w ≠ seaState m w := by
      have h5 := Finset.mem_singleton_self w
      rw [← hw, Finset.mem_filter] at h5
      exact h5.2
    have h5 : (fun f ↦ ((x.2 f).1 : ZMod 2)) = fun _ ↦ 0 := funext fun f ↦ by
      have h6 : x.2 f = ⟨0, 0, 0⟩ := by
        by_contra h6
        exact Finset.notMem_empty _ (Finset.card_eq_zero.1 h4 ▸
          Finset.mem_filter.2 ⟨Finset.mem_univ f, h6⟩)
      rw [h6, Nat.cast_zero]
    have h6 := hx.2 w
    rw [centreCharge, h5, show Λ.divergence (fun _ : E ↦ (0 : ZMod 2)) w = 0 from
      Lattice.divergence_zero w, zero_add, Pi.zero_apply] at h6
    have h7 := two_mul_abs_le_excessMass m hw' h6
    have h8 := Finset.single_le_sum (f := fun v ↦ excessMass m v (x.1 v))
      (fun v _ ↦ excessMass_nonneg m v _) (Finset.mem_univ w)
    have h9 := min_le_left M (3 * g2 / 8)
    have h10 := hm w
    linarith

omit [LinearOrder V] in
/-- **Gauss' law for the centre**: the gauge-invariant states have no static charge of the centre,
if the group contains an element that acts as `-1`, as `SU(2)` does. -/
theorem mem_staticSector_of_gauge {z : G} (hz : D z = -1)
    {Ψ : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hΨ : ∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
      Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ψ = Ψ)
    {s : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (hs : (configBasis V E).repr Ψ s ≠ 0) : s ∈ staticSector Λ 0 ⊤ := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  exact ⟨by rw [spinCutoff_top]; exact Set.mem_univ s, fun v ↦ by
    rw [centreCharge_eq_siteOccupation hz hΨ hs v, h2, Pi.zero_apply]⟩

/-- **The gap among the gauge-invariant states** from the gap among the states without static
charge of the centre, relative to the least energy over all static charges. -/
theorem le_energy_of_gauge {z : G} (hz : D z = -1) {κ κ' : ℝ}
    {ψ : ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}
    (h : IsGappedGroundStateIn (configBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t)
      Set.univ κ ψ)
    (h' : IsGappedGroundStateIn (configBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t)
      (staticSector Λ 0 ⊤) κ' ψ)
    {Ψ : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hΨ : ∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
      Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ψ = Ψ)
    (h0 : ⟪ψ, toL2 (configBasis V E) Ψ⟫_ℂ = 0) :
    (groundEnergy D hD Λ plaq β g2 m t Set.univ + κ') * (basisInner (configBasis V E) Ψ Ψ).re ≤
      (basisInner (configBasis V E) Ψ (hermitianHamiltonian D hD Λ plaq β g2 m t Ψ)).re := by
  rw [groundEnergy, h.groundEnergyOn_eq h']
  exact h'.gap Ψ (fun x hx ↦ mem_staticSector_of_gauge hz hΨ hx) h0

/-! ### The theory with hopping fermions as a weakly coupled system -/

section Gap

variable {θ : (V → ℤ) → (E → ℤ) → ℂ} {N : P ⊕ E → Finset E} {k₀ k n : ℕ} {β₀ t₀ v : ℝ}

/-- **`SU(2)` lattice gauge theory with hopping fermions at strong coupling and large mass is weakly
coupled**, for given signs `θ` that make the signs of the terms local. -/
theorem isWeaklyCoupledMatter (hg : 0 < g2) (hM : 0 < M) (hm : ∀ v, M ≤ |m v|)
    (hθ : Λ.IsLocalSign (fun p ↦ (plaq p).2.links) θ N) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hp : ∀ p, 0 < (plaq p).2.length) (hpk : ∀ p, (plaq p).2.length ≤ k₀) (hβ₀ : 0 ≤ β₀)
    (hβ : ∀ p, ‖β p‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀) (hv : 2 * √8 ^ k₀ * β₀ ≤ v)
    (hv' : 8 * √2 * t₀ ≤ v) (hk : ∀ p, ((plaq p).2.links ∪ N (.inl p)).card ≤ k)
    (hk' : ∀ e, 2 + ({e} ∪ N (.inr e)).card ≤ k) (hk₀ : 0 < k)
    (hn : ∀ w, (Finset.univ.filter fun e ↦ Λ.src e = w ∨ Λ.dst e = w).card ≤ n)
    (hn' : ∀ f, (Finset.univ.filter fun i ↦ f ∈ linkSupport plaq i ∪ N i).card ≤ n)
    (hsmall : 2 * (k + 2) * Real.exp 1 * n * v < min M (3 * g2 / 8)) :
    IsWeaklyCoupledMatter (configBasis V E)
      ((RepBasis.system D (normCoupling D hD) Λ).interactionOp (fun _ ↦ FermionFock.parity)
        plaq β t)
      (fun x ↦ θ (fun w ↦ (siteOccupation (x.1 w) : ℤ)) fun e ↦ ((x.2 e).1 : ℤ))
      (Sum.elim (fun _ ↦ ∅) fun e ↦ {Λ.src e, Λ.dst e}) (fun i ↦ linkSupport plaq i ∪ N i)
      (excessMass m) (fun z ↦ g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1)))
      (parityCharge Λ (fun y ↦ (siteOccupation y : ℤ)) (fun z ↦ (z.1 : ℤ)) (seaState m))
      (seaState m) ⟨0, 0, 0⟩ v (min M (3 * g2 / 8)) n k := by
  refine (isUniformTheory (D := D) (hD := hD) Λ).isWeaklyCoupledMatter
    (occ := fun y ↦ (siteOccupation y : ℤ)) (par := fun z ↦ (z.1 : ℤ)) (c := √2)
    (fun y ↦ by rw [siteSign_eq, zpow_natCast]) (fun i j z z' hz ↦ ?_) (by simp) hθ hloop
    (by rw [two_mul_sqrt_two]; exact Real.one_le_sqrt.2 (by norm_num))
    (fun i j ↦
      ((isColumnBounded_normCoupling_U hD i j).mono five_div_four_le_sqrt_two).coeffNorm_le)
    (fun i j ↦
      ((isColumnBounded_normCoupling_Urev hD i j).mono five_div_four_le_sqrt_two).coeffNorm_le)
    sum_norm_repr_c_le sum_norm_repr_cdag_le (lt_min hM (by positivity))
    (fun w ↦ sub_self _) (fun w y hy ↦ ?_) (by simp) (fun z hz ↦ ?_) hp hpk hβ₀ hβ ht
    (by rwa [two_mul_sqrt_two]) (le_of_eq_of_le ?_ hv') hk hk' hk₀ hn hn' hsmall
  · exact odd_sub_of_repr_U_ne_zero hz
  · exact (min_le_left _ _).trans ((hm w).trans (abs_le_excessMass m hy))
  · exact (min_le_right _ _).trans (le_electric hg (one_le_fst_of_ne hz))
  · rw [Fintype.card_fin]
    push_cast
    ring

/-- **The ground state of `SU(2)` lattice gauge theory with hopping fermions**, for given signs `θ`
that make the signs of the terms local. With `Δ = min(M, 3 g²/8)`, one function `ψ` is the ground
state over all static charges, with the gap `Δ - 2 e n v`, and the ground state among the states
without static charge of the centre, with the gap `2 (Δ - 2 e n v)`, and `ψ` is gauge invariant. -/
theorem exists_gapped_groundState_of_isLocalSign (hg : 0 < g2) (hM : 0 < M) (hm : ∀ v, M ≤ |m v|)
    (hθ : Λ.IsLocalSign (fun p ↦ (plaq p).2.links) θ N) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hp : ∀ p, 0 < (plaq p).2.length) (hpk : ∀ p, (plaq p).2.length ≤ k₀) (hβ₀ : 0 ≤ β₀)
    (hβ : ∀ p, ‖β p‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀) (hv : 2 * √8 ^ k₀ * β₀ ≤ v)
    (hv' : 8 * √2 * t₀ ≤ v) (hk : ∀ p, ((plaq p).2.links ∪ N (.inl p)).card ≤ k)
    (hk' : ∀ e, 2 + ({e} ∪ N (.inr e)).card ≤ k) (hk₀ : 0 < k)
    (hn : ∀ w, (Finset.univ.filter fun e ↦ Λ.src e = w ∨ Λ.dst e = w).card ≤ n)
    (hn' : ∀ f, (Finset.univ.filter fun i ↦ f ∈ linkSupport plaq i ∪ N i).card ≤ n)
    (hsmall : 2 * (k + 2) * Real.exp 1 * n * v < min M (3 * g2 / 8))
    (hU : ∀ g, (D g)ᴴ * D g = 1) :
    ∃ ψ, IsGappedGroundStateIn (configBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t)
        Set.univ (min M (3 * g2 / 8) - 2 * Real.exp 1 * n * v) ψ ∧
      IsGappedGroundStateIn (configBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t)
        (staticSector Λ 0 ⊤) (2 * (min M (3 * g2 / 8) - 2 * Real.exp 1 * n * v)) ψ ∧
      ∀ g, extendL2 (configBasis V E) ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) ψ = ψ := by
  obtain rfl : ‹DecidableEq V› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have h := isWeaklyCoupledMatter (D := D) (hD := hD) hg hM hm hθ hloop hp hpk hβ₀ hβ ht hv hv' hk
    hk' hk₀ hn hn' hsmall
  have hH : hermitianHamiltonian D hD Λ plaq β g2 m t = diagOp (configBasis V E) (diagEnergy g2 m) +
      ∑ i, (RepBasis.system D (normCoupling D hD) Λ).interactionOp (fun _ ↦ FermionFock.parity)
        plaq β t i := hermitianHamiltonian_eq_add_sum
  have hd : ∀ x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)),
      diagEnergy g2 m x = ∑ v, m v * siteOccupation (seaState m v) +
        (∑ v, excessMass m v (x.1 v) +
          ∑ e, g2 / 2 * (((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1))) := fun x ↦ by
    rw [diagEnergy_eq]
    simp only [excessMass, Finset.sum_sub_distrib]
    ring
  have hs := h.sub_pos
  obtain ⟨ψ, h1, h2⟩ := h.exists_isGappedGroundStateIn hd (finite_setOf_electric_le hg)
    (mul_pos two_pos hs) fun x hx hx0 ↦ by
      rw [parityCharge_eq_zero_iff] at hx0
      have h3 := IsWeaklyCoupledMatter.one_le_excitationNumber hx
      rcases h3.eq_or_lt with h4 | h4
      · have h5 := two_mul_min_le_of_excitationNumber_eq_one hg hm hloop hx0 h4.symm
        have h6 : 0 ≤ 2 * Real.exp 1 * n * v :=
          mul_nonneg (mul_nonneg (by positivity) n.cast_nonneg) h.zero_le
        rw [← h4, Nat.cast_one]
        linarith
      · exact_mod_cast h.mul_sub_le h4
  refine ⟨ψ, hH ▸ h1, ?_, fun g ↦ ?_⟩
  · have h3 : {x | parityCharge Λ (fun y ↦ (siteOccupation y : ℤ))
        (fun z : Σ K : ℕ, Fin (K + 1) × Fin (K + 1) ↦ (z.1 : ℤ)) (seaState m) x = 0} =
          staticSector Λ 0 ⊤ := Set.ext fun x ↦ parityCharge_eq_zero_iff
    rw [h3] at h2
    exact hH ▸ h2
  · refine h.extend_eq_of_isGappedGroundStateIn hd exists_subset_spin_le _
      (by rw [← map_inv]; exact isAdjoint_gauge hU g) ?_
      (fun y ↦ repr_gauge_vacuum g (isSinglet_seaState m) y) (fun F hF x x' hx e ↦ ?_) h1
    · rw [← hH]
      exact commute_gauge_hamiltonian _ _ _ _ _ _ _ _ _ _
    · obtain ⟨K₀, hK⟩ := hF
      rw [hK, hK, fst_eq_of_repr_gauge_ne_zero hx e]

end Gap

/-! ### An arbitrary graph -/

/-- **`SU(2)` lattice gauge theory with hopping fermions at strong coupling and large mass on an
arbitrary finite graph** without loops of one link: a unique gauge-invariant ground state and a gap,
uniformly in the volume and without truncation of the links. Let every vertex be an end of at most
`z` links, let every link lie in at most `q` plaquettes, of at least one and at most `k₀` links, let
`|m_v| ≥ M > 0`, `2 √8^{k₀} |β_p| ≤ v` and `8 √2 |t_e| ≤ v`. If `4 (k + 2) z (q + 1) e v < Δ` with
`k = max(k₀ z, 2 z + 2)` and `Δ = min(M, 3 g²/8)`, the gap over all static charges is at least
`Δ - 4 z (q + 1) e v`, and that among the states without static charge of the centre is at least
twice as large. -/
theorem exists_gapped_groundState_hopping (hg : 0 < g2) (hM : 0 < M) (hm : ∀ v, M ≤ |m v|)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {z q k₀ k : ℕ}
    (hz : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ z)
    (hp : ∀ p, 0 < (plaq p).2.length) (hpk : ∀ p, (plaq p).2.length ≤ k₀)
    (hq : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ q) (hk : k₀ * z ≤ k)
    (hk' : 2 * z + 2 ≤ k) {v : ℝ} (hv₀ : 0 ≤ v) (hβ : ∀ p, 2 * √8 ^ k₀ * ‖β p‖ ≤ v)
    (ht : ∀ e, 8 * √2 * ‖t e‖ ≤ v)
    (hsmall : 4 * (k + 2) * (z * (q + 1)) * Real.exp 1 * v < min M (3 * g2 / 8))
    (hU : ∀ g, (D g)ᴴ * D g = 1) :
    ∃ ψ, IsGappedGroundStateIn (configBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t)
        Set.univ (min M (3 * g2 / 8) - 4 * (z * (q + 1)) * Real.exp 1 * v) ψ ∧
      IsGappedGroundStateIn (configBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t)
        (staticSector Λ 0 ⊤)
        (2 * (min M (3 * g2 / 8) - 4 * (z * (q + 1)) * Real.exp 1 * v)) ψ ∧
      ∀ g, extendL2 (configBasis V E) ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) ψ = ψ := by
  obtain rfl : ‹DecidableEq V› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have hsupp : ∀ i : P ⊕ E, linkSupport plaq i ∪ Λ.touching (linkSupport plaq i) =
      Λ.touching (linkSupport plaq i) := fun i ↦
    Finset.union_eq_right.2 (Lattice.subset_touching _)
  have h8 : 0 < 2 * √8 ^ k₀ := by positivity
  have h2 : 0 < 8 * √2 := by positivity
  have h := exists_gapped_groundState_of_isLocalSign (D := D) (hD := hD) (Λ := Λ) (plaq := plaq)
    (β := β) (t := t) (k₀ := k₀) (k := k) (n := 2 * z * (q + 1)) (β₀ := v / (2 * √8 ^ k₀))
    (t₀ := v / (8 * √2)) (v := v) hg hM hm
    (Λ.isLocalSign_paritySign (r := fun e ↦ (Fintype.equivFin E e : ℕ))
      (Fin.val_injective.comp (Fintype.equivFin E).injective) _) hloop hp hpk (by positivity)
    (fun p ↦ by rw [le_div_iff₀ h8, mul_comm]; exact hβ p)
    (fun e ↦ by rw [le_div_iff₀ h2, mul_comm]; exact ht e) (mul_div_cancel₀ _ h8.ne').le
    (mul_div_cancel₀ _ h2.ne').le (fun p ↦ ?_) (fun e ↦ ?_) (by omega) (fun w ↦ (hz w).trans ?_)
    (fun f ↦ ?_) (by push_cast; linarith) hU
  · have h1 : 2 * Real.exp 1 * (2 * z * (q + 1) : ℕ) * v = 4 * (z * (q + 1)) * Real.exp 1 * v := by
      push_cast
      ring
    rw [h1] at h
    exact h
  · refine le_of_eq_of_le (congrArg Finset.card (hsupp (.inl p))) ?_
    exact (Lattice.card_touching_links_le hz (plaq p).2 (hp p)).trans
      ((Nat.mul_le_mul_right z (hpk p)).trans hk)
  · have h3 := Lattice.card_touching_singleton_le hz e
    have h4 : ({e} ∪ Λ.touching {e}).card = (Λ.touching {e}).card :=
      congrArg Finset.card (hsupp (.inr e))
    change 2 + ({e} ∪ Λ.touching {e}).card ≤ k
    omega
  · nlinarith
  · refine le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_))
      (Lattice.card_filter_mem_touching_le hz hq f)
    exact iff_of_eq (congrArg (f ∈ ·) (hsupp i))

/-! ### The open chain -/

section Chain

open Schwinger

variable {L : ℕ} {m : Fin (L + 1) → ℝ} {t : Fin L → ℂ} {t₀ : ℝ}

variable (D hD) in
/-- **The Hamiltonian of `SU(2)` lattice gauge theory with fermions in one space dimension**, on the
open chain with the vertices `0, …, L`:
`H = (g²/2) Σ_e j_e (j_e + 1) + Σ_v m_v n_v + Σ_e (t_e ψ†_e U_e ψ_{e+1} + h.c.)`. -/
def chainHamiltonian (g2 : ℝ) (m : Fin (L + 1) → ℝ) (t : Fin L → ℂ) :
    Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) (Fin (L + 1)) (Fin L)) :=
  hermitianHamiltonian D hD (chain L) (P := Empty) Empty.elim Empty.elim g2 m t

theorem card_filter_chain_le (w : Fin (L + 1)) :
    (Finset.univ.filter fun e ↦ (chain L).src e = w ∨ (chain L).dst e = w).card ≤ 2 := by
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans (add_le_add (Finset.card_le_one.2 fun e he f hf ↦ ?_)
    (Finset.card_le_one.2 fun e he f hf ↦ ?_))
  · exact Fin.castSucc_injective _
      ((Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 hf).2.symm)
  · exact Fin.succ_injective _ ((Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 hf).2.symm)

/-- **`SU(2)` lattice gauge theory with hopping fermions in one space dimension has a unique ground
state and a gap, uniformly in the length of the chain**, without truncation of the links. Let
`|m_v| ≥ M > 0` for all vertices, for instance staggered masses `m_v = (-1)^v M`, let
`|t_e| ≤ t₀` for all links, and let `160 √2 e t₀ < Δ = min(M, 3 g²/8)`. There is a gauge-invariant
`ψ` that is the ground state over all static charges, with the gap `Δ - 32 √2 e t₀`, and the ground
state among the states without static charge of the centre, with the gap `2 (Δ - 32 √2 e t₀)`. The
gauge-invariant states have no static charge
(`LGT.SU2Lattice.Untruncated.mem_staticSector_of_gauge`). -/
theorem exists_gapped_groundState_chain (hg : 0 < g2) (hM : 0 < M) (hm : ∀ v, M ≤ |m v|)
    (ht₀ : 0 ≤ t₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
    (hsmall : 160 * √2 * Real.exp 1 * t₀ < min M (3 * g2 / 8)) (hU : ∀ g, (D g)ᴴ * D g = 1) :
    ∃ ψ, IsGappedGroundStateIn (configBasis _ _) (chainHamiltonian D hD g2 m t) Set.univ
        (min M (3 * g2 / 8) - 32 * √2 * Real.exp 1 * t₀) ψ ∧
      IsGappedGroundStateIn (configBasis _ _) (chainHamiltonian D hD g2 m t)
        (staticSector (chain L) 0 ⊤) (2 * (min M (3 * g2 / 8) - 32 * √2 * Real.exp 1 * t₀)) ψ ∧
      ∀ g, extendL2 (configBasis _ _) ((RepBasis.system D (normCoupling D hD) (chain L)).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) _ _)) ψ = ψ := by
  have h := exists_gapped_groundState_of_isLocalSign (D := D) (hD := hD) (Λ := chain L)
    (P := Empty) (plaq := Empty.elim) (β := Empty.elim) (t := t) (k₀ := 0) (k := 3) (n := 2)
    (β₀ := 0) (v := 8 * √2 * t₀) hg hM hm
    (Lattice.isLocalSign_one (fun e ↦ Or.inl ⟨Fin.castSucc_lt_succ, fun c h1 h2 ↦ by
      rw [Fin.lt_def] at h1 h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega⟩) _)
    chain_src_ne_dst (fun p ↦ p.elim) (fun p ↦ p.elim) le_rfl (fun p ↦ p.elim) ht
    (by rw [mul_zero]; positivity) le_rfl (fun p ↦ p.elim) (fun e ↦ by simp) (by norm_num)
    card_filter_chain_le (fun f ↦ ?_) (by push_cast; linarith) hU
  · have h1 : 2 * Real.exp 1 * (2 : ℕ) * (8 * √2 * t₀) = 32 * √2 * Real.exp 1 * t₀ := by
      push_cast
      ring
    rw [h1] at h
    exact h
  · refine (Finset.card_le_one.2 fun i hi j hj ↦ ?_).trans one_le_two
    rcases i with p | e
    · exact p.elim
    rcases j with p | e'
    · exact p.elim
    have h1 := (Finset.mem_filter.1 hi).2
    have h2 := (Finset.mem_filter.1 hj).2
    simp only [linkSupport, Sum.elim_inr, Finset.union_empty, Finset.mem_singleton] at h1 h2
    rw [← h1, ← h2]

end Chain

end Untruncated

end SU2Lattice

end LGT
