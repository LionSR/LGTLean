/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpenPathDistance
import LGTLean.Gauge.Lattices.HypercubicOpenSquareCount
import LGTLean.Models.SU2Lattice.FluxTubeMinimal
import LGTLean.Models.SU2Lattice.InfiniteVolume
import LGTLean.Models.SU2Lattice.LinkBound
import LGTLean.Reduction.StaticCharges

/-!
# Confinement of half-integer static charges in `SU(2)` lattice gauge theory at strong coupling

The Hamiltonian is that of Kogut and Susskind on an arbitrary finite lattice,
`H = (g²/2) Σ_e j_e (j_e + 1) + Σ_p (β_p tr W_p + h.c.) + Σ_v m_v n_v`,
with all spins `j_e` on the links and two-component fermions at the vertices that do not hop
(`t = 0`), so that their occupations `n_v` are conserved and the fermions are static sources.
Every loop `p` has at most `k` links, every link lies in at most `n` of the loops, and
`|β_p| ≤ β₀`. The masses `m_v` are arbitrary.

**The charge.** The centre `±1` of `SU(2)` commutes with the traces of the Wilson loops. The charge
of the centre at the vertex `v` is the parity of `Σ_e 2 j_e`, the sum over the links at `v`
(`LGT.SU2Lattice.Untruncated.centreCharge`); `H` conserves it. By Gauss' law it is one exactly at
the vertices with a static charge of half-integer spin. The estimates below use only this
`ℤ/2`-valued charge and no other part of Gauss' law; they hold for every state with the given
charge of the centre, hence for the gauge-invariant states with static charges of the given
parities (`LGT.SU2Lattice.Untruncated.mem_centreSector_of_gauge` for fermions as sources).

**The result.** Let `32 (k + 2) e n √8^k β₀ < 3 g²`, `e` Euler's number, and put
`κ = 3 g²/8 - 4 e n √8^k β₀ > 0`. Let `E₀` be the least energy over all static charges. The energy
of every state with the charge `q` of the centre is at least `E₀ + κ N(q)`, `N(q)` the least
number of links in a set with the boundary `q` modulo two. If `q` is one at `x` and `y` and zero at
all other vertices, the energy is at least `E₀ + κ (ϕ(y) - ϕ(x))` for every function `ϕ` that
changes by at most one along a link. On the open hypercubic lattice `(Fin L)^d` with one coupling
`β` for all plaquettes, `n = 2 (d - 1)` and `k = 4`, this is

`E ≥ E₀ + (3 g²/8 - 512 e (d - 1) |β|) Σ_i |x_i - y_i|` for `8192 e (d - 1) |β| < g²`,

for all `L`, all dimensions `d` and any distance: **a linear potential, with a string tension not
less than `3 g²/8 - 512 e (d - 1) |β|`**. Neither the size of the lattice nor a bound on the spins
enters, and the statements hold equally for the theory truncated to `2 j_e ≤ M`, `M ≤ ∞`, with the
ground state energy of the truncated theory. The least energy `E₀` over all static charges is that
of the vacuum: it is attained, or approached for `M = ∞`, by gauge-invariant states without charges
(`LGTLean/Models/SU2Lattice/StrongCouplingGroundState.lean`), so that `E - E₀` is the energy of
the two charges.

*The proof.* The magnetic terms have columns with sums of absolute values at most `2 √8^k β₀` in the
orthonormal basis `|j, m, m'⟩`, since those of the link variables are at most `√2`; the bound `5/4`
of `LGT.SU2Irreps.isColumnBounded_normCoupling_U` is not used in full. The convergent expansion of
`LGTLean/Reduction/ClusterEquation.lean` gives the ground state of the sector without charges and
shows that a state of charge `q` has at least the energy
`E₀ + min_l (Σ_e (g²/2) j_e (j_e + 1) - 4 e n √8^k β₀ |l|)`, the minimum over the configurations `l`
of the same charge, `|l|` the number of links with `j_e ≠ 0`. Every such link costs at least
`(g²/2)(3/4)`, and the links with half-integer spin have the boundary `q` modulo two.

Confinement of static quarks at strong coupling is due to K. G. Wilson, Phys. Rev. D 10 (1974) 2445,
and, in the Hamiltonian formulation, to J. Kogut and L. Susskind, Phys. Rev. D 11 (1975) 395, who
find the energy `(3 g²/8) |x - y|` to leading order in strong coupling. The theorems here are not
stated in these papers. The constants are not optimal.

**Not claimed.** The bounds are lower bounds; no upper bound on the potential is proved here except
for `β = 0` (`LGTLean/Models/SU2Lattice/FluxTubeMinimal.lean`). Nothing is said about static charges
of integer spin, whose charge of the centre is zero, about weak coupling, or about the continuum
limit.

## Main definitions

* `LGT.SU2Lattice.Untruncated.centreCharge` — the charge of the centre.
* `LGT.SU2Lattice.Untruncated.centreSector` — the configurations with a given charge of the centre
  and a bound on the spins.

## Main results

* `LGT.SU2Lattice.Untruncated.isWeaklyCoupled` — the theory is weakly coupled in the sense of
  `LGT.IsWeaklyCoupled`, uniformly in the volume.
* `LGT.SU2Lattice.Untruncated.groundEnergy_centreSector_zero` — the lowest energy has no
  half-integer charges.
* `LGT.SU2Lattice.Untruncated.add_mul_card_le_energy` — **the energy of a charge of the centre**.
* `LGT.SU2Lattice.Untruncated.add_mul_sub_le_energy` — **the linear potential** on a general
  lattice.
* `LGT.SU2Lattice.Untruncated.add_mul_sub_le_energy_of_gauge` — the same for gauge-invariant states
  with two static fermions.
* `LGT.SU2Lattice.Untruncated.add_mul_sumDist_le_energy`,
  `LGT.SU2Lattice.Untruncated.add_mul_sumDist_le_energy_of_gauge` — the same on the hypercubic
  lattice in any dimension.
-/

open ManyBody Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps FluxTail GaugeSystem
open SU2Fermion (siteBasis siteOccupation)

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}

/-! ### The charge of the centre -/

variable (Λ) in
/-- **The charge of the centre of `SU(2)`** of a configuration of the links: the parity of the sum
of `2 j_e` over the links `e` at the vertex, written as a divergence with values in `ℤ/2`, where
signs do not matter. By Gauss' law it is one at the vertices with a static charge of half-integer
spin and zero at all others. -/
def centreCharge (l : E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) : V → ZMod 2 :=
  Λ.divergence fun e ↦ ((l e).1 : ZMod 2)

variable (Λ) in
/-- The configurations with the charge `q` of the centre and the spins `2 j_e ≤ M` on every link;
no restriction on the spins for `M = ∞`. -/
def centreSector (q : V → ZMod 2) (M : ℕ∞) :
    Set ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :=
  {x | x ∈ spinCutoff V E M ∧ centreCharge Λ x.2 = q}

/-- The link variable changes `2 j` by one, hence its parity. -/
theorem cast_eq_of_repr_U_ne_zero {i i' : Fin 2} {z z' : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)}
    (h : linkBasis.repr ((normCoupling D hD).U i i' (linkBasis z)) z' ≠ 0) :
    (z'.1 : ZMod 2) = z.1 + 1 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  obtain ⟨J, a, a'⟩ := z
  obtain ⟨K, b, b'⟩ := z'
  rw [repr_normCoupling_U] at h
  have h1 : K = J + 1 ∨ J = K + 1 := by
    by_contra h1
    rw [TauCeti.SU2.clebschGordan_eq_zero_of_not_isTriad (by rwa [isTriad_one_iff])] at h
    simp at h
  rcases h1 with rfl | rfl
  · rw [Nat.cast_add, Nat.cast_one]
  · rw [Nat.cast_add, Nat.cast_one, add_assoc, h2, add_zero]

/-! ### Pure `SU(2)` lattice gauge theory at strong coupling -/

variable [LinearOrder V] [Fintype V] {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}
  {β : P → ℂ} {g2 : ℝ} {m : V → ℝ}

/-- Without hopping the magnetic terms are the only interaction. -/
theorem hermitianHamiltonian_eq_add_magneticOp :
    hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) =
      diagOp (configBasis V E) (diagEnergy g2 m) +
        ∑ p, (RepBasis.system D (normCoupling D hD) Λ).magneticOp plaq β p := by
  obtain rfl : ‹DecidableEq V› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rw [hermitianHamiltonian_eq_add, interactionTerm]
  simp only [star_zero, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

omit [LinearOrder V] [Fintype V] in
/-- The masses and the electric energies of the links, the masses first. -/
theorem diagEnergy_eq_add [Fintype V] (g2 : ℝ) (m : V → ℝ)
    (x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    diagEnergy g2 m x = ∑ v, m v * siteOccupation (x.1 v) +
      ∑ e, g2 / 2 * (((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1)) :=
  (diagEnergy_eq g2 m x).trans (add_comm _ _)

private theorem five_div_four_le_sqrt_two : (5 : ℝ) / 4 ≤ √2 :=
  Real.le_sqrt_of_sq_le (by norm_num)

theorem two_mul_sqrt_two : (Fintype.card (Fin 2) : ℝ) * √2 = √8 := by
  rw [Fintype.card_fin, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  norm_num

omit [LinearOrder V] [Fintype V] in
/-- **`SU(2)` lattice gauge theory at strong coupling is weakly coupled**, uniformly in the size of
the lattice and without truncation. -/
theorem isWeaklyCoupled [Finite V] (hg : 0 < g2) {n k : ℕ} (hk : 0 < k)
    (hp : ∀ p, 0 < (plaq p).2.length) (hpk : ∀ p, (plaq p).2.length ≤ k)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ n) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hβ : ∀ p, ‖β p‖ ≤ β₀) (hsmall : 32 * (k + 2) * Real.exp 1 * n * √8 ^ k * β₀ < 3 * g2) :
    IsWeaklyCoupled (configBasis V E) ((RepBasis.system D (normCoupling D hD) Λ).magneticOp plaq β)
      (fun p ↦ (plaq p).2.links)
      (fun z ↦ g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1))) (centreCharge Λ) ⟨0, 0, 0⟩
      (2 * √8 ^ k * β₀) (3 * g2 / 8) n k := by
  have h := (isUniformTheory (D := D) (hD := hD) Λ).toIsUniform.isWeaklyCoupled
    (π := fun z ↦ (z.1 : ZMod 2)) (a₀ := 1) (c := √2) (plaq := plaq) (β := β)
    (φ := fun z ↦ g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1))) (z₀ := ⟨0, 0, 0⟩)
    (Δ := 3 * g2 / 8) (N := n) (k := k) (β₀ := β₀)
    (fun e i j ↦ ((isUnitary D hD Λ).link_adjoint e j i).symm)
    exists_linkEmb_eq_indexUnit (by rw [two_mul_sqrt_two]; exact Real.one_le_sqrt.2 (by norm_num))
    (fun i j ↦
      ((isColumnBounded_normCoupling_U hD i j).mono five_div_four_le_sqrt_two).coeffNorm_le)
    (fun i j ↦
      ((isColumnBounded_normCoupling_Urev hD i j).mono five_div_four_le_sqrt_two).coeffNorm_le)
    (fun i j z z' ↦ cast_eq_of_repr_U_ne_zero) (by simp) (by simp) (fun z hz ↦ ?_) (by positivity)
    hk hp hpk hn hβ₀ hβ (by rw [two_mul_sqrt_two]; linarith)
  · rwa [two_mul_sqrt_two] at h
  · have h1 : 1 ≤ z.1 := by
      by_contra h2
      refine hz ?_
      obtain ⟨K, a, a'⟩ := z
      obtain rfl : K = 0 := by
        dsimp only at h2
        omega
      rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero a']
    have h2 : (1 : ℝ) ≤ z.1 := by exact_mod_cast h1
    have h3 : (3 : ℝ) / 4 ≤ (z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1) := by nlinarith
    nlinarith

section Charges

variable (hg : 0 < g2) {n k : ℕ} (hk : 0 < k) (hp : ∀ p, 0 < (plaq p).2.length)
  (hpk : ∀ p, (plaq p).2.length ≤ k)
  (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ n) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
  (hβ : ∀ p, ‖β p‖ ≤ β₀) (hsmall : 32 * (k + 2) * Real.exp 1 * n * √8 ^ k * β₀ < 3 * g2)
  {q : V → ZMod 2} {M : ℕ∞}

include hg hk hp hpk hn hβ₀ hβ hsmall

/-- **The lowest energy of `SU(2)` lattice gauge theory at strong coupling is that of the sector
without half-integer charges.** -/
theorem groundEnergy_centreSector_zero :
    groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (centreSector Λ 0 M) =
      groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (spinCutoff V E M) := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg.le plaq β m fun _ ↦ 0
  have h0 : ((fun _ ↦ Sum.inl (), fun _ ↦ ⟨0, 0, 0⟩) :
      (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) ∈
        centreSector Λ 0 M := ⟨fun e ↦ by simp, funext fun v ↦ by
          simp only [centreCharge, Nat.cast_zero]
          exact Lattice.divergence_zero v⟩
  refine le_antisymm (le_groundEnergyOn ⟨_, h0.1⟩ fun y hy ↦ ?_)
    (le_groundEnergyOn ⟨_, h0⟩ fun y hy ↦ groundEnergyOn_mul_le hb fun x hx ↦ ?_)
  · have h := (isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ hsmall).mul_le
      (d := diagEnergy g2 m) (w := fun y ↦ ∑ v, m v * siteOccupation (y v)) (diagEnergy_eq_add g2 m)
      (R := {z | (z.1 : ℕ∞) ≤ M}) (by simp)
      (E₀ := groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (centreSector Λ 0 M))
    rw [← hermitianHamiltonian_eq_add_magneticOp] at h
    exact h (fun y hy ↦ groundEnergyOn_mul_le hb fun x hx ↦ by_contra fun h1 ↦ hx (hy x h1)) hy
  · exact by_contra fun h1 ↦ hx (hy x h1).1

/-- **Confinement of half-integer charges in `SU(2)` at strong coupling.** Let `q ≠ 0` be a charge
of the centre such that every set of links whose boundary modulo two is `q` has at least `N` links.
Then the energy of every state of the sector `q`, with the spins `2 j_e ≤ M`, `M ≤ ∞`, is at least
`E₀ + (3 g²/8 - 4 e n √8^k β₀) N`, where `E₀` is the ground state energy over all static charges
with the same bound on the spins, and `e` is Euler's number. -/
theorem add_mul_card_le_energy (hq : q ≠ 0) {N : ℕ}
    (hN : ∀ s : Finset E, Λ.divergence (fun e ↦ if e ∈ s then (1 : ZMod 2) else 0) = q →
      N ≤ s.card) {y : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hy : ∀ x, (configBasis V E).repr y x ≠ 0 → x ∈ centreSector Λ q M) :
    (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (spinCutoff V E M) +
        (3 * g2 / 8 - 4 * Real.exp 1 * n * √8 ^ k * β₀) * N) *
          (basisInner (configBasis V E) y y).re ≤
      (basisInner (configBasis V E) y
        (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) y)).re := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg.le plaq β m fun _ ↦ 0
  have h := (isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ hsmall).add_mul_card_le
    (d := diagEnergy g2 m) (w := fun y ↦ ∑ v, m v * siteOccupation (y v)) (diagEnergy_eq_add g2 m)
      (R := {z | (z.1 : ℕ∞) ≤ M}) (by simp)
    (E₀ := groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (spinCutoff V E M)) (q := q) (N := N)
    (y := y)
  rw [← hermitianHamiltonian_eq_add_magneticOp] at h
  refine le_of_eq_of_le ?_ (h (fun y hy ↦ groundEnergyOn_mul_le hb fun x hx ↦
    by_contra fun h1 ↦ hx (hy x h1).1) hq (fun l _ hl ↦ ?_) hy)
  · ring
  · -- the links with half-integer spin
    refine (hN (Finset.univ.filter fun e ↦ ((l e).1 : ZMod 2) ≠ 0) ?_).trans
      (Finset.card_le_card fun e he ↦ ?_)
    · rw [← hl, centreCharge]
      congr 1
      funext e
      have h1 : ∀ a : ZMod 2, (if a ≠ 0 then (1 : ZMod 2) else 0) = a := by decide
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h1 _
    · rw [Finset.mem_filter] at he ⊢
      exact ⟨he.1, fun h1 ↦ he.2 (by rw [h1, Nat.cast_zero])⟩

/-- **A linear potential between two half-integer charges.** If the charge of the centre is one at
`x` and `y` and zero at all other vertices, the energy is at least
`E₀ + (3 g²/8 - 4 e n √8^k β₀) (ϕ(y) - ϕ(x))` for every function `ϕ` of the vertices that changes by
at most one along a link. -/
theorem add_mul_sub_le_energy {x y : V} (hx : q x ≠ 0) (hq : ∀ v, v ≠ x → v ≠ y → q v = 0)
    (ϕ : V → ℤ) (hϕ : ∀ e, |ϕ (Λ.src e) - ϕ (Λ.dst e)| ≤ 1)
    {u : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hu : ∀ s, (configBasis V E).repr u s ≠ 0 → s ∈ centreSector Λ q M) :
    (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (spinCutoff V E M) +
        (3 * g2 / 8 - 4 * Real.exp 1 * n * √8 ^ k * β₀) * (ϕ y - ϕ x : ℤ)) *
          (basisInner (configBasis V E) u u).re ≤
      (basisInner (configBasis V E) u
        (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) u)).re := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg.le plaq β m fun _ ↦ 0
  have h := IsWeaklyCoupled.add_mul_sub_le
    (π := fun z : Σ K : ℕ, Fin (K + 1) × Fin (K + 1) ↦ (z.1 : ZMod 2))
    (isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ hsmall) Nat.cast_zero
    (d := diagEnergy g2 m) (w := fun y ↦ ∑ v, m v * siteOccupation (y v)) (diagEnergy_eq_add g2 m)
      (R := {z | (z.1 : ℕ∞) ≤ M}) (by simp)
    (E₀ := groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (spinCutoff V E M))
    (q := q) (x := x) (y := y) (u := u)
  rw [← hermitianHamiltonian_eq_add_magneticOp] at h
  refine le_of_eq_of_le ?_ (h (fun y hy ↦ groundEnergyOn_mul_le hb fun x hx ↦
    by_contra fun h1 ↦ hx (hy x h1).1) hx hq ϕ hϕ hu)
  ring

end Charges

/-! ### Static fermions -/

section Fermions

variable {z : G} (hz : D z = -1)

include hz

omit [DecidableEq V] [DecidableEq E] [Fintype E] [LinearOrder V] [Fintype V] in
/-- The central element `-1` and the identity act on the states of a link by signs. -/
theorem leftRight_linkBasis_of_center {a b : G} {i j : ℕ}
    (hi : a = z ∧ i = 1 ∨ a = 1 ∧ i = 0) (hj : b = z ∧ j = 1 ∨ b = 1 ∧ j = 0)
    (l : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    ((normCoupling D hD).gaugeLink.leftRight (a, b) : Module.End ℂ
      (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis l) =
        (-1 : ℂ) ^ (l.1 * (i + j)) • linkBasis l := by
  have hz' : D z⁻¹ = -1 := by
    have h : D z⁻¹ * D z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hz, mul_neg, mul_one] at h
    rw [← h, neg_neg]
  have h1 : irrep D l.1 a⁻¹ = (-1 : ℂ) ^ (l.1 * i) • 1 := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [irrep_apply, hz', rep_neg_one, mul_one]
    · simp
  have h2 : irrep D l.1 b = (-1 : ℂ) ^ (l.1 * j) • 1 := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [irrep_apply, hz, rep_neg_one, mul_one]
    · simp
  rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp]
  change LGT.RepBasis.leftHom _ _ (LGT.RepBasis.rightHom _ _ _) = _
  rw [linkBasis_apply, LGT.RepBasis.rightHom_single, LGT.RepBasis.leftHom_single, h1, h2]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [← pow_add, ← mul_add, add_comm j i, DFinsupp.single_smul]

omit [LinearOrder V] in
/-- **The central element at one vertex** acts on a basis state by `(-1)^{n_v + Σ 2 j_e}`, the sum
over the links at the vertex, a link from the vertex to itself counted twice. -/
theorem gauge_configBasis (v : V)
    (s : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    ((RepBasis.system D (normCoupling D hD) Λ).gauge (Function.update 1 v z) :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) (configBasis V E s) =
      (-1 : ℂ) ^ (siteOccupation (s.1 v) +
        ∑ e, (s.2 e).1 * ((if Λ.src e = v then 1 else 0) + if Λ.dst e = v then 1 else 0)) •
          configBasis V E s := by
  have hu : ∀ w, Function.update (1 : V → G) v z w = z ∧ (if w = v then 1 else 0) = 1 ∨
      Function.update (1 : V → G) v z w = 1 ∧ (if w = v then 1 else 0) = 0 := fun w ↦ by
    by_cases h : w = v
    · subst h
      simp
    · simp [h]
  rw [configBasis_apply, RepBasis.system, GaugeSystem.tensor_gauge_tprod]
  have hM : (fun w ↦ ((FermionFock.matter D).charge (Function.update (1 : V → G) v z w) :
      Module.End ℂ SU2Fermion.Site) (siteBasis (s.1 w))) =
        fun w ↦ ((if w = v then (-1 : ℂ) ^ siteOccupation (s.1 v) else 1) •
          siteBasis (s.1 w)) := by
    funext w
    change FermionFock.secondQ (D (Function.update (1 : V → G) v z w)) _ = _
    by_cases h : w = v
    · subst h
      rw [Function.update_self, hz, FermionFock.secondQ_neg_one, SU2Fermion.parity_siteBasis,
        ite_eq_left rfl]
      congr 1
      rcases s.1 w with _ | _ | _ <;> simp [siteOccupation]
    · rw [Function.update_of_ne h, Pi.one_apply, map_one, ite_eq_right h, one_smul]
      simp [FermionFock.secondQ_apply]
  have hL : (fun e ↦ (((normCoupling D hD).gaugeLink.leftRight
      (Function.update (1 : V → G) v z (Λ.src e), Function.update (1 : V → G) v z (Λ.dst e)) :
        Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis (s.2 e)))) =
      fun e ↦ (-1 : ℂ) ^ ((s.2 e).1 * ((if Λ.src e = v then 1 else 0) +
        if Λ.dst e = v then 1 else 0)) • linkBasis (s.2 e) :=
    funext fun e ↦ leftRight_linkBasis_of_center hz (hu _) (hu _) _
  rw [hM, hL, MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ,
    TensorProduct.smul_tmul_smul]
  simp only [RingHom.id_apply]
  rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ v),
    Finset.prod_pow_eq_pow_sum, ← pow_add]

omit [LinearOrder V] in
/-- **Gauss' law for the centre**: in a gauge-invariant state the charge of the centre at every
vertex is the parity of the number of fermions. -/
theorem centreCharge_eq_siteOccupation
    {Ψ : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hΨ : ∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
      Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ψ = Ψ)
    {s : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (hs : (configBasis V E).repr Ψ s ≠ 0) (v : V) :
    centreCharge Λ s.2 v = siteOccupation (s.1 v) := by
  have h := repr_of_diagonal (gauge_configBasis (hD := hD) (Λ := Λ) hz v) Ψ s
  rw [hΨ, eq_comm, mul_eq_right₀ hs, neg_one_pow_eq_one_iff_even (by norm_num)] at h
  have h1 := (ZMod.natCast_eq_zero_iff_even).2 h
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  push_cast at h1
  have h3 : ∀ a b : ZMod 2, a - b = a + b := by decide
  rw [h2 _ _ h1, centreCharge, Lattice.divergence, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [mul_add]

omit [LinearOrder V] in
/-- A gauge-invariant state with an odd number of fermions at `x` and `y` and an even number at all
other vertices lies in the sector of the charge of the centre that is one at `x` and `y` and zero at
all other vertices. -/
theorem mem_centreSector_of_gauge {x y : V}
    {Ψ : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hΨ : ∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
      Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ψ = Ψ)
    (hodd : ∀ v, v = x ∨ v = y →
      (RepBasis.system D (normCoupling D hD) Λ).matterEmb v FermionFock.parity Ψ = -Ψ)
    (heven : ∀ v, v ≠ x → v ≠ y →
      (RepBasis.system D (normCoupling D hD) Λ).matterEmb v FermionFock.parity Ψ = Ψ)
    {s : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (hs : (configBasis V E).repr Ψ s ≠ 0) :
    s ∈ centreSector Λ (fun v ↦ if v = x ∨ v = y then 1 else 0) ⊤ := by
  have hpar : ∀ v (s : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))),
      (RepBasis.system D (normCoupling D hD) Λ).matterEmb v FermionFock.parity (configBasis V E s) =
        (-1 : ℂ) ^ siteOccupation (s.1 v) • configBasis V E s := fun v s ↦ by
    rw [configBasis_apply]
    refine GaugeSystem.tensor_matterEmb_tprod_of_eq_smul Λ _ _ v _ _ _ ?_
    rw [SU2Fermion.parity_siteBasis]
    congr 1
    rcases s.1 v with _ | _ | _ <;> simp [siteOccupation]
  refine ⟨by rw [spinCutoff_top]; exact Set.mem_univ s, funext fun v ↦ ?_⟩
  rw [centreCharge_eq_siteOccupation hz hΨ hs v]
  have h := repr_of_diagonal (hpar v) Ψ s
  split_ifs with hv
  · rw [hodd v hv, map_neg, Finsupp.neg_apply] at h
    have h1 := mul_right_cancel₀ hs ((neg_one_mul _).trans h)
    exact ZMod.natCast_eq_one_iff_odd.2
      ((neg_one_pow_eq_neg_one_iff_odd (R := ℂ) (by norm_num)).1 h1.symm)
  · rw [not_or] at hv
    rw [heven v hv.1 hv.2, eq_comm, mul_eq_right₀ hs,
      neg_one_pow_eq_one_iff_even (by norm_num)] at h
    exact ZMod.natCast_eq_zero_iff_even.2 h

/-- **Two static fermions in the fundamental representation are confined** in untruncated `SU(2)`
lattice gauge theory at strong coupling. Let `G` contain an element `z` with `D z = -1`, as `SU(2)`
does. Let `Ψ` be a gauge-invariant state with an odd number of fermions at `x` and `y` and an even
number at all other vertices, on an arbitrary finite lattice, for vanishing hopping. Its energy is
at least `E₀ + (3 g²/8 - 4 e n √8^k β₀) (ϕ(y) - ϕ(x))` for every function `ϕ` of the vertices that
changes by at most one along a link. For `β = 0` this is
`LGT.SU2Lattice.Untruncated.exists_eigenvalue_eq_and_le`. -/
theorem add_mul_sub_le_energy_of_gauge (hg : 0 < g2) {n k : ℕ} (hk : 0 < k)
    (hp : ∀ p, 0 < (plaq p).2.length) (hpk : ∀ p, (plaq p).2.length ≤ k)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ n) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hβ : ∀ p, ‖β p‖ ≤ β₀) (hsmall : 32 * (k + 2) * Real.exp 1 * n * √8 ^ k * β₀ < 3 * g2)
    {x y : V} (ϕ : V → ℤ) (hϕ : ∀ e, |ϕ (Λ.src e) - ϕ (Λ.dst e)| ≤ 1)
    {Ψ : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hΨ : ∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
      Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ψ = Ψ)
    (hodd : ∀ v, v = x ∨ v = y →
      (RepBasis.system D (normCoupling D hD) Λ).matterEmb v FermionFock.parity Ψ = -Ψ)
    (heven : ∀ v, v ≠ x → v ≠ y →
      (RepBasis.system D (normCoupling D hD) Λ).matterEmb v FermionFock.parity Ψ = Ψ) :
    (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) Set.univ +
        (3 * g2 / 8 - 4 * Real.exp 1 * n * √8 ^ k * β₀) * (ϕ y - ϕ x : ℤ)) *
          (basisInner (configBasis V E) Ψ Ψ).re ≤
      (basisInner (configBasis V E) Ψ
        (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) Ψ)).re := by
  rw [← spinCutoff_top]
  exact add_mul_sub_le_energy hg hk hp hpk hn hβ₀ hβ hsmall
    (q := fun v ↦ if v = x ∨ v = y then 1 else 0) (by simp) (fun v h1 h2 ↦ by simp [h1, h2]) ϕ hϕ
    fun s hs ↦ mem_centreSector_of_gauge hz hΨ hodd heven hs

end Fermions

/-! ### The hypercubic lattice -/

section Hypercubic

theorem sqrt_eight_pow_four : √8 ^ 4 = (64 : ℝ) := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
  norm_num

variable {d L : ℕ} [LinearOrder (Fin d → Fin L)] {μ : ℝ} {β : ℂ} {q : (Fin d → Fin L) → ZMod 2}
  {M : ℕ∞} {x y : Fin d → Fin L}

/-- **Confinement on the hypercubic lattice**, in any dimension `d`. Let the charge of the centre be
one at `x` and `y` and zero at all other vertices, and let `8192 e (d - 1) |β| < g²`. Then the
energy of every state is at least
`E₀ + (3 g²/8 - 512 e (d - 1) |β|) Σ_i |x_i - y_i|`, for every size `L` of the lattice, with or
without a bound on the spins. -/
theorem add_mul_sumDist_le_energy (hg : 0 < g2)
    (hβ : 8192 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖ < g2) (hx : q x ≠ 0)
    (hq : ∀ v, v ≠ x → v ≠ y → q v = 0)
    {u : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) (Fin d → Fin L) (HypercubicOpenLink L d)}
    (hu : ∀ s, (configBasis _ _).repr u s ≠ 0 → s ∈ centreSector (hypercubicOpen L d) q M) :
    (cubeEnergy D hD d g2 μ β 0 L M +
        (3 * g2 / 8 - 512 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖) * sumDist x y) *
          (basisInner (configBasis _ _) u u).re ≤
      (basisInner (configBasis _ _) u (hermitianHamiltonian D hD (hypercubicOpen L d)
        hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ) (fun _ ↦ 0) u)).re := by
  have h := add_mul_sub_le_energy (D := D) (hD := hD) (Λ := hypercubicOpen L d)
    (plaq := hypercubicOpenSquare) (β := fun _ ↦ β) (m := fun _ ↦ μ) hg (k := 4) (n := 2 * (d - 1))
    (by norm_num) (fun p ↦ by rw [length_hypercubicOpenSquare]; norm_num)
    (fun p ↦ (length_hypercubicOpenSquare p).le) card_filter_mem_links_hypercubicOpenSquare_le
    (norm_nonneg β) (fun _ ↦ le_rfl) (by rw [sqrt_eight_pow_four]; push_cast; linarith) hx hq
    (fun v ↦ sumDist v x) (fun e ↦ by have := sumDist_step x e; rw [abs_le]; omega) hu
  refine le_of_eq_of_le ?_ h
  rw [sumDist_self, Nat.cast_zero, sub_zero, sumDist_comm y x, sqrt_eight_pow_four, cubeEnergy]
  push_cast
  ring

/-- **Two static fermions on the hypercubic lattice are confined** at strong coupling, in any
dimension `d`: the energy of a gauge-invariant state with an odd number of fermions at `x` and `y`
and an even number at all other vertices is at least
`E₀ + (3 g²/8 - 512 e (d - 1) |β|) Σ_i |x_i - y_i|`, for every size `L` of the lattice. -/
theorem add_mul_sumDist_le_energy_of_gauge {z : G} (hz : D z = -1) (hg : 0 < g2)
    (hβ : 8192 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖ < g2)
    {Ψ : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) (Fin d → Fin L) (HypercubicOpenLink L d)}
    (hΨ : ∀ g, ((RepBasis.system D (normCoupling D hD) (hypercubicOpen L d)).gauge g :
      Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) _ _)) Ψ = Ψ)
    (hodd : ∀ v, v = x ∨ v = y → (RepBasis.system D (normCoupling D hD)
      (hypercubicOpen L d)).matterEmb v FermionFock.parity Ψ = -Ψ)
    (heven : ∀ v, v ≠ x → v ≠ y → (RepBasis.system D (normCoupling D hD)
      (hypercubicOpen L d)).matterEmb v FermionFock.parity Ψ = Ψ) :
    (cubeEnergy D hD d g2 μ β 0 L ⊤ +
        (3 * g2 / 8 - 512 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖) * sumDist x y) *
          (basisInner (configBasis _ _) Ψ Ψ).re ≤
      (basisInner (configBasis _ _) Ψ (hermitianHamiltonian D hD (hypercubicOpen L d)
        hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ) (fun _ ↦ 0) Ψ)).re :=
  add_mul_sumDist_le_energy hg hβ (q := fun v ↦ if v = x ∨ v = y then 1 else 0) (by simp)
    (fun v h1 h2 ↦ by simp [h1, h2]) fun _ hs ↦ mem_centreSector_of_gauge hz hΨ hodd heven hs

end Hypercubic

end Untruncated

end SU2Lattice

end LGT
