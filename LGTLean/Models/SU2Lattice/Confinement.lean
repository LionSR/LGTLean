/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpenL1
import LGTLean.Models.SU2Lattice.InfiniteVolume
import LGTLean.Realization.SU2LinkColumns
import LGTLean.Reduction.StaticCharges

/-!
# Confinement of half-integer static charges in `SU(2)` lattice gauge theory at strong coupling
-/

open ManyBody Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps FluxTail GaugeSystem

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
  rcases eq_of_repr_U_ne_zero h with h | h
  · rw [h.1, Nat.cast_add, Nat.cast_one]
  · rw [h.1, Nat.cast_add, Nat.cast_one, add_assoc, h2, add_zero]

/-! ### Pure `SU(2)` lattice gauge theory at strong coupling -/

variable [LinearOrder V] [Fintype V] {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}
  {β : P → ℂ} {g2 : ℝ} {m : V → ℝ}

/-- Without hopping the magnetic terms are the only interaction. -/
theorem hermitianHamiltonian_eq_add_magneticOp :
    hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) =
      diagOp (orthoBasis V E) (diagEnergy g2 m) +
        ∑ p, (RepBasis.system D (normCoupling D hD) Λ).magneticOp plaq β p := by
  rw [hermitianHamiltonian_eq_add, interactionTerm]
  simp only [star_zero, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

theorem two_mul_sqrt_two : (Fintype.card (Fin 2) : ℝ) * √2 = √8 := by
  rw [Fintype.card_fin, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  norm_num

omit [LinearOrder V] in
/-- **`SU(2)` lattice gauge theory at strong coupling is weakly coupled**, uniformly in the size of
the lattice and without truncation. -/
theorem isWeaklyCoupled (hg : 0 < g2) {n k : ℕ} (hk : 0 < k) (hp : ∀ p, 0 < (plaq p).2.length)
    (hpk : ∀ p, (plaq p).2.length ≤ k)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ n) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hβ : ∀ p, ‖β p‖ ≤ β₀) (hsmall : 32 * (k + 2) * Real.exp 1 * n * √8 ^ k * β₀ < 3 * g2) :
    IsWeaklyCoupled (orthoBasis V E) ((RepBasis.system D (normCoupling D hD) Λ).magneticOp plaq β)
      (fun p ↦ (plaq p).2.links)
      (fun z ↦ g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1))) (centreCharge Λ) ⟨0, 0, 0⟩
      (2 * √8 ^ k * β₀) (3 * g2 / 8) n k := by
  have h := (isUniformTheory (D := D) (hD := hD) Λ).toIsUniform.isWeaklyCoupled
    (π := fun z ↦ (z.1 : ZMod 2)) (a₀ := 1) (c := √2) (plaq := plaq) (β := β)
    (φ := fun z ↦ g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1))) (z₀ := ⟨0, 0, 0⟩)
    (Δ := 3 * g2 / 8) (N := n) (k := k) (β₀ := β₀) (isAdjoint_Urev (hD := hD) (Λ := Λ))
    exists_linkEmb_eq_indexUnit (by rw [two_mul_sqrt_two]; exact Real.one_le_sqrt.2 (by norm_num))
    (fun i j ↦ isColumnBounded_U i j) (fun i j ↦ isColumnBounded_Urev i j)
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

omit [DecidableEq V] [DecidableEq E] [LinearOrder V] in
/-- The electric and mass energies of a basis state. -/
theorem diagEnergy_eq (g2 : ℝ) (m : V → ℝ)
    (x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    diagEnergy g2 m x = ∑ v, m v * siteOccupation (x.1 v) +
      ∑ e, g2 / 2 * (((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1)) :=
  add_comm _ _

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
      (d := diagEnergy g2 m) (w := fun y ↦ ∑ v, m v * siteOccupation (y v)) (diagEnergy_eq g2 m)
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
    (hy : ∀ x, (orthoBasis V E).repr y x ≠ 0 → x ∈ centreSector Λ q M) :
    (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (spinCutoff V E M) +
        (3 * g2 / 8 - 4 * Real.exp 1 * n * √8 ^ k * β₀) * N) *
          (basisInner (orthoBasis V E) y y).re ≤
      (basisInner (orthoBasis V E) y
        (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) y)).re := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg.le plaq β m fun _ ↦ 0
  have h := (isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ hsmall).add_mul_card_le
    (d := diagEnergy g2 m) (w := fun y ↦ ∑ v, m v * siteOccupation (y v)) (diagEnergy_eq g2 m)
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
    (hu : ∀ s, (orthoBasis V E).repr u s ≠ 0 → s ∈ centreSector Λ q M) :
    (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (spinCutoff V E M) +
        (3 * g2 / 8 - 4 * Real.exp 1 * n * √8 ^ k * β₀) * (ϕ y - ϕ x : ℤ)) *
          (basisInner (orthoBasis V E) u u).re ≤
      (basisInner (orthoBasis V E) u
        (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) u)).re := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg.le plaq β m fun _ ↦ 0
  have h := IsWeaklyCoupled.add_mul_sub_le
    (π := fun z : Σ K : ℕ, Fin (K + 1) × Fin (K + 1) ↦ (z.1 : ZMod 2))
    (isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ hsmall) Nat.cast_zero
    (d := diagEnergy g2 m) (w := fun y ↦ ∑ v, m v * siteOccupation (y v)) (diagEnergy_eq g2 m)
      (R := {z | (z.1 : ℕ∞) ≤ M}) (by simp)
    (E₀ := groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (spinCutoff V E M))
    (q := q) (x := x) (y := y) (u := u)
  rw [← hermitianHamiltonian_eq_add_magneticOp] at h
  refine le_of_eq_of_le ?_ (h (fun y hy ↦ groundEnergyOn_mul_le hb fun x hx ↦
    by_contra fun h1 ↦ hx (hy x h1).1) hx hq ϕ hϕ hu)
  ring

end Charges

/-! ### The hypercubic lattice -/

section Hypercubic

variable {d L : ℕ} [LinearOrder (Fin d → Fin L)] {μ : ℝ} {β : ℂ} {q : (Fin d → Fin L) → ZMod 2}
  {M : ℕ∞} {x y : Fin d → Fin L}

/-- **Confinement on the hypercubic lattice**, in any dimension `d`. Let the charge of the centre be
one at `x` and `y` and zero at all other vertices, and let `8192 e (d - 1) |β| < g²`. Then the
energy of every state is at least
`E₀ + (3 g²/8 - 512 e (d - 1) |β|) Σ_i |x_i - y_i|`, for every size `L` of the lattice, with or
without a bound on the spins. -/
theorem add_mul_l1Dist_le_energy (hg : 0 < g2)
    (hβ : 8192 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖ < g2) (hx : q x ≠ 0)
    (hq : ∀ v, v ≠ x → v ≠ y → q v = 0)
    {u : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) (Fin d → Fin L) (HypercubicOpenLink L d)}
    (hu : ∀ s, (orthoBasis _ _).repr u s ≠ 0 → s ∈ centreSector (hypercubicOpen L d) q M) :
    (cubeEnergy D hD d g2 μ β 0 L M +
        (3 * g2 / 8 - 512 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖) * l1Dist x y) *
          (basisInner (orthoBasis _ _) u u).re ≤
      (basisInner (orthoBasis _ _) u (hermitianHamiltonian D hD (hypercubicOpen L d)
        hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ) (fun _ ↦ 0) u)).re := by
  have h8 : √8 ^ 4 = (64 : ℝ) := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have h := add_mul_sub_le_energy (D := D) (hD := hD) (Λ := hypercubicOpen L d)
    (plaq := hypercubicOpenSquare) (β := fun _ ↦ β) (m := fun _ ↦ μ) hg (k := 4) (n := 2 * (d - 1))
    (by norm_num) (fun p ↦ by rw [length_hypercubicOpenSquare]; norm_num)
    (fun p ↦ (length_hypercubicOpenSquare p).le) card_filter_mem_links_hypercubicOpenSquare_le
    (norm_nonneg β) (fun _ ↦ le_rfl) (by rw [h8]; push_cast; linarith) hx hq (l1Dist x)
    (fun e ↦ (abs_l1Dist_sub_eq x e).le) hu
  refine le_of_eq_of_le ?_ h
  rw [l1Dist_self, sub_zero, h8, cubeEnergy]
  push_cast
  ring

end Hypercubic

end Untruncated

end SU2Lattice

end LGT
