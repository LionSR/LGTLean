/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.Confinement
import LGTLean.Models.SU2Lattice.Rotation
import LGTLean.Reduction.ClusterGap
import LGTLean.Reduction.ClusterInvariance

/-!
# The ground state of `SU(2)` lattice gauge theory at strong coupling and its gap

The Hamiltonian is that of Kogut and Susskind on an arbitrary finite lattice,
`H = (g²/2) Σ_e j_e (j_e + 1) + Σ_p (β_p tr W_p + h.c.) + Σ_v m_v n_v`,
with all spins on the links and fermions at the vertices that do not hop, as in
`LGTLean/Models/SU2Lattice/Confinement.lean`. Every loop `p` has at most `k` links, every link lies
in at most `n` of the loops, `|β_p| ≤ β₀`, and `32 (k + 2) e n √8^k β₀ < 3 g²`. Put
`κ = 3 g²/8 - 4 e n √8^k β₀ > 0`.

**The gap.** For given occupations `y₀` of the vertices, let `E₀` be the least energy of the states
with these occupations, over all static charges. There is a square-summable `ψ` with `H ψ = E₀ ψ`,
unique up to a factor, and the energy of the states orthogonal to it is at least `E₀ + κ`
(`LGT.SU2Lattice.Untruncated.exists_gapped_groundState`). Since the occupations are conserved, the
occupations are fixed here; with no fermions this is the pure gauge theory. On the open hypercubic
lattice `(Fin L)^d` with one coupling `β` for all plaquettes and `8192 e (d - 1) |β| < g²` the gap
is at least `3 g²/8 - 512 e (d - 1) |β| > 5 g²/16`, for all `L`
(`LGT.SU2Lattice.Untruncated.exists_gapped_groundState_hypercubic`). The theories truncated to
`2 j_e ≤ M` have the same gap, in the form of a lower bound of the second min-max value
(`LGT.SU2Lattice.Untruncated.exists_add_mul_le_energy`).

**Gauge invariance.** If every vertex is empty or doubly occupied, `ψ` is gauge invariant: the
ground state over all static charges is that of the theory without charges
(`LGT.SU2Lattice.Untruncated.exists_gapped_gaugeInvariant_groundState`). For the theory with
`2 j_e ≤ M` the least energy over all static charges and all occupations is attained by a
gauge-invariant state without charges
(`LGT.SU2Lattice.Untruncated.exists_gaugeInvariant_groundState`), and for `M = ∞` it is approached
by such states of finite support (`LGT.SU2Lattice.Untruncated.exists_gaugeInvariant_le`). Hence `E₀`
in the linear potential of `LGTLean/Models/SU2Lattice/Confinement.lean` is the energy of the vacuum.

*The proof.* The gap is that of weakly coupled systems (`LGTLean/Reduction/ClusterGap.lean`). A
gauge transformation preserves the spin on every link and the state with spin zero on all links. The
ground state of the theory with `2 j_e ≤ M` has a nonzero component on this state and is unique, so
that a gauge transformation, which commutes with `H`, fixes it
(`LGTLean/Reduction/ClusterInvariance.lean`); the ground state `ψ` is not orthogonal to it for large
`M`.

In the Euclidean formulation the mass gap at strong coupling is due to K. Osterwalder and E. Seiler,
Ann. Phys. 110 (1978) 440. The theorems here are not stated in the sources of the library. The
constants are not optimal.

**Not claimed.** Nothing is said about hopping fermions, about weak coupling or about the continuum
limit. The gap is that of the space of all static charges, where the lowest excitation at `β = 0` is
one link of spin `1/2`; the larger gap of the gauge-invariant states without charges is not
computed.

## Main definitions

* `LGT.SU2Lattice.Untruncated.IsSinglet` — the empty and the doubly occupied state of a vertex.

## Main results

* `LGT.SU2Lattice.Untruncated.repr_gauge_orthoBasis` — the matrix elements of a gauge
  transformation.
* `LGT.SU2Lattice.Untruncated.exists_gapped_groundState` — **the gap, uniformly in the volume**.
* `LGT.SU2Lattice.Untruncated.exists_add_mul_le_energy` — the gap of the truncated theories.
* `LGT.SU2Lattice.Untruncated.exists_gaugeInvariant_groundState`,
  `LGT.SU2Lattice.Untruncated.exists_gaugeInvariant_le` — **the lowest energy over all static
  charges is that of the gauge-invariant states without charges**.
* `LGT.SU2Lattice.Untruncated.exists_gapped_gaugeInvariant_groundState`,
  `LGT.SU2Lattice.Untruncated.exists_gapped_groundState_hypercubic` — **the gauge-invariant ground
  state and its gap**, on a general lattice and on the hypercubic lattice in any dimension.
-/

open ManyBody Matrix
open scoped ENNReal ComplexConjugate lp InnerProductSpace

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps FluxTail GaugeSystem

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}

/-- There are finitely many states of a link below every electric energy. -/
theorem finite_setOf_electric_le {g2 : ℝ} (hg : 0 < g2) (C : ℝ) :
    {z : Σ K : ℕ, Fin (K + 1) × Fin (K + 1) |
      g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1)) ≤ C}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * C / g2)
  refine ((Finset.range (N + 1)).sigma fun K ↦
    (Finset.univ : Finset (Fin (K + 1) × Fin (K + 1)))).finite_toSet.subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
  refine ⟨?_, Finset.mem_univ _⟩
  have h1 : g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1)) ≤ C := hz
  have h0 : (0 : ℝ) ≤ z.1 := Nat.cast_nonneg _
  have h2 : (z.1 : ℝ) ≤ 4 * C / g2 := by
    rw [le_div_iff₀ hg]
    nlinarith [mul_nonneg hg.le (mul_nonneg h0 h0)]
  have h3 : z.1 ≤ N := by exact_mod_cast h2.trans hN
  omega

/-! ### Gauge transformations in the basis -/

section Gauge

theorem repr_linkBasis_apply (f : LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))
    (z : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    linkBasis.repr f z = (blockBasis z.1).repr (f z.1) z.2 :=
  rfl

/-- The translations of a link preserve the spin. -/
theorem fst_eq_of_repr_leftRight_ne_zero {a b : G} {z z' : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)}
    (h : linkBasis.repr (((normCoupling D hD).gaugeLink.leftRight (a, b) : Module.End ℂ
      (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis z')) z ≠ 0) : z.1 = z'.1 := by
  by_contra hne
  refine h ?_
  rw [GaugeLink.leftRight_apply, Units.val_mul, Module.End.mul_apply]
  change linkBasis.repr (LGT.RepBasis.leftHom _ _ (LGT.RepBasis.rightHom _ _ _)) z = 0
  rw [linkBasis_apply, LGT.RepBasis.rightHom_single, LGT.RepBasis.leftHom_single,
    repr_linkBasis_apply, DFinsupp.single_eq_of_ne hne, map_zero, Finsupp.zero_apply]

/-- The translations of a link preserve the state of spin zero. -/
theorem leftRight_linkBasis_zero (a b : G) :
    ((normCoupling D hD).gaugeLink.leftRight (a, b) : Module.End ℂ
      (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis ⟨0, 0, 0⟩) =
        linkBasis ⟨0, 0, 0⟩ := by
  have h1 : ∀ c : G, irrep D 0 c = 1 := fun c ↦ by rw [irrep_apply, rep_zero]
  rw [GaugeLink.leftRight_apply, Units.val_mul, Module.End.mul_apply]
  change LGT.RepBasis.leftHom _ _ (LGT.RepBasis.rightHom _ _ _) = _
  rw [linkBasis_apply, LGT.RepBasis.rightHom_single, LGT.RepBasis.leftHom_single, h1, h1]
  simp

/-- The occupations of the vertices without fermions or with two fermions, on which the gauge group
acts trivially. -/
def IsSinglet (y : Unit ⊕ Fin 2 ⊕ Unit) : Prop := ∀ i, y ≠ .inr (.inl i)

/-- A gauge transformation preserves the states of a vertex that are empty or doubly occupied. -/
theorem secondQ_siteBasis {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1)
    {y : Unit ⊕ Fin 2 ⊕ Unit} (hy : IsSinglet y) :
    SU2Fermion.secondQ M (siteBasis y) = siteBasis y := by
  rcases y with _ | i | _
  · simp [siteBasis, SU2Fermion.secondQ_apply]
  · exact absurd rfl (hy i)
  · simp [siteBasis, SU2Fermion.secondQ_apply, hM]

/-- A gauge transformation does not mix the empty and the doubly occupied state of a vertex with
other states. -/
theorem eq_iff_of_repr_secondQ_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1)
    {y₀ y y' : Unit ⊕ Fin 2 ⊕ Unit} (hy₀ : IsSinglet y₀)
    (h : siteBasis.repr (SU2Fermion.secondQ M (siteBasis y')) y ≠ 0) : y = y₀ ↔ y' = y₀ := by
  by_cases h1 : IsSinglet y'
  · rw [secondQ_siteBasis hM h1, siteBasis.repr_self] at h
    have h2 : y = y' := by
      by_contra h2
      exact h (Finsupp.single_eq_of_ne h2)
    rw [h2]
  · obtain ⟨i, rfl⟩ : ∃ i, y' = .inr (.inl i) := by
      by_contra h2
      exact h1 fun i h3 ↦ h2 ⟨i, h3⟩
    have h2 : ∃ i, y = .inr (.inl i) := by
      rcases y with _ | j | _
      · exact absurd (by simp [siteBasis, SU2Fermion.secondQ_apply]) h
      · exact ⟨j, rfl⟩
      · exact absurd (by simp [siteBasis, SU2Fermion.secondQ_apply]) h
    obtain ⟨j, rfl⟩ := h2
    exact ⟨fun h3 ↦ absurd h3.symm (hy₀ j), fun h3 ↦ absurd h3.symm (hy₀ i)⟩

variable [Fintype V]

/-- **The matrix elements of a gauge transformation** are products over the vertices and links. -/
theorem repr_gauge_orthoBasis (g : V → G)
    (x x' : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    (orthoBasis V E).repr (((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) (orthoBasis V E x')) x =
      (∏ v, siteBasis.repr (SU2Fermion.secondQ (D (g v)) (siteBasis (x'.1 v))) (x.1 v)) *
        ∏ e, linkBasis.repr (((normCoupling D hD).gaugeLink.leftRight (g (Λ.src e), g (Λ.dst e)) :
          Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis (x'.2 e)))
            (x.2 e) := by
  rw [orthoBasis_apply, RepBasis.system, GaugeSystem.tensor_gauge_tprod]
  refine (Module.Basis.tensorProduct_repr_tmul_apply (Basis.piTensorProduct fun _ : V ↦ siteBasis)
      (Basis.piTensorProduct fun _ : E ↦ linkBasis) _ _ _ _).trans ?_
  rw [Basis.piTensorProduct_repr_tprod_apply, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul,
    mul_comm]
  rfl

/-- A gauge transformation preserves the spins of the links. -/
theorem fst_eq_of_repr_gauge_ne_zero {g : V → G}
    {x x' : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (h : (orthoBasis V E).repr (((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
          (orthoBasis V E x')) x ≠ 0) (e : E) : (x.2 e).1 = (x'.2 e).1 := by
  rw [repr_gauge_orthoBasis] at h
  exact fst_eq_of_repr_leftRight_ne_zero
    (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) e (Finset.mem_univ e))

/-- A gauge transformation does not mix a matter configuration of empty and doubly occupied vertices
with other configurations. -/
theorem fst_eq_iff_of_repr_gauge_ne_zero {g : V → G} {y₀ : V → Unit ⊕ Fin 2 ⊕ Unit}
    (hy₀ : ∀ v, IsSinglet (y₀ v))
    {x x' : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))}
    (h : (orthoBasis V E).repr (((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
          (orthoBasis V E x')) x ≠ 0) : x.1 = y₀ ↔ x'.1 = y₀ := by
  rw [repr_gauge_orthoBasis] at h
  have h1 := fun v ↦ eq_iff_of_repr_secondQ_ne_zero (hD (g v)) (hy₀ v)
    (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) v (Finset.mem_univ v))
  rw [funext_iff, funext_iff]
  exact forall_congr' h1

/-- **A gauge transformation preserves the component** of the state with spin zero on all links and
with empty and doubly occupied vertices. -/
theorem repr_gauge_vacuum (g : V → G) {y₀ : V → Unit ⊕ Fin 2 ⊕ Unit} (hy₀ : ∀ v, IsSinglet (y₀ v))
    (y : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :
    (orthoBasis V E).repr (((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) y)
          (y₀, fun _ ↦ ⟨0, 0, 0⟩) = (orthoBasis V E).repr y (y₀, fun _ ↦ ⟨0, 0, 0⟩) := by
  have h : (orthoBasis V E).coord (y₀, fun _ ↦ ⟨0, 0, 0⟩) ∘ₗ
      ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) =
      (orthoBasis V E).coord (y₀, fun _ ↦ ⟨0, 0, 0⟩) := by
    refine (orthoBasis V E).ext fun x' ↦ ?_
    rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.coord_apply,
      (orthoBasis V E).repr_self]
    by_cases hx : (y₀, fun _ ↦ ⟨0, 0, 0⟩) = x'
    · subst hx
      rw [repr_gauge_orthoBasis, Finsupp.single_eq_same]
      simp only [secondQ_siteBasis (hD _) (hy₀ _), leftRight_linkBasis_zero, siteBasis.repr_self,
        linkBasis.repr_self, Finsupp.single_eq_same, Finset.prod_const_one, mul_one]
    · rw [Finsupp.single_eq_of_ne hx]
      by_contra h1
      refine hx (Prod.ext ((fst_eq_iff_of_repr_gauge_ne_zero hy₀ h1).1 rfl).symm
        (funext fun e ↦ ?_))
      have h2 : 0 = (x'.2 e).1 := fst_eq_of_repr_gauge_ne_zero h1 e
      dsimp only
      generalize x'.2 e = z at h2
      obtain ⟨K, a, a'⟩ := z
      obtain rfl : 0 = K := h2
      rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero a']
  exact LinearMap.congr_fun h y

end Gauge

/-! ### The gap -/

variable [LinearOrder V] [Fintype V] {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}
  {β : P → ℂ} {g2 : ℝ} {m : V → ℝ}

/-- **`SU(2)` lattice gauge theory at strong coupling has a gap, uniformly in the volume.** Let `y₀`
be any occupations of the vertices and `E₀` the least energy of the states with these occupations,
over all static charges. Among the square-summable functions with the occupations `y₀` there is a
normalized `ψ` with `H ψ = E₀ ψ`, unique up to a factor, and the energy of the states of finite
support orthogonal to `ψ` is at least `(E₀ + 3 g²/8 - 4 e n √8^k β₀) ‖·‖²`. -/
theorem exists_gapped_groundState (hg : 0 < g2) {n k : ℕ} (hk : 0 < k)
    (hp : ∀ p, 0 < (plaq p).2.length) (hpk : ∀ p, (plaq p).2.length ≤ k)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ n) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hβ : ∀ p, ‖β p‖ ≤ β₀) (hsmall : 32 * (k + 2) * Real.exp 1 * n * √8 ^ k * β₀ < 3 * g2)
    (y₀ : V → Unit ⊕ Fin 2 ⊕ Unit) :
    ∃ ψ : ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
      ‖ψ‖ = 1 ∧ (∀ x, x.1 ≠ y₀ → ψ x = 0) ∧
      (∀ x, actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m fun _ ↦ 0) ψ x =
        groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀} * ψ x) ∧
      (∀ y, (∀ x, (orthoBasis V E).repr y x ≠ 0 → x.1 = y₀) →
        ⟪ψ, toL2 (orthoBasis V E) y⟫_ℂ = 0 →
        (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀} +
            (3 * g2 / 8 - 4 * Real.exp 1 * n * √8 ^ k * β₀)) *
              (basisInner (orthoBasis V E) y y).re ≤
          (basisInner (orthoBasis V E) y
            (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) y)).re) ∧
      ∀ u : ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
        (∀ x, x.1 ≠ y₀ → u x = 0) →
        (∀ x, actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m fun _ ↦ 0) u x =
          groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀} * u x) → u = ⟪ψ, u⟫_ℂ • ψ := by
  have h := (isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ
    hsmall).exists_gapped_groundState (d := diagEnergy g2 m)
      (w := fun y ↦ ∑ v, m v * siteOccupation (y v)) (diagEnergy_eq g2 m)
      (finite_setOf_electric_le hg) y₀
  rw [← hermitianHamiltonian_eq_add_magneticOp] at h
  have h1 : 2 * Real.exp 1 * n * (2 * √8 ^ k * β₀) = 4 * Real.exp 1 * n * √8 ^ k * β₀ := by ring
  rw [h1] at h
  exact h

/-- **The gap of the truncated theories**, uniform in the volume and in the bound `2 j_e ≤ M` on the
spins, `M ≤ ∞`. Among the combinations of any two states with the occupations `y₀` of the vertices
there is one, with coefficients not both zero, of energy at least
`(E₀ + 3 g²/8 - 4 e n √8^k β₀) ‖·‖²`, where `E₀` is the least energy of the states with these
occupations: this is a lower bound of the second min-max value of the Hamiltonian. -/
theorem exists_add_mul_le_energy (hg : 0 < g2) {n k : ℕ} (hk : 0 < k)
    (hp : ∀ p, 0 < (plaq p).2.length) (hpk : ∀ p, (plaq p).2.length ≤ k)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ n) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hβ : ∀ p, ‖β p‖ ≤ β₀) (hsmall : 32 * (k + 2) * Real.exp 1 * n * √8 ^ k * β₀ < 3 * g2)
    {y₀ : V → Unit ⊕ Fin 2 ⊕ Unit} {M : ℕ∞}
    {u₁ u₂ : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hu₁ : ∀ x, (orthoBasis V E).repr u₁ x ≠ 0 → x.1 = y₀ ∧ x ∈ spinCutoff V E M)
    (hu₂ : ∀ x, (orthoBasis V E).repr u₂ x ≠ 0 → x.1 = y₀ ∧ x ∈ spinCutoff V E M) :
    ∃ a₁ a₂ : ℂ, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧
      (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀ ∧ x ∈ spinCutoff V E M} +
          (3 * g2 / 8 - 4 * Real.exp 1 * n * √8 ^ k * β₀)) *
            (basisInner (orthoBasis V E) (a₁ • u₁ + a₂ • u₂) (a₁ • u₁ + a₂ • u₂)).re ≤
        (basisInner (orthoBasis V E) (a₁ • u₁ + a₂ • u₂)
          (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) (a₁ • u₁ + a₂ • u₂))).re := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg.le plaq β m fun _ ↦ 0
  have h := (isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ hsmall).exists_add_mul_le
    (d := diagEnergy g2 m) (w := fun y ↦ ∑ v, m v * siteOccupation (y v)) (diagEnergy_eq g2 m)
    (R := {z | (z.1 : ℕ∞) ≤ M}) (by simp) (y₀ := y₀)
    (E₀ := groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀ ∧ x ∈ spinCutoff V E M})
    (y₁ := u₁) (y₂ := u₂)
  have h1 : 2 * Real.exp 1 * n * (2 * √8 ^ k * β₀) = 4 * Real.exp 1 * n * √8 ^ k * β₀ := by ring
  rw [← hermitianHamiltonian_eq_add_magneticOp, h1] at h
  exact h (fun y hy ↦ groundEnergyOn_mul_le hb fun x hx ↦ by_contra fun h1 ↦ hx (hy x h1)) hu₁ hu₂

/-! ### The ground state is gauge invariant -/

section Ground

variable (hg : 0 < g2) {n k : ℕ} (hk : 0 < k) (hp : ∀ p, 0 < (plaq p).2.length)
  (hpk : ∀ p, (plaq p).2.length ≤ k)
  (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ n) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
  (hβ : ∀ p, ‖β p‖ ≤ β₀) (hsmall : 32 * (k + 2) * Real.exp 1 * n * √8 ^ k * β₀ < 3 * g2)

omit [Fintype E] [LinearOrder V] [Fintype V] [Fintype P] in
/-- The magnetic terms do not see the matter. -/
theorem commute_magneticOp_setLabel [Finite V] [Finite E] (p : P) (y₁ : V → Unit ⊕ Fin 2 ⊕ Unit) :
    Commute ((RepBasis.system D (normCoupling D hD) Λ).magneticOp plaq β p)
      (setLabel (orthoBasis V E) y₁) := by
  have h : ∀ e a, Commute ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e a)
      (setLabel (orthoBasis V E) y₁) := fun e a ↦ (orthoBasis V E).ext fun x ↦ by
    have hU := (isUniformTheory (D := D) (hD := hD) Λ).linkEmb e a
    rw [Module.End.mul_apply, Module.End.mul_apply, setLabel_basis, hU, hU, Finsupp.sum,
      Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [map_smul, setLabel_basis]
  exact GaugeSystem.commute_magneticOp_of_commute (fun e i j ↦ h e _) (fun e i j ↦ h e _) p

omit [DecidableEq V] [LinearOrder V] in
/-- There is a configuration of empty and doubly occupied vertices of least mass energy: every
vertex of negative mass is doubly occupied, every other vertex is empty. -/
theorem exists_isSinglet_le (m : V → ℝ) : ∃ y₀ : V → Unit ⊕ Fin 2 ⊕ Unit,
    (∀ v, IsSinglet (y₀ v)) ∧ ∀ y : V → Unit ⊕ Fin 2 ⊕ Unit,
      ∑ v, m v * siteOccupation (y₀ v) ≤ ∑ v, m v * siteOccupation (y v) := by
  classical
  refine ⟨fun v ↦ if m v < 0 then .inr (.inr ()) else .inl (), fun v i ↦ ?_, fun y ↦
    Finset.sum_le_sum fun v _ ↦ ?_⟩
  · dsimp only
    split_ifs <;> simp
  · have h1 : (siteOccupation (y v) : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ siteOccupation (y v) := by
      rcases y v with _ | _ | _ <;> norm_num [siteOccupation]
    dsimp only
    split_ifs with h2
    · have h3 : (siteOccupation (.inr (.inr ())) : ℝ) = 2 := by norm_num [siteOccupation]
      rw [h3]
      nlinarith
    · have h3 : (siteOccupation (.inl ()) : ℝ) = 0 := by norm_num [siteOccupation]
      rw [h3, mul_zero]
      exact mul_nonneg (not_lt.1 h2) h1.2

include hg hk hp hpk hn hβ₀ hβ hsmall

/-- The least energy over all configurations of the fermions is that of a configuration of least
mass energy. -/
theorem groundEnergy_fiber_eq {y₀ : V → Unit ⊕ Fin 2 ⊕ Unit}
    (hmin : ∀ y : V → Unit ⊕ Fin 2 ⊕ Unit,
      ∑ v, m v * siteOccupation (y₀ v) ≤ ∑ v, m v * siteOccupation (y v)) (M : ℕ∞) :
    groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀ ∧ x ∈ spinCutoff V E M} =
      groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (spinCutoff V E M) := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg.le plaq β m fun _ ↦ 0
  rw [hermitianHamiltonian_eq_add_magneticOp] at hb
  have h := (isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ
    hsmall).groundEnergyOn_fiber_eq (w := fun y ↦ ∑ v, m v * siteOccupation (y v))
      (diagEnergy_eq g2 m) (fun p y₁ ↦ commute_magneticOp_setLabel p y₁) hb hmin
      (R := {z | (z.1 : ℕ∞) ≤ M}) (by simp)
  rwa [← hermitianHamiltonian_eq_add_magneticOp] at h

/-- **The ground state of the truncated theory with inert matter is gauge invariant.** Let `y₀` be a
configuration of empty and doubly occupied vertices. For every bound `2 j_e ≤ M` on the spins there
is a gauge-invariant state with the occupations `y₀` whose energy is the least energy of the states
with these occupations, over all static charges. -/
theorem exists_gaugeInvariant_groundState_of_isSinglet {y₀ : V → Unit ⊕ Fin 2 ⊕ Unit}
    (hy₀ : ∀ v, IsSinglet (y₀ v)) (M : ℕ) :
    ∃ Ω : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E, Ω ≠ 0 ∧
      (∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ω = Ω) ∧
      (∀ x, (orthoBasis V E).repr Ω x ≠ 0 → x.1 = y₀ ∧ x ∈ spinCutoff V E M) ∧
      (basisInner (orthoBasis V E) Ω
        (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) Ω)).re =
        groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀ ∧ x ∈ spinCutoff V E M} *
          (basisInner (orthoBasis V E) Ω Ω).re := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg.le plaq β m fun _ ↦ 0
  -- the labels with bounded spin
  set F : Finset (Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :=
    (Finset.range (M + 1)).sigma fun K ↦ Finset.univ with hF
  have hFm : ∀ z, z ∈ F ↔ (z.1 : ℕ∞) ≤ M := fun z ↦ by
    rw [hF, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, and_iff_left (Finset.mem_univ _),
      Nat.cast_le]
  rw [hermitianHamiltonian_eq_add_magneticOp] at hb
  obtain ⟨Ω, hΩ0, hΩT, hΩe, hΩU⟩ := (isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ
    hsmall).exists_invariant_groundState (w := fun y ↦ ∑ v, m v * siteOccupation (y v))
      (diagEnergy_eq g2 m) hb y₀ (F := F) ((hFm _).2 (by simp))
  rw [← hermitianHamiltonian_eq_add_magneticOp] at hΩe
  simp only [hFm] at hΩe hΩT
  refine ⟨Ω, fun h2 ↦ ?_, fun g ↦ hΩU _ ?_ (fun x x' hx ↦ ?_)
    fun y ↦ repr_gauge_vacuum g hy₀ y, hΩT, hΩe⟩
  · rw [h2] at hΩ0
    simp at hΩ0
  · rw [← hermitianHamiltonian_eq_add_magneticOp]
    exact commute_gauge_hamiltonian _ _ _ _ _ _ _ _ _ _
  · refine and_congr (fst_eq_iff_of_repr_gauge_ne_zero hy₀ hx) (forall_congr' fun e ↦ ?_)
    rw [hFm, hFm, fst_eq_of_repr_gauge_ne_zero hx e]

/-- **The ground state of the truncated theory is gauge invariant and has no static charges.** For
every bound `2 j_e ≤ M` on the spins there is a gauge-invariant state with empty and doubly occupied
vertices whose energy is the least energy over all static charges. -/
theorem exists_gaugeInvariant_groundState (M : ℕ) :
    ∃ Ω : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E, Ω ≠ 0 ∧
      (∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ω = Ω) ∧
      (∀ x, (orthoBasis V E).repr Ω x ≠ 0 → (∀ v, IsSinglet (x.1 v)) ∧ x ∈ spinCutoff V E M) ∧
      (basisInner (orthoBasis V E) Ω
        (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) Ω)).re =
        groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) (spinCutoff V E M) *
          (basisInner (orthoBasis V E) Ω Ω).re := by
  obtain ⟨y₀, hy₀, hmin⟩ := exists_isSinglet_le m
  obtain ⟨Ω, h1, h2, h3, h4⟩ := exists_gaugeInvariant_groundState_of_isSinglet (D := D) (hD := hD)
    (m := m) hg hk hp hpk hn hβ₀ hβ hsmall hy₀ M
  rw [groundEnergy_fiber_eq hg hk hp hpk hn hβ₀ hβ hsmall hmin] at h4
  exact ⟨Ω, h1, h2, fun x hx ↦ ⟨fun v ↦ (h3 x hx).1 ▸ hy₀ v, (h3 x hx).2⟩, h4⟩

/-- The least energy without a bound on the spins is approached by gauge-invariant states of finite
support, for a given configuration of empty and doubly occupied vertices. -/
theorem exists_gaugeInvariant_le_of_isSinglet {y₀ : V → Unit ⊕ Fin 2 ⊕ Unit}
    (hy₀ : ∀ v, IsSinglet (y₀ v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E, Ω ≠ 0 ∧
      (∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ω = Ω) ∧
      (∀ x, (orthoBasis V E).repr Ω x ≠ 0 → x.1 = y₀) ∧
      (basisInner (orthoBasis V E) Ω
        (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) Ω)).re ≤
        (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀} + ε) *
          (basisInner (orthoBasis V E) Ω Ω).re := by
  have hb := isEnergyBound_neg (D := D) (hD := hD) hg.le plaq β m fun _ ↦ 0
  -- a state of finite support with an energy close to the least energy
  obtain ⟨_, ⟨y, ⟨hyS, hy1⟩, rfl⟩, hy2⟩ := exists_lt_of_csInf_lt
    (s := (fun y ↦ (basisInner (orthoBasis V E) y
      (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) y)).re) ''
        {y | (∀ x ∉ {x | x.1 = y₀}, (orthoBasis V E).repr y x = 0) ∧
          basisInner (orthoBasis V E) y y = 1})
    ⟨_, orthoBasis V E (y₀, fun _ ↦ ⟨0, 0, 0⟩), ⟨fun x hx ↦ by
        rw [(orthoBasis V E).repr_self, Finsupp.single_eq_of_ne]
        exact fun h1 ↦ hx (congrArg Prod.fst h1), by
        rw [basisInner_basis_left, (orthoBasis V E).repr_self, Finsupp.single_eq_same]⟩, rfl⟩
    (show _ < groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀} + ε from
      lt_add_of_pos_right _ hε)
  set M : ℕ := ((orthoBasis V E).repr y).support.sup fun x ↦ Finset.univ.sup fun e ↦ (x.2 e).1
    with hM
  have hyM : ∀ x, (orthoBasis V E).repr y x ≠ 0 → x.1 = y₀ ∧ x ∈ spinCutoff V E M := fun x hx ↦
    ⟨by_contra fun h1 ↦ hx (hyS x h1), fun e ↦ by
      have h1 : (x.2 e).1 ≤ Finset.univ.sup fun e ↦ (x.2 e).1 :=
        Finset.le_sup (f := fun e ↦ (x.2 e).1) (Finset.mem_univ e)
      have h2 : (Finset.univ.sup fun e ↦ (x.2 e).1) ≤ M :=
        Finset.le_sup (f := fun x : (V → Unit ⊕ Fin 2 ⊕ Unit) ×
          (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦ Finset.univ.sup fun e ↦ (x.2 e).1)
          (Finsupp.mem_support_iff.2 hx)
      exact_mod_cast h1.trans h2⟩
  obtain ⟨Ω, h0, hg', hs, he⟩ := exists_gaugeInvariant_groundState_of_isSinglet (D := D) (hD := hD)
    (m := m) hg hk hp hpk hn hβ₀ hβ hsmall hy₀ M
  refine ⟨Ω, h0, hg', fun x hx ↦ (hs x hx).1, he.le.trans
    (mul_le_mul_of_nonneg_right ?_ (re_basisInner_self_nonneg _ Ω))⟩
  have h1 := groundEnergyOn_mul_le (T := {x | x.1 = y₀ ∧ x ∈ spinCutoff V E M}) hb (Ψ := y)
    fun x hx ↦ by_contra fun h2 ↦ hx (hyM x h2)
  rw [hy1, Complex.one_re, mul_one] at h1
  exact h1.trans hy2.le

/-- **The least energy over all static charges is that of the gauge-invariant states without
charges**, without a bound on the spins: it is approached by such states of finite support. -/
theorem exists_gaugeInvariant_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E, Ω ≠ 0 ∧
      (∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ω = Ω) ∧
      (∀ x, (orthoBasis V E).repr Ω x ≠ 0 → ∀ v, IsSinglet (x.1 v)) ∧
      (basisInner (orthoBasis V E) Ω
        (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) Ω)).re ≤
        (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) Set.univ + ε) *
          (basisInner (orthoBasis V E) Ω Ω).re := by
  obtain ⟨y₀, hy₀, hmin⟩ := exists_isSinglet_le m
  obtain ⟨Ω, h1, h2, h3, h4⟩ := exists_gaugeInvariant_le_of_isSinglet (D := D) (hD := hD)
    (m := m) hg hk hp hpk hn hβ₀ hβ hsmall hy₀ hε
  have h5 := groundEnergy_fiber_eq (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ hsmall hmin ⊤
  simp only [spinCutoff_top, Set.mem_univ, and_true] at h5
  rw [h5] at h4
  exact ⟨Ω, h1, h2, fun x hx v ↦ h3 x hx ▸ hy₀ v, h4⟩

/-- **The gauge-invariant ground state of `SU(2)` lattice gauge theory at strong coupling and its
gap, uniformly in the volume.** Let the group act by unitary matrices and let `y₀` be a
configuration of empty and doubly occupied vertices, for instance no fermions. Among the
square-summable functions with the occupations `y₀` there is a normalized `ψ` with `H ψ = E₀ ψ`,
`E₀` the least energy over all static charges in the links; `ψ` is gauge invariant, it is unique up
to a factor, and the energy of the states of finite support orthogonal to `ψ` is at least
`(E₀ + 3 g²/8 - 4 e n √8^k β₀) ‖·‖²`. There is no bound on the spins. -/
theorem exists_gapped_gaugeInvariant_groundState (hU : ∀ g, (D g)ᴴ * D g = 1)
    {y₀ : V → Unit ⊕ Fin 2 ⊕ Unit} (hy₀ : ∀ v, IsSinglet (y₀ v)) :
    ∃ ψ : ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
      ‖ψ‖ = 1 ∧ (∀ x, x.1 ≠ y₀ → ψ x = 0) ∧
      (∀ g, extend (orthoBasis V E) ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) ψ = ψ) ∧
      (∀ x, actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m fun _ ↦ 0) ψ x =
        groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀} * ψ x) ∧
      (∀ y, (∀ x, (orthoBasis V E).repr y x ≠ 0 → x.1 = y₀) →
        ⟪ψ, toL2 (orthoBasis V E) y⟫_ℂ = 0 →
        (groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀} +
            (3 * g2 / 8 - 4 * Real.exp 1 * n * √8 ^ k * β₀)) *
              (basisInner (orthoBasis V E) y y).re ≤
          (basisInner (orthoBasis V E) y
            (hermitianHamiltonian D hD Λ plaq β g2 m (fun _ ↦ 0) y)).re) ∧
      ∀ u : ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
        (∀ x, x.1 ≠ y₀ → u x = 0) →
        (∀ x, actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m fun _ ↦ 0) u x =
          groundEnergy D hD Λ plaq β g2 m (fun _ ↦ 0) {x | x.1 = y₀} * u x) → u = ⟪ψ, u⟫_ℂ • ψ := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_gapped_groundState (D := D) (hD := hD) (m := m) hg hk hp
    hpk hn hβ₀ hβ hsmall y₀
  have hκ : 0 < 3 * g2 / 8 - 4 * Real.exp 1 * n * √8 ^ k * β₀ := by
    have h := (isWeaklyCoupled (D := D) (hD := hD) hg hk hp hpk hn hβ₀ hβ hsmall).sub_pos
    linarith
  -- a gauge-invariant state that is not orthogonal to `ψ`
  obtain ⟨Ω, hΩ0, hΩg, hΩy, hΩe⟩ := exists_gaugeInvariant_le_of_isSinglet (D := D) (hD := hD)
    (m := m) hg hk hp hpk hn hβ₀ hβ hsmall hy₀ (half_pos hκ)
  have h0 : ⟪ψ, toL2 (orthoBasis V E) Ω⟫_ℂ ≠ 0 := fun h0 ↦ by
    have h6 := (h4 Ω hΩy h0).trans hΩe
    have h7 : 0 < (basisInner (orthoBasis V E) Ω Ω).re := by
      refine lt_of_le_of_ne (re_basisInner_self_nonneg _ Ω) fun h8 ↦ hΩ0 ?_
      rw [← basisInner_self_eq_zero_iff (orthoBasis V E), ← ofReal_re_basisInner_self, ← h8,
        Complex.ofReal_zero]
    have h8 := le_of_mul_le_mul_right h6 h7
    linarith
  refine ⟨ψ, h1, h2, fun g ↦ ?_, h3, h4, h5⟩
  refine extend_eq_of_commute (S := {x | x.1 = y₀}) (isAdjoint_gauge hU g) ?_
    (commute_gauge_hamiltonian _ _ _ _ _ _ _ _ _ _)
    (fun x x' hx hx' ↦ (fst_eq_iff_of_repr_gauge_ne_zero hy₀ hx).1 hx') h2 h3 h5 (hΩg g) h0
  rw [map_inv, Units.inv_mul]

end Ground

/-! ### The hypercubic lattice -/

section Hypercubic

variable {d L : ℕ} [LinearOrder (Fin d → Fin L)] {μ : ℝ} {β : ℂ}

/-- **The vacuum of `SU(2)` lattice gauge theory on the hypercubic lattice** at strong coupling, in
any dimension `d`. Let `8192 e (d - 1) |β| < g²` and let `y₀` be a configuration of empty and doubly
occupied vertices, for instance no fermions. For every size `L` of the lattice there is a normalized
gauge-invariant ground state `ψ`, unique up to a factor, and the energy of the states of finite
support orthogonal to `ψ` is at least `(E₀ + 3 g²/8 - 512 e (d - 1) |β|) ‖·‖²`, over all static
charges in the links: the gap is at least `3 g²/8 - 512 e (d - 1) |β| > 5 g²/16`, uniformly in
`L`. -/
theorem exists_gapped_groundState_hypercubic (hg : 0 < g2)
    (hβ : 8192 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖ < g2) (hU : ∀ g, (D g)ᴴ * D g = 1)
    {y₀ : (Fin d → Fin L) → Unit ⊕ Fin 2 ⊕ Unit} (hy₀ : ∀ v, IsSinglet (y₀ v)) :
    ∃ ψ : ℓ²(((Fin d → Fin L) → Unit ⊕ Fin 2 ⊕ Unit) ×
        (HypercubicOpenLink L d → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
      ‖ψ‖ = 1 ∧ (∀ x, x.1 ≠ y₀ → ψ x = 0) ∧
      (∀ g, extend (orthoBasis _ _)
        ((RepBasis.system D (normCoupling D hD) (hypercubicOpen L d)).gauge g :
          Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) _ _)) ψ = ψ) ∧
      (∀ x, actL2 (orthoBasis _ _) (hermitianHamiltonian D hD (hypercubicOpen L d)
          hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ) fun _ ↦ 0) ψ x =
        groundEnergy D hD (hypercubicOpen L d) hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ)
          (fun _ ↦ 0) {x | x.1 = y₀} * ψ x) ∧
      (∀ y, (∀ x, (orthoBasis _ _).repr y x ≠ 0 → x.1 = y₀) →
        ⟪ψ, toL2 (orthoBasis _ _) y⟫_ℂ = 0 →
        (groundEnergy D hD (hypercubicOpen L d) hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ)
            (fun _ ↦ 0) {x | x.1 = y₀} +
              (3 * g2 / 8 - 512 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖)) *
                (basisInner (orthoBasis _ _) y y).re ≤
          (basisInner (orthoBasis _ _) y (hermitianHamiltonian D hD (hypercubicOpen L d)
            hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ) (fun _ ↦ 0) y)).re) ∧
      ∀ u : ℓ²(((Fin d → Fin L) → Unit ⊕ Fin 2 ⊕ Unit) ×
          (HypercubicOpenLink L d → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
        (∀ x, x.1 ≠ y₀ → u x = 0) →
        (∀ x, actL2 (orthoBasis _ _) (hermitianHamiltonian D hD (hypercubicOpen L d)
            hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ) fun _ ↦ 0) u x =
          groundEnergy D hD (hypercubicOpen L d) hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ μ)
            (fun _ ↦ 0) {x | x.1 = y₀} * u x) → u = ⟪ψ, u⟫_ℂ • ψ := by
  have h := exists_gapped_gaugeInvariant_groundState (D := D) (hD := hD)
    (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (β := fun _ ↦ β) (m := fun _ ↦ μ) hg
    (k := 4) (n := 2 * (d - 1)) (by norm_num)
    (fun p ↦ by rw [length_hypercubicOpenSquare]; norm_num)
    (fun p ↦ (length_hypercubicOpenSquare p).le) card_filter_mem_links_hypercubicOpenSquare_le
    (norm_nonneg β) (fun _ ↦ le_rfl) (by rw [sqrt_eight_pow_four]; push_cast; linarith) hU hy₀
  have h1 : 4 * Real.exp 1 * ((2 * (d - 1) : ℕ) : ℝ) * √8 ^ 4 * ‖β‖ =
      512 * Real.exp 1 * (d - 1 : ℕ) * ‖β‖ := by
    rw [sqrt_eight_pow_four]
    push_cast
    ring
  rw [h1] at h
  exact h

end Hypercubic

end Untruncated

end SU2Lattice

end LGT
