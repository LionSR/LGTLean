/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingSharpness
import LGTLean.Net.PathTrace

/-!
# The `ℤ₂` gauge theory with the magnetic term: the critical coupling at positive temperature

The pure `ℤ₂` gauge theory with the Gauss law on a finite lattice,

`H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β ≤ 0` of **any** size.

Let `Z` be the partition function on the gauge-invariant states at the temperature `T` and `Z_{xy}`
that with static charges at `x ≠ y`.

* **Monotonicity** (`LGT.GroupElement.sum_exp_pair_mul_le`). On every finite lattice and for every
  set of plaquettes `Z_{xy}/Z` decreases with `a/T` and increases with `|β|/T`.
* **The critical coupling** (`LGT.GroupElement.exists_criticalCoupling`). On the tori `(ℤ/L)^d`,
  `d ≥ 2`, there is a nondecreasing function `ρ > 0` of `|β|/T`, at most linear, such that the free
  energy of the charges grows at least linearly in their distance, uniformly in `L`, for every
  `a > T ρ(|β|/T)` and for no `a < T ρ(|β|/T)`. For `a < T ρ(0)` it is bounded in the limit of large
  tori, with one bound for all distances, for every `β ≤ 0`. Here `T_c = a/ρ(0)` is the critical
  temperature without the magnetic term (`LGT.GroupElement.exists_sharp_transition`).

*Proof.* `Z_{xy}/Z` is the limit `N → ∞` of the mean of `σ_x σ_y` for spins `±1` at the vertices
and at the links in `N` time steps (`LGT.GroupElement.trotterTrace_two`,
`LGT.GroupElement.sum_mul_trotterTrace_two`). The spins of a link at successive times are coupled by
`1 + e^{-2a/(NT)} σ σ'`, where one step contains the spins at the two ends of the link, and the
spins of a plaquette at one time by `1 + tanh(2|β|/(NT)) Π σ`. All couplings are ferromagnetic, and
the second inequality of Griffiths for products of any number of spins
(`LGT.Ising.coupledMean_mono`) gives the monotonicity. Confinement for large `a/T` is
`LGT.GroupElement.exists_magnetic_confinement`.

**Scope.** For `T ρ(0) ≤ a < T ρ(|β|/T)` only the absence of a linear bound that is uniform in `L`
is proved, not that the free energy is bounded. Nothing is proved at `a = T ρ(|β|/T)`. With `a` and
`β` fixed it does not follow that the temperatures with confinement form an interval, since `a/T`
and `|β|/T` decrease together. The bound for `a < T ρ(0)` holds at every fixed distance for large
`L`, not for distances of the order of `L`.
-/

open Matrix Finset Filter
open scoped TensorProduct symmDiff Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT

namespace GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

/-! ### The signs -/

/-- The sign of an element of `ℤ₂` as a real number. -/
def sgn (g : ℤ₂) : ℝ := ((signEquiv g : ℤˣ) : ℤ)

theorem sgn_mul (g h : ℤ₂) : sgn (g * h) = sgn g * sgn h := by
  simp only [sgn, signEquiv_mul, Units.val_mul, Int.cast_mul]

theorem sgn_one : sgn 1 = 1 := by
  rw [sgn, show signEquiv 1 = 1 by decide]
  simp

theorem sgn_inv (g : ℤ₂) : sgn g⁻¹ = sgn g := by
  rw [show g⁻¹ = g by revert g; decide]

theorem sgn_eq (g : ℤ₂) : sgn g = 1 ∨ sgn g = -1 := Ising.unit_eq _

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E}

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The holonomy of a path is a product of the signs of links. -/
theorem exists_sgn_holonomy : ∀ {x y : V} (p : Λ.Path x y), ∃ A : Finset E, ∀ U : E → ℤ₂,
    sgn (p.holonomy U) = Ising.spin A fun e ↦ signEquiv (U e)
  | _, _, .nil _ => ⟨∅, fun U ↦ by rw [Lattice.Path.holonomy, sgn_one, Ising.spin_empty]⟩
  | _, _, .forward e p => by
    obtain ⟨A, hA⟩ := exists_sgn_holonomy p
    refine ⟨{e} ∆ A, fun U ↦ ?_⟩
    rw [Lattice.Path.holonomy, sgn_mul, hA, ← Ising.spin_mul_spin]
    simp only [Ising.spin, prod_singleton, sgn]
  | _, _, .backward e p => by
    obtain ⟨A, hA⟩ := exists_sgn_holonomy p
    refine ⟨{e} ∆ A, fun U ↦ ?_⟩
    rw [Lattice.Path.holonomy, sgn_mul, sgn_inv, hA, ← Ising.spin_mul_spin]
    simp only [Ising.spin, prod_singleton, sgn]

/-! ### The spins in space and time -/

/-- The sets of spins that are coupled. There is a spin for every vertex, the gauge transformation,
and one for every link and every one of `n + 1` time steps. The spins of a link at successive times
are coupled, and from the last to the first together with the two ends of the link; the spins of a
plaquette are coupled at every time. -/
def pathSets (Λ : Lattice V E) (A : P → Finset E) (n : ℕ) :
    (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → Finset (V ⊕ (E × Fin (n + 1)))
  | .inl q => ({.inr q} ∆ {.inr (q.1, q.2 + 1)}) ∆
      if q.2 = Fin.last n then {.inl (Λ.src q.1)} ∆ {.inl (Λ.dst q.1)} else ∅
  | .inr q => (A q.1).map ⟨fun e ↦ .inr (e, q.2), fun e e' h ↦ by simpa using h⟩

/-- The spins of a gauge transformation and a path. -/
def pathSpins (n : ℕ) (g : V → ℤ₂) (ω : E → Fin (n + 1) → ℤ₂) :
    V ⊕ (E × Fin (n + 1)) → ℤˣ :=
  Sum.elim (fun v ↦ signEquiv (g v)) fun q ↦ signEquiv (ω q.1 q.2)

omit [Fintype V] [Fintype E] [Fintype P] in
theorem spin_pathSets_inl (A : P → Finset E) (n : ℕ) (g : V → ℤ₂) (ω : E → Fin (n + 1) → ℤ₂)
    (e : E) (i : Fin (n + 1)) :
    Ising.spin (pathSets Λ A n (.inl (e, i))) (pathSpins n g ω) =
      sgn (ω e i) * sgn (ω e (i + 1)) *
        if i = Fin.last n then sgn (g (Λ.src e)) * sgn (g (Λ.dst e)) else 1 := by
  rw [pathSets, ← Ising.spin_mul_spin, ← Ising.spin_mul_spin]
  congr 1
  · simp only [Ising.spin, prod_singleton, pathSpins, Sum.elim_inr, sgn]
  · dsimp only
    split_ifs
    · rw [← Ising.spin_mul_spin]
      simp only [Ising.spin, prod_singleton, pathSpins, Sum.elim_inl, sgn]
    · rw [Ising.spin_empty]

omit [Fintype V] [Fintype E] [Fintype P] in
theorem spin_pathSets_inr (A : P → Finset E) (n : ℕ) (g : V → ℤ₂) (ω : E → Fin (n + 1) → ℤ₂)
    (p : P) (i : Fin (n + 1)) :
    Ising.spin (pathSets Λ A n (.inr (p, i))) (pathSpins n g ω) =
      Ising.spin (A p) fun e ↦ signEquiv (ω e i) := by
  rw [pathSets, Ising.spin, prod_map]
  rfl

/-- The weight of the path of a link. -/
theorem pathWeight_two (s : ℝ) (n : ℕ) (x y : ℤ₂) (ξ : Fin (n + 1) → ℤ₂) :
    GroupFold.pathWeight (ClassHeat.laplace (cyclicWeight 2)) s n x y ξ =
      (1 / 2) ^ (n + 1) * ∏ i : Fin (n + 1), (1 + Real.exp (-(2 * s)) *
        (sgn (ξ i) * sgn (ξ (i + 1)) * if i = Fin.last n then sgn x * sgn y else 1)) := by
  have hw : ∀ g : ℤ₂, ClassHeat.weight (ClassHeat.laplace (cyclicWeight 2)) s g =
      1 / 2 * (1 + Real.exp (-(2 * s)) * sgn g) := fun g ↦ by
    rw [weight_cyclicWeight_two, sgn]
    ring
  rw [GroupFold.pathWeight, Fin.prod_univ_castSucc]
  simp only [hw, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, sgn_mul, sgn_inv]
  rw [Fin.last_add_one, pow_succ]
  have h1 : ∀ i : Fin n, (if i.castSucc = Fin.last n then sgn x * sgn y else 1) = 1 := fun i ↦
    ite_eq_right (Fin.castSucc_ne_last i)
  simp only [h1, mul_one, Fin.coeSucc_eq_succ, ite_true]
  ring

theorem exp_mul_sign (r : ℝ) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    Real.exp (r * u) = Real.cosh r * (1 + Real.tanh r * u) := by
  have h := (Real.cosh_pos r).ne'
  rw [Real.tanh_eq_sinh_div_cosh, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ h]
  rcases hu with rfl | rfl
  · rw [mul_one, mul_one, Real.cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

theorem tanh_mono {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  have h1 := Real.sinh_nonneg_iff.2 (sub_nonneg.2 h)
  rw [Real.sinh_sub] at h1
  linarith

/-- The couplings `e^{-2s}` in the direction of time and `tanh r` of the plaquettes. -/
def pathCouplings (E P : Type*) (n : ℕ) (s r : ℝ) :
    (E × Fin (n + 1)) ⊕ (P × Fin (n + 1)) → ℝ :=
  Sum.elim (fun _ ↦ Real.exp (-(2 * s))) fun _ ↦ Real.tanh r

omit [Fintype V] in
/-- **The approximation of the trace with `n + 1` time steps is a sum over spins** with
ferromagnetic couplings. The constant does not depend on the gauge transformation. -/
theorem trotterTrace_two (A : P → Finset E) (s b : ℝ) (n : ℕ) (g : V → ℤ₂) :
    GroupFold.trotterTrace Λ.src Λ.dst (ClassHeat.laplace (cyclicWeight 2)) s
      (fun U ↦ b * ∑ p, 2 * Ising.spin (A p) fun e ↦ signEquiv (U e)) n g (fun _ ↦ 1) =
      (((1 / 2) ^ (n + 1)) ^ Fintype.card E *
        Real.cosh (((n + 1 : ℕ) : ℝ)⁻¹ * (2 * b)) ^ Fintype.card (P × Fin (n + 1)) *
        ∑ ω : E → Fin (n + 1) → ℤ₂, Ising.coupledWeight (pathSets Λ A n)
          (pathCouplings E P n (((n + 1 : ℕ) : ℝ)⁻¹ * s) (((n + 1 : ℕ) : ℝ)⁻¹ * (2 * b)))
            (pathSpins n g ω) : ℝ) := by
  rw [GroupFold.trotterTrace_eq_sum]
  set N : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with hN
  rw [mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun ω _ ↦ ?_
  have h1 : Real.exp (N * ∑ i, b * ∑ p, 2 * Ising.spin (A p) fun e ↦ signEquiv (ω e i)) =
      Real.cosh (N * (2 * b)) ^ Fintype.card (P × Fin (n + 1)) *
        ∏ q : P × Fin (n + 1), (1 + Real.tanh (N * (2 * b)) *
          Ising.spin (pathSets Λ A n (.inr q)) (pathSpins n g ω)) := by
    have h2 : N * ∑ i, b * ∑ p, 2 * Ising.spin (A p) (fun e ↦ signEquiv (ω e i)) =
        ∑ q : P × Fin (n + 1), N * (2 * b) *
          Ising.spin (pathSets Λ A n (.inr q)) (pathSpins n g ω) := by
      rw [Fintype.sum_prod_type_right]
      simp only [mul_sum, spin_pathSets_inr]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun p _ ↦ by ring
    rw [h2, Real.exp_sum, ← card_univ, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun q _ ↦ exp_mul_sign _ (Ising.spin_eq _ _)
  have h3 : ∏ e, GroupFold.pathWeight (ClassHeat.laplace (cyclicWeight 2)) (N * s) n
      (g (Λ.src e)) (g (Λ.dst e)) (ω e) = ((1 / 2) ^ (n + 1)) ^ Fintype.card E *
        ∏ q : E × Fin (n + 1), (1 + Real.exp (-(2 * (N * s))) *
          Ising.spin (pathSets Λ A n (.inl q)) (pathSpins n g ω)) := by
    simp only [pathWeight_two, prod_mul_distrib, prod_const, card_univ]
    rw [Fintype.prod_prod_type]
    simp only [spin_pathSets_inl]
  rw [one_mul, ← Complex.ofReal_mul]
  congr 1
  rw [h1, h3, Ising.coupledWeight, Fintype.prod_sum_type]
  simp only [pathCouplings, Sum.elim_inl, Sum.elim_inr]
  ring

/-- The gauge transformations and the paths together are the spins. -/
def pathSpinsEquiv (V E : Type*) (n : ℕ) :
    (V → ℤ₂) × (E → Fin (n + 1) → ℤ₂) ≃ (V ⊕ (E × Fin (n + 1)) → ℤˣ) where
  toFun q := pathSpins n q.1 q.2
  invFun τ := (fun v ↦ signEquiv.symm (τ (.inl v)), fun e i ↦ signEquiv.symm (τ (.inr (e, i))))
  left_inv q := by simp [pathSpins]
  right_inv τ := by
    funext z
    rcases z with v | q <;> simp [pathSpins]

/-- The magnetic energy as a function of the configuration. -/
def loopEnergy (A : P → Finset E) (b : ℝ) (U : E → ℤ₂) : ℝ :=
  b * ∑ p, 2 * Ising.spin (A p) fun e ↦ signEquiv (U e)

/-- **The means over the gauge transformations** are means over spins. -/
theorem sum_mul_trotterTrace_two (A : P → Finset E) (s b : ℝ) (n : ℕ) {f : (V → ℤ₂) → ℝ}
    {F : (V ⊕ (E × Fin (n + 1)) → ℤˣ) → ℝ} (hF : ∀ g ω, F (pathSpins n g ω) = f g) :
    ∑ g : V → ℤ₂, (f g : ℂ) * GroupFold.trotterTrace Λ.src Λ.dst
      (ClassHeat.laplace (cyclicWeight 2)) s (loopEnergy A b) n g (fun _ ↦ 1) =
      (((1 / 2) ^ (n + 1)) ^ Fintype.card E *
        Real.cosh (((n + 1 : ℕ) : ℝ)⁻¹ * (2 * b)) ^ Fintype.card (P × Fin (n + 1)) *
        ∑ τ, F τ * Ising.coupledWeight (pathSets Λ A n)
          (pathCouplings E P n (((n + 1 : ℕ) : ℝ)⁻¹ * s) (((n + 1 : ℕ) : ℝ)⁻¹ * (2 * b))) τ :
          ℝ) := by
  unfold loopEnergy
  simp only [trotterTrace_two, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  rw [← Equiv.sum_comp (pathSpinsEquiv V E n), Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun g _ ↦ ?_
  change _ = _ * ∑ ω, F (pathSpins n g ω) * Ising.coupledWeight _ _ (pathSpins n g ω)
  simp only [hF, ← mul_sum]
  ring

/-- **The comparison of two temperatures and couplings.** The correlation of two Polyakov loops
decreases with the electric and increases with the magnetic energy. -/
theorem sum_twisted_mul_le (A : P → Finset E) {s s' b b' : ℝ} (hs' : 0 < s') (hss : s' ≤ s)
    (hb : 0 ≤ b) (hbb : b ≤ b') (x y : V) :
    (∑ g : V → ℤ₂, ((sgn (g x) * sgn (g y) : ℝ) : ℂ) * GroupFold.twisted Λ.src Λ.dst
        (ClassHeat.laplace (cyclicWeight 2)) s (loopEnergy A b) g).re *
      (∑ g : V → ℤ₂, ((1 : ℝ) : ℂ) * GroupFold.twisted Λ.src Λ.dst
        (ClassHeat.laplace (cyclicWeight 2)) s' (loopEnergy A b') g).re ≤
    (∑ g : V → ℤ₂, ((sgn (g x) * sgn (g y) : ℝ) : ℂ) * GroupFold.twisted Λ.src Λ.dst
        (ClassHeat.laplace (cyclicWeight 2)) s' (loopEnergy A b') g).re *
      (∑ g : V → ℤ₂, ((1 : ℝ) : ℂ) * GroupFold.twisted Λ.src Λ.dst
        (ClassHeat.laplace (cyclicWeight 2)) s (loopEnergy A b) g).re := by
  have hlim : ∀ (f : (V → ℤ₂) → ℝ) (s b : ℝ), Tendsto (fun n ↦ (∑ g : V → ℤ₂, (f g : ℂ) *
      GroupFold.trotterTrace Λ.src Λ.dst (ClassHeat.laplace (cyclicWeight 2)) s (loopEnergy A b) n
        g fun _ ↦ 1).re) atTop (𝓝 (∑ g : V → ℤ₂, (f g : ℂ) * GroupFold.twisted Λ.src Λ.dst
          (ClassHeat.laplace (cyclicWeight 2)) s (loopEnergy A b) g).re) := fun f s b ↦ by
    refine (Complex.continuous_re.tendsto _).comp (tendsto_finsetSum _ fun g _ ↦ ?_)
    refine Tendsto.const_mul _ ?_
    have h1 := GroupFold.tendsto_trotter_trace Λ.src Λ.dst (ClassHeat.laplace (cyclicWeight 2)) s
      (loopEnergy A b) g fun _ ↦ 1
    rwa [diagonal_one, Matrix.one_mul] at h1
  refine le_of_tendsto_of_tendsto' ((hlim (fun g ↦ sgn (g x) * sgn (g y)) s b).mul
    (hlim (fun _ ↦ 1) s' b')) ((hlim (fun g ↦ sgn (g x) * sgn (g y)) s' b').mul
      (hlim (fun _ ↦ 1) s b)) fun n ↦ ?_
  set F : (V ⊕ (E × Fin (n + 1)) → ℤˣ) → ℝ := fun τ ↦
    Ising.spin {.inl x} τ * Ising.spin {.inl y} τ with hF
  have hF1 : ∀ (g : V → ℤ₂) (ω : E → Fin (n + 1) → ℤ₂),
      F (pathSpins n g ω) = sgn (g x) * sgn (g y) := fun g ω ↦ by
    simp only [hF, Ising.spin, prod_singleton, pathSpins, Sum.elim_inl, sgn]
  rw [sum_mul_trotterTrace_two A s b n hF1, sum_mul_trotterTrace_two A s' b' n hF1,
    sum_mul_trotterTrace_two A s b n (F := fun _ ↦ 1) (f := fun _ ↦ 1) fun _ _ ↦ rfl,
    sum_mul_trotterTrace_two A s' b' n (F := fun _ ↦ 1) (f := fun _ ↦ 1) fun _ _ ↦ rfl]
  simp only [Complex.ofReal_re, one_mul]
  set N : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with hN
  have hN0 : 0 < N := inv_pos.2 (Nat.cast_pos.2 n.succ_pos)
  set K := ((1 / 2 : ℝ) ^ (n + 1)) ^ Fintype.card E *
    Real.cosh (N * (2 * b)) ^ Fintype.card (P × Fin (n + 1)) with hK
  set K' := ((1 / 2 : ℝ) ^ (n + 1)) ^ Fintype.card E *
    Real.cosh (N * (2 * b')) ^ Fintype.card (P × Fin (n + 1)) with hK'
  have hK0 : 0 < K := mul_pos (by positivity) (pow_pos (Real.cosh_pos _) _)
  have hK0' : 0 < K' := mul_pos (by positivity) (pow_pos (Real.cosh_pos _) _)
  set t := pathCouplings E P n (N * s) (N * (2 * b)) with ht
  set t' := pathCouplings E P n (N * s') (N * (2 * b')) with ht'
  have h0 : ∀ i, 0 ≤ t i := by
    rintro (q | q)
    · exact (Real.exp_pos _).le
    · exact (Real.tanh_zero.symm.le).trans (tanh_mono (by positivity))
  have h1 : ∀ i, t i ≤ t' i := by
    rintro (q | q)
    · exact Real.exp_le_exp.2 (by nlinarith)
    · exact tanh_mono (by nlinarith)
  have h2 : ∀ i, t' i < 1 := by
    rintro (q | q)
    · exact Real.exp_lt_one_iff.2 (by nlinarith)
    · exact Real.tanh_lt_one _
  have h3 := Ising.coupledMean_mono (S := pathSets Λ A n) h0 h1 h2 (f := F)
    ((Ising.isPositive_spin _).mul (Ising.isPositive_spin _))
  rw [Ising.coupledMean, Ising.coupledMean, div_le_div_iff₀
    (Ising.sum_coupledWeight_pos h0 fun i ↦ (h1 i).trans (h2 i).le)
    (Ising.sum_coupledWeight_pos (fun i ↦ (h0 i).trans (h1 i)) fun i ↦ (h2 i).le)] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hK0 hK0').le
  linarith

/-! ### The energies on a finite lattice -/

section Energies

variable {plaq : P → Σ x : V, Λ.Path x x} {A : P → Finset E} {a β β₀ a' β' β₀' : ℝ} {x y : V}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem plaquetteSum_two (hA : ∀ p, ∀ U : E → ℤ₂, sgn ((plaq p).2.holonomy U) =
    Ising.spin (A p) fun e ↦ signEquiv (U e)) (b : ℝ) :
    (fun U : E → ℤ₂ ↦ b * plaquetteSum (cyclicCharge 2) plaq U) = loopEnergy A b := by
  funext U
  rw [plaquetteSum, loopEnergy]
  refine congrArg (b * ·) (sum_congr rfl fun p _ ↦ ?_)
  rw [← hA, trace_cyclicCharge, Complex.intCast_re, sgn]

/-- The partition function of the gauge-invariant states. -/
theorem sum_exp_ksHamiltonian_two (hA : ∀ p, ∀ U : E → ℤ₂, sgn ((plaq p).2.holonomy U) =
      Ising.spin (A p) fun e ↦ signEquiv (U e))
    {J : Type*} [Fintype J] {φ : J → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤ₂ →₀ ℂ))} {ω : J → ℝ}
    (h : IsFixedEigenbasis (groupBasis (YangMills.noMatterBasis V))
      (gaugeHom Λ (YangMills.noMatter V (cyclicCharge 2)))
      (ksHamiltonian Λ (YangMills.noMatter V (cyclicCharge 2))
        (ClassHeat.laplace (cyclicWeight 2)) a β plaq) φ ω) (β₀ : ℝ) :
    ∑ j, Real.exp (-(β₀ * ω j)) = (Fintype.card (V → ℤ₂) : ℝ)⁻¹ *
      (∑ g : V → ℤ₂, ((1 : ℝ) : ℂ) * GroupFold.twisted Λ.src Λ.dst
        (ClassHeat.laplace (cyclicWeight 2)) (β₀ * a) (loopEnergy A (-(β₀ * β))) g).re := by
  have h3 := sum_exp_eq_sum_twisted (matter := YangMills.noMatter V (cyclicCharge 2))
    (bM := YangMills.noMatterBasis V) (cyclicCharge_mem_unitaryGroup 2)
    (ClassHeat.laplace (cyclicWeight 2)) a β β₀ plaq (fun _ _ _ _ ↦ rfl) h
  have h5 : ∀ (v : V) (g : ℤ₂) (k : Unit), (YangMills.noMatterBasis V v).repr
      (((YangMills.noMatter V (cyclicCharge 2) v).charge g : Module.End ℂ ℂ)
        (YangMills.noMatterBasis V v k)) k = 1 := fun v g k ↦ by
    change (YangMills.noMatterBasis V v).repr (YangMills.noMatterBasis V v k) k = 1
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  simp only [h5, univ_unique, sum_const, card_singleton, one_smul, prod_const_one,
    plaquetteSum_two hA] at h3
  have h6 := congrArg Complex.re h3
  rw [← Complex.ofReal_sum, Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul] at h6
  rw [h6, Complex.ofReal_one]

/-- The partition function of the gauge-invariant states with two static charges. -/
theorem sum_exp_ksHamiltonian_pair_two (hA : ∀ p, ∀ U : E → ℤ₂, sgn ((plaq p).2.holonomy U) =
      Ising.spin (A p) fun e ↦ signEquiv (U e)) (hxy : x ≠ y)
    {J : Type*} [Fintype J] {φ : J → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, (ℤ₂ →₀ ℂ))} {ω : J → ℝ}
    (h : IsFixedEigenbasis
      (groupBasis fun v ↦ Pi.basisFun ℂ ((YangMills.pairColour x y v).Index Unit))
      (gaugeHom Λ (YangMills.quarkPair (cyclicCharge 2) x y))
      (ksHamiltonian Λ (YangMills.quarkPair (cyclicCharge 2) x y)
        (ClassHeat.laplace (cyclicWeight 2)) a β plaq) φ ω) (β₀ : ℝ) :
    ∑ j, Real.exp (-(β₀ * ω j)) = (Fintype.card (V → ℤ₂) : ℝ)⁻¹ *
      (∑ g : V → ℤ₂, ((sgn (g x) * sgn (g y) : ℝ) : ℂ) * GroupFold.twisted Λ.src Λ.dst
        (ClassHeat.laplace (cyclicWeight 2)) (β₀ * a) (loopEnergy A (-(β₀ * β))) g).re := by
  have hU := cyclicCharge_mem_unitaryGroup 2
  have h3 := sum_exp_eq_sum_twisted (matter := YangMills.quarkPair (cyclicCharge 2) x y)
    (bM := fun v ↦ Pi.basisFun ℂ ((YangMills.pairColour x y v).Index Unit)) hU
    (ClassHeat.laplace (cyclicWeight 2)) a β β₀ plaq
    (fun v g ↦ YangMills.basisInner_static_charge
      (fun g ↦ YangMills.staticColour_hom_mem_unitaryGroup hU g _) g) h
  simp only [YangMills.prod_trace_quarkPair hU hxy, plaquetteSum_two hA] at h3
  have h6 := congrArg Complex.re h3
  rw [← Complex.ofReal_sum, Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul] at h6
  rw [h6]
  refine congrArg (_ * ·) (congrArg Complex.re (sum_congr rfl fun g _ ↦ ?_))
  rw [trace_cyclicCharge, trace_cyclicCharge, Complex.star_def, map_intCast, sgn, sgn]
  push_cast
  rfl

/-- **The free energy of two static charges of the `ℤ₂` theory is monotone in the couplings**, on
every finite lattice and for every set of plaquettes. For
`H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β ≤ 0`, the ratio `Z_{xy}/Z` at the inverse
temperature `β₀` decreases with `β₀ a` and increases with `β₀ |β|`. -/
theorem sum_exp_pair_mul_le (hxy : x ≠ y) (ha' : 0 < β₀' * a') (haa : β₀' * a' ≤ β₀ * a)
    (hβ : β₀ * β ≤ 0) (hββ : β₀' * β' ≤ β₀ * β)
    {J₀ J J₀' J' : Type*} [Fintype J₀] [Fintype J] [Fintype J₀'] [Fintype J']
    {φ₀ : J₀ → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤ₂ →₀ ℂ))} {ω₀ : J₀ → ℝ}
    {φ : J → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, (ℤ₂ →₀ ℂ))} {ω : J → ℝ}
    {φ₀' : J₀' → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤ₂ →₀ ℂ))} {ω₀' : J₀' → ℝ}
    {φ' : J' → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, (ℤ₂ →₀ ℂ))} {ω' : J' → ℝ}
    (h₀ : IsFixedEigenbasis (groupBasis (YangMills.noMatterBasis V))
      (gaugeHom Λ (YangMills.noMatter V (cyclicCharge 2)))
      (ksHamiltonian Λ (YangMills.noMatter V (cyclicCharge 2))
        (ClassHeat.laplace (cyclicWeight 2)) a β plaq) φ₀ ω₀)
    (h : IsFixedEigenbasis
      (groupBasis fun v ↦ Pi.basisFun ℂ ((YangMills.pairColour x y v).Index Unit))
      (gaugeHom Λ (YangMills.quarkPair (cyclicCharge 2) x y))
      (ksHamiltonian Λ (YangMills.quarkPair (cyclicCharge 2) x y)
        (ClassHeat.laplace (cyclicWeight 2)) a β plaq) φ ω)
    (h₀' : IsFixedEigenbasis (groupBasis (YangMills.noMatterBasis V))
      (gaugeHom Λ (YangMills.noMatter V (cyclicCharge 2)))
      (ksHamiltonian Λ (YangMills.noMatter V (cyclicCharge 2))
        (ClassHeat.laplace (cyclicWeight 2)) a' β' plaq) φ₀' ω₀')
    (h' : IsFixedEigenbasis
      (groupBasis fun v ↦ Pi.basisFun ℂ ((YangMills.pairColour x y v).Index Unit))
      (gaugeHom Λ (YangMills.quarkPair (cyclicCharge 2) x y))
      (ksHamiltonian Λ (YangMills.quarkPair (cyclicCharge 2) x y)
        (ClassHeat.laplace (cyclicWeight 2)) a' β' plaq) φ' ω') :
    (∑ j, Real.exp (-(β₀ * ω j))) * ∑ i, Real.exp (-(β₀' * ω₀' i)) ≤
      (∑ j, Real.exp (-(β₀' * ω' j))) * ∑ i, Real.exp (-(β₀ * ω₀ i)) := by
  choose A hA using fun p ↦ exists_sgn_holonomy (plaq p).2
  rw [sum_exp_ksHamiltonian_pair_two hA hxy h, sum_exp_ksHamiltonian_pair_two hA hxy h',
    sum_exp_ksHamiltonian_two hA h₀, sum_exp_ksHamiltonian_two hA h₀']
  have h1 := sum_twisted_mul_le (Λ := Λ) A ha' haa (neg_nonneg.2 hβ) (neg_le_neg hββ) x y
  have hq : 0 ≤ ((Fintype.card (V → ℤ₂) : ℝ)⁻¹) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hq
  linarith

/-- The number of the gauge-invariant states does not depend on the couplings. -/
theorem card_eq_card {J₀ J₀' : Type*} [Fintype J₀] [Fintype J₀']
    {φ₀ : J₀ → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤ₂ →₀ ℂ))} {ω₀ : J₀ → ℝ}
    {φ₀' : J₀' → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤ₂ →₀ ℂ))} {ω₀' : J₀' → ℝ}
    (h₀ : IsFixedEigenbasis (groupBasis (YangMills.noMatterBasis V))
      (gaugeHom Λ (YangMills.noMatter V (cyclicCharge 2)))
      (ksHamiltonian Λ (YangMills.noMatter V (cyclicCharge 2))
        (ClassHeat.laplace (cyclicWeight 2)) a β plaq) φ₀ ω₀)
    (h₀' : IsFixedEigenbasis (groupBasis (YangMills.noMatterBasis V))
      (gaugeHom Λ (YangMills.noMatter V (cyclicCharge 2)))
      (ksHamiltonian Λ (YangMills.noMatter V (cyclicCharge 2))
        (ClassHeat.laplace (cyclicWeight 2)) a' β' plaq) φ₀' ω₀') :
    Fintype.card J₀ = Fintype.card J₀' := by
  choose A hA using fun p ↦ exists_sgn_holonomy (plaq p).2
  have h1 := sum_exp_ksHamiltonian_two hA h₀ 0
  have h2 := sum_exp_ksHamiltonian_two hA h₀' 0
  simp only [zero_mul] at h1 h2
  rw [← h2] at h1
  simpa using h1

end Energies

/-! ### The critical coupling on the torus -/

section Torus

variable {d : ℕ} {a β T a' β' T' : ℝ}

/-- Eigenbases of the two spaces exist. -/
theorem exists_torusEnergies_two (d L : ℕ) [NeZero L] (a β : ℝ) (x y : Fin d → ZMod L) :
    ∃ (J₀ J : Type) (_ : Fintype J₀) (_ : Fintype J)
      (φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (ℤ₂ →₀ ℂ)))
      (φ : J → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (ℤ₂ →₀ ℂ)))
      (ω₀ : J₀ → ℝ) (ω : J → ℝ),
      IsTorusEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β φ₀ ω₀ ∧
      IsTorusPairEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β x y φ ω := by
  have hreal := ClassHeat.isReal_laplace (isLaplaceWeight_cyclicWeight 2)
  have hU := cyclicCharge_mem_unitaryGroup 2
  obtain ⟨J₀, φ₀, ω₀, h₀⟩ := exists_isFixedEigenbasis_kogutSusskind
    (Λ := hypercubicTorus L d) (matter := YangMills.noMatter (Fin d → ZMod L) (cyclicCharge 2))
    (bM := YangMills.noMatterBasis (Fin d → ZMod L)) hU hreal a β
    (QuantumDouble.hypercubicPlaquettes L d) fun _ _ _ _ ↦ rfl
  obtain ⟨J, φ, ω, h⟩ := exists_isFixedEigenbasis_kogutSusskind
    (Λ := hypercubicTorus L d) (matter := YangMills.quarkPair (cyclicCharge 2) x y)
    (bM := fun v ↦ Pi.basisFun ℂ ((YangMills.pairColour x y v).Index Unit)) hU hreal a β
    (QuantumDouble.hypercubicPlaquettes L d) fun v g ↦ YangMills.basisInner_static_charge
      (fun g ↦ YangMills.staticColour_hom_mem_unitaryGroup hU g _) g
  exact ⟨J₀, J, inferInstance, inferInstance, φ₀, φ, ω₀, ω, h₀, h⟩

/-- There are gauge-invariant states. -/
theorem nonempty_of_isTorusEnergies {L : ℕ} [NeZero L] {J₀ : Type*} [Fintype J₀]
    {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (ℤ₂ →₀ ℂ))} {ω₀ : J₀ → ℝ}
    (h : IsTorusEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β φ₀ ω₀) : Nonempty J₀ := by
  obtain ⟨J₀', J, _, _, φ₀', φ, ω₀', ω, h₀, -⟩ := exists_energies_two d L 0 0 0
  have h1 := h₀.sum_exp (ClassHeat.isReal_laplace (isLaplaceWeight_cyclicWeight 2)) (β₀ := 0)
  simp only [loopWeight_eq] at h1
  have h2 : 0 < ∑ g : (Fin d → ZMod L) → ℤ₂, Ising.weight (hypercubicTorus L d).src
      (hypercubicTorus L d).dst (fun _ ↦ Real.exp (-(2 * (0 * 0)))) fun v ↦ signEquiv (g v) :=
    lt_of_lt_of_eq (Ising.sum_weight_pos (fun _ ↦ (Real.exp_pos _).le) fun _ ↦ by simp)
      (Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin d → ZMod L ↦ signEquiv) _).symm
  have h3 : 0 < ∑ j, Real.exp (-(0 * ω₀' j)) := by
    rw [h1]
    exact mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)) h2
  have h4 : Nonempty J₀' := by
    by_contra h5
    rw [not_nonempty_iff] at h5
    simp at h3
  rw [← Fintype.card_pos_iff, card_eq_card h (isTorusEnergies_zero.2 h₀)]
  exact Fintype.card_pos

/-- **Confinement persists** if the electric coupling in units of the temperature increases and the
magnetic one decreases. -/
theorem IsConfining.mono (h : IsConfining d a' β' T') (ha' : 0 < a') (hT' : 0 < T')
    (hT : 0 < T) (haa : T'⁻¹ * a' ≤ T⁻¹ * a) (hβ : β ≤ 0) (hββ : T'⁻¹ * β' ≤ T⁻¹ * β) :
    IsConfining d a β T := by
  obtain ⟨C, σ, hC, hσ, h⟩ := h
  refine ⟨C, σ, hC, hσ, fun L _ x y hxy J₀ J _ _ φ₀ φ ω₀ ω h₀ h₁ ↦ ?_⟩
  obtain ⟨J₀', J', _, _, φ₀', φ', ω₀', ω', h₀', h₁'⟩ := exists_torusEnergies_two d L a' β' x y
  have hne := nonempty_of_isTorusEnergies h₀'
  have hZ : 0 < ∑ i, Real.exp (-(T'⁻¹ * ω₀' i)) :=
    sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  have h1 := sum_exp_pair_mul_le hxy (by positivity) haa
    (mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hT).le hβ) hββ h₀ h₁ h₀' h₁'
  have h2 := mul_le_mul_of_nonneg_right (h L hxy h₀' h₁')
    (sum_nonneg fun i (_ : i ∈ univ) ↦ (Real.exp_pos (-(T⁻¹ * ω₀ i))).le)
  refine le_of_mul_le_mul_right ?_ hZ
  linarith

/-- **Deconfinement persists** if the electric coupling in units of the temperature decreases and
the magnetic one increases. -/
theorem IsDeconfining.mono (h : IsDeconfining d a β T) (ha' : 0 < a') (hT' : 0 < T')
    (hT : 0 < T) (haa : T'⁻¹ * a' ≤ T⁻¹ * a) (hβ : β ≤ 0) (hββ : T'⁻¹ * β' ≤ T⁻¹ * β) :
    IsDeconfining d a' β' T' := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun δ ↦ ?_⟩
  obtain ⟨L₀, h⟩ := h δ
  refine ⟨L₀, fun L _ hL x y hy hxy J₀' J' _ _ φ₀' φ' ω₀' ω' h₀' h₁' ↦ ?_⟩
  obtain ⟨J₀, J, _, _, φ₀, φ, ω₀, ω, h₀, h₁⟩ := exists_torusEnergies_two d L a β x y
  have hne := nonempty_of_isTorusEnergies h₀
  have hZ : 0 < ∑ i, Real.exp (-(T⁻¹ * ω₀ i)) :=
    sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  have h1 := sum_exp_pair_mul_le hxy (by positivity) haa
    (mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hT).le hβ) hββ h₀ h₁ h₀' h₁'
  have h2 := mul_le_mul_of_nonneg_right (h L hL hy hxy h₀ h₁)
    (sum_nonneg fun i (_ : i ∈ univ) ↦ (Real.exp_pos (-(T'⁻¹ * ω₀' i))).le)
  refine le_of_mul_le_mul_right ?_ hZ
  linarith

/-- Confinement at a large electric coupling. -/
theorem exists_isConfining_of_le (d : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, 0 ≤ y →
    IsConfining d (M * (1 + y)) (-y) 1 := by
  obtain ⟨z, hz, h1⟩ := (cyclicCharge_center 2 le_rfl).2
  obtain ⟨ζ, hζ⟩ := (cyclicCharge_center 2 le_rfl).1 z hz
  obtain ⟨C, x₀, y₀, hC, hx₀, hy₀, h⟩ := exists_magnetic_confinement
    (isLaplaceWeight_cyclicWeight 2) (closure_cyclicWeight 2) (cyclicCharge_mem_unitaryGroup 2)
    ⟨z, hz, ζ, fun h ↦ h1 (by rw [hζ, h, one_smul]), hζ⟩ d
  refine ⟨x₀⁻¹ + y₀, by positivity, fun y hy ↦ ?_⟩
  refine ⟨C, 1, zero_lt_one.trans_le hC, one_pos, fun L _ u v huv J₀ J _ _ φ₀ φ ω₀ ω h₀ h₁ ↦ ?_⟩
  have hL : 1 < L := by
    by_contra! hL
    have hL1 : L = 1 := le_antisymm hL (Nat.pos_of_ne_zero (NeZero.ne L))
    subst hL1
    exact huv (Subsingleton.elim _ _)
  have e1 : x₀ * ((x₀⁻¹ + y₀) * (1 + y)) = (1 + y) + x₀ * y₀ * (1 + y) := by
    field_simp
  have h2 := (h (a := (x₀⁻¹ + y₀) * (1 + y)) (β := -y) (by positivity) (by
    rw [abs_neg, abs_of_nonneg hy, e1]
    nlinarith [mul_pos hx₀ hy₀, mul_nonneg (mul_pos hx₀ hy₀).le hy]) 1 0 one_pos (by
      have h3 : 0 < x₀⁻¹ := inv_pos.2 hx₀
      push_cast
      nlinarith [mul_nonneg h3.le hy, mul_nonneg hy₀.le hy]) L hL huv h₀ h₁).2.2
  rwa [zero_add, pow_one, ← one_mul (YangMills.latticeDist v u : ℝ)] at h2

/-- **The critical coupling of the `ℤ₂` gauge theory with the magnetic term.** On the tori
`(ℤ/L)^d`, `d ≥ 2`, let `H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)` with `a > 0` and **any**
`β ≤ 0`, with the Gauss law. There is a nondecreasing function `ρ` of `|β|/T`,
`0 < ρ(0) ≤ ρ(y) ≤ M (1 + y)`, dependent on `d` only, such that at every temperature `T > 0`

* for `a > T ρ(|β|/T)` the free energy of two static charges grows at least linearly in their
  distance, uniformly in `L`;
* for `a < T ρ(|β|/T)` it does not;
* for `a < T ρ(0)`, whatever `β ≤ 0` is, it stays bounded in the limit of large tori, with one bound
  for all distances. -/
theorem exists_criticalCoupling {d : ℕ} (hd : 2 ≤ d) :
    ∃ (ρ : ℝ → ℝ) (M : ℝ), 0 < ρ 0 ∧ MonotoneOn ρ (Set.Ici 0) ∧
      (∀ y, 0 ≤ y → ρ y ≤ M * (1 + y)) ∧
      ∀ {a β T : ℝ}, 0 < a → β ≤ 0 → 0 < T →
        (T * ρ (|β| / T) < a → IsConfining d a β T) ∧
        (a < T * ρ (|β| / T) → ¬ IsConfining d a β T) ∧
        (a < T * ρ 0 → IsDeconfining d a β T) := by
  obtain ⟨r, hr, hsharp⟩ := exists_sharp_transition hd
  obtain ⟨M, hM, hconf⟩ := exists_isConfining_of_le d
  set A : ℝ → Set ℝ := fun y ↦ {s | 0 < s ∧ IsConfining d s (-y) 1} with hA
  have hMA : ∀ y, 0 ≤ y → M * (1 + y) ∈ A y := fun y hy ↦ ⟨by positivity, hconf y hy⟩
  have hlow : ∀ y, 0 ≤ y → ∀ s ∈ A y, r⁻¹ ≤ s := fun y hy s hs ↦ by
    by_contra! h
    refine ((hsharp hs.1 one_pos).2 ?_).1
      (hs.2.mono hs.1 one_pos one_pos le_rfl le_rfl (by linarith))
    rwa [lt_inv_comm₀ hs.1 hr, ← one_div, lt_div_iff₀ hs.1] at h
  have hbdd : ∀ y, 0 ≤ y → BddBelow (A y) := fun y hy ↦ ⟨r⁻¹, hlow y hy⟩
  have h0 : sInf (A 0) = r⁻¹ := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun s hs ↦ csInf_le (hbdd 0 le_rfl) ?_)
      (le_csInf ⟨_, hMA 0 le_rfl⟩ (hlow 0 le_rfl))
    have hs0 : 0 < s := (inv_pos.2 hr).trans hs
    refine ⟨hs0, ?_⟩
    rw [neg_zero]
    exact (hsharp hs0 one_pos).1 (by rwa [inv_lt_iff_one_lt_mul₀' hr] at hs)
  refine ⟨fun y ↦ sInf (A y), M, by dsimp only; rw [h0]; exact inv_pos.2 hr, ?_, fun y hy ↦
    csInf_le (hbdd y hy) (hMA y hy), fun {a β T} ha hβ hT ↦ ?_⟩
  · intro y hy y' hy' hyy
    exact csInf_le_csInf (hbdd y hy) ⟨_, hMA y' hy'⟩ fun s hs ↦
      ⟨hs.1, hs.2.mono hs.1 one_pos one_pos le_rfl (neg_nonpos.2 hy) (by linarith)⟩
  · have hy : 0 ≤ |β| / T := by positivity
    have e1 : -(|β| / T) = T⁻¹ * β := by
      rw [abs_of_nonpos hβ, neg_div, neg_neg, div_eq_inv_mul]
    dsimp only
    refine ⟨fun h ↦ ?_, fun h hc ↦ ?_, fun h ↦ ?_⟩
    · rw [mul_comm, ← lt_div_iff₀ hT, div_eq_inv_mul a] at h
      obtain ⟨s, hs, hsa⟩ := exists_lt_of_csInf_lt ⟨_, hMA _ hy⟩ h
      exact hs.2.mono hs.1 one_pos hT (by rw [inv_one, one_mul]; exact hsa.le) hβ
        (by rw [inv_one, one_mul, e1])
    · rw [mul_comm, ← div_lt_iff₀ hT, div_eq_inv_mul a] at h
      refine h.not_ge (csInf_le (hbdd _ hy) ⟨by positivity, ?_⟩)
      exact hc.mono ha hT one_pos (by rw [inv_one, one_mul]) (neg_nonpos.2 hy)
        (by rw [inv_one, one_mul, e1])
    · rw [h0] at h
      refine ((hsharp ha hT).2 ?_).2.mono ha hT hT le_rfl le_rfl
        (mul_le_mul_of_nonneg_left hβ (inv_pos.2 hT).le)
      rwa [← div_eq_mul_inv, lt_div_iff₀ hr, mul_comm] at h

end Torus

end GroupElement

end LGT

end
