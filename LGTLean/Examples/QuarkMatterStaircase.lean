/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermionExpansion
import LGTLean.Examples.FreeVertexCoefficients
import LGTLean.Examples.FreeVertexSecondOrder
import LGTLean.Examples.FreeVertexTorus
import LGTLean.Examples.MasslessVacuaTorus
import LGTLean.Gauge.Z2Chains

/-!
# The densities of quark matter in `SU(N)` at strong coupling

The Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 3`, with staggered quarks of mass `M` on the torus
`(ℤ/L)^d`, `4 d ∣ L`, without truncation of the links:

`H = a ∑_e E_e² + ∑_v m_v ψ†_v ψ_v + ∑_e t_e (ψ†_x U_e ψ_y + h.c.) + ∑_p (β_p tr U_p + h.c.)`,

`m_v = ± M` with opposite signs at neighbours, `|t_e| = τ` for all links, `β_p` the same for all
plaquettes of the same plane, `τ, |β_p| ≤ θ`. Let `σ = a C_F` and

`W = (2 N / (σ + 2 M)³ + N / (σ (σ + 2 M)²)) τ⁴`.

`LGT.YangMills.IsQuarkLinkBasis.exists_densities`: **the density of the quarks is a staircase, for
every dimension `d ≥ 1`.** There are `x₀ > 0` and `C₀`, which depend on `N` and `d` only, such that
for `θ ≤ x₀ min(σ, M)` there is `μ_c` with

`|μ_c - M - 2 d τ² / (2 M + σ)| ≤ C₀ θ⁴ / min(σ, M)³`

and the following property. Let
`k = 0, 1, …, 2 d` and let the chemical potential `μ` be in the interval from
`μ_c + (2 d W / N) (k - 1)` to `μ_c + (2 d W / N) k`, at a distance of at least `η` from its ends.
Then the number of the quarks in a gauge-invariant state of lowest energy at `μ` is

`(N |V| / 2) (1 + k / (2 d))` up to `C₀ θ⁵ |V| / (min(σ, M)⁴ η)`.

So for small `θ/M`, `θ/σ`, with `τ` of the order `θ`, and away from the corners there are the
densities `k/(2 d)` of baryons on the empty sublattice, up to an error `O(θ)` that does not depend
on the size of the lattice.

*Reason.* A baryon on a vertex of the empty sublattice `A` blocks hops from its neighbours, and two
baryons with a common neighbour have the energy `W > 0`. The energy to the fourth order is a sum of
convex functions of the numbers `n_z` of full neighbours of the vertices `z` of the full sublattice,
and there are fillings with `n_z = k` for all `z`. `N ≥ 3` is used in two places: a baryon can move
only in the order `t^{2 N}`, which is higher than the fourth, and the moments of the link variable.

**What is not shown.** The state of lowest energy need not be unique, and it is not claimed that it
is a crystal or has a gap; for `d ≥ 2` there are many fillings with `n_z = k`. The number `μ_c` is
known to the second order only; its uncertainty is of the order of the steps. The theorem is on the
site picture of the states (`LGT.YangMills.MatterSites.physicalSubspace`); that for the lowest
energies `LGT.YangMills.quarkEnergy` is in `LGTLean/Examples/QuarkMatterPhases.lean`. The parameters
are those of strong coupling at a fixed lattice spacing; nothing is claimed on the continuum limit.
-/

open LGT.Z2Chains (oneBit)
open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct InnerProductSpace

noncomputable section

attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites

/-! ### The energies with a given number of quarks -/

section Energies

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]

/-- **The mean energies of the normalized gauge-invariant states with `N₁` quarks**, for the
Hamiltonian with the electric coupling `a₀`, the masses `m_v`, the hopping amplitudes `t_e` and the
coefficients `β_p` of the plaquettes. -/
def quarkEnergies (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (Λ : Lattice V E)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) (a₀ : ℝ) (m : V → ℝ) (r : V ↪ ℕ)
    (N₁ : ℕ) : Set ℝ :=
  {e | ∃ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
      numberSubspace κ V E Finset.card N₁, ‖ψ‖ = 1 ∧
    ∃ φ : ConfigL2 (E ⊕ V) (κ × Finset n),
      (∀ x, φ x = ((MatterLattice.latticeEnergy ev (fun _ ↦ a₀) (fun v S ↦ m v * S.card) x : ℝ) :
        ℂ) * ψ x) ∧
      (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re = e}

variable {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {Ji M : ℝ}
  {s : V → Bool} {a₀ : ℝ} {ev : κ → ℝ}

omit [DecidableEq V] [DecidableEq E] [LinearOrder n] [Fintype P] in
/-- The energy with the masses `± M` is that above the filled sublattice, up to a constant and the
energy `M` for every quark. -/
theorem latticeEnergy_eq_freeEnergy (hadd : ∀ e k, u false e k + u true e k = a₀ * ev k)
    {m : V → ℝ} (hms : ∀ v, m v = if s v then -M else M) {x : E ⊕ V → κ × Finset n}
    (hx : ∀ c, idleValue o ∅ c x = 1) :
    MatterLattice.latticeEnergy ev (fun _ ↦ a₀) (fun v S ↦ m v * S.card) x =
      ∑ i, freeEnergy o u s (2 * M) Ji i x + (M * totalNumber Finset.card x -
        2 * M * (Fintype.card n * (Finset.univ.filter fun v ↦ s v = true).card)) := by
  rw [sum_freeEnergy hadd, MatterLattice.latticeEnergy, Finset.sum_eq_zero fun c _ ↦
    ite_eq_left (hx c), add_zero, add_assoc]
  congr 1
  have h1 : (((Finset.univ.filter fun v ↦ s v = true).card : ℕ) : ℝ) =
      ∑ v, if s v = true then (1 : ℝ) else 0 := by simp
  rw [h1, totalNumber]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hms]
  split_ifs <;> ring

/-- The mean energies above the filled sublattice. -/
theorem mem_quarkEnergies_iff (hadd : ∀ e k, u false e k + u true e k = a₀ * ev k)
    {m : V → ℝ} (hms : ∀ v, m v = if s v then -M else M) (r : V ↪ ℕ) {N₁ : ℕ} {e : ℝ} :
    e ∈ quarkEnergies b ev o Λ plaq β t a₀ m r N₁ ↔
      ∃ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
        numberSubspace κ V E Finset.card N₁, ‖ψ‖ = 1 ∧
      ∃ φ : ConfigL2 (E ⊕ V) (κ × Finset n),
        (∀ x, φ x = ((∑ i, freeEnergy o u s (2 * M) Ji i x : ℝ) : ℂ) * ψ x) ∧
        (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re + (M * N₁ -
          2 * M * (Fintype.card n * (Finset.univ.filter fun v ↦ s v = true).card)) = e := by
  set c₀ : ℝ := M * N₁ - 2 * M * (Fintype.card n * (Finset.univ.filter fun v ↦ s v = true).card)
    with hc₀
  have key : ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
      o ∅ ⊓ numberSubspace κ V E Finset.card N₁, ∀ x,
      ((MatterLattice.latticeEnergy ev (fun _ ↦ a₀) (fun v S ↦ m v * S.card) x : ℝ) : ℂ) * ψ x =
        ((∑ i, freeEnergy o u s (2 * M) Ji i x : ℝ) : ℂ) * ψ x + (c₀ : ℂ) * ψ x :=
    fun ψ hψ x ↦ by
      by_cases hx : ψ x = 0
      · rw [hx]; simp
      · have h1 : totalNumber Finset.card x = N₁ := by
          by_contra h
          exact hx (hψ.2 x h)
        rw [latticeEnergy_eq_freeEnergy (Ji := Ji) hadd hms (o := o) (fun c ↦ by
          by_contra h
          exact hx (hψ.1.2 x c h)), h1, ← hc₀, Complex.ofReal_add, add_mul]
  have hin : ∀ (ψ φ : ConfigL2 (E ⊕ V) (κ × Finset n)), ‖ψ‖ = 1 →
      (⟪ψ, φ + (c₀ : ℂ) • ψ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re =
        (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re + c₀ := fun ψ φ hψ ↦ by
    rw [add_right_comm, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ,
      Complex.add_re]
    simp
  constructor
  · rintro ⟨ψ, hψ, hψ1, φ, hφ, he⟩
    refine ⟨ψ, hψ, hψ1, φ - (c₀ : ℂ) • ψ, fun x ↦ ?_, ?_⟩
    · rw [lp.coeFn_sub, Pi.sub_apply, hφ, key ψ hψ x, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        add_sub_cancel_right]
    · rw [← hin ψ _ hψ1, sub_add_cancel, he]
  · rintro ⟨ψ, hψ, hψ1, φ, hφ, he⟩
    refine ⟨ψ, hψ, hψ1, φ + (c₀ : ℂ) • ψ, fun x ↦ ?_, ?_⟩
    · rw [lp.coeFn_add, Pi.add_apply, hφ, key ψ hψ x, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    · rw [hin ψ _ hψ1, he]

end Energies

/-! ### The torus -/

/-- The repulsion of two baryons in terms of the smaller one of the two energies. -/
theorem repulsion_le {n : Type*} [Fintype n] {σ m₀ Δ : ℝ} (hΔ : 0 < Δ) (hσ : Δ ≤ σ)
    (hm₀ : 0 ≤ m₀) : repulsion n σ m₀ ≤ 3 * Fintype.card n / Δ ^ 3 := by
  have h1 : Δ ≤ σ + m₀ := by linarith
  have h2 : Δ ^ 3 ≤ (σ + m₀) ^ 3 := pow_le_pow_left₀ hΔ.le h1 3
  have h3 : Δ ^ 3 ≤ σ * (σ + m₀) ^ 2 := by
    calc Δ ^ 3 = Δ * Δ ^ 2 := by ring
      _ ≤ _ := mul_le_mul hσ (pow_le_pow_left₀ hΔ.le h1 2) (by positivity) (by linarith)
  have hN : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  rw [repulsion]
  calc _ ≤ 2 * (Fintype.card n : ℝ) / Δ ^ 3 + Fintype.card n / Δ ^ 3 :=
        add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)
          (div_le_div_of_nonneg_left hN (by positivity) h3)
    _ = _ := by ring

/-- The numbers in the proof of the densities. -/
private theorem staircase_bounds {N d : ℕ} (hN : 3 ≤ N) (hd : 1 ≤ d) {K Δ θ τ W : ℝ}
    (hK : 4 * d * N ≤ K) (hΔ : 0 < Δ) (hθ : 0 < θ) (hτ0 : 0 ≤ τ) (hτ : τ ≤ θ)
    (hle : θ ≤ 1 / (1600 * K) * Δ) (hW0 : 0 ≤ W) (hW : W ≤ 3 * N / Δ ^ 3) :
    K * θ / (Δ / 4) ≤ 1 / 400 ∧ ∀ κ₁ j : ℝ, |κ₁| ≤ 13 * (K * θ / (Δ / 4)) * (Δ / 4) →
      |j| ≤ 2 * d → |κ₁ + (2 * d : ℕ) * (W * τ ^ 4) * j| ≤ Δ / 4 / 2 := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK0 : 12 ≤ K := by nlinarith
  have hy : θ / Δ ≤ 1 / (1600 * K) := (div_le_iff₀ hΔ).2 hle
  have hy0 : 0 < θ / Δ := div_pos hθ hΔ
  have hyK : 1600 * K * (θ / Δ) ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1600 * K)).1 hy
    linarith
  have hKθ : K * θ = K * (θ / Δ) * Δ := by field_simp
  refine ⟨?_, fun κ₁ j hκ hj ↦ ?_⟩
  · rw [div_le_iff₀ (by positivity), hKθ]
    nlinarith
  · have h1 : 13 * (K * θ / (Δ / 4)) * (Δ / 4) = 13 * (K * θ) := by field_simp
    rw [h1, hKθ] at hκ
    have h2 : W * τ ^ 4 ≤ 3 * N * (θ / Δ) ^ 4 * Δ := by
      calc W * τ ^ 4 ≤ 3 * N / Δ ^ 3 * θ ^ 4 :=
            mul_le_mul hW (pow_le_pow_left₀ hτ0 hτ 4) (by positivity) (by positivity)
        _ = _ := by field_simp
    have h3 : 0 ≤ W * τ ^ 4 := by positivity
    have h4 : |((2 * d : ℕ) : ℝ) * (W * τ ^ 4) * j| ≤ 12 * d ^ 2 * N * (θ / Δ) ^ 4 * Δ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      push_cast
      calc 2 * (d : ℝ) * (W * τ ^ 4) * |j| ≤ 2 * d * (3 * N * (θ / Δ) ^ 4 * Δ) * (2 * d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hj (abs_nonneg _)
              (by positivity)
        _ = _ := by ring
    set y := θ / Δ with hy'
    have h5 : d * N * y ≤ 1 / 6400 := by nlinarith
    have hdy : d * y ≤ 1 / 6400 := by nlinarith [mul_pos (by linarith : (0 : ℝ) < d) hy0]
    have hy1 : y ≤ 1 := by nlinarith
    have h6 : 12 * d ^ 2 * N * y ^ 4 ≤ 1 / 100 := by
      have h7 : (d * N * y) * (d * y) ≤ 1 / 6400 * (1 / 6400) :=
        mul_le_mul h5 hdy (by positivity) (by norm_num)
      have h8 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
      calc 12 * (d : ℝ) ^ 2 * N * y ^ 4 = 12 * ((d * N * y) * (d * y)) * y ^ 2 := by ring
        _ ≤ 12 * (1 / 6400 * (1 / 6400)) * 1 :=
            mul_le_mul (by linarith) h8 (by positivity) (by norm_num)
        _ ≤ _ := by norm_num
    refine (abs_add_le _ _).trans ((add_le_add hκ h4).trans ?_)
    have h9 : 13 * (K * y * Δ) ≤ 13 / 1600 * Δ := by nlinarith
    have h10 := mul_le_mul_of_nonneg_right h6 hΔ.le
    linarith

/-- The constant in the size of the couplings, for the exponential weight `c₀`. -/
def couplingConstant (N d : ℕ) (c₀ : ℝ) : ℝ :=
  ((2 * d : ℕ) : ℝ) * Real.exp (c₀ * (4 : ℕ)) *
    ((((4 * N ^ 2 + 1) ^ 4 : ℕ) : ℝ) ^ (4 * 4) * (2 * N))

theorem le_couplingConstant {N d : ℕ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    4 * d * N ≤ couplingConstant N d c₀ := by
  have h1 : (1 : ℝ) ≤ Real.exp (c₀ * (4 : ℕ)) := Real.one_le_exp (by positivity)
  have h2 : (1 : ℝ) ≤ (((4 * N ^ 2 + 1) ^ 4 : ℕ) : ℝ) ^ (4 * 4) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
  calc (4 : ℝ) * d * N = ((2 * d : ℕ) : ℝ) * 1 * (1 * (2 * N)) := by push_cast; ring
    _ ≤ _ := by rw [couplingConstant]; gcongr

/-- **The two sublattices** for a staggered mass: `s = true` are the vertices with the mass `-M`,
half of all vertices. -/
theorem IsStaggeredMass.exists_colour {L d N : ℕ} [NeZero L] {M : ℝ} {m : (Fin d → ZMod L) → ℝ}
    (hm : IsStaggeredMass L d M m) (hN : 0 < N) (hM : 0 < M) (hd : 1 ≤ d) :
    ∃ s : (Fin d → ZMod L) → Bool, (∀ v, m v = if s v then -M else M) ∧
      (∀ e, s ((hypercubicTorus L d).dst e) = !s ((hypercubicTorus L d).src e)) ∧
      (2 * (Finset.univ.filter fun v ↦ s v = true).card : ℝ) = Fintype.card (Fin d → ZMod L) := by
  have hms : ∀ v, m v = if decide (m v < 0) = true then -M else M := fun v ↦ by
    have h1 := hm.abs_eq v
    by_cases h : m v < 0
    · rw [ite_eq_left (decide_eq_true h), ← h1, abs_of_neg h, neg_neg]
    · rw [ite_eq_right fun h' ↦ h (of_decide_eq_true h'), ← h1, abs_of_nonneg (not_lt.1 h)]
  refine ⟨fun v ↦ decide (m v < 0), hms, fun e ↦ ?_, ?_⟩
  · have h1 := hm.neg e
    beta_reduce
    by_cases h : m ((hypercubicTorus L d).src e) < 0
    · rw [decide_eq_true h, decide_eq_false (by rw [h1]; linarith)]
      rfl
    · have h2 := hm.abs_eq ((hypercubicTorus L d).src e)
      rw [abs_of_nonneg (not_lt.1 h)] at h2
      rw [decide_eq_false h, decide_eq_true (by rw [h1]; linarith)]
      rfl
  · have h1 := hm.two_mul_vacuumNumber (n := Fin N) hM hd
    rw [vacuumNumber_eq_mul, Fintype.card_fin, mul_left_comm] at h1
    have h2 := Nat.eq_of_mul_eq_mul_left hN h1
    have h3 : (Finset.univ.filter fun v ↦ decide (m v < 0) = true) =
        Finset.univ.filter fun v ↦ m v < 0 := Finset.filter_congr fun v _ ↦ decide_eq_true_iff
    rw [h3]
    exact_mod_cast h2

/-- **The model on the torus**: the energies `u` of the links, the full sublattice `s` and the
energy `κ₁` of one full vertex of the empty sublattice, with the couplings as bounded families for
every exponential weight. -/
structure IsTorusModel {N : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → lieAlgebra (specialUnitaryHom (Fin N))) {κ : Type}
    (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ) {d L : ℕ}
    [NeZero L] (r : (Fin d → ZMod L) ↪ ℕ) (a₀ M θ τ : ℝ) (m : (Fin d → ZMod L) → ℝ)
    (β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ)
    (t : (Fin d → ZMod L) × Fin d → ℂ) (u : Bool → (Fin d → ZMod L) × Fin d → κ → ℝ)
    (s : (Fin d → ZMod L) → Bool) (κ₁ : ℝ) : Prop where
  /-- The energies. -/
  free : IsFreeModel o u (min (a₀ * fundamentalCasimir (Fin N)) M / 4) (2 * M) s a₀
    (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L d)
      (min (a₀ * fundamentalCasimir (Fin N)) M / 4)
  /-- The masses. -/
  mass_eq : ∀ v, m v = if s v then -M else M
  /-- Half of the vertices are full. -/
  card_full : (2 * (Finset.univ.filter fun v ↦ s v = true).card : ℝ) =
    Fintype.card (Fin d → ZMod L)
  /-- The energies of the links are gauge invariant. -/
  commute : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ))
      (leftHom (specialUnitaryHom (Fin N)) x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom (specialUnitaryHom (Fin N)) x)
  /-- All links have the same energies. -/
  link_eq : ∀ g e e', u g e = u g e'
  /-- The energies of the fillings. -/
  filling : HasFillingEnergy r free b (hypercubicSquares L d) β t κ₁
    (repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4)
  /-- The couplings. -/
  couplings : ∀ c₀ : ℝ, 0 ≤ c₀ → ∃ w : Finset ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L)) → ℝ,
    IsBoundedFamily (freeEnergy o u s (2 * M) (min (a₀ * fundamentalCasimir (Fin N)) M / 4))
      freeSupport (min (a₀ * fundamentalCasimir (Fin N)) M / 4)
      (freeSpace b (hypercubicTorus L d) o u (min (a₀ * fundamentalCasimir (Fin N)) M / 4) (2 * M)
        s r) (∑ i, couplingFamily b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) w ∧
      HasWeight c₀ w (couplingConstant N d c₀ * θ /
        (min (a₀ * fundamentalCasimir (Fin N)) M / 4))
  /-- The energy of one full vertex to the second order. -/
  abs_sub_le : |κ₁ - (2 * d : ℕ) * (N * τ ^ 2 / (a₀ * fundamentalCasimir (Fin N) + 2 * M))| ≤
    6 * 10 ^ 5 * (couplingConstant N d 4 * θ / (min (a₀ * fundamentalCasimir (Fin N)) M / 4)) ^ 4 *
      (min (a₀ * fundamentalCasimir (Fin N)) M / 4)
  /-- The size of the energy of one full vertex. -/
  abs_le : |κ₁| ≤ 13 * (couplingConstant N d 4 * θ /
    (min (a₀ * fundamentalCasimir (Fin N)) M / 4)) * (min (a₀ * fundamentalCasimir (Fin N)) M / 4)

/-- **The model on the torus** for couplings of the size `θ ≤ min(σ, M) / (1600 K)`, `K` the
constant of the couplings for the weight `4`. The energies `w a₀` of a link do not depend on the
lattice. -/
theorem IsQuarkLinkBasis.exists_linkEnergy {N : ℕ}
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hN : 3 ≤ N) (hq : IsQuarkLinkBasis μ T b ev o) :
    ∃ w : ℝ → Bool → κ → ℝ, ∀ {d : ℕ}, 1 ≤ d → ∀ {L : ℕ} [NeZero L], 3 ≤ L →
      ∀ (r : (Fin d → ZMod L) ↪ ℕ) {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {t : (Fin d → ZMod L) × Fin d → ℂ}, 0 < a₀ → 0 < M → 0 < θ →
      IsStaggeredMass L d M m → (∀ p, ‖β p‖ ≤ θ) → (∀ p p', p.2 = p'.2 → β p = β p') →
      (∀ e, ‖t e‖ = τ) → τ ≤ θ →
      θ ≤ 1 / (1600 * couplingConstant N d 4) * min (a₀ * fundamentalCasimir (Fin N)) M →
      ∃ s κ₁, IsTorusModel T b ev o r a₀ M θ τ m β t (fun g _ ↦ w a₀ g) s κ₁ := by
  classical
  have : NeZero N := ⟨by omega⟩
  obtain ⟨u₀, hb, ⟨f, hUl⟩, hu, hQ, hmodel⟩ := hq
  refine ⟨fun a₀ g ↦ splitEnergy (fun _ : Unit ↦ a₀) ev u₀ g (), ?_⟩
  intro d hd L _ hL3 r a₀ M θ τ m β t ha₀ hM hθ hm hβ hβt ht hτ hle
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hU := specialUnitaryHom_mem (n := Fin N)
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have : Nonempty κ := ⟨o⟩
  set K := couplingConstant N d 4 with hKdef
  have hK : 4 * d * N ≤ K := le_couplingConstant (by norm_num)
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have : Fact (1 < L) := ⟨by omega⟩
  set σ := a₀ * fundamentalCasimir (Fin N) with hσ
  have hσ0 : 0 < σ := mul_pos ha₀ hC
  set Δ := min σ M with hΔdef
  have hΔ : 0 < Δ := lt_min hσ0 hM
  have hτ0 : 0 ≤ τ := by rw [← ht (0, ⟨0, hd⟩)]; exact norm_nonneg _
  -- the two sublattices
  obtain ⟨s, hms, hs, hB⟩ := hm.exists_colour (N := N) (by omega) hM hd
  -- the model
  obtain ⟨hQm, htr, -⟩ := hmodel (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d)
    (β := 0) (t := 0) (s := s) r hs (fun p ↦ (hypercubicSquares_nodup p).1)
    (fun p ↦ by rw [card_links_hypercubicSquares]; omega)
    (fun p p' ↦ links_hypercubicSquares_injective) ha₀ (by simp) (by simp)
  have hJσ : Δ / 4 ≤ a₀ * fundamentalCasimir (Fin N) / 4 := by
    linarith [min_le_left σ M]
  have hfree : IsFreeModel o (splitEnergy (fun _ ↦ a₀) ev u₀) (Δ / 4) (2 * M) s a₀
      (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L d) (Δ / 4) :=
    { vacuum := hQm.vacuum
      pos := by linarith
      le_electric := fun g e k hk ↦ hJσ.trans (hQm.le_electric g e k hk)
      add_eq := hQm.add_eq
      casimir := hQm.casimir
      flux_pos := hC
      coupling_pos := ha₀
      le_mass := by linarith [min_le_right σ M]
      le_idle := le_rfl
      bipartite := hs }
  have hsp := hasSimplePlaquettes_torus (d := d) hL3
  -- the couplings
  have hfam := fun c₀ : ℝ ↦ fun hc₀ : 0 ≤ c₀ ↦ isBoundedFamily_free (Λ := hypercubicTorus L d)
    (plaq := hypercubicSquares L d) (β := β) (t := t) (o := o)
    (u := splitEnergy (fun _ ↦ a₀) ev u₀) (Ji := Δ / 4) (m₀ := 2 * M) (s := s) hl hr hU r hUl hu
    (a := fun _ ↦ a₀) (fun _ ↦ ha₀.ne') (fun _ _ ↦ rfl) hQm.add_eq
    (fun p ↦ (hypercubicSquares_nodup p).2) (by nlinarith) (J := Δ / 4) (by linarith) hθ.le hβ
    (fun e ↦ (ht e).le.trans hτ) (k := 4) (d := 2 * d)
    (card_fermionSites_le fun p ↦ card_links_hypercubicSquares p)
    (fun c ↦ by convert card_filter_fermionSites_hypercubicTorus_le hd c) (c₀ := c₀) hc₀
  have hcoup : ∀ c₀ : ℝ, 0 ≤ c₀ → ∃ w, IsBoundedFamily
      (freeEnergy o (splitEnergy (fun _ ↦ a₀) ev u₀) s (2 * M) (Δ / 4)) freeSupport (Δ / 4)
      (freeSpace b (hypercubicTorus L d) o (splitEnergy (fun _ ↦ a₀) ev u₀) (Δ / 4) (2 * M) s r)
      (∑ i, couplingFamily b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) w ∧
        HasWeight c₀ w (couplingConstant N d c₀ * θ / (Δ / 4)) := fun c₀ hc₀ ↦ by
    obtain ⟨w, hw, hwt⟩ := hfam c₀ hc₀
    refine ⟨w, hw, ?_⟩
    have h1 : ((2 * d : ℕ) : ℝ) * Real.exp (c₀ * (4 : ℕ)) *
        ((((4 * N ^ 2 + 1) ^ 4 : ℕ) : ℝ) ^ (4 * 4) * (2 * Fintype.card (Fin N) * θ) / (Δ / 4)) =
          couplingConstant N d c₀ * θ / (Δ / 4) := by
      rw [couplingConstant, Fintype.card_fin]
      ring
    rwa [h1] at hwt
  obtain ⟨w, hw, hwt'⟩ := hcoup 4 (by norm_num)
  set a := K * θ / (Δ / 4) with hadef
  have ha0 : 0 < a := by positivity
  set W := repulsion (Fin N) σ (2 * M) with hW
  have hW0 : 0 ≤ W := by rw [hW, repulsion]; positivity
  have hWle : W ≤ 3 * N / Δ ^ 3 := by
    have h1 := repulsion_le (n := Fin N) hΔ (min_le_left σ M) (by linarith : 0 ≤ 2 * M)
    rwa [Fintype.card_fin] at h1
  obtain ⟨ha, hslope⟩ := staircase_bounds hN hd hK hΔ hθ hτ0 hτ hle hW0 hWle
  rw [← hadef] at ha hslope
  -- the central element
  obtain ⟨z₀, ζ, hζ, hz₀⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by rw [Fintype.card_fin]; omega)
  have hζN : ζ ^ Fintype.card (Fin N) = 1 := hζ.pow_eq_one
  have hN0 : Fintype.card (Fin N) ≠ 0 := Fintype.card_ne_zero
  have hζ' : IsPrimitiveRoot (ζ : ℂ) (Fintype.card (Fin N)) := IsPrimitiveRoot.coe_units_iff.2 hζ
  have hΛ := eq_of_ends_torus (s := s) (d := d) hL3
  -- the vertices of `A` are equivalent
  have heq : ∀ x x', s x = false → s x' = false →
      fillingEnergy b (hypercubicSquares L d) β t r hfree (oneBit x) =
        fillingEnergy b (hypercubicSquares L d) β t r hfree (oneBit x') := fun x x' hx hx' ↦ by
    have h1 := fillingEnergy_comp_symm r hfree hU hUl hb htr (β := β) (t := t) hsp hz₀ hN0 hζN hζ1
      hΛ (MatterLattice.isLatticeSymmetry_hypercubicTorus (x' - x))
      (fun v ↦ colour_add_torus hs hx hx' v) (fun _ _ _ ↦ rfl) (fun p ↦ hβt _ _ rfl) ht
      (oneBit x)
    rw [← h1]
    refine congrArg _ (funext fun v ↦ ?_)
    change decide (v + -(x' - x) = x) = decide (v = x')
    rw [← sub_eq_add_neg]
    refine decide_eq_decide.2 ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← sub_add_cancel v (x' - x), h]; abel
    · rw [h]; abel
  obtain ⟨x₀, hx₀⟩ : ∃ x, s x = false := by
    by_cases h : s 0 = false
    · exact ⟨0, h⟩
    · refine ⟨0 + Pi.single ⟨0, hd⟩ 1, (hs (0, ⟨0, hd⟩)).trans ?_⟩
      change (!s 0) = false
      rw [Bool.not_eq_false] at h
      rw [h]; rfl
  have hE := exists_hasFillingEnergy r hfree hU hUl hb htr (β := β) (t := t) hsp hQ hz₀ hN0 hζN hζ1
    hΛ ht heq (by linarith) hx₀
  have hκ₂ := abs_oneFilled_sub_second_le r hfree hU hUl hb htr (β := β) (t := t) hsp hQ hz₀ hN0
    hζN hζ1 hΛ ht hw hwt' ha0.le (card_freeEnd_torus hs hL3 x₀ hx₀)
  have hκ := abs_fillingEnergy_oneFilled_sub_le r hfree hU hUl hb htr hsp hw hwt' ha0 ha x₀
  set κ₁ := fillingEnergy b (hypercubicSquares L d) β t r hfree (oneBit x₀) -
    fillingEnergy b (hypercubicSquares L d) β t r hfree fun _ ↦ false
  refine ⟨s, κ₁, hfree, hms, hB, htr, fun _ _ _ ↦ rfl, hE, hcoup, ?_, hκ⟩
  rwa [Fintype.card_fin] at hκ₂

/-- **The model on the torus** for couplings of the size `θ ≤ min(σ, M) / (1600 K)`, `K` the
constant of the couplings for the weight `4`. -/
theorem IsQuarkLinkBasis.exists_isTorusModel {N : ℕ}
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hN : 3 ≤ N) (hq : IsQuarkLinkBasis μ T b ev o) {d : ℕ} (hd : 1 ≤ d) {L : ℕ} [NeZero L]
    (hL3 : 3 ≤ L) (r : (Fin d → ZMod L) ↪ ℕ) {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
    {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
    {t : (Fin d → ZMod L) × Fin d → ℂ} (ha₀ : 0 < a₀) (hM : 0 < M) (hθ : 0 < θ)
    (hm : IsStaggeredMass L d M m) (hβ : ∀ p, ‖β p‖ ≤ θ) (hβt : ∀ p p', p.2 = p'.2 → β p = β p')
    (ht : ∀ e, ‖t e‖ = τ) (hτ : τ ≤ θ) (hle : θ ≤ 1 / (1600 * couplingConstant N d 4) *
      min (a₀ * fundamentalCasimir (Fin N)) M) :
    ∃ u s κ₁, IsTorusModel T b ev o r a₀ M θ τ m β t u s κ₁ := by
  obtain ⟨w, hw⟩ := hq.exists_linkEnergy hN
  obtain ⟨s, κ₁, h⟩ := hw hd hL3 r ha₀ hM hθ hm hβ hβt ht hτ hle
  exact ⟨_, s, κ₁, h⟩

/-- **The onset** `μ_c = M + κ₁ / N` to the second order. -/
theorem IsTorusModel.abs_onset_sub_le {N : ℕ} (hN : 1 ≤ N) {ι : Type*} [Fintype ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ} {d L : ℕ}
    [NeZero L] {r : (Fin d → ZMod L) ↪ ℕ} {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
    {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
    {t : (Fin d → ZMod L) × Fin d → ℂ} {u : Bool → (Fin d → ZMod L) × Fin d → κ → ℝ}
    {s : (Fin d → ZMod L) → Bool} {κ₁ : ℝ} (hmod : IsTorusModel T b ev o r a₀ M θ τ m β t u s κ₁)
    (ha₀ : 0 < a₀) (hM : 0 < M) [Nontrivial (Fin N)] :
    |M + κ₁ / N - (M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
      384 * 10 ^ 5 * couplingConstant N d 4 ^ 4 * θ ^ 4 /
        min (a₀ * fundamentalCasimir (Fin N)) M ^ 3 := by
  have hκ₂ := hmod.abs_sub_le
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set σ := a₀ * fundamentalCasimir (Fin N) with hσ
  have hσ0 : 0 < σ := mul_pos ha₀ fundamentalCasimir_pos
  set Δ := min σ M with hΔdef
  have hΔ : 0 < Δ := lt_min hσ0 hM
  set K := couplingConstant N d 4
  have hD0 : 0 < 2 * M + σ := by linarith
  have h1 : M + κ₁ / N - (M + 2 * d * τ ^ 2 / (2 * M + σ)) =
      (κ₁ - (2 * d : ℕ) * (N * τ ^ 2 / (σ + 2 * M))) / N := by
    rw [add_comm σ]
    push_cast
    field_simp
    ring
  have h2 : 6 * 10 ^ 5 * (K * θ / (Δ / 4)) ^ 4 * (Δ / 4) =
      384 * 10 ^ 5 * K ^ 4 * θ ^ 4 / Δ ^ 3 := by field_simp; ring
  rw [h2] at hκ₂
  rw [h1, abs_div, abs_of_pos hN0]
  exact (div_le_self (abs_nonneg _) hN').trans hκ₂

/-- **The corners of the energy as a function of the number of quarks in `SU(N)`, `N ≥ 3`, at strong
coupling.** The constants `x₀` and `C₀` depend on `N` and `d` only. Let `4 d ∣ L`, let the quarks
have staggered masses `± M` and hopping amplitudes with `|t_e| = τ`, and let `β_p` depend only on
the plane of the plaquette; all couplings are at most `θ ≤ x₀ min(σ, M)`, `σ = a₀ C_F`. For
`μ_c = M + κ₁ / N`, `κ₁` the energy of one full vertex of the empty sublattice,
`|μ_c - (M + 2 d τ² / (2 M + σ))| ≤ C₀ θ⁴ / min(σ, M)³`, and for `k = 0, …, 2 d`
there is a state with `M₁ = (N |V| / 2) (1 + k / (2 d))` quarks such that the energies `e` of all
states with any number `N₁` of quarks lie above the two lines through its energy with the slopes
`μ_c + (2 d W / N) j`, `j = k - 1, k`, up to `C₀ θ⁵ |V| / min(σ, M)⁴`. Here
`W = (2 N / (σ + 2 M)³ + N / (σ (σ + 2 M)²)) τ⁴`. -/
theorem IsQuarkLinkBasis.exists_corners {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {d : ℕ} (hd : 1 ≤ d) :
    ∃ x₀ C₀ : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ ∀ {L : ℕ} [NeZero L], 4 * d ∣ L →
      ∀ (r : (Fin d → ZMod L) ↪ ℕ) {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {t : (Fin d → ZMod L) × Fin d → ℂ},
      0 < a₀ → 0 < M → 0 < θ → IsStaggeredMass L d M m →
      (∀ p, ‖β p‖ ≤ θ) → (∀ p p', p.2 = p'.2 → β p = β p') → (∀ e, ‖t e‖ = τ) → τ ≤ θ →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      ∃ u s κ₁, IsTorusModel T b ev o r a₀ M θ τ m β t u s κ₁ ∧
        |M + κ₁ / N - (M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
          C₀ * θ ^ 4 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 3 ∧
        ∀ k ≤ 2 * d, ∃ M₁ : ℕ,
          (M₁ : ℝ) = N * Fintype.card (Fin d → ZMod L) / 2 * (1 + k / (2 * d)) ∧
          ∃ e₀ ∈ quarkEnergies b ev o (hypercubicTorus L d) (hypercubicSquares L d) β t a₀ m r M₁,
          ∀ N₁ : ℕ, ∀ e ∈ quarkEnergies b ev o (hypercubicTorus L d) (hypercubicSquares L d)
            β t a₀ m r N₁, ∀ j : ℝ, j = k - 1 ∨ j = k →
            e₀ + (M + κ₁ / N + 2 * d *
              (repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4) / N * j) *
                (N₁ - M₁) -
              C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 *
                Fintype.card (Fin d → ZMod L) ≤ e := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨u₀, hb, ⟨f, hUl⟩, hu, hQ, hmodel⟩ := hq
  have hU := specialUnitaryHom_mem (n := Fin N)
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have : Nonempty κ := ⟨o⟩
  -- the constants
  set K := couplingConstant N d 4 with hKdef
  have hK : 4 * d * N ≤ K := le_couplingConstant (by norm_num)
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  refine ⟨1 / (1600 * K), 4 * 10 ^ 7 * K ^ 4 + 2 * 10 ^ 9 * (4 * K) ^ 5 * (d + 1), by positivity,
    by positivity, ?_⟩
  intro L _ hL r a₀ M θ τ m β t ha₀ hM hθ hm hβ hβt ht hτ hle
  have hL3 : 3 ≤ L := by have := Nat.le_of_dvd (NeZero.pos L) hL; omega
  obtain ⟨u, s, κ₁, hmod⟩ := IsQuarkLinkBasis.exists_isTorusModel hN
    ⟨u₀, hb, ⟨f, hUl⟩, hu, hQ, hmodel⟩ hd hL3 r ha₀ hM hθ hm hβ hβt ht hτ hle
  have : Fact (1 < L) := ⟨by omega⟩
  have hs := hmod.free.bipartite
  have hms := hmod.mass_eq
  have hB := hmod.card_full
  have htr := hmod.commute
  have hκ₂ := hmod.abs_sub_le
  have hκ := hmod.abs_le
  have hE := hmod.filling
  have hfree := hmod.free
  have hsp := hasSimplePlaquettes_torus (d := d) hL3
  obtain ⟨w, hw, hwt'⟩ := hmod.couplings 4 (by norm_num)
  set σ := a₀ * fundamentalCasimir (Fin N) with hσ
  have hσ0 : 0 < σ := mul_pos ha₀ hC
  set Δ := min σ M with hΔdef
  have hΔ : 0 < Δ := lt_min hσ0 hM
  have hτ0 : 0 ≤ τ := by rw [← ht (0, ⟨0, hd⟩)]; exact norm_nonneg _
  rw [← hKdef] at hκ₂ hκ hwt'
  set a := K * θ / (Δ / 4) with hadef
  have ha0 : 0 < a := by positivity
  set W := repulsion (Fin N) σ (2 * M) with hW
  have hW0 : 0 ≤ W := by rw [hW, repulsion]; positivity
  have hWle : W ≤ 3 * N / Δ ^ 3 := by
    have h1 := repulsion_le (n := Fin N) hΔ (min_le_left σ M) (by linarith : 0 ≤ 2 * M)
    rwa [Fintype.card_fin] at h1
  obtain ⟨ha, hslope⟩ := staircase_bounds hN hd hK hΔ hθ hτ0 hτ hle hW0 hWle
  rw [← hadef] at ha hslope
  obtain ⟨z₀, ζ, hζ, hz₀⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hζ' : IsPrimitiveRoot (ζ : ℂ) (Fintype.card (Fin N)) := IsPrimitiveRoot.coe_units_iff.2 hζ
  have hD0 : 0 < 2 * M + σ := by linarith
  refine ⟨u, s, κ₁, hmod, ?_, ?_⟩
  · refine (hmod.abs_onset_sub_le (by omega) ha₀ hM).trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    have h3 : 0 ≤ 2 * 10 ^ 9 * (4 * K) ^ 5 * ((d : ℝ) + 1) := by positivity
    have h4 : 0 ≤ K ^ 4 := by positivity
    linarith
  intro k hk
  obtain ⟨ν, hν⟩ := exists_filling_torus hs hL hk
  have hk' : (k : ℝ) ≤ 2 * d := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- the slopes
  have hNN : (N : ℝ) ≠ 0 := by positivity
  have hξ : ∀ j : ℝ, N * (κ₁ / N + 2 * d * (W * τ ^ 4) / N * j) =
      κ₁ + (2 * d : ℕ) * (W * τ ^ 4) * j := fun j ↦ by push_cast; field_simp
  have hslope' : ∀ j : ℝ, |j| ≤ 2 * d →
      Fintype.card (Fin N) * |κ₁ / N + 2 * d * (W * τ ^ 4) / N * j| ≤ Δ / 4 / 2 := fun j hj ↦ by
    have h1 := hslope κ₁ j hκ hj
    rw [← hξ, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < N)] at h1
    rwa [Fintype.card_fin]
  obtain ⟨ψ', hψ', hψ'1, φ', hφ', key⟩ := exists_tangents r hfree hU hUl hb hζ' hz₀ htr
    (by rwa [Fintype.card_fin]) (fun g ↦ (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2) hsp hw
    hwt' ha0 ha hE (card_freeEnd_torus hs hL3) hν
    (ξ₀ := κ₁ / N + 2 * d * (W * τ ^ 4) / N * (k - 1)) (ξ₁ := κ₁ / N + 2 * d * (W * τ ^ 4) / N * k)
    (by rw [Fintype.card_fin]; exact hξ _) (by rw [Fintype.card_fin]; exact hξ _)
    (hslope' _ (abs_le.2 ⟨by linarith, by linarith⟩))
    (hslope' _ (abs_le.2 ⟨by linarith, by linarith⟩))
  -- the number of the quarks of the filling
  have hcount : ((2 * d : ℕ) : ℝ) * freeNumber s ν =
      k * (Finset.univ.filter fun v ↦ s v = true).card := by
    exact_mod_cast (sum_choose_two_of_forall_eq hs (card_freeEnd_torus hs hL3) hν).2
  have hnum : ((Fintype.card (Fin N) * fullNumber s ν : ℕ) : ℝ) =
      N * Fintype.card (Fin d → ZMod L) / 2 * (1 + k / (2 * d)) := by
    rw [fullNumber_eq, Fintype.card_fin, ← hB]
    push_cast at hcount ⊢
    have h1 : (freeNumber s ν : ℝ) =
        k * (Finset.univ.filter fun v ↦ s v = true).card / (2 * d) := by
      rw [eq_div_iff (by positivity), mul_comm]
      exact hcount
    rw [h1]
    ring
  refine ⟨_, hnum, _, (mem_quarkEnergies_iff (Ji := Δ / 4) hfree.add_eq hms r).2
    ⟨ψ', hψ', hψ'1, φ', hφ', rfl⟩, fun N₁ e he j hj ↦ ?_⟩
  obtain ⟨ψ, hψ, hψ1, φ, hφ, rfl⟩ := (mem_quarkEnergies_iff (Ji := Δ / 4) hfree.add_eq hms r).1 he
  have h0 := key N₁ ψ hψ hψ1 φ hφ (κ₁ / N + 2 * d * (W * τ ^ 4) / N * j)
    (hj.imp (fun h ↦ by rw [h]) fun h ↦ by rw [h])
  -- the error
  have hcard : (Fintype.card (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) : ℝ) =
      (d + 1) * Fintype.card (Fin d → ZMod L) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [hcard] at h0
  have h1 : 6 * 10 ^ 9 * a ^ 5 * (Δ / 4) * ((d + 1) * (Fintype.card (Fin d → ZMod L) : ℝ)) =
      3 / 2 * 10 ^ 9 * (4 * K) ^ 5 * (d + 1) * θ ^ 5 / Δ ^ 4 * Fintype.card (Fin d → ZMod L) := by
    rw [hadef]; field_simp; ring
  rw [h1] at h0
  have h4 : 3 / 2 * 10 ^ 9 * (4 * K) ^ 5 * (d + 1) * θ ^ 5 / Δ ^ 4 *
      Fintype.card (Fin d → ZMod L) ≤ (4 * 10 ^ 7 * K ^ 4 + 2 * 10 ^ 9 * (4 * K) ^ 5 * (d + 1)) *
        θ ^ 5 / Δ ^ 4 * Fintype.card (Fin d → ZMod L) := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) (by positivity)
    have h2 : 0 ≤ (4 * K) ^ 5 * ((d : ℝ) + 1) := by positivity
    have h3 : 0 ≤ K ^ 4 := by positivity
    linarith
  linarith


/-- **The minimum of a function above two lines through one corner**, up to an error. -/
theorem abs_sub_le_of_corner {e e₀ x N₁ M₁ x₀ x₁ η ε C : ℝ} (hη : 0 < η)
    (h₀ : e₀ + x₀ * (N₁ - M₁) - C ≤ e) (h₁ : e₀ + x₁ * (N₁ - M₁) - C ≤ e) (hx₀ : x₀ + η ≤ x)
    (hx₁ : x ≤ x₁ - η) (hmin : e - x * N₁ ≤ e₀ - x * M₁ + ε) : |N₁ - M₁| ≤ (ε + C) / η := by
  rw [le_div_iff₀ hη]
  rcases abs_cases (N₁ - M₁) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] <;> nlinarith

/-- **The densities of quark matter in `SU(N)`, `N ≥ 3`, at strong coupling.** The constants `x₀`
and `C₀` depend on `N` and `d` only. Let `4 d ∣ L`, let the quarks have staggered masses `± M` and
hopping amplitudes with `|t_e| = τ`, and let `β_p` depend only on the plane of the plaquette; all
couplings are at most `θ ≤ x₀ min(σ, M)`, `σ = a₀ C_F`. There is `μ_c` with
`|μ_c - (M + 2 d τ² / (2 M + σ))| ≤ C₀ θ⁴ / min(σ, M)³` such that for `k = 0, …, 2 d` and
all chemical potentials `μ'` between `μ_c + (2 d W / N) (k - 1) + η` and `μ_c + (2 d W / N) k - η`,
with `W = (2 N / (σ + 2 M)³ + N / (σ (σ + 2 M)²)) τ⁴`:

if `N₁` quarks have the energy `e`, and `e - μ' N₁` is the lowest value for all numbers of quarks,
up to `ε`, then `N₁` differs from `(N |V| / 2) (1 + k / (2 d))` by at most
`(ε + C₀ θ⁵ |V| / min(σ, M)⁴) / η`. The link basis exists:
`LGT.YangMills.exists_quarkModel_specialUnitary`. -/
theorem IsQuarkLinkBasis.exists_densities {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {d : ℕ} (hd : 1 ≤ d) :
    ∃ x₀ C₀ : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ ∀ {L : ℕ} [NeZero L], 4 * d ∣ L →
      ∀ (r : (Fin d → ZMod L) ↪ ℕ) {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {t : (Fin d → ZMod L) × Fin d → ℂ},
      0 < a₀ → 0 < M → 0 < θ → IsStaggeredMass L d M m →
      (∀ p, ‖β p‖ ≤ θ) → (∀ p p', p.2 = p'.2 → β p = β p') → (∀ e, ‖t e‖ = τ) → τ ≤ θ →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      ∃ μc : ℝ, |μc - (M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
          C₀ * θ ^ 4 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 3 ∧
        ∀ k ≤ 2 * d, ∀ {μ' η ε : ℝ}, 0 < η →
        μc + 2 * d * (repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4) / N *
          (k - 1) + η ≤ μ' →
        μ' ≤ μc + 2 * d *
          (repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4) / N * k - η →
        ∀ {N₁ : ℕ} {e : ℝ}, e ∈ quarkEnergies b ev o (hypercubicTorus L d) (hypercubicSquares L d)
          β t a₀ m r N₁ →
        (∀ N₂ : ℕ, ∀ e' ∈ quarkEnergies b ev o (hypercubicTorus L d) (hypercubicSquares L d)
          β t a₀ m r N₂, e - μ' * N₁ ≤ e' - μ' * N₂ + ε) →
        |(N₁ : ℝ) - N * Fintype.card (Fin d → ZMod L) / 2 * (1 + k / (2 * d))| ≤
          (ε + C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 *
            Fintype.card (Fin d → ZMod L)) / η := by
  obtain ⟨x₀, C₀, hx₀, hC₀, H⟩ := hq.exists_corners hN hd
  refine ⟨x₀, C₀, hx₀, hC₀, ?_⟩
  intro L _ hL r a₀ M θ τ m β t ha₀ hM hθ hm hβ hβt ht hτ hle
  obtain ⟨u, s, κ₁, -, hμc, H⟩ := H hL r ha₀ hM hθ hm hβ hβt ht hτ hle
  refine ⟨M + κ₁ / N, hμc, fun k hk μ' η ε hη h₀ h₁ N₁ e he hmin ↦ ?_⟩
  obtain ⟨M₁, hM₁, e₀, he₀, H⟩ := H k hk
  rw [← hM₁]
  exact abs_sub_le_of_corner hη (H N₁ e he _ (.inl rfl)) (H N₁ e he _ (.inr rfl)) h₀ h₁
    (hmin M₁ e₀ he₀)

end YangMills

end LGT

end
