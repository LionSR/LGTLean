/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FiniteRangeRegister
import LGTLean.Net.GroundFlow
import LGTLean.Net.QuasiLocalStar

/-!
# Finite systems with their own boundary terms, and the dynamics of the infinite system

Let `Φ` be a potential of finite range on an infinite set `𝔼` of sites, and let `Φ'_i` be
potentials of finite range, with the same constants, for a sequence of finite regions `Λ_i`. Suppose
that `Φ'_i` and `Φ` have the same terms in every ball, if `i` is large enough for the ball
(`ManyBody.ConvergesLocally`). For example `Λ_i` is a torus that is cut open and placed on the
infinite lattice: the terms across the seam are not those of the infinite lattice, but the seam
moves away.

* `ManyBody.ConvergesLocally.tendsto_conj`: **the evolutions of the finite systems converge to that
  of the infinite system**, `e^{itH_i} X e^{-itH_i} → τ_t(X)` in the norm for every quasi-local `X`.
* `ManyBody.localCommutators Φ`: the pairs `(O, [H, O])` of a local operator and its commutator with
  the Hamiltonian of the infinite system.
* `ManyBody.ConvergesLocally.eventually_commutator_eq`: the commutator of a local operator with the
  Hamiltonian of the finite system is that of the infinite system for all large `i`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {𝔼 κ : Type*} [DecidableEq 𝔼] {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {ρ : 𝔼 → ℕ} {s q : ℕ} {χ K : ℝ}

/-! ### The commutators with the Hamiltonian -/

omit [DecidableEq 𝔼] in
/-- A term on other sites commutes with a local operator. -/
theorem commute_of_forall_notMem (hΦ : Potential.IsLocal (configNet 𝔼 κ) Φ) {S₀ Z : Finset 𝔼}
    (hZ : Disjoint Z S₀) {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region S₀) : Commute (Φ Z) X :=
  (configNet 𝔼 κ).commute_of_disjoint hZ (hΦ Z) hX

/-- **Only the terms near a local operator contribute to its commutator** with the Hamiltonian of a
region. -/
theorem IsFiniteRange.commutator_totalOn_eq (h : IsFiniteRange Φ ρ s q χ K) {S₀ Λ : Finset 𝔼}
    {r : ℕ} (hS : ∀ x ∈ S₀, ρ x ≤ r) (hΛ : h.ball (r + s) ⊆ Λ)
    {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hX : X ∈ (configNet 𝔼 κ).region S₀) :
    Potential.totalOn Λ Φ * X - X * Potential.totalOn Λ Φ =
      Potential.totalOn (h.ball (r + s)) Φ * X - X * Potential.totalOn (h.ball (r + s)) Φ := by
  have h1 : ∀ Λ : Finset 𝔼, Potential.totalOn Λ Φ * X - X * Potential.totalOn Λ Φ =
      ∑ Z ∈ Λ.powerset, (Φ Z * X - X * Φ Z) := fun Λ ↦ by
    rw [Potential.totalOn, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h1, h1]
  refine (Finset.sum_subset (Finset.powerset_mono.2 hΛ) fun Z _ hZ ↦ ?_).symm
  by_cases h0 : Φ Z = 0
  · rw [h0, zero_mul, mul_zero, sub_zero]
  refine sub_eq_zero.2 (commute_of_forall_notMem h.isLocal ?_ hX).eq
  rw [Finset.disjoint_left]
  intro x hx hxS
  refine hZ (Finset.mem_powerset.2 fun y hy ↦ h.mem_ball.2 ?_)
  exact (h.range Z h0 y hy x hx).trans (Nat.add_le_add_right (hS x hxS) s)

variable (Φ) in
/-- **The commutators with the Hamiltonian of the infinite system**: the pairs `(O, C)` of a local
operator `O` and an operator `C` such that `[H_Λ, O] = C` for all large finite regions `Λ`. -/
def localCommutators :
    Submodule ℂ (quasiLocalStarAlgebra 𝔼 κ × quasiLocalStarAlgebra 𝔼 κ) where
  carrier := {p | (∃ S₀, p.1.val ∈ (configNet 𝔼 κ).region S₀) ∧ ∀ᶠ Λ in atTop,
    Potential.totalOn Λ Φ * p.1.val - p.1.val * Potential.totalOn Λ Φ = p.2.val}
  add_mem' := by
    rintro p p' ⟨⟨S₀, hS⟩, h⟩ ⟨⟨S₀', hS'⟩, h'⟩
    refine ⟨⟨S₀ ∪ S₀', add_mem ((configNet 𝔼 κ).mono Finset.subset_union_left hS)
      ((configNet 𝔼 κ).mono Finset.subset_union_right hS')⟩, ?_⟩
    filter_upwards [h, h'] with Λ h1 h2
    change _ * (p.1.val + p'.1.val) - (p.1.val + p'.1.val) * _ = p.2.val + p'.2.val
    rw [← h1, ← h2, mul_add, add_mul]
    abel
  zero_mem' := ⟨⟨∅, zero_mem _⟩, Eventually.of_forall fun Λ ↦ by
    change _ * (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) - 0 * _ = 0
    rw [mul_zero, zero_mul, sub_zero]⟩
  smul_mem' := by
    rintro c p ⟨⟨S₀, hS⟩, h⟩
    refine ⟨⟨S₀, Subalgebra.smul_mem _ hS c⟩, h.mono fun Λ h1 ↦ ?_⟩
    change _ * (c • p.1.val) - (c • p.1.val) * _ = c • p.2.val
    rw [← h1, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem one_zero_mem_localCommutators : (1, 0) ∈ localCommutators Φ :=
  ⟨⟨∅, one_mem _⟩, Eventually.of_forall fun Λ ↦ by
    change _ * (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) - 1 * _ = 0
    rw [mul_one, one_mul, sub_self]⟩

/-- Every local operator has a commutator with the Hamiltonian of a potential of finite range. -/
theorem IsFiniteRange.exists_mem_localCommutators (h : IsFiniteRange Φ ρ s q χ K) {S₀ : Finset 𝔼}
    {X : quasiLocalStarAlgebra 𝔼 κ} (hX : X.val ∈ (configNet 𝔼 κ).region S₀) :
    ∃ C, (X, C) ∈ localCommutators Φ := by
  set T := Potential.totalOn (h.ball (S₀.sup ρ + s)) Φ with hT
  have hTq : T ∈ (configNet 𝔼 κ).quasiLocal :=
    LocalNet.region_le_quasiLocal _ _ (h.isLocal.totalOn_mem _)
  refine ⟨⟨T * X.val - X.val * T, sub_mem (mul_mem hTq X.property) (mul_mem X.property hTq)⟩,
    ⟨S₀, hX⟩, ?_⟩
  filter_upwards [eventually_ge_atTop (h.ball (S₀.sup ρ + s))] with Λ hΛ
  exact h.commutator_totalOn_eq (fun x hx ↦ Finset.le_sup hx) hΛ hX

/-! ### Finite systems that converge locally -/

variable {I : Type*} {l : Filter I} {Λ : I → Finset 𝔼}
  {Φ' : I → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

omit [DecidableEq 𝔼] in
private theorem totalOn_congr {Φ Φ' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {B : Finset 𝔼}
    (hB : ∀ Z ⊆ B, Φ' Z = Φ Z) : Potential.totalOn B Φ' = Potential.totalOn B Φ :=
  Finset.sum_congr rfl fun Z hZ ↦ hB Z (Finset.mem_powerset.1 hZ)

/-- **Finite systems that converge locally to the infinite system**: potentials of finite range,
with the same constants, whose regions exhaust the sites, and whose terms are those of the infinite
system in every ball, eventually. -/
structure ConvergesLocally (l : Filter I) (Φ' : I → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (Λ : I → Finset 𝔼) (Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ρ : 𝔼 → ℕ) (s q : ℕ)
    (χ K : ℝ) : Prop where
  /-- The infinite system. -/
  limit : IsFiniteRange Φ ρ s q χ K
  /-- The finite systems. -/
  finite : ∀ i, IsFiniteRange (Φ' i) ρ s q χ K
  /-- Every ball is in the regions, eventually. -/
  ball_subset : ∀ R : ℕ, ∀ᶠ i in l, ∀ x, ρ x ≤ R → x ∈ Λ i
  /-- The terms agree in every ball, eventually. -/
  eq_of_ball : ∀ R : ℕ, ∀ᶠ i in l, ∀ Z : Finset 𝔼, (∀ x ∈ Z, ρ x ≤ R) → Φ' i Z = Φ Z

namespace ConvergesLocally

variable (h : ConvergesLocally l Φ' Λ Φ ρ s q χ K)
include h

/-- **The evolutions of the finite systems converge** to the dynamics of the infinite system, in the
norm. -/
theorem tendsto_conj (E : 𝔼 → κ → ℝ) (t : ℝ) (X : quasiLocalStarAlgebra 𝔼 κ) :
    Tendsto (fun i ↦ (onSiteFlow E (h.finite i).star_eq (Λ i)).conj t X.val) l
      (𝓝 (h.limit.isDecayingPotential.starDynamics E t X).val) := by
  -- the local observables
  have key : ∀ (S₀ : Finset 𝔼) (Y : (configNet 𝔼 κ).quasiLocal),
      Y.val ∈ (configNet 𝔼 κ).region S₀ → ∀ ε > 0, ∀ᶠ i in l,
        ‖(onSiteFlow E (h.finite i).star_eq (Λ i)).conj t Y.val -
          (h.limit.isDecayingPotential.dynamics E t Y).val‖ < ε := by
    intro S₀ Y hY ε hε
    set r := S₀.sup ρ with hr
    have hS : ∀ x ∈ S₀, ρ x ≤ r := fun x hx ↦ Finset.le_sup hx
    have h1 : Tendsto (fun R ↦ 3 * (tailError s q χ K r R t * ‖Y.val‖)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun R : ℕ ↦ ((1 : ℝ) / 2) ^ R) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h3 := (((h2.const_mul (4 ^ r * 2 ^ s * (χ * K))).const_mul
        (2 * |t| * Real.exp (2 * (4 ^ s * q * χ) * |t|))).mul_const ‖Y.val‖).const_mul 3
      simpa [tailError] using h3
    obtain ⟨R, hRε, hR⟩ := ((h1.eventually_lt_const hε).and (eventually_ge_atTop r)).exists
    filter_upwards [h.ball_subset R, h.eq_of_ball R] with i hi hi'
    have hb : (h.finite i).ball R = h.limit.ball R := by
      ext x
      rw [IsFiniteRange.mem_ball, IsFiniteRange.mem_ball]
    have h4 := (h.finite i).norm_dynamics_sub_conj_le E (Λ := Λ i) (R := R)
      (fun x hx ↦ hi x ((h.finite i).mem_ball.1 hx)) hS hR hY t
    have h5 := (h.finite i).norm_dynamics_sub_conj_le E (Λ := h.limit.ball R) (R := R)
      hb.le hS hR hY t
    have h6 := h.limit.norm_dynamics_sub_conj_le E (Λ := h.limit.ball R) (R := R)
      subset_rfl hS hR hY t
    have h7 : onSiteFlow E (h.finite i).star_eq (h.limit.ball R) =
        onSiteFlow E h.limit.star_eq (h.limit.ball R) := by
      have h8 := totalOn_congr (B := h.limit.ball R) (Φ' := Φ' i) (Φ := Φ) fun Z hZ ↦
        hi' Z fun x hx ↦ h.limit.mem_ball.1 (hZ hx)
      simp only [onSiteFlow, h8]
    rw [h7] at h5
    refine lt_of_le_of_lt ?_ hRε
    rw [norm_sub_rev] at h4 h6
    set a := (onSiteFlow E (h.finite i).star_eq (Λ i)).conj t Y.val
    set b := ((h.finite i).isDecayingPotential.dynamics E t Y).val
    set c := (onSiteFlow E h.limit.star_eq (h.limit.ball R)).conj t Y.val
    calc _ = ‖(a - b) + (b - c) + (c - (h.limit.isDecayingPotential.dynamics E t Y).val)‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add₃_le).trans (by linarith)
  -- the quasi-local observables
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have h1 := X.property
  rw [mem_quasiLocalStarAlgebra, ← SetLike.mem_coe, LocalNet.coe_quasiLocal,
    Metric.mem_closure_iff] at h1
  obtain ⟨Y, hY, hXY⟩ := h1 (ε / 3) (by positivity)
  obtain ⟨S₀, hS₀⟩ := Set.mem_iUnion.1 hY
  set Y' : (configNet 𝔼 κ).quasiLocal := ⟨Y, LocalNet.region_le_quasiLocal _ S₀ hS₀⟩ with hY'
  set X' : (configNet 𝔼 κ).quasiLocal := ⟨X.val, X.property⟩ with hX'
  filter_upwards [key S₀ Y' hS₀ (ε / 3) (by positivity)] with i hi
  rw [dist_eq_norm] at hXY ⊢
  rw [IsDecayingPotential.starDynamics_apply]
  set U := onSiteFlow E (h.finite i).star_eq (Λ i)
  set D := h.limit.isDecayingPotential.dynamics E t
  have h2 : ‖U.conj t X.val - U.conj t Y‖ = ‖X.val - Y‖ := by
    have h3 : U.conj t X.val - U.conj t Y = U.conj t (X.val - Y) := by
      simp only [UnitaryFlow.conj, mul_sub, sub_mul]
    rw [h3, UnitaryFlow.conj]
    rw [CStarRing.norm_mul_mem_unitary _ (U.toCLM_mem_unitary _),
      CStarRing.norm_mem_unitary_mul _ (U.toCLM_mem_unitary _)]
  have h3 : ‖(D Y').val - (D X').val‖ = ‖X.val - Y‖ := by
    have h4 := h.limit.isDecayingPotential.norm_dynamics E t (Y' - X')
    rw [map_sub] at h4
    refine h4.trans ?_
    exact norm_sub_rev Y X.val
  calc _ = ‖(U.conj t X.val - U.conj t Y) + (U.conj t Y - (D Y').val) +
        ((D Y').val - (D X').val)‖ := by congr 1; abel
    _ ≤ _ := norm_add₃_le
    _ < ε := by rw [h2, h3]; linarith [show ‖U.conj t Y - (D Y').val‖ < ε / 3 from hi]

/-- **The commutators with the Hamiltonians of the finite systems** are those of the infinite
system, eventually. -/
theorem eventually_commutator_eq [l.NeBot]
    {p : quasiLocalStarAlgebra 𝔼 κ × quasiLocalStarAlgebra 𝔼 κ} (hp : p ∈ localCommutators Φ) :
    ∀ᶠ i in l, Potential.totalOn (Λ i) (Φ' i) * p.1.val -
      p.1.val * Potential.totalOn (Λ i) (Φ' i) = p.2.val := by
  obtain ⟨⟨S₀, hS₀⟩, h1⟩ := hp
  set r := S₀.sup ρ with hr
  have hS : ∀ x ∈ S₀, ρ x ≤ r := fun x hx ↦ Finset.le_sup hx
  obtain ⟨Λ₀, hΛ₀, hΛ₁⟩ := (h1.and (eventually_ge_atTop (h.limit.ball (r + s)))).exists
  filter_upwards [h.ball_subset (r + s), h.eq_of_ball (r + s)] with i hi hi'
  have hb : (h.finite i).ball (r + s) = h.limit.ball (r + s) := by
    ext x
    rw [IsFiniteRange.mem_ball, IsFiniteRange.mem_ball]
  rw [(h.finite i).commutator_totalOn_eq hS (fun x hx ↦ hi x ((h.finite i).mem_ball.1 hx)) hS₀, hb,
    totalOn_congr (B := h.limit.ball (r + s)) (Φ' := Φ' i) (Φ := Φ) fun Z hZ ↦
      hi' Z fun x hx ↦ h.limit.mem_ball.1 (hZ hx),
    ← h.limit.commutator_totalOn_eq hS hΛ₁ hS₀, hΛ₀]

end ConvergesLocally

end ManyBody

end
