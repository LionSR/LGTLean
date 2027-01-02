/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.LimitClustering
import LGTLean.Examples.Z2Square.PlanePotential
import LGTLean.Net.GappedLimitState

/-!
# The toric code in two fields on the infinite plane: one gapped state

Let `l` be the critical value of the `ℤ₂` gauge theory, `κ < l |β|`, `J > 0`, and `|h| ≤ h₀`. On the
`L × L` torus the Hamiltonian

  `κ Σ_e (1 - X_e) - 2|β| Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`

has four levels with exponentially close energies and a gap `g` above them, uniform in `L`. We prove
(`LGT.Z2.exists_planeState`) that

* the local expectations of all four levels converge, exponentially fast in `L`, to those of **one
  state `ω`** of the C*-algebra of the quasi-local operators on the infinite plane; it is invariant
  under translations;
* `ω` is a ground state of the dynamics of the infinite plane, and in its Hilbert space **the
  Hamiltonian has `0` as a simple eigenvalue and no spectrum in `(0, g)`**.

So in finite volume there are four levels, and in the infinite plane one state with a gap. This is
what separates topological order from a broken symmetry, for which the low levels have several limit
states. The degeneracy is a property of the torus.

*Proof.* The torus is cut open and placed on the plane (`LGT.Z2.torusPotential`); the seam moves
away. The general theorem on locally indistinguishable levels with a uniform gap
(`ManyBody.ConvergesLocally.exists_gapped_limitState`) applies.

**Limits.** The theorem does not say that `ω` is the only ground state of the dynamics of the plane.
Others are expected, with a single charge that no local operator creates; they would not be limits
of the four levels. The Hamiltonian is the generator of the dynamics, a self-adjoint extension of
`O Ω ↦ [H, O] Ω`; that the local vectors are a core is not proved here. Nothing is said about the
spectrum above `g`, or about the value of `g`.

## Main definitions

* `LGT.Z2.torusState` — a state of the torus as a state of the links of the plane.
* `LGT.Z2.planeProduct` — a product of operators `Z_e` and `X_e` on the plane.

## Main results

* `LGT.Z2.exists_isGappedState` — a gapped state of the plane from four locally indistinguishable
  levels.
* `LGT.Z2.exists_planeState` — the theorem for the toric code in two fields.
-/

open Finset Filter ManyBody Topology
open scoped ComplexOrder InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

local notation "𝔼" => (ℤ × ℤ) × Bool

/-! ### The gap as a quadratic form -/

section Gap

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-- The inner product in the coefficients of the eigenfunctions of a real symmetric matrix. -/
theorem sum_star_mul_eq_coefficient {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    (hM : M.IsHermitian) (f f' : X → ℂ) : ∑ U, star (f U) * f' U =
      ∑ i, star (hM.coefficient f i) * hM.coefficient f' i := by
  have h1 : ∀ U, star (f U) * f' U =
      ∑ i, star (f U) * (hM.coefficient f' i * (hM.eigenfunction i U : ℂ)) := fun U ↦ by
    rw [← mul_sum, ← hM.eq_sum_coefficient f' U]
  rw [sum_congr rfl fun U _ ↦ h1 U, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have h2 : star (hM.coefficient f i) = ∑ U, star (f U) * (hM.eigenfunction i U : ℂ) := by
    rw [Matrix.IsHermitian.coefficient, star_sum]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [star_mul, ← starRingEnd_apply (hM.eigenfunction i U : ℂ), Complex.conj_ofReal]
  rw [h2, sum_mul]
  exact sum_congr rfl fun U _ ↦ by ring

/-- **The gap above the four levels as an inequality of quadratic forms**: for `φ` orthogonal to
the four states, `⟨φ, H φ⟩ ≥ (E_k + g - C e^{-c L}) ⟨φ, φ⟩`, `E_k` the energy of the state `k`. -/
theorem IsLowStates.exists_gap {κ b J h C c g : ℝ} {ψ : Fin 4 → 𝓗}
    (H : IsLowStates L κ b J h C c g ψ) : ∃ E : Fin 4 → ℝ,
      (∀ k, twoFieldHamiltonian L κ b J h (ψ k) = (E k : ℂ) • ψ k) ∧
      ∀ φ, (∀ k, stateInner L (ψ k) φ = 0) → ∀ k,
        (E k + (g - C * Real.exp (-(c * L)))) * ∑ U, ‖linkFun φ U‖ ^ 2 ≤
          (stateInner L φ (twoFieldHamiltonian L κ b J h φ)).re := by
  obtain ⟨h1, E₀, E, hE, hgap⟩ := H
  refine ⟨E, fun k ↦ (hE k).1, fun φ hφ k ↦ ?_⟩
  set hMh := isHermitian_fieldMatrix (L := L) κ b J h with hMhdef
  obtain ⟨Ψ, hΨ⟩ := exists_eigenstates (L := L) κ b J h
  have hc : ∀ i, stateInner L (Ψ i) φ = hMh.coefficient (linkFun φ) i := fun i ↦ by
    rw [stateInner_eq_sum, hΨ, Matrix.IsHermitian.coefficient]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [Matrix.IsHermitian.complexEigenfunction, ← starRingEnd_apply, Complex.conj_ofReal]
  have hΨ0 : ∀ i, Ψ i ≠ 0 := fun i h0 ↦ (linearIndependent_eigenstates hΨ).ne_zero i h0
  have hspan : ∀ y ∈ Submodule.span ℂ (Set.range ψ), stateInner L y φ = 0 := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hφ k
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add y z _ _ hy hz => rw [map_add, LinearMap.add_apply, hy, hz, add_zero]
    | smul r y _ hy => rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, hy, smul_zero]
  -- the coefficients that do not vanish belong to energies above the gap
  have h2 : ∀ i, hMh.coefficient (linkFun φ) i ≠ 0 → E₀ + g ≤ -hMh.eigenvalues i := fun i hi ↦ by
    obtain ⟨x, hx, h3⟩ := hgap (Ψ i) (hΨ0 i) _ (twoFieldHamiltonian_eigenstate hΨ i)
    rw [Complex.ofReal_injective hx]
    refine h3.resolve_left fun h4 ↦ hi ?_
    rw [← hc]
    exact hspan _ h4
  have h3 : ∀ i, hMh.coefficient (linkFun (twoFieldHamiltonian L κ b J h φ)) i =
      ((-hMh.eigenvalues i : ℝ) : ℂ) * hMh.coefficient (linkFun φ) i := fun i ↦ by
    have h4 : linkFun (twoFieldHamiltonian L κ b J h φ) =
        (-1 : ℂ) • ((fieldMatrix L κ b J h).map ((↑) : ℝ → ℂ)).mulVec (linkFun φ) := by
      rw [linkFun_twoFieldHamiltonian, neg_one_smul]
      rfl
    have h5 : ∀ f : 𝒞 → ℂ, hMh.coefficient ((-1 : ℂ) • f) i = -hMh.coefficient f i := fun f ↦ by
      simp [Matrix.IsHermitian.coefficient, sum_neg_distrib]
    rw [h4, h5, hMh.coefficient_mulVec]
    push_cast
    ring
  have h4 : (stateInner L φ (twoFieldHamiltonian L κ b J h φ)).re =
      ∑ i, -hMh.eigenvalues i * ‖hMh.coefficient (linkFun φ) i‖ ^ 2 := by
    rw [stateInner_eq_sum, sum_star_mul_eq_coefficient hMh, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [h3, mul_left_comm, ← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h5 : ∑ U, ‖linkFun φ U‖ ^ 2 = ∑ i, ‖hMh.coefficient (linkFun φ) i‖ ^ 2 := by
    have h6 := sum_star_mul_eq_coefficient hMh (linkFun φ) (linkFun φ)
    simp only [← starRingEnd_apply, Complex.conj_mul'] at h6
    exact_mod_cast h6
  rw [h4, h5, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : hMh.coefficient (linkFun φ) i = 0
  · rw [hi]
    simp
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h6 := h2 i hi
    have h7 := (abs_le.1 (hE k).2).2
    linarith

end Gap

/-! ### The torus states on the plane -/

section Torus

variable (L : ℕ) [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

/-- **A state of the torus as a state of the links of the plane**, with the configuration `1` on
the links outside of the square. -/
def torusState (φ : 𝓗) : ConfigL2 𝔼 ℤˣ := placeState (torusLink L) (linkFun φ)

/-- The map of the states of the torus to states on the plane preserves the inner product. -/
theorem inner_torusState (φ φ' : 𝓗) :
    ⟪torusState L φ, torusState L φ'⟫_ℂ = stateInner L φ φ' := by
  rw [torusState, torusState, inner_placeState, stateInner_eq_sum]

/-- The map of the states of the torus to states on the plane preserves the norm. -/
theorem norm_torusState_sq (φ : 𝓗) : ‖torusState L φ‖ ^ 2 = ∑ U, ‖linkFun φ U‖ ^ 2 := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (torusState L φ)
  rw [inner_torusState, stateInner_eq_sum] at h1
  simp only [← starRingEnd_apply, Complex.conj_mul'] at h1
  refine Complex.ofReal_injective ?_
  push_cast
  exact h1.symm

/-- The states of the torus as a space of states on the plane. -/
def torusSpace : Submodule ℂ (ConfigL2 𝔼 ℤˣ) := LinearMap.range (placeState (torusLink L))

instance : FiniteDimensional ℂ (torusSpace L) :=
  inferInstanceAs (FiniteDimensional ℂ (LinearMap.range (placeState (torusLink L))))

theorem mem_torusSpace {x : ConfigL2 𝔼 ℤˣ} : x ∈ torusSpace L ↔ ∃ φ, torusState L φ = x := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨φ, rfl⟩ := linkFun_surjective (V := ZMod L × ZMod L) f
    exact ⟨φ, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨_, rfl⟩

/-- A product of operators `Z_e` and `X_e` on links of the torus corresponds to the product on the
links of the plane. -/
theorem signFlip_torusState (G F : Finset ((ZMod L × ZMod L) × Bool)) (φ : 𝓗) :
    signFlip (G.map (torusLink L)) (F.map (torusLink L)) (torusState L φ) =
      torusState L (localProduct G F φ) := by
  rw [torusState, signFlip_placeState, torusState]
  congr 1
  funext g
  rw [linkFun_localProduct]
  congr 1
  rw [signAt, signProduct]
  push_cast
  exact prod_congr rfl fun e _ ↦ by rw [Ising.sgnR]; push_cast; rfl

/-- For `L ≥ 2` the operator of the potential `torusPotential` in the square corresponds to the
Hamiltonian of the torus. -/
theorem totalOn_torusState (hL : 2 ≤ L) (κ b J h : ℝ) (φ : 𝓗) :
    Potential.totalOn (torusWindow L) (torusPotential L κ b J h) (torusState L φ) =
      torusState L (twoFieldHamiltonian L κ b J h φ) :=
  totalOn_torusPotential_placeState L hL κ b J h φ

/-- The operators on the links in the square preserve the states of the torus. -/
theorem apply_torusState_mem {S₀ : Finset 𝔼} (hS : S₀ ⊆ torusWindow L)
    {X : ConfigL2 𝔼 ℤˣ →L[ℂ] ConfigL2 𝔼 ℤˣ} (hX : X ∈ (configNet 𝔼 ℤˣ).region S₀) (φ : 𝓗) :
    X (torusState L φ) ∈ torusSpace L := by
  have h1 := region_le_span_signFlip S₀ hX
  clear hX
  induction h1 using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨G, F, hG, hF, rfl⟩ := hT
    obtain ⟨G', -, rfl⟩ := subset_map_iff.1 (hG.trans hS)
    obtain ⟨F', -, rfl⟩ := subset_map_iff.1 (hF.trans hS)
    rw [signFlip_torusState]
    exact (mem_torusSpace L).2 ⟨_, rfl⟩
  | zero => exact zero_mem _
  | add T T' _ _ h h' => exact add_mem h h'
  | smul r T _ h => exact Submodule.smul_mem _ r h

end Torus

/-! ### Patterns of links on the plane -/

/-- The link with the position `e` relative to the vertex `z` of the plane. -/
def planeLink (z : ℤ × ℤ) (e : (ℕ × ℕ) × Bool) : 𝔼 := ((z.1 + e.1.1, z.2 + e.1.2), e.2)

/-- **The product** `Π_{e ∈ P} Z_e Π_{e ∈ Q} X_e` on the plane, for a pattern at the vertex `z`. -/
def planeProduct (z : ℤ × ℤ) (P Q : Finset ((ℕ × ℕ) × Bool)) : quasiLocalStarAlgebra 𝔼 ℤˣ :=
  ⟨signFlip (P.image (planeLink z)) (Q.image (planeLink z)),
    LocalNet.region_le_quasiLocal _ _ (signFlip_mem_region _ _)⟩

/-- A pattern at a fixed place is in the square of every large torus. -/
theorem image_planeLink_eq (L : ℕ) [NeZero L] {z : ℤ × ℤ} {P : Finset ((ℕ × ℕ) × Bool)} {r : ℕ}
    (hP : ∀ e ∈ P, e.1.1 < r ∧ e.1.2 < r) (hL : 2 * (z.1.natAbs + z.2.natAbs + r) < L) :
    P.image (planeLink z) =
      (P.image (linkAt ((z.1 : ZMod L), (z.2 : ZMod L)))).map (torusLink L) := by
  rw [map_eq_image, image_image]
  refine image_congr fun e he ↦ ?_
  have h1 := hP e he
  have h2 := centred_intCast L (x := z.1 + (e.1.1 : ℤ)) (by omega)
  have h3 := centred_intCast L (x := z.2 + (e.1.2 : ℤ)) (by omega)
  push_cast at h2 h3
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  exacts [h2.symm, h3.symm]

/-- Every finite set of links is a pattern in a square. -/
theorem exists_image_planeLink (S₀ : Finset 𝔼) : ∃ (z : ℤ × ℤ) (r : ℕ), ∀ G ⊆ S₀,
    ∃ P : Finset ((ℕ × ℕ) × Bool), (∀ e ∈ P, e.1.1 < r ∧ e.1.2 < r) ∧
      P.image (planeLink z) = G := by
  set R := S₀.sup linkDistance with hR
  have h1 : ∀ e ∈ S₀, e.1.1.natAbs + e.1.2.natAbs ≤ R := fun e he ↦
    Finset.le_sup (f := linkDistance) he
  refine ⟨(-R, -R), 2 * R + 1, fun G hG ↦
    ⟨G.image fun e : 𝔼 ↦ (((e.1.1 + R).toNat, (e.1.2 + R).toNat), e.2), fun e he ↦ ?_, ?_⟩⟩
  · obtain ⟨e', he', rfl⟩ := mem_image.1 he
    have h2 := h1 e' (hG he')
    dsimp only
    omega
  · rw [image_image]
    refine (image_congr fun e he ↦ ?_).trans image_id
    have h2 := h1 e (hG he)
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change -(R : ℤ) + ((e.1.1 + R).toNat : ℤ) = e.1.1
      omega
    · change -(R : ℤ) + ((e.1.2 + R).toNat : ℤ) = e.1.2
      omega

/-! ### The state of the plane -/

/-- The dynamics of the plane is that of a decaying potential. -/
theorem isDecayingPotential_plane (κ b J h : ℝ) : IsDecayingPotential (planePotential κ b J h) :=
  (isFiniteRange_shiftPotential isNearShift_addRight κ b J h).isDecayingPotential

/-- The matrix element of a product on the plane between two states of a large torus. -/
theorem inner_planeProduct (L : ℕ) [NeZero L] {z : ℤ × ℤ} {P Q : Finset ((ℕ × ℕ) × Bool)} {r : ℕ}
    (hPQ : ∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) (hL : 2 * (z.1.natAbs + z.2.natAbs + r) < L)
    (φ φ' : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :
    ⟪torusState L φ, (planeProduct z P Q).val (torusState L φ')⟫_ℂ =
      stateInner L φ (localProduct (P.image (linkAt ((z.1 : ZMod L), (z.2 : ZMod L))))
        (Q.image (linkAt ((z.1 : ZMod L), (z.2 : ZMod L)))) φ') := by
  have h1 := image_planeLink_eq L (z := z) (P := P) (r := r)
    (fun e he ↦ hPQ e (mem_union_left _ he)) hL
  have h2 := image_planeLink_eq L (z := z) (P := Q) (r := r)
    (fun e he ↦ hPQ e (mem_union_right _ he)) hL
  change ⟪torusState L φ, signFlip (P.image (planeLink z)) (Q.image (planeLink z))
    (torusState L φ')⟫_ℂ = _
  rw [h1, h2, signFlip_torusState, inner_torusState]

section Sequence

variable {κ b J h C c g : ℝ} {L : ℕ → ℕ} [∀ n, NeZero (L n)]
  {ψ : ∀ n, Fin 4 → StateSpace (ZMod (L n) × ZMod (L n)) ((ZMod (L n) × ZMod (L n)) × Bool)}
  {ω₀ : Finset ((ℕ × ℕ) × Bool) → Finset ((ℕ × ℕ) × Bool) → ℝ}

omit [∀ n, NeZero (L n)] in
/-- `B exp(-a L)` goes to zero with `1 / L`. -/
theorem tendsto_mul_exp (hL : Tendsto L atTop atTop) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Tendsto (fun n ↦ B * Real.exp (-(a * L n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have h2 : Tendsto (fun n ↦ a * (L n : ℝ)) atTop atTop := h1.const_mul_atTop ha
  have h3 : Tendsto (fun n ↦ Real.exp (-(a * L n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  simpa using h3.const_mul B

/-- If on the tori the products of `Z_e` and `X_e` are `ω₀(P, Q)` times the identity between the
four states, up to exponentially small errors, their matrix elements on the plane converge to these
values along a sequence of tori. -/
theorem tendsto_inner_planeProduct (hL : Tendsto L atTop atTop) {C' c' : ℕ → ℝ} {L' : ℕ → ℕ}
    (hc' : ∀ r, 0 < c' r)
    (hloc : ∀ n r, L' r ≤ L n → ∀ (v : ZMod (L n) × ZMod (L n)) (P Q : Finset ((ℕ × ℕ) × Bool)),
      (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) → ∀ i j,
        ‖stateInner (L n) (ψ n i) (localProduct (P.image (linkAt v)) (Q.image (linkAt v))
          (ψ n j)) - if i = j then (ω₀ P Q : ℂ) else 0‖ ≤ C' r * Real.exp (-(c' r * L n)))
    (z : ℤ × ℤ) (P Q : Finset ((ℕ × ℕ) × Bool)) (k k' : Fin 4) :
    Tendsto (fun n ↦ ⟪torusState (L n) (ψ n k),
      (planeProduct z P Q).val (torusState (L n) (ψ n k'))⟫_ℂ) atTop
        (𝓝 (if k = k' then (ω₀ P Q : ℂ) else 0)) := by
  set r := (P ∪ Q).sup (fun e ↦ e.1.1 + e.1.2) + 1 with hr
  have hPQ : ∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r := fun e he ↦ by
    have h1 := Finset.le_sup (f := fun e : (ℕ × ℕ) × Bool ↦ e.1.1 + e.1.2) he
    change e.1.1 + e.1.2 ≤ _ at h1
    omega
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_mul_exp hL (hc' r) (C' r)))
  filter_upwards [hL.eventually_ge_atTop
    (max (L' r) (2 * (z.1.natAbs + z.2.natAbs + r) + 1))] with n hn
  rw [inner_planeProduct (L n) hPQ ((le_max_right _ _).trans hn)]
  exact hloc n r ((le_max_left _ _).trans hn) _ P Q hPQ k k'

/-- For every `Δ' < g` and all large tori of the sequence, `⟨x, H x⟩ ≥ (E_k + Δ') ‖x‖²` for the
states `x` of the torus, placed on the plane, that are orthogonal to the four low states. -/
theorem eventually_gap (hL : Tendsto L atTop atTop) (hL2 : ∀ n, 2 ≤ L n) (hc : 0 < c)
    {E : ∀ _ : ℕ, Fin 4 → ℝ}
    (hgap : ∀ n, ∀ φ, (∀ k, stateInner (L n) (ψ n k) φ = 0) → ∀ k,
      (E n k + (g - C * Real.exp (-(c * L n)))) * ∑ U, ‖linkFun φ U‖ ^ 2 ≤
        (stateInner (L n) φ (twoFieldHamiltonian (L n) κ b J h φ)).re) {Δ' : ℝ} (hΔ' : Δ' < g) :
    ∀ᶠ n in atTop, ∀ x ∈ torusSpace (L n), (∀ k, ⟪torusState (L n) (ψ n k), x⟫_ℂ = 0) → ∀ k,
      (E n k + Δ') * ‖x‖ ^ 2 ≤
        (⟪x, Potential.totalOn (torusWindow (L n)) (torusPotential (L n) κ b J h) x⟫_ℂ).re := by
  filter_upwards [(tendsto_mul_exp hL hc C).eventually_lt_const (sub_pos.2 hΔ')]
    with n hn x hx hx0 k
  obtain ⟨φ, rfl⟩ := (mem_torusSpace (L n)).1 hx
  rw [totalOn_torusState (L n) (hL2 n), inner_torusState, norm_torusState_sq]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _))
    (hgap n φ (fun k ↦ by rw [← inner_torusState]; exact hx0 k) k)
  linarith

/-- The matrix elements of every local operator converge, with one limit for the four states. -/
theorem exists_tendsto_inner_local
    (hprod : ∀ (z : ℤ × ℤ) (P Q : Finset ((ℕ × ℕ) × Bool)) (k k' : Fin 4),
      Tendsto (fun n ↦ ⟪torusState (L n) (ψ n k),
        (planeProduct z P Q).val (torusState (L n) (ψ n k'))⟫_ℂ) atTop
          (𝓝 (if k = k' then (ω₀ P Q : ℂ) else 0))) (S₀ : Finset 𝔼)
    {X : ConfigL2 𝔼 ℤˣ →L[ℂ] ConfigL2 𝔼 ℤˣ} (hX : X ∈ (configNet 𝔼 ℤˣ).region S₀) :
    ∃ w : ℂ, ∀ k k', Tendsto (fun n ↦ ⟪torusState (L n) (ψ n k),
      X (torusState (L n) (ψ n k'))⟫_ℂ) atTop (𝓝 (if k = k' then w else 0)) := by
  obtain ⟨z, r, hz⟩ := exists_image_planeLink S₀
  have h1 := region_le_span_signFlip S₀ hX
  clear hX
  induction h1 using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨G, F, hG, hF, rfl⟩ := hT
    obtain ⟨P, -, rfl⟩ := hz G hG
    obtain ⟨Q, -, rfl⟩ := hz F hF
    exact ⟨ω₀ P Q, hprod z P Q⟩
  | zero => exact ⟨0, fun k k' ↦ by simp⟩
  | add T T' _ _ h h' =>
    obtain ⟨w, hw⟩ := h
    obtain ⟨w', hw'⟩ := h'
    refine ⟨w + w', fun k k' ↦ ?_⟩
    have h2 := (hw k k').add (hw' k k')
    simp only [← inner_add_right] at h2
    convert h2 using 2
    split_ifs <;> simp
  | smul a T _ h =>
    obtain ⟨w, hw⟩ := h
    refine ⟨a * w, fun k k' ↦ ?_⟩
    have h2 := (hw k k').const_mul a
    simp only [← inner_smul_right] at h2
    convert h2 using 2
    split_ifs <;> simp

/-- **The gapped state of the plane from a sequence of tori.** -/
theorem exists_isGappedState_of_tendsto (hL : Tendsto L atTop atTop) (hL2 : ∀ n, 2 ≤ L n)
    (hc : 0 < c) (hg : 0 < g) (hlow : ∀ n, IsLowStates (L n) κ b J h C c g (ψ n))
    (hprod : ∀ (z : ℤ × ℤ) (P Q : Finset ((ℕ × ℕ) × Bool)) (k k' : Fin 4),
      Tendsto (fun n ↦ ⟪torusState (L n) (ψ n k),
        (planeProduct z P Q).val (torusState (L n) (ψ n k'))⟫_ℂ) atTop
          (𝓝 (if k = k' then (ω₀ P Q : ℂ) else 0))) :
    ∃ ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ,
      IsGappedState (isDecayingPotential_plane κ b J h) ω g ∧
      ∀ z P Q, ω (planeProduct z P Q) = ω₀ P Q := by
  choose E hE hgap using fun n ↦ (hlow n).exists_gap
  have hconv := convergesLocally_torusPotential κ b J h hL
  refine (hconv.exists_gapped_limitState (Δ := g) hg
    (F := fun n ↦ torusSpace (L n)) (ψ := fun n k ↦ torusState (L n) (ψ n k)) (e := E)
    (fun n x hx ↦ ?_) (fun n k ↦ (mem_torusSpace (L n)).2 ⟨_, rfl⟩) (fun n ↦ ?_) (fun n k ↦ ?_)
    (fun Δ' hΔ' ↦ eventually_gap hL hL2 hc hgap hΔ') (fun S₀ ↦ ?_) (fun S₀ X hX ↦ ?_)).imp
      fun ω ⟨hω, hgapω⟩ ↦ ⟨hgapω, fun z P Q ↦ ?_⟩
  · obtain ⟨φ, rfl⟩ := (mem_torusSpace (L n)).1 hx
    rw [totalOn_torusState (L n) (hL2 n)]
    exact (mem_torusSpace (L n)).2 ⟨_, rfl⟩
  · rw [orthonormal_iff_ite]
    intro k k'
    rw [inner_torusState, (hlow n).1]
  · rw [totalOn_torusState (L n) (hL2 n), hE, torusState, torusState, ← map_smul]
    exact congrArg _ (funext fun g ↦ by rw [linkFun, map_smul]; rfl)
  · filter_upwards [hconv.ball_subset (S₀.sup linkDistance)] with n hn X hX k
    exact apply_torusState_mem (L n) (fun e he ↦ hn e (Finset.le_sup he)) hX _
  · obtain ⟨w, hw⟩ := exists_tendsto_inner_local hprod S₀ hX
    exact ⟨w, fun k k' ↦ by convert hw k k'⟩
  · have h1 := hω (planeProduct z P Q) 0 0
    have h2 := hprod z P Q 0 0
    rw [ite_eq_left rfl] at h1 h2
    exact tendsto_nhds_unique h1 h2

end Sequence

/-- **One gapped state from the four levels.** Suppose that for all large `L` there are four low
states on the `L × L` torus, with a gap `g`, between which every product of `Z_e` and `X_e` is
`ω₀(P, Q)` times the identity up to an error that tends to zero, at every place. Then there is a
state `ω` of the infinite plane with the gap `g` whose value on the products is `ω₀(P, Q)`, at every
place of the plane. -/
theorem exists_isGappedState {κ b J h C c g : ℝ} (hc : 0 < c) (hg : 0 < g) {L₀ : ℕ}
    {C' c' : ℕ → ℝ} {L' : ℕ → ℕ} (hc' : ∀ r, 0 < c' r)
    {ω₀ : Finset ((ℕ × ℕ) × Bool) → Finset ((ℕ × ℕ) × Bool) → ℝ}
    (H : ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        IsLowStates L κ b J h C c g ψ ∧
        ∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L) (P Q : Finset ((ℕ × ℕ) × Bool)),
          (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) → ∀ i j,
            ‖stateInner L (ψ i) (localProduct (P.image (linkAt v)) (Q.image (linkAt v))
              (ψ j)) - if i = j then (ω₀ P Q : ℂ) else 0‖ ≤ C' r * Real.exp (-(c' r * L))) :
    ∃ ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ,
      IsGappedState (isDecayingPotential_plane κ b J h) ω g ∧
      ∀ z P Q, ω (planeProduct z P Q) = ω₀ P Q := by
  have hne : ∀ n, NeZero (L₀ + n + 2) := fun n ↦ ⟨by omega⟩
  have hL : Tendsto (fun n ↦ L₀ + n + 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ L₀ + n + 2) tendsto_id
  choose ψ hlow hloc using fun n ↦ H (L₀ + n + 2) (by omega)
  exact exists_isGappedState_of_tendsto hL (fun n ↦ by omega) hc hg hlow
    (tendsto_inner_planeProduct hL hc' hloc)

/-! ### Clustering -/

/-- The distance of two vertices of the plane. -/
def planeDist (z z' : ℤ × ℤ) : ℕ := max (z.1 - z'.1).natAbs (z.2 - z'.2).natAbs

/-- Placing the pattern shifted by `x` at `z` is the same as placing the pattern at `z + x`. -/
theorem image_shiftPattern_plane (z : ℤ × ℤ) (x : ℕ × ℕ) (P : Finset ((ℕ × ℕ) × Bool)) :
    (shiftPattern x P).image (planeLink z) = P.image (planeLink (z.1 + x.1, z.2 + x.2)) := by
  rw [shiftPattern, image_image]
  refine image_congr fun e _ ↦ ?_
  simp only [Function.comp_apply, planeLink]
  push_cast
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> dsimp only <;> ring

/-- Patterns in distant squares have no common link. -/
theorem disjoint_image_planeLink {z z' : ℤ × ℤ} {r : ℕ} (hz : r ≤ planeDist z z')
    {P P' : Finset ((ℕ × ℕ) × Bool)} (hP : ∀ e ∈ P, e.1.1 < r ∧ e.1.2 < r)
    (hP' : ∀ e ∈ P', e.1.1 < r ∧ e.1.2 < r) :
    Disjoint (P.image (planeLink z)) (P'.image (planeLink z')) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨e, he, rfl⟩ := mem_image.1 hx
  obtain ⟨e', he', h1⟩ := mem_image.1 hx'
  have h2 := hP e he
  have h3 := hP' e' he'
  simp only [planeLink, Prod.mk.injEq] at h1
  rw [planeDist] at hz
  omega

/-- The product of the operators of two distant patterns, as one pattern. -/
theorem planeProduct_mul {z : ℤ × ℤ} {x y : ℕ × ℕ} {r : ℕ} (hxy : r ≤ placeDist x y)
    {P Q P' Q' : Finset ((ℕ × ℕ) × Bool)} (hPQ : ∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r)
    (hPQ' : ∀ e ∈ P' ∪ Q', e.1.1 < r ∧ e.1.2 < r) :
    planeProduct (z.1 + x.1, z.2 + x.2) P Q * planeProduct (z.1 + y.1, z.2 + y.2) P' Q' =
      planeProduct z (shiftPattern x P ∪ shiftPattern y P')
        (shiftPattern x Q ∪ shiftPattern y Q') := by
  have hz : r ≤ planeDist (z.1 + x.1, z.2 + x.2) (z.1 + y.1, z.2 + y.2) := by
    rw [placeDist] at hxy
    rw [planeDist]
    dsimp only
    omega
  have hP := fun e he ↦ hPQ e (mem_union_left _ he)
  have hQ := fun e he ↦ hPQ e (mem_union_right _ he)
  have hP' := fun e he ↦ hPQ' e (mem_union_left _ he)
  have hQ' := fun e he ↦ hPQ' e (mem_union_right _ he)
  refine Subtype.ext ?_
  change signFlip _ _ * signFlip _ _ = signFlip _ _
  rw [signFlip_mul (disjoint_image_planeLink hz hP hP') (disjoint_image_planeLink hz hQ hQ')
    (disjoint_image_planeLink hz hQ hP'), image_union, image_union]
  simp only [image_shiftPattern_plane]

/-- A product of operators `Z_e` and `X_e` on the plane has norm at most one. -/
theorem norm_planeProduct_le (z : ℤ × ℤ) (P Q : Finset ((ℕ × ℕ) × Bool)) :
    ‖planeProduct z P Q‖ ≤ 1 := norm_signFlip_le _ _

/-- Shifted patterns at a distance of at least `r` are disjoint. -/
theorem card_shiftPattern_union {x y : ℕ × ℕ} {r : ℕ} (hxy : r ≤ placeDist x y)
    {P P' : Finset ((ℕ × ℕ) × Bool)} (hP : ∀ e ∈ P, e.1.1 < r ∧ e.1.2 < r)
    (hP' : ∀ e ∈ P', e.1.1 < r ∧ e.1.2 < r) :
    (shiftPattern x P ∪ shiftPattern y P').card = P.card + P'.card := by
  have hinj : ∀ x : ℕ × ℕ, Function.Injective
      fun e : (ℕ × ℕ) × Bool ↦ ((e.1.1 + x.1, e.1.2 + x.2), e.2) := fun x e e' h ↦ by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (by omega) (by omega)) h.2
  rw [card_union_of_disjoint, shiftPattern, shiftPattern, card_image_of_injective _ (hinj x),
    card_image_of_injective _ (hinj y)]
  rw [disjoint_left]
  intro u hu hu'
  obtain ⟨e, he, rfl⟩ := mem_image.1 hu
  obtain ⟨e', he', h1⟩ := mem_image.1 hu'
  have h2 := hP e he
  have h3 := hP' e' he'
  simp only [Prod.mk.injEq] at h1
  rw [placeDist] at hxy
  omega

/-- **Exponential clustering of the limits for both signs of the second field**, for patterns that
do not overlap. -/
theorem exists_limitExpectation_clustering {κ β J : ℝ} (hκ : 0 < κ) (hβ : β < 0) (hJ : 0 < J)
    (h : HasFiniteCriterion κ β) : ∃ h₀ > 0, ∃ C c : ℕ → ℝ, (∀ r, 0 ≤ C r) ∧ (∀ r, 0 < c r) ∧
      ∀ s : ℝ, |s| ≤ h₀ → ∀ r, ∀ P Q P' Q' : Finset ((ℕ × ℕ) × Bool),
        (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) → (∀ e ∈ P' ∪ Q', e.1.1 < r ∧ e.1.2 < r) →
        ∀ x y : ℕ × ℕ, r ≤ placeDist x y →
          |limitExpectation κ (-(2 * β)) J s (shiftPattern x P ∪ shiftPattern y P')
              (shiftPattern x Q ∪ shiftPattern y Q') -
            limitExpectation κ (-(2 * β)) J s P Q * limitExpectation κ (-(2 * β)) J s P' Q'| ≤
              C r * Real.exp (-(c r * placeDist x y)) := by
  obtain ⟨h₀, hh₀, -, H⟩ := exists_limitMean_clustering hκ hβ hJ h
  choose C c hC hc H using H
  refine ⟨h₀, hh₀, C, c, hC, hc, fun s hs r P Q P' Q' hPQ hPQ' x y hxy ↦ ?_⟩
  rcases le_or_gt 0 s with h0 | h0
  · simp only [limitExpectation, ite_eq_left h0]
    exact H r s ⟨h0, (le_abs_self s).trans hs⟩ P Q P' Q' hPQ hPQ' x y
  · simp only [limitExpectation, ite_eq_right h0.not_ge]
    rw [card_shiftPattern_union hxy (fun e he ↦ hPQ e (mem_union_left _ he))
      fun e he ↦ hPQ' e (mem_union_left _ he)]
    refine le_of_eq_of_le ?_ (H r (-s) ⟨(neg_pos.2 h0).le, (neg_le_abs s).trans hs⟩ P Q P' Q'
      hPQ hPQ' x y)
    rw [pow_add, mul_mul_mul_comm, ← mul_sub, abs_mul, ← pow_add, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]

/-- **Exponential clustering of a state of the plane** from that of its values on the products. -/
theorem norm_planeProduct_mul_sub_le {ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ} (h1 : ω 1 = 1)
    {ω₀ : Finset ((ℕ × ℕ) × Bool) → Finset ((ℕ × ℕ) × Bool) → ℝ}
    (hω : ∀ z P Q, ω (planeProduct z P Q) = ω₀ P Q) {r : ℕ} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    {P Q P' Q' : Finset ((ℕ × ℕ) × Bool)} (hPQ : ∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r)
    (hPQ' : ∀ e ∈ P' ∪ Q', e.1.1 < r ∧ e.1.2 < r)
    (H : ∀ x y : ℕ × ℕ, r ≤ placeDist x y →
      |ω₀ (shiftPattern x P ∪ shiftPattern y P') (shiftPattern x Q ∪ shiftPattern y Q') -
        ω₀ P Q * ω₀ P' Q'| ≤ C * Real.exp (-(c * placeDist x y))) (z z' : ℤ × ℤ) :
    ‖ω (planeProduct z P Q * planeProduct z' P' Q') -
      ω (planeProduct z P Q) * ω (planeProduct z' P' Q')‖ ≤
        (C + 2 * Real.exp (c * r)) * Real.exp (-(c * planeDist z z')) := by
  rcases le_or_gt r (planeDist z z') with hr | hr
  · -- the two places as shifts of the lower left corner
    obtain ⟨u, x, y, rfl, rfl⟩ : ∃ (u : ℤ × ℤ) (x y : ℕ × ℕ),
        z = (u.1 + x.1, u.2 + x.2) ∧ z' = (u.1 + y.1, u.2 + y.2) := by
      refine ⟨(min z.1 z'.1, min z.2 z'.2),
        ((z.1 - min z.1 z'.1).toNat, (z.2 - min z.2 z'.2).toNat),
        ((z'.1 - min z.1 z'.1).toNat, (z'.2 - min z.2 z'.2).toNat), ?_, ?_⟩ <;>
        refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    have hd : planeDist (u.1 + x.1, u.2 + x.2) (u.1 + y.1, u.2 + y.2) = placeDist x y := by
      rw [planeDist, placeDist]
      dsimp only
      omega
    rw [hd] at hr ⊢
    rw [planeProduct_mul hr hPQ hPQ', hω, hω, hω, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    refine (H x y hr).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith [Real.exp_pos (c * r)]
  · have hb : ∀ X : quasiLocalStarAlgebra 𝔼 ℤˣ, ‖X‖ ≤ 1 → ‖ω X‖ ≤ 1 := fun X hX ↦
      (norm_apply_le_of_map_one h1 X).trans hX
    have h2 := norm_planeProduct_le z P Q
    have h3 := norm_planeProduct_le z' P' Q'
    have h4 : ‖planeProduct z P Q * planeProduct z' P' Q'‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_mul h2 h3 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have h5 : ‖ω (planeProduct z P Q) * ω (planeProduct z' P' Q')‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_mul (hb _ h2) (hb _ h3) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h6 : 1 ≤ Real.exp (c * r) * Real.exp (-(c * planeDist z z')) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h7 : (planeDist z z' : ℝ) ≤ r := by exact_mod_cast hr.le
      nlinarith
    have h7 := mul_nonneg hC (Real.exp_pos (-(c * planeDist z z'))).le
    refine (norm_sub_le _ _).trans ?_
    linarith [hb _ h4]

/-- **In the infinite plane there is one gapped state where the torus has four levels.** `l` is the
critical value of the `ℤ₂` gauge theory. For every `a < l |β|` and `J > 0` there are `h₀ > 0` and
`g > 0` such that for all `|h| ≤ h₀` there is a state `ω` of the quasi-local operators on the links
of the infinite plane with:

* `ω` is invariant under the dynamics of the plane, and in its Hilbert space the Hamiltonian,
  `O Ω ↦ [H, O] Ω` on the local operators, has a self-adjoint extension that generates the dynamics
  and has **`0` as a simple eigenvalue and the rest of its spectrum in `[g, ∞)`**
  (`ManyBody.IsGappedState`);
* `ω` is invariant under translations;
* **`ω` clusters exponentially**: for two products of `Z_e` and `X_e` in squares of side `r` at `z`
  and `z'`, `|ω(A B) - ω(A) ω(B)| ≤ D_r e^{-d_r |z - z'|}`;
* for all large `L` the `L × L` torus has four orthonormal low states with the gap `g` above them,
  and **the matrix of every local product of `Z_e` and `X_e` between the four states is its
  expectation in `ω` times the identity**, up to `C_r e^{-c_r L}`, for all places on the torus and
  patterns in a square of side `r`.

The constants do not depend on `h`. -/
theorem exists_planeState : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J : ℝ, 0 < J → ∃ h₀ > 0, ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ,
        ∃ (C' c' : ℕ → ℝ) (L' : ℕ → ℕ) (D d : ℕ → ℝ), (∀ r, 0 < c' r) ∧ (∀ r, 0 < d r) ∧
        ∀ h : ℝ, |h| ≤ h₀ →
          ∃ ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ,
            IsGappedState (isDecayingPotential_plane a (2 * |β|) J h) ω g ∧
            (∀ z P Q, ω (planeProduct z P Q) = ω (planeProduct 0 P Q)) ∧
            (∀ r, ∀ P Q P' Q' : Finset ((ℕ × ℕ) × Bool),
              (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) → (∀ e ∈ P' ∪ Q', e.1.1 < r ∧ e.1.2 < r) →
              ∀ z z' : ℤ × ℤ, ‖ω (planeProduct z P Q * planeProduct z' P' Q') -
                ω (planeProduct z P Q) * ω (planeProduct z' P' Q')‖ ≤
                  D r * Real.exp (-(d r * planeDist z z'))) ∧
            ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
              ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
                IsLowStates L a (2 * |β|) J h C c g ψ ∧
                ∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L) (P Q : Finset ((ℕ × ℕ) × Bool)),
                  (∀ e ∈ P ∪ Q, e.1.1 < r ∧ e.1.2 < r) → ∀ i j,
                    ‖stateInner L (ψ i) (localProduct (P.image (linkAt v)) (Q.image (linkAt v))
                      (ψ j)) - if i = j then ω (planeProduct 0 P Q) else 0‖ ≤
                        C' r * Real.exp (-(c' r * L))) := by
  obtain ⟨l, hl, H⟩ := exists_limitExpectation
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 J hJ ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β := by
    obtain ⟨l', -, H'⟩ := exists_topologicalOrder_iff
    exact hasFiniteCriterion_of_lt (fun ha hβ h2 ↦
      ((H' ha hβ).2.1 ((H' ha hβ).1.1 ((H ha hβ).1.2 h2))).2) ha hβ h1
  obtain ⟨h₁, hh₁, D, d, hD, hd, Hcl⟩ := exists_limitExpectation_clustering ha hβ hJ hcrit
  obtain ⟨h₀, hh₀, C, c, g, hc, hg, L₀, C', c', L', hc', H₂⟩ := (H ha hβ).2 h1 J hJ
  refine ⟨min h₀ h₁, lt_min hh₀ hh₁, C, c, g, hc, hg, L₀, C', c', L',
    fun r ↦ D r + 2 * Real.exp (d r * r), d, hc', hd, fun h hh ↦ ?_⟩
  have H₃ := H₂ h (hh.trans (min_le_left _ _))
  obtain ⟨ω, hω, hωP⟩ := exists_isGappedState hc hg hc' H₃
  refine ⟨ω, hω, fun z P Q ↦ by rw [hωP, hωP], fun r P Q P' Q' hPQ hPQ' z z' ↦ ?_,
    fun L _ hL ↦ ?_⟩
  · refine norm_planeProduct_mul_sub_le hω.map_one hωP (hD r) (hd r) hPQ hPQ' (fun x y hxy ↦ ?_)
      z z'
    have h2 := Hcl h (hh.trans (min_le_right _ _)) r P Q P' Q' hPQ hPQ' x y hxy
    rw [abs_of_neg hβ, mul_neg]
    exact h2
  · simp only [hωP]
    exact H₃ L hL

end LGT.Z2

end
