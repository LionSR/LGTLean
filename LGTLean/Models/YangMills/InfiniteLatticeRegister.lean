/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactUnitaryLink
import LGTLean.Realization.InfiniteLattice

/-!
# A finite register for the untruncated Yang–Mills theory on the infinite lattice

Let `G` be a compact group with a continuous unitary representation `D : G → U(n)`, for example
`SU(N)`. The Hamiltonian of the pure gauge theory on `ℤ^d` is
`H = Σ_x a_x E_x² + Σ_p (β_p tr U_p + β̄_p tr U_p†)` with the link spaces `L²(G)`, without any
truncation, for bounded couplings of any size. The states are the square-summable functions on the
configurations of the representation basis of all links (`ManyBody.ConfigL2`), and the observables
are the quasi-local operators on them.

* `LGT.YangMills.IsRepresentationBasis.infiniteDynamics`: the dynamics `τ_t` in infinite volume, the
  limit in the norm of the evolutions in finite volume
  (`LGT.YangMills.IsRepresentationBasis.tendsto_infiniteDynamics`).
* `LGT.YangMills.IsRepresentationBasis.norm_inner_infiniteDynamics_sub_circuit_le`: a circuit on a
  finite register reproduces the matrix elements of `τ_t(X)` for local observables `X`. The register
  consists of the links in a ball of radius `R = O(BT + r + log(1/ε))`, with the electric energies
  at most `C M²`, `M = k + O(BT + log(R^d/ε))`; the constants depend on `d` and `n` only.
* `LGT.YangMills.IsRepresentationBasis.norm_inner_infiniteDynamics_sub_matrix_le`: the same for
  every contraction close to the evolution of the register, and
  `LGT.YangMills.IsRepresentationBasis.norm_inner_infiniteDynamics_sub_noisy_le` for a simulator
  with local errors, which enter with a power of the time.
* `LGT.YangMills.IsRepresentationBasis.exists_register_circuit`: the register and the number of
  steps depend on the bounds of the couplings, the time, the accuracy, the size of the support of
  the observable and the height of the initial states, and on nothing else.
* `LGT.YangMills.IsRepresentationBasis.card_gates_le`: the number of gates of a step is at most
  `2d - 1` times the number of links.

**What is not claimed.** The initial states are vectors of the register extended by a fixed
configuration `c` of the representation basis outside. The gates are the exponentials of the terms
of the Hamiltonian, on one link or on the four links of a plaquette; their decomposition into
elementary gates is not treated. The states of the register are not required to be gauge invariant.
The number of steps is that of the first-order product formula with a bound by the norms of all
terms, and is not optimal. The lattice spacing is fixed, and matter is not included: its
Jordan–Wigner representation depends on an order of the vertices.
-/

open Filter ManyBody MeasureTheory Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator lp

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

/-- **A representation basis of a link** for a compact group `G ⊆ U(n)`: an orthonormal basis of the
representative functions, for the inner product of `L²(G)`, of eigenfunctions of the electric energy
`E² = Σ_a (E_a)²`, whose eigenvalues are `ev`. The electric energy of the entries of the link
variable is at most `C`. The colour basis `T` consists of Hermitian generators with
`tr(T_a T_b) = δ_{ab}/2`. -/
structure IsRepresentationBasis [MeasurableSpace G] [BorelSpace G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {κ : Type*} {D : G →* Matrix n n ℂ} (μ : Measure G) [IsFiniteMeasure μ]
    (hD : Continuous D) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (T : ι → lieAlgebra D)
    (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (C : ℝ) : Prop where
  /-- The generators are Hermitian. -/
  isHermitian : ∀ a, (T a).val.IsHermitian
  /-- The generators are normalized. -/
  isColourBasis : IsColourBasis T
  /-- The basis is orthonormal in `L²(G)`. -/
  haarInner_eq : ∀ f f', haarInner μ hD hU f f' = basisInner b f f'
  /-- The electric energy is diagonal. -/
  casimir_eq : ∀ k, casimir T (b k) = (ev k : ℂ) • b k
  /-- The bound is positive. -/
  pos : 0 < C
  /-- The electric energy of the entries of the link variable. -/
  coeff_mem : ∀ i j, coeff D i j ∈ casimirCutoff T C ∧ coeffInv D i j ∈ casimirCutoff T C

variable [MeasurableSpace G] [BorelSpace G] {D : G →* Matrix n n ℂ} {μ : Measure G}
  [IsFiniteMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}

variable (μ hD hU) in
/-- **Every compact group has a representation basis.** -/
theorem exists_isRepresentationBasis [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] :
    ∃ (N : ℕ) (T : Fin N → lieAlgebra D) (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ)
      (C : ℝ), IsRepresentationBasis μ hD hU T b ev C := by
  obtain ⟨N, T, hTh, hT⟩ := exists_isColourBasis hU
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ hD hU hTh
  obtain ⟨C, hC, hCD⟩ := exists_coeff_mem_casimirCutoff hev
  exact ⟨N, T, κ, b, ev, C, hTh, hT, hb, hev, hC, hCD⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {C : ℝ} {d : ℕ}

variable (b) in
/-- **The magnetic energy of the infinite lattice** `ℤ^d`, `Σ_p (β_p tr U_p + β̄_p tr U_p†)`, as a
potential on the finite sets of links. -/
def infiniteMagnetic (β : InfinitePlaquette d → ℂ) :
    Finset (InfiniteLink d) → ConfigL2 (InfiniteLink d) κ →L[ℂ] ConfigL2 (InfiniteLink d) κ :=
  (infinitePlaquettes d).potential b (linkU D) (linkUrev D) β

variable (n d) in
/-- The strength `4 n (d-1) B` of the magnetic energy at a link. -/
def magneticStrength (B : ℝ) : ℝ := 2 * Fintype.card n * (2 * (d - 1) : ℕ) * B

/-- **The height of a state of a link**, `⌈√(E²/C)⌉`: it is at most `M` if and only if
`E² ≤ C M²`. -/
def linkHeight (ev : κ → ℝ) (C : ℝ) (_ : InfiniteLink d) (k : κ) : ℕ := casimirHeight C (ev k)

namespace IsRepresentationBasis

variable (h : IsRepresentationBasis μ hD hU T b ev C)
include h

theorem isUnitaryLink :
    IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D) :=
  isUnitaryLink_linkU hD hU μ h.isColourBasis h.haarInner_eq h.pos h.casimir_eq h.coeff_mem

theorem eigenvalue_nonneg [μ.IsMulLeftInvariant] (k : κ) : 0 ≤ ev k :=
  casimir_eigenvalue_nonneg hD hU μ h.isHermitian h.haarInner_eq h.casimir_eq k

variable {β : InfinitePlaquette d → ℂ} {B : ℝ}

theorem isFiniteRange (hB : ∀ p, ‖β p‖ ≤ B) (hB0 : 0 ≤ B) (o : Fin d → ℤ) :
    IsFiniteRange (infiniteMagnetic b β) (linkDistance o) 2 4 (magneticStrength n d B)
      (d * 3 ^ d) :=
  isFiniteRange_infinitePlaquettes h.isUnitaryLink o hB hB0

theorem isHeightStep (β : InfinitePlaquette d → ℂ) :
    IsHeightStep (linkHeight ev C) (infiniteMagnetic b β) :=
  (infinitePlaquettes d).isHeightStep β h.isUnitaryLink

/-- The magnetic energy of bounded couplings has a dynamics in infinite volume. -/
theorem isDecayingPotential (hβ : ∃ B, ∀ p, ‖β p‖ ≤ B) :
    IsDecayingPotential (infiniteMagnetic b β) :=
  let ⟨B, hB⟩ := hβ
  (h.isFiniteRange (fun p ↦ (hB p).trans (le_max_left B 0)) (le_max_right B 0)
    0).isDecayingPotential

/-- **The dynamics of the untruncated Yang–Mills theory on `ℤ^d`**, for every coupling: the
automorphisms `τ_t` of the quasi-local operators generated by
`H = Σ_x a_x E_x² + Σ_p (β_p tr U_p + β̄_p tr U_p†)`, with the unbounded electric energies `E_x²`,
arbitrary real `a_x` and bounded `β_p`. -/
def infiniteDynamics (a : InfiniteLink d → ℝ) (hβ : ∃ B, ∀ p, ‖β p‖ ≤ B) (t : ℝ) :
    (configNet (InfiniteLink d) κ).quasiLocal ≃ₐ[ℂ] (configNet (InfiniteLink d) κ).quasiLocal :=
  (h.isDecayingPotential hβ).dynamics (fun x k ↦ a x * ev k) t

/-- **The limit of infinite volume of the untruncated dynamics**, for every coupling: the
evolutions `e^{itH_Λ} X e^{-itH_Λ}` of a quasi-local operator with the Hamiltonians of the finite
sets `Λ` of links converge in the norm to `τ_t(X)`. -/
theorem tendsto_infiniteDynamics (a : InfiniteLink d → ℝ) (hβ : ∃ B, ∀ p, ‖β p‖ ≤ B) (t : ℝ)
    (X : (configNet (InfiniteLink d) κ).quasiLocal) :
    Tendsto (fun Λ ↦ (onSiteFlow (fun x k ↦ a x * ev k) (h.isDecayingPotential hβ).star_eq Λ).conj t
      (X : ConfigL2 (InfiniteLink d) κ →L[ℂ] ConfigL2 (InfiniteLink d) κ)) atTop
        (𝓝 (h.infiniteDynamics a hβ t X)) :=
  (h.isDecayingPotential hβ).tendsto_dynamics _ t X

/-- The dimension of the space of a link of the register is finite. -/
theorem finite_linkHeight_le (x : InfiniteLink d) (M : ℕ) :
    {k | linkHeight (d := d) ev C x k ≤ M}.Finite :=
  finite_casimirHeight_le hD hU h.isColourBasis h.pos h.casimir_eq M

/-- **The register is finite**: a finite set of links has finitely many configurations of bounded
height. -/
theorem finite_registerConfig (Λ : Finset (InfiniteLink d)) (M : ℕ) :
    Finite (RegisterConfig (linkHeight ev C) Λ M) :=
  have := fun x : Λ ↦ (h.finite_linkHeight_le x.val M).to_subtype
  Pi.finite

omit h [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] in
/-- **The size of the circuit**: a step has at most `(2d - 1) n` gates for a register with `n`
links, one for every link and one for every plaquette. -/
theorem card_gates_le (hd : 0 < d) (β : InfinitePlaquette d → ℂ) (Λ : Finset (InfiniteLink d)) :
    Fintype.card (Λ ⊕ activeRegions (infiniteMagnetic b β) Λ) ≤ (2 * d - 1) * Λ.card := by
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have h1 := (infinitePlaquettes d).card_activeRegions_le (b := b) (U := linkU D) (U' := linkUrev D)
    β card_through_infinitePlaquettes_le Λ
  have h2 : 2 * d - 1 = 1 + 2 * (d - 1) := by omega
  rw [h2, add_mul, one_mul, mul_comm (2 * (d - 1))]
  exact Nat.add_le_add_left h1 _

/-- **A finite register for the untruncated Yang–Mills theory on `ℤ^d`, with explicit constants.**
The magnetic couplings are at most `B`, and `χ = 4 n (d-1) B`; the electric couplings `a_x` are
arbitrary real numbers. Let `Λ` be the links at distance at most `R` from the vertex `o`, let the
states of the register have the heights at most `k + m`, and let `X` be an observable on links at
distance at most `r ≤ R`. If

* `R log 2 ≥ 128 χ T + log(1 + 16 · 4^r χ d 3^d T / ε)`,
* `m + 1 ≥ e² χ T` and `m + 1 ≥ log(8 d (2R+1)^d / ε)`,

then every contraction `W` that differs by at most `δ` from the evolution `e^{-itH_Λ}` of the
register, with the finite matrix `H_Λ` of `ManyBody.registerMatrix`, reproduces the matrix elements
of `τ_t(X)`, the evolution of the untruncated theory on the infinite lattice, up to
`(ε + 2δ) ‖X‖ ‖φ‖ ‖φ'‖`, for all times `|t| ≤ T` and all states `φ`, `φ'` of the register of height
at most `k`. For `W = e^{-itH_Λ}` one has `δ = 0`. -/
theorem norm_inner_infiniteDynamics_sub_matrix_le {a : InfiniteLink d → ℝ}
    (hB : ∀ p, ‖β p‖ ≤ B) (hB0 : 0 ≤ B) {o : Fin d → ℤ}
    {r R : ℕ} (hrR : r ≤ R) {Λ : Finset (InfiniteLink d)} (hΛ : ∀ x, x ∈ Λ ↔ linkDistance o x ≤ R)
    {k m : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (hR : 128 * magneticStrength n d B * T +
      Real.log (1 + 16 * 4 ^ r * magneticStrength n d B * (d * 3 ^ d) * T / ε) ≤ R * Real.log 2)
    (hm : Real.exp 2 * (magneticStrength n d B * T) ≤ m + 1)
    (hm' : Real.log (8 * (d * (2 * R + 1) ^ d) / ε) ≤ m + 1)
    [Fintype (RegisterConfig (linkHeight ev C) Λ (k + m))]
    [DecidableEq (RegisterConfig (linkHeight ev C) Λ (k + m))]
    {X : (configNet (InfiniteLink d) κ).quasiLocal} {S₀ : Finset (InfiniteLink d)}
    (hS : ∀ x ∈ S₀, linkDistance o x ≤ r)
    (hX : (X : ConfigL2 (InfiniteLink d) κ →L[ℂ] _) ∈ (configNet (InfiniteLink d) κ).region S₀)
    {t : ℝ} (ht : |t| ≤ T) (c : InfiniteLink d → κ)
    {φ φ' : RegisterConfig (linkHeight ev C) Λ (k + m) → ℂ}
    (hφ : ∀ q, φ q ≠ 0 → ∀ x : Λ, casimirHeight C (ev (q x)) ≤ k)
    (hφ' : ∀ q, φ' q ≠ 0 → ∀ x : Λ, casimirHeight C (ev (q x)) ≤ k)
    {W : Matrix (RegisterConfig (linkHeight ev C) Λ (k + m))
      (RegisterConfig (linkHeight ev C) Λ (k + m)) ℂ} (hW : ‖W‖ ≤ 1) {δ : ℝ}
    (hVW : ‖NormedSpace.exp (t • (-Complex.I • registerMatrix (linkHeight ev C)
      (infiniteMagnetic b β) Λ (k + m) c fun x j ↦ a x * ev j)) - W‖ ≤ δ) :
    ‖⟪finiteL2 (registerEmb (linkHeight ev C) Λ (k + m) c) φ,
        (h.infiniteDynamics a ⟨B, hB⟩ t X : ConfigL2 (InfiniteLink d) κ →L[ℂ] _)
          (finiteL2 (registerEmb (linkHeight ev C) Λ (k + m) c) φ')⟫_ℂ -
      star (W.mulVec φ) ⬝ᵥ
        (compressMatrix (registerEmb (linkHeight ev C) Λ (k + m) c) X).mulVec (W.mulVec φ')‖ ≤
      (ε + 2 * δ) * ‖(X : ConfigL2 (InfiniteLink d) κ →L[ℂ] ConfigL2 (InfiniteLink d) κ)‖ *
        ‖WithLp.toLp 2 φ‖ * ‖WithLp.toLp 2 φ'‖ := by
  set χ := magneticStrength n d B with hχ
  have hχ0 : 0 ≤ χ := by rw [hχ, magneticStrength]; positivity
  have hF := h.isFiniteRange hB hB0 o
  obtain rfl : Λ = hF.ball R := Finset.ext fun x ↦ (hΛ x).trans hF.mem_ball.symm
  have hcard : ((hF.ball R).card : ℝ) ≤ d * (2 * R + 1) ^ d := by
    exact_mod_cast card_le_of_linkDistance_le fun x hx ↦ (hΛ x).1 hx
  have h1 := hF.norm_inner_dynamics_sub_matrix_le (o := c) (h.isHeightStep β) hS hrR hX hφ hφ' hW
    hVW
  refine h1.trans ?_
  have h2 : registerError (hF.ball R).card 2 4 χ (d * 3 ^ d) r R m t ≤ ε := by
    refine registerError_le hχ0 (by positivity) hε ?_ hm ?_ ht
    · convert hR using 3 <;> ring
    · rcases Nat.eq_zero_or_pos (hF.ball R).card with h0 | h0
      · rw [h0]
        simp only [Nat.cast_zero, mul_zero, zero_div, Real.log_zero]
        positivity
      · refine le_trans (Real.log_le_log (by positivity) ?_) hm'
        gcongr
  gcongr

/-- **A circuit on a finite register for the untruncated Yang–Mills theory on `ℤ^d`, with explicit
constants.** The electric couplings are at most `A` and the magnetic couplings at most `B`,
`χ = 4 n (d-1) B`. Let `Λ` be the links at distance at most `R` from the vertex `o`, let the states
of the register have the heights at most `k + m`, and let `X` be an observable on links at distance
at most `r ≤ R`. If

* `R log 2 ≥ 128 χ T + log(1 + 16 · 4^r χ d 3^d T / ε)`,
* `m + 1 ≥ e² χ T` and `m + 1 ≥ log(8 d (2R+1)^d / ε)`,
* `N ≥ T² (d (2R+1)^d (A C (k+m)² + χ))² / ε`,

then the circuit `W` of `N` steps of the first-order product formula on the register reproduces the
matrix elements of `τ_t(X)`, the evolution of the untruncated theory on the infinite lattice, up to
`2ε ‖X‖ ‖φ‖ ‖φ'‖`, for all times `|t| ≤ T` and all states `φ`, `φ'` of the register of height at
most `k`. -/
theorem norm_inner_infiniteDynamics_sub_circuit_le [μ.IsMulLeftInvariant]
    {a : InfiniteLink d → ℝ} {A : ℝ}
    (hA : ∀ x, |a x| ≤ A) (hA0 : 0 ≤ A) (hB : ∀ p, ‖β p‖ ≤ B) (hB0 : 0 ≤ B) {o : Fin d → ℤ}
    {r R : ℕ} (hrR : r ≤ R) {Λ : Finset (InfiniteLink d)} (hΛ : ∀ x, x ∈ Λ ↔ linkDistance o x ≤ R)
    {k m N : ℕ} (hN : 0 < N) {T ε : ℝ} (hε : 0 < ε)
    (hR : 128 * magneticStrength n d B * T +
      Real.log (1 + 16 * 4 ^ r * magneticStrength n d B * (d * 3 ^ d) * T / ε) ≤ R * Real.log 2)
    (hm : Real.exp 2 * (magneticStrength n d B * T) ≤ m + 1)
    (hm' : Real.log (8 * (d * (2 * R + 1) ^ d) / ε) ≤ m + 1)
    (hN' : T ^ 2 * (d * (2 * R + 1) ^ d *
      (A * (C * (k + m) ^ 2) + magneticStrength n d B)) ^ 2 / ε ≤ N)
    [Fintype (RegisterConfig (linkHeight ev C) Λ (k + m))]
    [DecidableEq (RegisterConfig (linkHeight ev C) Λ (k + m))]
    {X : (configNet (InfiniteLink d) κ).quasiLocal} {S₀ : Finset (InfiniteLink d)}
    (hS : ∀ x ∈ S₀, linkDistance o x ≤ r)
    (hX : (X : ConfigL2 (InfiniteLink d) κ →L[ℂ] _) ∈ (configNet (InfiniteLink d) κ).region S₀)
    {t : ℝ} (ht : |t| ≤ T) (c : InfiniteLink d → κ)
    {φ φ' : RegisterConfig (linkHeight ev C) Λ (k + m) → ℂ}
    (hφ : ∀ q, φ q ≠ 0 → ∀ x : Λ, casimirHeight C (ev (q x)) ≤ k)
    (hφ' : ∀ q, φ' q ≠ 0 → ∀ x : Λ, casimirHeight C (ev (q x)) ≤ k) :
    ‖⟪finiteL2 (registerEmb (linkHeight ev C) Λ (k + m) c) φ,
        (h.infiniteDynamics a ⟨B, hB⟩ t X : ConfigL2 (InfiniteLink d) κ →L[ℂ] _)
          (finiteL2 (registerEmb (linkHeight ev C) Λ (k + m) c) φ')⟫_ℂ -
      star ((registerCircuit (linkHeight ev C) (infiniteMagnetic b β) Λ (k + m) c
          (fun x j ↦ a x * ev j) t N).mulVec φ) ⬝ᵥ
        (compressMatrix (registerEmb (linkHeight ev C) Λ (k + m) c) X).mulVec
          ((registerCircuit (linkHeight ev C) (infiniteMagnetic b β) Λ (k + m) c
            (fun x j ↦ a x * ev j) t N).mulVec φ')‖ ≤
      2 * ε * ‖(X : ConfigL2 (InfiniteLink d) κ →L[ℂ] ConfigL2 (InfiniteLink d) κ)‖ *
        ‖WithLp.toLp 2 φ‖ * ‖WithLp.toLp 2 φ'‖ := by
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  set χ := magneticStrength n d B with hχ
  have hχ0 : 0 ≤ χ := by rw [hχ, magneticStrength]; positivity
  have hF := h.isFiniteRange hB hB0 o
  obtain rfl : Λ = hF.ball R := Finset.ext fun x ↦ (hΛ x).trans hF.mem_ball.symm
  have hcard : ((hF.ball R).card : ℝ) ≤ d * (2 * R + 1) ^ d := by
    exact_mod_cast card_le_of_linkDistance_le fun x hx ↦ (hΛ x).1 hx
  have hw : ∀ x ∈ hF.ball R, ∀ j, linkHeight ev C x j ≤ k + m →
      |a x * ev j| ≤ A * (C * (k + m) ^ 2) := fun x _ j hj ↦ by
    have h1 := (casimirHeight_le_iff h.pos).1 hj
    push_cast at h1
    rw [abs_mul, abs_of_nonneg (h.eigenvalue_nonneg j)]
    exact mul_le_mul (hA x) h1 (h.eigenvalue_nonneg j) hA0
  have hC := h.pos
  have hw0 : 0 ≤ A * (C * (k + m : ℝ) ^ 2) := by positivity
  refine (h.norm_inner_infiniteDynamics_sub_matrix_le hB hB0 hrR hΛ hε hR hm hm' hS hX ht c hφ hφ'
    (norm_familyTrotter_le (isHermitian_registerTerm hF.star_eq _) t N)
    (hF.norm_exp_sub_registerCircuit_le ((infinitePlaquettes d).potential_empty β) hw0 hw t
      hN)).trans ?_
  have h3 : 2 * (t ^ 2 * ((hF.ball R).card * (A * (C * (k + m) ^ 2) + χ)) ^ 2 / (2 * N)) ≤ ε := by
    have ht2 : t ^ 2 ≤ T ^ 2 := by rw [← sq_abs]; gcongr
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [show ∀ x : ℝ, 2 * (x / (2 * N)) = x / N from fun x ↦ by field_simp, div_le_iff₀ hN0]
    rw [div_le_iff₀ hε, mul_comm (N : ℝ)] at hN'
    refine le_trans ?_ hN'
    gcongr
  calc _ ≤ (ε + ε) * ‖(X : ConfigL2 (InfiniteLink d) κ →L[ℂ] ConfigL2 (InfiniteLink d) κ)‖ *
        ‖WithLp.toLp 2 φ‖ * ‖WithLp.toLp 2 φ'‖ := by gcongr
    _ = _ := by ring

/-- **Errors of the simulator.** Let the simulator on the register have the Hamiltonian
`H_Λ + Σ_j Δ_j`, where every term of the Hamiltonian, one for a link and one for a plaquette, has an
error `Δ_j` of size at most `δ`. The error of the matrix elements is at most
`ε + 2T (2d-1) d (2R+1)^d δ`: with `R = O(T + r + log(1/ε))`, the local errors enter with the power
`T (T + r + log(1/ε))^d` of the time. -/
theorem norm_inner_infiniteDynamics_sub_noisy_le {a : InfiniteLink d → ℝ}
    (hB : ∀ p, ‖β p‖ ≤ B) (hB0 : 0 ≤ B) {o : Fin d → ℤ}
    {r R : ℕ} (hrR : r ≤ R) {Λ : Finset (InfiniteLink d)} (hΛ : ∀ x, x ∈ Λ ↔ linkDistance o x ≤ R)
    {k m : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (hR : 128 * magneticStrength n d B * T +
      Real.log (1 + 16 * 4 ^ r * magneticStrength n d B * (d * 3 ^ d) * T / ε) ≤ R * Real.log 2)
    (hm : Real.exp 2 * (magneticStrength n d B * T) ≤ m + 1)
    (hm' : Real.log (8 * (d * (2 * R + 1) ^ d) / ε) ≤ m + 1)
    [Fintype (RegisterConfig (linkHeight ev C) Λ (k + m))]
    [DecidableEq (RegisterConfig (linkHeight ev C) Λ (k + m))]
    {X : (configNet (InfiniteLink d) κ).quasiLocal} {S₀ : Finset (InfiniteLink d)}
    (hS : ∀ x ∈ S₀, linkDistance o x ≤ r)
    (hX : (X : ConfigL2 (InfiniteLink d) κ →L[ℂ] _) ∈ (configNet (InfiniteLink d) κ).region S₀)
    {t : ℝ} (ht : |t| ≤ T) (c : InfiniteLink d → κ)
    {φ φ' : RegisterConfig (linkHeight ev C) Λ (k + m) → ℂ}
    (hφ : ∀ q, φ q ≠ 0 → ∀ x : Λ, casimirHeight C (ev (q x)) ≤ k)
    (hφ' : ∀ q, φ' q ≠ 0 → ∀ x : Λ, casimirHeight C (ev (q x)) ≤ k)
    {Δ : Λ ⊕ activeRegions (infiniteMagnetic b β) Λ →
      Matrix (RegisterConfig (linkHeight ev C) Λ (k + m))
        (RegisterConfig (linkHeight ev C) Λ (k + m)) ℂ}
    (hΔ : ∀ j, (Δ j).IsHermitian) {δ : ℝ} (hδ0 : 0 ≤ δ) (hΔδ : ∀ j, ‖Δ j‖ ≤ δ) (hd : 0 < d) :
    ‖⟪finiteL2 (registerEmb (linkHeight ev C) Λ (k + m) c) φ,
        (h.infiniteDynamics a ⟨B, hB⟩ t X : ConfigL2 (InfiniteLink d) κ →L[ℂ] _)
          (finiteL2 (registerEmb (linkHeight ev C) Λ (k + m) c) φ')⟫_ℂ -
      star ((NormedSpace.exp (t • (-Complex.I • (registerMatrix (linkHeight ev C)
          (infiniteMagnetic b β) Λ (k + m) c (fun x j ↦ a x * ev j) + ∑ j, Δ j)))).mulVec φ) ⬝ᵥ
        (compressMatrix (registerEmb (linkHeight ev C) Λ (k + m) c) X).mulVec
          ((NormedSpace.exp (t • (-Complex.I • (registerMatrix (linkHeight ev C)
          (infiniteMagnetic b β) Λ (k + m) c (fun x j ↦ a x * ev j) + ∑ j, Δ j)))).mulVec φ')‖ ≤
      (ε + 2 * (T * ((2 * d - 1 : ℕ) * (d * (2 * R + 1) ^ d) * δ))) *
        ‖(X : ConfigL2 (InfiniteLink d) κ →L[ℂ] ConfigL2 (InfiniteLink d) κ)‖ *
        ‖WithLp.toLp 2 φ‖ * ‖WithLp.toLp 2 φ'‖ := by
  classical
  have hF := h.isFiniteRange hB hB0 o
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hH : (registerMatrix (linkHeight ev C) (infiniteMagnetic b β) Λ (k + m) c
      fun x j ↦ a x * ev j).IsHermitian := isHermitian_registerMatrix _ hF.star_eq
  have hS' : (∑ j, Δ j).IsHermitian :=
    isSelfAdjoint_sum Finset.univ fun j _ ↦ (hΔ j : IsSelfAdjoint (Δ j))
  have hcard : (Λ.card : ℝ) ≤ d * (2 * R + 1) ^ d := by
    exact_mod_cast card_le_of_linkDistance_le fun x hx ↦ (hΛ x).1 hx
  have h1 : ‖∑ j, Δ j‖ ≤ (2 * d - 1 : ℕ) * (d * (2 * R + 1) ^ d) * δ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ δ fun j _ ↦ hΔδ j).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
    have h2 : (Fintype.card (Λ ⊕ activeRegions (infiniteMagnetic b β) Λ) : ℝ) ≤
        (2 * d - 1 : ℕ) * Λ.card := by exact_mod_cast card_gates_le hd β Λ
    gcongr
    exact h2.trans (by gcongr)
  refine h.norm_inner_infiniteDynamics_sub_matrix_le hB hB0 hrR hΛ hε hR hm hm' hS hX ht c hφ hφ'
    ?_ ((norm_exp_sub_exp_matrix_le hH (hH.add hS') t).trans ?_)
  · have h2 := norm_exp_neg_I_smul_matrix_le (hH.add hS') t
    rwa [show (-Complex.I * t) • _ = t • (-Complex.I • _) by
      rw [← Complex.coe_smul, smul_smul, mul_comm]] at h2
  · rw [sub_add_cancel_left, norm_neg]
    gcongr

/-- **A quantum computer simulates local physics of the untruncated Yang–Mills theory in infinite
volume with resources that depend on the time and the accuracy only.** For bounds `A`, `B` of the
couplings, a time `T`, an accuracy `ε > 0`, a size `r` of the support of the observable and a height
`k` of the initial states there are a radius `R`, a cutoff `M` and a number `N` of steps such that:
for all couplings within the bounds and every ball of radius `R`, the circuit of `N` steps on the
register of the links of the ball with electric energies at most `C M²` reproduces, up to `ε`, the
matrix elements of every observable of norm `1` on the links at distance at most `r` of the centre,
evolved for a time `|t| ≤ T` by the untruncated theory on `ℤ^d`, between all normalized states of
the register of height at most `k`. -/
theorem exists_register_circuit [μ.IsMulLeftInvariant] (d : ℕ) {A B : ℝ} (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (T : ℝ) {ε : ℝ} (hε : 0 < ε) (r k : ℕ) :
    ∃ R M N : ℕ, r ≤ R ∧ k ≤ M ∧ 0 < N ∧
      ∀ (a : InfiniteLink d → ℝ) (_ : ∀ x, |a x| ≤ A) (β : InfinitePlaquette d → ℂ)
        (hB : ∀ p, ‖β p‖ ≤ B) (o : Fin d → ℤ) (Λ : Finset (InfiniteLink d))
        (_ : ∀ x, x ∈ Λ ↔ linkDistance o x ≤ R)
        [Fintype (RegisterConfig (linkHeight ev C) Λ M)]
        [DecidableEq (RegisterConfig (linkHeight ev C) Λ M)]
        (S₀ : Finset (InfiniteLink d)) (_ : ∀ x ∈ S₀, linkDistance o x ≤ r)
        (X : (configNet (InfiniteLink d) κ).quasiLocal)
        (_ : (X : ConfigL2 (InfiniteLink d) κ →L[ℂ] _) ∈ (configNet (InfiniteLink d) κ).region S₀)
        (t : ℝ) (_ : |t| ≤ T) (c : InfiniteLink d → κ)
        (φ φ' : RegisterConfig (linkHeight ev C) Λ M → ℂ)
        (_ : ∀ q, φ q ≠ 0 → ∀ x : Λ, casimirHeight C (ev (q x)) ≤ k)
        (_ : ∀ q, φ' q ≠ 0 → ∀ x : Λ, casimirHeight C (ev (q x)) ≤ k),
        ‖⟪finiteL2 (registerEmb (linkHeight ev C) Λ M c) φ,
            (h.infiniteDynamics a ⟨B, hB⟩ t X : ConfigL2 (InfiniteLink d) κ →L[ℂ] _)
              (finiteL2 (registerEmb (linkHeight ev C) Λ M c) φ')⟫_ℂ -
          star ((registerCircuit (linkHeight ev C) (infiniteMagnetic b β) Λ M c
              (fun x j ↦ a x * ev j) t N).mulVec φ) ⬝ᵥ
            (compressMatrix (registerEmb (linkHeight ev C) Λ M c) X).mulVec
              ((registerCircuit (linkHeight ev C) (infiniteMagnetic b β) Λ M c
                (fun x j ↦ a x * ev j) t N).mulVec φ')‖ ≤
          ε * ‖(X : ConfigL2 (InfiniteLink d) κ →L[ℂ] ConfigL2 (InfiniteLink d) κ)‖ *
            ‖WithLp.toLp 2 φ‖ * ‖WithLp.toLp 2 φ'‖ := by
  set χ := magneticStrength n d B
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge ((128 * χ * T +
    Real.log (1 + 16 * 4 ^ r * χ * (d * 3 ^ d) * T / (ε / 2))) / Real.log 2)
  set R := max r R₀
  have hR : 128 * χ * T + Real.log (1 + 16 * 4 ^ r * χ * (d * 3 ^ d) * T / (ε / 2)) ≤
      R * Real.log 2 := by
    rw [← div_le_iff₀ hlog]
    exact hR₀.trans (by exact_mod_cast le_max_right r R₀)
  obtain ⟨m, hm⟩ := exists_nat_ge (max (Real.exp 2 * (χ * T))
    (Real.log (8 * (d * (2 * R + 1) ^ d) / (ε / 2))))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (T ^ 2 * (d * (2 * R + 1) ^ d *
    (A * (C * (k + m) ^ 2) + χ)) ^ 2 / (ε / 2))
  refine ⟨R, k + m, N₀ + 1, le_max_left _ _, Nat.le_add_right _ _, Nat.succ_pos _,
    fun a hA β hB o Λ hΛ _ _ S₀ hS X hX t ht c φ φ' hφ hφ' ↦ ?_⟩
  have h1 := h.norm_inner_infiniteDynamics_sub_circuit_le hA hA0 hB hB0 (le_max_left r R₀) hΛ
    (Nat.succ_pos N₀) (half_pos hε) hR (((le_max_left _ _).trans hm).trans (by linarith))
    (((le_max_right _ _).trans hm).trans (by linarith))
    (hN₀.trans (by push_cast; linarith)) hS hX ht c hφ hφ'
  refine h1.trans_eq ?_
  ring

end IsRepresentationBasis

end YangMills

end LGT

end
