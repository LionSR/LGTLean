/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.InfiniteVolumeGroundState

/-!
# No local operator lowers the energy of a ground state in infinite volume

Let `d + Σ_k h_k` be the formal Hamiltonian of an infinite system on `ℓ²(X)`, with an unbounded
on-site term `d` and infinitely many bounded local terms `h_k`. Its commutator with a local operator
`A` is

`[H, A] = [d, A] + Σ_k [h_k, A]`,

where only the finitely many terms `h_k` that meet the region of `A` contribute, and `[d, A]` is a
bounded operator for suitable `A`: the operator `D` with the matrix elements
`D(x, z) = (d(x) - d(z)) A(x, z)` (`LGT.IsDiagCommutator`). For a limit `ω` of ground states of
finite volumes this file proves

`ω(A* [H, A]) ≥ 0`

(`LGT.nonneg_commutator_of_tendsto`). In a finite system the left side is
`⟨A ψ, (H - E₀) A ψ⟩`, the energy by which the state `A ψ` exceeds the ground state. So a local
operator applied to the state does not lower the energy, a statement about energy differences that
makes sense in infinite volume, where the energy itself is infinite. Written with `δ(A) = i [H, A]`
it is `-i ω(A* δ(A)) ≥ 0`, the standard infinitesimal form of the condition for a ground state; that
`δ` is the derivative of the dynamics at time zero is not proved here.

On a flux net with `d(l) = Σ_e φ(l_e)` a commutator `[d, A]` is bounded for every operator `A` that
is localized in a finite set `Y` of links and acts between finitely many fluxes on them, `A = P A P`
for a projection `P` of `LGT.FluxTail.fluxProj`. It is the commutator with the bounded local
observable `P Σ_{e ∈ Y} φ(l_e) P` (`LGT.FluxTail.isDiagCommutator_of_compressed`).

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`. The
theorems are the library's own.

## Main definitions

* `LGT.IsDiagCommutator` — the bounded operator `[d, A]`.

## Main results

* `LGT.nonneg_commutator_of_eigen` — the energy of `A ψ` above the ground state `ψ`.
* `LGT.nonneg_commutator_of_tendsto` — **local stability of the limit**.
* `LGT.FluxTail.isDiagCommutator_of_compressed` — the commutator with the on-site energy.
-/

open Filter Finset ManyBody Topology
open scoped lp ComplexOrder

noncomputable section

namespace LGT

open FluxTail UniformTrotter LocalNet

section Eigen

variable {X : Type*} {d : X → ℝ} {V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- The matrix elements of an operator determine its action. -/
theorem hasSum_kernel [DecidableEq X] (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (χ : ℓ²(X, ℂ)) (x : X) :
    HasSum (fun z ↦ kernel A x z * χ z) (A χ x) := by
  have h1 : HasSum (fun z ↦ A (lp.single 2 z (χ z)) x) (A χ x) := by
    have h2 := (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) χ).mapL A
    exact h2.mapL (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x)
  refine h1.congr_fun fun z ↦ ?_
  have h2 : lp.single 2 z (χ z) = χ z • (lp.single 2 z (1 : ℂ) : ℓ²(X, ℂ)) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [h2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The mean value of the diagonal term. -/
theorem inner_of_isMul {y φ : ℓ²(X, ℂ)} (h : IsMul d y φ) :
    inner ℂ y φ = ((∑' x, d x * ‖y x‖ ^ 2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [h x, RCLike.inner_apply', mul_left_comm, Complex.conj_mul']
  push_cast
  rfl

/-- **The commutator of an unbounded diagonal term with a bounded operator.** The bounded operator
`D` is `[d, A]` if `D(x, z) = (d(x) - d(z)) A(x, z)` for the matrix elements. -/
def IsDiagCommutator [DecidableEq X] (d : X → ℝ) (A D : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Prop :=
  ∀ x z, kernel D x z = ((d x - d z : ℝ) : ℂ) * kernel A x z

/-- Adding a multiple of the identity does not change the commutator. -/
theorem IsDiagCommutator.of_sub_smul_one [DecidableEq X] {A D : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {z : ℂ}
    (h : IsDiagCommutator d (A - z • 1) D) : IsDiagCommutator d A D := fun x y ↦ by
  rw [h x y]
  by_cases hxy : x = y
  · rw [hxy, sub_self, Complex.ofReal_zero, zero_mul, zero_mul]
  · have h1 : kernel (A - z • 1) x y =
        kernel A x y - z * (lp.single 2 y (1 : ℂ) : ℓ²(X, ℂ)) x := rfl
    rw [h1, lp.single_apply_ne 2 y _ hxy, mul_zero, sub_zero]

/-- An operator with a bounded commutator with `d` maps the domain of `d` into itself,
`d A χ = A d χ + [d, A] χ`. -/
theorem IsDiagCommutator.apply_of_isMul [DecidableEq X] {A D : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : IsDiagCommutator d A D) {χ φ : ℓ²(X, ℂ)} (hφ : IsMul d χ φ) :
    IsMul d (A χ) (A φ + D χ) := fun x ↦ by
  refine ((hasSum_kernel A φ x).add (hasSum_kernel D χ x)).unique ?_
  refine ((hasSum_kernel A χ x).mul_left (d x : ℂ)).congr_fun fun z ↦ ?_
  rw [h x z, hφ z]
  push_cast
  ring

/-- A lower bound of the energy in the states of finite support is one in the domain of the
Hamiltonian. -/
theorem mul_norm_sq_le_of_isMul {E : ℝ}
    (hE : ∀ y ∈ trialStates (Set.univ : Set X), E * ‖y‖ ^ 2 ≤ energy d V y) {y φ : ℓ²(X, ℂ)}
    (h : IsMul d y φ) : E * ‖y‖ ^ 2 ≤ (inner ℂ y (φ + V y)).re := by
  have h1 : ∀ S : Finset X, E * ‖cut (S : Set X) y‖ ^ 2 ≤
      (inner ℂ (cut (S : Set X) y) (cut (S : Set X) φ + V (cut (S : Set X) y))).re := fun S ↦ by
    refine (hE _ ⟨S.finite_toSet.subset fun x hx ↦ ?_, Set.subset_univ _⟩).trans_eq ?_
    · by_contra hx'
      exact hx (cut_apply_of_notMem hx' y)
    · have h2 : IsMul d (cut (S : Set X) y) (cut (S : Set X) φ) := fun x ↦ by
        by_cases hx : x ∈ (S : Set X)
        · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, h x]
        · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx, mul_zero]
      rw [energy, inner_add_right, Complex.add_re, inner_of_isMul h2, Complex.ofReal_re]
  refine le_of_tendsto_of_tendsto' (((tendsto_cut y).norm.pow 2).const_mul E) ?_ h1
  exact (Complex.continuous_re.tendsto _).comp ((tendsto_cut y).inner
    ((tendsto_cut φ).add ((V.continuous.tendsto _).comp (tendsto_cut y))))

/-- **The energy of `A ψ` above the ground state.** Let `ψ` be an eigenvector of `d + V` with the
least energy `E`, and let `A` be a bounded operator with a bounded commutator `D = [d, A]`. Then
`⟨ψ, A* [d + V, A] ψ⟩ = ⟨A ψ, (d + V - E) A ψ⟩ ≥ 0`. -/
theorem nonneg_commutator_of_eigen [DecidableEq X] (hV : IsSelfAdjoint V) {E : ℝ}
    (hE : ∀ y ∈ trialStates (Set.univ : Set X), E * ‖y‖ ^ 2 ≤ energy d V y) {ψ : ℓ²(X, ℂ)}
    (hψ : ∀ x, d x * ψ x + V ψ x = E * ψ x) {A D : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hD : IsDiagCommutator d A D) : 0 ≤ vectorFunctional ψ (star A * (D + (V * A - A * V))) := by
  have h1 : IsMul d ψ ((E : ℂ) • ψ - V ψ) := fun x ↦ by
    change (E : ℂ) * ψ x - V ψ x = d x * ψ x
    rw [← hψ x, add_sub_cancel_right]
  have h2 := hD.apply_of_isMul h1
  have h3 := mul_norm_sq_le_of_isMul hE h2
  set φ := A ((E : ℂ) • ψ - V ψ) + D ψ with hφ
  have h4 : vectorFunctional ψ (star A * (D + (V * A - A * V))) =
      inner ℂ (A ψ) (φ + V (A ψ)) - E * ‖A ψ‖ ^ 2 := by
    change inner ℂ ψ (ContinuousLinearMap.adjoint A (D ψ + (V (A ψ) - A (V ψ)))) = _
    rw [ContinuousLinearMap.adjoint_inner_right, hφ, map_sub, map_smul]
    have h5 : inner ℂ (A ψ) ((E : ℂ) • A ψ) = (E : ℂ) * ‖A ψ‖ ^ 2 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      rfl
    rw [← h5, ← inner_sub_right]
    congr 1
    abel
  -- the energy is real
  have h6 : (inner ℂ (A ψ) (φ + V (A ψ))).im = 0 := by
    have h7 := inner_conj_symm (𝕜 := ℂ) (A ψ) (V (A ψ))
    have h8 : inner ℂ (V (A ψ)) (A ψ) = inner ℂ (A ψ) (V (A ψ)) :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hV) (A ψ) (A ψ)
    rw [h8] at h7
    rw [inner_add_right, Complex.add_im, inner_of_isMul h2, Complex.ofReal_im, zero_add]
    exact Complex.conj_eq_iff_im.1 h7
  rw [h4, Complex.nonneg_iff]
  constructor
  · rw [Complex.sub_re]
    norm_cast
    linarith
  · rw [Complex.sub_im, h6]
    norm_cast

end Eigen

/-! ### The limit of infinite volume -/

section Limit

variable {X V K : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {d : X → ℝ} (h𝔄 : 𝔄.IsCommutantNet)

variable (Φ) in
/-- The Hamiltonian of finitely many terms, without the diagonal term, as an element of the
C*-algebra of the local operators. -/
def termsOn (T : Finset K) : starQuasiLocal h𝔄 :=
  ⟨Φ.hamiltonianOn T, sum_mem fun k _ ↦ mem_starQuasiLocal_of_mem_region h𝔄 (Φ.mem k)⟩

/-- The terms that do not meet the region of `A` do not contribute to the commutator. -/
theorem hamiltonianOn_mul_sub_mul {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Y : Finset V}
    (hA : A ∈ 𝔄.region Y) {T F : Finset K} (hT : ∀ k ∉ T, Disjoint (S k) Y) (hF : T ⊆ F) :
    Φ.hamiltonianOn F * A - A * Φ.hamiltonianOn F =
      Φ.hamiltonianOn T * A - A * Φ.hamiltonianOn T := by
  classical
  simp only [Interaction.hamiltonianOn, sum_mul, mul_sum, ← sum_sub_distrib]
  refine (sum_subset hF fun k _ hk ↦ ?_).symm
  exact sub_eq_zero.2 (𝔄.commute_of_disjoint (hT k hk) (Φ.mem k) hA)

/-- **No local operator lowers the energy.** Let `ω` be a limit of normalized ground states of the
Hamiltonians `d + Σ_{k ∈ F_i} h_k`, where every `k` belongs to `F_i` for large `i`. Let `A` be
localized in the region `Y` with a bounded commutator `D = [d, A]`, and let the finite set `T`
contain all terms whose supports meet `Y`. Then `ω(A* [H, A]) ≥ 0` for the commutator
`[H, A] = D + Σ_{k ∈ T} [h_k, A]` with the formal Hamiltonian of the infinite system. -/
theorem nonneg_commutator_of_tendsto [DecidableEq X] (hsa : ∀ k, IsSelfAdjoint (Φ.term k))
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Finset K} (hF : Tendsto F l atTop)
    {ψ : ι → ℓ²(X, ℂ)} (hψ : ∀ i, IsVolumeGroundState Φ d (F i) (ψ i))
    {ω : starQuasiLocal h𝔄 →L[ℂ] ℂ}
    (hlim : ∀ A, Tendsto (fun i ↦ vectorState _ (ψ i) A) l (𝓝 (ω A)))
    {A D : starQuasiLocal h𝔄} {Y : Finset V} (hA : (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ 𝔄.region Y)
    (hD : IsDiagCommutator d (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) D) {T : Finset K}
    (hT : ∀ k ∉ T, Disjoint (S k) Y) :
    0 ≤ ω (star A * (D + (termsOn Φ h𝔄 T * A - A * termsOn Φ h𝔄 T))) := by
  refine ge_of_tendsto (hlim _) ((hF.eventually_ge_atTop T).mono fun i hi ↦ ?_)
  obtain ⟨E, hE, hE'⟩ := (hψ i).exists_energy
  have h1 := nonneg_commutator_of_eigen (Interaction.isSelfAdjoint_hamiltonianOn hsa (F i)) hE'
    hE hD
  rw [hamiltonianOn_mul_sub_mul hA hT hi] at h1
  exact h1

end Limit

/-! ### Flux nets -/

namespace FluxTail

variable {X E 𝓕 : Type*} [AddCommGroup X] [AddCommGroup 𝓕] [DecidableEq X] {c : FluxConfig X E 𝓕}

/-- **The commutator with the on-site energy.** Let `d = d₁ + d₂`, where `d₂` depends only on the
fluxes outside `Y`, and let `A` be localized in `Y` and act between finitely many fluxes on the
links of `Y`, `A = P A P`. The commutator `[d, A]` is the commutator of `A` with the bounded
function `d₁` restricted to these fluxes. -/
theorem isDiagCommutator_of_compressed {d d₁ d₂ : X → ℝ} (hd : ∀ x, d x = d₁ x + d₂ x)
    {Y : Finset E} (hd₂ : ∀ x y, (∀ e ∉ Y, c.flux x e = c.flux y e) → d₂ x = d₂ y)
    {β : E → Finset 𝓕} {C : ℝ} (hC : ∀ x, |(fluxBox c Y β).indicator d₁ x| ≤ C)
    {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : A ∈ (fluxNet c).region Y)
    (hP : cut (fluxBox c Y β) * A * cut (fluxBox c Y β) = A) :
    IsDiagCommutator d A (mulOp _ C hC * A - A * mulOp _ C hC) := fun x z ↦ by
  set G := (fluxBox c Y β).indicator d₁ with hG
  have h1 : kernel (mulOp G C hC * A - A * mulOp G C hC) x z =
      ((G x - G z : ℝ) : ℂ) * kernel A x z := by
    change (G x : ℂ) * kernel A x z - A (mulOp G C hC (lp.single 2 z 1)) x = _
    rw [mulOp_single, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change _ - (G z : ℂ) * kernel A x z = _
    push_cast
    ring
  rw [h1]
  by_cases h0 : kernel A x z = 0
  · rw [h0, mul_zero, mul_zero]
  have hx : x ∈ fluxBox c Y β := by
    by_contra hx
    rw [← hP] at h0
    exact h0 (cut_apply_of_notMem hx _)
  have hz : z ∈ fluxBox c Y β := by
    by_contra hz
    rw [← hP] at h0
    exact h0 (kernel_compress_of_notMem_right hz)
  have h2 : d₂ x = d₂ z := hd₂ x z fun e he ↦ eq_of_kernel_ne_zero_of_mem hA h0 he
  rw [hG, Set.indicator_of_mem hx, Set.indicator_of_mem hz, hd, hd, h2, add_sub_add_right_eq_sub]

end FluxTail

end LGT
