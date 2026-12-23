/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteSector
import LGTLean.Examples.ZNClock
import LGTLean.Gauge.Divergence
import LGTLean.Models.PureFlux.Defs
import LGTLean.Realization.AbelianFlux
import LGTLean.Reduction.WeylPerturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The `ℤ_N` gauge theory as `N → ∞`: compact QED on a flux window

The review of Zohar, Cirac and Reznik writes the `ℤ_N` link with the clock and shift operators,
`P = e^{iδE}` and `Q = e^{iA}`, `δ = 2π / N`, which "in the `N → ∞` limit will correspond to
cQED's conjugate electric field and vector potential", and the Hamiltonian of Horn,
`H_N = -(λ/2) Σ_e (P_e + P_e†) - (1/2) Σ_p (Q₁ Q₂ Q₃† Q₄† + h.c.)`, which "tend[s] to the
Abelian Kogut–Susskind Hamiltonian `eq:abKS`" `H_KS = (g²/2) Σ_e L_e² - (1/g²) Σ_p cos(θ_p)`
as `N → ∞`. The scaling of `λ` with `N` is not given. This file fixes it and proves the
statement on every flux window, with an explicit error.

*The scaling.* On a flux `m` with `|m| < N / 2`, `-(λ/2)(P + P†) = -λ cos(δ m)`, and with
`λ = g² / δ²` (`LGT.ZNLimit.coupling`),
`-λ cos(δ m) + λ = (g²/2) m² + O(g² δ² m⁴)`, precisely
`|(g²/2) m² - λ (1 - cos(δ m))| ≤ g² δ² m⁴ / 24` (`LGT.ZNLimit.abs_electric_link_le`). The
plaquette coupling of `H_KS` is `1/g²` where the source's `H_N` has `1`; since
`g² H_N(λ / g², 1 / g²) = H_N(λ, 1)` (`LGT.ZNLimit.hamiltonianZN_one_eq_smul`), the comparison
is with the source's Hamiltonian at `λ = g⁴ / δ² = g⁴ N² / (4π²)`, measured in units of `g²`.

*The two Hamiltonians.* Both are the Kogut–Susskind Hamiltonian of the library,
`LGT.GaugeSystem.KogutSusskind.interaction`, for the pure abelian theory in the flux basis
(`LGT.PureFlux.hamiltonian`): on a finite lattice `Λ` with plaquette loops `plaq p`, listed with
both orientations, `H_KS` (`LGT.ZNLimit.hamiltonianKS`) has integer fluxes, the gauge group `U(1)`
and the electric energy `(g²/2) m²`, and `H_N` (`LGT.ZNLimit.hamiltonianZN`) has fluxes modulo
`N`, the gauge group `μ_N ≅ ℤ_N` and the electric energy `-(λ/2)(e^{iδm} + e^{-iδm})`, the term
`-(λ/2)(P_e + P_e†)` with `P_e` the clock operator `LGT.ZNClock.clock` of `ω = e^{2πi/N}`
(`LGT.ZNLimit.linkEmb_electric_eq_clock`). On the flux bases, finitely supported functions of
`l : E → ℤ` and of `l : E → ℤ_N`, the Wilson loop of a plaquette shifts the fluxes by the flow
`w_p` of its loop (for the square lattice, `U₁ U₂ U₃† U₄†`), and the Hamiltonians are a diagonal
operator plus these shifts (`LGT.ZNLimit.hamiltonianKS_eq`, `LGT.ZNLimit.hamiltonianZN_eq`).

*The window.* Reduction modulo `N` is
injective on the window `W_M = {|l_e| ≤ M}` for `2 M < N`, and identifies `W_M` with a set of
basis states of the `ℤ_N` theory. For `|w_{p,e}| ≤ K` and `2 M + K < N`, a plaquette moves a
state of the window to a state of the window modulo `N` exactly when it does so on the
integers, so the compressions of the two plaquette terms to the window agree exactly; the
compressions of the electric terms differ by the diagonal electric error, at most
`|E| g² δ² M⁴ / 24`. Hence (`LGT.ZNLimit.abs_eigenvalues_compressAlong_sub_le`, by Weyl's
bound) the sorted eigenvalues of the compressions of `H_N + λ |E|` and of `H_KS` to the window
differ by at most `|E| g² (2π)² M⁴ / (24 N²)`, index by index, and converge as `N → ∞`
(`LGT.ZNLimit.tendsto_eigenvalues_compressAlong`). The same holds on the gauge-invariant part
of the window, where for `2 |E| M + |q_v| < N` the `ℤ_N` Gauss law `div l ≡ q (mod N)` and the
`U(1)` Gauss law `div l = q` select the same states
(`LGT.ZNLimit.image_reduce_gaugeWindow`, `LGT.ZNLimit.abs_eigenvalues_gaugeWindow_sub_le`).

**Scope restriction (flux window, finite lattice):** this file proves the convergence for the
compressions of both Hamiltonians to a fixed flux window `|l_e| ≤ M`, on a finite lattice,
with the error growing with the number of links and with `M⁴`. The convergence of the low
spectrum on the whole flux space, where the electric term `-λ cos(δ E)` of the `ℤ_N` theory is
bounded while `(g²/2) E²` is not, is `LGTLean.Examples.ZNLimitSpectrum`, from the confinement of
`LGTLean.Examples.ZNLimitConfinement`, and on the Gauss law sectors of the whole flux space
`LGTLean.Examples.ZNLimitGauss`. The convergence of the time evolution on the whole flux space, for
every state and every time and with an explicit error, is `LGTLean.Examples.ZNLimitEvolution`. See
`docs/paper-gaps/zcr16_zn_large_n_limit.tex`.

The section `LGT.Compression` (the compression `LGT.Compression.compressAlong` along a map of
basis sets, Hermitian kernels, the bound on a compressed diagonal operator) states no gauge
theory; it extends the compressions of `LGTLean.Examples.PenaltyPlaquetteSector` and moves with
them, next to `LGTLean.Realization.FinsuppOperator` or to QICLean, once their interface is settled.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 815–887 (the
`ℤ_N` theory: `P`, `Q` and `δ` at lines 825–851, `P = e^{iδE}` and the `N → ∞` limit at
lines 856–861, the Hamiltonian at lines 864–866, the Gauss law at lines 869–884), and
`eq:abKS` (line 726) with the Gauss law of compact QED (lines 749–758).

## Main definitions

* `LGT.Compression.compressAlong` — the compression of an operator along a map of basis sets.
* `LGT.ZNLimit.reduce` — the reduction of integer fluxes modulo `N`.
* `LGT.ZNLimit.window`, `LGT.ZNLimit.gaugeWindow` — the flux window `|l_e| ≤ M` and its
  gauge-invariant part.
* `LGT.ZNLimit.zmodChar`, `LGT.ZNLimit.rootGen` — the gauge group `μ_N` of the `ℤ_N` theory and
  its generator `e^{2πi/N}`.
* `LGT.ZNLimit.hamiltonianZN` — the `ℤ_N` Hamiltonian of the source, the library's
  Kogut–Susskind Hamiltonian `LGT.PureFlux.hamiltonian` of the `ℤ_N` theory.
* `LGT.ZNLimit.hamiltonianKS` — the Kogut–Susskind Hamiltonian of compact QED, the library's
  `LGT.PureFlux.hamiltonian` of the `U(1)` theory.
* `LGT.ZNLimit.coupling` — the scaling `λ = g² / δ²`.

## Main results

* `LGT.Compression.compressAlong_conj_eq_compress_image` — the compression along a map
  injective on `s` is the compression to the image, in the basis `s`.
* `LGT.ZNLimit.abs_cos_sub_one_sub_sq_div_two_le`, `LGT.ZNLimit.abs_electric_link_le` — the
  electric term of one link to fourth order.
* `LGT.ZNLimit.linkEmb_electric_eq_clock`, `LGT.ZNLimit.hamiltonianZN_eq`,
  `LGT.ZNLimit.hamiltonianKS_eq` — the two Hamiltonians on the flux bases.
* `LGT.ZNLimit.compressAlong_raise`, `LGT.ZNLimit.compressAlong_lower` — a shift by any integer
  flow modulo `N`, compressed to a window, is the integer shift.
* `LGT.ZNLimit.compressAlong_hamiltonianZN` — the two Hamiltonians on the window agree up to
  the electric error.
* `LGT.ZNLimit.abs_eigenvalues_compressAlong_sub_le`,
  `LGT.ZNLimit.tendsto_eigenvalues_compressAlong` — the spectra on the window, with the
  explicit error and the limit.
* `LGT.ZNLimit.divergence_eq_of_reduce`, `LGT.ZNLimit.image_reduce_gaugeWindow`,
  `LGT.ZNLimit.abs_eigenvalues_gaugeWindow_sub_le` — the Gauss laws agree on the window, and the
  spectra on its gauge-invariant part.
-/

namespace LGT

namespace Compression

open scoped InnerProductSpace

variable {X Y : Type*} [DecidableEq X]

/-- **The compression of an operator along a map of basis sets**: for `ι : X → Y` and a finite
set `s` of `X`, the operator on `ℓ²(s)` with the matrix elements `⟨ι c'| T |ι c⟩` for
`c, c' ∈ s`. When `ι` is injective on `s` it is the compression of `T` to the span of the basis
states `|ι c⟩`, `c ∈ s`, written in the basis `s`
(`LGT.Compression.compressAlong_conj_eq_compress_image`). For `ι = id` it is
`LGT.Compression.compress`. -/
noncomputable def compressAlong (ι : X → Y) (s : Finset X) :
    Module.End ℂ (Y →₀ ℂ) →ₗ[ℂ] Module.End ℂ (EuclideanSpace ℂ s) where
  toFun T := Matrix.toEuclideanLin (Matrix.of fun c' c : s ↦ T (Finsupp.single (ι c) 1) (ι c'))
  map_add' T T' := by
    rw [← map_add]
    congr 1
  map_smul' a T := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1

/-- The compression is the compression along the identity. -/
theorem compress_eq_compressAlong (s : Finset X) (T : Module.End ℂ (X →₀ ℂ)) :
    compress s T = compressAlong id s T :=
  rfl

variable {s : Finset X}

/-- The coordinates of an operator compressed along `ι`. -/
theorem compressAlong_apply (ι : X → Y) (T : Module.End ℂ (Y →₀ ℂ)) (x : EuclideanSpace ℂ s)
    (c' : s) :
    compressAlong ι s T x c' = ∑ c : s, T (Finsupp.single (ι c) 1) (ι c') * x c := by
  simp [compressAlong, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- **A diagonal operator compressed along a map injective on `s`** is the compression of the
pulled-back diagonal operator. -/
theorem compressAlong_diagEnd {ι : X → Y} (hι : Set.InjOn ι s) (f : Y → ℂ) :
    compressAlong ι s (diagEnd f) = compress s (diagEnd (f ∘ ι)) := by
  classical
  ext1 x
  ext c'
  rw [compressAlong_apply, compress_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [diagEnd_single, mul_one, Finsupp.single_apply, Function.comp_apply,
    hι.eq_iff c.property c'.property]

/-- **A shift compressed along `ι`** is the compression of a shift `σ` when `σ'` moves the basis
states of `ι(s)` as `σ` moves those of `s`: `σ' (ι c) = ι c' ↔ σ c = c'` for `c, c' ∈ s`. -/
theorem compressAlong_shiftEnd {ι : X → Y} {σ' : Y → Y} {σ : X → X}
    (h : ∀ c ∈ s, ∀ c' ∈ s, σ' (ι c) = ι c' ↔ σ c = c') :
    compressAlong ι s (shiftEnd ℂ σ') = compress s (shiftEnd ℂ σ) := by
  classical
  ext1 x
  ext c'
  rw [compressAlong_apply, compress_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [shiftEnd_single, Finsupp.single_apply, h c c.property c' c'.property]

/-- An operator has a **Hermitian kernel** when its matrix elements satisfy
`⟨y'| T |y⟩ = conj ⟨y| T |y'⟩`. -/
def IsHermitianKernel (T : Module.End ℂ (Y →₀ ℂ)) : Prop :=
  ∀ y y', T (Finsupp.single y 1) y' = starRingEnd ℂ (T (Finsupp.single y' 1) y)

theorem IsHermitianKernel.add {T T' : Module.End ℂ (Y →₀ ℂ)} (hT : IsHermitianKernel T)
    (hT' : IsHermitianKernel T') : IsHermitianKernel (T + T') := fun y y' ↦ by
  simp [hT y y', hT' y y']

theorem IsHermitianKernel.smul {T : Module.End ℂ (Y →₀ ℂ)} (hT : IsHermitianKernel T) (r : ℝ) :
    IsHermitianKernel ((r : ℂ) • T) := fun y y' ↦ by
  simp [hT y y']

theorem IsHermitianKernel.sum {ι : Type*} (t : Finset ι) {T : ι → Module.End ℂ (Y →₀ ℂ)}
    (hT : ∀ i ∈ t, IsHermitianKernel (T i)) : IsHermitianKernel (∑ i ∈ t, T i) :=
  fun y y' ↦ by
    simp only [LinearMap.sum_apply, Finsupp.finsetSum_apply, map_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hT i hi y y'

/-- A diagonal operator with real entries has a Hermitian kernel. -/
theorem isHermitianKernel_diagEnd {f : Y → ℂ} (hf : ∀ y, starRingEnd ℂ (f y) = f y) :
    IsHermitianKernel (diagEnd f) := fun y y' ↦ by
  classical
  simp only [diagEnd_single, mul_one, Finsupp.single_apply]
  by_cases h : y = y'
  · subst h
    simp [hf y]
  · simp [h, Ne.symm h]

/-- A shift plus its inverse has a Hermitian kernel. -/
theorem isHermitianKernel_shiftEnd_add {σ τ : Y → Y} (hστ : ∀ y y', σ y = y' ↔ τ y' = y) :
    IsHermitianKernel (shiftEnd ℂ σ + shiftEnd ℂ τ) := fun y y' ↦ by
  classical
  simp only [LinearMap.add_apply, shiftEnd_single, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply, map_add]
  rw [add_comm]
  congr 1
  · by_cases h : τ y = y'
    · simp [h, (hστ y' y).mpr h]
    · simp [h, mt (hστ y' y).mp h]
  · by_cases h : σ y = y'
    · simp [h, (hστ y y').mp h]
    · simp [h, mt (hστ y y').mpr h]

/-- **The compression along `ι` of an operator with a Hermitian kernel is symmetric.** -/
theorem isSymmetric_compressAlong (ι : X → Y) {T : Module.End ℂ (Y →₀ ℂ)}
    (hT : IsHermitianKernel T) : (compressAlong ι s T).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, compressAlong_apply, RCLike.inner_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [hT (ι c') (ι c)]
  ring

/-- The bijection of `s` onto its image under a map injective on `s`. -/
noncomputable def imageEquiv [DecidableEq Y] {ι : X → Y} (hι : Set.InjOn ι s) :
    s ≃ s.image ι :=
  Equiv.ofBijective (fun c ↦ ⟨ι c, Finset.mem_image_of_mem ι c.property⟩)
    ⟨fun a b h ↦ Subtype.ext (hι a.property b.property (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨c, hc⟩, rfl⟩⟩

omit [DecidableEq X] in
@[simp]
theorem coe_imageEquiv_apply [DecidableEq Y] {ι : X → Y} (hι : Set.InjOn ι s) (c : s) :
    (imageEquiv hι c : Y) = ι c :=
  rfl

/-- **The compression along a map injective on `s` is the compression to the image**, written in
the basis `s`: the unitary `ℓ²(s) ≅ ℓ²(ι(s))` relabelling the basis intertwines
`LGT.Compression.compressAlong ι s T` with the compression of `T` to `ι(s)`. -/
theorem compressAlong_conj_eq_compress_image [DecidableEq Y] {ι : X → Y} (hι : Set.InjOn ι s)
    (T : Module.End ℂ (Y →₀ ℂ)) (x : EuclideanSpace ℂ s) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (imageEquiv hι) (compressAlong ι s T x) =
      compress (s.image ι) T (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (imageEquiv hι) x) := by
  ext j
  obtain ⟨c', rfl⟩ := (imageEquiv hι).surjective j
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.symm_apply_apply, compressAlong_apply, compress_apply, coe_imageEquiv_apply]
  exact Fintype.sum_equiv (imageEquiv hι) _ _ fun c ↦ by
    simp only [Equiv.symm_apply_apply, coe_imageEquiv_apply]

/-- **A bound on a diagonal operator compressed to `s`**: if `‖f c‖ ≤ η` on `s`, the compression
of the diagonal operator of `f` has norm at most `η`. -/
theorem norm_compress_diagEnd_le {f : X → ℂ} {η : ℝ} (hη : 0 ≤ η) (hf : ∀ c ∈ s, ‖f c‖ ≤ η)
    (x : EuclideanSpace ℂ s) : ‖compress s (diagEnd f) x‖ ≤ η * ‖x‖ := by
  have h2 : ‖compress s (diagEnd f) x‖ ^ 2 ≤ (η * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [compress_diagEnd_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hf c c.property) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

end Compression

namespace ZNLimit

open AbelianFlux Compression Perturbation Real Filter Topology

/-! ### The cosine to fourth order -/

/-- `cos x ≤ 1 - x² / 2 + x⁴ / 24` for every real `x`. -/
theorem cos_le_one_sub_sq_div_two_add (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  rw [← cos_abs]
  set y := |x| / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hx : |x| = 2 * y := by rw [hy]; ring
  have hx2 : x ^ 2 = (2 * y) ^ 2 := by rw [← hx, sq_abs]
  have hx4 : x ^ 4 = (2 * y) ^ 4 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]; ring
  rw [hx, hx2, hx4, cos_two_mul]
  have hs := sin_ge_sub_cube hy0
  have hsc := sin_sq_add_cos_sq y
  have key : y ^ 2 - y ^ 4 / 3 ≤ sin y ^ 2 := by
    rcases le_or_gt 0 (y - y ^ 3 / 6) with ht | ht
    · nlinarith [mul_le_mul hs hs ht (ht.trans hs), sq_nonneg (y ^ 3)]
    · have : 6 < y ^ 2 := by nlinarith
      nlinarith [sq_nonneg (sin y)]
  nlinarith

/-- **The cosine to fourth order**: `|cos x - (1 - x² / 2)| ≤ x⁴ / 24`. -/
theorem abs_cos_sub_one_sub_sq_div_two_le (x : ℝ) : |cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  rw [abs_le]
  constructor
  · nlinarith [one_sub_sq_div_two_le_cos (x := x), pow_two_nonneg (x ^ 2)]
  · linarith [cos_le_one_sub_sq_div_two_add x]

/-- **The electric term of one link**: with `λ = g² / δ²`,
`-λ cos(δ m) + λ = (g² / 2) m²` up to `g² δ² m⁴ / 24`. Source: arXiv:1503.02312,
lines 856–866 (`P = e^{iδE}` and the term `-(λ/2)(P + P†)`). -/
theorem abs_electric_link_le (g : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (m : ℝ) :
    |g ^ 2 / 2 * m ^ 2 - g ^ 2 / δ ^ 2 * (1 - cos (δ * m))| ≤ g ^ 2 * δ ^ 2 * m ^ 4 / 24 := by
  have h : g ^ 2 / 2 * m ^ 2 - g ^ 2 / δ ^ 2 * (1 - cos (δ * m)) =
      g ^ 2 / δ ^ 2 * (cos (δ * m) - (1 - (δ * m) ^ 2 / 2)) := by
    field_simp
    ring
  rw [h, abs_mul, abs_of_nonneg (by positivity)]
  calc g ^ 2 / δ ^ 2 * |cos (δ * m) - (1 - (δ * m) ^ 2 / 2)|
      ≤ g ^ 2 / δ ^ 2 * ((δ * m) ^ 4 / 24) :=
        mul_le_mul_of_nonneg_left (abs_cos_sub_one_sub_sq_div_two_le _) (by positivity)
    _ = g ^ 2 * δ ^ 2 * m ^ 4 / 24 := by
        field_simp

/-! ### Reduction of the flux modulo `N` -/

variable {E : Type*}

/-- Two integers at distance less than `N` are equal modulo `N` only if they are equal. -/
theorem intCast_eq_intCast_iff_of_abs_sub_lt {N : ℕ} {a b : ℤ} (h : |a - b| < N) :
    (a : ZMod N) = b ↔ a = b := by
  refine ⟨fun hab ↦ sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd ?_ h), fun h ↦ h ▸ rfl⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hab, sub_self]

variable (E) in
/-- **The reduction of integer fluxes modulo `N`**, link by link: the map from the flux basis of
the `U(1)` theory to that of the `ℤ_N` theory. -/
def reduce (N : ℕ) : (E → ℤ) →+ (E → ZMod N) :=
  (Int.castAddHom (ZMod N)).compLeft E

@[simp]
theorem reduce_apply (N : ℕ) (l : E → ℤ) (e : E) : reduce E N l e = (l e : ZMod N) :=
  rfl

/-- Two integer fluxes at distance less than `N` on every link have the same reduction only if
they are equal. -/
theorem reduce_eq_reduce_iff {N : ℕ} {l l' : E → ℤ} (h : ∀ e, |l e - l' e| < N) :
    reduce E N l = reduce E N l' ↔ l = l' := by
  refine ⟨fun hl ↦ funext fun e ↦ ?_, fun h ↦ h ▸ rfl⟩
  exact (intCast_eq_intCast_iff_of_abs_sub_lt (h e)).mp (congrFun hl e)

/-- **The reduction is injective on the window** when `2 M < N`. -/
theorem injOn_reduce {N M : ℕ} (hM : 2 * M < N) {s : Finset (E → ℤ)}
    (hs : ∀ l ∈ s, ∀ e, |l e| ≤ M) : Set.InjOn (reduce E N) s := fun l hl l' hl' h ↦ by
  refine (reduce_eq_reduce_iff fun e ↦ ?_).mp h
  have hM' : (2 * M : ℤ) < N := by exact_mod_cast hM
  have := hs l hl e
  have := hs l' hl' e
  calc |l e - l' e| ≤ |l e| + |l' e| := abs_sub _ _
    _ < N := by linarith

/-- **A shift by `u` read modulo `N` agrees with the shift by `u` on the window**, as long as both
fluxes stay in the window: for `|c_e|, |c'_e| ≤ M`, `|u_e| ≤ K` and `2 M + K < N`,
`c + u ≡ c' (mod N)` exactly when `c + u = c'`. -/
theorem reduce_add_eq_iff {N M K : ℕ} (hN : 2 * M + K < N) {u c c' : E → ℤ}
    (hu : ∀ e, |u e| ≤ K) (hc : ∀ e, |c e| ≤ M) (hc' : ∀ e, |c' e| ≤ M) :
    reduce E N c + reduce E N u = reduce E N c' ↔ c + u = c' := by
  rw [← map_add]
  refine reduce_eq_reduce_iff fun e ↦ ?_
  have hN' : (2 * M + K : ℤ) < N := by exact_mod_cast hN
  have h1 := hu e
  have h2 := hc e
  have h3 := hc' e
  calc |(c + u) e - c' e| ≤ |c e| + |u e| + |c' e| := by
        rw [Pi.add_apply]
        exact (abs_sub _ _).trans (by linarith [abs_add_le (c e) (u e)])
    _ < N := by linarith

/-! ### The flux window -/

variable [Fintype E] [DecidableEq E]

variable (E) in
/-- **The flux window** `W_M`: the integer fluxes with `|l_e| ≤ M` on every link. -/
def window (M : ℕ) : Finset (E → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(M : ℤ)) M

theorem mem_window {M : ℕ} {l : E → ℤ} : l ∈ window E M ↔ ∀ e, |l e| ≤ M := by
  simp only [window, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-! ### The gauge groups and the clock operators -/

/-- **The gauge group of the `ℤ_N` theory**: the `N`-th roots of unity, `ℤ_N` as the subgroup
`μ_N` of `U(1)`, with the character `μ_N → ℂˣ` given by the inclusion. -/
def zmodChar (N : ℕ) : rootsOfUnity N ℂ →* ℂˣ :=
  (rootsOfUnity N ℂ).subtype

theorem zmodChar_pow (N : ℕ) : zmodChar N ^ N = 1 := by
  refine MonoidHom.ext fun ζ ↦ ?_
  rw [MonoidHom.pow_apply, MonoidHom.one_apply]
  exact (mem_rootsOfUnity N _).mp ζ.property

/-- The generator `ω = e^{2πi/N}` of the `N`-th roots of unity. -/
noncomputable def rootGen (N : ℕ) [NeZero N] : rootsOfUnity N ℂ :=
  ⟨Units.mk0 (Complex.exp (2 * π * Complex.I / N)) (Complex.exp_ne_zero _), by
    rw [mem_rootsOfUnity]
    ext
    simpa using (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one⟩

/-- The phase `e^{iδa}`, `δ = 2π / N`, of the clock operator on the flux `a` modulo `N`. Source:
arXiv:1503.02312, line 838 (`P |m⟩ = e^{imδ} |m⟩`). -/
noncomputable def clockPhase (N : ℕ) (a : ZMod N) : ℂ :=
  Complex.exp ((2 * π / N * a.val : ℝ) * Complex.I)

/-- `e^{iδa} + e^{-iδa} = 2 cos(δa)`. -/
theorem clockPhase_add_conj (N : ℕ) (a : ZMod N) :
    clockPhase N a + starRingEnd ℂ (clockPhase N a) = ((2 * cos (2 * π / N * a.val) : ℝ) : ℂ) := by
  rw [Complex.add_conj, clockPhase, Complex.exp_ofReal_mul_I_re]

/-- The phase depends on the flux modulo `N` only: `cos(δ val(m mod N)) = cos(δ m)`. -/
theorem cos_val_intCast {N : ℕ} [NeZero N] (m : ℤ) :
    cos (2 * π / N * ((m : ZMod N).val : ℝ)) = cos (2 * π / N * m) := by
  have h3 : (((m : ZMod N).val : ℤ) : ℝ) = ((m - N * (m / N) : ℤ) : ℝ) := by
    rw [ZMod.val_intCast, Int.emod_def]
  push_cast at h3
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [h3, show 2 * π / N * (m - N * ((m / N : ℤ) : ℝ)) =
    2 * π / N * m - ((m / N : ℤ) : ℝ) * (2 * π) by field_simp]
  exact cos_sub_int_mul_two_pi _ _

/-- The character of the flux `a` modulo `N` at a root of unity `ζ` is `ζ ^ val a`. -/
theorem fluxChar_zmodPairing (N : ℕ) [NeZero N] (ζ : rootsOfUnity N ℂ) (a : ZMod N) :
    fluxChar (zmodPairing N (zmodChar N) (zmodChar_pow N)) ζ a = ((ζ : ℂˣ) : ℂ) ^ a.val := by
  simp [fluxChar, ZNClock.zmodPairing_ofAdd, MonoidHom.pow_apply, zmodChar]

/-- **The clock operators of `LGT.ZNClock` for `ω = e^{2πi/N}`**: on the `ℤ_N` link with the
gauge group `μ_N`, `P + P⁻¹` is the diagonal operator of `e^{iδm} + e^{-iδm}`, `P` the right
translation by `ω`. Source: arXiv:1503.02312, line 838. -/
theorem clock_add_clockInv (N : ℕ) [NeZero N] :
    ZNClock.clock N (zmodChar N) (zmodChar_pow N) (rootGen N) +
        ZNClock.clockInv N (zmodChar N) (zmodChar_pow N) (rootGen N) =
      fluxOperator fun a ↦ clockPhase N a + starRingEnd ℂ (clockPhase N a) := by
  have hω : (((rootGen N : rootsOfUnity N ℂ) : ℂˣ) : ℂ) = Complex.exp (2 * π * Complex.I / N) :=
    rfl
  refine Finsupp.lhom_ext fun a c ↦ ?_
  simp only [ZNClock.clock, ZNClock.clockInv, LinearMap.add_apply, fluxOperator, diagEnd_single,
    ← Finsupp.single_add, ← add_mul, fluxChar_zmodPairing, InvMemClass.coe_inv,
    Units.val_inv_eq_inv_val, hω, ← Complex.exp_neg, ← Complex.exp_natCast_mul, clockPhase,
    ← Complex.exp_conj]
  congr 3
  · push_cast
    ring_nf
  · rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf

/-! ### The two Hamiltonians -/

variable {V : Type*} [Fintype V] [DecidableEq V] (Λ : Lattice V E) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x)

/-- **The `ℤ_N` Hamiltonian** of Horn: the Kogut–Susskind Hamiltonian `LGT.PureFlux.hamiltonian`
of the library for the pure `ℤ_N` theory in the flux basis `(E → ℤ_N) →₀ ℂ`, with gauge group
`μ_N`, the electric energy `-(λ/2)(e^{iδm} + e^{-iδm})` of the flux `m` on every link (the term
`-(λ/2)(P_e + P_e†)`, `LGT.ZNLimit.linkEmb_electric_eq_clock`), and the plaquette term
`-(β/2)` for both orientations of every plaquette loop `plaq p` (the term
`-(β/2)(Q_p + Q_p†)`). The source has `β = 1`; `LGT.ZNLimit.hamiltonianZN_eq` writes it on the
flux basis. Source: arXiv:1503.02312, lines 864–866. -/
noncomputable abbrev hamiltonianZN (N : ℕ) (lam β : ℝ) : Module.End ℂ ((E → ZMod N) →₀ ℂ) :=
  PureFlux.hamiltonian (zmodPairing N (zmodChar N) (zmodChar_pow N)) 1
    (zmodPairing_one N (zmodChar N) (zmodChar_pow N)) Λ (PureFlux.withReverse Λ plaq)
    (Sum.elim (fun _ ↦ ((-(β / 2) : ℝ) : ℂ)) fun _ ↦ ((-(β / 2) : ℝ) : ℂ))
    fun _ a ↦ ((-(lam / 2) : ℝ) : ℂ) * (clockPhase N a + starRingEnd ℂ (clockPhase N a))

omit [Fintype V] [Fintype E] in
/-- **The electric term of the `ℤ_N` Hamiltonian is `-(λ/2)(P_e + P_e†)`**, with `P_e` the clock
operator `LGT.ZNClock.clock` of the link `e` for `ω = e^{2πi/N}` and `P_e† = P_e⁻¹` its inverse.
Source: arXiv:1503.02312, lines 838 and 864. -/
theorem linkEmb_electric_eq_clock [Finite V] [Finite E] (N : ℕ) [NeZero N] (lam : ℝ) (e : E) :
    (PureFlux.system (zmodPairing N (zmodChar N) (zmodChar_pow N)) 1
        (zmodPairing_one N (zmodChar N) (zmodChar_pow N)) Λ).linkEmb e
        (fluxOperator fun a ↦
          ((-(lam / 2) : ℝ) : ℂ) * (clockPhase N a + starRingEnd ℂ (clockPhase N a))) =
      ((-(lam / 2) : ℝ) : ℂ) • (PureFlux.system (zmodPairing N (zmodChar N) (zmodChar_pow N)) 1
        (zmodPairing_one N (zmodChar N) (zmodChar_pow N)) Λ).linkEmb e
          (ZNClock.clock N (zmodChar N) (zmodChar_pow N) (rootGen N) +
            ZNClock.clockInv N (zmodChar N) (zmodChar_pow N) (rootGen N)) := by
  rw [clock_add_clockInv, ← map_smul]
  exact congrArg _ (diagEnd_const_mul _ _)

/-- **The `ℤ_N` Hamiltonian on the flux basis**: the diagonal electric energy
`-λ Σ_e cos(δ l_e)` and, for every plaquette, `-(β/2)` times the shifts of the fluxes by plus and
minus the flow of its loop modulo `N`. -/
theorem hamiltonianZN_eq (N : ℕ) (lam β : ℝ) :
    hamiltonianZN Λ plaq N lam β =
      diagEnd (fun l ↦ ((-lam * ∑ e, cos (2 * π / N * (l e).val) : ℝ) : ℂ)) +
        ∑ p, ((-(β / 2) : ℝ) : ℂ) •
          (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow)) := by
  rw [hamiltonianZN, PureFlux.hamiltonian_withReverse]
  have h : ∀ p, (fun e ↦ (plaq p).2.flow e • (1 : ZMod N)) = reduce E N (plaq p).2.flow :=
    fun p ↦ funext fun e ↦ by simp
  simp only [h, clockPhase_add_conj]
  congr 2
  funext l
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- **The Kogut–Susskind Hamiltonian of compact QED**: the Kogut–Susskind Hamiltonian
`LGT.PureFlux.hamiltonian` of the library for the pure `U(1)` theory in the flux basis
`(E → ℤ) →₀ ℂ`, with gauge group the circle, the electric energy `(g²/2) m²` of the flux `m` on
every link and the plaquette term `-1/(2g²)` for both orientations of every plaquette loop
`plaq p`: `H_KS = (g²/2) Σ_e L_e² - (1/g²) Σ_p cos(θ_p)` with `cos(θ_p) = (U_p + U_p†) / 2`. For
the plaquettes of the square lattice `U_p = U₁ U₂ U₃† U₄†`
(`LGT.PenaltyPlaquette.raise_flow_rectanglePlaquette`). `LGT.ZNLimit.hamiltonianKS_eq` writes it
on the flux basis. Source: arXiv:1503.02312, `eq:abKS` (line 726). -/
noncomputable abbrev hamiltonianKS (g : ℝ) : Module.End ℂ ((E → ℤ) →₀ ℂ) :=
  PureFlux.hamiltonian (integerPairing Circle.toUnits) 1 (integerPairing_one Circle.toUnits) Λ
    (PureFlux.withReverse Λ plaq)
    (Sum.elim (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ))
    fun _ m ↦ ((g ^ 2 / 2 : ℝ) : ℂ) * (m : ℂ) ^ 2

/-- **The Kogut–Susskind Hamiltonian on the flux basis**: `(g²/2)` times the diagonal operator
of `Σ_e l_e²` and, for every plaquette, `-1/(2g²)` times the shifts of the fluxes by plus and
minus the flow of its loop. -/
theorem hamiltonianKS_eq (g : ℝ) :
    hamiltonianKS Λ plaq g =
      ((g ^ 2 / 2 : ℝ) : ℂ) • diagEnd (fun l ↦ ∑ e, ((l e : ℤ) : ℂ) ^ 2) +
        ∑ p, ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) • (raise (plaq p).2.flow + lower (plaq p).2.flow) := by
  rw [hamiltonianKS, PureFlux.hamiltonian_withReverse, ← diagEnd_const_mul]
  simp only [smul_eq_mul, mul_one, Finset.mul_sum]

/-- **The scaling `λ = g² / δ²`**, `δ = 2π / N`, of the electric coupling of the `ℤ_N` theory
that the source leaves unstated: with it, `-λ cos(δ m) + λ = (g²/2) m² + O(δ² m⁴)`. -/
noncomputable def coupling (N : ℕ) (g : ℝ) : ℝ :=
  g ^ 2 / (2 * π / N) ^ 2

/-- **The scaling of the source**: the `ℤ_N` Hamiltonian with plaquette coupling `1` is `g²`
times the one with couplings `λ / g²` and `1 / g²`. So the identification below, with
`λ = g² / δ²` and `β = 1 / g²`, is the source's Hamiltonian with `λ = g⁴ / δ²`, in units of
`g²`. -/
theorem smul_hamiltonianZN (N : ℕ) (a lam β : ℝ) :
    (a : ℂ) • hamiltonianZN Λ plaq N lam β = hamiltonianZN Λ plaq N (a * lam) (a * β) := by
  rw [hamiltonianZN_eq, hamiltonianZN_eq, smul_add, ← diagEnd_const_mul, Finset.smul_sum]
  congr 1
  · congr 1
    funext l
    push_cast
    ring
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_smul]
    congr 1
    push_cast
    ring

/-- **The source's normalization**: the Hamiltonian of the source, with plaquette coupling `1`
and `λ = g⁴ / δ²`, is `g²` times the Hamiltonian compared with `H_KS` below, with `λ = g² / δ²`
and plaquette coupling `1 / g²`. Source: arXiv:1503.02312, lines 864–866. -/
theorem hamiltonianZN_one_eq_smul (N : ℕ) {g : ℝ} (hg : g ≠ 0) :
    hamiltonianZN Λ plaq N (g ^ 2 * coupling N g) 1 =
      ((g ^ 2 : ℝ) : ℂ) • hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ := by
  rw [smul_hamiltonianZN, mul_inv_cancel₀ (pow_ne_zero 2 hg)]

/-! ### Matrix elements -/

/-- **The `ℤ_N` Hamiltonian plus the constant `λ |E|` has a Hermitian kernel**, for every `N`. -/
theorem isHermitianKernel_hamiltonianZN (N : ℕ) (lam β c : ℝ) :
    IsHermitianKernel (hamiltonianZN Λ plaq N lam β + (c : ℂ) • 1) := by
  rw [hamiltonianZN_eq]
  refine (((isHermitianKernel_diagEnd fun _ ↦ Complex.conj_ofReal _).add
    (IsHermitianKernel.sum _ fun p _ ↦ ?_)).add ?_)
  · exact (isHermitianKernel_shiftEnd_add (σ := (· + reduce E N (plaq p).2.flow))
      (τ := (· - reduce E N (plaq p).2.flow)) fun y y' ↦ by
        rw [sub_eq_iff_eq_add]; exact eq_comm).smul _
  · rw [← diagEnd_one]
    exact (isHermitianKernel_diagEnd fun _ ↦ by simp).smul _

/-- **The Kogut–Susskind Hamiltonian has a Hermitian kernel.** -/
theorem isHermitianKernel_hamiltonianKS (g : ℝ) :
    IsHermitianKernel (hamiltonianKS Λ plaq g) := by
  rw [hamiltonianKS_eq]
  refine ((isHermitianKernel_diagEnd fun _ ↦ by simp).smul _).add
    (IsHermitianKernel.sum _ fun p _ ↦ ?_)
  exact (isHermitianKernel_shiftEnd_add (σ := (· + (plaq p).2.flow))
    (τ := (· - (plaq p).2.flow)) fun y y' ↦ by rw [sub_eq_iff_eq_add]; exact eq_comm).smul _

/-- The compression of the Kogut–Susskind Hamiltonian to a set of fluxes is symmetric. -/
theorem isSymmetric_compress_hamiltonianKS (g : ℝ) (s : Finset (E → ℤ)) :
    (compress s (hamiltonianKS Λ plaq g)).IsSymmetric :=
  isSymmetric_compressAlong id (isHermitianKernel_hamiltonianKS Λ plaq g)

/-! ### The identification on the window -/

/-- **The electric error** of a flux configuration: `Σ_e ((g²/2) l_e² - λ (1 - cos(δ l_e)))`, the
difference of the electric energies of the two theories, up to the constant `λ |E|`. -/
noncomputable def electricError (N : ℕ) (g lam : ℝ) (l : E → ℤ) : ℝ :=
  ∑ e, (g ^ 2 / 2 * ((l e : ℤ) : ℝ) ^ 2 - lam * (1 - cos (2 * π / N * l e)))

omit [DecidableEq E] in
/-- **The electric term of the `ℤ_N` theory plus `λ |E|`** is the diagonal operator
`λ Σ_e (1 - cos(δ E_e))`. -/
theorem electricZN_add_smul_one (N : ℕ) (lam : ℝ) :
    diagEnd (fun l : E → ZMod N ↦ ((-lam * ∑ e, cos (2 * π / N * (l e).val) : ℝ) : ℂ)) +
        ((lam * Fintype.card E : ℝ) : ℂ) • (1 : Module.End ℂ ((E → ZMod N) →₀ ℂ)) =
      diagEnd fun l ↦ ((lam * ∑ e, (1 - cos (2 * π / N * (l e).val)) : ℝ) : ℂ) := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, diagEnd_single, one_apply_eq_self,
    Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add, ← add_mul]
  congr 2
  rw [← Complex.ofReal_add, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring_nf

/-- **The Kogut–Susskind Hamiltonian minus the electric error** is, on the integer fluxes, the
operator with the matrix elements of the `ℤ_N` Hamiltonian plus `λ |E|`: the plaquette terms are
the same shifts, read on the integers, and the electric terms agree up to `electricError`. -/
theorem hamiltonianKS_sub_diagEnd (N : ℕ) [NeZero N] (g lam : ℝ) :
    hamiltonianKS Λ plaq g - diagEnd (fun l ↦ (electricError N g lam l : ℂ)) =
      diagEnd ((fun l ↦ ((lam * ∑ e, (1 - cos (2 * π / N * (l e).val)) : ℝ) : ℂ)) ∘
          reduce E N) +
        ∑ p, ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) • (raise (plaq p).2.flow + lower (plaq p).2.flow) := by
  rw [hamiltonianKS_eq, add_sub_right_comm]
  congr 1
  refine Finsupp.lhom_ext fun l a ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, diagEnd_single, Finsupp.smul_single,
    smul_eq_mul, ← Finsupp.single_sub, Function.comp_apply, reduce_apply, cos_val_intCast]
  congr 1
  simp only [electricError]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

omit [DecidableEq E] in
/-- **A shift on a flux window**: let `s` be a set of integer fluxes with `|l_e| ≤ M` on every
link, let `|u_e| ≤ K` and `2 M + K < N`. The shift by `u` modulo `N`, compressed to the `ℤ_N`
fluxes `l mod N`, `l ∈ s`, in the basis `s`, is the compression of the integer shift by `u` to
`s`: the shift of a flux of `s` modulo `N` lands on a flux of `s` modulo `N` exactly when the
integer shift lands on it. This holds for every integer flow `u`, the flow of a plaquette loop or
not. -/
theorem compressAlong_raise {N M K : ℕ} (hN : 2 * M + K < N) {u : E → ℤ}
    (hu : ∀ e, |u e| ≤ K) {s : Finset (E → ℤ)} (hs : ∀ l ∈ s, ∀ e, |l e| ≤ M) :
    compressAlong (reduce E N) s (raise (reduce E N u)) = compress s (raise u) :=
  compressAlong_shiftEnd fun c hc c' hc' ↦ reduce_add_eq_iff hN hu (hs c hc) (hs c' hc')

omit [DecidableEq E] in
/-- **The opposite shift on a flux window**, as in `LGT.ZNLimit.compressAlong_raise`. -/
theorem compressAlong_lower {N M K : ℕ} (hN : 2 * M + K < N) {u : E → ℤ}
    (hu : ∀ e, |u e| ≤ K) {s : Finset (E → ℤ)} (hs : ∀ l ∈ s, ∀ e, |l e| ≤ M) :
    compressAlong (reduce E N) s (lower (reduce E N u)) = compress s (lower u) :=
  compressAlong_shiftEnd fun c hc c' hc' ↦ by
    have h := reduce_add_eq_iff hN (u := -u)
      (fun e ↦ by rw [Pi.neg_apply, abs_neg]; exact hu e) (hs c hc) (hs c' hc')
    rwa [map_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

/-- **The two Hamiltonians on a flux window**: let `s` be a set of integer fluxes with `|l_e| ≤ M`
on every link, let the flows of the plaquette loops satisfy `|w_{p,e}| ≤ K`, and let
`2 M + K < N`. The compression of `H_N + λ |E|` (plaquette coupling `β = 1 / g²`) to the `ℤ_N`
fluxes `l mod N`, `l ∈ s`, written in the basis `s`, is the compression of `H_KS` to `s` minus the
electric error: the plaquette terms agree exactly (`LGT.ZNLimit.compressAlong_raise`,
`LGT.ZNLimit.compressAlong_lower`). -/
theorem compressAlong_hamiltonianZN {N M K : ℕ} (hN : 2 * M + K < N)
    (hw : ∀ p e, |(plaq p).2.flow e| ≤ K) (g lam : ℝ) {s : Finset (E → ℤ)}
    (hs : ∀ l ∈ s, ∀ e, |l e| ≤ M) :
    compressAlong (reduce E N) s
        (hamiltonianZN Λ plaq N lam (g ^ 2)⁻¹ + ((lam * Fintype.card E : ℝ) : ℂ) • 1) =
      compress s (hamiltonianKS Λ plaq g) -
        compress s (diagEnd fun l ↦ (electricError N g lam l : ℂ)) := by
  have : NeZero N := ⟨by omega⟩
  have hinj := injOn_reduce (by omega : 2 * M < N) hs
  rw [compress_eq_compressAlong, compress_eq_compressAlong, ← map_sub,
    hamiltonianKS_sub_diagEnd, hamiltonianZN_eq, add_right_comm, electricZN_add_smul_one]
  simp only [map_add, map_sum, map_smul, compressAlong_diagEnd hinj,
    compressAlong_raise hN (hw _) hs, compressAlong_lower hN (hw _) hs]
  rfl

omit [DecidableEq E] in
/-- **The electric error on the window**: with `λ = g² / δ²`, `δ = 2π / N`, a flux with
`|l_e| ≤ M` on every link has `|electricError| ≤ |E| g² δ² M⁴ / 24`. -/
theorem abs_electricError_le {N M : ℕ} (hN : N ≠ 0) (g : ℝ) {l : E → ℤ}
    (hl : ∀ e, |l e| ≤ M) :
    |electricError N g (coupling N g) l| ≤
      Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24 := by
  have hδ : 2 * π / N ≠ 0 := div_ne_zero (by positivity) (Nat.cast_ne_zero.mpr hN)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ e, |g ^ 2 / 2 * ((l e : ℤ) : ℝ) ^ 2 -
          coupling N g * (1 - cos (2 * π / N * l e))|
      ≤ ∑ _e : E, g ^ 2 * (2 * π / N) ^ 2 * (M : ℝ) ^ 4 / 24 := by
        refine Finset.sum_le_sum fun e _ ↦ (abs_electric_link_le g hδ (l e)).trans ?_
        have h1 : |((l e : ℤ) : ℝ)| ≤ M := by exact_mod_cast hl e
        have h2 : ((l e : ℤ) : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := by
          rw [← Even.pow_abs ⟨2, rfl⟩]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 4
        gcongr
    _ = Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-! ### The spectra -/

/-- **The large-`N` limit of the `ℤ_N` theory on a flux window**: let `s` be a set of integer
fluxes with `|l_e| ≤ M` on every link (the window `W_M`, or its gauge-invariant part
`LGT.ZNLimit.gaugeWindow`), let the plaquette flows satisfy `|w_{p,e}| ≤ K` and `2 M + K < N`.
With `λ = g² / δ²`, `δ = 2π / N`, and the plaquette coupling `1 / g²`, sort the eigenvalues of the
compression of `H_N + λ |E|` to the `ℤ_N` fluxes `s mod N` and of the compression of `H_KS` to
`s` decreasingly: the `i`-th ones differ by at most `|E| g² (2π)² M⁴ / (24 N²)`. Source:
arXiv:1503.02312, lines 856–866 (`H_N` "tends to" `eq:abKS` as `N → ∞`) and line 726. -/
theorem abs_eigenvalues_compressAlong_sub_le {N M K : ℕ} (hN : 2 * M + K < N)
    (hw : ∀ p e, |(plaq p).2.flow e| ≤ K) (g : ℝ) {s : Finset (E → ℤ)}
    (hs : ∀ l ∈ s, ∀ e, |l e| ≤ M) {n : ℕ} (hn : Module.finrank ℂ (EuclideanSpace ℂ s) = n)
    (i : Fin n) :
    |(isSymmetric_compressAlong (s := s) (reduce E N) (isHermitianKernel_hamiltonianZN Λ plaq N
          (coupling N g) (g ^ 2)⁻¹ (coupling N g * Fintype.card E))).eigenvalues hn i -
        (isSymmetric_compress_hamiltonianKS Λ plaq g s).eigenvalues hn i| ≤
      Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24 := by
  refine Perturbation.abs_eigenvalues_sub_le _ _ hn (fun x ↦ ?_) i
  rw [compressAlong_hamiltonianZN Λ plaq hN hw g _ hs, sub_sub_cancel]
  refine norm_compress_diagEnd_le (by positivity) (fun l hl ↦ ?_) x
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_electricError_le (by omega) g (hs l hl)

/-- **The spectra converge as `N → ∞`**, for a fixed flux window: the `i`-th eigenvalue of the
compression of `H_N + λ |E|` to the `ℤ_N` fluxes `s mod N` tends to the `i`-th eigenvalue of the
compression of `H_KS` to `s`. Source: arXiv:1503.02312, lines 856–866. -/
theorem tendsto_eigenvalues_compressAlong {M K : ℕ} (hw : ∀ p e, |(plaq p).2.flow e| ≤ K)
    (g : ℝ) {s : Finset (E → ℤ)} (hs : ∀ l ∈ s, ∀ e, |l e| ≤ M) {n : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ s) = n) (i : Fin n) :
    Tendsto (fun N : ℕ ↦ (isSymmetric_compressAlong (s := s) (reduce E N)
        (isHermitianKernel_hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹
          (coupling N g * Fintype.card E))).eigenvalues hn i) atTop
      (𝓝 ((isSymmetric_compress_hamiltonianKS Λ plaq g s).eigenvalues hn i)) := by
  have h0 : Tendsto (fun N : ℕ ↦ Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24) atTop
      (𝓝 0) := by
    have := ((((tendsto_const_div_atTop_nhds_zero_nat (2 * π)).pow 2).const_mul
      (Fintype.card E * g ^ 2)).mul_const ((M : ℝ) ^ 4)).div_const 24
    convert this using 2
    simp
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h0)
  filter_upwards [eventually_gt_atTop (2 * M + K)] with N hN
  rw [Real.dist_eq]
  exact abs_eigenvalues_compressAlong_sub_le Λ plaq hN hw g hs hn i

/-! ### The Gauss laws on the window -/

section Gauss

omit [DecidableEq E] [Fintype V] in
/-- **The divergence commutes with the reduction modulo `N`**: the `ℤ_N` Gauss law of a reduced
flux is the integer Gauss law read modulo `N`. -/
theorem divergence_reduce (N : ℕ) (l : E → ℤ) (v : V) :
    Λ.divergence (reduce E N l) v = ((Λ.divergence l v : ℤ) : ZMod N) := by
  simp only [Lattice.divergence, reduce_apply, Int.cast_sub, Int.cast_sum,
    apply_ite (Int.cast : ℤ → ZMod N), Int.cast_zero]

omit [DecidableEq E] [Fintype V] in
/-- A flux with `|l_e| ≤ M` on every link has divergence at most `2 |E| M` in absolute value. -/
theorem abs_divergence_le {M : ℕ} {l : E → ℤ} (hl : ∀ e, |l e| ≤ M) (v : V) :
    |Λ.divergence l v| ≤ 2 * Fintype.card E * M := by
  have h : ∀ (Q : E → Prop) [DecidablePred Q],
      |∑ e, if Q e then l e else 0| ≤ Fintype.card E * M := by
    intro Q _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e, |if Q e then l e else 0| ≤ ∑ _e : E, (M : ℤ) :=
          Finset.sum_le_sum fun e _ ↦ by split_ifs <;> simp [hl e]
      _ = Fintype.card E * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold Lattice.divergence
  have h1 := h fun e ↦ Λ.src e = v
  have h2 := h fun e ↦ Λ.dst e = v
  exact (abs_sub _ _).trans (by linarith)

omit [DecidableEq E] [Fintype V] in
/-- **The `ℤ_N` Gauss law of a reduced flux is the `U(1)` Gauss law** at a vertex `v`, for a flux
with `|l_e| ≤ M` on every link and `2 |E| M + |q_v| < N`: then `div l ≡ q_v (mod N)` forces
`div l = q_v`. -/
theorem divergence_eq_of_reduce {N M : ℕ} {l : E → ℤ} (hl : ∀ e, |l e| ≤ M) {v : V} {q : ℤ}
    (hq : (2 * Fintype.card E * M : ℤ) + |q| < N)
    (h : Λ.divergence (reduce E N l) v = (q : ZMod N)) : Λ.divergence l v = q := by
  rw [divergence_reduce] at h
  refine (intCast_eq_intCast_iff_of_abs_sub_lt ?_).mp h
  have h1 := abs_divergence_le Λ hl v
  linarith [abs_sub (Λ.divergence l v) q]

/-- **The gauge-invariant flux window**: the integer fluxes with `|l_e| ≤ M` on every link that
satisfy the Gauss law `div l = q` of compact QED with static charges `q`, the basis states of the
gauge-invariant subspace within the window. Source: arXiv:1503.02312, lines 749–758. -/
def gaugeWindow (q : V → ℤ) (M : ℕ) : Finset (E → ℤ) :=
  (window E M).filter fun l ↦ ∀ v, Λ.divergence l v = q v

theorem mem_gaugeWindow {q : V → ℤ} {M : ℕ} {l : E → ℤ} :
    l ∈ gaugeWindow Λ q M ↔ (∀ e, |l e| ≤ M) ∧ ∀ v, Λ.divergence l v = q v := by
  rw [gaugeWindow, Finset.mem_filter, mem_window]

/-- **The Gauss laws agree on the window**: if `2 |E| M + |q_v| < N` at every vertex, the
reductions modulo `N` of the gauge-invariant window of compact QED are the reductions of the
window that satisfy the `ℤ_N` Gauss law `div l ≡ q (mod N)`, the Gauss law
`G_n |φ⟩ = e^{-iδ q_n} |φ⟩` of `G_n = Π_{l+} P†_{l+} Π_{l-} P_{l-}` on flux basis states. Source:
arXiv:1503.02312, lines 749–758 and 869–884. -/
theorem image_reduce_gaugeWindow {N M : ℕ} (q : V → ℤ)
    (hq : ∀ v, (2 * Fintype.card E * M : ℤ) + |q v| < N) :
    (gaugeWindow Λ q M).image (reduce E N) =
      ((window E M).image (reduce E N)).filter
        fun l ↦ ∀ v, Λ.divergence l v = (q v : ZMod N) := by
  ext l
  simp only [Finset.mem_image, Finset.mem_filter, gaugeWindow]
  constructor
  · rintro ⟨c, ⟨hc, hdiv⟩, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, fun v ↦ by rw [divergence_reduce, hdiv]⟩
  · rintro ⟨⟨c, hc, rfl⟩, hdiv⟩
    exact ⟨c, ⟨hc, fun v ↦ divergence_eq_of_reduce Λ (mem_window.mp hc) (hq v) (hdiv v)⟩, rfl⟩

/-- **The large-`N` limit on the gauge-invariant window**: the compressions of `H_N + λ |E|`
(`λ = g² / δ²`, plaquette coupling `1 / g²`) and of `H_KS` to the gauge-invariant window have
the same sorted eigenvalues up to `|E| g² (2π)² M⁴ / (24 N²)`. By
`LGT.ZNLimit.image_reduce_gaugeWindow`, for `2 |E| M + |q_v| < N` the first is the compression of
`H_N + λ |E|` to the `ℤ_N` flux states of the window satisfying the `ℤ_N` Gauss law. Source:
arXiv:1503.02312, lines 856–884 and line 726. -/
theorem abs_eigenvalues_gaugeWindow_sub_le {N M K : ℕ} (hN : 2 * M + K < N)
    (hw : ∀ p e, |(plaq p).2.flow e| ≤ K) (g : ℝ) (q : V → ℤ) {n : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (gaugeWindow Λ q M)) = n) (i : Fin n) :
    |(isSymmetric_compressAlong (s := gaugeWindow Λ q M) (reduce E N)
          (isHermitianKernel_hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹
            (coupling N g * Fintype.card E))).eigenvalues hn i -
        (isSymmetric_compress_hamiltonianKS Λ plaq g (gaugeWindow Λ q M)).eigenvalues hn i| ≤
      Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24 :=
  abs_eigenvalues_compressAlong_sub_le Λ plaq hN hw g
    (fun _ hl ↦ ((mem_gaugeWindow Λ).mp hl).1) hn i

end Gauss

end ZNLimit

end LGT
