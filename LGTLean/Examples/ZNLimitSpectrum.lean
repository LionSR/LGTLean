/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ZNLimitConfinement

/-!
# The `ℤ_N` gauge theory as `N → ∞`: convergence of the low spectrum on the whole flux space

The review of Zohar, Cirac and Reznik states that the `ℤ_N` Hamiltonian
`H_N = -(λ/2) Σ_e (P_e + P_e†) - (1/2) Σ_p (Q₁ Q₂ Q₃† Q₄† + h.c.)` "tend[s] to the Abelian
Kogut–Susskind Hamiltonian `eq:abKS`" as `N → ∞`. `LGTLean.Examples.ZNLimit` fixes the scaling
`λ = g² / δ²`, `δ = 2π / N`, with plaquette coupling `1 / g²`, and compares `H_N + λ |E|` with
`H_KS` on a fixed flux window; `LGTLean.Examples.ZNLimitConfinement` confines the low-energy
states of the untruncated `ℤ_N` theory to a window, uniformly in `N`. This file combines the two
into the convergence of the low spectrum on the whole flux space.

*The low spectrum of `H_KS`.* `H_KS` acts on the finitely supported wave functions of the
integer fluxes and is unbounded. Its low spectrum is described variationally: the `k`-th
min–max value (`LGT.Compression.minMaxValue`, counting from the ground energy `k = 0`) is the
infimum over `(k + 1)`-dimensional spaces of finitely supported wave functions of the largest
Rayleigh quotient `Re ⟨x, H x⟩ / ‖x‖²` on the space. On a finite basis it is the `k`-th smallest
eigenvalue (`LGT.Compression.minMaxValue_eq_eigenvalues`, Courant–Fischer), so for the `ℤ_N`
theory it is the `k`-th eigenvalue of `H_N + λ |E|` on `ℓ²(E → ℤ_N)`.

*The theorem.* For every `k`, the `k`-th eigenvalue of `H_N + λ |E|` on the whole flux space
tends to the `k`-th min–max value of `H_KS` as `N → ∞`
(`LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN`,
`LGT.ZNLimit.eventually_abs_eigenvalues_sub_minMaxValue_lt`). The proof compares Rayleigh
bounds in both directions (`LGT.Compression.tendsto_sInf_of_approx`).

* *Upper bound.* A trial space of `H_KS` lies in a window `|l_e| ≤ M`; reduction modulo `N`
  carries it isometrically into `ℓ²(E → ℤ_N)` for `2 M + K < N`, and changes its energies by at
  most the electric error `|E| g² (2π/N)² M⁴ / 24`
  (`LGT.ZNLimit.exists_mem_minMaxBounds_hamiltonianZN`).
* *Lower bound.* A trial space of `H_N + λ |E|` with energies at most `e ≤ c` lies within
  `τ = √((c + |P| / g²) / ((2 g² / π²) (M + 1)²))` of the window `|m_e| ≤ M` of centred
  representatives. Its projection onto the window keeps its dimension once `τ ≤ 1/2`, its
  energies grow by at most `8 (|e| + |P| / g²) τ` (the electric term, nonnegative and diagonal,
  only decreases under the projection, and the plaquette term is bounded), and lifted to the
  integer fluxes it is a trial space of `H_KS` up to the electric error
  (`LGT.ZNLimit.re_inner_zmodWindowProj_le`, `LGT.ZNLimit.mem_minMaxBounds_hamiltonianKS`).
  Choosing first `M` large, then `N`, both errors are small.

The variational comparison needs no bound on the difference of the two electric terms off the
window, where it is unbounded: off the window only the confinement of the `ℤ_N` side and the
monotonicity of a nonnegative diagonal term under a coordinate projection are used.

**Scope restriction (low spectrum as min–max values, finite lattice):** "tends to" is formalized
as the convergence, for every `k`, of the `k`-th eigenvalue of `H_N + λ |E|` to the `k`-th
min–max value of `H_KS` over the finitely supported wave functions, with the scaling
`λ = g² / δ²` and plaquette coupling `1 / g²` of `LGTLean.Examples.ZNLimit`. That these
min–max values are the eigenvalues of the self-adjoint closure of `H_KS` (which has compact
resolvent) is the analytic theory of the untruncated Hamiltonian, outside the library's scope;
the convergence of eigenvectors, of the resolvents, and of the spectra on the gauge-invariant
sectors of the whole flux space are not formalized. See
`docs/paper-gaps/zcr16_zn_large_n_limit.tex`.

The section `LGT.Compression` (the embedding along a map of basis sets, min–max values on
finitely supported wave functions, Courant–Fischer on a finite basis, and the convergence of
infima) states no gauge theory; it moves with the compressions of
`LGTLean.Examples.PenaltyPlaquetteSector` and `LGTLean.Examples.ZNLimit`, next to
`LGTLean.Realization.FinsuppOperator` or to QICLean, once their interface is settled.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 856–866 (`H_N`
"tends to" `eq:abKS` as `N → ∞`) and line 726 (`eq:abKS`).

## Main definitions

* `LGT.Compression.embedAlong`, `LGT.Compression.restrictAlong` — the embedding of `ℓ²(s)` into
  `ℓ²(Y)` along a map of basis sets, and its adjoint.
* `LGT.Compression.minMaxBounds`, `LGT.Compression.minMaxValue` — the Rayleigh bounds at level
  `k` and the `k`-th min–max value of an operator on finitely supported wave functions.

## Main results

* `LGT.Compression.inner_embedAlong_compress`, `LGT.Compression.norm_embedAlong` — the embedding
  intertwines the compressions, and is an isometry along an injective map.
* `LGT.Compression.minMaxValue_eq_eigenvalues` — Courant–Fischer on a finite basis.
* `LGT.Compression.tendsto_sInf_of_approx` — convergence of infima from two-sided approximation.
* `LGT.ZNLimit.exists_mem_minMaxBounds_hamiltonianZN`,
  `LGT.ZNLimit.mem_minMaxBounds_hamiltonianKS` — the comparison of Rayleigh bounds.
* `LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN`,
  `LGT.ZNLimit.eventually_abs_eigenvalues_sub_minMaxValue_lt` — **the low spectrum of the
  untruncated `ℤ_N` theory converges to that of compact QED**.
-/

namespace LGT

namespace Compression

open scoped InnerProductSpace

section Embed

variable {X Y : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The embedding along a map of basis sets**: for `ι : X → Y` with `Y` finite and a finite set
`s` of `X`, the operator `ℓ²(s) → ℓ²(Y)` sending the basis vector `|c⟩` to `|ι c⟩`. When `ι` is
injective on `s` it is an isometry (`LGT.Compression.norm_embedAlong`), and it intertwines the
compression along `ι` with the compression to the whole space
(`LGT.Compression.inner_embedAlong_compress`). -/
noncomputable def embedAlong (ι : X → Y) (s : Finset X) :
    EuclideanSpace ℂ s →ₗ[ℂ] EuclideanSpace ℂ (Finset.univ : Finset Y) :=
  Matrix.toEuclideanLin (Matrix.of fun (y : (Finset.univ : Finset Y)) (c : s) ↦
    if ι c = y then (1 : ℂ) else 0)

/-- **The restriction along a map of basis sets**, the adjoint of
`LGT.Compression.embedAlong`: `(Φ z)(c) = z(ι c)`. -/
noncomputable def restrictAlong (ι : X → Y) (s : Finset X) :
    EuclideanSpace ℂ (Finset.univ : Finset Y) →ₗ[ℂ] EuclideanSpace ℂ s :=
  Matrix.toEuclideanLin (Matrix.of fun (c : s) (y : (Finset.univ : Finset Y)) ↦
    if ι c = y then (1 : ℂ) else 0)

/-- The coordinates of an embedded vector. -/
theorem embedAlong_apply (ι : X → Y) (s : Finset X) (x : EuclideanSpace ℂ s)
    (y : (Finset.univ : Finset Y)) :
    embedAlong ι s x y = ∑ c : s, if ι c = y then x c else 0 := by
  simp [embedAlong, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

omit [DecidableEq X] in
/-- The coordinates of a restricted vector. -/
theorem restrictAlong_apply (ι : X → Y) (s : Finset X)
    (z : EuclideanSpace ℂ (Finset.univ : Finset Y)) (c : s) :
    restrictAlong ι s z c = z ⟨ι c, Finset.mem_univ _⟩ := by
  simp only [restrictAlong, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨ι c, Finset.mem_univ _⟩]
  · simp
  · intro y _ hy
    rw [ite_eq_right]
    exact fun h ↦ hy (Subtype.ext h.symm)
  · simp

/-- The inner product with an embedded vector. -/
theorem inner_embedAlong (ι : X → Y) (s : Finset X) (x : EuclideanSpace ℂ s)
    (z : EuclideanSpace ℂ (Finset.univ : Finset Y)) :
    ⟪embedAlong ι s x, z⟫_ℂ = ⟪x, restrictAlong ι s z⟫_ℂ := by
  simp only [PiLp.inner_apply, embedAlong_apply, restrictAlong_apply, RCLike.inner_apply,
    map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single ⟨ι c, Finset.mem_univ _⟩]
  · simp
  · intro y _ hy
    rw [ite_eq_right (fun h ↦ hy (Subtype.ext h.symm)), map_zero, mul_zero]
  · simp

/-- The compression to the whole space applied to an embedded vector. -/
theorem compress_univ_embedAlong_apply (ι : X → Y) (s : Finset X) (T : Module.End ℂ (Y →₀ ℂ))
    (x : EuclideanSpace ℂ s) (y : (Finset.univ : Finset Y)) :
    compress Finset.univ T (embedAlong ι s x) y =
      ∑ c : s, T (Finsupp.single (ι c) 1) y * x c := by
  simp only [compress_apply, embedAlong_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single ⟨ι c, Finset.mem_univ _⟩]
  · simp
  · intro y' _ hy
    rw [ite_eq_right (fun h ↦ hy (Subtype.ext h.symm)), mul_zero]
  · simp

/-- **The embedding intertwines the compressions**: the quadratic form of the compression to the
whole space at an embedded vector is that of the compression along `ι`. No injectivity is
needed. -/
theorem inner_embedAlong_compress (ι : X → Y) (s : Finset X) (T : Module.End ℂ (Y →₀ ℂ))
    (x : EuclideanSpace ℂ s) :
    ⟪embedAlong ι s x, compress Finset.univ T (embedAlong ι s x)⟫_ℂ =
      ⟪x, compressAlong ι s T x⟫_ℂ := by
  rw [inner_embedAlong]
  simp only [PiLp.inner_apply, restrictAlong_apply, compress_univ_embedAlong_apply,
    compressAlong_apply]

/-- `Φ (J x) = x` when `ι` is injective on `s`. -/
theorem restrictAlong_embedAlong {ι : X → Y} {s : Finset X} (hι : Set.InjOn ι s)
    (x : EuclideanSpace ℂ s) : restrictAlong ι s (embedAlong ι s x) = x := by
  ext c
  rw [restrictAlong_apply, embedAlong_apply, Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    rw [ite_eq_right]
    exact fun h ↦ hc' (Subtype.ext (hι c'.2 c.2 h))
  · simp

/-- **The embedding along a map injective on `s` is an isometry.** -/
theorem norm_embedAlong {ι : X → Y} {s : Finset X} (hι : Set.InjOn ι s)
    (x : EuclideanSpace ℂ s) : ‖embedAlong ι s x‖ = ‖x‖ := by
  have h' : ‖embedAlong ι s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_embedAlong,
      restrictAlong_embedAlong hι]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

/-- The embedding along a map injective on `s` is injective. -/
theorem embedAlong_injective {ι : X → Y} {s : Finset X} (hι : Set.InjOn ι s) :
    Function.Injective (embedAlong ι s) :=
  fun x y h ↦ by rw [← restrictAlong_embedAlong hι x, h, restrictAlong_embedAlong hι]

/-- **`J (Φ z)` is the coordinate projection of `z` onto `ι(s)`** when `ι` is injective on `s`. -/
theorem embedAlong_restrictAlong_apply {ι : X → Y} {s : Finset X} (hι : Set.InjOn ι s)
    (z : EuclideanSpace ℂ (Finset.univ : Finset Y)) (y : (Finset.univ : Finset Y)) :
    embedAlong ι s (restrictAlong ι s z) y = if (y : Y) ∈ s.image ι then z y else 0 := by
  rw [embedAlong_apply]
  split_ifs with hy
  · obtain ⟨c, hc, hcy⟩ := Finset.mem_image.mp hy
    rw [Finset.sum_eq_single ⟨c, hc⟩]
    · rw [ite_eq_left hcy, restrictAlong_apply]
      exact congrArg _ (Subtype.ext hcy)
    · intro c' _ hc'
      rw [ite_eq_right]
      intro h
      exact hc' (Subtype.ext (hι c'.2 hc (h.trans hcy.symm)))
    · simp
  · refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [ite_eq_right]
    exact fun h ↦ hy (Finset.mem_image.mpr ⟨c, c.2, h⟩)

end Embed

section Diag

variable {X : Type*} [DecidableEq X] {s : Finset X}

/-- **The quadratic form of a real diagonal operator**: `Re ⟨x, D x⟩ = Σ_c f_c ‖x_c‖²`. -/
theorem re_inner_compress_diagEnd_ofReal (f : X → ℝ) (x : EuclideanSpace ℂ s) :
    RCLike.re ⟪x, compress s (diagEnd fun l ↦ (f l : ℂ)) x⟫_ℂ = ∑ c : s, f c * ‖x c‖ ^ 2 := by
  rw [PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [compress_diagEnd_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj']
  simp only [RCLike.re_to_complex, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

end Diag

section MinMax

variable {X : Type*} [DecidableEq X]

/-- **The Rayleigh bounds at level `k`** of an operator `T` on the finitely supported wave
functions `X →₀ ℂ`: the reals `e` for which some `(k + 1)`-dimensional space of finitely supported
wave functions carries `Re ⟨x, T x⟩ ≤ e ‖x‖²`. A finite-dimensional space of finitely supported
wave functions lies in the span of the basis states of a finite set `s`, and the quadratic form
of `T` there is that of its compression to `ℓ²(s)`; the space is therefore given as a subspace
of `ℓ²(s)`. -/
def minMaxBounds (T : Module.End ℂ (X →₀ ℂ)) (k : ℕ) : Set ℝ :=
  {e | ∃ (s : Finset X) (V : Submodule ℂ (EuclideanSpace ℂ s)),
    Module.finrank ℂ V = k + 1 ∧ ∀ x ∈ V, RCLike.re ⟪x, compress s T x⟫_ℂ ≤ e * ‖x‖ ^ 2}

/-- **The `k`-th min–max value of an operator on finitely supported wave functions** (counting
from `k = 0`, the ground energy): the infimum over `(k + 1)`-dimensional spaces of finitely
supported wave functions of the largest Rayleigh quotient `Re ⟨x, T x⟩ / ‖x‖²` on the space, the
Courant–Fischer value `μ_k(T)`. For a finite basis it is the `k`-th smallest eigenvalue
(`LGT.Compression.minMaxValue_eq_eigenvalues`). For an unbounded Hamiltonian such as `H_KS` on
`ℓ²(ℤ^E)`, it is the `k`-th min–max value of the closure of `T` from the finitely supported
wave functions, its `k`-th eigenvalue below the essential spectrum when there is one; this
statement is not formalized, the min–max value being the library's definition of the low
spectrum. -/
noncomputable def minMaxValue (T : Module.End ℂ (X →₀ ℂ)) (k : ℕ) : ℝ :=
  sInf (minMaxBounds T k)

/-- A Rayleigh bound at level `k` needs at least `k + 1` basis states. -/
theorem exists_card_of_mem_minMaxBounds {T : Module.End ℂ (X →₀ ℂ)} {k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBounds T k) : ∃ s : Finset X, k + 1 ≤ s.card := by
  obtain ⟨s, V, hV, -⟩ := he
  refine ⟨s, ?_⟩
  have h := Submodule.finrank_le V
  rw [finrank_euclideanSpace, Fintype.card_coe] at h
  omega

/-- **There are Rayleigh bounds at level `k`** as soon as there are `k + 1` basis states. -/
theorem minMaxBounds_nonempty (T : Module.End ℂ (X →₀ ℂ)) {k : ℕ} {s : Finset X}
    (hs : k + 1 ≤ s.card) : (minMaxBounds T k).Nonempty := by
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq hs
  set A := LinearMap.toContinuousLinearMap (compress t T)
  refine ⟨‖A‖, t, ⊤, ?_, fun x _ ↦ ?_⟩
  · rw [finrank_top, finrank_euclideanSpace, Fintype.card_coe, ht]
  · calc RCLike.re ⟪x, compress t T x⟫_ℂ ≤ ‖⟪x, compress t T x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
      _ = ‖A‖ * ‖x‖ ^ 2 := by ring

section Finite

variable [Fintype X]

/-- **On a finite basis, a Rayleigh bound is realized on the whole space** `ℓ²(X)`. -/
theorem exists_univ_of_mem_minMaxBounds {T : Module.End ℂ (X →₀ ℂ)} {k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBounds T k) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Finset.univ : Finset X)),
      Module.finrank ℂ W = k + 1 ∧
        ∀ x ∈ W, RCLike.re ⟪x, compress Finset.univ T x⟫_ℂ ≤ e * ‖x‖ ^ 2 := by
  obtain ⟨s, V, hV, hb⟩ := he
  have hinj : Set.InjOn (id : X → X) s := Set.injOn_id _
  refine ⟨V.map (embedAlong id s), ?_, ?_⟩
  · rw [← hV]
    exact (Submodule.equivMapOfInjective _ (embedAlong_injective hinj) V).finrank_eq.symm
  · rintro _ ⟨x, hx, rfl⟩
    rw [inner_embedAlong_compress, norm_embedAlong hinj, ← compress_eq_compressAlong]
    exact hb x hx

/-- **Courant–Fischer on a finite basis**: if the compression of `T` to the whole space `ℓ²(X)`
is symmetric, of dimension `n`, its `k`-th min–max value is its `k`-th smallest eigenvalue, the
eigenvalue of index `n - 1 - k` in the decreasing order. -/
theorem minMaxValue_eq_eigenvalues {T : Module.End ℂ (X →₀ ℂ)}
    (hT : (compressAlong id (Finset.univ : Finset X) T).IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (Finset.univ : Finset X)) = n) {k : ℕ}
    (hk : k < n) :
    minMaxValue T k = hT.eigenvalues hn ⟨n - 1 - k, by omega⟩ := by
  set i : Fin n := ⟨n - 1 - k, by omega⟩
  have hlow : ∀ e ∈ minMaxBounds T k, hT.eigenvalues hn i ≤ e := fun e he ↦ by
    obtain ⟨W, hW, hb⟩ := exists_univ_of_mem_minMaxBounds he
    exact hT.eigenvalue_le_of_trial_subspace hn W e hb i (by rw [hW]; simp only [i]; omega)
  have hmem : hT.eigenvalues hn i ∈ minMaxBounds T k :=
    ⟨Finset.univ, Submodule.span ℂ (hT.eigenvectorBasis hn '' Set.Ici i),
      by rw [Feshbach.finrank_span_eigenvectorBasis_Ici]; simp only [i]; omega,
      fun x hx ↦ Feshbach.re_inner_apply_le_of_mem_span_Ici hT hn i hx⟩
  exact le_antisymm (csInf_le ⟨_, hlow⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)

end Finite

open Filter Topology in
/-- **Convergence of infima from two-sided approximation of the bounds**: let `T N` be sets of
reals bounded below by `-b` for large `N`, such that every `e ∈ S` is approached from above by
elements of `T N` for large `N`, and every element of `T N` below a fixed `c` is approached from
above by an element of `S`, uniformly for large `N`; and let `T N` be eventually empty when `S`
is. Then `inf T N → inf S`. This is the step from the comparison of Rayleigh bounds to the
convergence of min–max values. -/
theorem tendsto_sInf_of_approx {S : Set ℝ} {T : ℕ → Set ℝ} {b : ℝ}
    (hlow : ∀ᶠ N in atTop, ∀ e ∈ T N, -b ≤ e)
    (hup : ∀ e ∈ S, ∀ ε > 0, ∀ᶠ N in atTop, ∃ e' ∈ T N, e' ≤ e + ε)
    (hdown : ∀ c : ℝ, ∀ ε > 0, ∀ᶠ N in atTop, ∀ e ∈ T N, e ≤ c → ∃ e' ∈ S, e' ≤ e + ε)
    (hempty : S = ∅ → ∀ᶠ N in atTop, T N = ∅) :
    Tendsto (fun N ↦ sInf (T N)) atTop (𝓝 (sInf S)) := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sInf_empty]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hempty hS] with N hN
    rw [hN, Real.sInf_empty]
  have hSlow : ∀ e ∈ S, -b ≤ e := fun e he ↦ by
    by_contra h
    push Not at h
    obtain ⟨N, hN1, e', he', hle⟩ := (hlow.and (hup e he ((-b - e) / 2) (by linarith))).exists
    linarith [hN1 e' he']
  obtain ⟨e₀, he₀⟩ := hS
  have hTne : ∀ᶠ N in atTop, (T N).Nonempty := by
    filter_upwards [hup e₀ he₀ 1 one_pos] with N hN
    obtain ⟨e', he', -⟩ := hN
    exact ⟨e', he'⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [hTne, hdown (sInf S) ((sInf S - a) / 2) (by linarith)] with N hT hN
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he, hea⟩ := exists_lt_of_csInf_lt hT
      (show sInf (T N) < a + (sInf S - a) / 2 by linarith)
    obtain ⟨e', he', hle⟩ := hN e he (by linarith)
    linarith [csInf_le ⟨-b, hSlow⟩ he']
  · intro a ha
    obtain ⟨e, he, hea⟩ := exists_lt_of_csInf_lt ⟨e₀, he₀⟩ ha
    filter_upwards [hlow, hup e he ((a - e) / 2) (by linarith)] with N hN1 hN2
    obtain ⟨e', he', hle⟩ := hN2
    calc sInf (T N) ≤ e' := csInf_le ⟨-b, hN1⟩ he'
      _ < a := by linarith

end MinMax

end Compression


namespace ZNLimit

open AbelianFlux Compression Perturbation Real Filter Topology

open scoped InnerProductSpace

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ### The window of centred representatives -/

/-- **The integer window reduces onto the window of centred representatives**: for `2 M < N`,
the reductions modulo `N` of the integer fluxes with `|l_e| ≤ M` are the fluxes modulo `N` whose
centred representatives satisfy `|m_e| ≤ M`. -/
theorem image_reduce_window {N M : ℕ} [NeZero N] (hM : 2 * M < N) :
    (window E M).image (reduce E N) = zmodWindow N M := by
  ext l
  simp only [Finset.mem_image, zmodWindow, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, rfl⟩ e
    have hce := mem_window.mp hc e
    have hM' : (2 * M : ℤ) < N := by exact_mod_cast hM
    rw [reduce_apply, ((ZMod.valMinAbs_spec _ (c e)).mpr ⟨rfl, ?_, ?_⟩)]
    · exact hce
    · rw [abs_le] at hce; linarith
    · rw [abs_le] at hce; linarith
  · intro hl
    refine ⟨fun e ↦ (l e).valMinAbs, mem_window.mpr hl, funext fun e ↦ ?_⟩
    rw [reduce_apply, ZMod.coe_valMinAbs]

/-- **The orthogonal projection onto the window is the coordinate projection.** -/
theorem starProjection_zmodWindowSubspace {N M : ℕ} [NeZero N]
    (x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))) :
    (zmodWindowSubspace (E := E) N M).starProjection x = zmodWindowProj N M x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ x) ?_
  rintro _ ⟨z, rfl⟩
  simp only [PiLp.inner_apply, zmodWindowProj, PiLp.sub_apply, compress_diagEnd_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  split_ifs <;> simp

/-- The coordinates of the projection onto the window. -/
theorem zmodWindowProj_apply {N M : ℕ} [NeZero N]
    (x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N)))
    (c : (Finset.univ : Finset (E → ZMod N))) :
    zmodWindowProj N M x c = if (c : E → ZMod N) ∈ zmodWindow N M then x c else 0 := by
  rw [zmodWindowProj, compress_diagEnd_apply]
  split_ifs <;> simp

/-- **Restricting to the integer window and embedding back is the projection onto the window**
of centred representatives, for `2 M < N`. -/
theorem embedAlong_restrictAlong_window {N M : ℕ} [NeZero N] (hM : 2 * M < N)
    (x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))) :
    embedAlong (reduce E N) (window E M) (restrictAlong (reduce E N) (window E M) x) =
      zmodWindowProj N M x := by
  have hinj := injOn_reduce (s := window E M) hM fun l hl ↦ mem_window.mp hl
  ext c
  rw [embedAlong_restrictAlong_apply hinj, image_reduce_window hM, zmodWindowProj_apply]

variable {V : Type*} [Fintype V] [DecidableEq V] (Λ : Lattice V E) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x)

/-- **`H_N + λ |E|` on the whole flux space**: the electric term, a nonnegative diagonal
operator, plus the plaquette term. -/
theorem compress_hamiltonianZN_eq (N : ℕ) [NeZero N] (g : ℝ) :
    compress Finset.univ (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) =
      compress Finset.univ (diagEnd fun l : E → ZMod N ↦
          ((coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) : ℝ) : ℂ)) +
        compress Finset.univ (∑ p, ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
          (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow))) := by
  rw [hamiltonianZN_eq, add_right_comm, electricZN_add_smul_one, compress_eq_compressAlong,
    compress_eq_compressAlong, compress_eq_compressAlong, map_add]

omit [DecidableEq E] in
/-- The electric energy of a `ℤ_N` flux is nonnegative. -/
theorem electric_nonneg (N : ℕ) (g : ℝ) (l : E → ZMod N) :
    0 ≤ coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) := by
  have hcpl : 0 ≤ coupling N g := by unfold coupling; positivity
  exact mul_nonneg hcpl (Finset.sum_nonneg fun e _ ↦ by
    linarith [cos_le_one (2 * π / N * (l e).val)])

/-- **`H_N + λ |E| ≥ -|P| / g²`** on the whole flux space, uniformly in `N`. -/
theorem neg_le_re_inner_hamiltonianZN {N : ℕ} [NeZero N] (g : ℝ)
    (x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))) :
    -(Fintype.card P * (g ^ 2)⁻¹ * ‖x‖ ^ 2) ≤
      RCLike.re ⟪x, compress Finset.univ (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) x⟫_ℂ := by
  rw [compress_hamiltonianZN_eq, LinearMap.add_apply, inner_add_right, map_add,
    re_inner_compress_diagEnd_ofReal]
  have hL : 0 ≤ ∑ c : (Finset.univ : Finset (E → ZMod N)), coupling N g *
      (∑ e, (1 - cos (2 * π / N * ((c : E → ZMod N) e).val))) * ‖x c‖ ^ 2 :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (electric_nonneg N g _) (sq_nonneg _)
  have hB := norm_compress_plaquettes_le Λ plaq g x
  have h1 := RCLike.abs_re_le_norm (⟪x, compress Finset.univ (∑ p, ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
          (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow))) x⟫_ℂ)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) x (compress Finset.univ (∑ p,
    ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
      (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow))) x)
  have h3 := mul_le_mul_of_nonneg_left hB (norm_nonneg x)
  rw [abs_le] at h1
  nlinarith

/-- **The min–max levels of the `ℤ_N` theory are at least `-|P| / g²`**, uniformly in `N`. -/
theorem neg_le_of_mem_minMaxBounds {N : ℕ} [NeZero N] (g : ℝ) {k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBounds (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) k) :
    -(Fintype.card P * (g ^ 2)⁻¹) ≤ e := by
  obtain ⟨W, hW, hb⟩ := exists_univ_of_mem_minMaxBounds he
  have hne : W ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hW; omega
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have h := (neg_le_re_inner_hamiltonianZN Λ plaq g x).trans (hb x hxW)
  nlinarith


/-- **A Rayleigh bound of `H_KS` is one of `H_N + λ |E|` up to the electric error**: if `e` is a
Rayleigh bound of `H_KS` at level `k`, realized on the integer fluxes with `|l_e| ≤ M`, then for
every `N > 2 M + K`, `K` a bound on the plaquette flows, `e + |E| g² (2π/N)² M⁴ / 24` is a
Rayleigh bound of `H_N + λ |E|` at level `k`. The trial space is carried by reduction modulo `N`
(`LGT.ZNLimit.compressAlong_hamiltonianZN`). -/
theorem exists_mem_minMaxBounds_hamiltonianZN {K : ℕ} (hw : ∀ p e, |(plaq p).2.flow e| ≤ K)
    (g : ℝ) {k : ℕ} {e : ℝ} (he : e ∈ minMaxBounds (hamiltonianKS Λ plaq g) k) :
    ∃ M : ℕ, ∀ N : ℕ, 2 * M + K < N →
      e + Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24 ∈
        minMaxBounds (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
          ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) k := by
  obtain ⟨s, W, hW, hb⟩ := he
  refine ⟨s.sup fun l ↦ Finset.univ.sup fun e ↦ (l e).natAbs, fun N hN ↦ ?_⟩
  set M := s.sup fun l ↦ Finset.univ.sup fun e ↦ (l e).natAbs
  have : NeZero N := ⟨by omega⟩
  have hs : ∀ l ∈ s, ∀ e, |l e| ≤ M := fun l hl e ↦ by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun e ↦ (l e).natAbs) (Finset.mem_univ e)).trans
      (Finset.le_sup (f := fun l ↦ Finset.univ.sup fun e ↦ (l e).natAbs) hl)
  have hinj := injOn_reduce (s := s) (by omega : 2 * M < N) hs
  refine ⟨Finset.univ, W.map (embedAlong (reduce E N) s), ?_, ?_⟩
  · rw [← hW]
    exact (Submodule.equivMapOfInjective _ (embedAlong_injective hinj) W).finrank_eq.symm
  rintro _ ⟨x, hx, rfl⟩
  rw [inner_embedAlong_compress, norm_embedAlong hinj, compressAlong_hamiltonianZN Λ plaq hN hw g
    (coupling N g) hs, LinearMap.sub_apply, inner_sub_right, map_sub]
  have hD := norm_compress_diagEnd_le (s := s)
    (f := fun l ↦ (electricError N g (coupling N g) l : ℂ))
    (η := Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24) (by positivity) (fun l hl ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_electricError_le (N := N) (by omega) g (hs l hl)) x
  have h1 := RCLike.abs_re_le_norm (⟪x, compress s (diagEnd fun l ↦
    (electricError N g (coupling N g) l : ℂ)) x⟫_ℂ)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) x
    (compress s (diagEnd fun l ↦ (electricError N g (coupling N g) l : ℂ)) x)
  have h3 := mul_le_mul_of_nonneg_left hD (norm_nonneg x)
  have h4 := hb x hx
  rw [abs_le] at h1
  nlinarith


/-- **The window part of a low-energy vector of the `ℤ_N` theory**: let
`Re ⟨x, (H_N + λ |E|) x⟩ ≤ e ‖x‖²` with `e ≤ c`, and let the confinement radius
`τ = √((c + |P| / g²) / ((2 g² / π²) (M + 1)²))` of
`LGT.ZNLimit.norm_sub_starProjection_zmodWindow_le` be at most `1/2`. Then the projection
`y = P_M x` onto the window `|m_e| ≤ M` keeps at least half the norm, `‖x‖ ≤ 2 ‖y‖`, and its
energy is at most `e + 8 (|e| + |P| / g²) τ` per unit norm: the electric term only decreases
under the coordinate projection, and the plaquette term, bounded, changes by at most
`2 (|P| / g²) τ ‖x‖²`. Nothing here depends on `N`. -/
theorem re_inner_zmodWindowProj_le {N : ℕ} [NeZero N] (M : ℕ) {g : ℝ} (hg : g ≠ 0) {e c : ℝ}
    (hec : e ≤ c)
    (hτ : √((c + Fintype.card P * (g ^ 2)⁻¹) /
      (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2))) ≤ 1 / 2)
    {x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))}
    (hx : RCLike.re ⟪x, compress Finset.univ (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) x⟫_ℂ ≤ e * ‖x‖ ^ 2) :
    ‖x‖ ≤ 2 * ‖zmodWindowProj N M x‖ ∧
      RCLike.re ⟪zmodWindowProj N M x, compress Finset.univ
        (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
          ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) (zmodWindowProj N M x)⟫_ℂ ≤
        (e + 8 * (|e| + Fintype.card P * (g ^ 2)⁻¹) *
          √((c + Fintype.card P * (g ^ 2)⁻¹) /
            (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2)))) * ‖zmodWindowProj N M x‖ ^ 2 := by
  set τ := √((c + Fintype.card P * (g ^ 2)⁻¹) /
    (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2)))
  set b := (Fintype.card P : ℝ) * (g ^ 2)⁻¹
  set y := zmodWindowProj (E := E) N M x
  have hb0 : 0 ≤ b := by positivity
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hconf : ‖x - y‖ ≤ τ * ‖x‖ := by
    have h := norm_sub_starProjection_zmodWindow_le Λ plaq M hg (e := c) (x := x)
      (hx.trans (mul_le_mul_of_nonneg_right hec (sq_nonneg _)))
    rwa [starProjection_zmodWindowSubspace] at h
  have hy : ‖y‖ ≤ ‖x‖ := by
    have h := (zmodWindowSubspace (E := E) N M).norm_starProjection_apply_le x
    rwa [starProjection_zmodWindowSubspace] at h
  have hxy := norm_sub_norm_le x y
  have hτx : τ * ‖x‖ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
  have hx2 : ‖x‖ ≤ 2 * ‖y‖ := by linarith
  refine ⟨hx2, ?_⟩
  have hsplit : ∀ z, RCLike.re ⟪z, compress Finset.univ
      (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) z⟫_ℂ =
      RCLike.re ⟪z, compress Finset.univ (diagEnd fun l : E → ZMod N ↦
          ((coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) : ℝ) : ℂ)) z⟫_ℂ +
        RCLike.re ⟪z, compress Finset.univ (∑ p, ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
          (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow))) z⟫_ℂ :=
    fun z ↦ by rw [compress_hamiltonianZN_eq, LinearMap.add_apply, inner_add_right, map_add]
  set B := compress Finset.univ (∑ p, ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
    (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow)))
  have hBn : ∀ z, ‖B z‖ ≤ b * ‖z‖ := fun z ↦ norm_compress_plaquettes_le Λ plaq g z
  have hL : RCLike.re ⟪y, compress Finset.univ (diagEnd fun l : E → ZMod N ↦
        ((coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) : ℝ) : ℂ)) y⟫_ℂ ≤
      RCLike.re ⟪x, compress Finset.univ (diagEnd fun l : E → ZMod N ↦
        ((coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) : ℝ) : ℂ)) x⟫_ℂ := by
    rw [re_inner_compress_diagEnd_ofReal (fun l : E → ZMod N ↦
        coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val))),
      re_inner_compress_diagEnd_ofReal (fun l : E → ZMod N ↦
        coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)))]
    refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (electric_nonneg N g _)
    simp only [y, zmodWindowProj_apply]
    split_ifs
    · exact le_rfl
    · simp
  have hcross : ⟪x, B x⟫_ℂ - ⟪y, B y⟫_ℂ = ⟪x - y, B x⟫_ℂ + ⟪y, B (x - y)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  have hc1 : ‖⟪x - y, B x⟫_ℂ‖ ≤ b * τ * ‖x‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖x - y‖ * ‖B x‖ ≤ (τ * ‖x‖) * (b * ‖x‖) :=
          mul_le_mul hconf (hBn x) (norm_nonneg _) (by positivity)
      _ = b * τ * ‖x‖ ^ 2 := by ring
  have hc2 : ‖⟪y, B (x - y)⟫_ℂ‖ ≤ b * τ * ‖x‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖y‖ * ‖B (x - y)‖ ≤ ‖x‖ * (b * (τ * ‖x‖)) :=
          mul_le_mul hy ((hBn _).trans (mul_le_mul_of_nonneg_left hconf hb0)) (norm_nonneg _)
            (norm_nonneg _)
      _ = b * τ * ‖x‖ ^ 2 := by ring
  have hB : RCLike.re ⟪x, B x⟫_ℂ - RCLike.re ⟪y, B y⟫_ℂ ≥ -(2 * b * τ * ‖x‖ ^ 2) := by
    have h := RCLike.abs_re_le_norm (⟪x - y, B x⟫_ℂ + ⟪y, B (x - y)⟫_ℂ)
    rw [← hcross, map_sub, abs_le] at h
    have h' := norm_add_le (⟪x - y, B x⟫_ℂ) (⟪y, B (x - y)⟫_ℂ)
    rw [← hcross] at h'
    linarith
  have hKy : RCLike.re ⟪y, compress Finset.univ (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) y⟫_ℂ ≤ e * ‖x‖ ^ 2 + 2 * b * τ * ‖x‖ ^ 2 := by
    rw [hsplit]
    rw [hsplit] at hx
    linarith
  have hdiff : e * ‖x‖ ^ 2 ≤ e * ‖y‖ ^ 2 + |e| * (2 * τ * ‖x‖ ^ 2) := by
    have hsq : ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ 2 * τ * ‖x‖ ^ 2 := by
      have h1 : ‖x‖ - ‖y‖ ≤ τ * ‖x‖ := hxy.trans hconf
      nlinarith [norm_nonneg x, norm_nonneg y]
    have hsq0 : 0 ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    rcases le_or_gt 0 e with he | he
    · rw [abs_of_nonneg he]
      nlinarith [mul_le_mul_of_nonneg_left hsq he]
    · rw [abs_of_neg he]
      nlinarith [mul_le_mul_of_nonneg_left hsq0 (neg_nonneg.mpr he.le)]
  have hx4 : ‖x‖ ^ 2 ≤ 4 * ‖y‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hfin : (|e| + b) * (2 * τ * ‖x‖ ^ 2) ≤ (|e| + b) * (8 * τ * ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  linarith


/-- **A Rayleigh bound of `H_N + λ |E|` is one of `H_KS` up to the confinement and electric
errors**: let `e ≤ c` be a Rayleigh bound of `H_N + λ |E|` at level `k`, on the whole flux space
`ℓ²(E → ℤ_N)`, let `τ = √((c + |P| / g²) / ((2 g² / π²) (M + 1)²)) ≤ 1/2`, and let
`2 M + K < N`, `K` a bound on the plaquette flows. Then
`e + 8 (|e| + |P| / g²) τ + |E| g² (2π/N)² M⁴ / 24` is a Rayleigh bound of `H_KS` at level `k`:
the trial space, projected onto the window `|m_e| ≤ M` (`LGT.ZNLimit.re_inner_zmodWindowProj_le`)
and lifted to the integer fluxes, keeps its dimension, and on the window the two Hamiltonians
differ by the electric error (`LGT.ZNLimit.compressAlong_hamiltonianZN`). -/
theorem mem_minMaxBounds_hamiltonianKS {N M K : ℕ} [NeZero N] (hN : 2 * M + K < N)
    (hw : ∀ p e, |(plaq p).2.flow e| ≤ K) {g : ℝ} (hg : g ≠ 0) {k : ℕ} {e c : ℝ} (hec : e ≤ c)
    (hτ : √((c + Fintype.card P * (g ^ 2)⁻¹) /
      (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2))) ≤ 1 / 2)
    (he : e ∈ minMaxBounds (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) k) :
    e + 8 * (|e| + Fintype.card P * (g ^ 2)⁻¹) *
        √((c + Fintype.card P * (g ^ 2)⁻¹) / (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2))) +
      Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24 ∈
        minMaxBounds (hamiltonianKS Λ plaq g) k := by
  obtain ⟨W, hW, hb⟩ := exists_univ_of_mem_minMaxBounds he
  have hM : 2 * M < N := by omega
  have hs : ∀ l ∈ window E M, ∀ e, |l e| ≤ M := fun l hl ↦ mem_window.mp hl
  have hinj := injOn_reduce (s := window E M) hM hs
  set Φ := restrictAlong (reduce E N) (window E M)
  have hJΦ : ∀ x, embedAlong (reduce E N) (window E M) (Φ x) = zmodWindowProj N M x :=
    embedAlong_restrictAlong_window hM
  refine ⟨window E M, W.map Φ, ?_, ?_⟩
  · have hinjW : Function.Injective (Φ.domRestrict W) := by
      refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
      have h0 : zmodWindowProj N M (x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))) =
          0 := by
        rw [← hJΦ, show Φ x = 0 from hx, map_zero]
      have h2 := (re_inner_zmodWindowProj_le Λ plaq M hg hec hτ (hb x x.2)).1
      rw [h0, norm_zero, mul_zero] at h2
      exact Subtype.ext (norm_le_zero_iff.mp h2)
    rw [← hW, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hinjW
  rintro _ ⟨x, hx, rfl⟩
  have hK := (re_inner_zmodWindowProj_le Λ plaq M hg hec hτ (hb x hx)).2
  have hnorm : ‖Φ x‖ = ‖zmodWindowProj N M x‖ := by rw [← hJΦ, norm_embedAlong hinj]
  have hform := inner_embedAlong_compress (reduce E N) (window E M)
    (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) (Φ x)
  rw [hJΦ, compressAlong_hamiltonianZN Λ plaq hN hw g (coupling N g) hs, LinearMap.sub_apply,
    inner_sub_right] at hform
  have hre := congrArg RCLike.re hform
  rw [map_sub] at hre
  have hD := norm_compress_diagEnd_le (s := window E M)
    (f := fun l ↦ (electricError N g (coupling N g) l : ℂ))
    (η := Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24) (by positivity) (fun l hl ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_electricError_le (N := N) (by omega) g (hs l hl)) (Φ x)
  have h1 := RCLike.abs_re_le_norm (⟪Φ x, compress (window E M) (diagEnd fun l ↦
    (electricError N g (coupling N g) l : ℂ)) (Φ x)⟫_ℂ)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (Φ x)
    (compress (window E M) (diagEnd fun l ↦ (electricError N g (coupling N g) l : ℂ)) (Φ x))
  have h3 := mul_le_mul_of_nonneg_left hD (norm_nonneg (Φ x))
  rw [abs_le] at h1
  have hlow : RCLike.re ⟪Φ x, compress (window E M) (diagEnd fun l ↦
        (electricError N g (coupling N g) l : ℂ)) (Φ x)⟫_ℂ ≤
      Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24 * ‖Φ x‖ ^ 2 := by
    linarith
  rw [hnorm] at hlow ⊢
  linarith


/-- **The large-`N` limit of the low spectrum of the untruncated `ℤ_N` theory**: on a finite
lattice with plaquette loops `plaq p`, with `λ = g² / δ²`, `δ = 2π / N`, and plaquette coupling
`1 / g²`, the `k`-th min–max value of `H_N + λ |E|` on the whole flux space `ℓ²(E → ℤ_N)`, its
`k`-th smallest eigenvalue (`LGT.Compression.minMaxValue_eq_eigenvalues`), tends as `N → ∞` to
the `k`-th min–max value of the Kogut–Susskind Hamiltonian `H_KS` of compact QED over the
finitely supported wave functions of the integer fluxes, for every `k`. Source:
arXiv:1503.02312, lines 856–866 (`H_N` "tends to" `eq:abKS` as `N → ∞`) and line 726. -/
theorem tendsto_minMaxValue_hamiltonianZN {g : ℝ} (hg : g ≠ 0) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ minMaxValue (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) k) atTop
      (𝓝 (minMaxValue (hamiltonianKS Λ plaq g) k)) := by
  obtain ⟨K, hw⟩ : ∃ K : ℕ, ∀ p e, |(plaq p).2.flow e| ≤ K :=
    ⟨∑ p, ∑ e, ((plaq p).2.flow e).natAbs, fun p e ↦ by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Finset.single_le_sum (f := fun e ↦ ((plaq p).2.flow e).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)).trans
        (Finset.single_le_sum (f := fun p ↦ ∑ e, ((plaq p).2.flow e).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p))⟩
  have hb0 : 0 ≤ (Fintype.card P : ℝ) * (g ^ 2)⁻¹ := by positivity
  have hη : ∀ M : ℕ, Tendsto (fun N : ℕ ↦
      Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * (M : ℝ) ^ 4 / 24) atTop (𝓝 0) := fun M ↦ by
    have := ((((tendsto_const_div_atTop_nhds_zero_nat (2 * π)).pow 2).const_mul
      (Fintype.card E * g ^ 2)).mul_const ((M : ℝ) ^ 4)).div_const 24
    convert this using 2
    simp
  refine tendsto_sInf_of_approx (b := Fintype.card P * (g ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN e he
    have : NeZero N := ⟨hN.ne'⟩
    exact neg_le_of_mem_minMaxBounds Λ plaq g he
  · intro e he ε hε
    obtain ⟨M, hM⟩ := exists_mem_minMaxBounds_hamiltonianZN Λ plaq hw g he
    filter_upwards [eventually_gt_atTop (2 * M + K), (tendsto_order.1 (hη M)).2 ε hε]
      with N hN hηN
    exact ⟨_, hM N hN, by linarith⟩
  · intro c ε hε
    set B := 2 * ((Fintype.card P : ℝ) * (g ^ 2)⁻¹) + |c|
    have hB0 : 0 ≤ B := by positivity
    set δ := ε / (16 * B + 1)
    have hδ : (16 * B + 1) * δ = ε := by
      simp only [δ]
      field_simp
    have hδ0 : 0 < δ := by positivity
    have hτ : Tendsto (fun M : ℕ ↦ √((c + Fintype.card P * (g ^ 2)⁻¹) /
        (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2)))) atTop (𝓝 0) := by
      have hden : Tendsto (fun M : ℕ ↦ 1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2)) atTop
          atTop := by
        have h0 : 0 < 2 * g ^ 2 / π ^ 2 := by positivity
        have h1 := (tendsto_pow_atTop (two_ne_zero (α := ℕ))).comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
        simpa only [one_mul, Function.comp_def] using h1.const_mul_atTop h0
      have h2 := (Real.continuous_sqrt.tendsto 0).comp
        ((tendsto_const_nhds (x := c + Fintype.card P * (g ^ 2)⁻¹)).div_atTop hden)
      rwa [Real.sqrt_zero] at h2
    obtain ⟨M, hM1, hM2⟩ := ((tendsto_order.1 hτ).2 (1 / 2) (by norm_num)).and
      ((tendsto_order.1 hτ).2 δ hδ0) |>.exists
    filter_upwards [eventually_gt_atTop (2 * M + K), (tendsto_order.1 (hη M)).2 (ε / 2)
      (by linarith)] with N hN hηN e he hec
    have : NeZero N := ⟨by omega⟩
    have hlowe := neg_le_of_mem_minMaxBounds Λ plaq g he
    refine ⟨_, mem_minMaxBounds_hamiltonianKS Λ plaq hN hw hg hec hM1.le he, ?_⟩
    have habs : |e| + (Fintype.card P : ℝ) * (g ^ 2)⁻¹ ≤ B := by
      have : |e| ≤ (Fintype.card P : ℝ) * (g ^ 2)⁻¹ + |c| := by
        rw [abs_le]
        constructor <;> linarith [le_abs_self c, neg_abs_le c]
      simp only [B]
      linarith
    have hτ0 := Real.sqrt_nonneg ((c + Fintype.card P * (g ^ 2)⁻¹) /
      (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2)))
    have h8 : 8 * (|e| + (Fintype.card P : ℝ) * (g ^ 2)⁻¹) *
        √((c + Fintype.card P * (g ^ 2)⁻¹) / (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2))) ≤
        8 * B * δ := by
      have := mul_le_mul habs hM2.le hτ0 hB0
      nlinarith
    nlinarith
  · intro hS
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : NeZero N := ⟨hN.ne'⟩
    refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    obtain ⟨s, hs⟩ := exists_card_of_mem_minMaxBounds he
    have hlift : Function.Injective fun (l : E → ZMod N) (e : E) ↦ ((l e).val : ℤ) :=
      fun l l' h ↦ funext fun e ↦ by
        have h' := congrFun h e
        simp only at h'
        exact ZMod.val_injective N (by exact_mod_cast h')
    have hne := minMaxBounds_nonempty (hamiltonianKS Λ plaq g)
      (s := s.image fun (l : E → ZMod N) (e : E) ↦ ((l e).val : ℤ))
      (by rwa [Finset.card_image_of_injective _ hlift])
    rw [hS] at hne
    exact Set.not_nonempty_empty hne


/-- **The large-`N` limit, eigenvalue by eigenvalue**: for every `k` and `ε > 0`, for all large
`N` the `k`-th smallest eigenvalue of `H_N + λ |E|` on `ℓ²(E → ℤ_N)` (the index `n - 1 - k` in
the decreasing order) lies within `ε` of the `k`-th min–max value of `H_KS`. Source:
arXiv:1503.02312, lines 856–866. -/
theorem eventually_abs_eigenvalues_sub_minMaxValue_lt {g : ℝ} (hg : g ≠ 0) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ [NeZero N] (n : ℕ)
      (hn : Module.finrank ℂ (EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))) = n)
      (hk : k < n),
      |(isSymmetric_compressAlong (s := Finset.univ) id
          (isHermitianKernel_hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹
            (coupling N g * Fintype.card E))).eigenvalues hn ⟨n - 1 - k, by omega⟩ -
        minMaxValue (hamiltonianKS Λ plaq g) k| < ε := by
  filter_upwards [(tendsto_minMaxValue_hamiltonianZN Λ plaq hg k).eventually
    (Metric.ball_mem_nhds _ hε)] with N hN _ n hn hk
  rw [← minMaxValue_eq_eigenvalues _ hn hk, ← Real.dist_eq]
  exact hN

end ZNLimit

end LGT
