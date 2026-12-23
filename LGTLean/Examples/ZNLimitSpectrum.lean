/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ZNLimitConfinement
import LGTLean.Net.MinMaxValue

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
Rayleigh quotient `Re ⟨x, H x⟩ / ‖x‖²` on the space. It is defined relative to a set of basis
states, the space being of wave functions supported on it: the whole basis `Set.univ` here, the
fluxes of a Gauss law sector in `LGTLean.Examples.ZNLimitGauss`. On a finite set of basis states
it is the `k`-th smallest eigenvalue of the compression
(`LGT.Compression.minMaxValue_eq_eigenvalues`, Courant–Fischer), so for the `ℤ_N` theory it is
the `k`-th eigenvalue of `H_N + λ |E|` on `ℓ²(E → ℤ_N)`.

*The theorem.* For every `k`, the `k`-th eigenvalue of `H_N + λ |E|` on the whole flux space
tends to the `k`-th min–max value of `H_KS` as `N → ∞`
(`LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN`,
`LGT.ZNLimit.eventually_abs_eigenvalues_sub_minMaxValue_lt`). The proof compares Rayleigh
bounds in both directions (`LGT.Compression.tendsto_sInf_of_approx`), for any sets of basis
states of the two theories compatible with reduction modulo `N`
(`LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN_of_compatible`); the whole spaces are one
instance, the Gauss law sectors of `LGTLean.Examples.ZNLimitGauss` another.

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
the convergence of eigenvectors and of the resolvents are not formalized. See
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
  `ℓ²(t)` along a map of basis sets, and its adjoint.
* `LGT.Compression.minMaxBounds`, `LGT.Compression.minMaxValue` — the Rayleigh bounds at level
  `k` and the `k`-th min–max value of an operator on the finitely supported wave functions
  supported on a set of basis states.

## Main results

* `LGT.Compression.inner_embedAlong_compress`, `LGT.Compression.norm_embedAlong` — the embedding
  intertwines the compressions, and is an isometry along an injective map.
* `LGT.Compression.minMaxValue_eq_minMaxValueOn` — these are the min–max values on the span of the
  basis states, in the sense of `ManyBody.minMaxValueOn`.
* `LGT.Compression.exists_of_mem_minMaxBounds`,
  `LGT.Compression.minMaxValue_eq_eigenvalues` — trial spaces on a finite set containing the
  sector, and Courant–Fischer on a finite set of basis states.
* `LGT.Compression.tendsto_sInf_of_approx` — convergence of infima from two-sided approximation.
* `LGT.ZNLimit.exists_mem_minMaxBounds_hamiltonianZN`,
  `LGT.ZNLimit.mem_minMaxBounds_hamiltonianKS` — the comparison of Rayleigh bounds.
* `LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN_of_compatible` — the convergence on compatible
  sets of basis states.
* `LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN`,
  `LGT.ZNLimit.eventually_abs_eigenvalues_sub_minMaxValue_lt` — **the low spectrum of the
  untruncated `ℤ_N` theory converges to that of compact QED**.
-/

namespace LGT

namespace Compression

open scoped InnerProductSpace

section Embed

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- **The embedding along a map of basis sets**: for `ι : X → Y` and finite sets `s` of `X` and
`t` of `Y`, the operator `ℓ²(s) → ℓ²(t)` sending the basis vector `|c⟩` to `|ι c⟩`. When `ι`
maps `s` into `t` and is injective on `s` it is an isometry (`LGT.Compression.norm_embedAlong`),
and when `ι` maps `s` into `t` it intertwines the compression along `ι` with the compression to
`t` (`LGT.Compression.inner_embedAlong_compress`). -/
noncomputable def embedAlong (ι : X → Y) (s : Finset X) (t : Finset Y) :
    EuclideanSpace ℂ s →ₗ[ℂ] EuclideanSpace ℂ t :=
  Matrix.toEuclideanLin (Matrix.of fun (y : t) (c : s) ↦ if ι c = y then (1 : ℂ) else 0)

/-- **The restriction along a map of basis sets**, the adjoint of
`LGT.Compression.embedAlong`: `(Φ z)(c) = z(ι c)` when `ι` maps `s` into `t`. -/
noncomputable def restrictAlong (ι : X → Y) (s : Finset X) (t : Finset Y) :
    EuclideanSpace ℂ t →ₗ[ℂ] EuclideanSpace ℂ s :=
  Matrix.toEuclideanLin (Matrix.of fun (c : s) (y : t) ↦ if ι c = y then (1 : ℂ) else 0)

/-- The coordinates of an embedded vector. -/
theorem embedAlong_apply (ι : X → Y) (s : Finset X) (t : Finset Y) (x : EuclideanSpace ℂ s)
    (y : t) : embedAlong ι s t x y = ∑ c : s, if ι c = y then x c else 0 := by
  simp [embedAlong, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

variable {ι : X → Y} {s : Finset X} {t : Finset Y}

omit [DecidableEq X] in
/-- The coordinates of a restricted vector. -/
theorem restrictAlong_apply (hst : ∀ c ∈ s, ι c ∈ t) (z : EuclideanSpace ℂ t) (c : s) :
    restrictAlong ι s t z c = z ⟨ι c, hst c c.2⟩ := by
  simp only [restrictAlong, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨ι c, hst c c.2⟩]
  · simp
  · intro y _ hy
    rw [ite_eq_right]
    exact fun h ↦ hy (Subtype.ext h.symm)
  · simp

/-- The inner product with an embedded vector. -/
theorem inner_embedAlong (hst : ∀ c ∈ s, ι c ∈ t) (x : EuclideanSpace ℂ s)
    (z : EuclideanSpace ℂ t) : ⟪embedAlong ι s t x, z⟫_ℂ = ⟪x, restrictAlong ι s t z⟫_ℂ := by
  simp only [PiLp.inner_apply, embedAlong_apply, restrictAlong_apply hst, RCLike.inner_apply,
    map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single ⟨ι c, hst c c.2⟩]
  · simp
  · intro y _ hy
    rw [ite_eq_right (fun h ↦ hy (Subtype.ext h.symm)), map_zero, mul_zero]
  · simp

/-- The compression to `t` applied to an embedded vector. -/
theorem compress_embedAlong_apply (hst : ∀ c ∈ s, ι c ∈ t) (T : Module.End ℂ (Y →₀ ℂ))
    (x : EuclideanSpace ℂ s) (y : t) :
    compress t T (embedAlong ι s t x) y = ∑ c : s, T (Finsupp.single (ι c) 1) y * x c := by
  simp only [compress_apply, embedAlong_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single ⟨ι c, hst c c.2⟩]
  · simp
  · intro y' _ hy
    rw [ite_eq_right (fun h ↦ hy (Subtype.ext h.symm)), mul_zero]
  · simp

/-- **The embedding intertwines the compressions**: when `ι` maps `s` into `t`, the quadratic
form of the compression to `t` at an embedded vector is that of the compression along `ι`. No
injectivity is needed. -/
theorem inner_embedAlong_compress (hst : ∀ c ∈ s, ι c ∈ t) (T : Module.End ℂ (Y →₀ ℂ))
    (x : EuclideanSpace ℂ s) :
    ⟪embedAlong ι s t x, compress t T (embedAlong ι s t x)⟫_ℂ =
      ⟪x, compressAlong ι s T x⟫_ℂ := by
  rw [inner_embedAlong hst]
  simp only [PiLp.inner_apply, restrictAlong_apply hst, compress_embedAlong_apply hst,
    compressAlong_apply]

/-- `Φ (J x) = x` when `ι` maps `s` into `t` and is injective on `s`. -/
theorem restrictAlong_embedAlong (hst : ∀ c ∈ s, ι c ∈ t) (hι : Set.InjOn ι s)
    (x : EuclideanSpace ℂ s) : restrictAlong ι s t (embedAlong ι s t x) = x := by
  ext c
  rw [restrictAlong_apply hst, embedAlong_apply, Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    rw [ite_eq_right]
    exact fun h ↦ hc' (Subtype.ext (hι c'.2 c.2 h))
  · simp

/-- **The embedding along a map injective on `s` is an isometry.** -/
theorem norm_embedAlong (hst : ∀ c ∈ s, ι c ∈ t) (hι : Set.InjOn ι s)
    (x : EuclideanSpace ℂ s) : ‖embedAlong ι s t x‖ = ‖x‖ := by
  have h' : ‖embedAlong ι s t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_embedAlong hst,
      restrictAlong_embedAlong hst hι]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

/-- The embedding along a map injective on `s` is injective. -/
theorem embedAlong_injective (hst : ∀ c ∈ s, ι c ∈ t) (hι : Set.InjOn ι s) :
    Function.Injective (embedAlong ι s t) :=
  fun x y h ↦ by rw [← restrictAlong_embedAlong hst hι x, h, restrictAlong_embedAlong hst hι]

/-- **`J (Φ z)` is the coordinate projection of `z` onto `ι(s)`** when `ι` maps `s` into `t` and
is injective on `s`. -/
theorem embedAlong_restrictAlong_apply (hst : ∀ c ∈ s, ι c ∈ t) (hι : Set.InjOn ι s)
    (z : EuclideanSpace ℂ t) (y : t) :
    embedAlong ι s t (restrictAlong ι s t z) y = if (y : Y) ∈ s.image ι then z y else 0 := by
  rw [embedAlong_apply]
  split_ifs with hy
  · obtain ⟨c, hc, hcy⟩ := Finset.mem_image.mp hy
    rw [Finset.sum_eq_single ⟨c, hc⟩]
    · rw [ite_eq_left hcy, restrictAlong_apply hst]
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

/-- **The Rayleigh bounds at level `k` on a set of basis states** `S` (a sector, such as the
fluxes satisfying a Gauss law, or the whole basis `Set.univ`) of an operator `T` on the finitely
supported wave functions `X →₀ ℂ`: the reals `e` for which some `(k + 1)`-dimensional space of
finitely supported wave functions supported on `S` carries `Re ⟨x, T x⟩ ≤ e ‖x‖²`. A
finite-dimensional space of finitely supported wave functions supported on `S` lies in the span
of the basis states of a finite set `s ⊆ S`, and the quadratic form of `T` there is that of its
compression to `ℓ²(s)`; the space is therefore given as a subspace of `ℓ²(s)`. -/
def minMaxBounds (T : Module.End ℂ (X →₀ ℂ)) (S : Set X) (k : ℕ) : Set ℝ :=
  {e | ∃ (s : Finset X) (V : Submodule ℂ (EuclideanSpace ℂ s)), ↑s ⊆ S ∧
    Module.finrank ℂ V = k + 1 ∧ ∀ x ∈ V, RCLike.re ⟪x, compress s T x⟫_ℂ ≤ e * ‖x‖ ^ 2}

/-- **The `k`-th min–max value of an operator on the finitely supported wave functions supported
on a set of basis states `S`** (counting from `k = 0`, the ground energy): the infimum over
`(k + 1)`-dimensional spaces of finitely supported wave functions supported on `S` of the largest
Rayleigh quotient `Re ⟨x, T x⟩ / ‖x‖²` on the space, the Courant–Fischer value `μ_k(T)` of `T` on
the sector `S`; `S = Set.univ` is the whole space. For a finite set `S` it is the `k`-th smallest
eigenvalue of the compression of `T` to `S` (`LGT.Compression.minMaxValue_eq_eigenvalues`). For
an unbounded Hamiltonian such as `H_KS` on `ℓ²(ℤ^E)`, it is the `k`-th min–max value of the
closure of `T` from the finitely supported wave functions, its `k`-th eigenvalue below the
essential spectrum when there is one; this statement is not formalized, the min–max value being
the library's definition of the low spectrum. When `S` has at most `k` elements there is no
Rayleigh bound and the value is `sInf ∅ = 0`. -/
noncomputable def minMaxValue (T : Module.End ℂ (X →₀ ℂ)) (S : Set X) (k : ℕ) : ℝ :=
  sInf (minMaxBounds T S k)

omit [DecidableEq X] in
/-- The inner product of `X →₀ ℂ` against an embedded vector of `ℓ²(s)`. -/
theorem basisInner_embed {s : Finset X} (x : EuclideanSpace ℂ s) (v : X →₀ ℂ) :
    ManyBody.basisInner Finsupp.basisSingleOne (embed s x) v = ∑ c : s, star (x c) * v c := by
  have hs : (Finsupp.basisSingleOne.repr (embed s x)).support ⊆ s := fun m hm ↦ by
    by_contra h
    exact Finsupp.mem_support_iff.mp hm (embed_apply_of_notMem s x h)
  rw [ManyBody.basisInner_eq_sum _ hs, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun c _ ↦ congrArg (star · * v c) (embed_apply_coe s x c)

/-- **The Rayleigh bounds on a set of basis states are those on the subspace it spans**, the wave
functions supported on `S`: `minMaxBounds` is the special case of `ManyBody.minMaxBoundsOn` for a
subspace spanned by basis states. -/
theorem minMaxBounds_eq_minMaxBoundsOn (T : Module.End ℂ (X →₀ ℂ)) (S : Set X) (k : ℕ) :
    minMaxBounds T S k =
      ManyBody.minMaxBoundsOn Finsupp.basisSingleOne T (Finsupp.supported ℂ ℂ S) k := by
  have hform : ∀ (s : Finset X) (x : EuclideanSpace ℂ s),
      ManyBody.basisInner Finsupp.basisSingleOne (embed s x) (T (embed s x)) =
        ⟪x, compress s T x⟫_ℂ := fun s x ↦ by
    rw [basisInner_embed, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [RCLike.inner_apply, mul_comm, compress_apply, apply_embed, Finsupp.finsetSum_apply]
    refine congrArg₂ _ (Finset.sum_congr rfl fun c' _ ↦ ?_) rfl
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have hnorm : ∀ (s : Finset X) (x : EuclideanSpace ℂ s),
      (ManyBody.basisInner Finsupp.basisSingleOne (embed s x) (embed s x)).re = ‖x‖ ^ 2 :=
    fun s x ↦ by
      rw [basisInner_embed, ← inner_self_eq_norm_sq (𝕜 := ℂ), PiLp.inner_apply]
      refine congrArg Complex.re (Finset.sum_congr rfl fun c _ ↦ ?_)
      rw [RCLike.inner_apply, mul_comm, embed_apply_coe]
      rfl
  ext e
  constructor
  · rintro ⟨s, V, hsS, hV, hb⟩
    refine ⟨V.map (embed s), ?_, ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      refine (Finsupp.mem_supported (M := ℂ) ℂ _).mpr fun m hm ↦ hsS ?_
      by_contra h
      exact Finsupp.mem_support_iff.mp hm (embed_apply_of_notMem s x h)
    · rw [← hV]
      exact (Submodule.equivMapOfInjective _ (embed_injective s) V).finrank_eq.symm
    · rintro _ ⟨x, hx, rfl⟩
      rw [hform, hnorm]
      exact hb x hx
  · rintro ⟨W, hWS, hW, hb⟩
    classical
    have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
    obtain ⟨t, ht⟩ := ManyBody.exists_support_repr_subset Finsupp.basisSingleOne W
    set s := t.filter (· ∈ S)
    have hWs : W ≤ LinearMap.range (embed s) := fun v hv ↦ by
      refine ⟨WithLp.toLp 2 fun c ↦ v c, Finsupp.ext fun m ↦ ?_⟩
      by_cases hm : m ∈ s
      · exact embed_apply_coe s _ ⟨m, hm⟩
      · rw [embed_apply_of_notMem s _ hm]
        by_contra h
        have h1 : m ∈ v.support := Finsupp.mem_support_iff.mpr (Ne.symm h)
        exact hm (Finset.mem_filter.mpr ⟨ht v hv h1, hWS hv h1⟩)
    refine ⟨s, W.comap (embed s), fun c hc ↦ (Finset.mem_filter.mp hc).2, ?_, fun x hx ↦ ?_⟩
    · have h := (Submodule.equivMapOfInjective _ (embed_injective s) (W.comap (embed s))).finrank_eq
      rwa [Submodule.map_comap_eq_of_le hWs, hW] at h
    · have h := hb _ hx
      rwa [hform, hnorm] at h

/-- The min–max values on a set of basis states are those on the subspace it spans. -/
theorem minMaxValue_eq_minMaxValueOn (T : Module.End ℂ (X →₀ ℂ)) (S : Set X) (k : ℕ) :
    minMaxValue T S k =
      ManyBody.minMaxValueOn Finsupp.basisSingleOne T (Finsupp.supported ℂ ℂ S) k :=
  congrArg sInf (minMaxBounds_eq_minMaxBoundsOn T S k)

/-- A Rayleigh bound at level `k` needs at least `k + 1` basis states of the sector. -/
theorem exists_card_of_mem_minMaxBounds {T : Module.End ℂ (X →₀ ℂ)} {S : Set X} {k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBounds T S k) : ∃ s : Finset X, ↑s ⊆ S ∧ k + 1 ≤ s.card := by
  obtain ⟨s, V, hsS, hV, -⟩ := he
  refine ⟨s, hsS, ?_⟩
  have h := Submodule.finrank_le V
  rw [finrank_euclideanSpace, Fintype.card_coe] at h
  omega

/-- **There are Rayleigh bounds at level `k`** as soon as the sector has `k + 1` basis states. -/
theorem minMaxBounds_nonempty (T : Module.End ℂ (X →₀ ℂ)) {S : Set X} {k : ℕ} {s : Finset X}
    (hsS : ↑s ⊆ S) (hs : k + 1 ≤ s.card) : (minMaxBounds T S k).Nonempty := by
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hs
  set A := LinearMap.toContinuousLinearMap (compress t T)
  refine ⟨‖A‖, t, ⊤, (Finset.coe_subset.mpr hts).trans hsS, ?_, fun x _ ↦ ?_⟩
  · rw [finrank_top, finrank_euclideanSpace, Fintype.card_coe, ht]
  · calc RCLike.re ⟪x, compress t T x⟫_ℂ ≤ ‖⟪x, compress t T x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
      _ = ‖A‖ * ‖x‖ ^ 2 := by ring

/-- **A Rayleigh bound is realized on any finite set containing the sector**: if `S ⊆ t`, a
Rayleigh bound at level `k` on `S` is carried by a `(k + 1)`-dimensional subspace of `ℓ²(t)`
whose vectors vanish off `S`. -/
theorem exists_of_mem_minMaxBounds {T : Module.End ℂ (X →₀ ℂ)} {S : Set X} {k : ℕ} {e : ℝ}
    (t : Finset X) (hSt : S ⊆ t) (he : e ∈ minMaxBounds T S k) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ t), Module.finrank ℂ W = k + 1 ∧
      (∀ x ∈ W, ∀ c : t, (c : X) ∉ S → x c = 0) ∧
        ∀ x ∈ W, RCLike.re ⟪x, compress t T x⟫_ℂ ≤ e * ‖x‖ ^ 2 := by
  obtain ⟨s, V, hsS, hV, hb⟩ := he
  have hst : ∀ c ∈ s, id c ∈ t := fun c hc ↦ hSt (hsS hc)
  have hinj : Set.InjOn (id : X → X) s := Set.injOn_id _
  refine ⟨V.map (embedAlong id s t), ?_, ?_, ?_⟩
  · rw [← hV]
    exact (Submodule.equivMapOfInjective _ (embedAlong_injective hst hinj) V).finrank_eq.symm
  · rintro _ ⟨x, -, rfl⟩ c hc
    rw [embedAlong_apply]
    refine Finset.sum_eq_zero fun c' _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ?_ hc
    rw [← h]
    exact hsS c'.2
  · rintro _ ⟨x, hx, rfl⟩
    rw [inner_embedAlong_compress hst, norm_embedAlong hst hinj, ← compress_eq_compressAlong]
    exact hb x hx

/-- **Courant–Fischer on a finite set of basis states**: if the compression of `T` to a finite
set `t` is symmetric, of dimension `n`, the `k`-th min–max value of `T` on `t` is its `k`-th
smallest eigenvalue, the eigenvalue of index `n - 1 - k` in the decreasing order. -/
theorem minMaxValue_eq_eigenvalues {T : Module.End ℂ (X →₀ ℂ)} {t : Finset X}
    (hT : (compressAlong id t T).IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ t) = n) {k : ℕ} (hk : k < n) :
    minMaxValue T t k = hT.eigenvalues hn ⟨n - 1 - k, by omega⟩ := by
  set i : Fin n := ⟨n - 1 - k, by omega⟩
  have hlow : ∀ e ∈ minMaxBounds T t k, hT.eigenvalues hn i ≤ e := fun e he ↦ by
    obtain ⟨W, hW, -, hb⟩ := exists_of_mem_minMaxBounds t subset_rfl he
    exact hT.eigenvalue_le_of_trial_subspace hn W e hb i (by rw [hW]; simp only [i]; omega)
  have hmem : hT.eigenvalues hn i ∈ minMaxBounds T t k :=
    ⟨t, Submodule.span ℂ (hT.eigenvectorBasis hn '' Set.Ici i), subset_rfl,
      by rw [Feshbach.finrank_span_eigenvectorBasis_Ici]; simp only [i]; omega,
      fun x hx ↦ Feshbach.re_inner_apply_le_of_mem_span_Ici hT hn i hx⟩
  exact le_antisymm (csInf_le ⟨_, hlow⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)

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

/-- **Restricting to a part of the integer window and embedding back is the projection onto the
window** of centred representatives, on vectors supported on a set `S'` of fluxes modulo `N`:
let `2 M < N`, let `s` be a set of integer fluxes in the window `|l_e| ≤ M` containing every
flux of the window whose reduction lies in `S'`, and let `x` vanish off `S'`. Then restricting
`x` to the reductions of `s` and embedding back is the projection of `x` onto the window
`|m_e| ≤ M`. For `s` the whole window and `S'` everything, no condition remains. -/
theorem embedAlong_restrictAlong_window {N M : ℕ} [NeZero N] (hM : 2 * M < N)
    {S' : Set (E → ZMod N)} {s : Finset (E → ℤ)} (hsw : ∀ l ∈ s, l ∈ window E M)
    (hs : ∀ l ∈ window E M, reduce E N l ∈ S' → l ∈ s)
    {x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))}
    (hx : ∀ c : (Finset.univ : Finset (E → ZMod N)), (c : E → ZMod N) ∉ S' → x c = 0) :
    embedAlong (reduce E N) s Finset.univ (restrictAlong (reduce E N) s Finset.univ x) =
      zmodWindowProj N M x := by
  have hinj := injOn_reduce (s := s) hM fun l hl ↦ mem_window.mp (hsw l hl)
  ext c
  rw [embedAlong_restrictAlong_apply (fun _ _ ↦ Finset.mem_univ _) hinj, zmodWindowProj_apply,
    ← image_reduce_window (E := E) hM]
  by_cases h1 : (c : E → ZMod N) ∈ s.image (reduce E N)
  · rw [ite_eq_left h1, ite_eq_left (Finset.image_subset_image (fun l hl ↦ hsw l hl) h1)]
  · rw [ite_eq_right h1]
    split_ifs with h2
    · obtain ⟨l, hl, hlc⟩ := Finset.mem_image.mp h2
      by_cases hc : (c : E → ZMod N) ∈ S'
      · rw [← hlc] at hc
        exact absurd (Finset.mem_image.mpr ⟨l, hs l hl hc, hlc⟩) h1
      · rw [hx c hc]
    · rfl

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

/-- **The min–max levels of the `ℤ_N` theory are at least `-|P| / g²`**, on every set of basis
states and uniformly in `N`. -/
theorem neg_le_of_mem_minMaxBounds {N : ℕ} [NeZero N] (g : ℝ) {S' : Set (E → ZMod N)} {k : ℕ}
    {e : ℝ} (he : e ∈ minMaxBounds (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) S' k) :
    -(Fintype.card P * (g ^ 2)⁻¹) ≤ e := by
  obtain ⟨W, hW, -, hb⟩ := exists_of_mem_minMaxBounds Finset.univ
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) he
  have hne : W ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hW; omega
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have h := (neg_le_re_inner_hamiltonianZN Λ plaq g x).trans (hb x hxW)
  nlinarith


/-- **A Rayleigh bound of `H_KS` is one of `H_N + λ |E|` up to the electric error**: let sets `S`
of integer fluxes and `S' N` of fluxes modulo `N` be such that reduction modulo `N` maps `S` into
`S' N` (the whole spaces, or the Gauss law sectors). If `e` is a Rayleigh bound of `H_KS` on `S`
at level `k`, realized on integer fluxes with `|l_e| ≤ M`, then for every `N > 2 M + K`, `K` a
bound on the plaquette flows, `e + |E| g² (2π/N)² M⁴ / 24` is a Rayleigh bound of `H_N + λ |E|`
on `S' N` at level `k`. The trial space is carried by reduction modulo `N`
(`LGT.ZNLimit.compressAlong_hamiltonianZN`). -/
theorem exists_mem_minMaxBounds_hamiltonianZN {K : ℕ} (hw : ∀ p e, |(plaq p).2.flow e| ≤ K)
    (g : ℝ) {S : Set (E → ℤ)} {S' : ∀ N : ℕ, Set (E → ZMod N)}
    (hSS : ∀ N, ∀ l ∈ S, reduce E N l ∈ S' N) {k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBounds (hamiltonianKS Λ plaq g) S k) :
    ∃ M : ℕ, ∀ N : ℕ, 2 * M + K < N →
      e + Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24 ∈
        minMaxBounds (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
          ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) (S' N) k := by
  obtain ⟨s, W, hsS, hW, hb⟩ := he
  refine ⟨s.sup fun l ↦ Finset.univ.sup fun e ↦ (l e).natAbs, fun N hN ↦ ?_⟩
  set M := s.sup fun l ↦ Finset.univ.sup fun e ↦ (l e).natAbs
  have : NeZero N := ⟨by omega⟩
  have hs : ∀ l ∈ s, ∀ e, |l e| ≤ M := fun l hl e ↦ by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun e ↦ (l e).natAbs) (Finset.mem_univ e)).trans
      (Finset.le_sup (f := fun l ↦ Finset.univ.sup fun e ↦ (l e).natAbs) hl)
  have hinj := injOn_reduce (s := s) (by omega : 2 * M < N) hs
  have hst : ∀ c ∈ s, reduce E N c ∈ s.image (reduce E N) :=
    fun c hc ↦ Finset.mem_image_of_mem _ hc
  refine ⟨s.image (reduce E N), W.map (embedAlong (reduce E N) s (s.image (reduce E N))),
    fun c hc ↦ ?_, ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    exact hSS N l (hsS hl)
  · rw [← hW]
    exact (Submodule.equivMapOfInjective _ (embedAlong_injective hst hinj) W).finrank_eq.symm
  rintro _ ⟨x, hx, rfl⟩
  rw [inner_embedAlong_compress hst, norm_embedAlong hst hinj,
    compressAlong_hamiltonianZN Λ plaq hN hw g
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
errors**: let `S` be a set of integer fluxes and `S'` one of fluxes modulo `N` such that every
flux of the window `|l_e| ≤ M` whose reduction lies in `S'` lies in `S` (the whole spaces, or the
Gauss law sectors for large `N`). Let `e ≤ c` be a Rayleigh bound of `H_N + λ |E|` on `S'` at
level `k`, let `τ = √((c + |P| / g²) / ((2 g² / π²) (M + 1)²)) ≤ 1/2`, and let `2 M + K < N`,
`K` a bound on the plaquette flows. Then `e + 8 (|e| + |P| / g²) τ + |E| g² (2π/N)² M⁴ / 24` is a
Rayleigh bound of `H_KS` on `S` at level `k`: the trial space, projected onto the window
`|m_e| ≤ M` (`LGT.ZNLimit.re_inner_zmodWindowProj_le`) and lifted to the integer fluxes of `S`,
keeps its dimension, and on the window the two Hamiltonians differ by the electric error
(`LGT.ZNLimit.compressAlong_hamiltonianZN`). -/
theorem mem_minMaxBounds_hamiltonianKS {N M K : ℕ} [NeZero N] (hN : 2 * M + K < N)
    (hw : ∀ p e, |(plaq p).2.flow e| ≤ K) {g : ℝ} (hg : g ≠ 0) {S : Set (E → ℤ)}
    {S' : Set (E → ZMod N)} (hS : ∀ l ∈ window E M, reduce E N l ∈ S' → l ∈ S) {k : ℕ}
    {e c : ℝ} (hec : e ≤ c)
    (hτ : √((c + Fintype.card P * (g ^ 2)⁻¹) /
      (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2))) ≤ 1 / 2)
    (he : e ∈ minMaxBounds (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) S' k) :
    e + 8 * (|e| + Fintype.card P * (g ^ 2)⁻¹) *
        √((c + Fintype.card P * (g ^ 2)⁻¹) / (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2))) +
      Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24 ∈
        minMaxBounds (hamiltonianKS Λ plaq g) S k := by
  classical
  obtain ⟨W, hW, hsupp, hb⟩ := exists_of_mem_minMaxBounds Finset.univ
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) he
  have hM : 2 * M < N := by omega
  set s := (window E M).filter (· ∈ S)
  have hsw : ∀ l ∈ s, l ∈ window E M := fun l hl ↦ (Finset.mem_filter.mp hl).1
  have hs : ∀ l ∈ s, ∀ e, |l e| ≤ M := fun l hl ↦ mem_window.mp (hsw l hl)
  have hinj := injOn_reduce (s := s) hM hs
  have hst : ∀ c ∈ s, reduce E N c ∈ (Finset.univ : Finset (E → ZMod N)) :=
    fun _ _ ↦ Finset.mem_univ _
  set Φ := restrictAlong (reduce E N) s Finset.univ
  have hJΦ : ∀ x ∈ W, embedAlong (reduce E N) s Finset.univ (Φ x) = zmodWindowProj N M x :=
    fun x hx ↦ embedAlong_restrictAlong_window hM hsw
      (fun l hl h ↦ Finset.mem_filter.mpr ⟨hl, hS l hl h⟩) (hsupp x hx)
  refine ⟨s, W.map Φ, fun l hl ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2, ?_, ?_⟩
  · have hinjW : Function.Injective (Φ.domRestrict W) := by
      refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
      have h0 : zmodWindowProj N M (x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))) =
          0 := by
        rw [← hJΦ x x.2, show Φ x = 0 from hx, map_zero]
      have h2 := (re_inner_zmodWindowProj_le Λ plaq M hg hec hτ (hb x x.2)).1
      rw [h0, norm_zero, mul_zero] at h2
      exact Subtype.ext (norm_le_zero_iff.mp h2)
    rw [← hW, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hinjW
  rintro _ ⟨x, hx, rfl⟩
  have hK := (re_inner_zmodWindowProj_le Λ plaq M hg hec hτ (hb x hx)).2
  have hnorm : ‖Φ x‖ = ‖zmodWindowProj N M x‖ := by rw [← hJΦ x hx, norm_embedAlong hst hinj]
  have hform := inner_embedAlong_compress hst
    (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) (Φ x)
  rw [hJΦ x hx, compressAlong_hamiltonianZN Λ plaq hN hw g (coupling N g) hs, LinearMap.sub_apply,
    inner_sub_right] at hform
  have hre := congrArg RCLike.re hform
  rw [map_sub] at hre
  have hD := norm_compress_diagEnd_le (s := s)
    (f := fun l ↦ (electricError N g (coupling N g) l : ℂ))
    (η := Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24) (by positivity) (fun l hl ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_electricError_le (N := N) (by omega) g (hs l hl)) (Φ x)
  have h1 := RCLike.abs_re_le_norm (⟪Φ x, compress s (diagEnd fun l ↦
    (electricError N g (coupling N g) l : ℂ)) (Φ x)⟫_ℂ)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (Φ x)
    (compress s (diagEnd fun l ↦ (electricError N g (coupling N g) l : ℂ)) (Φ x))
  have h3 := mul_le_mul_of_nonneg_left hD (norm_nonneg (Φ x))
  rw [abs_le] at h1
  have hlow : RCLike.re ⟪Φ x, compress s (diagEnd fun l ↦
        (electricError N g (coupling N g) l : ℂ)) (Φ x)⟫_ℂ ≤
      Fintype.card E * g ^ 2 * (2 * π / N) ^ 2 * M ^ 4 / 24 * ‖Φ x‖ ^ 2 := by
    linarith
  rw [hnorm] at hlow ⊢
  linarith


/-- **The large-`N` limit of the low spectrum on compatible sets of basis states**: let `S` be a
set of integer fluxes and `S' N` sets of fluxes modulo `N` such that reduction modulo `N` maps
`S` into `S' N`, and such that for every window `|l_e| ≤ M`, for all large `N`, a flux of the
window whose reduction lies in `S' N` lies in `S`; and let `S' N` have eventually at most `k`
states when `S` has at most `k`. Then, with `λ = g² / δ²`, `δ = 2π / N`, and plaquette coupling
`1 / g²`, the `k`-th min–max value of `H_N + λ |E|` on `S' N` tends to the `k`-th min–max value
of `H_KS` on `S` as `N → ∞`. The whole spaces (`LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN`)
and the Gauss law sectors are instances. Source: arXiv:1503.02312, lines 856–866. -/
theorem tendsto_minMaxValue_hamiltonianZN_of_compatible {g : ℝ} (hg : g ≠ 0) (k : ℕ)
    {S : Set (E → ℤ)} {S' : ∀ N : ℕ, Set (E → ZMod N)} (hSS : ∀ N, ∀ l ∈ S, reduce E N l ∈ S' N)
    (hS : ∀ M : ℕ, ∀ᶠ N in atTop, ∀ l ∈ window E M, reduce E N l ∈ S' N → l ∈ S)
    (hempty : minMaxBounds (hamiltonianKS Λ plaq g) S k = ∅ → ∀ᶠ N in atTop,
      minMaxBounds (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) (S' N) k = ∅) :
    Tendsto (fun N : ℕ ↦ minMaxValue (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) (S' N) k) atTop
      (𝓝 (minMaxValue (hamiltonianKS Λ plaq g) S k)) := by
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
    obtain ⟨M, hM⟩ := exists_mem_minMaxBounds_hamiltonianZN Λ plaq hw g hSS he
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
      (by linarith), hS M] with N hN hηN hSN e he hec
    have : NeZero N := ⟨by omega⟩
    have hlowe := neg_le_of_mem_minMaxBounds Λ plaq g he
    refine ⟨_, mem_minMaxBounds_hamiltonianKS Λ plaq hN hw hg hSN hec hM1.le he, ?_⟩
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
  · exact hempty


/-- **The large-`N` limit of the low spectrum of the untruncated `ℤ_N` theory**: on a finite
lattice with plaquette loops `plaq p`, with `λ = g² / δ²`, `δ = 2π / N`, and plaquette coupling
`1 / g²`, the `k`-th min–max value of `H_N + λ |E|` on the whole flux space `ℓ²(E → ℤ_N)`, its
`k`-th smallest eigenvalue (`LGT.Compression.minMaxValue_eq_eigenvalues`), tends as `N → ∞` to
the `k`-th min–max value of the Kogut–Susskind Hamiltonian `H_KS` of compact QED over the
finitely supported wave functions of the integer fluxes, for every `k`. Source:
arXiv:1503.02312, lines 856–866 (`H_N` "tends to" `eq:abKS` as `N → ∞`) and line 726. -/
theorem tendsto_minMaxValue_hamiltonianZN {g : ℝ} (hg : g ≠ 0) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ minMaxValue (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) Set.univ k) atTop
      (𝓝 (minMaxValue (hamiltonianKS Λ plaq g) Set.univ k)) := by
  refine tendsto_minMaxValue_hamiltonianZN_of_compatible Λ plaq hg k (S' := fun _ ↦ Set.univ)
    (fun _ _ _ ↦ Set.mem_univ _) (fun _ ↦ Eventually.of_forall fun _ _ _ _ ↦ Set.mem_univ _)
    fun hS ↦ ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : NeZero N := ⟨hN.ne'⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  obtain ⟨s, -, hs⟩ := exists_card_of_mem_minMaxBounds he
  have hlift : Function.Injective fun (l : E → ZMod N) (e : E) ↦ ((l e).val : ℤ) :=
    fun l l' h ↦ funext fun e ↦ by
      have h' := congrFun h e
      simp only at h'
      exact ZMod.val_injective N (by exact_mod_cast h')
  have hne := minMaxBounds_nonempty (hamiltonianKS Λ plaq g) (S := Set.univ)
    (s := s.image fun (l : E → ZMod N) (e : E) ↦ ((l e).val : ℤ)) (Set.subset_univ _)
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
        minMaxValue (hamiltonianKS Λ plaq g) Set.univ k| < ε := by
  filter_upwards [(tendsto_minMaxValue_hamiltonianZN Λ plaq hg k).eventually
    (Metric.ball_mem_nhds _ hε)] with N hN _ n hn hk
  have h := minMaxValue_eq_eigenvalues (isSymmetric_compressAlong (s := Finset.univ) id
    (isHermitianKernel_hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹
      (coupling N g * Fintype.card E))) hn hk
  rw [Finset.coe_univ] at h
  rw [← h, ← Real.dist_eq]
  exact hN

end ZNLimit

end LGT
