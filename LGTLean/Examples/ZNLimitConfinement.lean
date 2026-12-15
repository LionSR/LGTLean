/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ZNLimit
import Mathlib.Data.ZMod.ValMinAbs

/-!
# The `ℤ_N` gauge theory as `N → ∞`: confinement to a flux window, uniformly in `N`

`LGTLean.Examples.ZNLimit` compares the `ℤ_N` Hamiltonian `H_N + λ |E|` with `λ = g² / δ²`,
`δ = 2π / N`, and the Kogut–Susskind Hamiltonian `H_KS` of compact QED on a fixed flux window.
The untruncated comparison needs a bound confining the low-energy states of `H_N` to a window
uniformly in `N`, although the electric term `λ (1 - cos(δ m))` of the `ℤ_N` theory is bounded
by `2λ` while `(g²/2) m²` is not. This file proves it.

*The electric term grows off the window, uniformly in `N`.* Write every flux modulo `N` by its
centred representative `m`, `-N/2 < m ≤ N/2` (`ZMod.valMinAbs`). Then `|δ m| ≤ π`, and
`1 - cos x ≥ 2 x² / π²` on `[-π, π]` gives
`λ (1 - cos(δ m)) ≥ (2 g² / π²) m²` (`LGT.ZNLimit.le_coupling_mul_one_sub_cos`): with the
scaling `λ = g² / δ²`, the electric energy of the `ℤ_N` theory is at least `4 / π²` times that
of compact QED, `(g²/2) m²`, for every `N`. Off the window `W_M` of the fluxes whose centred
representatives satisfy `|m_e| ≤ M` (`LGT.ZNLimit.zmodWindow`) it is at least
`(2 g² / π²) (M + 1)²`.

*Low-energy states lie in the window.* On the whole Hilbert space `ℓ²(E → ℤ_N)` of the `ℤ_N`
theory, with no truncation, `H_N + λ |E|` is the electric term, at least
`(2 g² / π²) (M + 1)²` off `W_M` and nonnegative everywhere, plus the plaquette term, of norm at
most `|P| / g²` for `|P|` plaquettes. By the tail bound
`LGT.Perturbation.norm_sub_starProjection_le_of_re_inner_le`, every vector `x` with
`Re ⟨x, (H_N + λ|E|) x⟩ ≤ e ‖x‖²` has
`‖x - P_M x‖ ≤ √((e + |P| / g²) / ((2 g² / π²) (M + 1)²)) ‖x‖`, `P_M` the orthogonal projection
onto the vectors supported on `W_M` (`LGT.ZNLimit.norm_sub_starProjection_zmodWindow_le`): the
weight of a state of energy at most `e` outside the window `|m_e| ≤ M` is `O(1/M)`, with a
constant independent of `N`. The same holds for the span of the eigenvectors of eigenvalue at
most `e` (`LGT.ZNLimit.norm_sub_starProjection_zmodWindow_le_of_mem_span`).

**Scope restriction (confinement only, finite lattice):** the file proves the confinement of the
low-energy states of the untruncated `ℤ_N` theory, uniformly in `N`. It does not prove the
convergence of the low spectrum of `H_N + λ |E|` to that of `H_KS`: comparing the two needs, on
top of the confinement, a variational comparison of operators whose difference is a nonnegative
diagonal operator, small on the window but unbounded (the electric error, at most
`π²/4 - 1` times the `ℤ_N` electric term on centred representatives), and, on the `U(1)` side, a
statement on the infinite-dimensional flux space, where only compressions to growing windows
are available. See `docs/paper-gaps/zcr16_zn_large_n_limit.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 856–866 (`H_N`
"tends to" `eq:abKS` as `N → ∞`) and line 726 (`eq:abKS`).

## Main definitions

* `LGT.ZNLimit.zmodWindow` — the fluxes modulo `N` whose centred representatives lie in
  `[-M, M]`.
* `LGT.ZNLimit.zmodWindowSubspace` — the vectors of `ℓ²(E → ℤ_N)` supported on it.

## Main results

* `LGT.ZNLimit.two_div_pi_sq_mul_sq_le_one_sub_cos` — `2 x² / π² ≤ 1 - cos x` on `[-π, π]`.
* `LGT.ZNLimit.le_coupling_mul_one_sub_cos` — the electric term of one link is at least
  `(2 g² / π²) m²` on the centred representative, for every `N`.
* `LGT.ZNLimit.norm_compress_plaquettes_le` — the plaquette term has norm at most `|P| / g²`.
* `LGT.ZNLimit.norm_sub_starProjection_zmodWindow_le`,
  `LGT.ZNLimit.norm_sub_starProjection_zmodWindow_le_of_mem_span` — **the low-energy states of
  the untruncated `ℤ_N` theory lie in the window, uniformly in `N`**.
-/

namespace LGT

namespace ZNLimit

open AbelianFlux Compression Perturbation Real

open scoped InnerProductSpace

/-! ### The electric term off the window -/

/-- **Jordan's inequality for the cosine**: `2 x² / π² ≤ 1 - cos x` for `|x| ≤ π`. -/
theorem two_div_pi_sq_mul_sq_le_one_sub_cos {x : ℝ} (hx : |x| ≤ π) :
    2 / π ^ 2 * x ^ 2 ≤ 1 - cos x := by
  rw [← cos_abs]
  set y := |x| / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hyπ : y ≤ π / 2 := by rw [hy]; linarith
  have hx2 : x ^ 2 = (2 * y) ^ 2 := by rw [hy, ← sq_abs x]; ring
  have hc : cos |x| = 1 - 2 * sin y ^ 2 := by
    rw [show |x| = 2 * y by rw [hy]; ring, cos_two_mul, cos_sq']
    ring
  have hs := mul_le_sin hy0 hyπ
  have hπ := pi_pos
  rw [hc, hx2]
  have h2 : (2 / π * y) ^ 2 ≤ sin y ^ 2 :=
    pow_le_pow_left₀ (by positivity) hs 2
  have h3 : 2 / π ^ 2 * (2 * y) ^ 2 = 2 * (2 / π * y) ^ 2 := by
    field_simp
  rw [h3]
  linarith

/-- The centred representative of a flux modulo `N` has `|δ m| ≤ π`. -/
theorem abs_mul_valMinAbs_le {N : ℕ} [NeZero N] (a : ZMod N) :
    |2 * π / N * (a.valMinAbs : ℝ)| ≤ π := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h := a.valMinAbs_mem_Ioc
  have h1 : |(a.valMinAbs : ℝ) * 2| ≤ N := by
    rw [abs_le]
    constructor
    · exact_mod_cast h.1.le
    · exact_mod_cast h.2
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / N)]
  rw [abs_mul, abs_two] at h1
  calc 2 * π / N * |(a.valMinAbs : ℝ)| = π / N * (|(a.valMinAbs : ℝ)| * 2) := by ring
    _ ≤ π / N * N := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = π := by field_simp

/-- **The electric term of one `ℤ_N` link grows quadratically, uniformly in `N`**: with
`λ = g² / δ²`, `λ (1 - cos(δ val a)) ≥ (2 g² / π²) m²` for the centred representative `m` of
`a`. -/
theorem le_coupling_mul_one_sub_cos {N : ℕ} [NeZero N] (g : ℝ) (a : ZMod N) :
    2 * g ^ 2 / π ^ 2 * (a.valMinAbs : ℝ) ^ 2 ≤ coupling N g * (1 - cos (2 * π / N * a.val)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcos : cos (2 * π / N * a.val) = cos (2 * π / N * (a.valMinAbs : ℝ)) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs a]
    exact cos_val_intCast _
  rw [hcos]
  have h := two_div_pi_sq_mul_sq_le_one_sub_cos (abs_mul_valMinAbs_le a)
  have hcpl : 0 ≤ coupling N g := by unfold coupling; positivity
  calc 2 * g ^ 2 / π ^ 2 * (a.valMinAbs : ℝ) ^ 2 =
        coupling N g * (2 / π ^ 2 * (2 * π / N * (a.valMinAbs : ℝ)) ^ 2) := by
          unfold coupling
          field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hcpl

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **The `ℤ_N` flux window**: the fluxes modulo `N` whose centred representatives satisfy
`|m_e| ≤ M` on every link. For `2 M < N` it is the reduction modulo `N` of the integer window
`LGT.ZNLimit.window`. -/
def zmodWindow (N M : ℕ) [NeZero N] : Finset (E → ZMod N) :=
  Finset.univ.filter fun l ↦ ∀ e, |(l e).valMinAbs| ≤ M

/-- **The electric term of the `ℤ_N` theory off the window**: a flux outside `W_M` has electric
energy `λ Σ_e (1 - cos(δ l_e))` at least `(2 g² / π²) (M + 1)²`. -/
theorem le_electric_of_notMem_zmodWindow {N M : ℕ} [NeZero N] (g : ℝ) {l : E → ZMod N}
    (hl : l ∉ zmodWindow N M) :
    2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2 ≤
      coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) := by
  simp only [zmodWindow, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
    not_le] at hl
  obtain ⟨e, he⟩ := hl
  have hM : ((M : ℝ) + 1) ^ 2 ≤ ((l e).valMinAbs : ℝ) ^ 2 := by
    rw [← sq_abs ((l e).valMinAbs : ℝ)]
    have : (M : ℤ) + 1 ≤ |(l e).valMinAbs| := he
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) 2
  have hnn : ∀ e', 0 ≤ 1 - cos (2 * π / N * (l e').val) := fun e' ↦ by
    linarith [cos_le_one (2 * π / N * (l e').val)]
  calc 2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2 ≤
        2 * g ^ 2 / π ^ 2 * ((l e).valMinAbs : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ coupling N g * (1 - cos (2 * π / N * (l e).val)) := le_coupling_mul_one_sub_cos g (l e)
    _ ≤ coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) := by
        have hcpl : 0 ≤ coupling N g := by unfold coupling; positivity
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun e' _ ↦ hnn e') (Finset.mem_univ e)) hcpl

/-! ### Operators on the whole flux space -/

section Full

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A shift along a permutation, on the whole space `ℓ²(X)`, moves the coordinates. -/
theorem compress_univ_shiftEnd_apply (σ : X ≃ X) (x : EuclideanSpace ℂ (Finset.univ : Finset X))
    (c' : (Finset.univ : Finset X)) :
    compress Finset.univ (shiftEnd ℂ σ) x c' =
      x ⟨σ.symm c', Finset.mem_univ _⟩ := by
  rw [compress_apply, Finset.sum_eq_single ⟨σ.symm c', Finset.mem_univ _⟩]
  · simp
  · intro c _ hc
    have h : σ c ≠ c' := fun h ↦ hc (Subtype.ext (by rw [← h, Equiv.symm_apply_apply]))
    simp [h]
  · simp

/-- **A shift along a permutation is an isometry of `ℓ²(X)`.** -/
theorem norm_compress_univ_shiftEnd (σ : X ≃ X) (x : EuclideanSpace ℂ (Finset.univ : Finset X)) :
    ‖compress Finset.univ (shiftEnd ℂ σ) x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [compress_univ_shiftEnd_apply]
  exact Fintype.sum_equiv (σ.symm.subtypeEquiv (by simp)) _ _ fun c ↦ rfl

end Full

variable {V : Type*} [Fintype V] [DecidableEq V] (Λ : Lattice V E) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x)

omit [Fintype V] [DecidableEq V] in
/-- **The plaquette term of the `ℤ_N` theory has norm at most `|P| / g²`** on the whole space
`ℓ²(E → ℤ_N)`: each plaquette contributes `-1/(2g²)` times two shifts, each an isometry. -/
theorem norm_compress_plaquettes_le {N : ℕ} [NeZero N] (g : ℝ)
    (x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))) :
    ‖compress Finset.univ (∑ p, ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
        (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow))) x‖ ≤
      Fintype.card P * (g ^ 2)⁻¹ * ‖x‖ := by
  rw [compress_eq_compressAlong, map_sum, LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ p, ‖compressAlong id Finset.univ (((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
      (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow))) x‖ ≤
      (g ^ 2)⁻¹ * ‖x‖ := fun p ↦ by
    set w := reduce E N (plaq p).2.flow
    have hr : ‖compress Finset.univ (raise w) x‖ = ‖x‖ :=
      norm_compress_univ_shiftEnd (Equiv.addRight w) x
    have hl : ‖compress Finset.univ (lower w) x‖ = ‖x‖ :=
      norm_compress_univ_shiftEnd (Equiv.subRight w) x
    rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, norm_smul,
      Complex.norm_real, Real.norm_eq_abs]
    calc |-((g ^ 2)⁻¹ / 2)| * ‖compressAlong id Finset.univ (raise w) x +
          compressAlong id Finset.univ (lower w) x‖
        ≤ (g ^ 2)⁻¹ / 2 * (‖x‖ + ‖x‖) := by
          rw [abs_neg, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
          rw [← compress_eq_compressAlong, ← compress_eq_compressAlong, hr, hl]
      _ = (g ^ 2)⁻¹ * ‖x‖ := by ring
  calc ∑ p, ‖compressAlong id Finset.univ (((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
        (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow))) x‖
      ≤ ∑ _p : P, (g ^ 2)⁻¹ * ‖x‖ := Finset.sum_le_sum fun p _ ↦ h p
    _ = Fintype.card P * (g ^ 2)⁻¹ * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-! ### Confinement -/

open scoped Classical in
/-- The coordinate projection of `ℓ²(E → ℤ_N)` onto the vectors supported on the window. -/
noncomputable def zmodWindowProj (N M : ℕ) [NeZero N] :
    Module.End ℂ (EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))) :=
  compress Finset.univ (diagEnd fun l ↦ if l ∈ zmodWindow N M then 1 else 0)

/-- **The vectors of `ℓ²(E → ℤ_N)` supported on the window `W_M`**, the range of the coordinate
projection. -/
noncomputable def zmodWindowSubspace (N M : ℕ) [NeZero N] :
    Submodule ℂ (EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))) :=
  LinearMap.range (zmodWindowProj (E := E) N M)

/-- **The electric term confines to the window**: `t ‖x - P_M x‖² ≤ Re ⟨x, L x⟩` for the
electric term `L = λ Σ_e (1 - cos(δ E_e))` of the `ℤ_N` theory on `ℓ²(E → ℤ_N)` and
`t = (2 g² / π²) (M + 1)²`. -/
theorem le_re_inner_electric {N M : ℕ} [NeZero N] (g : ℝ)
    (x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))) :
    2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2 *
        ‖x - (zmodWindowSubspace (E := E) N M).starProjection x‖ ^ 2 ≤
      RCLike.re ⟪x, compress Finset.univ (diagEnd fun l : E → ZMod N ↦
        ((coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) : ℝ) : ℂ)) x⟫_ℂ := by
  classical
  set y := zmodWindowProj (E := E) N M x
  have hmin : ‖x - (zmodWindowSubspace (E := E) N M).starProjection x‖ ≤ ‖x - y‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      (⟨y, LinearMap.mem_range_self _ x⟩ : zmodWindowSubspace (E := E) N M)
  have hcoord : 2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2 * ‖x - y‖ ^ 2 ≤
      RCLike.re ⟪x, compress Finset.univ (diagEnd fun l : E → ZMod N ↦
        ((coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) : ℝ) : ℂ)) x⟫_ℂ := by
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    set w := coupling N g * ∑ e, (1 - cos (2 * π / N * ((c : E → ZMod N) e).val))
    have hw : 0 ≤ w := by
      have hcpl : 0 ≤ coupling N g := by unfold coupling; positivity
      exact mul_nonneg hcpl (Finset.sum_nonneg fun e _ ↦ by
        linarith [cos_le_one (2 * π / N * ((c : E → ZMod N) e).val)])
    have hre : RCLike.re ⟪x c, compress Finset.univ (diagEnd fun l : E → ZMod N ↦
        ((coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) : ℝ) : ℂ)) x c⟫_ℂ =
        w * ‖x c‖ ^ 2 := by
      rw [compress_diagEnd_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj']
      simp only [RCLike.re_to_complex, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      rfl
    rw [hre, PiLp.sub_apply]
    have hy : y c = if (c : E → ZMod N) ∈ zmodWindow N M then x c else 0 := by
      simp only [y, zmodWindowProj, compress_diagEnd_apply]
      split_ifs <;> simp
    rw [hy]
    split_ifs with hc
    · rw [sub_self, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg hw (sq_nonneg _)
    · rw [sub_zero]
      exact mul_le_mul_of_nonneg_right (le_electric_of_notMem_zmodWindow g hc) (sq_nonneg _)
  calc 2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2 *
        ‖x - (zmodWindowSubspace (E := E) N M).starProjection x‖ ^ 2
      ≤ 2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2 * ‖x - y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmin 2) (by positivity)
    _ ≤ _ := hcoord

/-- **The low-energy states of the untruncated `ℤ_N` theory lie in the flux window, uniformly in
`N`**: on the whole space `ℓ²(E → ℤ_N)`, with `λ = g² / δ²` and plaquette coupling `1 / g²`, a
vector with `Re ⟨x, (H_N + λ |E|) x⟩ ≤ e ‖x‖²` has
`‖x - P_M x‖ ≤ √((e + |P| / g²) / ((2 g² / π²) (M + 1)²)) ‖x‖`, `P_M` the orthogonal projection
onto the vectors supported on the window `|m_e| ≤ M` of centred representatives. The bound does
not depend on `N`. Source: arXiv:1503.02312, lines 856–866. -/
theorem norm_sub_starProjection_zmodWindow_le {N : ℕ} [NeZero N] (M : ℕ) {g : ℝ} (hg : g ≠ 0)
    {e : ℝ} {x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))}
    (hx : RCLike.re ⟪x, compress Finset.univ (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) x⟫_ℂ ≤ e * ‖x‖ ^ 2) :
    ‖x - (zmodWindowSubspace (E := E) N M).starProjection x‖ ≤
      √((e + Fintype.card P * (g ^ 2)⁻¹) /
        (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2))) * ‖x‖ := by
  have hsplit : compress Finset.univ (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) -
        ((1 : ℝ) : ℂ) • compress Finset.univ (diagEnd fun l : E → ZMod N ↦
          ((coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) : ℝ) : ℂ)) =
      compress Finset.univ (∑ p, ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
        (raise (reduce E N (plaq p).2.flow) + lower (reduce E N (plaq p).2.flow))) := by
    rw [hamiltonianZN_eq, add_right_comm, electricZN_add_smul_one, Complex.ofReal_one, one_smul,
      compress_eq_compressAlong, compress_eq_compressAlong, compress_eq_compressAlong, map_add,
      add_sub_cancel_left]
  refine norm_sub_starProjection_le_of_re_inner_le _ one_pos (by positivity) (fun y ↦ ?_)
    (le_re_inner_electric g) hx
  rw [hsplit]
  exact norm_compress_plaquettes_le Λ plaq g y

/-- **The eigenvectors of low energy of the untruncated `ℤ_N` theory lie in the flux window,
uniformly in `N`**: sort the eigenvalues of `H_N + λ |E|` on `ℓ²(E → ℤ_N)` decreasingly; every
vector in the span of the eigenvectors of the eigenvalues at most the `i`-th has
`‖x - P_M x‖ ≤ √((λ_i + |P| / g²) / ((2 g² / π²) (M + 1)²)) ‖x‖`. -/
theorem norm_sub_starProjection_zmodWindow_le_of_mem_span {N : ℕ} [NeZero N] (M : ℕ) {g : ℝ}
    (hg : g ≠ 0) {n : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))) = n)
    (i : Fin n) {x : EuclideanSpace ℂ (Finset.univ : Finset (E → ZMod N))}
    (hx : x ∈ Submodule.span ℂ ((isSymmetric_compressAlong (s := Finset.univ) id
      (isHermitianKernel_hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹
        (coupling N g * Fintype.card E))).eigenvectorBasis hn '' Set.Ici i)) :
    ‖x - (zmodWindowSubspace (E := E) N M).starProjection x‖ ≤
      √(((isSymmetric_compressAlong (s := Finset.univ) id
        (isHermitianKernel_hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹
          (coupling N g * Fintype.card E))).eigenvalues hn i + Fintype.card P * (g ^ 2)⁻¹) /
        (1 * (2 * g ^ 2 / π ^ 2 * ((M : ℝ) + 1) ^ 2))) * ‖x‖ :=
  norm_sub_starProjection_zmodWindow_le Λ plaq M hg
    (Feshbach.re_inner_apply_le_of_mem_span_Ici _ hn i hx)

end ZNLimit

end LGT
