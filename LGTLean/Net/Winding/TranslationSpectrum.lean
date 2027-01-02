/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Angular
import LGTLean.Net.Winding.Spectrum

/-!
# Eigenstates with prescribed momentum in a twisted spin system

Let `H` be a Hamiltonian on `ℓ²(Ω)`, `Ω` a finite set of spin configurations, with simple ground
state `ψ` and energy `E` (`LGT.Winding.IsFlipHamiltonian`), and let `H` commute with a translation
`T`, `ψ ∘ T = ψ`. Let `f` be a function with `f ∘ T = z f`, `z ≠ 1`, and
`b flipForm ψ τ f ≤ u ‖f ψ‖²`. Minimizing the energy among the vectors `v` with `v ∘ T = z v`
gives a normalized eigenvector of `H` in this space with energy in `(E, E + u]`; the energy is
greater than `E` since the ground state is simple and has eigenvalue one under `T`.

Now let `T^L` be the global spin flip `U`, `|z| = 1`, `z^L = -1` and `M |z - 1| < 2`, and let
`‖f ψ‖² ≥ d` and `∑_{a,x} |ψ(x)|² |f(τ_a x) - f(x)|² ≤ e`. Applying the first statement to the
functions `|f| (f/|f|)^{2i}`, `i = 1, …, M` (`LGT.Winding.angularPower`), we obtain orthonormal
eigenvectors `v_i`, invariant under `U`, with the distinct translation eigenvalues `z^{2i} ≠ 1`
and energies

`E < l_i ≤ E + 4 b i² e / d`.

If `H` also commutes with a second translation `S` and `f ∘ S = w f`, the `v_i` can be chosen with
eigenvalues `w^{2i}` under `S`.

## Main definitions

* `LGT.Winding.translationSpace`: the eigenspaces of a translation.

## Main results

* `LGT.Winding.IsFlipHamiltonian.exists_momentum_state`: one eigenvector at a given momentum.
* `LGT.Winding.IsFlipHamiltonian.exists_angular_tower`,
  `LGT.Winding.IsFlipHamiltonian.exists_angular_pair`: the `M` eigenvectors, for one and for two
  translations.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT.Winding

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω} {τ : ι → Ω → Ω}
  {H : Module.End ℂ (EuclideanSpace ℂ Ω)} {b E u : ℝ} {T : Equiv.Perm Ω}
  {f : Ω → ℂ} {z : ℂ}

/-- Two vectors with different eigenvalues under the permutation `T`, one of them of modulus one,
are orthogonal. -/
theorem perm_orthogonal {v w : EuclideanSpace ℂ Ω} {t : ℂ}
    (hv : ∀ x, v (T x) = z * v x) (hw : ∀ x, w (T x) = t * w x)
    (hz : ‖z‖ = 1) (hne : z ≠ t) : ⟪v, w⟫_ℂ = 0 := by
  let c : EuclideanSpace ℂ Ω := WithLp.toLp 2 fun _ ↦ 1
  have he (y : EuclideanSpace ℂ Ω) : trial c y.ofLp = y := by
    ext x
    simp [trial, c]
  have h := inner_trial_eq_zero (ψ := c) (T := T) (fun _ ↦ rfl) hv hw hz hne
  rwa [he, he] at h

/-- The space of the vectors `y ∈ ℓ²(Ω)` with `y(T x) = z y(x)` for all `x`. -/
def translationSpace (T : Equiv.Perm Ω) (z : ℂ) : Submodule ℂ (EuclideanSpace ℂ Ω) :=
    { carrier := {y | ∀ x, y (T x) = z * y x}
      add_mem' := fun {y w} hy hw x ↦ by
        change ∀ x, y (T x) = z * y x at hy
        change ∀ x, w (T x) = z * w x at hw
        simp [hy, hw, mul_add]
      zero_mem' := by simp
      smul_mem' := fun c y hy x ↦ by
        change ∀ x, y (T x) = z * y x at hy
        simp [hy, mul_left_comm c] }

omit [Fintype Ω] in
theorem translationSpace_mem {y : EuclideanSpace ℂ Ω} :
    y ∈ translationSpace T z ↔ ∀ x, y (T x) = z * y x := Iff.rfl

/-- Let `V` be a subspace invariant under `H` on which `T` acts as `z ≠ 1`, and let `f ψ ∈ V` be
nonzero with `b flipForm ψ τ f ≤ u ‖f ψ‖²`. Then `V` contains a normalized eigenvector of `H` with
energy in `(E, E + u]`. -/
theorem IsFlipHamiltonian.exists_state_in (A : IsFlipHamiltonian H ψ U τ b E)
    (hT : ∀ x, ψ (T x) = ψ x) (hz : z ≠ 1)
    (V : Submodule ℂ (EuclideanSpace ℂ Ω)) (hV : ∀ y ∈ V, H y ∈ V)
    (hzV : V ≤ translationSpace T z) (hf : trial ψ f ∈ V)
    (hn : 0 < ‖trial ψ f‖ ^ 2)
    (he : b * flipForm ψ τ f ≤ u * ‖trial ψ f‖ ^ 2) :
    ∃ (y : EuclideanSpace ℂ Ω) (e : ℝ),
      ‖y‖ = 1 ∧ y ∈ V ∧ E < e ∧ e ≤ E + u ∧ H y = (e : ℂ) • y := by
  have hR := A.symmetric.restrict_invariant hV
  let n := Module.finrank ℂ V
  let w : OrthonormalBasis (Fin n) ℂ V := hR.eigenvectorBasis rfl
  let e : Fin n → ℝ := hR.eigenvalues rfl
  have heig (i) : H (w i) = (e i : ℂ) • (w i : EuclideanSpace ℂ Ω) :=
    congrArg (fun y : V ↦ (y : EuclideanSpace ℂ Ω)) (hR.apply_eigenvectorBasis rfl i)
  let x : V := ⟨trial ψ f, hf⟩
  have hx : 0 < ‖x‖ ^ 2 := hn
  have hne : ∃ i, ⟪w i, x⟫_ℂ ≠ 0 := by
    by_contra! h
    rw [← w.sum_sq_norm_inner_right x] at hx
    simp [h] at hx
  let _ : Nonempty (Fin n) := ⟨hne.choose⟩
  obtain ⟨j, hj⟩ := Finite.exists_min e
  have hy : (w j : EuclideanSpace ℂ Ω) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [show ‖(w j : EuclideanSpace ℂ Ω)‖ = 1 from w.norm_eq_one j]; simp)
  have he' : e j ≠ E := by
    intro h
    have hh := heig j
    rw [h] at hh
    obtain ⟨c, hc⟩ := A.simple _ hh
    have hw : ∀ t, (w j : EuclideanSpace ℂ Ω) (T t) = z * (w j : EuclideanSpace ℂ Ω) t :=
      hzV (w j).property
    apply hy
    ext t
    have h₁ : (w j : EuclideanSpace ℂ Ω) (T t) = (w j : EuclideanSpace ℂ Ω) t := by
      rw [hc, PiLp.smul_apply, PiLp.smul_apply, hT]
    exact (mul_eq_zero.mp (show (z - 1) * (w j : EuclideanSpace ℂ Ω) t = 0 by
      rw [sub_mul, one_mul, ← hw, h₁, sub_self])).resolve_left (sub_ne_zero.mpr hz)
  refine ⟨w j, e j, w.norm_eq_one j, (w j).property,
    lt_of_le_of_ne (A.minimum _ _ hy (heig j)) he'.symm, ?_, heig j⟩
  apply (mul_le_mul_iff_left₀ hn).mp
  calc
    _ = ∑ i, e j * ‖⟪w i, x⟫_ℂ‖ ^ 2 := by rw [← mul_sum, w.sum_sq_norm_inner_right]; rfl
    _ ≤ ∑ i, e i * ‖⟪w i, x⟫_ℂ‖ ^ 2 :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hj i) (sq_nonneg _)
    _ = (⟪trial ψ f, H (trial ψ f)⟫_ℂ).re :=
      (spectral_expectation hR w e (hR.apply_eigenvectorBasis rfl) x).symm
    _ ≤ _ := by linarith only [A.form f, he]

/-- Let `H` preserve the vectors with eigenvalue `z ≠ 1` under `T`, and let `f ∘ T = z f`,
`f ψ ≠ 0` and `b flipForm ψ τ f ≤ u ‖f ψ‖²`. Then `H` has a normalized eigenvector with eigenvalue
`z` under `T` and energy in `(E, E + u]`. -/
theorem IsFlipHamiltonian.exists_momentum_state
    (A : IsFlipHamiltonian H ψ U τ b E)
    (hT : ∀ x, ψ (T x) = ψ x)
    (hH : ∀ y : EuclideanSpace ℂ Ω, (∀ x, y (T x) = z * y x) →
      ∀ x, H y (T x) = z * H y x)
    (hz : z ≠ 1) (hf : ∀ x, f (T x) = z * f x)
    (hn : 0 < ‖trial ψ f‖ ^ 2)
    (he : b * flipForm ψ τ f ≤ u * ‖trial ψ f‖ ^ 2) :
    ∃ (y : EuclideanSpace ℂ Ω) (e : ℝ),
      ‖y‖ = 1 ∧ (∀ x, y (T x) = z * y x) ∧ E < e ∧ e ≤ E + u ∧ H y = (e : ℂ) • y := by
  exact A.exists_state_in hT hz (translationSpace T z) hH le_rfl
    (fun t ↦ by simp [hf, hT, mul_assoc]) hn he

/-- If `v ∘ T = z v`, then `v ∘ T^m = z^m v`. -/
omit [Fintype Ω] in
theorem perm_iterate {v : Ω → ℂ} (hv : ∀ x, v (T x) = z * v x) (m : ℕ) (x : Ω) :
    v (T^[m] x) = z ^ m * v x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', hv, ih, pow_succ', mul_assoc]

/-- Let `T^L = U`, `|z| = |w| = 1`, `z^L = -1`, `M |z - 1| < 2`, and let `f` have the eigenvalues
`z` under `T` and `w` under `S`, with `‖f ψ‖² ≥ d > 0` and
`∑_{a,x} |ψ(x)|² |f(τ_a x) - f(x)|² ≤ e`. Then for `i = 1, …, M` there are orthonormal
eigenvectors of `H`, invariant under `U`, with energies in `(E, E + 4 b i² e / d]`, with the
distinct eigenvalues `z^{2i} ≠ 1` under `T` and the eigenvalues `w^{2i}` under `S`. -/
theorem IsFlipHamiltonian.exists_angular_pair
    (A : IsFlipHamiltonian H ψ U τ b E)
    {L M : ℕ} {d e : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (he : 0 ≤ e)
    (hL : 0 < L) (hT : ∀ x, ψ (T x) = ψ x) (ht : ∀ x, T^[L] x = U x)
    (hH : ∀ (t : ℂ) (y : EuclideanSpace ℂ Ω), (∀ x, y (T x) = t * y x) →
      ∀ x, H y (T x) = t * H y x)
    {S : Equiv.Perm Ω} (hS : ∀ x, ψ (S x) = ψ x)
    (hHS : ∀ (t : ℂ) (y : EuclideanSpace ℂ Ω), (∀ x, y (S x) = t * y x) →
      ∀ x, H y (S x) = t * H y x)
    (hτ : ∀ a, Function.Involutive (τ a))
    (hz : ‖z‖ = 1) (hzL : z ^ L = -1) (hM : (M : ℝ) * ‖z - 1‖ < 2)
    (hf : ∀ x, f (T x) = z * f x)
    {w : ℂ} (hw : ‖w‖ = 1) (hg : ∀ x, f (S x) = w * f x)
    (hm : d ≤ ‖trial ψ f‖ ^ 2)
    (hvar : ∑ a, ∑ x, ‖ψ x‖ ^ 2 * ‖f (τ a x) - f x‖ ^ 2 ≤ e) :
    ∃ (v : Fin M → EuclideanSpace ℂ Ω) (l : Fin M → ℝ),
      Orthonormal ℂ v ∧
      Function.Injective (fun i : Fin M ↦ z ^ (2 * (i.val + 1))) ∧
      ∀ i, (∀ x, v i (U x) = v i x) ∧ E < l i ∧
        l i ≤ E + 4 * b * (i.val + 1 : ℝ) ^ 2 * e / d ∧
        H (v i) = (l i : ℂ) • v i ∧ z ^ (2 * (i.val + 1)) ≠ 1 ∧
        (∀ x, v i (T x) = z ^ (2 * (i.val + 1)) * v i x) ∧
        ∀ x, v i (S x) = w ^ (2 * (i.val + 1)) * v i x := by
  obtain ⟨k, _, _, hk, hroot⟩ := exists_period hL hz hzL
    (by positivity : 0 ≤ (M : ℝ) / 2) (by linarith only [hM])
  have hk' : M < k := by exact_mod_cast (show (M : ℝ) < k by linarith only [hk])
  let m (i : Fin M) := 2 * (i.val + 1)
  have heig (i : Fin M) : z ^ m i ≠ 1 := by
    rw [show m i = _ from rfl, pow_mul]
    exact hroot.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hinj : Function.Injective (fun i : Fin M ↦ z ^ m i) := by
    intro i j hij
    simp only [m, pow_mul] at hij
    exact Fin.ext (Nat.succ.inj (hroot.pow_inj (by omega) (by omega) hij))
  let V (i : Fin M) := translationSpace T (z ^ m i) ⊓ translationSpace S (w ^ m i)
  have hv (i : Fin M) :
      ∃ (v : EuclideanSpace ℂ Ω) (l : ℝ),
        ‖v‖ = 1 ∧ v ∈ V i ∧ E < l ∧
        l ≤ E + 4 * b * (i.val + 1 : ℝ) ^ 2 * e / d ∧ H v = (l : ℂ) • v := by
    have hV : ∀ y ∈ V i, H y ∈ V i := fun y hy ↦ ⟨hH _ y hy.1, hHS _ y hy.2⟩
    refine A.exists_state_in hT (heig i) (V i) hV inf_le_left
      (f := angularPower (m i) ∘ f) ⟨?_, ?_⟩ ?_ ?_
    · intro x
      simp [hf, hT, angularPower_rotate hz, mul_assoc]
    · intro x
      simp [hg, hS, angularPower_rotate hw, mul_assoc]
    · rw [norm_trial_angularPower]
      exact hd.trans_le hm
    rw [norm_trial_angularPower]
    have hi : 0 < m i := by unfold m; positivity
    calc
      _ ≤ b * ((m i : ℝ) ^ 2 * e) := mul_le_mul_of_nonneg_left (flipForm_angularPower hτ hvar hi) hb
      _ = 4 * b * (i.val + 1 : ℝ) ^ 2 * e / d * d := by
        unfold m
        push_cast
        field_simp
        ring
      _ ≤ _ := by gcongr
  choose v l hv htv hl hl' hE using hv
  have htv' (i) := translationSpace_mem.mp (htv i).1
  refine ⟨v, l, ⟨hv, fun i j hij ↦ perm_orthogonal (htv' i) (htv' j)
    (by rw [norm_pow, hz, one_pow]) (hinj.ne hij)⟩, hinj, fun i ↦
    ⟨?_, hl i, hl' i, hE i, heig i, htv' i, (htv i).2⟩⟩
  intro x
  have hh : (z ^ m i) ^ L = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hzL]
    simp [m, pow_mul]
  rw [← ht, perm_iterate (htv' i), hh, one_mul]

/-- Let `T^L = U`, `|z| = 1`, `z^L = -1`, `M |z - 1| < 2`, and let `f ∘ T = z f` with
`‖f ψ‖² ≥ d > 0` and `∑_{a,x} |ψ(x)|² |f(τ_a x) - f(x)|² ≤ e`. Then for `i = 1, …, M` there are
orthonormal eigenvectors of `H`, invariant under `U`, with energies in `(E, E + 4 b i² e / d]` and
with the distinct eigenvalues `z^{2i} ≠ 1` under `T`. -/
theorem IsFlipHamiltonian.exists_angular_tower
    (A : IsFlipHamiltonian H ψ U τ b E)
    {L M : ℕ} {d e : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (he : 0 ≤ e)
    (hL : 0 < L) (hT : ∀ x, ψ (T x) = ψ x) (ht : ∀ x, T^[L] x = U x)
    (hH : ∀ (t : ℂ) (y : EuclideanSpace ℂ Ω), (∀ x, y (T x) = t * y x) →
      ∀ x, H y (T x) = t * H y x)
    (hτ : ∀ a, Function.Involutive (τ a))
    (hz : ‖z‖ = 1) (hzL : z ^ L = -1) (hM : (M : ℝ) * ‖z - 1‖ < 2)
    (hf : ∀ x, f (T x) = z * f x)
    (hm : d ≤ ‖trial ψ f‖ ^ 2)
    (hvar : ∑ a, ∑ x, ‖ψ x‖ ^ 2 * ‖f (τ a x) - f x‖ ^ 2 ≤ e) :
    ∃ (v : Fin M → EuclideanSpace ℂ Ω) (l : Fin M → ℝ),
      Orthonormal ℂ v ∧
      Function.Injective (fun i : Fin M ↦ z ^ (2 * (i.val + 1))) ∧
      ∀ i, (∀ x, v i (U x) = v i x) ∧ E < l i ∧
        l i ≤ E + 4 * b * (i.val + 1 : ℝ) ^ 2 * e / d ∧
        H (v i) = (l i : ℂ) • v i ∧ z ^ (2 * (i.val + 1)) ≠ 1 ∧
        ∀ x, v i (T x) = z ^ (2 * (i.val + 1)) * v i x := by
  obtain ⟨v, l, ho, hinj, hv⟩ := A.exists_angular_pair hb hd he hL hT ht hH hT hH hτ
    hz hzL hM hf hz hf hm hvar
  refine ⟨v, l, ho, hinj, fun i ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := hv i
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

end LGT.Winding
