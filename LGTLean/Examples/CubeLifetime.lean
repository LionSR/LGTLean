/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubePhaseDiagram
import LGTLean.Gauge.Lattices.HypercubicDistance
import LGTLean.Models.PureGauge.WaveNet
import LGTLean.Net.DressedState.GroundState

/-!
# The lifetime of the false vacuum

The theory in two fields of a finite group on the torus `(ℤ/L)^d`, `L = 2 ℓ`, `d ≥ 2`, near the
transition at `h_c` (`LGT.Hypercubic.IsTransition`). On one side of `h_c` most of the links have
`g_e ≠ 1` in the ground state (confinement), on the other side most of them have `g_e = 1` (the
Higgs regime).

* `LGT.Hypercubic.exists_long_lived`: a state near the ground state at a field `h` with a gap `g`,
  on one torus of any size `L`, evolves with a field `h'`, `|h' - h| ≤ η`: the means of local
  observables stay within `C η` of those in the ground state at `h` for all times `t ≤ η ^ (-n)`;
* `LGT.Hypercubic.exists_false_vacuum`: **the false vacuum has a long lifetime**: for every `n`
  there is a number `C` such that for every `0 < η ≤ 1`, `η ≤ 2 h_c`, and every large torus of even
  size there is a unit vector `Φ` with the property: in the evolution at the field `h_c + η / 2`,
  started in `Φ`, the density of the links with `g_e ≠ 1` is at least `1 - ε - C η` for all times
  `t ≤ η ^ (-n)`, although it is at most `ε` in the ground state at this field. The same holds with
  the two sides exchanged.

The numbers `C` depend on `n`, `d`, the couplings, `h_c` and the gap of the transition. They depend
neither on `η` nor on the size of the torus. The size from which on the statement holds depends on
`η`: it is the size from which on there is a gap at the field `h_c ∓ η / 2`.

*Proof.* `H(h_c + η / 2) = H(h_c - η / 2) + η N`, where `N` counts the links with `g_e ≠ 1`. At the
field `h_c - η / 2` there is one ground state with a gap that does not depend on `η`. So
`ManyBody.DressedState.exists_long_lived_state` applies.

**What is not proved.** The lifetime is expected to be larger than every power of `1 / η`: a droplet
of the other phase gains energy only from a size of the order `1 / η` on. A stretched exponential
for perturbations of a gapped Hamiltonian is proved by Yin and Lucas, arXiv:2209.11242 (see
`LGTLean/Net/DressedState/GroundState.lean`); it is not formalized here. There is no upper bound of
the lifetime. The initial state `Φ` is the ground state at `h_c ∓ η / 2`, changed by a quasi-local
unitary operator; nothing is said on the evolution of this ground state itself.
-/

open Finset Function Filter Topology ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT.Hypercubic

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-! ### The Hamiltonian as a sum of local terms -/

section Terms

variable {L : ℕ} [NeZero L] {a b J h : ℝ}

/-- The term of the Hamiltonian at a link. The terms of the plaquettes and of the vertex at the base
point are divided among the `d` links which begin there. -/
def linkTerm (a b J h : ℝ) (y : Link L d) :
    EuclideanSpace ℂ (Link L d → G) →ₗ[ℂ] EuclideanSpace ℂ (Link L d → G) :=
  (a : ℂ) • (LinearMap.id - linkAverage y) + (h : ℂ) • (LinearMap.id - unitPart y) +
    (d : ℂ)⁻¹ • ((b : ℂ) • ∑ q, (LinearMap.id -
      flatPart (hypercubicTorus L d) (hypercubicSquares L d (y.1, q)).2) +
        (J : ℂ) • (LinearMap.id - vertexAverage (hypercubicTorus L d) y.1))

theorem sum_linkTerm (hd : 0 < d) (a b J h : ℝ) : ∑ y : Link L d, linkTerm (G := G) a b J h y =
    twoFieldHamiltonian (hypercubicTorus L d) (hypercubicSquares L d) a b J h := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h1 : ∀ F : (Fin d → ZMod L) →
      (EuclideanSpace ℂ (Link L d → G) →ₗ[ℂ] EuclideanSpace ℂ (Link L d → G)),
      ∑ y : Link L d, (d : ℂ)⁻¹ • F y.1 = ∑ x, F x := fun F ↦ by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    change ∑ _i : Fin d, (d : ℂ)⁻¹ • F x = F x
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ hd0, one_smul]
  simp only [linkTerm]
  rw [sum_add_distrib, h1 fun x ↦ (b : ℂ) • ∑ q, (LinearMap.id -
      flatPart (hypercubicTorus L d) (hypercubicSquares L d (x, q)).2) +
        (J : ℂ) • (LinearMap.id - vertexAverage (hypercubicTorus L d) x),
    sum_add_distrib, sum_add_distrib, ← smul_sum, ← smul_sum, ← smul_sum, ← smul_sum,
    twoFieldHamiltonian, waveHamiltonian, Fintype.sum_prod_type
      (fun p ↦ (LinearMap.id - flatPart (hypercubicTorus L d) (hypercubicSquares L d p).2))]
  abel

theorem isSymmetric_linkTerm (a b J h : ℝ) (y : Link L d) :
    (linkTerm (G := G) a b J h y).IsSymmetric :=
  (((LinearMap.IsSymmetric.id.sub (isSymmetric_linkAverage y)).smul (Complex.conj_ofReal a)).add
    ((LinearMap.IsSymmetric.id.sub (isSymmetric_unitPart y)).smul (Complex.conj_ofReal h))).add
      ((((LinearMap.isSymmetric_sum _ fun _ _ ↦ LinearMap.IsSymmetric.id.sub
        (isSymmetric_flatPart _ _)).smul (Complex.conj_ofReal b)).add
          ((LinearMap.IsSymmetric.id.sub (isSymmetric_vertexAverage _ _)).smul
            (Complex.conj_ofReal J))).smul (by simp))

theorem norm_linkTerm_le (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (y : Link L d) (f : EuclideanSpace ℂ (Link L d → G)) :
    ‖linkTerm a b J h y f‖ ≤ (a + h + (b * Fintype.card (Plane d) + J)) * ‖f‖ := by
  have h1 := norm_id_sub_le (isSymmetric_linkAverage (G := G) y) (linkAverage_linkAverage y) f
  have h2 := norm_id_sub_le (isSymmetric_unitPart (G := G) y) (unitPart_unitPart y) f
  have h3 := norm_id_sub_le (isSymmetric_vertexAverage (G := G) (hypercubicTorus L d) y.1)
    (vertexAverage_vertexAverage _ y.1) f
  have h4 : ‖∑ q, (LinearMap.id - flatPart (hypercubicTorus L d)
      (hypercubicSquares L d (y.1, q)).2 : _ →ₗ[ℂ] _) f‖ ≤ Fintype.card (Plane d) * ‖f‖ := by
    refine (norm_sum_le_of_le _ fun q _ ↦
      norm_id_sub_le (isSymmetric_flatPart _ _) (flatPart_flatPart _ _) f).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have hc : ∀ (c : ℝ), 0 ≤ c → ∀ v : EuclideanSpace ℂ (Link L d → G), ‖(c : ℂ) • v‖ = c * ‖v‖ :=
    fun c hc v ↦ by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  have hd1 : ‖(d : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  simp only [linkTerm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) ((norm_smul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hd1).trans (norm_add_le _ _)))).trans ?_)
  rw [hc a ha, hc h hh, hc b hb, hc J hJ]
  calc _ ≤ a * ‖f‖ + h * ‖f‖ + (b * (Fintype.card (Plane d) * ‖f‖) + J * ‖f‖) := by gcongr
    _ = _ := by ring

omit [Group G] in
/-- The complement of a local operator. -/
private theorem id_sub_mem {P : EuclideanSpace ℂ (Link L d → G) →ₗ[ℂ] _} {S : Finset (Link L d)}
    (hP : P.toContinuousLinearMap ∈ (waveNet G (Link L d)).region S) :
    (LinearMap.id - P).toContinuousLinearMap ∈ (waveNet G (Link L d)).region S := by
  rw [map_sub]
  exact sub_mem (one_mem _) hP

theorem linkTerm_mem (a b J h : ℝ) (y : Link L d) :
    (linkTerm (G := G) a b J h y).toContinuousLinearMap ∈
      (waveNet G (Link L d)).region ((linkGeometry L d).ball y 1) := by
  have h0 : ({y} : Finset (Link L d)) ⊆ (linkGeometry L d).ball y 1 := by
    simp [(linkGeometry L d).refl]
  simp only [linkTerm, map_add, map_smul, map_sum]
  refine add_mem (add_mem (Subalgebra.smul_mem _ ((waveNet G _).mono h0
    (id_sub_mem (linkAverage_mem y))) _) (Subalgebra.smul_mem _ ((waveNet G _).mono h0
      (id_sub_mem (unitPart_mem y))) _)) (Subalgebra.smul_mem _ (add_mem (Subalgebra.smul_mem _
        (sum_mem fun q _ ↦ id_sub_mem (flatPart_mem _ _ fun g g' hg ↦ ?_)) _)
          (Subalgebra.smul_mem _ (id_sub_mem (vertexAverage_mem _ _ fun e he ↦ ?_)) _)) _)
  · exact holonomy_congr_of_linkDist y.1 y.2 _ _ fun e he ↦
      hg e (((linkGeometry L d).mem_ball).2 he)
  · exact ((linkGeometry L d).mem_ball).2 (linkDist_vertex_le y.1 y.2 e he)

omit [Group G] [DecidableEq G] in
theorem isSelfAdjoint_of_isSymmetric {P : EuclideanSpace ℂ (Link L d → G) →ₗ[ℂ]
    EuclideanSpace ℂ (Link L d → G)} (hP : P.IsSymmetric) :
    IsSelfAdjoint P.toContinuousLinearMap :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hP

theorem norm_id_sub_unitPart_le (y : Link L d) :
    ‖(LinearMap.id - unitPart (G := G) y).toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact norm_id_sub_le (isSymmetric_unitPart y) (unitPart_unitPart y) f

end Terms

/-! ### A field with a gap -/

/-- The constant of the lifetime for fields up to `h`. -/
def fieldLifetimeConst (d : ℕ) (a b J h g : ℝ) (n : ℕ) : ℝ :=
  DressedState.lifetimeConst (d * 2 ^ d) d (a + h + (b * Fintype.card (Plane d) + J) + 1) 1 g n

theorem fieldLifetimeConst_nonneg {a b J h g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (n : ℕ) : 0 ≤ fieldLifetimeConst d a b J h g n :=
  DressedState.lifetimeConst_nonneg (by positivity) d (by positivity) 1 g n

/-- **A state near the ground state at a field with a gap** lives for a long time at a field
nearby. -/
theorem exists_long_lived (hd : 0 < d) {L : ℕ} [NeZero L] {a b J h h' hm g η E₀ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hhm : h ≤ hm) (hg : 0 < g) (hη : 0 < η) (hη1 : η ≤ 1)
    (hh' : |h' - h| ≤ η) {f₀ : EuclideanSpace ℂ (Link L d → G)} (hn : ‖f₀‖ = 1)
    (hf₀ : IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f₀)
    (hgap : ∀ f : EuclideanSpace ℂ (Link L d → G), ⟪f₀, f⟫_ℂ = 0 → (E₀ + g) * ‖f‖ ^ 2 ≤
      RCLike.re ⟪f, twoFieldHamiltonian (hypercubicTorus L d) (hypercubicSquares L d)
        a b J h f⟫_ℂ) (n : ℕ) :
    ∃ Φ : EuclideanSpace ℂ (Link L d → G), ‖Φ‖ = 1 ∧
      ∀ ψ : ℝ → EuclideanSpace ℂ (Link L d → G),
      (∀ t, HasDerivAt ψ (-Complex.I • twoFieldHamiltonian (hypercubicTorus L d)
        (hypercubicSquares L d) a b J h' (ψ t)) t) → ψ 0 = Φ →
      ∀ (x : Link L d) (r : ℕ) (X : WaveOp G (Link L d)), IsSelfAdjoint X →
        X ∈ (waveNet G (Link L d)).region ((linkGeometry L d).ball x r) →
          ∀ t : ℝ, 0 ≤ t → η ^ n * t ≤ 1 → ‖⟪ψ t, X (ψ t)⟫_ℂ - ⟪f₀, X f₀⟫_ℂ‖ ≤
            fieldLifetimeConst d a b J hm g n * η * ‖X‖ * (1 + r) ^ (2 * d + 4) := by
  set M := a + hm + (b * Fintype.card (Plane d) + J) + 1 with hM
  have hm0 : 0 ≤ hm := hh.trans hhm
  have hM1 : 1 ≤ M := by
    rw [hM]
    have : 0 ≤ a + hm + (b * Fintype.card (Plane d) + J) := by positivity
    linarith
  set σ := (h' - h) / η with hσ
  have hσ1 : |σ| ≤ 1 := by
    rw [hσ, abs_div, abs_of_pos hη]
    exact div_le_one_of_le₀ hh' hη.le
  have hσh : h' = h + η * σ := by
    rw [hσ]
    field_simp
    ring
  let T : Link L d → WaveOp G (Link L d) := fun y ↦ (linkTerm a b J h y).toContinuousLinearMap
  let N : Link L d → WaveOp G (Link L d) := fun y ↦
    (LinearMap.id - unitPart (G := G) y).toContinuousLinearMap
  have hT : SpectralFlow.IsLocal (waveNet G (Link L d)) (linkGeometry L d) M T := by
    refine ⟨fun y ↦ isSelfAdjoint_of_isSymmetric (isSymmetric_linkTerm a b J h y),
      linkTerm_mem a b J h,
      fun y ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_⟩
    refine (norm_linkTerm_le hd ha hb hJ hh y f).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    rw [hM]
    linarith
  have hW : SpectralFlow.IsLocal (waveNet G (Link L d)) (linkGeometry L d) M fun y ↦ σ • N y := by
    refine ⟨fun y ↦ (IsSelfAdjoint.all σ).smul (isSelfAdjoint_of_isSymmetric
      (LinearMap.IsSymmetric.id.sub (isSymmetric_unitPart y))), fun y ↦ ?_, fun y ↦ ?_⟩
    · rw [← Complex.coe_smul]
      refine Subalgebra.smul_mem _ ((waveNet G _).mono ?_ (id_sub_mem (unitPart_mem y))) _
      simp [(linkGeometry L d).refl]
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ1).trans
        ((norm_id_sub_unitPart_le y).trans hM1)
  have hTs : ∀ f, (∑ y, T y) f = twoFieldHamiltonian (hypercubicTorus L d)
      (hypercubicSquares L d) a b J h f := fun f ↦ by
    rw [← sum_linkTerm hd, _root_.sum_apply, LinearMap.sum_apply]
    rfl
  have hNs : ∀ f, (∑ y, T y + η • ∑ y, σ • N y) f = twoFieldHamiltonian (hypercubicTorus L d)
      (hypercubicSquares L d) a b J h' f := fun f ↦ by
    have h1 : (∑ y, σ • N y) f = (σ : ℂ) • ∑ y, (f - unitPart (G := G) y f) := by
      rw [← smul_sum, ← Complex.coe_smul, _root_.smul_apply,
        _root_.sum_apply]
      rfl
    rw [_root_.add_apply, hTs, ← Complex.coe_smul η (∑ y, σ • N y),
      _root_.smul_apply, h1, hσh]
    simp only [twoFieldHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.sub_apply, LinearMap.id_apply]
    push_cast
    module
  obtain ⟨Φ, hΦ, h1⟩ := DressedState.exists_long_lived_state (Ω := f₀) (E₀ := E₀)
    (by positivity : (0 : ℝ) ≤ d * 2 ^ d) (by linarith : 0 ≤ M) hg hT hW hn
    (by rw [hTs]; exact hf₀.energy) (fun f hf ↦ by rw [hTs]; exact hgap f hf) hη.le hη1 n
  exact ⟨Φ, hΦ, fun ψ hψ ↦ h1 ψ fun t ↦ by rw [hNs]; exact hψ t⟩

/-! ### The density of the links with a value other than one -/

theorem fieldMean_eq {L : ℕ} [NeZero L] {f : EuclideanSpace ℂ (Link L d → G)} (hf : ‖f‖ = 1) :
    ((fieldMean f : ℝ) : ℂ) = (∑ y, ⟪f, (LinearMap.id - unitPart (G := G) y).toContinuousLinearMap
      f⟫_ℂ) / Fintype.card (Link L d) := by
  have h1 : ∀ y, ⟪f, (LinearMap.id - unitPart (G := G) y).toContinuousLinearMap f⟫_ℂ =
      ((‖f‖ ^ 2 - ‖unitPart y f‖ ^ 2 : ℝ) : ℂ) := fun y ↦ by
    change ⟪f, f - unitPart y f⟫_ℂ = _
    rw [inner_sub_right, inner_projection_self (isSymmetric_unitPart y) (unitPart_unitPart y),
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp only [h1]
  rw [fieldMean, fieldForm, hf]
  push_cast
  simp

/-- The change of the density. -/
theorem abs_fieldMean_sub_le (hd : 0 < d) {L : ℕ} [NeZero L]
    {f f' : EuclideanSpace ℂ (Link L d → G)} (hf : ‖f‖ = 1) (hf' : ‖f'‖ = 1) {C : ℝ}
    (h : ∀ y, ‖⟪f, (LinearMap.id - unitPart (G := G) y).toContinuousLinearMap f⟫_ℂ -
      ⟪f', (LinearMap.id - unitPart (G := G) y).toContinuousLinearMap f'⟫_ℂ‖ ≤ C) :
    |fieldMean f - fieldMean f'| ≤ C := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hc : (0 : ℝ) < Fintype.card (Link L d) := Nat.cast_pos.2 Fintype.card_pos
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, fieldMean_eq hf,
    fieldMean_eq hf', ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast,
    div_le_iff₀ hc]
  refine (norm_sum_le_of_le _ fun y _ ↦ h y).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-! ### The false vacuum -/

/-- **The regime of one field at another field**: near a field `h ≠ h_c` the density of the links
with `g_e ≠ 1` keeps its value for a long time. -/
theorem IsTransition.exists_slow_density (hd : 2 ≤ d) {e : ℝ → ℝ} {a b J ε g r h_c : ℝ}
    (H : IsTransition G d e a b J ε g r h_c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hg : 0 < g)
    (n : ℕ) {η h h' : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hh : 0 ≤ h) (hne : h ≠ h_c)
    (hhc : h ≤ h_c + 1) (hh' : |h' - h| ≤ η) :
    ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      ∃ Φ : EuclideanSpace ℂ (Link (2 * ℓ) d → G), ‖Φ‖ = 1 ∧
        ∀ ψ : ℝ → EuclideanSpace ℂ (Link (2 * ℓ) d → G),
        (∀ t, HasDerivAt ψ (-Complex.I • twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
          (hypercubicSquares (2 * ℓ) d) a b J h' (ψ t)) t) → ψ 0 = Φ →
        ∀ t : ℝ, 0 ≤ t → η ^ n * t ≤ 1 →
          (h < h_c → 1 - ε - fieldLifetimeConst d a b J (h_c + 1) g n * η ≤ fieldMean (ψ t)) ∧
          (h_c < h → fieldMean (ψ t) ≤ ε + fieldLifetimeConst d a b J (h_c + 1) g n * η) := by
  obtain ⟨L₁, hL₁⟩ := H.hasGap h hh hne
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 (H.density h hh)
  refine ⟨max L₁ L₂, fun ℓ _ hℓ ↦ ?_⟩
  obtain ⟨E₀, f₀, hn, hf₀, hgap⟩ := (hL₁ ℓ ((le_max_left _ _).trans hℓ)).exists_unit
  have hden := hL₂ (2 * ℓ) ((le_max_right _ _).trans hℓ) E₀ f₀ hf₀
  obtain ⟨Φ, hΦ, h1⟩ := exists_long_lived (by omega) ha hb hJ hh hhc hg hη hη1 hh' hn hf₀ hgap n
  refine ⟨Φ, hΦ, fun ψ hψ h0 t ht htn ↦ ?_⟩
  have hψn : ‖ψ t‖ = 1 := by
    have h2 := DressedState.inner_solution (H := (twoFieldHamiltonian (G := G)
      (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h').toContinuousLinearMap)
      (isSelfAdjoint_of_isSymmetric (isSymmetric_twoFieldHamiltonian _ _ a b J h')) hψ 1 t
    rw [PeriodicAverage.flow_of_commute _ _ _ (Commute.one_left _)] at h2
    change ⟪ψ t, ψ t⟫_ℂ = ⟪ψ 0, ψ 0⟫_ℂ at h2
    rw [h0, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hΦ] at h2
    have h3 : ‖ψ t‖ ^ 2 = 1 := by
      have h4 := congrArg Complex.re h2
      simpa [← Complex.ofReal_pow] using h4
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  have h2 := abs_le.1 (abs_fieldMean_sub_le (by omega) hψn hn
    (C := fieldLifetimeConst d a b J (h_c + 1) g n * η) fun y ↦ by
      have hc0 := fieldLifetimeConst_nonneg (d := d) (g := g) ha hb hJ
        (by linarith [H.pos] : 0 ≤ h_c + 1) n
      refine (h1 ψ hψ h0 y 0 _ (isSelfAdjoint_of_isSymmetric
        (LinearMap.IsSymmetric.id.sub (isSymmetric_unitPart y))) ((waveNet G _).mono ?_
          (id_sub_mem (unitPart_mem y))) t ht htn).trans ?_
      · simp [(linkGeometry (2 * ℓ) d).refl]
      · rw [Nat.cast_zero, add_zero, one_pow, mul_one]
        exact mul_le_of_le_one_right (by positivity) (norm_id_sub_unitPart_le y))
  exact ⟨fun h3 ↦ by linarith [h2.1, (hden.1 h3).2], fun h3 ↦ by linarith [h2.2, (hden.2 h3).2]⟩

/-- **The lifetime of the false vacuum** near the transition, on both sides. -/
theorem exists_false_vacuum (hd : 2 ≤ d) {e : ℝ → ℝ} {a b J ε g r h_c : ℝ}
    (H : IsTransition G d e a b J ε g r h_c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hg : 0 < g)
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → η ≤ 2 * h_c →
    ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      ((∀ (E₀ : ℝ) (f : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
          IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J
            (h_c + η / 2) E₀ f → fieldMean f ≤ ε) ∧
        ∃ Φ : EuclideanSpace ℂ (Link (2 * ℓ) d → G), ‖Φ‖ = 1 ∧
          ∀ ψ : ℝ → EuclideanSpace ℂ (Link (2 * ℓ) d → G),
          (∀ t, HasDerivAt ψ (-Complex.I • twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
            (hypercubicSquares (2 * ℓ) d) a b J (h_c + η / 2) (ψ t)) t) → ψ 0 = Φ →
          ∀ t : ℝ, 0 ≤ t → η ^ n * t ≤ 1 → 1 - ε - C * η ≤ fieldMean (ψ t)) ∧
      ((∀ (E₀ : ℝ) (f : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
          IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J
            (h_c - η / 2) E₀ f → 1 - ε ≤ fieldMean f) ∧
        ∃ Φ : EuclideanSpace ℂ (Link (2 * ℓ) d → G), ‖Φ‖ = 1 ∧
          ∀ ψ : ℝ → EuclideanSpace ℂ (Link (2 * ℓ) d → G),
          (∀ t, HasDerivAt ψ (-Complex.I • twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
            (hypercubicSquares (2 * ℓ) d) a b J (h_c - η / 2) (ψ t)) t) → ψ 0 = Φ →
          ∀ t : ℝ, 0 ≤ t → η ^ n * t ≤ 1 → fieldMean (ψ t) ≤ ε + C * η) := by
  refine ⟨fieldLifetimeConst d a b J (h_c + 1) g n,
    fieldLifetimeConst_nonneg ha hb hJ (by linarith [H.pos]) n, fun η hη hη1 hηc ↦ ?_⟩
  have hm : 0 ≤ h_c - η / 2 := by linarith
  have hp : 0 ≤ h_c + η / 2 := by linarith
  have h1 : |h_c + η / 2 - (h_c - η / 2)| ≤ η := by
    rw [show h_c + η / 2 - (h_c - η / 2) = η by ring, abs_of_pos hη]
  have h2 : |h_c - η / 2 - (h_c + η / 2)| ≤ η := by rwa [abs_sub_comm]
  obtain ⟨L₁, hL₁⟩ := H.exists_slow_density hd ha hb hJ hg n hη hη1 hm (by linarith)
    (by linarith) h1
  obtain ⟨L₂, hL₂⟩ := H.exists_slow_density hd ha hb hJ hg n hη hη1 hp (by linarith)
    (by linarith) h2
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 ((H.density _ hm).and (H.density _ hp))
  refine ⟨max (max L₁ L₂) L₃, fun ℓ _ hℓ ↦ ?_⟩
  simp only [max_le_iff] at hℓ
  obtain ⟨⟨hℓ1, hℓ2⟩, hℓ3⟩ := hℓ
  obtain ⟨d₁, d₂⟩ := hL₃ _ hℓ3
  obtain ⟨Φ₁, hΦ₁, h3⟩ := hL₁ ℓ hℓ1
  obtain ⟨Φ₂, hΦ₂, h4⟩ := hL₂ ℓ hℓ2
  exact ⟨⟨fun E₀ f hf ↦ ((d₂ E₀ f hf).2 (by linarith)).2, Φ₁, hΦ₁,
      fun ψ hψ h0 t ht htn ↦ (h3 ψ hψ h0 t ht htn).1 (by linarith)⟩,
    fun E₀ f hf ↦ ((d₁ E₀ f hf).1 (by linarith)).2, Φ₂, hΦ₂,
      fun ψ hψ h0 t ht htn ↦ (h4 ψ hψ h0 t ht htn).2 (by linarith)⟩

end LGT.Hypercubic

end
