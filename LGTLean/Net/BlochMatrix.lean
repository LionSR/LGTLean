/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlochWave
import LGTLean.Net.LaplaceResolvent
import LGTLean.Net.SingularPath

/-!
# A band of energies from the Bloch matrices of a frame

Let `Λ` be an additive group, the translations of a lattice, and `Q` a finite set, the cell. Let
`x_{q,v}` be vectors in the domain of the generator `H` of a unitary group whose inner products and
matrix elements of `H` are invariant under the translations and decay exponentially, with
`m² Σ |c_l|² ≤ ‖Σ c_l x_l‖²` for finite sums and with `H x_l` in the closed span of the `x_l`. No
orthogonality is assumed. For a homomorphism `ϑ : Λ → ℝ` and a number `E` let

`M(s)_{q q'} = Σ_v ⟪x_{q,0}, (H - E) x_{q',v}⟫ e^{i s ϑ(v)}`,

the matrix of `H - E` at the momentum `s ϑ` (`ManyBody.frameBlochMatrix`). **If `M(0)` has a
positive direction and `M(1)` has none, then `E` is in the spectrum of `H`**
(`ManyBody.mem_spectrumSet_of_frameBlochMatrix`): `M(s)` is singular for some `s` between, and a
zero vector gives a plane wave with the energy `E`. So the spectrum contains an interval as soon as
the largest eigenvalue depends on the momentum.
-/

open Filter Topology
open scoped ComplexOrder InnerProductSpace Matrix

noncomputable section

namespace ManyBody

variable {Λ Q : Type*} [AddCommGroup Λ]

/-- The plane wave `e^{i s ϑ(v)}`. -/
def planeWave (ϑ : Λ →+ ℝ) (s : ℝ) (v : Λ) : ℂ := Complex.exp (((s * ϑ v : ℝ) : ℂ) * Complex.I)

theorem norm_planeWave (ϑ : Λ →+ ℝ) (s : ℝ) (v : Λ) : ‖planeWave ϑ s v‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem planeWave_add (ϑ : Λ →+ ℝ) (s : ℝ) (u v : Λ) :
    planeWave ϑ s (u + v) = planeWave ϑ s u * planeWave ϑ s v := by
  rw [planeWave, planeWave, planeWave, ← Complex.exp_add, map_add]
  congr 1
  push_cast
  ring

theorem conj_planeWave (ϑ : Λ →+ ℝ) (s : ℝ) (v : Λ) :
    (starRingEnd ℂ) (planeWave ϑ s v) = planeWave ϑ s (-v) := by
  rw [planeWave, planeWave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_neg]
  congr 1
  push_cast
  ring

/-- **The Bloch matrix** of a kernel at the momentum `s ϑ`. -/
def frameBlochMatrix (p : Q → Q → Λ → ℂ) (ϑ : Λ →+ ℝ) (s : ℝ) : Matrix Q Q ℂ :=
  .of fun q q' ↦ ∑' v, p q q' v * planeWave ϑ s v

theorem summable_mul_planeWave {f : Λ → ℂ} (hf : Summable fun v ↦ ‖f v‖) (ϑ : Λ →+ ℝ) (s : ℝ) :
    Summable fun v ↦ f v * planeWave ϑ s v :=
  Summable.of_norm_bounded hf fun v ↦ by rw [norm_mul, norm_planeWave, mul_one]

theorem continuous_frameBlochMatrix {p : Q → Q → Λ → ℂ} (hp : ∀ q q', Summable fun v ↦ ‖p q q' v‖)
    (ϑ : Λ →+ ℝ) : Continuous (frameBlochMatrix p ϑ) := by
  refine continuous_matrix fun q q' ↦ ?_
  refine continuous_tsum (fun v ↦ ?_) (hp q q') fun v s ↦ ?_
  · unfold planeWave
    fun_prop
  · rw [norm_mul, norm_planeWave, mul_one]

theorem isHermitian_frameBlochMatrix {p : Q → Q → Λ → ℂ}
    (hp : ∀ q q' v, (starRingEnd ℂ) (p q' q v) = p q q' (-v)) (ϑ : Λ →+ ℝ) (s : ℝ) :
    (frameBlochMatrix p ϑ s).IsHermitian := by
  refine Matrix.IsHermitian.ext fun q q' ↦ ?_
  change star (∑' v, p q' q v * planeWave ϑ s v) = ∑' v, p q q' v * planeWave ϑ s v
  rw [← (Equiv.neg Λ).tsum_eq fun v ↦ p q q' v * planeWave ϑ s v, tsum_star]
  refine tsum_congr fun v ↦ ?_
  rw [Complex.star_def, map_mul, hp, conj_planeWave]
  rfl

/-- A sum over a product with a finite set. -/
theorem hasSum_prod_of_fintype {Λ Q R : Type*} [Fintype Q] [AddCommMonoid R] [TopologicalSpace R]
    [ContinuousAdd R] {f : Q × Λ → R} {g : Q → R} (h : ∀ q, HasSum (fun v ↦ f (q, v)) (g q)) :
    HasSum f (∑ q, g q) := by
  classical
  have h4 := hasSum_sum fun (q' : Q) (_ : q' ∈ Finset.univ) ↦
    ((Prod.mk_right_injective (β := Λ) q').hasSum_iff
      (f := fun l : Q × Λ ↦ if l.1 = q' then f l else 0) (fun l hl ↦
        ite_eq_right fun h' ↦ hl ⟨l.2, Prod.ext h'.symm rfl⟩)).1 (by
          simpa [Function.comp_def] using h q')
  refine h4.congr_fun fun l ↦ ?_
  rw [Finset.sum_ite_eq Finset.univ l.1, ite_eq_left (Finset.mem_univ _)]

/-- The sum of a kernel against a Bloch wave. -/
theorem tsum_mul_blochWave [Fintype Q] {p : Q → Q → Λ → ℂ}
    (hp : ∀ q q', Summable fun v ↦ ‖p q q' v‖) (ϑ : Λ →+ ℝ) (s : ℝ) (a : Q → ℂ) (q : Q) (u : Λ) :
    ∑' l' : Q × Λ, p q l'.1 (l'.2 - u) * (a l'.1 * planeWave ϑ s l'.2) =
      planeWave ϑ s u * (frameBlochMatrix p ϑ s *ᵥ a) q := by
  have h1 : ∀ (q' : Q) (v : Λ), p q q' (v - u) * (a q' * planeWave ϑ s v) =
      planeWave ϑ s u * a q' * (p q q' (v - u) * planeWave ϑ s (v - u)) := fun q' v ↦ by
    have h2 := planeWave_add ϑ s u (v - u)
    rw [add_sub_cancel] at h2
    rw [h2]
    ring
  have h2 : ∀ q', HasSum (fun v ↦ p q q' (v - u) * (a q' * planeWave ϑ s v))
      (planeWave ϑ s u * a q' * frameBlochMatrix p ϑ s q q') := fun q' ↦ by
    simp only [h1]
    exact ((Equiv.subRight u).hasSum_iff.2
      (summable_mul_planeWave (hp q q') ϑ s).hasSum).mul_left _
  have h3 : HasSum (fun l' : Q × Λ ↦ p q l'.1 (l'.2 - u) * (a l'.1 * planeWave ϑ s l'.2))
      (∑ q', planeWave ϑ s u * a q' * frameBlochMatrix p ϑ s q q') := by
    exact hasSum_prod_of_fintype h2
  rw [h3.tsum_eq, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **An energy from the Bloch matrices of a frame.** See the description of the file. -/
theorem mem_spectrumSet_of_frameBlochMatrix [Fintype Q] {V : UnitaryFlow E} {x y : Q × Λ → E}
    (hxy : ∀ l, (x l, y l) ∈ V.generator.graph) {e m M C α : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hα : 0 < α) (hM : ∀ l, ‖x l‖ ≤ M) (hM' : ∀ l, ‖y l‖ ≤ M)
    (hx : ∀ (s : Finset (Q × Λ)) (c : Q × Λ → ℂ),
      m ^ 2 * ∑ l ∈ s, ‖c l‖ ^ 2 ≤ ‖∑ l ∈ s, c l • x l‖ ^ 2)
    (hS : ∀ l, y l ∈ closure (Submodule.span ℂ (Set.range x) : Set E))
    {N : Λ → ℝ} (hN0 : ∀ v, 0 ≤ N v) (hNn : ∀ v, N (-v) = N v) (hNa : ∀ u v, N (u + v) ≤ N u + N v)
    (hN : ∀ s : ℝ, 0 < s → Summable fun v ↦ Real.exp (-(s * N v)))
    {p : Q → Q → Λ → ℂ}
    (hp : ∀ q q' u v, ⟪x (q, u), y (q', v) - (e : ℂ) • x (q', v)⟫_ℂ = p q q' (v - u))
    (hpC : ∀ q q' v, ‖p q q' v‖ ≤ C * Real.exp (-(α * N v))) {ϑ : Λ →+ ℝ} {v₀ : Q → ℂ}
    (h0 : 0 < (star v₀ ⬝ᵥ frameBlochMatrix p ϑ 0 *ᵥ v₀).re)
    (h1 : ∀ v, (star v ⬝ᵥ frameBlochMatrix p ϑ 1 *ᵥ v).re ≤ 0) :
    (e : ℂ) ∈ spectrumSet V.generator := by
  have hps : ∀ q q', Summable fun v ↦ ‖p q q' v‖ := fun q q' ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hpC q q') ((hN α hα).mul_left C)
  have hherm : ∀ q q' v, (starRingEnd ℂ) (p q' q v) = p q q' (-v) := fun q q' v ↦ by
    have h2 := hp q' q 0 v
    have h3 := hp q q' v 0
    rw [sub_zero] at h2
    rw [zero_sub] at h3
    rw [← h2, ← h3, inner_conj_symm, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal,
      UnitaryFlow.inner_comm_of_mem_graph (hxy (q', 0)) (hxy (q, v))]
  obtain ⟨s, -, a, ha, hMa⟩ := Matrix.exists_mulVec_eq_zero_of_path
    (continuous_frameBlochMatrix hps ϑ) (isHermitian_frameBlochMatrix hherm ϑ) h0 h1
  have han : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hQ : Nonempty Q := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact ha (Subsingleton.elim _ _)
  set b : Q → ℂ := ((‖a‖⁻¹ : ℝ) : ℂ) • a with hb
  have hb1 : ∀ q, ‖b q‖ ≤ 1 := fun q ↦ by
    rw [hb, Pi.smul_apply, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_le_one₀ han]
    exact norm_le_pi_norm a q
  have hb0 : b ≠ 0 := smul_ne_zero (by simpa using han.ne') ha
  have hMb : frameBlochMatrix p ϑ s *ᵥ b = 0 := by rw [hb, Matrix.mulVec_smul, hMa, smul_zero]
  set B : ℝ := ∑ q, ‖b q‖ ^ 2 with hB
  have hB0 : 0 < B := by
    obtain ⟨q, hq⟩ := Function.ne_iff.1 hb0
    exact Finset.sum_pos' (fun _ _ ↦ by positivity)
      ⟨q, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hq) 2⟩
  have hcard : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  -- sums over the lattice
  have hprod : ∀ (g : Q → ℝ) {f : Λ → ℝ}, Summable f →
      HasSum (fun l : Q × Λ ↦ g l.1 * f l.2) ((∑ q, g q) * ∑' v, f v) := fun g f hf ↦ by
    rw [Finset.sum_mul]
    exact hasSum_prod_of_fintype fun q ↦ hf.hasSum.mul_left (g q)
  have hprod1 : ∀ {f : Λ → ℝ}, Summable f →
      HasSum (fun l : Q × Λ ↦ f l.2) (Fintype.card Q * ∑' v, f v) := fun {f} hf ↦ by
    have h2 := hprod (fun _ ↦ 1) hf
    simpa only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h2
  have hshift : ∀ (c : ℝ) (u : Λ), 0 < c →
      HasSum (fun l : Q × Λ ↦ Real.exp (-(c * N (l.2 - u))))
        (Fintype.card Q * ∑' v, Real.exp (-(c * N v))) := fun c u hc ↦ by
    have h2 := hprod1 ((Equiv.subRight u).summable_iff.2 (hN c hc))
    rw [show ∑' v, ((fun v ↦ Real.exp (-(c * N v))) ∘ Equiv.subRight u) v =
      ∑' v, Real.exp (-(c * N v)) from
        (Equiv.subRight u).tsum_eq fun v ↦ Real.exp (-(c * N v))] at h2
    exact h2
  refine mem_spectrumSet_of_bounded_wave (ι := Q × Λ) hxy hm hC hα (c₀ := √(B / Fintype.card Q))
    (by positivity) hM hM' hx hS (d := fun l l' ↦ N (l'.2 - l.2)) (q := fun l ↦ N l.2)
    (T := Fintype.card Q * ∑' v, Real.exp (-(α / 4 * N v))) (fun _ _ ↦ hN0 _) (fun l l' ↦ ?_)
    (fun l l' ↦ ?_) (fun l ↦ (hshift _ l.2 (by positivity)).summable)
    (fun l ↦ (hshift _ l.2 (by positivity)).tsum_eq.le)
    (fun s hs ↦ (hprod1 (hN s hs)).summable) (w := fun l ↦ b l.1 * planeWave ϑ s l.2) (fun l ↦ ?_)
    (fun l ↦ ?_) (fun r hr _ ↦ ?_) inferInstance
  · have h2 := hNa (l'.2 - l.2) l.2
    have h3 := hNa (l.2 - l'.2) l'.2
    rw [sub_add_cancel] at h2 h3
    rw [← neg_sub, hNn] at h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [show l = (l.1, l.2) from rfl, show l' = (l'.1, l'.2) from rfl, hp]
    exact hpC _ _ _
  · rw [norm_mul, norm_planeWave, mul_one]
    exact hb1 _
  · have h2 := tsum_mul_blochWave hps ϑ s b l.1 l.2
    rw [hMb, Pi.zero_apply, mul_zero] at h2
    rw [← h2]
    exact tsum_congr fun l' ↦ congrArg (· * _) (hp l.1 l'.1 l.2 l'.2)
  · have h2 : Summable fun v ↦ Real.exp (-(r * N v)) ^ 2 := by
      refine (hN (2 * r) (by positivity)).congr fun v ↦ ?_
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h3 : ∑' l : Q × Λ, (Real.exp (-(r * N l.2)) * ‖b l.1 * planeWave ϑ s l.2‖) ^ 2 =
        B * ∑' v, Real.exp (-(r * N v)) ^ 2 := by
      rw [← (hprod (fun q ↦ ‖b q‖ ^ 2) h2).tsum_eq]
      refine tsum_congr fun l ↦ ?_
      rw [norm_mul, norm_planeWave, mul_one]
      ring
    rw [h3, (hprod1 h2).tsum_eq, Real.sq_sqrt (by positivity)]
    refine le_of_eq ?_
    field_simp

end ManyBody

end
