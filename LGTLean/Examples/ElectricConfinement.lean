/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopLawElectric
import LGTLean.Models.YangMills.HeatDensity
import LGTLean.Net.KernelDecay

/-!
# Linear confinement at low temperature for the electric Hamiltonian

The pure gauge theory of a compact group `G` of unitary matrices with the Hamiltonian
`H = Σ_e a_e E_e²`, `a_e > 0`, on a finite lattice, **without the magnetic term** and without a
cutoff of the links. Let `G` contain a multiple `ω 1 ≠ 1` of the identity, for example the centre of
`SU(N)`, `N ≥ 2`, and let `c₀ > 0` be the gap of the electric energy `E²` of a link. For every `k`
there is `C` such that at a temperature `T = 1/β₀` with `β₀ a_e ≥ s`, `C e^{-s c₀} ≤ 1`, on every
finite lattice with at most `k` links at a vertex, and for all vertices `x`, `y`,

`|Z_{xy}| ≤ 4 N² (C e^{-s c₀})^{ℓ(x)} Z`

(`LGT.YangMills.exists_norm_staticPartition_electric_le`) for every function `ℓ` of the vertices
with `ℓ(y) = 0` that changes by at most one along a link, such as the distance to `y`. For `a_e = a` the
free energy of a static quark and an antiquark at the distance `r` is at least
`(a c₀ - T log C) r - T log (4 N²)` (`LGT.YangMills.le_staticFreeEnergy_of_le`): it grows linearly,
and the lower bound of the string tension tends to `a c₀` for `T → 0`. For `SU(N)` the gap is
`c₀ = C_F = (N² - 1)/(2N)`.

*Proof.* `Z(g) = Π_e K_e(g_v, g_w)` (`LGT.YangMills.loopPartition_electric`) with
`|K_e - 1| ≤ Σ_{k ≠ o} e^{-β₀ a_e ev_k} ≤ M e^{-β₀ a_e c₀}`, and `K_e(z x, z y) = K_e(x, y)` for a
central `z`. The decay of the correlations is `LGT.norm_integral_mul_prod_le`.

**Scope.** There is no magnetic term, so this is the theory at infinite coupling in units of the
electric energy.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions

noncomputable section

namespace LGT

namespace YangMills

/-- The constants of the expansion for `q = 8 (k + 1) δ`. -/
theorem expansion_constants (k : ℕ) {δ : ℝ} (h0 : 0 < δ) (h : 8 * (k + 1) * δ ≤ 1) :
    δ < 1 ∧ (1 + 4 * δ) ^ k ≤ 1 + 8 * (k + 1) * δ ∧ 1 / 2 ≤ (1 - δ) ^ k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkδ : 0 ≤ k * δ := by positivity
  refine ⟨by nlinarith, ?_, ?_⟩
  · have h3 : (1 + 4 * δ) ^ k ≤ Real.exp (4 * (k * δ)) := by
      calc _ ≤ Real.exp (4 * δ) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * δ)]) k
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h4 : 0 ≤ 4 * (k * δ) := by positivity
    have h5 := Real.abs_exp_sub_one_le (x := 4 * (k * δ)) (by rw [abs_of_nonneg h4]; nlinarith)
    rw [abs_of_nonneg h4] at h5
    nlinarith [le_abs_self (Real.exp (4 * (k * δ)) - 1)]
  · have h3 := one_add_mul_le_pow (a := -δ) (by nlinarith) k
    rw [← sub_eq_add_neg] at h3
    nlinarith

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}

section Link

variable (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T)

include hb in
/-- The electric energies of the basis functions are nonnegative. -/
theorem IsLinkBasis.ev_nonneg_of_isHermitian (hTh : ∀ i, (T i).val.IsHermitian) (k : κ) :
    0 ≤ ev k := by
  classical
  have h1 := haarInner_casimir_nonneg μ hD hU hTh (b k)
  rw [hb.haarInner_eq, hb.casimir_eq, map_smul, basisInner_basis] at h1
  simpa using h1

include hT in
/-- **The weight of a link is real.** -/
theorem electricLinkWeight_eq_re (hTh : ∀ i, (T i).val.IsHermitian) (hinj : Function.Injective D)
    {s : ℝ} (hs : 0 < s) (x y : G) :
    electricLinkWeight hb s x y = ((electricLinkWeight hb s x y).re : ℂ) := by
  have h1 : electricLinkWeight hb s x y =
      ((∫ u, heatDensity b hb.finite s ((x * u * y⁻¹ * u⁻¹)⁻¹ * 1) ∂μ : ℝ) : ℂ) := by
    rw [electricLinkWeight_eq_integral hb hT hs, ← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun u ↦
      kernel_eq hb.haarInner_eq hb.casimir_eq hT hb.finite (hb.ev_nonneg_of_isHermitian hTh)
        (fun s hs ↦ summable_exp_ev hb hT hs) hTh hinj hs _ _)
  rw [h1, Complex.ofReal_re]

include hT in
theorem continuous_electricLinkWeight {s : ℝ} (hs : 0 < s) :
    Continuous fun p : G × G ↦ electricLinkWeight hb s p.1 p.2 := by
  have h1 : ∀ k, Continuous fun p : G × G ↦ (Real.exp (-(s * ev k)) : ℂ) *
      b.repr ((leftHom D p.1 * rightHom D p.2) (b k)) k := fun k ↦ by
    have h2 : Continuous fun p : G × G ↦ fun i : Bool ↦ cond i p.1 p.2 :=
      continuous_pi fun i ↦ by
        cases i
        exacts [continuous_snd, continuous_fst]
    have h3 := (continuous_repr_leftHom_mul_rightHom (b := b) (hD := hD) true false (b k) k).comp h2
    exact continuous_const.mul h3
  have h2 : ∀ (k : κ) (p : G × G), ‖(Real.exp (-(s * ev k)) : ℂ) *
      b.repr ((leftHom D p.1 * rightHom D p.2) (b k)) k‖ ≤ Real.exp (-(s * ev k)) := fun k p ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_repr_leftHom_rightHom_le hb _ _ k)
  have h3 := continuous_tsum h1 (summable_exp_ev hb hT hs) h2
  exact h3.congr fun p ↦ (hasSum_electricLinkWeight hb hT hs p.1 p.2).tsum_eq

include hT in
/-- **The weight of a link is close to one at low temperatures**: `|K_s - 1| ≤ M e^{-s c₀}` for
`s ≥ 1`, with the gap `c₀` of the electric energy of a link. -/
theorem exists_norm_electricLinkWeight_sub_one_le :
    ∃ M : ℝ, 0 < M ∧ ∀ s, 1 ≤ s → ∀ x y,
      ‖electricLinkWeight hb s x y - 1‖ ≤ M * Real.exp (-(s * c₀)) := by
  classical
  have hs1 := summable_exp_ev hb hT one_pos
  set M := ∑' k, Real.exp (-(1 * ev k)) with hM
  have hM0 : 0 < M := hs1.tsum_pos (fun _ ↦ (Real.exp_pos _).le) o (Real.exp_pos _)
  refine ⟨Real.exp c₀ * M, by positivity, fun s hs1' x y ↦ ?_⟩
  have h1 := hasSum_electricLinkWeight hb hT (one_pos.trans_le hs1') x y
  -- the constant function
  have ho : (Real.exp (-(s * ev o)) : ℂ) *
      b.repr ((leftHom D x * rightHom D y) (b o)) o = 1 := by
    obtain ⟨r, hr⟩ := hb.vacuum
    have h2 : (leftHom D x * rightHom D y) (b o) = b o := by
      rw [hr]
      exact RepFunctions.ext fun u ↦ rfl
    rw [h2, Module.Basis.repr_self, Finsupp.single_eq_same, hb.ev_vacuum, mul_zero, neg_zero,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  have h2 := h1.update o 0
  rw [ho, zero_sub, neg_add_eq_sub] at h2
  rw [← h2.tsum_eq]
  have hbd : ∀ k, ‖Function.update (fun k ↦ (Real.exp (-(s * ev k)) : ℂ) *
      b.repr ((leftHom D x * rightHom D y) (b k)) k) o 0 k‖ ≤
        Real.exp (-((s - 1) * c₀)) * Real.exp (-(1 * ev k)) := fun k ↦ by
    by_cases hk : k = o
    · subst hk
      rw [Function.update_self, norm_zero]
      positivity
    · rw [Function.update_of_ne hk, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      refine (mul_le_of_le_one_right (Real.exp_pos _).le
        (norm_repr_leftHom_rightHom_le hb _ _ k)).trans (Real.exp_le_exp.2 ?_)
      nlinarith [mul_le_mul_of_nonneg_left (hb.le_ev k hk) (sub_nonneg.2 hs1')]
  refine (tsum_of_norm_bounded (hs1.hasSum.mul_left _) hbd).trans ?_
  rw [← hM, show -((s - 1) * c₀) = c₀ + -(s * c₀) by ring, Real.exp_add]
  exact le_of_eq (by ring)

end Link

section Lattice

variable [SecondCountableTopology G] (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T)
  (hTh : ∀ i, (T i).val.IsHermitian) (hinj : Function.Injective D)

include hT hTh hinj in
/-- **Linear confinement at low temperature for the electric Hamiltonian.** Let `G` be a compact
group of unitary matrices that contains `ω 1` for a number `ω ≠ 1`, with a gap `c₀ > 0` of the
electric energy of a link. For every `k` there is `C > 0` such that the following holds for
`H = Σ_e a_e E_e²` on every finite lattice with at most `k` links at a vertex, without a cutoff of
the links. Let `β₀ a_e ≥ s` for all links, with `C e^{-s c₀} ≤ 1`. Then `Z > 0`, and

`|Z_{xy}| ≤ 4 N² (C e^{-s c₀})^{ℓ(x)} Z`

for all vertices `x`, `y` and every `ℓ` with `ℓ(y) = 0` that changes by at most one along a link. -/
theorem exists_norm_staticPartition_electric_le [Nonempty n] (hc : 0 < c₀) {z₀ : G} {ω : ℂ}
    (hz₀ : D z₀ = ω • 1) (hω : ω ≠ 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E P η : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {β₀ s : ℝ}
      {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ},
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ k) →
      IsPureThermal hb Λ plaq a (fun _ ↦ 0) β₀ ψ lam p z → (∀ e, 0 < a e) → 0 < β₀ →
      (∀ e, s ≤ β₀ * a e) → C * Real.exp (-(s * c₀)) ≤ 1 →
        0 < (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re ∧
        ∀ (x y : V) (ℓ : V → ℕ), ℓ y = 0 →
          (∀ e, ℓ (Λ.src e) ≤ ℓ (Λ.dst e) + 1 ∧ ℓ (Λ.dst e) ≤ ℓ (Λ.src e) + 1) →
          ‖staticPartition μ b Λ β₀ ψ lam x y‖ ≤
            4 * (Fintype.card n : ℝ) ^ 2 * (C * Real.exp (-(s * c₀))) ^ ℓ x *
              (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re := by
  obtain ⟨M, hM, hy⟩ := exists_norm_electricLinkWeight_sub_one_le hb hT
  refine ⟨8 * (k + 1) * M + Real.exp c₀, by positivity,
    fun {V E P η} _ _ _ _ _ {Λ plaq a β₀ s ψ lam p z} hdeg h ha hβ₀ hs hq1 ↦ ?_⟩
  set q := (8 * (k + 1) * M + Real.exp c₀) * Real.exp (-(s * c₀)) with hqdef
  have hq : 0 < q := by positivity
  set δ := M * Real.exp (-(s * c₀)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδq : 8 * (k + 1) * δ ≤ q := by
    rw [hqdef, hδdef, add_mul, ← mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hs1 : 1 ≤ s := by
    have h1 : Real.exp (c₀ + -(s * c₀)) ≤ 1 := by
      rw [Real.exp_add]
      refine le_trans ?_ hq1
      rw [hqdef, add_mul]
      exact le_add_of_nonneg_left (by positivity)
    rw [Real.exp_le_one_iff] at h1
    by_contra! h2
    nlinarith
  obtain ⟨hδ1, hδ2, hδ3⟩ := expansion_constants k hδ (hδq.trans hq1)
  replace hδ2 := hδ2.trans (by linarith : 1 + 8 * (k + 1) * δ ≤ 1 + q)
  set K : E → G → G → ℝ := fun e x y ↦ (electricLinkWeight hb (β₀ * a e) x y).re with hKdef
  have hpos := fun e ↦ mul_pos hβ₀ (ha e)
  have hKc : ∀ e x y, electricLinkWeight hb (β₀ * a e) x y = (K e x y : ℂ) := fun e x y ↦
    electricLinkWeight_eq_re hb hT hTh hinj (hpos e) x y
  have hKm : ∀ e, Measurable (Function.uncurry (K e)) := fun e ↦
    (Complex.continuous_re.comp (continuous_electricLinkWeight hb hT (hpos e))).measurable
  have hK : ∀ e x y, |K e x y - 1| ≤ δ := fun e x y ↦ by
    have h1 := (hy _ (hs1.trans (hs e)) x y).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hs e) hc.le))) hM.le)
    rw [hKc, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at h1
    exact h1
  have hZ : ∀ g, loopPartition b Λ β₀ ψ lam g =
      (linkWeight K Λ.src Λ.dst Finset.univ g : ℂ) := fun g ↦ by
    rw [loopPartition_electric h hT ha hβ₀, linkWeight, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun e _ ↦ hKc e _ _
  have hre : (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re =
      ∫ g, linkWeight K Λ.src Λ.dst Finset.univ g ∂Measure.pi fun _ : V ↦ μ := by
    simp only [hZ]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have hZpos : 0 < ∫ g, linkWeight K Λ.src Λ.dst Finset.univ g ∂Measure.pi fun _ : V ↦ μ := by
    have h1 := integral_mono (integrable_const ((1 - δ) ^ (Finset.univ : Finset E).card))
      (integrable_linkWeight (src := Λ.src) (dst := Λ.dst) μ hKm hK hδ1 Finset.univ)
      fun g ↦ (linkWeight_mem hK hδ1 Finset.univ g).2.2
    rw [integral_const, probReal_univ, one_smul] at h1
    exact (pow_pos (by linarith) _).trans_le h1
  rw [hre]
  refine ⟨hZpos, fun x y ℓ hℓy hℓ ↦ ?_⟩
  -- the central element
  have hcen : ∀ u, z₀ * u = u * z₀ := fun u ↦ hinj (by
    rw [map_mul, map_mul, hz₀, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])
  have hKz : ∀ e x y, K e (z₀ * x) (z₀ * y) = K e x y := fun e x y ↦ by
    have h1 : ∀ u, (z₀ * x)⁻¹ * u * (z₀ * y) = x⁻¹ * u * y := fun u ↦ by
      rw [_root_.mul_inv_rev, ← mul_assoc, mul_assoc (x⁻¹ * z₀⁻¹) u z₀, ← hcen u]
      group
    simp only [hKdef, electricLinkWeight, h1]
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have htr : ∀ u, ‖(D u).trace‖ ≤ N := fun u ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      entry_norm_bound_of_unitary (hU u) i i).trans ?_)
    simp [hN]
  have htrc : Continuous fun u ↦ (D u).trace := hD.matrix_trace
  have hdiv : ∀ w : ℂ, ‖w‖ ≤ N → ‖w / (N : ℂ)‖ ≤ 1 := fun w hw ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le]
    exact (div_le_one hN0).2 hw
  have h1 := norm_integral_mul_prod_le μ hKm hK hδ hδ1 hq.le hq1 hδ2 hδ3 hdeg
    (z := (z₀ * ·)) (measurePreserving_mul_left μ z₀) hKz hω hℓy hℓ
    (φ := fun u ↦ (D u).trace / (N : ℂ)) (ψ := fun u ↦ star (D u).trace / (N : ℂ))
    (htrc.div_const _).measurable (fun u ↦ hdiv _ (htr u))
    (fun u ↦ by rw [map_mul, hz₀, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul, mul_div_assoc])
    (htrc.star.div_const _).measurable
    (fun u ↦ hdiv _ (by rw [norm_star]; exact htr u)) x
  have h2 : staticPartition μ b Λ β₀ ψ lam x y = ((N ^ 2 : ℝ) : ℂ) *
      ∫ g, (D (g x)).trace / (N : ℂ) * (star (D (g y)).trace / (N : ℂ)) *
        (linkWeight K Λ.src Λ.dst Finset.univ g : ℂ) ∂Measure.pi fun _ : V ↦ μ := by
    rw [staticPartition, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN0.ne'
    beta_reduce
    rw [hZ]
    push_cast
    field_simp
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ N ^ 2 * (4 * q ^ ℓ x *
        ∫ g, linkWeight K Λ.src Λ.dst Finset.univ g ∂Measure.pi fun _ : V ↦ μ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

end Lattice

/-- **The free energy of static charges from a bound of their partition function**: if
`0 < Z_{xy} ≤ C q^r Z` with `C, q > 0`, then `F(x, y) ≥ T (r log (1/q) - log C)`. -/
theorem le_staticFreeEnergy_of_le {V E η : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {Λ : Lattice V E} {β₀ : ℝ} {ψ : η → ConfigL2 E κ} {lam : η → ℝ} {x y : V}
    {C q : ℝ} {r : ℕ} (hβ₀ : 0 < β₀) (hC : 0 < C) (hq : 0 < q)
    (hZ : 0 < (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re)
    (hpos : 0 < (staticPartition μ b Λ β₀ ψ lam x y).re)
    (h : ‖staticPartition μ b Λ β₀ ψ lam x y‖ ≤
      C * q ^ r * (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re) :
    1 / β₀ * (r * Real.log (1 / q) - Real.log C) ≤ staticFreeEnergy μ b Λ β₀ ψ lam x y := by
  have h1 := Real.log_le_log (div_pos hpos hZ)
    ((div_le_iff₀ hZ).2 ((Complex.re_le_norm _).trans h))
  rw [Real.log_mul hC.ne' (pow_pos hq r).ne', Real.log_pow] at h1
  rw [staticFreeEnergy, neg_mul, ← mul_neg, one_div q, Real.log_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

end YangMills

end LGT
