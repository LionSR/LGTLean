/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ComplexConjugation
import LGTLean.Models.YangMills.PositiveWaves
import LGTLean.Models.YangMills.PureGaugeLevels
import LGTLean.Realization.MirrorLink

/-!
# Complex conjugation on the square-summable functions

For a faithful representation `D` of a compact group the states of the links are the functions in
`L²(G^E)`. Their complex conjugation is an antiunitary operator `C` on the square-summable functions
of the labels of a link basis with `C² = 1` that preserves the gauge-invariant states and commutes
with the electric and with the magnetic energy
(`LGT.YangMills.IsLinkBasis.exists_conjugation`). It is the extension of the conjugation of the
algebraic states in `LGTLean/Models/YangMills/ComplexConjugation.lean`.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

/-- **The diagonal part and an antiunitary operator**: if `C` maps every basis vector `|y⟩` to a
function on the set where `d = d y`, then it commutes with the multiplication by `d`. -/
theorem conj_diagonal {X : Type*} {d : X → ℝ} {C : ℓ²(X, ℂ) →ₗ⋆[ℂ] ℓ²(X, ℂ)}
    (hC : ∀ a b, ⟪C a, C b⟫_ℂ = ⟪b, a⟫_ℂ) (hCC : ∀ a, C (C a) = a)
    (hd : ∀ y x, C (ketL2 y) x ≠ 0 → d x = d y) {a w : ℓ²(X, ℂ)} (hw : ∀ x, w x = d x * a x)
    (x : X) : C w x = d x * C a x := by
  have h1 : ∀ z : ℓ²(X, ℂ), C z x = ⟪z, C (ketL2 x)⟫_ℂ := fun z ↦ by
    have h2 := hC (C (ketL2 x)) z
    rwa [hCC, inner_ketL2] at h2
  rw [h1, h1, lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, hw]
  by_cases h : C (ketL2 x) y = 0
  · rw [h, zero_mul, zero_mul, mul_zero]
  · rw [hd x y h, map_mul, Complex.conj_ofReal]
    ring

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c : ℝ}

section Conj

variable (J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))

/-- **The complex conjugation** of the functions in `L²(G^E)`, on the coefficients. -/
def waveConj : ConfigL2 E κ →ₗ⋆[ℂ] ConfigL2 E κ where
  toFun ψ := J.symm (star (J ψ))
  map_add' ψ φ := by
    rw [← map_add]
    congr 1
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (J (ψ + φ)), Lp.coeFn_star (J ψ), Lp.coeFn_star (J φ),
      Lp.coeFn_add (star (J ψ)) (star (J φ)), Lp.coeFn_add (J ψ) (J φ)] with u h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, Pi.star_apply, Pi.star_apply, Pi.star_apply, map_add, h5,
      Pi.add_apply, star_add]
  map_smul' r ψ := by
    rw [← map_smul]
    congr 1
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (J (r • ψ)), Lp.coeFn_star (J ψ),
      Lp.coeFn_smul (starRingEnd ℂ r) (star (J ψ)), Lp.coeFn_smul r (J ψ)] with u h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2, Pi.star_apply, Pi.star_apply, map_smul, h4, Pi.smul_apply,
      star_smul]
    rfl

variable {J}

omit [IsProbabilityMeasure μ] [DecidableEq E] [μ.IsMulLeftInvariant] [TopologicalSpace G]
  [CompactSpace G] [BorelSpace G] [IsTopologicalGroup G] [Group G]
theorem coeFn_waveConj (ψ : ConfigL2 E κ) :
    J (waveConj J ψ) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ star (J ψ u) := by
  change J (J.symm (star (J ψ))) =ᵐ[_] _
  rw [J.apply_symm_apply]
  exact Lp.coeFn_star _

theorem waveConj_waveConj (ψ : ConfigL2 E κ) : waveConj J (waveConj J ψ) = ψ := by
  change J.symm (star (J (J.symm (star (J ψ))))) = ψ
  rw [J.apply_symm_apply, star_star, J.symm_apply_apply]

theorem inner_waveConj (ψ φ : ConfigL2 E κ) : ⟪waveConj J ψ, waveConj J φ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [← J.inner_map_map, ← J.inner_map_map φ, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_waveConj ψ, coeFn_waveConj φ] with u h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]
  rfl

end Conj

/-- Complex conjugation in a specified wave representation preserves the physical
subspace and commutes with the electric and magnetic energies. -/
theorem IsLinkBasis.waveConj_symmetry [DecidableEq ι] [μ.IsOpenPosMeasure]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (Λ : Lattice V E)
    {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) :
    let C := waveConj J
    (∀ ψ ∈ invariantLinks b Λ, C ψ ∈ invariantLinks b Λ) ∧
      (∀ (a : E → ℝ) (ψ w : ConfigL2 E κ), (∀ x, w x = ((∑ e, a e * ev (x e) : ℝ) : ℂ) * ψ x) →
        ∀ x, C w x = ((∑ e, a e * ev (x e) : ℝ) : ℂ) * C ψ x) ∧
      ∀ {P : Type} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (ψ : ConfigL2 E κ),
        C ((∑ p, hb.magneticOperator (β p) (plaq p).2.steps) ψ) =
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (C ψ) := by
  classical
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  refine ⟨fun ψ hψ ↦ ?_, fun a ψ w hw ↦ ?_, fun β plaq ψ ↦ ?_⟩
  · refine mem_invariantLinks.2 fun g ↦ J.injective (Lp.ext ?_)
    have h1 : J (linksGaugeL2 b Λ g (waveConj J ψ)) =
        CompactGroup.gaugeL2 μ Λ g (J (waveConj J ψ)) := hb.waveIso_gauge hJ g _
    have h2 : CompactGroup.gaugeL2 μ Λ g (J ψ) = J ψ := by
      rw [← hb.waveIso_gauge hJ g ψ]
      exact congrArg J (mem_invariantLinks.1 hψ g)
    rw [h1]
    have h3 := CompactGroup.coeFn_gaugeL2 μ Λ g (J ψ)
    rw [h2] at h3
    have h4 := (CompactGroup.measurePreserving_gaugeAct μ Λ g⁻¹).quasiMeasurePreserving.ae
      (coeFn_waveConj (J := J) ψ)
    filter_upwards [CompactGroup.coeFn_gaugeL2 μ Λ g (J (waveConj J ψ)), h3, h4,
      coeFn_waveConj (J := J) ψ] with u k1 k2 k3 k4
    rw [k1, k4, k2]
    have k5 : GroupElement.gaugeAct (Λ := Λ) g⁻¹ u =
        fun e ↦ (g (Λ.src e))⁻¹ * u e * g (Λ.dst e) := funext fun e ↦ by
      rw [GroupElement.gaugeAct, Pi.inv_apply, Pi.inv_apply, inv_inv]
    rw [k5] at k3
    exact k3
  · refine conj_diagonal inner_waveConj waveConj_waveConj (fun y x hx ↦ ?_) hw
    -- the conjugate of a basis state
    obtain ⟨φ', h1, h2, -⟩ := exists_isConjState Λ hU (configBasis b V E y)
    have h3 : waveConj J (ketL2 y) = toL2 (configBasis b V E) φ' := by
      refine J.injective (Lp.ext ?_)
      rw [hJ]
      have h4 : J (ketL2 y) = waveLp V E μ hD (configBasis b V E y) := by
        rw [← hJ, toL2_basis_eq_ketL2]
      have h5 := coeFn_waveConj (J := J) (ketL2 y)
      rw [h4] at h5
      filter_upwards [h5, coeFn_waveLp (μ := μ) hD φ',
        coeFn_waveLp (μ := μ) hD (configBasis b V E y)] with u k1 k2 k3
      rw [k1, k2, k3]
      exact (h1 u).symm
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    -- the electric energy of the link `e`
    obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
    have hcas : ∀ f, casimir T (conj hU f) = conj hU (casimir T f) := fun f ↦ by
      rw [← casimir_eq_casimir hT hT']
      exact casimir_conj hTh f
    have hdiag : ∀ k : E → κ, (system Λ (noMatter V D)).linkEmb e (casimir T)
        (configBasis b V E k) = (ev (k e) : ℂ) • configBasis b V E k := fun k ↦ by
      rw [configBasis_apply, pureBasis, system, GaugeSystem.linkEmb_productBasis, hb.casimir_eq,
        map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.sum_single_index (by rw [zero_smul]), Function.update_eq_self]
    have h6 := h2 e _ _ hcas
    rw [hdiag] at h6
    have h7 : (system Λ (noMatter V D)).linkEmb e (casimir T) φ' = (ev (y e) : ℂ) • φ' :=
      eq_of_evalConfig_eq hU hD fun g ↦ by
        rw [h6 g, (h1.real_smul (ev (y e))) g]
    have h8 : ∀ φ, (configBasis b V E).repr ((system Λ (noMatter V D)).linkEmb e (casimir T) φ) x =
        ev (x e) * (configBasis b V E).repr φ x := fun φ ↦ by
      have hφ := (configBasis b V E).mem_span φ
      induction hφ using Submodule.span_induction with
      | mem φ hφ =>
        obtain ⟨k, rfl⟩ := hφ
        rw [hdiag, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
          Finsupp.single_apply]
        split_ifs with h
        · rw [h]
        · rw [mul_zero, mul_zero]
      | zero => simp
      | add φ φ' _ _ h h' =>
        rw [map_add, map_add, Finsupp.add_apply, h, h', map_add, Finsupp.add_apply, mul_add]
      | smul r φ _ h =>
        rw [map_smul, map_smul, Finsupp.smul_apply, h, map_smul, Finsupp.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm]
    have h9 := h8 φ'
    rw [h7, map_smul, Finsupp.smul_apply, smul_eq_mul] at h9
    have h10 : (configBasis b V E).repr φ' x ≠ 0 := by
      rw [h3] at hx
      exact hx
    exact_mod_cast (mul_right_cancel₀ h10 h9).symm
  · refine J.injective (Lp.ext ?_)
    filter_upwards [coeFn_waveConj (J := J) ((∑ p, hb.magneticOperator (β p) (plaq p).2.steps) ψ),
      hb.coeFn_magneticOperator hJ β plaq ψ, hb.coeFn_magneticOperator hJ β plaq (waveConj J ψ),
      coeFn_waveConj (J := J) ψ] with u k1 k2 k3 k4
    have h1 := magneticValue_mem (D := D) (hU := hU) β plaq u
    have h2 : (magneticValue D β plaq u).im = 0 := by
      have h3 := (Complex.le_def.1 h1.1).2
      simpa using h3.symm
    rw [k1, k2, k3, k4, star_mul', Complex.star_def, Complex.conj_eq_iff_im.2 h2]

/-- **Complex conjugation on the square-summable functions**, for a faithful representation: an
antiunitary involution that preserves the gauge-invariant states and commutes with the electric
energies and with the magnetic energy. -/
theorem IsLinkBasis.exists_conjugation [DecidableEq ι] [μ.IsOpenPosMeasure]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hinj : Function.Injective D)
    (Λ : Lattice V E) :
    ∃ C : ConfigL2 E κ →ₗ⋆[ℂ] ConfigL2 E κ, (∀ a b, ⟪C a, C b⟫_ℂ = ⟪b, a⟫_ℂ) ∧
      (∀ a, C (C a) = a) ∧ (∀ ψ ∈ invariantLinks b Λ, C ψ ∈ invariantLinks b Λ) ∧
      (∀ (a : E → ℝ) (ψ w : ConfigL2 E κ), (∀ x, w x = ((∑ e, a e * ev (x e) : ℝ) : ℂ) * ψ x) →
        ∀ x, C w x = ((∑ e, a e * ev (x e) : ℝ) : ℂ) * C ψ x) ∧
      ∀ {P : Type} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (ψ : ConfigL2 E κ),
        C ((∑ p, hb.magneticOperator (β p) (plaq p).2.steps) ψ) =
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (C ψ) := by
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := V) (E := E) hinj Λ
  exact ⟨waveConj J, inner_waveConj, waveConj_waveConj, hb.waveConj_symmetry hT Λ hJ⟩

end YangMills

end LGT

end
