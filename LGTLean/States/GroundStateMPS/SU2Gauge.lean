/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GroundStateMPS.SU2
import LGTLean.States.GroundStateMPS.SymmetricChain

/-!
# Gauge-invariant matrix product states for `SU(2)` lattice gauge theory in one space dimension

In the representation basis of the links, Gauss' law of `SU(2)` is not a condition on the labels of
the basis states. A gauge transformation at the vertex `v` acts on the fermions at `v` and on the
states `|j, a, b⟩` of the links that end there, and it preserves the spins `j`
(`LGT.GroundStateMPS.isVertexOperator_chainGauge`). Hence the projection of a matrix product state
with bounded spins onto the gauge-invariant states is a matrix product state with bounded spins,
with the bond dimension multiplied by `q²`, `q` the local dimension
(`LGT.GroundStateMPS.exists_gaugeInvariant_isOpenMPS`).

If the ground state over all static charges is gauge invariant and has a gap `Δ`, it is therefore
approximated by gauge-invariant matrix product states
(`LGT.GroundStateMPS.exists_gaugeInvariant_isOpenMPS_su2_of_cutoff`). An explicit cutoff,
the growth of the bond dimension, and the case of strong coupling, where the gap is proved, are in
`LGTLean.States.GroundStateMPS.SU2StrongCoupling`.

The statements are the library's own. A numerical study of the model with matrix product states, in
a basis without the gauge degrees of freedom: Bañuls, Cichy, Cirac, Jansen and Kühn,
arXiv:1707.06434.

## Main results

* `LGT.GroundStateMPS.isVertexOperator_chainGauge` — **a gauge transformation at a vertex acts on
  the vertex and its links**.
* `LGT.GroundStateMPS.exists_gaugeInvariant_isOpenMPS` — gauge-invariant matrix product states from
  matrix product states close to a gauge-invariant state.
* `LGT.GroundStateMPS.exists_gaugeInvariant_isOpenMPS_su2_of_cutoff` — **gauge-invariant matrix
  product states for the ground state**.
-/

open Matrix ManyBody TNLean.MPS.AreaLaw
open scoped Matrix.Norms.L2Operator lp InnerProductSpace

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail GaugeSystem Schwinger SU2Lattice SU2Lattice.Untruncated SU2Irreps

section Extend

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M}

/-- The extension to `ℓ²` is multiplicative on bounded operators. -/
theorem extend_mul {A A' : Module.End ℂ M} {c c' : ℝ} (hc : 0 ≤ c) (hA : IsBoundedBy b A c)
    (hA' : IsBoundedBy b A' c') : extend b (A * A') = extend b A * extend b A' := by
  have h : IsBoundedBy b (A * A') (c * c') := fun y ↦ by
    rw [Module.End.mul_apply, mul_assoc]
    exact (hA _).trans (mul_le_mul_of_nonneg_left (hA' y) hc)
  refine ContinuousLinearMap.coeFn_injective ((denseRange_toL2 b).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun y ↦ ?_))
  change extend b (A * A') (toL2 b y) = extend b A (extend b A' (toL2 b y))
  rw [extend_toL2 h, extend_toL2 hA', extend_toL2 hA]
  rfl

end Extend

/-! ### The gauge transformations of a vertex -/

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {L Λ₀ : ℕ}

variable (D hD L) in
/-- The gauge transformations of the open chain, on the states of finite support. -/
abbrev chainGauge (g : Fin (L + 1) → G) :
    Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) (Fin (L + 1)) (Fin L)) :=
  ((RepBasis.system D (normCoupling D hD) (chain L)).gauge g : (Module.End ℂ _)ˣ)

theorem isBoundedBy_chainGauge (hU : ∀ g, (D g)ᴴ * D g = 1) (g : Fin (L + 1) → G) :
    IsBoundedBy (orthoBasis _ _) (chainGauge D hD L g) 1 :=
  isBoundedBy_one_of_sum (ι := Unit) (A := fun _ ↦ chainGauge D hD L g)
    (A' := fun _ ↦ chainGauge D hD L g⁻¹) (fun _ ↦ isAdjoint_gauge hU g) (by
      rw [Fintype.sum_unique, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one])
    ()

theorem extend_chainGauge_mul (hU : ∀ g, (D g)ᴴ * D g = 1) (g h : Fin (L + 1) → G) :
    extend (orthoBasis _ _) (chainGauge D hD L (g * h)) =
      extend (orthoBasis _ _) (chainGauge D hD L g) *
        extend (orthoBasis _ _) (chainGauge D hD L h) := by
  rw [← extend_mul zero_le_one (isBoundedBy_chainGauge hU g) (isBoundedBy_chainGauge hU h)]
  rw [chainGauge, map_mul, Units.val_mul]

theorem adjoint_extend_chainGauge (hU : ∀ g, (D g)ᴴ * D g = 1) (g : Fin (L + 1) → G) :
    ContinuousLinearMap.adjoint (extend (orthoBasis _ _) (chainGauge D hD L g)) =
      extend (orthoBasis _ _) (chainGauge D hD L g⁻¹) :=
  adjoint_extend zero_le_one (isBoundedBy_chainGauge hU g) (isAdjoint_gauge hU g)

/-- A gauge transformation preserves the functions on the configurations with bounded spins. -/
theorem extend_chainGauge_eq_zero (hU : ∀ g, (D g)ᴴ * D g = 1) (g : Fin (L + 1) → G)
    {χ : ℓ²((Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) × (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}
    (hχ : ∀ x ∉ spinBox (Fin (L + 1)) (Fin L) Λ₀, χ x = 0)
    (x : (Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) × (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)))
    (hx : x ∉ spinBox (Fin (L + 1)) (Fin L) Λ₀) :
    extend (orthoBasis _ _) (chainGauge D hD L g) χ x = 0 := by
  rw [← inner_toL2_basis (b := orthoBasis _ _), ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_extend_chainGauge hU, extend_toL2 (isBoundedBy_chainGauge hU _), lp.inner_eq_tsum]
  refine (tsum_congr fun x' ↦ ?_).trans tsum_zero
  by_cases h1 : x' ∈ spinBox (Fin (L + 1)) (Fin L) Λ₀
  · rw [toL2_apply]
    have h2 : (orthoBasis (Fin (L + 1)) (Fin L)).repr (chainGauge D hD L g⁻¹
        (orthoBasis (Fin (L + 1)) (Fin L) x)) x' = 0 := by
      by_contra h3
      refine hx fun l ↦ ?_
      rw [← fst_eq_of_repr_gauge_ne_zero h3 l]
      exact h1 l
    rw [h2, inner_zero_left]
  · rw [hχ x' h1, inner_zero_right]

/-- **A gauge transformation at a vertex** acts on the matter at the vertex and on the links that
end there. -/
theorem isVertexOperator_chainGauge (hU : ∀ g, (D g)ᴴ * D g = 1) (v : Fin (L + 1)) (g : G) :
    IsVertexOperator (linkBox L (Unit ⊕ Fin 2 ⊕ Unit) (spinLabel Λ₀)) v
      (extend (orthoBasis _ _) (chainGauge D hD L (Pi.mulSingle v g))) := by
  have hentry : ∀ i j, boxMatrix (linkBox L _ (spinLabel Λ₀)) 0
      (extend (orthoBasis _ _) (chainGauge D hD L (Pi.mulSingle v g))) i j =
      (∏ w, SU2Lattice.siteBasis.repr (SU2Fermion.secondQ
        (D ((Pi.mulSingle v g : Fin (L + 1) → G) w)) (SU2Lattice.siteBasis (j.1 w))) (i.1 w)) *
      ∏ l : Fin L, linkBasis.repr (((normCoupling D hD).gaugeLink.leftRight
        ((Pi.mulSingle v g : Fin (L + 1) → G) l.castSucc,
          (Pi.mulSingle v g : Fin (L + 1) → G) l.succ) : Module.End ℂ _)
          (linkBasis (spinLabel Λ₀ (j.2 l)))) (spinLabel Λ₀ (i.2 l)) := fun i j ↦ by
    rw [boxMatrix_extend_apply (isBoundedBy_chainGauge hU _)]
    refine (add_eq_right.2 ?_).trans (repr_gauge_orthoBasis _ _ _)
    simp [diagonal_apply]
  have hsite : ∀ w ≠ v, ∀ y y', SU2Lattice.siteBasis.repr (SU2Fermion.secondQ
      (D ((Pi.mulSingle v g : Fin (L + 1) → G) w)) (SU2Lattice.siteBasis y')) y =
        if y = y' then 1 else 0 :=
    fun w hw y y' ↦ by
      rw [Pi.mulSingle_eq_of_ne hw, map_one, SU2Fermion.secondQ_one, Module.End.one_apply,
        SU2Lattice.siteBasis.repr_self, Finsupp.single_apply]
      simp only [eq_comm]
  have hlink : ∀ l : Fin L, l.castSucc ≠ v → l.succ ≠ v → ∀ z z' : SpinLabel Λ₀,
      linkBasis.repr (((normCoupling D hD).gaugeLink.leftRight
        ((Pi.mulSingle v g : Fin (L + 1) → G) l.castSucc,
          (Pi.mulSingle v g : Fin (L + 1) → G) l.succ) : Module.End ℂ _)
          (linkBasis (spinLabel Λ₀ z'))) (spinLabel Λ₀ z) = if z = z' then 1 else 0 :=
    fun l h1 h2 z z' ↦ by
      rw [Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2, ← Prod.one_eq_mk, map_one,
        Units.val_one, Module.End.one_apply, linkBasis.repr_self, Finsupp.single_apply]
      simp only [(spinLabel Λ₀).injective.eq_iff, eq_comm]
  refine ⟨fun χ hχ x hx ↦ ?_, fun i j hij ↦ ?_, fun i j i' j' hij hij' hi hj ↦ ?_⟩
  · rw [range_linkBox_spinLabel] at hχ hx
    exact extend_chainGauge_eq_zero hU _ hχ x hx
  · rw [hentry]
    by_contra h1
    refine hij ⟨fun w hw ↦ ?_, fun l h2 h3 ↦ ?_⟩
    · have h4 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h1) w (Finset.mem_univ w)
      rw [hsite w hw] at h4
      by_contra h5
      exact h4 (ite_eq_right h5)
    · have h4 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h1) l (Finset.mem_univ l)
      rw [hlink l h2 h3] at h4
      by_contra h5
      exact h4 (ite_eq_right h5)
  · rw [hentry, hentry]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      by_cases hw : w = v
      · subst hw
        rw [hi.1, hj.1]
      · rw [hsite w hw, hsite w hw, ite_eq_left (hij.1 w hw), ite_eq_left (hij'.1 w hw)]
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      by_cases hl : l.castSucc = v ∨ l.succ = v
      · rw [hi.2 l hl, hj.2 l hl]
      · obtain ⟨h1, h2⟩ := not_or.1 hl
        rw [hlink l h1 h2, hlink l h1 h2, ite_eq_left (hij.2 l h1 h2),
          ite_eq_left (hij'.2 l h1 h2)]

/-! ### The theorem for a given cutoff -/

variable {g2 κ Δ : ℝ} {m : Fin (L + 1) → ℝ} {t : Fin L → ℂ}
  {Ω : ℓ²((Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) × (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}

/-- **Gauge-invariant matrix product states from matrix product states.** Let `Ω` be normalized and
invariant under all gauge transformations, and let `Ψ`, with the spins `j_l < 2Λ₀`, be a matrix
product state of bond dimension `D'` with `‖Ψ - Ω‖ ≤ δ < 1`. There is a gauge-invariant normalized
matrix product state `Ψ'` with the spins `j_l < 2Λ₀` and with the bond dimension `q² D'`, `q` the
local dimension, such that `‖Ψ' - Ω‖ ≤ 2δ`. -/
theorem exists_gaugeInvariant_isOpenMPS (hU : ∀ g, (D g)ᴴ * D g = 1) (hΛ₀ : 0 < Λ₀)
    (hΩ : ‖Ω‖ = 1) (hinv : ∀ g, extend (orthoBasis _ _) (chainGauge D hD L g) Ω = Ω)
    {Ψ : ℓ²((Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) × (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}
    (hΨ0 : ∀ x ∉ spinBox (Fin (L + 1)) (Fin L) Λ₀, Ψ x = 0) {δ : ℝ} (hδ : δ < 1)
    (hd : ‖Ψ - Ω‖ ≤ δ) {D' : ℕ}
    (hΨ : IsOpenMPS (L + 1) (spinDim Λ₀) D' fun c ↦ Ψ (spinConfig L Λ₀ c)) :
    ∃ Ψ', ‖Ψ'‖ = 1 ∧ ‖Ψ' - Ω‖ ≤ 2 * δ ∧ (∀ x ∉ spinBox (Fin (L + 1)) (Fin L) Λ₀, Ψ' x = 0) ∧
      (∀ g, extend (orthoBasis _ _) (chainGauge D hD L g) Ψ' = Ψ') ∧
      IsOpenMPS (L + 1) (spinDim Λ₀) (spinDim Λ₀ ^ 2 * D') fun c ↦ Ψ' (spinConfig L Λ₀ c) := by
  obtain ⟨Ψ', h1, h2, h3, h4, h5⟩ := exists_isOpenMPS_of_invariant (σ := spinBasis Λ₀)
    (spinDim_pos hΛ₀)
    (T := fun v g ↦ extend (orthoBasis _ _) (chainGauge D hD L (Pi.mulSingle v g)))
    (isVertexOperator_chainGauge (Λ₀ := Λ₀) hU) (fun v g ↦ ⟨g⁻¹, by
      rw [adjoint_extend_chainGauge hU, Pi.mulSingle_inv]⟩) (fun v w hvw g h ↦ by
      rw [commute_iff_eq, ← extend_chainGauge_mul hU, ← extend_chainGauge_mul hU,
        (Pi.mulSingle_commute (f := fun _ ↦ G) hvw g h).eq]) hΩ (fun v g ↦ hinv _)
    (by rwa [range_linkBox_spinLabel]) hδ hd hΨ
  rw [range_linkBox_spinLabel] at h3
  refine ⟨Ψ', h1, h2, h3, fun g ↦ ?_, h5⟩
  -- the gauge transformations that fix the state form a submonoid
  let H : Submonoid (Fin (L + 1) → G) :=
    { carrier := {g | extend (orthoBasis _ _) (chainGauge D hD L g) Ψ' = Ψ'}
      one_mem' := by
        have h6 := extend_chainGauge_mul (D := D) (hD := hD) hU (1 : Fin (L + 1) → G) 1
        have h7 := h4 0 1
        rwa [Pi.mulSingle_one] at h7
      mul_mem' := fun {g h} hg hh ↦ by
        change extend _ _ Ψ' = Ψ'
        rw [extend_chainGauge_mul hU, mul_apply_eq_comp]
        exact (congrArg _ hh).trans hg }
  exact Submonoid.pi_mem_of_mulSingle_mem (H := H) g fun v ↦ h4 v (g v)

/-- **The gauge-invariant ground state of `SU(2)` lattice gauge theory in one space dimension is
approximated by gauge-invariant matrix product states**, for every cutoff that satisfies an explicit
condition. -/
theorem exists_gaugeInvariant_isOpenMPS_su2_of_cutoff (hU : ∀ g, (D g)ᴴ * D g = 1) (hg : 0 < g2)
    (hκ0 : 0 < κ) (hκ : ∀ l, ‖t l‖ ≤ κ) (hΔ : 0 < Δ)
    (hΩ : IsGappedGroundStateIn (orthoBasis _ _) (chainHamiltonian D hD g2 m t) Set.univ Δ Ω)
    (hinv : ∀ g, extend (orthoBasis _ _) (chainGauge D hD L g) Ω = Ω)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hΛ₀ : 0 < Λ₀)
    (hsmall : 16 * √(96 * L) * (1 + 16 * L * κ / Δ) *
      Real.exp (-(2 * Λ₀ * Real.arsinh (√(g2 / (16 * κ)) * Λ₀ / 8))) ≤ ε) :
    ∃ Ψ, ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ x ∉ spinBox (Fin (L + 1)) (Fin L) Λ₀, Ψ x = 0) ∧
      (∀ g, extend (orthoBasis _ _) (chainGauge D hD L g) Ψ = Ψ) ∧
      IsOpenMPS (L + 1) (spinDim Λ₀)
        (spinDim Λ₀ ^ 2 * areaLawBondDim (L + 1) (spinDim Λ₀) (16 * κ / Δ) (ε / 8))
        (fun c ↦ Ψ (spinConfig L Λ₀ c)) := by
  obtain ⟨Ψ, -, h2, h3, h4⟩ := exists_isOpenMPS_su2_of_cutoff hg hκ0 hκ hΔ hΩ (ε := ε / 2)
    (by positivity) (by linarith) hΛ₀ (by linarith)
  obtain ⟨Ψ', h1', h2', h3', h4', h5'⟩ := exists_gaugeInvariant_isOpenMPS hU hΛ₀ hΩ.norm_eq_one hinv
    h3 (by linarith) h2 h4
  refine ⟨Ψ', h1', h2'.trans_eq (by ring), h3', h4', ?_⟩
  rwa [show ε / 2 / 4 = ε / 8 by ring] at h5'

end GroundStateMPS

end LGT
