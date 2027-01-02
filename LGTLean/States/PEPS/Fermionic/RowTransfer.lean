/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.LayerAverage
import LGTLean.States.PEPS.Fermionic.Unroll

/-!
# Wilson loops by powers of the row operator

A gauged fermionic projected entangled pair state on the cyclic cover of a lattice `Γ`, for example
a state on the torus with rows `Γ` (`LGTLean/States/PEPS/Fermionic/Unroll.lean`), has the norm
`⟨ψ(𝒢)|ψ(𝒢)⟩ = dim · Tr(Π 𝒯_0(𝒢_0) ⋯ 𝒯_{N-1}(𝒢_{N-1}))` in a background field `𝒢`, with
`dim = 2^{N m}` for `m` fermionic modes, physical and virtual, in a row. The gauge field of a row
occurs in one of the factors only, so the integral over the gauge field, with the Haar measure of a
compact group on every link, is taken row by row.

* **The averaged row operator** `Φ̄ = ∫ D𝒢 𝒯(𝒢)` (`LGT.FermionicPEPS.averagedRow`). The norm of the
  gauged state is `dim · Tr(Π Φ̄_0 ⋯ Φ̄_{N-1})` (`LGT.FermionicPEPS.integral_fockInner_unroll`), for
  a state invariant under the translations by a row `dim · Tr(Π Φ̄^N)`.
* **A rectangular Wilson loop** of height `t + 1` with the vertical lines along two links `e₁`, `e₂`
  of the cut: in each of the `t` layers between the two horizontal paths the row operator is
  replaced by the operator with the two lines, the matrix
  `𝕋_{(b,a),(b',a')} = ∫ D𝒢 D(c₂(𝒢))_{bb'} D(c₁(𝒢)⁻¹)_{a'a} 𝒯(𝒢)` over the pairs of indices of the
  representation `D` (`LGT.FermionicPEPS.lineRow`), where `c₁`, `c₂` are the group elements of the
  steps of the lines. The expectation value is (`LGT.FermionicPEPS.expect_rectangle`)
  `⟨W⟩ = Σ_{yz} Tr(Π Φ^p_y (𝕋_1 ⋯ 𝕋_t)_{yz} Φ^q_z Φ̄_{t+2} ⋯ Φ̄_{N-1}) / Tr(Π Φ̄_0 ⋯ Φ̄_{N-1})`,
  with one operator `Φ^p` for the layer of the lower path and one, `Φ^q`, for that of the upper
  path. For equal layers it is the quotient of
  `Σ_{yz} Tr(Π Φ^p_y (𝕋^t)_{yz} Φ^q_z Φ̄^s)` by `Tr(Π Φ̄^{t+2+s})`
  (`LGT.FermionicPEPS.expect_rectangle_translationInvariant`).

`Γ` is any finite lattice, so the width of the torus is arbitrary, and the layers may be different,
so that open cylinders are included.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, `transfer`,
`contract-transfer`, `transfer3` and lines 1227–1250, 1389–1396 and 1516–1527, for `SU(2)` on the
square lattice.
-/

open Matrix MeasureTheory ManyBody ManyBody.FibreL2
open scoped InnerProductSpace Kronecker

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

open scoped FermionFock

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  {n : X → Type*} {r s : E → Type*} [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)]
  [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)]
  {G : Type*} [Group G] {Γ : Lattice X E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  {C : Set E} [DecidablePred (· ∈ C)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

section OneRow

variable (T : FermionicPEPS Γ Dm Dout Din) (O : ∀ x, vertexAlgebra n r s x)

/-- The operator of a link is a function of the gauge field with bounded measurable coordinates. -/
theorem coordBounded_linkWeight (hDout : ∀ e, Continuous (Dout e)) (e : E) :
    CoordBounded fun g ↦ T.linkWeight e g :=
  (CoordBounded.of_continuous (T.continuous_linkWeight hDout e)).map
    (ContinuousLinearMap.coeLM ℂ : (Fock (Mode n r s) →L[ℂ] Fock (Mode n r s)) →ₗ[ℂ] _)

variable (C) in
/-- The row operator is a function of the gauge field with bounded measurable coordinates. -/
theorem coordBounded_rowTransfer (hDout : ∀ e, Continuous (Dout e)) :
    CoordBounded fun g : E → G ↦ T.rowTransfer C O g := by
  have hl : ∀ e, CoordBounded fun g : E → G ↦ T.linkWeight e (g e) := fun e ↦
    (T.coordBounded_linkWeight hDout e).comp (measurable_pi_apply e)
  have hQ : CoordBounded fun g : E → G ↦ T.rowBond C g := CoordBounded.noncommProd hl _ _
  have hX : CoordBounded fun g : E → G ↦ T.rowCell C O g :=
    (coordBounded_const _).mul (CoordBounded.noncommProd hl _ _)
  exact (hQ.map (cutTransfer (cutSource C))).mul
    (hX.map (LinearMap.mul ℂ (Module.End ℂ (Fock (Mode n r s)))).flip)

variable (μ : Measure G)

variable (C) in
/-- **The averaged row operator** `Φ̄ = ∫ D𝒢 𝒯(𝒢)`, with one integral over the gauge group for each
link of the row. Source: arXiv:1607.08115, `transfer`, lines 1229–1233. -/
def averagedRow : Module.End ℂ (Module.End ℂ (Fock (Mode n r s))) :=
  vectorIntegral (Measure.pi fun _ : E ↦ μ) fun g ↦ T.rowTransfer C O g

variable (C) in
/-- The averaged row operator with a function of the gauge field of the row inserted. -/
def weightedRow (w : (E → G) → ℂ) : Module.End ℂ (Module.End ℂ (Fock (Mode n r s))) :=
  vectorIntegral (Measure.pi fun _ : E ↦ μ) fun g ↦ w g • T.rowTransfer C O g

variable {l : Type*} [Fintype l] [DecidableEq l] (D : G →* Matrix l l ℂ)

/-- **The two lines of a Wilson loop in one row**, one upwards along `c₂` and one downwards along
`c₁`: `(b,a), (b',a') ↦ D(c₂(𝒢))_{bb'} D(c₁(𝒢)⁻¹)_{a'a}`. -/
def lineWeight {x x' y y' : X} (c₁ : Γ.Path x x') (c₂ : Γ.Path y y') (g : E → G) :
    Matrix (l × l) (l × l) ℂ :=
  D (c₂.holonomy g) ⊗ₖ (D (c₁.holonomy g)⁻¹)ᵀ

variable (C) in
/-- **The row operator with the two vertical lines of a Wilson loop**: the matrix over the pairs of
indices of the representation with the entries
`∫ D𝒢 D(c₂(𝒢))_{bb'} D(c₁(𝒢)⁻¹)_{a'a} 𝒯(𝒢)`. Source: arXiv:1607.08115, `transfer3`, lines
1393–1396. -/
def lineRow {x x' y y' : X} (c₁ : Γ.Path x x') (c₂ : Γ.Path y y') :
    Matrix (l × l) (l × l) (Module.End ℂ (Module.End ℂ (Fock (Mode n r s)))) :=
  lineMatrix (Measure.pi fun _ : E ↦ μ) (lineWeight D c₁ c₂) fun g ↦ T.rowTransfer C O g

end OneRow

/-! ### The norm -/

section Ring

variable {N : ℕ} [NeZero N] (T : ZMod N → FermionicPEPS Γ Dm Dout Din) (μ : Measure G)
  [IsProbabilityMeasure μ]

/-- **The norm of the gauged state on the cyclic cover**, with even observables of the vertices, is
the supertrace of the product of the averaged row operators. Source: arXiv:1607.08115,
`contract-transfer`, lines 1242–1250. -/
theorem integral_fockInner_unroll (hDout : ∀ e, Continuous (Dout e))
    (O : ZMod N → ∀ x, vertexAlgebra n r s x) :
    ∫ g, fockInner _ ((unroll C T).backgroundState g)
        (vertexObservable (unrollObservable (C := C) O) ((unroll C T).backgroundState g))
          ∂(Measure.pi fun _ : E × ZMod N ↦ μ) =
      2 ^ (N * Fintype.card (Mode n r s)) *
        LinearMap.trace ℂ _ (parityConj (Mode n r s) * ((List.range N).map fun j : ℕ ↦
          (T j).averagedRow C (O j) μ).prod) := by
  simp only [fockInner_unroll]
  rw [integral_const_mul]
  exact congrArg _ (integral_layers_prod μ
    (LinearMap.trace ℂ _ ∘ₗ LinearMap.mulLeft ℂ (parityConj (Mode n r s)))
    (F := fun j g ↦ (T j).rowTransfer C (O j) g)
    fun j ↦ ((T j).coordBounded_rowTransfer C (O j) hDout).coordIntegrable)

end Ring

section Density

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → Type*} [∀ x, Fintype (n x)]
  [∀ x, DecidableEq (n x)] {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
/-- An average over the probability density of the gauge field as a quotient of two integrals. -/
theorem integral_mul_density (T : FermionicPEPS Λ Dm Dout Din) (ν : Measure (E → G))
    (f : (E → G) → ℂ) :
    ∫ g, f g * (density ν T.backgroundState g : ℂ) ∂ν =
      (∫ g, f g * fockInner _ (T.backgroundState g)
          (vertexObservable (noObservable n r s) (T.backgroundState g)) ∂ν) /
        ∫ g, fockInner _ (T.backgroundState g)
          (vertexObservable (noObservable n r s) (T.backgroundState g)) ∂ν := by
  have hn : ∀ g, fockInner _ (T.backgroundState g)
      (vertexObservable (noObservable n r s) (T.backgroundState g)) =
      ((‖T.backgroundState g‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
    rw [vertexObservable_noObservable, one_apply_eq_self, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (T.backgroundState g)
  simp only [hn]
  rw [integral_complex_ofReal, ← integral_div]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [density, Complex.ofReal_div, mul_div_assoc]

end Density

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
theorem unrollObservable_noObservable {N : ℕ} [NeZero N] :
    unrollObservable (C := C) (N := N) (fun _ ↦ noObservable n r s) =
      noObservable (fun x : X × ZMod N ↦ n x.1) (fun e : E × ZMod N ↦ r e.1)
        (fun e : E × ZMod N ↦ s e.1) :=
  funext fun x ↦ Subtype.ext (map_one (embedModes (rowModes C x.2)))

/-! ### Rectangular Wilson loops -/

section Rectangle

variable {l : Type*} [Fintype l] [DecidableEq l] {D : G →* Matrix l l ℂ}

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The product of the matrices of the lines over consecutive rows. -/
private theorem list_prod_lineWeight (a b : ℕ → G) (t : ℕ) :
    ((List.range t).map fun i ↦ D (b i) ⊗ₖ (D (a i)⁻¹)ᵀ).prod =
      D ((List.range t).map b).prod ⊗ₖ (D ((List.range t).map a).prod⁻¹)ᵀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.prod_range_succ, List.prod_range_succ, List.prod_range_succ, ih,
      ← Matrix.mul_kronecker_mul, ← map_mul, ← Matrix.transpose_mul, ← map_mul, _root_.mul_inv_rev]

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The trace of the rectangle in terms of the matrices of the two lines. -/
private theorem trace_rectangle (P Q : G) (a b : ℕ → G) (t : ℕ) :
    (D (P * ((List.range (t + 1)).map b).prod * Q⁻¹ *
        (((List.range (t + 1)).map a).prod)⁻¹)).trace =
      ∑ y : l × l, ∑ z : l × l, D P y.2 y.1 *
        ((List.range t).map fun i ↦ D (b i) ⊗ₖ (D (a i)⁻¹)ᵀ).prod y z *
          D (b t * Q⁻¹ * (a t)⁻¹) z.1 z.2 := by
  have h : P * ((List.range (t + 1)).map b).prod * Q⁻¹ * (((List.range (t + 1)).map a).prod)⁻¹ =
      P * (((List.range t).map b).prod * ((b t * Q⁻¹ * (a t)⁻¹) *
        ((List.range t).map a).prod⁻¹)) := by
    rw [List.prod_range_succ, List.prod_range_succ, _root_.mul_inv_rev]
    group
  rw [h, map_mul, map_mul, map_mul, list_prod_lineWeight, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  ring

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] in
/-- The matrix of a path is a function of the gauge field with bounded measurable coordinates. -/
theorem coordBounded_path (hD : Continuous D) {x y : X} (p : Γ.Path x y) :
    CoordBounded fun g : E → G ↦ D (p.holonomy g) := by
  have hD' : CoordBounded fun g : G ↦ D g :=
    coordBounded_matrix fun i j ↦ CoordBounded.of_continuous (hD.matrix_elem i j)
  have hD'' : CoordBounded fun g : G ↦ D g⁻¹ :=
    coordBounded_matrix fun i j ↦ CoordBounded.of_continuous
      ((hD.comp continuous_inv).matrix_elem i j)
  induction p with
  | nil x =>
    simp only [Lattice.Path.holonomy, map_one]
    exact coordBounded_const 1
  | forward e p ih =>
    simp only [Lattice.Path.holonomy, map_mul]
    exact (hD'.comp (measurable_pi_apply e)).mul ih
  | backward e p ih =>
    simp only [Lattice.Path.holonomy, map_mul]
    exact (hD''.comp (measurable_pi_apply e)).mul ih

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] in
theorem coordBounded_path_inv (hD : Continuous D) {x y : X} (p : Γ.Path x y) :
    CoordBounded fun g : E → G ↦ D (p.holonomy g)⁻¹ := by
  simp only [← Lattice.Path.holonomy_reverse]
  exact coordBounded_path hD p.reverse

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] in
theorem coordBounded_lineWeight (hD : Continuous D) {x x' y y' : X} (c₁ : Γ.Path x x')
    (c₂ : Γ.Path y y') (i j : l × l) :
    CoordBounded fun g : E → G ↦ lineWeight D c₁ c₂ g i j :=
  ((coordBounded_path hD c₂).map (Matrix.entryLinearMap ℂ ℂ i.1 j.1)).mul
    ((coordBounded_path_inv hD c₁).map (Matrix.entryLinearMap ℂ ℂ j.2 i.2))

variable {e₁ e₂ : E} (he₁ : e₁ ∈ C) (c₁ : Γ.Path (Γ.dst e₁) (Γ.src e₁))
  (hc₁ : ∀ i ∈ c₁.steps, i.1 ∉ C) (he₂ : e₂ ∈ C) (c₂ : Γ.Path (Γ.dst e₂) (Γ.src e₂))
  (hc₂ : ∀ i ∈ c₂.steps, i.1 ∉ C) (p q : Γ.Path (Γ.src e₁) (Γ.src e₂))
  (hp : ∀ i ∈ p.steps, i.1 ∉ C) (hq : ∀ i ∈ q.steps, i.1 ∉ C)

open LGT.Lattice LGT.Lattice.Path in
/-- **A rectangular Wilson loop by row operators.** On `N = t + 2 + s` layers the integral of the
trace of the rectangle of height `t + 1` against the norm is a sum of supertraces of products of
averaged row operators, of which those of the `t` layers between the two horizontal paths contain
the two vertical lines. -/
theorem integral_trace_rectangle_mul_fockInner (μ : Measure G) [IsProbabilityMeasure μ]
    (hD : Continuous D) (hDout : ∀ e, Continuous (Dout e)) (t s' : ℕ)
    (T : ZMod (t + 2 + s') → FermionicPEPS Γ Dm Dout Din)
    (O : ZMod (t + 2 + s') → ∀ x, vertexAlgebra n r s x) :
    ∫ g, (D ((rectangle he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq (t + 2 + s') (t + 1)).holonomy g)).trace *
        fockInner _ ((unroll C T).backgroundState g)
          (vertexObservable (unrollObservable (C := C) O) ((unroll C T).backgroundState g))
          ∂(Measure.pi fun _ : E × ZMod (t + 2 + s') ↦ μ) =
      2 ^ ((t + 2 + s') * Fintype.card (Mode n r s)) *
        ∑ y : l × l, ∑ z : l × l, LinearMap.trace ℂ _ (parityConj (Mode n r s) *
          ((T 0).weightedRow C (O 0) μ (fun g ↦ D (p.holonomy g) y.2 y.1) *
            ((List.range t).map fun i : ℕ ↦ (T (i + 1 : ℕ)).lineRow C (O (i + 1 : ℕ)) μ D
              (forward e₁ c₁) (forward e₂ c₂)).prod y z *
            (T (t + 1 : ℕ)).weightedRow C (O (t + 1 : ℕ)) μ (fun g ↦
              D ((forward e₂ c₂).holonomy g * (q.holonomy g)⁻¹ *
                ((forward e₁ c₁).holonomy g)⁻¹) z.1 z.2) *
            ((List.range s').map fun i : ℕ ↦
              (T (t + 2 + i : ℕ)).averagedRow C (O (t + 2 + i : ℕ)) μ).prod)) := by
  have hent : ∀ {F : (E → G) → Matrix l l ℂ}, CoordBounded F → ∀ a b,
      CoordBounded fun g ↦ F g a b := fun hF a b ↦ hF.map (Matrix.entryLinearMap ℂ ℂ a b)
  have h := integral_layers_lines μ
    (LinearMap.trace ℂ _ ∘ₗ LinearMap.mulLeft ℂ (parityConj (Mode n r s)))
    (F := fun j g ↦ (T j).rowTransfer C (O j) g)
    (u := fun g y ↦ D (p.holonomy g) y.2 y.1)
    (v := fun g z ↦ D ((forward e₂ c₂).holonomy g * (q.holonomy g)⁻¹ *
      ((forward e₁ c₁).holonomy g)⁻¹) z.1 z.2)
    (k := fun _ ↦ lineWeight D (forward e₁ c₁) (forward e₂ c₂))
    (fun j ↦ (T j).coordBounded_rowTransfer C (O j) hDout)
    (fun y ↦ hent (coordBounded_path hD p) _ _)
    (fun _ ↦ coordBounded_lineWeight hD (forward e₁ c₁) (forward e₂ c₂))
    (fun z ↦ by
      simp only [map_mul]
      exact hent (((coordBounded_path hD (forward e₂ c₂)).mul (coordBounded_path_inv hD q)).mul
        (coordBounded_path_inv hD (forward e₁ c₁))) z.1 z.2) t s'
  simp only [fockInner_unroll, mul_left_comm _ ((2 : ℂ) ^ _) _]
  rw [integral_const_mul]
  refine congrArg _ (Eq.trans (integral_congr_ae (.of_forall fun g ↦ ?_)) (h.trans ?_))
  · refine congrArg₂ (· * ·) ((congrArg (fun U ↦ (D U).trace)
      (holonomy_rectangle he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq g (t + 1))).trans ?_) rfl
    have h1 := trace_rectangle (D := D) (p.holonomy fun e ↦ g (e, 0))
      (q.holonomy fun e ↦ g (e, ((t + 1 : ℕ) : ZMod (t + 2 + s'))))
      (fun i ↦ (forward e₁ c₁).holonomy fun e ↦ g (e, ((i + 1 : ℕ) : ZMod (t + 2 + s'))))
      (fun i ↦ (forward e₂ c₂).holonomy fun e ↦ g (e, ((i + 1 : ℕ) : ZMod (t + 2 + s')))) t
    simp only [← Nat.cast_succ]
    exact h1
  · simp only [Nat.cast_zero]
    rfl

open LGT.Lattice LGT.Lattice.Path in
/-- **The expectation value of a rectangular Wilson loop by row operators.** On `N = t + 2 + s`
layers, for a representation `D` and a rectangle of height `t + 1`, the expectation value in the
gauged state is the quotient of two supertraces of products of averaged row operators; in the
numerator those of the `t` layers between the horizontal paths contain the two vertical lines.
Source: arXiv:1607.08115, `corr` and `Wline2`, lines 1245–1250 and 1389–1396. -/
theorem expect_rectangle (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hD : Continuous D) (hDout : ∀ e, Continuous (Dout e)) (t s' : ℕ)
    (T : ZMod (t + 2 + s') → FermionicPEPS Γ Dm Dout Din) :
    expect ((compactSystem (fun e : E × ZMod (t + 2 + s') ↦ r e.1)
        (fun e : E × ZMod (t + 2 + s') ↦ s e.1) (Γ.cyclicCover C (t + 2 + s'))
        (fun x : X × ZMod (t + 2 + s') ↦ Dm x.1) μ hD).wilsonLoop
        (rectangle he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq (t + 2 + s') (t + 1)))
        ((unroll C T).gaugedStateL2 μ fun e ↦ hDout e.1) =
      (∑ y : l × l, ∑ z : l × l, LinearMap.trace ℂ _ (parityConj (Mode n r s) *
          ((T 0).weightedRow C (noObservable n r s) μ (fun g ↦ D (p.holonomy g) y.2 y.1) *
            ((List.range t).map fun i : ℕ ↦ (T (i + 1 : ℕ)).lineRow C (noObservable n r s) μ D
              (forward e₁ c₁) (forward e₂ c₂)).prod y z *
            (T (t + 1 : ℕ)).weightedRow C (noObservable n r s) μ (fun g ↦
              D ((forward e₂ c₂).holonomy g * (q.holonomy g)⁻¹ *
                ((forward e₁ c₁).holonomy g)⁻¹) z.1 z.2) *
            ((List.range s').map fun i : ℕ ↦
              (T (t + 2 + i : ℕ)).averagedRow C (noObservable n r s) μ).prod))) /
        LinearMap.trace ℂ _ (parityConj (Mode n r s) * ((List.range (t + 2 + s')).map fun j : ℕ ↦
          (T j).averagedRow C (noObservable n r s) μ).prod) := by
  rw [expect_wilsonLoop, integral_mul_density, ← unrollObservable_noObservable (C := C)]
  refine (congrArg₂ (· / ·) (integral_trace_rectangle_mul_fockInner he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq
    μ hD hDout t s' T fun _ ↦ noObservable n r s)
    (integral_fockInner_unroll T μ hDout fun _ ↦ noObservable n r s)).trans ?_
  exact mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)

open LGT.Lattice LGT.Lattice.Path in
/-- **Wilson loops in a translation-invariant state are quotients of powers of the row operator.**
For equal layers on `N = t + 2 + s` rows, with `Φ̄` the averaged row operator and `𝕋` the row
operator with the two vertical lines,

`⟨W⟩ = Σ_{yz} Tr(Π Φ^p_y (𝕋^t)_{yz} Φ^q_z Φ̄^s) / Tr(Π Φ̄^N)`.

Source: arXiv:1607.08115, lines 1255–1263 and 1389–1396. -/
theorem expect_rectangle_translationInvariant (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (hD : Continuous D) (hDout : ∀ e, Continuous (Dout e)) (t s' : ℕ)
    (T : FermionicPEPS Γ Dm Dout Din) :
    expect ((compactSystem (fun e : E × ZMod (t + 2 + s') ↦ r e.1)
        (fun e : E × ZMod (t + 2 + s') ↦ s e.1) (Γ.cyclicCover C (t + 2 + s'))
        (fun x : X × ZMod (t + 2 + s') ↦ Dm x.1) μ hD).wilsonLoop
        (rectangle he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq (t + 2 + s') (t + 1)))
        ((unroll C fun _ ↦ T).gaugedStateL2 μ fun e ↦ hDout e.1) =
      (∑ y : l × l, ∑ z : l × l, LinearMap.trace ℂ _ (parityConj (Mode n r s) *
          (T.weightedRow C (noObservable n r s) μ (fun g ↦ D (p.holonomy g) y.2 y.1) *
            (T.lineRow C (noObservable n r s) μ D (forward e₁ c₁) (forward e₂ c₂) ^ t) y z *
            T.weightedRow C (noObservable n r s) μ (fun g ↦
              D ((forward e₂ c₂).holonomy g * (q.holonomy g)⁻¹ *
                ((forward e₁ c₁).holonomy g)⁻¹) z.1 z.2) *
            T.averagedRow C (noObservable n r s) μ ^ s'))) /
        LinearMap.trace ℂ _ (parityConj (Mode n r s) *
          T.averagedRow C (noObservable n r s) μ ^ (t + 2 + s')) := by
  have h := expect_rectangle he₁ c₁ hc₁ he₂ c₂ hc₂ p q hp hq μ hD hDout t s' fun _ ↦ T
  simpa only [List.map_const', List.length_range, List.prod_replicate] using h

end Rectangle

end FermionicPEPS

end LGT

end
