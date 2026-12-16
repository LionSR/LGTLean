/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementGauge
import LGTLean.Realization.GroupElementMatrix
import LGTLean.Rep.GaugeTwirl
import Mathlib.Data.Matrix.PEquiv
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Gauge-invariant operators of a pure gauge theory of a finite group

For a finite group `G`, any finite lattice and the links in the group-element basis, the operators
of the pure gauge theory are the matrices `O = Σ c(q, q') |q⟩⟨q'|` indexed by the configurations
`q` of group elements on the links (`LGT.GroupElement.matrixSystem`), and a gauge transformation
`k` is the permutation matrix of `q ↦ k · q`, `(k · q)(e) = k(src e) q(e) k(dst e)⁻¹`. Hence:

* an operator commutes with the gauge transformation `k` exactly when its coefficients are
  invariant under the simultaneous action of `k` on both configurations,
  `c(k · q, k · q') = c(q, q')`; for an operator diagonal in the group-element basis, a function
  `f` of the configuration, this says that `f` is constant on gauge orbits;
* when `|G|` is invertible, the gauge-invariant operators are spanned by the twirls
  `𝒫[|q⟩⟨q'|]` of the product operators `|q⟩⟨q'| = ⊗_e |q_e⟩⟨q'_e|`, the twirl `𝒫` over all the
  vertices (`LGT.GaugeSystem.gaugeTwirl`) being the average of the conjugates by all gauge
  transformations;
* over a nontrivial ring their dimension is the number of orbits of the gauge group `G^V` on
  pairs of configurations, and by Burnside's lemma this number times `|G|^{|V|}` is
  `Σ_k |Fix(k)|²`, with `Fix(k)` the configurations fixed by `k`.

These statements answer, for a finite gauge group in the group-element basis, which operators
are gauge invariant; arXiv:1503.02312v2 asserts (file `progrep.tex`, lines 807–812) that they are
the traces of products of group elements along closed loops and the strings bounded by matter.
For a nonabelian group the loops of one representation do not suffice:
`LGTLean/Realization/GroupElementLoopAutomorphism.lean`.

**Scope restriction (finite gauge group, pure theory):** the source speaks of every lattice gauge
theory, with matter; here the group is finite, the links are in the group-element basis and there
is no matter. Recorded in `docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

The gauge transformations in the group-element basis are those of Zohar and Burrello,
arXiv:1409.3085v2, line 362 and lines 367–370 (`LGT.GroupElement.gauge_tensorBasis`).

`Matrix.commute_toPEquiv_toMatrix_iff` mentions no gauge theory; it is stated here until it
moves to QICLean with the other facts on permutation matrices.

## Main definitions

* `LGT.GroupElement.pureMatrixSystem` — the pure gauge theory on configuration matrices.
* `LGT.GroupElement.gaugeConfig` — the action of a gauge transformation on configurations.
* `LGT.GroupElement.gaugePairAction` — the gauge group acting on pairs of link configurations.

## Main results

* `LGT.GroupElement.pureMatrixSystem_gauge` — a gauge transformation is a permutation matrix.
* `LGT.GroupElement.commute_gauge_iff` — **an operator commutes with a gauge transformation exactly
  when its coefficients are invariant under the simultaneous action**.
* `LGT.GroupElement.commute_gauge_diagonal_iff` — the diagonal case.
* `LGT.GroupElement.commute_gauge_iff_mem_span` — **the gauge-invariant operators are spanned by
  the twirls of the product operators `|q⟩⟨q'|`**.
* `LGT.GroupElement.finrank_centralizer_gauge` — their dimension is the number of orbits on pairs.
* `LGT.GroupElement.finrank_centralizer_gauge_mul` — Burnside's count of that number.
-/

open Matrix

noncomputable section

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜]

/-- **A matrix commutes with the permutation matrix of `τ` exactly when its entries are invariant
under `τ`**: `O (τ i) (τ j) = O i j`. -/
theorem commute_toPEquiv_toMatrix_iff (τ : ι ≃ ι) (O : Matrix ι ι 𝕜) :
    Commute (τ.toPEquiv.toMatrix : Matrix ι ι 𝕜) O ↔ ∀ i j, O (τ i) (τ j) = O i j := by
  rw [Commute, SemiconjBy, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  constructor
  · intro h i j
    simpa using congrFun (congrFun h i) (τ j)
  · intro h
    ext i j
    simp only [submatrix_apply, id]
    rw [← h i (τ.symm j), Equiv.apply_symm_apply]

end Matrix

namespace LGT

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n 𝕜) {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)

/-- **The pure gauge theory on configuration matrices**: `LGT.GroupElement.pureSystem` written in
the product basis of the configurations of group elements on the links. -/
abbrev pureMatrixSystem :=
  matrixSystem (𝕜 := 𝕜) (XM := fun _ : V ↦ Unit) Λ fun _ ↦ Matter.trivial D _

variable {Λ}

/-- The action of a gauge transformation on the configurations, ordered as in
`LGT.GroupElement.configBasis` (links first): `LGT.GroupElement.gaugePerm` with the two factors
exchanged. -/
def gaugeConfig (k : V → G) : (E → G) × (V → Unit) ≃ (E → G) × (V → Unit) :=
  (Equiv.prodComm _ _).trans ((gaugePerm (Λ := Λ) k).trans (Equiv.prodComm _ _))

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
@[simp]
theorem gaugeConfig_apply (k : V → G) (q : (E → G) × (V → Unit)) :
    gaugeConfig (Λ := Λ) k q = (gaugeAct (Λ := Λ) k q.1, q.2) :=
  rfl

variable (Λ) in
/-- **A gauge transformation is the permutation matrix of its action on the configurations**:
its entry at `(q, q')` is `1` if `q = k · q'` and `0` otherwise. -/
theorem pureMatrixSystem_gauge (k : V → G) :
    ((pureMatrixSystem (𝕜 := 𝕜) D Λ).gauge k : Matrix _ _ 𝕜) =
      (gaugeConfig (Λ := Λ) k).symm.toPEquiv.toMatrix := by
  have h : ∀ q, ((pureSystem (𝕜 := 𝕜) D Λ).gauge k : Module.End 𝕜 _)
      (configBasis 𝕜 G E (fun _ : V ↦ Unit) q) =
        configBasis 𝕜 G E (fun _ : V ↦ Unit) (gaugeConfig (Λ := Λ) k q) := fun q ↦ by
    rw [configBasis_apply, configBasis_apply]
    exact gauge_tensorBasis D k q.2 q.1
  ext q q'
  unfold pureMatrixSystem matrixSystem
  rw [GaugeSystem.coe_map_gauge]
  change LinearMap.toMatrixAlgEquiv (configBasis 𝕜 G E (fun _ : V ↦ Unit))
    ((pureSystem (𝕜 := 𝕜) D Λ).gauge k : Module.End 𝕜 _) q q' = _
  rw [LinearMap.toMatrixAlgEquiv_apply, h, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    Equiv.symm_apply_eq]
  exact if_congr eq_comm rfl rfl

/-- **An operator commutes with a gauge transformation exactly when its coefficients are invariant
under the simultaneous action on both configurations**: `O (k · q) (k · q') = O q q'`. -/
theorem commute_gauge_iff (k : V → G)
    (O : Matrix ((E → G) × (V → Unit)) ((E → G) × (V → Unit)) 𝕜) :
    Commute ((pureMatrixSystem (𝕜 := 𝕜) D Λ).gauge k : Matrix _ _ 𝕜) O ↔
      ∀ q q', O (gaugeConfig (Λ := Λ) k q) (gaugeConfig (Λ := Λ) k q') = O q q' := by
  rw [pureMatrixSystem_gauge, Matrix.commute_toPEquiv_toMatrix_iff]
  constructor
  · intro h q q'
    have := h (gaugeConfig (Λ := Λ) k q) (gaugeConfig (Λ := Λ) k q')
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    exact this.symm
  · intro h q q'
    have := h ((gaugeConfig (Λ := Λ) k).symm q) ((gaugeConfig (Λ := Λ) k).symm q')
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this.symm

/-- **An operator diagonal in the group-element basis commutes with a gauge transformation
exactly when its function of the configuration is invariant.** -/
theorem commute_gauge_diagonal_iff (k : V → G) (f : (E → G) × (V → Unit) → 𝕜) :
    Commute ((pureMatrixSystem (𝕜 := 𝕜) D Λ).gauge k : Matrix _ _ 𝕜) (diagonal f) ↔
      ∀ q, f (gaugeConfig (Λ := Λ) k q) = f q := by
  rw [commute_gauge_iff]
  refine ⟨fun h q ↦ by simpa using h q q, fun h q q' ↦ ?_⟩
  rcases eq_or_ne q q' with rfl | hq
  · rw [diagonal_apply_eq, diagonal_apply_eq, h]
  · rw [diagonal_apply_ne _ hq, diagonal_apply_ne _ ((gaugeConfig (Λ := Λ) k).injective.ne hq)]

variable [Invertible (Fintype.card G : 𝕜)]

/-- **The gauge-invariant operators are spanned by the twirls of the product operators**: an
operator commutes with every gauge transformation exactly when it is a linear combination of the
twirls `𝒫[|q⟩⟨q'|]` over all the vertices, `|q⟩⟨q'| = ⊗_e |q_e⟩⟨q'_e|` the product operator of
two configurations. The twirl is that of arXiv:1407.1025v2, lines 119–123. -/
theorem commute_gauge_iff_mem_span
    (O : Matrix ((E → G) × (V → Unit)) ((E → G) × (V → Unit)) 𝕜) :
    (∀ k : V → G, Commute ((pureMatrixSystem (𝕜 := 𝕜) D Λ).gauge k : Matrix _ _ 𝕜) O) ↔
      O ∈ Submodule.span 𝕜 (Set.range fun x : ((E → G) × (V → Unit)) × ((E → G) × (V → Unit)) ↦
        (pureMatrixSystem (𝕜 := 𝕜) D Λ).gaugeTwirl Finset.univ (single x.1 x.2 (1 : 𝕜))) := by
  constructor
  · intro hO
    have h1 : (pureMatrixSystem (𝕜 := 𝕜) D Λ).gaugeTwirl Finset.univ O = O :=
      GaugeSystem.gaugeTwirl_eq_self _ fun _ ↦ hO _
    rw [← h1, matrix_eq_sum_single O, map_sum]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun q' _ ↦ ?_
    rw [show single q q' (O q q') = O q q' • single q q' (1 : 𝕜) by
      rw [smul_single, smul_eq_mul, mul_one], map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q, q'), rfl⟩)
  · intro hO k
    induction hO using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact GaugeSystem.commute_gauge_gaugeTwirl_univ _ _ k
    | zero => exact Commute.zero_right _
    | add x y _ _ hx hy => exact hx.add_right hy
    | smul a x _ hx => exact hx.smul_right a

omit [Invertible (Fintype.card G : 𝕜)]

/-! ### Dimension -/

variable (G Λ) in
/-- **The gauge group acting on pairs of link configurations**, by the action of
`LGT.GroupElement.gaugeAct` on both. -/
abbrev gaugePairAction : MulAction (V → G) ((E → G) × (E → G)) where
  smul k x := (gaugeAct (Λ := Λ) k x.1, gaugeAct (Λ := Λ) k x.2)
  one_smul x := by
    change (gaugeAct (Λ := Λ) 1 x.1, gaugeAct (Λ := Λ) 1 x.2) = x
    simp [gaugeAct_one]
  mul_smul k k' x := by
    change (gaugeAct (Λ := Λ) (k * k') x.1, gaugeAct (Λ := Λ) (k * k') x.2) =
      (gaugeAct (Λ := Λ) k (gaugeAct (Λ := Λ) k' x.1),
        gaugeAct (Λ := Λ) k (gaugeAct (Λ := Λ) k' x.2))
    simp [gaugeAct_gaugeAct]

variable (G Λ) in
/-- Two pairs of link configurations are related when one gauge transformation maps the first
pair to the second: the orbits of `LGT.GroupElement.gaugePairAction`. -/
abbrev gaugePairSetoid : Setoid ((E → G) × (E → G)) :=
  @MulAction.orbitRel _ _ _ (gaugePairAction G Λ)

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem gaugePairSetoid_iff (x y : (E → G) × (E → G)) :
    gaugePairSetoid G Λ x y ↔
      ∃ k : V → G, (gaugeAct (Λ := Λ) k y.1, gaugeAct (Λ := Λ) k y.2) = x :=
  Iff.rfl

variable (Λ) in
/-- The gauge-invariant operators as functions on the orbits of pairs of link configurations. -/
def centralizerGaugeEquiv :
    Subalgebra.centralizer 𝕜
        (Set.range fun k : V → G ↦ ((pureMatrixSystem (𝕜 := 𝕜) D Λ).gauge k).val) ≃ₗ[𝕜]
      (Quotient (gaugePairSetoid G Λ) → 𝕜) where
  toFun O := Quotient.lift (fun x ↦ O.1 (x.1, default) (x.2, default)) (by
    rintro x y ⟨k, rfl⟩
    have hk := (commute_gauge_iff D k O.1).mp
      ((Subalgebra.mem_centralizer_iff 𝕜).mp O.2 _ ⟨k, rfl⟩)
    exact hk (y.1, default) (y.2, default))
  invFun f := ⟨of fun q q' ↦ f ⟦(q.1, q'.1)⟧, by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨k, rfl⟩
    refine (commute_gauge_iff D k _).mpr fun q q' ↦ ?_
    simp only [of_apply, gaugeConfig_apply]
    exact congrArg f (Quotient.sound (s := gaugePairSetoid G Λ) ⟨k, rfl⟩)⟩
  left_inv O := by
    ext q q'
    change O.1 (q.1, default) (q'.1, default) = O.1 q q'
    rw [show ((q.1, default) : (E → G) × (V → Unit)) = q from
        Prod.ext rfl (Subsingleton.elim _ _),
      show ((q'.1, default) : (E → G) × (V → Unit)) = q' from
        Prod.ext rfl (Subsingleton.elim _ _)]
  right_inv f := by
    funext x
    induction x using Quotient.ind
    rfl
  map_add' O O' := by
    funext x
    induction x using Quotient.ind
    rfl
  map_smul' a O := by
    funext x
    induction x using Quotient.ind
    rfl

/-- **The dimension of the space of gauge-invariant operators is the number of gauge orbits of
pairs of link configurations.** -/
theorem finrank_centralizer_gauge [Nontrivial 𝕜] :
    Module.finrank 𝕜 (Subalgebra.centralizer 𝕜
        (Set.range fun k : V → G ↦ ((pureMatrixSystem (𝕜 := 𝕜) D Λ).gauge k).val)) =
      Nat.card (Quotient (gaugePairSetoid G Λ)) := by
  classical
  rw [(centralizerGaugeEquiv D Λ).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- **Burnside's count**: the dimension of the space of gauge-invariant operators times
`|G|^{|V|}` is the sum over the gauge transformations `k` of the square of the number of link
configurations fixed by `k`. -/
theorem finrank_centralizer_gauge_mul [Nontrivial 𝕜] :
    Module.finrank 𝕜 (Subalgebra.centralizer 𝕜
        (Set.range fun k : V → G ↦ ((pureMatrixSystem (𝕜 := 𝕜) D Λ).gauge k).val)) *
        Fintype.card G ^ Fintype.card V =
      ∑ k : V → G, Nat.card {g : E → G // gaugeAct (Λ := Λ) k g = g} ^ 2 := by
  classical
  let _ := gaugePairAction G Λ
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (V → G) ((E → G) × (E → G))
  rw [finrank_centralizer_gauge, Nat.card_eq_fintype_card, ← Fintype.card_fun, ← hB]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, sq, ← Nat.card_prod]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun x ↦ ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun g ↦ gaugeAct (Λ := Λ) k g = g)
      (q := fun g ↦ gaugeAct (Λ := Λ) k g = g)))
  change (gaugeAct (Λ := Λ) k x.1, gaugeAct (Λ := Λ) k x.2) = x ↔ _
  exact Prod.ext_iff

end GroupElement

end LGT

end
