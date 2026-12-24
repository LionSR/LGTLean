/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MatrixCommutant
import LGTLean.Realization.GroupElementGauging
import LGTLean.Realization.GroupElementMatrix
import LGTLean.Rep.GaugeTwirl

/-!
# Gauge-invariant operators of a finite group with matter

For a finite group `G`, any finite lattice, the links in the group-element basis and
finite-dimensional matter at the vertices, with basis states indexed by `XM v` and a gauge
action `u_v` of `G` (`LGT.Matter`), the operators are the matrices
`O = Σ c(q, q') |q⟩⟨q'|` indexed by the configurations `q = (g, m)`, a group element `g_e` on
every link and a basis state `m_v` at every vertex (`LGT.GroupElement.matrixSystem`). The entry of
the gauge transformation `k` at `(q, q')` vanishes unless `g = k · g'`,
`(k · g)(e) = k(src e) g(e) k(dst e)⁻¹`, and is then `∏_v ⟨m_v| u_v(k_v) |m'_v⟩`. Hence:

* when `|G|` is invertible, the gauge-invariant operators are spanned by the twirls
  `𝒫[|q⟩⟨q'|]` of the product operators `|q⟩⟨q'| = ⊗_e |g_e⟩⟨g'_e| ⊗ ⊗_v |m_v⟩⟨m'_v|`, the
  twirl `𝒫` over all the vertices (`LGT.GaugeSystem.gaugeTwirl`) being the average of the
  conjugates by all gauge transformations. This is the instance for the matrix units of the
  statement for any gauge system and any spanning family
  (`LGT.GaugeSystem.commute_gauge_iff_mem_span_gaugeTwirl`);
* over a field in which `|G|` is invertible their dimension times `|G|^{|V|}` is
  `Σ_k |Fix(k)|² ∏_v χ_v(k_v) χ_v(k_v⁻¹)`, with `Fix(k)` the link configurations fixed by `k` and
  `χ_v` the character of the matter at `v`: the trace of `Θ_k` is `|Fix(k)| ∏_v χ_v(k_v)`, and
  the dimension of a commutant is the average of `tr ρ(k) tr ρ(k⁻¹)`
  (`Matrix.finrank_centralizer_mul_card`);
* when the charges permute the basis states of the matter (`u_v(h) |x⟩ = |h • x⟩` for an action
  of `G` on `XM v`, as for Higgs matter in the group-element basis and for no matter), a gauge
  transformation is the permutation matrix of `q ↦ k · q = (k · g, (k_v • m_v)_v)`. An operator
  is then gauge invariant exactly when its coefficients are invariant under the simultaneous
  action on both configurations, the twirl of `|q⟩⟨q'|` is the orbit average
  `|G|^{-|V|} Σ_k |k · q⟩⟨k · q'|`, and over a nontrivial ring the dimension is the number of
  orbits on pairs of configurations, which times `|G|^{|V|}` is
  `Σ_k (|Fix(k)| ∏_v |Fix_v(k_v)|)²` (Burnside's lemma, `Matrix.finrank_centralizer_toPerm_mul`).
  The pure gauge theory is the case of one matter state at every vertex;
* with Higgs matter, the diagonal operator `c(m_x⁻¹ hol_p(g) m_y)` of a path `p` from `x` to `y`
  is gauge invariant for every function `c` on `G`: the string bounded by matter in the
  group-element basis.

These statements answer, for a finite gauge group in the group-element basis, which operators
are gauge invariant; arXiv:1503.02312v2 asserts (file `progrep.tex`, lines 807–812) that they are
the traces of products of group elements along closed loops and the strings bounded by matter.
For a nonabelian group the loops of one representation do not suffice:
`LGTLean/Realization/GroupElementLoopAutomorphism.lean`.

**Scope restriction (finite gauge group):** the source speaks of every lattice gauge theory;
here the group is finite, the links are in the group-element basis and the matter at a vertex is
finite-dimensional. Recorded in `docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

The gauge transformations in the group-element basis are those of Zohar and Burrello,
arXiv:1409.3085v2, line 362 and lines 367–370 (`LGT.GroupElement.gauge_tensorBasis`), and on the
matter those of lines 148–153; the twirl is that of arXiv:1407.1025v2, lines 119–123.

## Main definitions

* `LGT.GroupElement.configAction` — the gauge group acting on configurations of links and matter
  whose charges permute the basis states.
* `LGT.GroupElement.gaugeConfig` — the action of a gauge transformation on configurations.
* `LGT.GroupElement.configPairSetoid` — the gauge orbits of pairs of configurations.
* `LGT.GroupElement.pureMatrixSystem` — the pure gauge theory on configuration matrices.

## Main results

* `LGT.GroupElement.matrixSystem_gauge_apply` — the entries of a gauge transformation.
* `LGT.GroupElement.trace_matrixSystem_gauge` — its trace.
* `LGT.GroupElement.commute_gauge_iff_mem_span` — **the gauge-invariant operators with matter are
  spanned by the twirls of the product operators**.
* `LGT.GroupElement.finrank_centralizer_gauge_mul_card` — **their dimension by characters**.
* `LGT.GroupElement.commute_gauge_iff`, `LGT.GroupElement.commute_gauge_diagonal_iff` — for
  matter whose charges permute the basis states, invariance of the coefficients.
* `LGT.GroupElement.gaugeTwirl_single` — the twirl of a product operator is its orbit average.
* `LGT.GroupElement.finrank_centralizer_gauge` — the dimension is the number of orbits on pairs.
* `LGT.GroupElement.finrank_centralizer_gauge_mul` — Burnside's count with matter, and
  `LGT.GroupElement.finrank_centralizer_pureGauge_mul` for the pure theory.
* `LGT.GroupElement.commute_gauge_diagonal_higgsString` — strings bounded by Higgs matter are
  gauge invariant.
-/

open Matrix Module
open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GroupElement

section CommRing

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n 𝕜} {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] {XM : V → Type*} [∀ v, Fintype (XM v)]
  [∀ v, DecidableEq (XM v)] (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End 𝕜 (XM v →₀ 𝕜)))

omit [Fintype G] [DecidableEq G] [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)] in
/-- A gauge transformation sends the product basis state of `(g, m)` to the product of the
charged matter states `u_v(k_v) |m_v⟩` and the link configuration `k · g`. -/
theorem system_gauge_configBasis (k : V → G) (q : (E → G) × (∀ v, XM v)) :
    ((system Λ matter).gauge k : Module.End 𝕜 _) (configBasis 𝕜 G E XM q) =
      PiTensorProduct.tprod 𝕜 (fun v ↦
          ((matter v).charge (k v) : Module.End 𝕜 (XM v →₀ 𝕜)) (Finsupp.single (q.2 v) 1)) ⊗ₜ
        basisVec 𝕜 (gaugeAct (Λ := Λ) k q.1) := by
  rw [configBasis_apply]
  change ((system Λ matter).gauge k).val
    (PiTensorProduct.tprod 𝕜 (fun v ↦ Finsupp.single (q.2 v) (1 : 𝕜)) ⊗ₜ
      PiTensorProduct.tprod 𝕜 (fun e ↦ Finsupp.single (q.1 e) (1 : 𝕜))) = _
  rw [GaugeSystem.tensor_gauge_tprod, basisVec]
  congr 2
  funext e
  exact leftRight_single _ _ _ _

/-- **The entries of a gauge transformation in the product basis of the configurations**: the
entry at `((g, m), (g', m'))` vanishes unless `g = k · g'`, and is then the product over the
vertices of the entries `⟨m_v| u_v(k_v) |m'_v⟩` of the charges. -/
theorem matrixSystem_gauge_apply (k : V → G) (q q' : (E → G) × (∀ v, XM v)) :
    ((matrixSystem Λ matter).gauge k : Matrix _ _ 𝕜) q q' =
      if q.1 = gaugeAct (Λ := Λ) k q'.1 then
        ∏ v, ((matter v).charge (k v) : Module.End 𝕜 (XM v →₀ 𝕜))
          (Finsupp.single (q'.2 v) 1) (q.2 v)
      else 0 := by
  unfold matrixSystem configurationSystem
  rw [GaugeSystem.coe_map_gauge]
  change LinearMap.toMatrixAlgEquiv (configBasis 𝕜 G E XM)
    ((system Λ matter).gauge k : Module.End 𝕜 _) q q' = _
  rw [LinearMap.toMatrixAlgEquiv_apply, system_gauge_configBasis, configBasis,
    configurationBasis,
    Module.Basis.repr_reindex_apply, tensorBasisBasis, ← basisVecBasis_apply,
    show (Equiv.prodComm _ _).symm q = (q.2, q.1) from rfl,
    Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self, basisVecBasis,
    Basis.piTensorProduct_repr_tprod_apply]
  simp [Finsupp.single_apply, eq_comm]

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [∀ v, DecidableEq (XM v)] in
/-- The trace of a charge is the sum of its diagonal entries in the basis of the matter
states. -/
theorem trace_charge (v : V) (g : G) :
    LinearMap.trace 𝕜 _ ((matter v).charge g : Module.End 𝕜 (XM v →₀ 𝕜)) =
      ∑ x, ((matter v).charge g : Module.End 𝕜 (XM v →₀ 𝕜)) (Finsupp.single x 1) x := by
  classical
  rw [LinearMap.trace_eq_matrix_trace 𝕜 Finsupp.basisSingleOne, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne,
    Finsupp.basisSingleOne_repr]
  rfl

/-- **The trace of a gauge transformation** is the number of link configurations it fixes times
the product over the vertices of the traces of the charges. -/
theorem trace_matrixSystem_gauge (k : V → G) :
    trace ((matrixSystem Λ matter).gauge k).val =
      Nat.card {g : E → G // gaugeAct (Λ := Λ) k g = g} *
        ∏ v, LinearMap.trace 𝕜 _ ((matter v).charge (k v) : Module.End 𝕜 (XM v →₀ 𝕜)) := by
  classical
  simp only [Matrix.trace, Matrix.diag, matrixSystem_gauge_apply, Fintype.sum_prod_type,
    trace_charge, Fintype.prod_sum]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.cast_card, Finset.sum_mul,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg : gaugeAct (Λ := Λ) k g = g
  · simp [hg]
  · simp [hg, Ne.symm hg]

/-- **The gauge-invariant operators with matter are spanned by the twirls of the product
operators**: an operator commutes with every gauge transformation exactly when it is a linear
combination of the twirls `𝒫[|q⟩⟨q'|]` over all the vertices, with
`|q⟩⟨q'| = ⊗_e |g_e⟩⟨g'_e| ⊗ ⊗_v |m_v⟩⟨m'_v|` the product of link and matter operators of two
configurations `q = (g, m)`, `q' = (g', m')`. The twirl is that of arXiv:1407.1025v2,
lines 119–123. -/
theorem commute_gauge_iff_mem_span [Invertible (Fintype.card G : 𝕜)]
    (O : Matrix ((E → G) × (∀ v, XM v)) ((E → G) × (∀ v, XM v)) 𝕜) :
    (∀ k : V → G, Commute ((matrixSystem Λ matter).gauge k : Matrix _ _ 𝕜) O) ↔
      O ∈ Submodule.span 𝕜 (Set.range fun x : ((E → G) × (∀ v, XM v)) × ((E → G) × (∀ v, XM v)) ↦
        (matrixSystem Λ matter).gaugeTwirl Finset.univ (single x.1 x.2 (1 : 𝕜))) :=
  GaugeSystem.commute_gauge_iff_mem_span_gaugeTwirl _ span_range_single_one O

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
/-- A gauge transformation and its inverse fix the same link configurations. -/
theorem gaugeAct_inv_eq_self_iff (k : V → G) (g : E → G) :
    gaugeAct (Λ := Λ) k⁻¹ g = g ↔ gaugeAct (Λ := Λ) k g = g := by
  constructor
  · intro h
    conv_lhs => rw [← h]
    rw [gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]
  · intro h
    conv_lhs => rw [← h]
    rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]

end CommRing

section Field

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n 𝕜} {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] {XM : V → Type*} [∀ v, Fintype (XM v)]
  [∀ v, DecidableEq (XM v)] (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End 𝕜 (XM v →₀ 𝕜)))

/-- **The character count of the gauge-invariant operators with matter**: over a field in which
`|G|` is invertible, the dimension of the space of gauge-invariant operators times `|G|^{|V|}`
is the sum over the gauge transformations `k` of `|Fix(k)|² ∏_v χ_v(k_v) χ_v(k_v⁻¹)`, with
`Fix(k)` the link configurations fixed by `k` and `χ_v` the character of the matter at `v`. -/
theorem finrank_centralizer_gauge_mul_card [Invertible (Fintype.card G : 𝕜)] :
    (finrank 𝕜 (Subalgebra.centralizer 𝕜
        (Set.range fun k : V → G ↦ ((matrixSystem Λ matter).gauge k).val)) : 𝕜) *
        (Fintype.card G : 𝕜) ^ Fintype.card V =
      ∑ k : V → G, (Nat.card {g : E → G // gaugeAct (Λ := Λ) k g = g} : 𝕜) ^ 2 *
        ∏ v, LinearMap.trace 𝕜 _ ((matter v).charge (k v) : Module.End 𝕜 (XM v →₀ 𝕜)) *
          LinearMap.trace 𝕜 _ ((matter v).charge (k v)⁻¹ : Module.End 𝕜 (XM v →₀ 𝕜)) := by
  have hcard : (Fintype.card G : 𝕜) ^ Fintype.card V = (Fintype.card (V → G) : 𝕜) := by
    rw [Fintype.card_fun, Nat.cast_pow]
  have : Invertible (Fintype.card (V → G) : 𝕜) := by
    rw [← hcard]
    exact invertiblePow _ _
  rw [hcard, Matrix.finrank_centralizer_mul_card]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trace_matrixSystem_gauge, trace_matrixSystem_gauge,
    Nat.card_congr (Equiv.subtypeEquivRight (gaugeAct_inv_eq_self_iff Λ k)),
    Finset.prod_mul_distrib]
  simp only [Pi.inv_apply]
  ring

end Field

/-! ### Matter whose charges permute the basis states -/

section Permutation

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n 𝕜} {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E} {XM : V → Type*}
  [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)] [∀ v, MulAction G (XM v)]
  {matter : ∀ v, Matter D (Module.End 𝕜 (XM v →₀ 𝕜))}

variable (G Λ XM) in
/-- **The gauge group acting on the configurations of links and matter**:
`k · (g, m) = (k · g, (k_v • m_v)_v)`, with `LGT.GroupElement.gaugeAct` on the links and the
given actions of `G` on the basis states of the matter. -/
abbrev configAction : MulAction (V → G) ((E → G) × ∀ v, XM v) where
  smul k q := (gaugeAct (Λ := Λ) k q.1, fun v ↦ k v • q.2 v)
  one_smul q := by
    change (gaugeAct (Λ := Λ) 1 q.1, fun v ↦ (1 : V → G) v • q.2 v) = q
    simp [gaugeAct_one]
  mul_smul k k' q := by
    change (gaugeAct (Λ := Λ) (k * k') q.1, fun v ↦ (k * k') v • q.2 v) =
      (gaugeAct (Λ := Λ) k (gaugeAct (Λ := Λ) k' q.1), fun v ↦ k v • k' v • q.2 v)
    simp [gaugeAct_gaugeAct, mul_smul]

/-- The action of a gauge transformation on the configurations of links and matter, as a
permutation (`LGT.GroupElement.configAction`). -/
def gaugeConfig (k : V → G) : Equiv.Perm ((E → G) × ∀ v, XM v) :=
  @MulAction.toPerm _ _ _ (configAction G Λ XM) k

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)] in
@[simp]
theorem gaugeConfig_apply (k : V → G) (q : (E → G) × ∀ v, XM v) :
    gaugeConfig (Λ := Λ) k q = (gaugeAct (Λ := Λ) k q.1, fun v ↦ k v • q.2 v) :=
  rfl

variable (G Λ XM) in
/-- Two pairs of configurations are related when one gauge transformation maps the first pair
to the second: the orbits of the gauge group on pairs of configurations. -/
abbrev configPairSetoid : Setoid (((E → G) × ∀ v, XM v) × ((E → G) × ∀ v, XM v)) :=
  @MulAction.orbitRel _ _ _ (@Prod.mulAction _ _ _ _ (configAction G Λ XM) (configAction G Λ XM))

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)] in
/-- Two pairs of configurations are in the same orbit when one gauge transformation maps the
second to the first. -/
theorem configPairSetoid_iff (x y : ((E → G) × ∀ v, XM v) × ((E → G) × ∀ v, XM v)) :
    configPairSetoid G Λ XM x y ↔
      ∃ k : V → G, (gaugeConfig (Λ := Λ) k y.1, gaugeConfig (Λ := Λ) k y.2) = x :=
  Iff.rfl

variable (hm : ∀ v (g : G) (x : XM v),
  ((matter v).charge g : Module.End 𝕜 (XM v →₀ 𝕜)) (Finsupp.single x 1) = Finsupp.single (g • x) 1)
include hm

/-- **A gauge transformation is the permutation matrix of its action on the configurations**
when the charges permute the basis states of the matter: its entry at `(q, q')` is `1` if
`q = k · q'` and `0` otherwise. -/
theorem matrixSystem_gauge_of_perm (k : V → G) :
    ((matrixSystem Λ matter).gauge k).val =
      (gaugeConfig (Λ := Λ) k).symm.toPEquiv.toMatrix := by
  ext q q'
  rw [matrixSystem_gauge_apply]
  simp only [hm, Finsupp.single_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq, gaugeConfig_apply, Prod.ext_iff,
    funext_iff, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, true_implies,
    ite_and]
  by_cases h1 : q.1 = gaugeAct (Λ := Λ) k q'.1 <;> simp [h1, eq_comm]

/-- **An operator commutes with a gauge transformation exactly when its coefficients are invariant
under the simultaneous action on both configurations**: `O (k · q) (k · q') = O q q'`. -/
theorem commute_gauge_iff (k : V → G)
    (O : Matrix ((E → G) × ∀ v, XM v) ((E → G) × ∀ v, XM v) 𝕜) :
    Commute ((matrixSystem Λ matter).gauge k).val O ↔
      ∀ q q', O (gaugeConfig (Λ := Λ) k q) (gaugeConfig (Λ := Λ) k q') = O q q' := by
  rw [matrixSystem_gauge_of_perm hm]
  exact @Matrix.commute_toPerm_symm_iff _ _ _ _ _ _ _ (configAction G Λ XM) k O

/-- **An operator diagonal in the product basis commutes with a gauge transformation exactly
when its function of the configuration is invariant.** -/
theorem commute_gauge_diagonal_iff (k : V → G) (f : (E → G) × (∀ v, XM v) → 𝕜) :
    Commute ((matrixSystem Λ matter).gauge k).val (diagonal f) ↔
      ∀ q, f (gaugeConfig (Λ := Λ) k q) = f q := by
  rw [commute_gauge_iff hm]
  refine ⟨fun h q ↦ by simpa using h q q, fun h q q' ↦ ?_⟩
  rcases eq_or_ne q q' with rfl | hq
  · rw [diagonal_apply_eq, diagonal_apply_eq, h]
  · rw [diagonal_apply_ne _ hq, diagonal_apply_ne _ ((gaugeConfig (Λ := Λ) k).injective.ne hq)]

/-- **Conjugating a product operator by a gauge transformation moves both configurations**:
`Θ_k |q⟩⟨q'| Θ_k⁻¹ = |k · q⟩⟨k · q'|`, when the charges permute the basis states of the
matter. -/
theorem conj_gauge_single (k : V → G) (q q' : (E → G) × ∀ v, XM v) :
    conjAlgEquiv 𝕜 ((matrixSystem Λ matter).gauge k) (single q q' (1 : 𝕜)) =
      single (gaugeConfig (Λ := Λ) k q) (gaugeConfig (Λ := Λ) k q') 1 := by
  have hinv : (((matrixSystem Λ matter).gauge k)⁻¹ : (Matrix _ _ 𝕜)ˣ).val =
      (gaugeConfig (Λ := Λ) k).toPEquiv.toMatrix := by
    rw [← map_inv, matrixSystem_gauge_of_perm hm]
    congr 2
    refine Equiv.ext fun q ↦ (Equiv.symm_apply_eq _).mpr (Prod.ext ?_ (funext fun v ↦ ?_))
    · simp [gaugeAct_gaugeAct, gaugeAct_one]
    · simp [smul_smul]
  rw [conjAlgEquiv_apply, hinv, matrixSystem_gauge_of_perm hm, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  simp only [submatrix_apply, id, single_apply, Equiv.eq_symm_apply]

/-- **The twirl of a product operator is the average of its gauge orbit**:
`𝒫[|q⟩⟨q'|] = |G|^{-|V|} Σ_k |k · q⟩⟨k · q'|`, when the charges permute the basis states of the
matter. Together with `LGT.GroupElement.commute_gauge_iff_mem_span`, the gauge-invariant
operators are spanned by these orbit sums, one for each orbit of pairs of configurations. -/
theorem gaugeTwirl_single [Invertible (Fintype.card G : 𝕜)] (q q' : (E → G) × ∀ v, XM v) :
    (matrixSystem Λ matter).gaugeTwirl Finset.univ (single q q' (1 : 𝕜)) =
      ⅟(Fintype.card G : 𝕜) ^ Fintype.card V •
        ∑ k : V → G, single (gaugeConfig (Λ := Λ) k q) (gaugeConfig (Λ := Λ) k q') 1 := by
  rw [GaugeSystem.gaugeTwirl_apply, Finset.card_univ]
  congr 1
  let e : (Finset.univ → G) ≃ (V → G) :=
    { toFun := fun k v ↦ k ⟨v, Finset.mem_univ v⟩
      invFun := fun k v ↦ k v
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  have hk : GaugeSystem.extendGauge G Finset.univ k = e k :=
    funext fun v ↦ GaugeSystem.extendGauge_apply_of_mem k (Finset.mem_univ v)
  rw [hk, conj_gauge_single hm]

/-- When the charges permute the basis states, the gauge transformations are the permutation
matrices of their action on the configurations. -/
theorem range_gauge_eq_of_perm :
    (Set.range fun k : V → G ↦ ((matrixSystem Λ matter).gauge k).val) =
      Set.range fun k : V → G ↦
        ((gaugeConfig (Λ := Λ) k).symm.toPEquiv.toMatrix : Matrix _ _ 𝕜) :=
  congrArg Set.range (funext fun k ↦ matrixSystem_gauge_of_perm hm k)

/-- **The dimension of the space of gauge-invariant operators is the number of gauge orbits of
pairs of configurations**, when the charges permute the basis states of the matter. -/
theorem finrank_centralizer_gauge [Nontrivial 𝕜] :
    finrank 𝕜 (Subalgebra.centralizer 𝕜
        (Set.range fun k : V → G ↦ ((matrixSystem Λ matter).gauge k).val)) =
      Nat.card (Quotient (configPairSetoid G Λ XM)) := by
  rw [range_gauge_eq_of_perm hm]
  exact @Matrix.finrank_centralizer_toPerm _ _ _ _ _ _ _ (configAction G Λ XM) _

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)] hm in
/-- The configurations fixed by a gauge transformation are the fixed link configurations
together with a fixed matter state at every vertex. -/
def fixedConfigEquiv (k : V → G) :
    {q : (E → G) × ∀ v, XM v // gaugeConfig (Λ := Λ) k q = q} ≃
      {g : E → G // gaugeAct (Λ := Λ) k g = g} × ∀ v, MulAction.fixedBy (XM v) (k v) where
  toFun q := (⟨q.val.1, congrArg Prod.fst q.property⟩, fun v ↦ ⟨q.val.2 v,
    congrFun (congrArg Prod.snd q.property) v⟩)
  invFun p := ⟨(p.1.val, fun v ↦ (p.2 v).val),
    Prod.ext p.1.property (funext fun v ↦ (p.2 v).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Burnside's count with matter**: when the charges permute the basis states of the matter,
the dimension of the space of gauge-invariant operators times `|G|^{|V|}` is the sum over the
gauge transformations `k` of the square of the number of configurations fixed by `k`, which is
the number of link configurations fixed by `k` times, at every vertex, the number of matter
states fixed by `k_v`. -/
theorem finrank_centralizer_gauge_mul [Nontrivial 𝕜] :
    finrank 𝕜 (Subalgebra.centralizer 𝕜
        (Set.range fun k : V → G ↦ ((matrixSystem Λ matter).gauge k).val)) *
        Fintype.card G ^ Fintype.card V =
      ∑ k : V → G, (Nat.card {g : E → G // gaugeAct (Λ := Λ) k g = g} *
        ∏ v, Nat.card (MulAction.fixedBy (XM v) (k v))) ^ 2 := by
  rw [range_gauge_eq_of_perm hm, ← Fintype.card_fun]
  refine (@Matrix.finrank_centralizer_toPerm_mul _ _ _ _ _ _ _ (configAction G Λ XM) _
    _).trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Nat.card_pi, ← Nat.card_prod, ← Nat.card_congr (fixedConfigEquiv k)]
  rfl

end Permutation

/-! ### The pure gauge theory -/

section Pure

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n 𝕜) {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)

/-- **The pure gauge theory on configuration matrices**: `LGT.GroupElement.pureSystem` written in
the product basis of the configurations of group elements on the links. -/
abbrev pureMatrixSystem :=
  matrixSystem (𝕜 := 𝕜) (XM := fun _ : V ↦ Unit) Λ fun _ ↦ Matter.trivial D _

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] in
/-- With no matter the charges are trivial, and permute the single matter state. -/
theorem trivial_charge_single (_v : V) (g : G) (x : Unit) :
    ((Matter.trivial D (Module.End 𝕜 (Unit →₀ 𝕜))).charge g : Module.End 𝕜 (Unit →₀ 𝕜))
      (Finsupp.single x 1) = Finsupp.single (g • x) 1 := by
  rfl

/-- **Burnside's count for the pure gauge theory**: the dimension of the space of gauge-invariant
operators times `|G|^{|V|}` is the sum over the gauge transformations `k` of the square of the
number of link configurations fixed by `k`. -/
theorem finrank_centralizer_pureGauge_mul [Nontrivial 𝕜] :
    finrank 𝕜 (Subalgebra.centralizer 𝕜
        (Set.range fun k : V → G ↦ ((pureMatrixSystem (𝕜 := 𝕜) D Λ).gauge k).val)) *
        Fintype.card G ^ Fintype.card V =
      ∑ k : V → G, Nat.card {g : E → G // gaugeAct (Λ := Λ) k g = g} ^ 2 := by
  rw [finrank_centralizer_gauge_mul (trivial_charge_single D)]
  simp

end Pure

/-! ### Strings bounded by Higgs matter -/

section Higgs

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n 𝕜) {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] in
/-- The charges of Higgs matter permute the basis states by the left translations. -/
theorem higgsMatter_charge_single (a₀ : n) (_v : V) (g x : G) :
    ((higgsMatter D a₀).charge g : Module.End 𝕜 (G →₀ 𝕜)) (Finsupp.single x 1) =
      Finsupp.single (g • x) 1 :=
  leftHom_single _ _ _

/-- **A string bounded by Higgs matter is gauge invariant**: for a path `p` from `x` to `y` and
any function `c` on `G`, the operator diagonal in the group-element basis with entry
`c(m_x⁻¹ hol_p(g) m_y)` at the configuration `(g, m)` commutes with every gauge transformation.
In the group-element basis this is the string `ψ†_x U(p) ψ_y` bounded by matter of
arXiv:1503.02312v2, lines 807–812; unlike a Wilson loop, `c` need not be a class function. -/
theorem commute_gauge_diagonal_higgsString (a₀ : n) (c : G → 𝕜) {x y : V} (p : Λ.Path x y)
    (k : V → G) :
    Commute ((matrixSystem (XM := fun _ : V ↦ G) Λ fun _ ↦ higgsMatter D a₀).gauge k).val
      (diagonal fun q : (E → G) × (V → G) ↦ c ((q.2 x)⁻¹ * p.holonomy q.1 * q.2 y)) := by
  refine (commute_gauge_diagonal_iff (higgsMatter_charge_single D a₀) k _).mpr fun q ↦ ?_
  simp only [gaugeConfig_apply, holonomy_gaugeAct, smul_eq_mul]
  congr 1
  group

end Higgs

end GroupElement

end LGT

end
