/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementGauge
import LGTLean.Rep.GaussProjector
import Mathlib.RepresentationTheory.Invariants

/-!
# The gauging map of a finite group

Let `G` be a finite group whose order is invertible in the scalars, and let the vertices of a
finite lattice carry matter spaces `M_v` with gauge actions `u_v : G → GL(M_v)` (the charges of
`LGT.Matter`). The global symmetry is `U(g) = ⊗_v u_v(g)`. Put the group-element link `ℂ[G]` on
every link (`LGT.GroupElement.gaugeLink`). The **gauging map** sends a matter state `ψ` to the
gauge-invariant state

`G ψ = P (ψ ⊗ ⊗_e |1⟩_e)`,

with `P = ∏_v P_v` the projector onto the gauge-invariant subspace
(`LGT.GaugeSystem.gaugeProjector`). This file proves, on every finite lattice:

* the explicit form `G ψ = |G|^{-|V|} Σ_{k : V → G} (⊗_v u_v(k_v)) ψ ⊗ ⊗_e |k(src e) k(dst e)⁻¹⟩`;
* `G U(g) = G` for every `g`;
* `G O = 𝒢[O] G` for a symmetric on-site operator, with `𝒢[O] = O`, and for the matter hopping
  `O = Σ_a ψ†_a(x) ψ_a(y)` with `𝒢[O] = Σ_{a b} ψ†_a(x) W_{ab}(p) ψ_b(y)` the hopping term along
  any path `p` from `x` to `y`, `W(p)` its Wilson line: the minimal coupling, and for a single link
  the gauged hopping of the source;
* on a connected lattice, the ungauging `J† G = |G|^{1 - |V|} Π_triv`, where `J ψ = ψ ⊗ ⊗_e |1⟩`,
  `J†` projects every link onto `|1⟩` (the adjoint of `J` for the orthonormal group-element basis)
  and `Π_triv = |G|⁻¹ Σ_g U(g)` is the projection onto the invariants of the global symmetry.
  Since `P` is an orthogonal projection, `J† G = J† P J = G† G`. Hence `G ψ = 0` exactly when
  `Π_triv ψ = 0`, and `G` is injective on symmetric states.

For the two kinds of terms above the gauged operator is given in the closed form the source
computes for it, and `LGT.GroupElement.gaugingMap_apply_of_commute` reduces every further case to
two properties of the gauged operator (gauge invariance and its action on `ψ ⊗ ⊗_e |1⟩`). The
general twirl `𝒢_Γ[O] = 𝒫_Γ[O ⊗ |1⟩⟨1|]` of the source is
`LGT.GroupElement.operatorGauging` (`LGTLean/Realization/GroupElementTwirl.lean`).

## Conventions

The library transforms a link by the left translation at its source and the right translation
at its target (`docs/plan.md`, section 2.4); the source uses `R` on outgoing and `L` on incoming
links. The two agree after relabelling `|h⟩ ↦ |h⁻¹⟩` on every link, which exchanges `L` and `R`
(equivalently, after reversing every link). The configuration
`|g_{v_{e-}} g_{v_{e+}}⁻¹⟩ = |g(dst e) g(src e)⁻¹⟩` of the source (`e` points from `v_{e+}` to
`v_{e-}`) is therefore the configuration `|k(src e) k(dst e)⁻¹⟩` here,
`LGT.GroupElement.gaugeAct k 1`.

**Scope restriction (finite gauge group):** the source allows a finite or compact group; only
finite groups are treated, with the normalized counting measure as Haar measure. Recorded in
`docs/paper-gaps/hvscv15_gauging_normalization.tex`, together with the normalization and
connectedness of `G†G`, which carry their own **Local fix** marker at
`LGT.GroupElement.ungauge_gaugingMap`.

Source: Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete, arXiv:1407.1025v2: the gauging map
and `eq:gauging`, lines 111–115; `GU(g) = G` and `G†G`, line 116; operator gauging and
`GOψ = 𝒢_Γ[O]Gψ` for symmetric `O`, lines 118–133; ungauging, line 143; the minimal coupling and
the Wilson lines, lines 237–241.

## Main definitions

* `LGT.GroupElement.matterGauge` — the matter part `⊗_v u_v(k_v)` of a gauge transformation.
* `LGT.GroupElement.globalAction` — the global symmetry `U(g) = ⊗_v u_v(g)`.
* `LGT.GroupElement.gaugingMap` — the gauging map `G`.
* `LGT.GroupElement.matterHopping` — the matter hopping `Σ_a ψ†_a(x) ψ_a(y)`.
* `LGT.GroupElement.ungauge` — the projection of every link onto `|1⟩`.

## Main results

* `LGT.GroupElement.gaugingMap_eq_sum` — the explicit form of the gauging map (`eq:gauging`).
* `LGT.GroupElement.gaugingMap_globalAction` — `G U(g) = G`.
* `LGT.GroupElement.gaugingMap_siteEnd_of_mem_invariants` — gauging a symmetric on-site
  operator.
* `LGT.GroupElement.gaugingMap_matterHopping` — gauging a hopping term inserts a Wilson line.
* `LGT.GroupElement.ungauge_gaugingMap`, `LGT.GroupElement.ungauge_comp_gaugingMap` — `G†G` is
  `|G|^{1-|V|}` times the projection onto the symmetric states.
* `LGT.GroupElement.gaugingMap_eq_zero_iff`, `LGT.GroupElement.injOn_gaugingMap` — the kernel
  and injectivity on symmetric states.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n 𝕜} {V E : Type*}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))

/-- The matter part `⊗_v u_v(k_v)` of the gauge transformation `k`. -/
def matterGauge : (V → G) →* Module.End 𝕜 (⨂[𝕜] v, MM v) :=
  PiTensorProduct.mapMonoidHom.comp
    (MonoidHom.pi fun v ↦ (Units.coeHom _).comp ((matter v).charge.comp (Pi.evalMonoidHom _ v)))

theorem matterGauge_tprod (k : V → G) (m : ∀ v, MM v) :
    matterGauge matter k (PiTensorProduct.tprod 𝕜 m) =
      PiTensorProduct.tprod 𝕜 fun v ↦ ((matter v).charge (k v) : Module.End 𝕜 (MM v)) (m v) :=
  PiTensorProduct.map_tprod _ _

/-- **The global symmetry** `U(g) = ⊗_v u_v(g)`. Source: arXiv:1407.1025v2, line 100. -/
def globalAction : Representation 𝕜 G (⨂[𝕜] v, MM v) :=
  (matterGauge matter).comp (Pi.constMonoidHom V G)

theorem globalAction_apply (g : G) : globalAction matter g = matterGauge matter fun _ ↦ g :=
  rfl

/-- The left and right translations on a group-element state. -/
theorem leftRight_single (a b h : G) (c : 𝕜) :
    ((gaugeLink D).leftRight (a, b) : Module.End 𝕜 (G →₀ 𝕜)) (Finsupp.single h c) =
      Finsupp.single (a * h * b⁻¹) c := by
  have hl : ((gaugeLink D).left a : Module.End 𝕜 (G →₀ 𝕜)) = leftHom 𝕜 G a := rfl
  have hr : ((gaugeLink D).right b : Module.End 𝕜 (G →₀ 𝕜)) = rightHom 𝕜 G b := rfl
  rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp, hl, hr, rightHom_single,
    leftHom_single, mul_assoc]

/-- On a connected lattice, the links of `gaugeAct k 1` all carry the identity exactly when `k`
is constant. -/
theorem gaugeAct_one_eq_one_iff (Λ : Lattice V E) (hΛ : ∀ x y : V, Nonempty (Λ.Path x y))
    (k : V → G) :
    gaugeAct (Λ := Λ) k 1 = 1 ↔ ∀ x y, k x = k y := by
  constructor
  · intro h x y
    obtain ⟨p⟩ := hΛ x y
    have := holonomy_gaugeAct (Λ := Λ) k 1 p
    rw [h, Lattice.Path.holonomy_one, mul_one, eq_comm, mul_inv_eq_one] at this
    exact this
  · intro h
    funext e
    simp [gaugeAct, h (Λ.src e) (Λ.dst e)]

variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

/-- The gauge system with group-element links and the matter `matter`. -/
local notation "𝒮" => GaugeSystem.tensor (ML := fun _ : E ↦ G →₀ 𝕜) Λ (fun _ ↦ gaugeLink D)
  matter

omit [Fintype V] [Fintype E] in
/-- A link operator acts on `φ ⊗ (product of link states)` through the factor of its link. -/
theorem linkEmb_tmul_tprod (e : E) (K : Module.End 𝕜 (G →₀ 𝕜)) (φ : ⨂[𝕜] v, MM v)
    (l : E → G →₀ 𝕜) :
    (𝒮).linkEmb e K (φ ⊗ₜ PiTensorProduct.tprod 𝕜 l) =
      φ ⊗ₜ PiTensorProduct.tprod 𝕜 (Function.update l e (K (l e))) := by
  change LinearMap.lTensor (⨂[𝕜] v, MM v) (siteEnd e K) (φ ⊗ₜ PiTensorProduct.tprod 𝕜 l) = _
  rw [LinearMap.lTensor_tmul, siteEnd_tprod]

omit [Fintype V] [Fintype E] in
/-- A diagonal link operator multiplies `φ ⊗ ⊗_e |1⟩` by its value at the identity. -/
theorem linkEmb_diagEnd_tmul_vacuum (e : E) (f : G → 𝕜) (φ : ⨂[𝕜] v, MM v) :
    (𝒮).linkEmb e (diagEnd f) (φ ⊗ₜ basisVec 𝕜 (1 : E → G)) =
      f 1 • (φ ⊗ₜ basisVec 𝕜 (1 : E → G)) := by
  rw [basisVec, linkEmb_tmul_tprod, diagEnd_single, mul_one]
  have h : (Finsupp.single (1 : G) (f 1) : G →₀ 𝕜) = f 1 • Finsupp.single 1 1 := by simp
  have hu : Function.update (fun s : E ↦ Finsupp.single ((1 : E → G) s) (1 : 𝕜)) e
      (Finsupp.single 1 1) = fun s ↦ Finsupp.single ((1 : E → G) s) 1 :=
    Function.update_eq_self_iff.mpr rfl
  rw [Pi.one_apply, h, MultilinearMap.map_update_smul, RingHom.id_apply,
    TensorProduct.tmul_smul, hu]

omit [Fintype V] [Fintype E] in
/-- A matter operator acts on `φ ⊗ χ` through the matter factor. -/
theorem matterEmb_tmul (v : V) (K : Module.End 𝕜 (MM v)) (φ : ⨂[𝕜] v, MM v)
    (χ : ⨂[𝕜] _ : E, (G →₀ 𝕜)) :
    (𝒮).matterEmb v K (φ ⊗ₜ χ) = siteEnd v K φ ⊗ₜ χ :=
  LinearMap.rTensor_tmul _ _ _ _

/-- **A gauge transformation acts on `φ ⊗ (product of link states)`** by its matter part on `φ`
and by the translations on every link. -/
theorem gauge_tmul_tprod (k : V → G) (φ : ⨂[𝕜] v, MM v) (l : E → G →₀ 𝕜) :
    ((𝒮).gauge k).val (φ ⊗ₜ PiTensorProduct.tprod 𝕜 l) =
      matterGauge matter k φ ⊗ₜ PiTensorProduct.tprod 𝕜 fun e ↦
        ((gaugeLink D).leftRight (k (Λ.src e), k (Λ.dst e)) : Module.End 𝕜 (G →₀ 𝕜)) (l e) := by
  induction φ using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [← TensorProduct.smul_tmul', map_smul, GaugeSystem.tensor_gauge_tprod, map_smul,
      matterGauge_tprod, TensorProduct.smul_tmul']
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, hx, hy, map_add, TensorProduct.add_tmul]

/-- **A gauge transformation acting on `φ ⊗ ⊗_e |1⟩`**: the links are in the configuration
`k(src e) k(dst e)⁻¹`. -/
theorem gauge_tmul_vacuum (k : V → G) (φ : ⨂[𝕜] v, MM v) :
    ((𝒮).gauge k).val (φ ⊗ₜ basisVec 𝕜 (1 : E → G)) =
      matterGauge matter k φ ⊗ₜ basisVec 𝕜 (gaugeAct (Λ := Λ) k 1) := by
  rw [basisVec, gauge_tmul_tprod, basisVec]
  congr 2
  funext e
  rw [leftRight_single]
  rfl

omit [Fintype V] [Fintype E] in
/-- **A Wilson line acts on `φ ⊗ ⊗_e |1⟩` as the identity matrix.** -/
theorem wilsonLine_tmul_vacuum (φ : ⨂[𝕜] v, MM v) : ∀ {x y : V} (p : Λ.Path x y) (a b : n),
    (𝒮).wilsonLine p a b (φ ⊗ₜ basisVec 𝕜 (1 : E → G)) =
      (1 : Matrix n n 𝕜) a b • (φ ⊗ₜ basisVec 𝕜 (1 : E → G))
  | _, _, .nil _, a, b => by
    by_cases h : a = b
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]
  | _, _, .forward e p, a, b => by
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, LinearMap.sum_apply]
    simp only [mul_apply_eq_comp, wilsonLine_tmul_vacuum φ p, map_smul]
    simp only [GaugeSystem.U, AlgHom.mapMatrix_apply, Matrix.map_apply]
    change ∑ c, (1 : Matrix n n 𝕜) c b •
      (𝒮).linkEmb e (diagEnd fun h ↦ D h a c) (φ ⊗ₜ basisVec 𝕜 (1 : E → G)) = _
    simp only [linkEmb_diagEnd_tmul_vacuum, map_one, smul_smul, ← Finset.sum_smul]
    congr 1
    simp [Matrix.one_apply, eq_comm]
  | _, _, .backward e p, a, b => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply]
    simp only [mul_apply_eq_comp, wilsonLine_tmul_vacuum φ p, map_smul]
    simp only [GaugeSystem.Urev, AlgHom.mapMatrix_apply, Matrix.map_apply]
    change ∑ c, (1 : Matrix n n 𝕜) c b •
      (𝒮).linkEmb e (diagEnd fun h ↦ D h⁻¹ a c) (φ ⊗ₜ basisVec 𝕜 (1 : E → G)) = _
    simp only [linkEmb_diagEnd_tmul_vacuum, inv_one, map_one, smul_smul, ← Finset.sum_smul]
    congr 1
    simp [Matrix.one_apply, eq_comm]

/-- The matter hopping `Σ_a ψ†_a(x) ψ_a(y)` from `y` to `x`, invariant under the global
symmetry. Source: arXiv:1407.1025v2, line 237, `O = Σ_i O^i_{v-} O^{i†}_{v+}`. -/
def matterHopping (x y : V) : Module.End 𝕜 (⨂[𝕜] v, MM v) :=
  ∑ a, siteEnd x ((matter x).ψdag a) * siteEnd y ((matter y).ψ a)

variable [Fintype G] [Invertible (Fintype.card G : 𝕜)]

/-- **The gauging map** `G ψ = P (ψ ⊗ ⊗_e |1⟩_e)`, with `P = ∏_v P_v` the projector onto the
gauge-invariant subspace. Source: arXiv:1407.1025v2, lines 111–113. -/
def gaugingMap :
    (⨂[𝕜] v, MM v) →ₗ[𝕜] (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜)) :=
  (𝒮).gaugeProjector ∘ₗ (TensorProduct.mk 𝕜 _ _).flip (basisVec 𝕜 (1 : E → G))

theorem gaugingMap_apply (φ : ⨂[𝕜] v, MM v) :
    gaugingMap matter Λ φ = (𝒮).gaugeProjector (φ ⊗ₜ basisVec 𝕜 (1 : E → G)) :=
  rfl

/-- **The explicit form of the gauging map**,
`G ψ = |G|^{-|V|} Σ_k (⊗_v u_v(k_v)) ψ ⊗ ⊗_e |k(src e) k(dst e)⁻¹⟩`.
Source: arXiv:1407.1025v2, `eq:gauging`, lines 113–115, with the orientation identified as in
the module docstring. -/
theorem gaugingMap_eq_sum (φ : ⨂[𝕜] v, MM v) :
    gaugingMap matter Λ φ = ⅟(Fintype.card G : 𝕜) ^ Fintype.card V •
      ∑ k : V → G, matterGauge matter k φ ⊗ₜ basisVec 𝕜 (gaugeAct (Λ := Λ) k 1) := by
  rw [gaugingMap_apply, GaugeSystem.gaugeProjector_eq_sum, LinearMap.smul_apply,
    LinearMap.sum_apply]
  simp only [gauge_tmul_vacuum]

/-- The gauged state is gauge invariant. Source: arXiv:1407.1025v2, line 111. -/
theorem gaugingMap_mem_physical (φ : ⨂[𝕜] v, MM v) : gaugingMap matter Λ φ ∈ (𝒮).physical :=
  (𝒮).gaugeProjector_apply_mem_physical _

/-- **The gauging map absorbs the global symmetry**, `G U(g) = G`.
Source: arXiv:1407.1025v2, line 116. -/
theorem gaugingMap_globalAction (g : G) (φ : ⨂[𝕜] v, MM v) :
    gaugingMap matter Λ (globalAction matter g φ) = gaugingMap matter Λ φ := by
  have h : gaugeAct (Λ := Λ) (fun _ : V ↦ g) 1 = 1 := by
    funext e
    simp [gaugeAct]
  rw [gaugingMap_apply, globalAction_apply, ← h, ← gauge_tmul_vacuum, ← mul_apply_eq_comp,
    GaugeSystem.gaugeProjector_mul_gauge]
  rfl

/-- **The intertwining property of the gauging map**: if a gauge-invariant operator `X` acts on
`φ ⊗ ⊗_e |1⟩` as `O` acts on `φ`, then `G O = X G`. Source: arXiv:1407.1025v2, line 133. -/
theorem gaugingMap_apply_of_commute {O : Module.End 𝕜 (⨂[𝕜] v, MM v)}
    {X : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜)))}
    (hX : ∀ k, Commute ((𝒮).gauge k).val X)
    (hO : ∀ φ, X (φ ⊗ₜ basisVec 𝕜 (1 : E → G)) = O φ ⊗ₜ basisVec 𝕜 (1 : E → G))
    (φ : ⨂[𝕜] v, MM v) :
    gaugingMap matter Λ (O φ) = X (gaugingMap matter Λ φ) := by
  rw [gaugingMap_apply, gaugingMap_apply, ← hO, ← mul_apply_eq_comp,
    ((𝒮).commute_gaugeProjector_of_forall hX).eq]
  rfl

/-- **Gauging a symmetric on-site operator**: for a matter operator `a` at `v` commuting with the
gauge action there, `G a = a G`. Source: arXiv:1407.1025v2, line 133, with `Γ = {v}`. -/
theorem gaugingMap_siteEnd_of_mem_invariants (v : V) {a : Module.End 𝕜 (MM v)}
    (ha : a ∈ (matter v).invariants) (φ : ⨂[𝕜] v, MM v) :
    gaugingMap matter Λ (siteEnd v a φ) = (𝒮).matterEmb v a (gaugingMap matter Λ φ) :=
  gaugingMap_apply_of_commute matter Λ
    (fun k ↦ commute_of_conjAlgEquiv_apply_eq
      ((𝒮).conj_gauge_matterEmb_of_mem_invariants k v ha))
    (fun φ ↦ matterEmb_tmul matter Λ v a φ _) φ

/-- **Gauging a hopping term inserts the Wilson line**: for every path `p` from `x` to `y`,
`G (Σ_a ψ†_a(x) ψ_a(y)) = (Σ_{a b} ψ†_a(x) W_{ab}(p) ψ_b(y)) G`. For a single link this is the
minimal coupling, `W(p)` the link variable `U = ∫ dg D(g) |g⟩⟨g|` of the link.
Source: arXiv:1407.1025v2, lines 237–241 (the minimal coupling `𝒢_Γ[O] = Σ O^j Φ^{jk} O^{k†}`
and the Wilson line along a path), with line 133. The source's representation `φ` of the
operators is the representation `D` of the matter multiplets and of the link variable. -/
theorem gaugingMap_matterHopping {x y : V} (p : Λ.Path x y) (φ : ⨂[𝕜] v, MM v) :
    gaugingMap matter Λ (matterHopping matter x y φ) =
      (𝒮).hopping p (gaugingMap matter Λ φ) := by
  refine gaugingMap_apply_of_commute matter Λ
    (fun k ↦ commute_of_conjAlgEquiv_apply_eq ((𝒮).conj_gauge_hopping k p)) (fun φ ↦ ?_) φ
  simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.mul_sum,
    LinearMap.sum_apply, mul_apply_eq_comp, GaugeSystem.annihilation,
    GaugeSystem.creation, Function.comp_apply, matterEmb_tmul, wilsonLine_tmul_vacuum,
    map_smul, matterHopping]
  simp [Matrix.one_apply, ite_smul, TensorProduct.sum_tmul]
  rfl

/-! ### Ungauging -/

/-- **The projection of every link onto `|1⟩`**, `J†`, the adjoint of `J ψ = ψ ⊗ ⊗_e |1⟩` for
the orthonormal group-element basis. Source: arXiv:1407.1025v2, line 143 ("project the gauge
fields on the links `e` in `G|ψ⟩` onto `|1⟩_e`"). -/
def ungauge :
    (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜)) →ₗ[𝕜] (⨂[𝕜] v, MM v) :=
  (TensorProduct.rid 𝕜 _).toLinearMap ∘ₗ
    LinearMap.lTensor _ ((basisVecBasis 𝕜 fun _ : E ↦ G).coord (1 : E → G))

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype G]
  [Invertible (Fintype.card G : 𝕜)] in
theorem ungauge_tmul_basisVec [DecidableEq G] (φ : ⨂[𝕜] v, MM v) (l : E → G) :
    ungauge (MM := MM) (φ ⊗ₜ basisVec 𝕜 l) = if l = 1 then φ else 0 := by
  rw [ungauge, LinearMap.comp_apply, LinearMap.lTensor_tmul, ← basisVecBasis_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul]
  by_cases h : l = 1
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Ungauging the gauged state**: on a connected lattice,
`J† G ψ = |G|^{-|V|} Σ_g U(g) ψ`. Source: arXiv:1407.1025v2, lines 116 and 143.

**Local fix (normalization and connectedness):** the source states `G†G = ∫ dg U_Λ(g)` with no
hypothesis on the lattice; with the orthonormal group-element basis the factor is
`|G|^{1-|V|}`, and the identity fails on a disconnected lattice. Documented in
`docs/paper-gaps/hvscv15_gauging_normalization.tex`. -/
theorem ungauge_gaugingMap [Nonempty V] (hΛ : ∀ x y : V, Nonempty (Λ.Path x y))
    (φ : ⨂[𝕜] v, MM v) :
    ungauge (gaugingMap matter Λ φ) =
      ⅟(Fintype.card G : 𝕜) ^ Fintype.card V • ∑ g, globalAction matter g φ := by
  rw [gaugingMap_eq_sum, map_smul, map_sum]
  congr 1
  classical
  simp only [ungauge_tmul_basisVec]
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun k : V → G ↦ gaugeAct (Λ := Λ) k 1 = 1) =
      Finset.univ.map ⟨Function.const V, Function.const_injective⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, gaugeAct_one_eq_one_iff Λ hΛ]
    constructor
    · intro h
      obtain ⟨x⟩ := ‹Nonempty V›
      exact ⟨k x, funext fun y ↦ h x y⟩
    · rintro ⟨g, rfl⟩ x y
      rfl
  rw [hs, Finset.sum_map]
  rfl

/-- **`G†G` is proportional to the projection onto the symmetric states**: on a connected
lattice, `J† G = |G|^{1-|V|} Π_triv`, with `Π_triv` the average of the global symmetry.
Source: arXiv:1407.1025v2, line 116; carries the **Local fix** of
`LGT.GroupElement.ungauge_gaugingMap` (`docs/paper-gaps/hvscv15_gauging_normalization.tex`). -/
theorem ungauge_comp_gaugingMap [Nonempty V] (hΛ : ∀ x y : V, Nonempty (Λ.Path x y)) :
    ungauge ∘ₗ gaugingMap matter Λ =
      ⅟(Fintype.card G : 𝕜) ^ (Fintype.card V - 1) • (globalAction matter).averageMap := by
  refine LinearMap.ext fun φ ↦ ?_
  rw [LinearMap.comp_apply, ungauge_gaugingMap matter Λ hΛ, LinearMap.smul_apply]
  simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
    Representation.asAlgebraHom_of, LinearMap.smul_apply, LinearMap.sum_apply]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 :=
    ⟨_, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  rw [hm, Nat.add_sub_cancel, pow_succ, ← smul_smul]

/-- **States in a nontrivial representation are annihilated**: on a connected lattice,
`G ψ = 0` exactly when `Σ_g U(g) ψ = 0`. Source: arXiv:1407.1025v2, line 116. -/
theorem gaugingMap_eq_zero_iff [Nonempty V] (hΛ : ∀ x y : V, Nonempty (Λ.Path x y))
    (φ : ⨂[𝕜] v, MM v) :
    gaugingMap matter Λ φ = 0 ↔ ∑ g, globalAction matter g φ = 0 := by
  constructor
  · intro h
    have := ungauge_gaugingMap matter Λ hΛ φ
    rw [h, map_zero, eq_comm] at this
    exact ((isUnit_of_invertible _).pow _).smul_eq_zero.mp this
  · intro h
    have hsum : ∑ g, gaugingMap matter Λ (globalAction matter g φ) =
        (Fintype.card G : 𝕜) • gaugingMap matter Λ φ := by
      simp only [gaugingMap_globalAction, Finset.sum_const, Finset.card_univ,
        Nat.cast_smul_eq_nsmul]
    rw [← map_sum, h, map_zero] at hsum
    have := congrArg (⅟(Fintype.card G : 𝕜) • ·) hsum
    simpa [smul_smul] using this.symm

/-- **The gauging map is injective on symmetric states**: on a connected lattice, two states
invariant under the global symmetry with the same gauged state are equal.
Source: arXiv:1407.1025v2, line 118 ("`G†G|ψ⟩ = |ψ⟩`" for symmetric `ψ`, up to the
normalization of `LGT.GroupElement.ungauge_gaugingMap`). -/
theorem injOn_gaugingMap [Nonempty V] (hΛ : ∀ x y : V, Nonempty (Λ.Path x y)) :
    Set.InjOn (gaugingMap matter Λ) (globalAction matter).invariants := by
  intro φ hφ φ' hφ' h
  have key : ∀ ψ ∈ (globalAction matter).invariants, ungauge (gaugingMap matter Λ ψ) =
      (⅟(Fintype.card G : 𝕜) ^ Fintype.card V * Fintype.card G) • ψ := fun ψ hψ ↦ by
    rw [ungauge_gaugingMap matter Λ hΛ, Finset.sum_congr rfl fun g _ ↦ hψ g, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  have := congrArg ungauge h
  rw [key φ hφ, key φ' hφ'] at this
  exact (((isUnit_of_invertible _).pow _).mul (isUnit_of_invertible _)).smul_left_cancel.mp this

end GroupElement

end LGT

end
