/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.StaticCharge
import LGTLean.Models.YangMills.HaarInner
import LGTLean.Rep.PiKroneckerRepresentation

/-!
# A static quark and a static antiquark joined by a flux string

Two static charges of the gauge theory of a matrix group `D : G → GL(N)`: at the vertex `x` a colour
index that transforms by `D`, at the vertex `y ≠ x` one that transforms by the contragredient
representation `D(g⁻¹)ᵀ`, and no matter on the other vertices. The pure gauge theory is mapped to
this theory by inserting a state of the charges. For a state `ψ` of the pure theory and a path `p`
from `x` to `y`, the state

`Σ_{ij} |i⟩_x |j⟩_y W(p)_{ij} ψ`

is gauge invariant if `ψ` is (`LGT.YangMills.pairState_mem_physical`). The scalar product of two
such states is the sum of those of the `N²` pure states
(`LGT.YangMills.latticeInner_sum_insertMatter`).

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1127–1157 (static charges connected by a
flux line).

## Main definitions

* `LGT.StaticColour` — no charge, a quark or an antiquark at a vertex.
* `LGT.YangMills.quarkPair` — the static matter with a quark at `x` and an antiquark at `y`.
* `LGT.YangMills.insertMatter` — the insertion of a state of the matter in the pure theory.
* `LGT.YangMills.pairState` — the state of the two charges joined by the Wilson line of a path.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

/-! ### The static charges -/

/-- The static charge at a vertex: none, a quark or an antiquark. -/
inductive StaticColour
  | none
  | quark
  | antiquark
  deriving DecidableEq

namespace StaticColour

/-- The colour indices of a static charge. -/
def Index.{u} (n : Type u) : StaticColour → Type u
  | none => PUnit
  | quark => n
  | antiquark => n

variable {n : Type*}

instance [Fintype n] : ∀ c : StaticColour, Fintype (c.Index n)
  | none => inferInstanceAs (Fintype PUnit)
  | quark => inferInstanceAs (Fintype n)
  | antiquark => inferInstanceAs (Fintype n)

instance [DecidableEq n] : ∀ c : StaticColour, DecidableEq (c.Index n)
  | none => inferInstanceAs (DecidableEq PUnit)
  | quark => inferInstanceAs (DecidableEq n)
  | antiquark => inferInstanceAs (DecidableEq n)

/-- The representation of a static charge: trivial, `D`, or the contragredient `g ↦ D(g⁻¹)ᵀ`. -/
def hom [Fintype n] [DecidableEq n] {G : Type*} [Group G] (D : G →* Matrix n n ℂ) :
    ∀ c : StaticColour, G →* Matrix (c.Index n) (c.Index n) ℂ
  | none => 1
  | quark => D
  | antiquark => dualHom D

/-- The state of a static charge given by the colour vector `u` of a quark and `t` of an
antiquark. -/
def vec (u t : n → ℂ) : ∀ c : StaticColour, c.Index n → ℂ
  | none => fun _ ↦ 1
  | quark => u
  | antiquark => t

/-- The colour vector of a quark, as a linear map that vanishes for the other charges. -/
def quarkMap : ∀ c : StaticColour, (n → ℂ) →ₗ[ℂ] (c.Index n → ℂ)
  | none => 0
  | quark => LinearMap.id
  | antiquark => 0

/-- The colour vector of an antiquark, as a linear map that vanishes for the other charges. -/
def antiquarkMap : ∀ c : StaticColour, (n → ℂ) →ₗ[ℂ] (c.Index n → ℂ)
  | none => 0
  | quark => 0
  | antiquark => LinearMap.id

theorem hom_mulVec_vec [Fintype n] [DecidableEq n] {G : Type*} [Group G] (D : G →* Matrix n n ℂ)
    (g : G) (u t : n → ℂ) : ∀ c : StaticColour,
      hom D c g *ᵥ vec u t c = vec (D g *ᵥ u) ((D g⁻¹)ᵀ *ᵥ t) c
  | none => by
    funext k
    exact (congrFun (Matrix.one_mulVec (fun _ : PUnit ↦ (1 : ℂ))) k)
  | quark => rfl
  | antiquark => rfl

end StaticColour

namespace YangMills

open RepFunctions StaticColour

section Pair

variable {V : Type*} [DecidableEq V] {n : Type*}

/-- A quark at `x` and an antiquark at `y`. -/
def pairColour (x y v : V) : StaticColour :=
  if v = x then .quark else if v = y then .antiquark else .none

@[simp]
theorem pairColour_left (x y : V) : pairColour x y x = .quark :=
  ite_eq_left rfl

theorem pairColour_right {x y : V} (h : x ≠ y) : pairColour x y y = .antiquark := by
  rw [pairColour, ite_eq_right h.symm, ite_eq_left rfl]

theorem pairColour_of_ne {x y v : V} (hx : v ≠ x) (hy : v ≠ y) : pairColour x y v = .none := by
  rw [pairColour, ite_eq_right hx, ite_eq_right hy]

/-- The product state of the charges with the colour vector `u` of the quark and `t` of the
antiquark. -/
def pairVec (x y : V) (u t : n → ℂ) : ⨂[ℂ] v, ((pairColour x y v).Index n → ℂ) :=
  PiTensorProduct.tprod ℂ fun v ↦ vec u t (pairColour x y v)

theorem pairVec_eq_quark (x y : V) (u t : n → ℂ) :
    pairVec x y u t = ((PiTensorProduct.tprod ℂ).toLinearMap
      (fun v ↦ vec 0 t (pairColour x y v)) x ∘ₗ quarkMap (pairColour x y x)) u := by
  rw [pairVec, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
  congr 1
  funext v
  by_cases hv : v = x
  · subst hv
    rw [Function.update_self]
    have h := pairColour_left v y
    generalize pairColour v y v = c at h ⊢
    subst h
    rfl
  · rw [Function.update_of_ne hv]
    have h : pairColour x y v ≠ .quark := by
      rw [pairColour, ite_eq_right hv]
      split_ifs <;> simp
    generalize pairColour x y v = c at h ⊢
    cases c
    · rfl
    · exact absurd rfl h
    · rfl

theorem pairVec_eq_antiquark {x y : V} (hxy : x ≠ y) (u t : n → ℂ) :
    pairVec x y u t = ((PiTensorProduct.tprod ℂ).toLinearMap
      (fun v ↦ vec u 0 (pairColour x y v)) y ∘ₗ antiquarkMap (pairColour x y y)) t := by
  rw [pairVec, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
  congr 1
  funext v
  by_cases hv : v = y
  · subst hv
    rw [Function.update_self]
    have h := pairColour_right hxy
    generalize pairColour x v v = c at h ⊢
    subst h
    rfl
  · rw [Function.update_of_ne hv]
    have h : pairColour x y v ≠ .antiquark := by
      rw [pairColour, ite_eq_right hv]
      split_ifs <;> simp
    generalize pairColour x y v = c at h ⊢
    cases c
    · rfl
    · rfl
    · exact absurd rfl h

/-- The state of the charges is linear in the colour vector of the quark and in that of the
antiquark. -/
theorem pairVec_eq_sum [Fintype n] [DecidableEq n] {x y : V} (hxy : x ≠ y) (u t : n → ℂ) :
    pairVec x y u t =
      ∑ a, ∑ b, (u a * t b) • pairVec x y (Pi.single a 1) (Pi.single b 1) := by
  have h : ∀ w : n → ℂ, w = ∑ a, w a • Pi.single a (1 : ℂ) := fun w ↦ by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [pairVec_eq_quark, h u, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, ← pairVec_eq_quark, pairVec_eq_antiquark hxy, h t, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, ← pairVec_eq_antiquark hxy, smul_smul, ← h t]

/-- **The product states of the colours are orthonormal.** -/
theorem sum_prod_star_vec_mul_vec [Fintype V] [Fintype n] [DecidableEq n] {x y : V} (hxy : x ≠ y)
    (i j i' j' : n) :
    ∑ m : ∀ v, (pairColour x y v).Index n,
      star (∏ v, vec (Pi.single i 1) (Pi.single j 1) (pairColour x y v) (m v)) *
        ∏ v, vec (Pi.single i' 1) (Pi.single j' 1) (pairColour x y v) (m v) =
      if i = i' ∧ j = j' then 1 else 0 := by
  have h2 : ∀ a b : n, ∑ k, star ((Pi.single a 1 : n → ℂ) k) * (Pi.single b 1 : n → ℂ) k =
      if a = b then 1 else 0 := fun a b ↦ by
    simp [Pi.single_apply, eq_comm]
  set δ : StaticColour → ℂ := fun c ↦ ∑ k : c.Index n,
    star (vec (Pi.single i 1) (Pi.single j 1) c k) * vec (Pi.single i' 1) (Pi.single j' 1) c k
    with hδ
  have hn : δ .none = 1 := (Fintype.sum_unique (ι := PUnit) _).trans (by simp [StaticColour.vec])
  have hq : δ .quark = if i = i' then 1 else 0 := h2 i i'
  have ha : δ .antiquark = if j = j' then 1 else 0 := h2 j j'
  simp only [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun v k ↦ star (vec (Pi.single i 1) (Pi.single j 1) (pairColour x y v) k) *
    vec (Pi.single i' 1) (Pi.single j' 1) (pairColour x y v) k]
  change ∏ v, δ (pairColour x y v) = _
  by_cases h : i = i' ∧ j = j'
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    generalize pairColour x y v = c
    cases c
    · exact hn
    · rw [hq, ite_eq_left h.1]
    · rw [ha, ite_eq_left h.2]
  · rw [ite_eq_right h]
    by_cases hi : i = i'
    · refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
      rw [pairColour_right hxy, ha, ite_eq_right fun hj ↦ h ⟨hi, hj⟩]
    · refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [pairColour_left, hq, ite_eq_right hi]

end Pair

section Insert

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

variable (D E) in
/-- **The insertion of a state of the matter** in the states of the pure gauge theory. -/
def insertMatter [Fintype V] (m : ⨂[ℂ] v, MM v) :
    (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) →ₗ[ℂ] (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) :=
  TensorProduct.map ((LinearMap.toSpanSingleton ℂ _ m).comp
    (PiTensorProduct.constantBaseRingEquiv V ℂ).toLinearMap) LinearMap.id

omit [DecidableEq V] [DecidableEq E] in
theorem insertMatter_tmul_tprod [Fintype V] (m : ⨂[ℂ] v, MM v) (c : V → ℂ)
    (l : ⨂[ℂ] _ : E, Space D) :
    insertMatter D E m (PiTensorProduct.tprod ℂ c ⊗ₜ l) = (∏ v, c v) • (m ⊗ₜ l) := by
  simp [insertMatter, TensorProduct.smul_tmul']

omit [DecidableEq V] [DecidableEq E] in
/-- The insertion is linear in the state of the matter. -/
theorem insertMatter_sum_smul [Fintype V] {κ : Type*} (s : Finset κ) (c : κ → ℂ)
    (m : κ → ⨂[ℂ] v, MM v) (u : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    insertMatter D E (∑ k ∈ s, c k • m k) u = ∑ k ∈ s, c k • insertMatter D E (m k) u := by
  induction u using TensorProduct.inductionOn with
  | tmul a l =>
    simp only [insertMatter, TensorProduct.map_tmul, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, LinearMap.id_apply, Finset.smul_sum,
      TensorProduct.sum_tmul, TensorProduct.smul_tmul']
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]

/-- The operators of the links commute with the insertion. -/
theorem linkEmb_insertMatter [Fintype V] (m : ⨂[ℂ] v, MM v) (e : E) (K : Module.End ℂ (Space D))
    (u : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (system Λ matter).linkEmb e K (insertMatter D E m u) =
      insertMatter D E m ((system Λ (noMatter V D)).linkEmb e K u) := by
  change LinearMap.lTensor _ (siteEnd e K) _ = insertMatter D E m (LinearMap.lTensor _ _ u)
  induction u using TensorProduct.inductionOn with
  | tmul a l => simp [insertMatter]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The electric Hamiltonian commutes with the insertion. -/
theorem electric_insertMatter [Fintype V] [Fintype E] (K : E → Module.End ℂ (Space D))
    (m : ⨂[ℂ] v, MM v) (u : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (system Λ matter).electric K (insertMatter D E m u) =
      insertMatter D E m ((system Λ (noMatter V D)).electric K u) := by
  simp only [GaugeSystem.electric, LinearMap.sum_apply, linkEmb_insertMatter, map_sum]

/-- The Wilson lines commute with the insertion. -/
theorem wilsonLine_insertMatter [Fintype V] (m : ⨂[ℂ] v, MM v) : ∀ {x y : V} (p : Λ.Path x y)
    (i j : n) (u : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
    (system Λ matter).wilsonLine p i j (insertMatter D E m u) =
      insertMatter D E m ((system Λ (noMatter V D)).wilsonLine p i j u)
  | _, _, .nil _, i, j, u => by
    rw [GaugeSystem.wilsonLine_nil, GaugeSystem.wilsonLine_nil, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | _, _, .forward e p, i, j, u => by
    rw [GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_forward, Matrix.mul_apply,
      Matrix.mul_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, wilsonLine_insertMatter m p]
    exact linkEmb_insertMatter Λ matter m e (linkU D i k) _
  | _, _, .backward e p, i, j, u => by
    rw [GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_backward, Matrix.mul_apply,
      Matrix.mul_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, wilsonLine_insertMatter m p]
    exact linkEmb_insertMatter Λ matter m e (linkUrev D i k) _

/-- The Wilson loops commute with the insertion. -/
theorem wilsonLoop_insertMatter [Fintype V] (m : ⨂[ℂ] v, MM v) {x : V} (p : Λ.Path x x)
    (u : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (system Λ matter).wilsonLoop p (insertMatter D E m u) =
      insertMatter D E m ((system Λ (noMatter V D)).wilsonLoop p u) := by
  simp only [GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag_apply, LinearMap.sum_apply, map_sum,
    wilsonLine_insertMatter]

/-- **A gauge transformation of an inserted state** transforms the matter and the pure state. -/
theorem gauge_insertMatter [Fintype V] [Fintype E] (g : V → G) (φ : ∀ v, MM v)
    (u : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ((system Λ matter).gauge g).val (insertMatter D E (PiTensorProduct.tprod ℂ φ) u) =
      insertMatter D E (PiTensorProduct.tprod ℂ fun v ↦
        ((matter v).charge (g v) : Module.End ℂ (MM v)) (φ v))
        (((system Λ (noMatter V D)).gauge g).val u) := by
  refine LinearMap.congr_fun (f := ((system Λ matter).gauge g).val ∘ₗ insertMatter D E _)
    (g := insertMatter D E _ ∘ₗ ((system Λ (noMatter V D)).gauge g).val) ?_ u
  refine TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun c ↦
    PiTensorProduct.ext (MultilinearMap.ext fun l ↦ ?_)))
  change ((system Λ matter).gauge g).val (insertMatter D E _
      (PiTensorProduct.tprod ℂ c ⊗ₜ PiTensorProduct.tprod ℂ l)) =
    insertMatter D E _ (((system Λ (noMatter V D)).gauge g).val
      (PiTensorProduct.tprod ℂ c ⊗ₜ PiTensorProduct.tprod ℂ l))
  rw [insertMatter_tmul_tprod, map_smul]
  erw [GaugeSystem.tensor_gauge_tprod Λ (fun _ ↦ gaugeLink D) matter g φ l,
    GaugeSystem.tensor_gauge_tprod Λ (fun _ ↦ gaugeLink D) (noMatter V D) g c l]
  exact (insertMatter_tmul_tprod _ c _).symm

omit [DecidableEq V] [DecidableEq E] in
/-- The value of an inserted state at a configuration of group elements. -/
theorem evalConfig_insertMatter [Fintype V] [Fintype E] (f : ∀ v, Module.Dual ℂ (MM v)) (g : E → G)
    (φ : ∀ v, MM v) (u : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    evalConfig f g (insertMatter D E (PiTensorProduct.tprod ℂ φ) u) =
      (∏ v, f v (φ v)) * evalConfig (fun _ ↦ LinearMap.id) g u := by
  refine LinearMap.congr_fun (f := (evalConfig f g).comp (insertMatter D E _))
    (g := (∏ v, f v (φ v)) • evalConfig (fun _ ↦ LinearMap.id) g) ?_ u
  refine TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun c ↦
    PiTensorProduct.ext (MultilinearMap.ext fun l ↦ ?_)))
  change evalConfig f g (insertMatter D E _
      (PiTensorProduct.tprod ℂ c ⊗ₜ PiTensorProduct.tprod ℂ l)) =
    (∏ v, f v (φ v)) * evalConfig (fun _ ↦ LinearMap.id) g
      (PiTensorProduct.tprod ℂ c ⊗ₜ PiTensorProduct.tprod ℂ l)
  rw [insertMatter_tmul_tprod, map_smul, evalConfig, evalConfig, tensorFunctional_tprod,
    tensorFunctional_tprod, smul_eq_mul]
  simp only [LinearMap.id_apply]
  ring

end Insert

/-! ### The string state -/

section String

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n ℂ)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- **A static quark at `x` and a static antiquark at `y`.**
Source: arXiv:1503.02312v2, lines 1087–1093. -/
def quarkPair (x y : V) (v : V) :
    Matter D (Module.End ℂ ((pairColour x y v).Index n → ℂ)) :=
  Matter.static D ((pairColour x y v).hom D)

variable {D}

/-- **The state of the two charges joined by the flux string of the path `p`** on the background of
a state `ψ` of the pure theory: `Σ_{ij} |i⟩_x |j⟩_y W(p)_{ij} ψ`.
Source: arXiv:1503.02312v2, lines 1127–1157. -/
def pairState [Fintype V] {x y : V} (p : Λ.Path x y)
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) :=
  ∑ i, ∑ j, insertMatter D E (pairVec x y (Pi.single i 1) (Pi.single j 1))
    ((system Λ (noMatter V D)).wilsonLine p i j ψ)

/-- The gauge transformation of the Wilson lines applied to a gauge-invariant state:
`Θ_g W_{ij} ψ = Σ_{ab} D(g_x⁻¹)_{ia} D(g_y)_{bj} W_{ab} ψ`. -/
theorem gauge_wilsonLine_apply [Fintype V] [Fintype E] {MM : V → Type*}
    [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) (g : V → G) {x y : V} (p : Λ.Path x y) (i j : n)
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hψ : ψ ∈ (system Λ matter).physical) :
    ((system Λ matter).gauge g).val ((system Λ matter).wilsonLine p i j ψ) =
      ∑ a, ∑ b, (D (g x)⁻¹ i a * D (g y) b j) • (system Λ matter).wilsonLine p a b ψ := by
  have h := congrFun (congrFun ((system Λ matter).conj_gauge_wilsonLine g p) i) j
  rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_apply,
    Units.mul_inv_eq_iff_eq_mul] at h
  have h' := LinearMap.congr_fun h ψ
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    ((system Λ matter).mem_physical_iff ψ).1 hψ g] at h'
  refine h'.trans ?_
  simp only [Matrix.mul_apply, LinearMap.sum_apply, Finset.sum_mul, liftMatrix_apply,
    mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [mul_comm]

omit [DecidableEq n] in
/-- Exchange of two pairs of sums. -/
theorem sum_sum_comm {M : Type*} [AddCommMonoid M] (f : n → n → n → n → M) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  rw [← Fintype.sum_prod_type' (f := fun i j ↦ ∑ a, ∑ b, f i j a b), Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Fintype.sum_prod_type _

/-- An operator that commutes with the insertions acts on the background of the string state. -/
theorem apply_pairState [Fintype V] {x y : V} (p : Λ.Path x y)
    {A : Module.End ℂ ((⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    {A₀ : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hA : ∀ m u, A (insertMatter D E m u) = insertMatter D E m (A₀ u))
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    A (pairState Λ p ψ) = ∑ i, ∑ j, insertMatter D E (pairVec x y (Pi.single i 1) (Pi.single j 1))
      (A₀ ((system Λ (noMatter V D)).wilsonLine p i j ψ)) := by
  simp only [pairState, map_sum, hA]

/-- Pair the colour indices of any covariant family with the static charges.
This includes the string of arXiv:1503.02312v2, lines 1127–1157, as well as a
separate polynomial in the holonomy of a loop at each endpoint. -/
theorem sum_insertMatter_mem_physical [Fintype V] [Fintype E] {x y : V} (hxy : x ≠ y)
    (w : n → n → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
    (hw : ∀ (g : V → G) i j, ((system Λ (noMatter V D)).gauge g).val (w i j) =
      ∑ a, ∑ b, (D (g x)⁻¹ i a * D (g y) b j) • w a b) :
    (∑ i, ∑ j, insertMatter D E (pairVec x y (Pi.single i 1) (Pi.single j 1)) (w i j)) ∈
      (system Λ (quarkPair D x y)).physical := by
  refine ((system Λ (quarkPair D x y)).mem_physical_iff _).2 fun g ↦ ?_
  set F : n → n → _ := fun a b ↦ insertMatter D E (pairVec x y (Pi.single a 1) (Pi.single b 1))
    with hF
  have h1 : ∀ i j u, ((system Λ (quarkPair D x y)).gauge g).val (F i j u) =
      ∑ a, ∑ b, (D (g x) a i * D (g y)⁻¹ j b) •
        F a b (((system Λ (noMatter V D)).gauge g).val u) := fun i j u ↦ by
    have h2 : (PiTensorProduct.tprod ℂ fun v ↦
        ((quarkPair D x y v).charge (g v)).val
          (vec (Pi.single i 1) (Pi.single j 1) (pairColour x y v))) =
        pairVec x y (D (g x) *ᵥ Pi.single i 1) ((D (g y)⁻¹)ᵀ *ᵥ Pi.single j 1) := by
      rw [pairVec]
      congr 1
      funext v
      refine (hom_mulVec_vec D (g v) _ _ (pairColour x y v)).trans ?_
      by_cases hvx : v = x
      · subst hvx
        rw [pairColour_left]
        rfl
      · by_cases hvy : v = y
        · subst hvy
          rw [pairColour_right hxy]
          rfl
        · rw [pairColour_of_ne hvx hvy]
          rfl
    refine (gauge_insertMatter Λ (quarkPair D x y) g _ u).trans ?_
    rw [h2, pairVec_eq_sum hxy, ← Fintype.sum_prod_type', insertMatter_sum_smul,
      ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [hF]
  have h3 : ∀ a c, ∑ i, D (g x) a i * D (g x)⁻¹ i c = if a = c then 1 else 0 := fun a c ↦ by
    rw [← Matrix.mul_apply, ← map_mul, mul_inv_cancel, map_one, Matrix.one_apply]
  have h4 : ∀ b d, ∑ j, D (g y) d j * D (g y)⁻¹ j b = if d = b then 1 else 0 := fun b d ↦ by
    rw [← Matrix.mul_apply, ← map_mul, mul_inv_cancel, map_one, Matrix.one_apply]
  have h5 : ∀ i j, ((system Λ (quarkPair D x y)).gauge g).val (F i j (w i j)) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((D (g x) a i * D (g x)⁻¹ i c) * (D (g y) d j * D (g y)⁻¹ j b)) •
        F a b (w c d) := fun i j ↦ by
    rw [h1, hw g i j]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    ring
  change ((system Λ (quarkPair D x y)).gauge g).val (∑ i, ∑ j, F i j (w i j)) =
    ∑ a, ∑ b, F a b (w a b)
  simp only [map_sum, h5]
  calc _ = ∑ a, ∑ b, ∑ c, ∑ d, ((∑ i, D (g x) a i * D (g x)⁻¹ i c) *
        ∑ j, D (g y) d j * D (g y)⁻¹ j b) • F a b (w c d) := by
        simp only [Finset.sum_mul_sum, Finset.sum_smul]
        rw [sum_sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ sum_sum_comm _
    _ = _ := by simp [h3, h4, ite_smul]

/-- **The string state is gauge invariant** for every gauge-invariant background state. -/
theorem pairState_mem_physical [Fintype V] [Fintype E] {x y : V} (hxy : x ≠ y) (p : Λ.Path x y)
    {ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ψ ∈ (system Λ (noMatter V D)).physical) :
    pairState Λ p ψ ∈ (system Λ (quarkPair D x y)).physical :=
  sum_insertMatter_mem_physical Λ hxy
    (fun i j ↦ (system Λ (noMatter V D)).wilsonLine p i j ψ)
    (fun g i j ↦ gauge_wilsonLine_apply Λ _ g p i j hψ)

end String

/-! ### Scalar products -/

section Inner

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [MeasurableSpace G] (μ : Measure G)

variable (n) in
/-- The orthonormal basis of the colour states of the two charges. -/
def pairBasis (x y v : V) :
    Module.Basis ((pairColour x y v).Index n) ℂ ((pairColour x y v).Index n → ℂ) :=
  Pi.basisFun ℂ _

/-- The scalar product of two inserted states with product states of the colours. -/
theorem latticeInner_insertMatter {x y : V} (hxy : x ≠ y) (i j i' j' : n)
    (u u' : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner (pairBasis n x y) μ
        (insertMatter D E (pairVec x y (Pi.single i 1) (Pi.single j 1)) u)
        (insertMatter D E (pairVec x y (Pi.single i' 1) (Pi.single j' 1)) u') =
      if i = i' ∧ j = j' then latticeInner (noMatterBasis V) μ u u' else 0 := by
  rw [latticeInner_noMatter, latticeInner]
  have h1 : ∀ (i j : n) (m : ∀ v, (pairColour x y v).Index n) (g : E → G) u,
      evalConfig (fun v ↦ (pairBasis n x y v).coord (m v)) g
        (insertMatter D E (pairVec x y (Pi.single i 1) (Pi.single j 1)) u) =
      (∏ v, StaticColour.vec (Pi.single i 1) (Pi.single j 1) (pairColour x y v) (m v)) *
        evalConfig (fun _ ↦ LinearMap.id) g u := fun i j m g u ↦ by
    refine (evalConfig_insertMatter _ g _ u).trans ?_
    simp [pairBasis, Module.Basis.coord_apply]
  simp only [h1, star_mul']
  have h2 : ∀ a b c d : ℂ, a * b * (c * d) = a * c * (b * d) := fun a b c d ↦ by ring
  simp only [h2, integral_const_mul]
  rw [← Finset.sum_mul, sum_prod_star_vec_mul_vec hxy]
  split_ifs <;> simp

variable [TopologicalSpace G] [CompactSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hD hU in
/-- **The scalar product of two states of the pair is the sum over the colours** of the scalar
products of the components in the pure theory. -/
theorem latticeInner_sum_insertMatter {x y : V} (hxy : x ≠ y)
    (u u' : n → n → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner (pairBasis n x y) μ
        (∑ i, ∑ j, insertMatter D E (pairVec x y (Pi.single i 1) (Pi.single j 1)) (u i j))
        (∑ i, ∑ j, insertMatter D E (pairVec x y (Pi.single i 1) (Pi.single j 1)) (u' i j)) =
      ∑ i, ∑ j, latticeInner (noMatterBasis V) μ (u i j) (u' i j) := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
  have h := latticeInner_eq_basisInner (E := E) (pairBasis n x y) μ hD hU hb
  rw [h]
  simp only [map_sum, LinearMap.sum_apply]
  simp only [← h, latticeInner_insertMatter μ hxy]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [ite_and]

include hD hU in
/-- **Expectation values in the string state**: if `A` acts on the background as `A₀`, then
`⟨Φ_p(ψ), A Φ_p(φ)⟩ = ⟨ψ, Σ_{ij} W(p̄)_{ji} A₀ W(p)_{ij} φ⟩`. -/
theorem latticeInner_pairState_apply [DecidableEq E] (Λ : Lattice V E) {x y : V} (hxy : x ≠ y)
    (p : Λ.Path x y)
    {A : Module.End ℂ ((⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    {A₀ : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hA : ∀ m u, A (insertMatter D E m u) = insertMatter D E m (A₀ u))
    (ψ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner (pairBasis n x y) μ (pairState Λ p ψ) (A (pairState Λ p φ)) =
      latticeInner (noMatterBasis V) μ ψ
        (((system Λ (noMatter V D)).wilsonLine p.reverse * (Matrix.diagonal fun _ ↦ A₀) *
          (system Λ (noMatter V D)).wilsonLine p).trace φ) := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
  have h := latticeInner_eq_basisInner (E := E) (noMatterBasis V) μ hD hU hb
  rw [apply_pairState Λ p hA, pairState, latticeInner_sum_insertMatter μ hD hU hxy]
  simp only [h, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (N := GaugeSystem.wilsonLine _ p),
    Matrix.mul_diagonal, LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    isAdjoint_wilsonLine (noMatterBasis V) μ hD hU Λ (noMatter V D) hb p i j ψ _

include hD hU in
/-- **The norm of the string state** is `N` times that of the background. -/
theorem latticeInner_pairState [DecidableEq E] (Λ : Lattice V E) {x y : V} (hxy : x ≠ y)
    (p : Λ.Path x y) (ψ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner (pairBasis n x y) μ (pairState Λ p ψ) (pairState Λ p φ) =
      Fintype.card n * latticeInner (noMatterBasis V) μ ψ φ := by
  have h := latticeInner_pairState_apply μ hD hU Λ hxy p (A := 1) (A₀ := 1) (fun _ _ ↦ rfl) ψ φ
  rw [Matrix.diagonal_one, Matrix.mul_one,
    (system Λ (noMatter V D)).wilsonLine_reverse_mul (fun _ ↦ gaugeLink_isInvertible D),
    Matrix.trace_one] at h
  refine h.trans ?_
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
  have h1 := latticeInner_eq_basisInner (E := E) (noMatterBasis V) μ hD hU hb
  rw [h1, h1, natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, smul_eq_mul]

end Inner

end YangMills

end LGT

end
