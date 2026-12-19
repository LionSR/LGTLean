/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube
import LGTLean.Gauge.JordanWigner
import LGTLean.Gauge.TensorSystem
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# Product functionals and Wilson lines on product states

On the tensor product of matter and link spaces, a family of linear functionals, one for every
vertex and one for every link, defines a product functional, equal on a product state to the
product of the values of the functionals on the factors. A link operator followed by a product
functional is the product functional in which the functional of the link is composed with the
operator.

A Wilson line `W(p)_{ij}` along a path that follows no link twice is a sum over the internal
indices of products of link operators on distinct links. Applied to a product state and paired
with a product functional, it gives the ordered product along the path of the scalar matrices
`f_e(U^e_{ab} l_e)` and `f_e(U'^e_{ab} l_e)`, times the values of the functionals on the factors
of the links off the path (`LGT.GaugeSystem.tensorFunctional_wilsonLine`). The Wilson line of a
gauge theory is thereby reduced to a product of `n × n` matrices of numbers, one for every link
of the path. A nonzero value of the pairing shows that the state is nonzero; this is how the
strong-coupling flux tubes are shown to be nonzero
(`LGTLean/Models/SU2Lattice/FluxTubeNonzero.lean`).

## Main definitions

* `LGT.Lattice.Path.transport` — the ordered product along a path of elements of a monoid, one
  for the links followed forwards and one for the links followed backwards.
* `LGT.tensorFunctional` — the product functional of a family of functionals.

## Main results

* `LGT.Lattice.Path.transport_eq_pow`, `LGT.Lattice.Path.transport_apply_ne_zero` — the product
  of scalar matrices, and of scalar matrices with one matrix without zero entries.
* `LGT.GaugeSystem.tensorFunctional_linkEmb`, `LGT.GaugeSystem.tensorFunctional_matterEmb`,
  `LGT.GaugeSystem.tensorFunctional_jwStringOn` — moving an operator into the functional.
* `LGT.GaugeSystem.tensorFunctional_wilsonLine` — **a Wilson line on a product state**.
-/

open scoped TensorProduct

namespace LGT

namespace Lattice.Path

variable {V E : Type*} {Λ : Lattice V E} {R : Type*} [Monoid R]

/-- The ordered product along a path of the elements `M e` of the links followed forwards and
`M' e` of the links followed backwards. For the link variables of a gauge system it is the Wilson
line (`LGT.GaugeSystem.wilsonLine`); for matrices of numbers it is the value of a product
functional on a Wilson line applied to a product state
(`LGT.GaugeSystem.tensorFunctional_wilsonLine`). -/
def transport (M M' : E → R) : ∀ {x y : V}, Λ.Path x y → R
  | _, _, .nil _ => 1
  | _, _, .forward e p => M e * transport M M' p
  | _, _, .backward e p => M' e * transport M M' p

@[simp]
theorem transport_nil (M M' : E → R) (v : V) : (Path.nil v : Λ.Path v v).transport M M' = 1 :=
  rfl

@[simp]
theorem transport_forward (M M' : E → R) (e : E) {w : V} (p : Λ.Path (Λ.dst e) w) :
    (Path.forward e p).transport M M' = M e * p.transport M M' :=
  rfl

@[simp]
theorem transport_backward (M M' : E → R) (e : E) {w : V} (p : Λ.Path (Λ.src e) w) :
    (Path.backward e p).transport M M' = M' e * p.transport M M' :=
  rfl

variable [DecidableEq E]

/-- The transport along a path depends only on the elements of its links. -/
theorem transport_congr {M M' N N' : E → R} : ∀ {x y : V} (p : Λ.Path x y),
    (∀ e ∈ p.links, M e = N e ∧ M' e = N' e) → p.transport M M' = p.transport N N'
  | _, _, .nil _, _ => rfl
  | _, _, .forward e p, h => by
    simp only [links, Finset.mem_insert, forall_eq_or_imp] at h
    rw [transport_forward, transport_forward, h.1.1, transport_congr p h.2]
  | _, _, .backward e p, h => by
    simp only [links, Finset.mem_insert, forall_eq_or_imp] at h
    rw [transport_backward, transport_backward, h.1.2, transport_congr p h.2]

/-- The transport of one element `c` on every link of the path is `c ^ length`. -/
theorem transport_eq_pow {M M' : E → R} {c : R} : ∀ {x y : V} (p : Λ.Path x y),
    (∀ e ∈ p.links, M e = c ∧ M' e = c) → p.transport M M' = c ^ p.length
  | _, _, .nil _, _ => (pow_zero c).symm
  | _, _, .forward e p, h => by
    simp only [links, Finset.mem_insert, forall_eq_or_imp] at h
    rw [transport_forward, h.1.1, transport_eq_pow p h.2, length, pow_succ']
  | _, _, .backward e p, h => by
    simp only [links, Finset.mem_insert, forall_eq_or_imp] at h
    rw [transport_backward, h.1.2, transport_eq_pow p h.2, length, pow_succ']

/-- **A transport of scalar matrices with one matrix without zero entries.** If every link but
`e₀` carries the scalar matrix `c • 1` with `c ≠ 0`, in either direction, and the two matrices
of `e₀` have no zero entry, then along a path that follows no link twice and passes through
`e₀` the transport has no zero entry. -/
theorem transport_apply_ne_zero {𝕜 : Type*} [Field 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    {M M' : E → Matrix n n 𝕜} {c : 𝕜} (hc : c ≠ 0) {e₀ : E}
    (hM : ∀ e, e ≠ e₀ → M e = c • 1 ∧ M' e = c • 1) (h₀ : ∀ i j, M e₀ i j ≠ 0)
    (h₀' : ∀ i j, M' e₀ i j ≠ 0) :
    ∀ {x y : V} (p : Λ.Path x y), p.links.card = p.length → e₀ ∈ p.links → ∀ i j,
      p.transport M M' i j ≠ 0
  | _, _, .nil _, _, he, _, _ => by simp [links] at he
  | _, _, .forward e p, hp, he, i, j => by
    obtain ⟨hep, hp⟩ := notMem_links_of_card p e hp
    rw [transport_forward]
    by_cases h : e = e₀
    · subst h
      rw [transport_eq_pow p fun e' he' ↦ hM e' fun h ↦ hep (h ▸ he'), smul_pow, one_pow,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ hc) (h₀ i j)
    · have he' : e₀ ∈ p.links := by
        simp only [links, Finset.mem_insert] at he
        exact he.resolve_left (Ne.symm h)
      rw [(hM e h).1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero hc (transport_apply_ne_zero hc hM h₀ h₀' p hp he' i j)
  | _, _, .backward e p, hp, he, i, j => by
    obtain ⟨hep, hp⟩ := notMem_links_of_card p e hp
    rw [transport_backward]
    by_cases h : e = e₀
    · subst h
      rw [transport_eq_pow p fun e' he' ↦ hM e' fun h ↦ hep (h ▸ he'), smul_pow, one_pow,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ hc) (h₀' i j)
    · have he' : e₀ ∈ p.links := by
        simp only [links, Finset.mem_insert] at he
        exact he.resolve_left (Ne.symm h)
      rw [(hM e h).2, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero hc (transport_apply_ne_zero hc hM h₀ h₀' p hp he' i j)

end Lattice.Path

variable {𝕜 : Type*} [CommRing 𝕜] {V E : Type*} [Fintype V] [Fintype E] {ML : E → Type*}
  {MM : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module 𝕜 (ML e)] [∀ v, AddCommGroup (MM v)]
  [∀ v, Module 𝕜 (MM v)]

/-- **The product functional** of a functional `g v` for every vertex and a functional `f e` for
every link, on the tensor product of the matter and link spaces. -/
noncomputable def tensorFunctional (g : ∀ v, Module.Dual 𝕜 (MM v))
    (f : ∀ e, Module.Dual 𝕜 (ML e)) :
    Module.Dual 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) :=
  TensorProduct.dualDistrib 𝕜 _ _
    (PiTensorProduct.dualDistrib (⨂ₜ[𝕜] v, g v) ⊗ₜ PiTensorProduct.dualDistrib (⨂ₜ[𝕜] e, f e))

/-- The product functional on a product state is the product of the values on the factors. -/
theorem tensorFunctional_tprod (g : ∀ v, Module.Dual 𝕜 (MM v)) (f : ∀ e, Module.Dual 𝕜 (ML e))
    (m : ∀ v, MM v) (l : ∀ e, ML e) :
    tensorFunctional g f (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      (∏ v, g v (m v)) * ∏ e, f e (l e) := by
  rw [tensorFunctional, TensorProduct.dualDistrib_apply, PiTensorProduct.dualDistrib_apply,
    PiTensorProduct.dualDistrib_apply]

omit [Fintype V] [Fintype E] in
/-- A product state with nonzero factors is nonzero, over a field. -/
theorem tprod_tmul_tprod_ne_zero [Finite V] [Finite E] {K : Type*} [Field K] {ML : E → Type*}
    {MM : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module K (ML e)] [∀ v, AddCommGroup (MM v)]
    [∀ v, Module K (MM v)] {m : ∀ v, MM v} {l : ∀ e, ML e} (hm : ∀ v, m v ≠ 0)
    (hl : ∀ e, l e ≠ 0) :
    PiTensorProduct.tprod K m ⊗ₜ[K] PiTensorProduct.tprod K l ≠ 0 := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  choose g hg using fun v ↦ Module.Projective.exists_dual_ne_zero K (hm v)
  choose f hf using fun e ↦ Module.Projective.exists_dual_ne_zero K (hl e)
  intro h
  have h' := congrArg (tensorFunctional g f) h
  rw [tensorFunctional_tprod, map_zero] at h'
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hg v)
    (Finset.prod_ne_zero_iff.mpr fun e _ ↦ hf e) h'

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq V]
  [DecidableEq E] {D : G →* Matrix n n 𝕜} (Λ : Lattice V E)
  (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e))) (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))

/-- **A link operator moves into the product functional**: `f ∘ K_e` is the product functional
with `f_e` replaced by `f_e ∘ K`. -/
theorem tensorFunctional_linkEmb (g : ∀ v, Module.Dual 𝕜 (MM v))
    (f : ∀ e, Module.Dual 𝕜 (ML e)) (e : E) (K : Module.End 𝕜 (ML e))
    (z : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) :
    tensorFunctional g f ((GaugeSystem.tensor Λ link matter).linkEmb e K z) =
      tensorFunctional g (Function.update f e ((f e).comp K)) z := by
  change (tensorFunctional g f ∘ₗ ((GaugeSystem.tensor Λ link matter).linkEmb e K :
    Module.End 𝕜 _)) z = _
  congr 1
  ext m l
  simp only [LinearMap.compMultilinearMap_apply, TensorProduct.AlgebraTensorModule.curry_apply,
    TensorProduct.curry_apply, LinearMap.coe_restrictScalars, LinearMap.coe_comp,
    Function.comp_apply]
  rw [GaugeSystem.tensor_linkEmb_tprod, tensorFunctional_tprod, tensorFunctional_tprod]
  congr 1
  refine Finset.prod_congr rfl fun e' _ ↦ ?_
  by_cases h : e' = e
  · subst h
    simp
  · simp [h]

/-- **A matter operator moves into the product functional**: `g ∘ K_v` is the product
functional with `g_v` replaced by `g_v ∘ K`. -/
theorem tensorFunctional_matterEmb (g : ∀ v, Module.Dual 𝕜 (MM v))
    (f : ∀ e, Module.Dual 𝕜 (ML e)) (v : V) (K : Module.End 𝕜 (MM v))
    (z : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) :
    tensorFunctional g f ((GaugeSystem.tensor Λ link matter).matterEmb v K z) =
      tensorFunctional (Function.update g v ((g v).comp K)) f z := by
  change (tensorFunctional g f ∘ₗ ((GaugeSystem.tensor Λ link matter).matterEmb v K :
    Module.End 𝕜 _)) z = _
  congr 1
  ext m l
  simp only [LinearMap.compMultilinearMap_apply, TensorProduct.AlgebraTensorModule.curry_apply,
    TensorProduct.curry_apply, LinearMap.coe_restrictScalars, LinearMap.coe_comp,
    Function.comp_apply]
  rw [GaugeSystem.tensor_matterEmb_tprod, tensorFunctional_tprod, tensorFunctional_tprod]
  congr 1
  refine Finset.prod_congr rfl fun v' _ ↦ ?_
  by_cases h : v' = v
  · subst h
    simp
  · simp [h]

/-- A string of matter operators moves into the product functional, composing the functional of
every vertex of the string with its string element. -/
theorem tensorFunctional_jwStringOn (τ : ∀ v, Module.End 𝕜 (MM v)) (s : Finset V)
    (g : ∀ v, Module.Dual 𝕜 (MM v)) (f : ∀ e, Module.Dual 𝕜 (ML e))
    (z : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) :
    tensorFunctional g f ((GaugeSystem.tensor Λ link matter).jwStringOn τ s z) =
      tensorFunctional (fun v ↦ if v ∈ s then (g v).comp (τ v) else g v) f z := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp [jwStringOn_empty]
  | insert a s ha ih =>
    rw [Finset.insert_eq, jwStringOn_union _ _ (Finset.disjoint_singleton_left.mpr ha),
      jwStringOn_singleton, Module.End.mul_apply, tensorFunctional_matterEmb, ih]
    congr 2
    funext v
    by_cases hv : v = a
    · subst hv
      simp [ha]
    · simp [hv]

omit [Fintype V] [Fintype E] in
theorem prod_erase_update (f : ∀ e, Module.Dual 𝕜 (ML e)) (l : ∀ e, ML e) (e : E)
    (φ : Module.Dual 𝕜 (ML e)) (s : Finset E) :
    ∏ x ∈ s.erase e, Function.update f e φ x (l x) = ∏ x ∈ s.erase e, f x (l x) :=
  Finset.prod_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

/-- **A Wilson line on a product state.** Let `p` be a path that follows no link twice, `m` and
`l` the factors of a product state and `g`, `f` functionals of the vertices and links. Then the
product functional of `W(p)_{ij}` applied to the product state is
`Π_v g_v(m_v) · Π_{e ∉ p} f_e(l_e) · T_{ij}`, where `T` is the ordered product along `p` of the
matrices of numbers `f_e(U^e_{ab} l_e)` for the links followed forwards and `f_e(U'^e_{ab} l_e)`
for the links followed backwards. -/
theorem tensorFunctional_wilsonLine (g : ∀ v, Module.Dual 𝕜 (MM v)) (m : ∀ v, MM v)
    (l : ∀ e, ML e) : ∀ {x y : V} (p : Λ.Path x y), p.links.card = p.length →
      ∀ (f : ∀ e, Module.Dual 𝕜 (ML e)) (i j : n),
      tensorFunctional g f ((GaugeSystem.tensor Λ link matter).wilsonLine p i j
          (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l)) =
        (∏ v, g v (m v)) * (∏ e ∈ p.linksᶜ, f e (l e)) *
          p.transport (fun e ↦ Matrix.of fun a b ↦ f e ((link e).U a b (l e)))
            (fun e ↦ Matrix.of fun a b ↦ f e ((link e).Urev a b (l e))) i j
  | _, _, .nil _, _, f, i, j => by
    rw [wilsonLine_nil, Lattice.Path.transport_nil, Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · simp [Lattice.Path.links, tensorFunctional_tprod]
    · simp
  | _, _, .forward e p, hp, f, i, j => by
    obtain ⟨he, hp⟩ := Lattice.Path.notMem_links_of_card p e hp
    have hcompl : (insert e p.links)ᶜ = p.linksᶜ.erase e := Finset.compl_insert
    have hmem : e ∈ p.linksᶜ := Finset.mem_compl.mpr he
    simp only [wilsonLine_forward, Matrix.mul_apply, LinearMap.sum_apply, map_sum,
      Module.End.mul_apply, Lattice.Path.transport_forward, Lattice.Path.links, hcompl,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change tensorFunctional g f ((GaugeSystem.tensor Λ link matter).linkEmb e
      ((link e).U i k) _) = _
    rw [tensorFunctional_linkEmb, tensorFunctional_wilsonLine g m l p hp,
      ← Finset.mul_prod_erase _ _ hmem, prod_erase_update,
      Lattice.Path.transport_congr p
        (N := fun e ↦ Matrix.of fun a b ↦ f e ((link e).U a b (l e)))
        (N' := fun e ↦ Matrix.of fun a b ↦ f e ((link e).Urev a b (l e))) fun e' he' ↦ by
          have h : e' ≠ e := fun h ↦ he (h ▸ he')
          simp only [Function.update_of_ne h, and_self]]
    simp only [Function.update_self, LinearMap.coe_comp, Function.comp_apply, Matrix.of_apply]
    ring
  | _, _, .backward e p, hp, f, i, j => by
    obtain ⟨he, hp⟩ := Lattice.Path.notMem_links_of_card p e hp
    have hcompl : (insert e p.links)ᶜ = p.linksᶜ.erase e := Finset.compl_insert
    have hmem : e ∈ p.linksᶜ := Finset.mem_compl.mpr he
    simp only [wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply, map_sum,
      Module.End.mul_apply, Lattice.Path.transport_backward, Lattice.Path.links, hcompl,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change tensorFunctional g f ((GaugeSystem.tensor Λ link matter).linkEmb e
      ((link e).Urev i k) _) = _
    rw [tensorFunctional_linkEmb, tensorFunctional_wilsonLine g m l p hp,
      ← Finset.mul_prod_erase _ _ hmem, prod_erase_update,
      Lattice.Path.transport_congr p
        (N := fun e ↦ Matrix.of fun a b ↦ f e ((link e).U a b (l e)))
        (N' := fun e ↦ Matrix.of fun a b ↦ f e ((link e).Urev a b (l e))) fun e' he' ↦ by
          have h : e' ≠ e := fun h ↦ he (h ▸ he')
          simp only [Function.update_of_ne h, and_self]]
    simp only [Function.update_self, LinearMap.coe_comp, Function.comp_apply, Matrix.of_apply]
    ring

/-! ### Wilson lines on disjoint paths -/

/-- The span of the product states with the matter factors `m` that agree with `l` on every link
outside `s`: the states reached from the product state `m, l` by operators of the links of `s`. -/
def tprodSpanOn (m : ∀ v, MM v) (l : ∀ e, ML e) (s : Finset E) :
    Submodule 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)) :=
  Submodule.span 𝕜 {z | ∃ l' : ∀ e, ML e, (∀ e ∉ s, l' e = l e) ∧
    z = PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l'}

omit [Fintype V] [Fintype E] in
/-- An operator of a link of `s` preserves the span of the product states agreeing with `l`
outside `s`. -/
theorem linkEmb_mem_tprodSpanOn (m : ∀ v, MM v) (l : ∀ e, ML e) {s : Finset E} {e : E}
    (he : e ∈ s) (K : Module.End 𝕜 (ML e)) {z : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)}
    (hz : z ∈ tprodSpanOn m l s) :
    (GaugeSystem.tensor Λ link matter).linkEmb e K z ∈ tprodSpanOn m l s := by
  have hle : tprodSpanOn m l s ≤ (tprodSpanOn m l s).comap
      ((GaugeSystem.tensor Λ link matter).linkEmb e K : Module.End 𝕜 _) := by
    refine Submodule.span_le.mpr fun z hz ↦ ?_
    obtain ⟨l', hl', rfl⟩ := hz
    refine Submodule.subset_span ⟨Function.update l' e (K (l' e)), fun e' he' ↦ ?_, ?_⟩
    · have hne : e' ≠ e := by rintro rfl; exact he' he
      rw [Function.update_of_ne hne, hl' e' he']
    · exact GaugeSystem.tensor_linkEmb_tprod Λ link matter e K m l'
  exact hle hz

omit [Fintype V] [Fintype E] in
/-- **A Wilson line moves a product state only on its links**: `W(p)_{ij}` applied to the product
state `m, l` lies in the span of the product states agreeing with `l` outside any set `s`
containing the links of `p`. -/
theorem wilsonLine_mem_tprodSpanOn (m : ∀ v, MM v) (l : ∀ e, ML e) :
    ∀ {x y : V} (p : Λ.Path x y) (s : Finset E), p.links ⊆ s → ∀ i j : n,
      (GaugeSystem.tensor Λ link matter).wilsonLine p i j
        (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) ∈ tprodSpanOn m l s
  | _, _, .nil _, s, _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    · exact Submodule.subset_span ⟨l, fun _ _ ↦ rfl, rfl⟩
    · exact Submodule.zero_mem _
  | _, _, .forward e p, s, hs, i, j => by
    have he : e ∈ s := hs (Finset.mem_insert_self _ _)
    have hp : p.links ⊆ s := (Finset.subset_insert _ _).trans hs
    rw [wilsonLine_forward, Matrix.mul_apply, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k _ ↦
      linkEmb_mem_tprodSpanOn Λ link matter m l he _ (wilsonLine_mem_tprodSpanOn m l p s hp k j)
  | _, _, .backward e p, s, hs, i, j => by
    have he : e ∈ s := hs (Finset.mem_insert_self _ _)
    have hp : p.links ⊆ s := (Finset.subset_insert _ _).trans hs
    rw [wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k _ ↦
      linkEmb_mem_tprodSpanOn Λ link matter m l he _ (wilsonLine_mem_tprodSpanOn m l p s hp k j)

/-- **A Wilson line on a state moved only off its path.** Let `p` follow no link twice and avoid
the set `s`. On a state `z` agreeing with the product state `m, l` outside `s`, the product
functional of `W(p)_{ij} z`, times the values `f_e(l_e)` on the links of `p`, is the transport
`T_{ij}` of `tensorFunctional_wilsonLine` times the product functional of `z`. With
`z = W(q)_{ab} |m, l⟩` for a path `q` disjoint from `p` this evaluates the product of two Wilson
lines on a product state. -/
theorem tensorFunctional_wilsonLine_mul_prod (g : ∀ v, Module.Dual 𝕜 (MM v)) (m : ∀ v, MM v)
    (l : ∀ e, ML e) {x y : V} (p : Λ.Path x y) (hp : p.links.card = p.length) {s : Finset E}
    (hps : Disjoint p.links s) (f : ∀ e, Module.Dual 𝕜 (ML e)) (i j : n)
    {z : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e)} (hz : z ∈ tprodSpanOn m l s) :
    tensorFunctional g f ((GaugeSystem.tensor Λ link matter).wilsonLine p i j z) *
        ∏ e ∈ p.links, f e (l e) =
      p.transport (fun e ↦ Matrix.of fun a b ↦ f e ((link e).U a b (l e)))
          (fun e ↦ Matrix.of fun a b ↦ f e ((link e).Urev a b (l e))) i j *
        tensorFunctional g f z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l', hl', rfl⟩ := hz
    have hl : ∀ e ∈ p.links, l' e = l e := fun e he ↦
      hl' e (Finset.disjoint_left.mp hps he)
    rw [tensorFunctional_wilsonLine Λ link matter g m l' p hp f i j, tensorFunctional_tprod,
      Lattice.Path.transport_congr p
        (N := fun e ↦ Matrix.of fun a b ↦ f e ((link e).U a b (l e)))
        (N' := fun e ↦ Matrix.of fun a b ↦ f e ((link e).Urev a b (l e))) fun e he ↦ by
          simp only [hl e he, and_self],
      ← Finset.prod_compl_mul_prod p.links fun e ↦ f e (l' e),
      Finset.prod_congr rfl fun e he ↦ congrArg (f e) (hl e he)]
    ring
  | zero => simp
  | add z z' _ _ hz hz' => rw [map_add, map_add, map_add, add_mul, hz, hz', mul_add]
  | smul c z _ hz => rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc, hz,
      mul_left_comm]

end GaugeSystem

end LGT
