/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonAdjoint
import LGTLean.Models.YangMills.SpecialUnitary
import LGTLean.Realization.RepresentativeFunctionsSpectrum
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The inner product of the lattice gauge theory of a compact group

The states of the Yang–Mills theory of a compact matrix group `G` on a finite lattice are functions
of the configurations `g : E → G` of group elements on the links, with values in the matter space
(`LGT.YangMills.evalConfig`). Their inner product is that of `L²(G^E)` with the product Haar
measure, summed over an orthonormal basis of the matter,

`⟨ψ, φ⟩ = Σ_m ∫ conj(ψ_m(g)) φ_m(g) Π_e dμ(g_e)`  (`LGT.YangMills.latticeInner`).

For a basis of the representative functions orthonormal in `L²(G)`, the product states form an
orthonormal basis of the state space (`LGT.YangMills.latticeInner_eq_basisInner`): the inner
product is the tensor product of those of the links and of the matter, and it is positive definite.

Consequences, for normalized Hermitian generators and every real coupling:

* the Kogut–Susskind Hamiltonian is symmetric (`LGT.YangMills.latticeInner_hamiltonian`);
* the electric energy is nonnegative (`LGT.YangMills.latticeInner_electric_nonneg`).

The states are the algebraic tensor product, finite combinations of products of representative
functions; the completion and the self-adjoint extension of the Hamiltonian are not treated.

Source: the Hilbert space of Kogut and Susskind; Zohar, Cirac and Reznik, arXiv:1503.02312v2,
lines 640–700.

## Main definitions

* `LGT.YangMills.latticeInner` — the inner product.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct ComplexOrder

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ManyBody.IsAdjointPair

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {A A' B B' : Module.End ℂ M}

theorem add (hA : IsAdjointPair b A A') (hB : IsAdjointPair b B B') :
    IsAdjointPair b (A + B) (A' + B') := fun u v ↦ by
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, hA, hB]

/-- Conjugate multiples of adjoint operators are adjoint. -/
theorem smul (c : ℂ) (hA : IsAdjointPair b A A') :
    IsAdjointPair b (c • A) (star c • A') := fun u v ↦ by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smulₛₗ, map_smul, LinearMap.smul_apply, hA,
    starRingEnd_apply]

/-- The sum of an operator and its adjoint is its own adjoint. -/
theorem add_self_adjoint (hA : IsAdjointPair b A A') : IsAdjointPair b (A + A') (A + A') := by
  have h := hA.add hA.symm
  rwa [add_comm A' A] at h

end ManyBody.IsAdjointPair

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [Fintype E] {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] {κM : V → Type*}

/-- The value of a product basis state at a configuration. -/
theorem evalConfig_productBasis (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    [DecidableEq (∀ v, κM v)] {κ : Type*} (b : Module.Basis κ ℂ (Space D)) (m : ∀ v, κM v)
    (g : E → G) (p : (∀ v, κM v) × (E → κ)) :
    evalConfig (fun v ↦ (bM v).coord (m v)) g (productBasis bM (fun _ ↦ b) p) =
      (if p.1 = m then 1 else 0) * ∏ e, (b (p.2 e)).1 (g e) := by
  classical
  rw [evalConfig, productBasis_apply, tensorFunctional_tprod]
  congr 1
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

variable (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {κ : Type*} {b : Module.Basis κ ℂ (Space D)}

/-- The product of the values of two product basis states at a configuration. -/
theorem star_evalConfig_mul_productBasis [DecidableEq (∀ v, κM v)]
    (p q : (∀ v, κM v) × (E → κ)) (m : ∀ v, κM v) (g : E → G) :
    star (evalConfig (fun v ↦ (bM v).coord (m v)) g (productBasis bM (fun _ ↦ b) p)) *
        evalConfig (fun v ↦ (bM v).coord (m v)) g (productBasis bM (fun _ ↦ b) q) =
      ((if p.1 = m then 1 else 0) * if q.1 = m then 1 else 0) *
        ∏ e, star ((b (p.2 e)).1 (g e)) * (b (q.2 e)).1 (g e) := by
  rw [evalConfig_productBasis, evalConfig_productBasis, star_mul', star_prod,
    Finset.prod_mul_distrib, apply_ite star, star_one, star_zero]
  ring

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hD in
theorem integrable_star_evalConfig_mul_productBasis (p q : (∀ v, κM v) × (E → κ))
    (m : ∀ v, κM v) :
    Integrable (fun g : E → G ↦
      star (evalConfig (fun v ↦ (bM v).coord (m v)) g (productBasis bM (fun _ ↦ b) p)) *
        evalConfig (fun v ↦ (bM v).coord (m v)) g (productBasis bM (fun _ ↦ b) q))
      (Measure.pi fun _ ↦ μ) := by
  classical
  simp only [star_evalConfig_mul_productBasis]
  have h1 : ∀ e, Integrable (fun x ↦ star ((b (p.2 e)).1 x) * (b (q.2 e)).1 x) μ := fun e ↦
    ((continuous hD (b (p.2 e))).star.mul
      (continuous hD (b (q.2 e)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  exact (Integrable.fintype_prod_dep (μ := fun _ : E ↦ μ) h1).const_mul _

/-- The orthogonality of the product basis states, for each component of the matter. -/
theorem integral_star_evalConfig_mul_productBasis [DecidableEq κ] [DecidableEq (∀ v, κM v)]
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (p q : (∀ v, κM v) × (E → κ))
    (m : ∀ v, κM v) :
    ∫ g : E → G,
      star (evalConfig (fun v ↦ (bM v).coord (m v)) g (productBasis bM (fun _ ↦ b) p)) *
        evalConfig (fun v ↦ (bM v).coord (m v)) g (productBasis bM (fun _ ↦ b) q)
      ∂(Measure.pi fun _ ↦ μ) =
      (if p.1 = m then 1 else 0) * if p = q then 1 else 0 := by
  simp only [star_evalConfig_mul_productBasis]
  rw [integral_const_mul, integral_fintype_prod_eq_prod fun e x ↦
    star ((b (p.2 e)).1 x) * (b (q.2 e)).1 x]
  have h1 : ∀ e, ∫ x, star ((b (p.2 e)).1 x) * (b (q.2 e)).1 x ∂μ =
      if p.2 e = q.2 e then 1 else 0 := fun e ↦ by
    rw [← haarInner_eq μ hD hU, hb, basisInner_basis]
  simp only [h1]
  rw [Finset.prod_ite_zero]
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [Finset.mem_univ, forall_const, Finset.prod_const_one, Prod.mk.injEq, ← funext_iff]
  by_cases h1 : p1 = m
  · subst h1
    by_cases h2 : p2 = q2 <;> by_cases h3 : p1 = q1 <;>
      simp [h2, h3, eq_comm (a := q1)]
  · simp [h1]

variable [DecidableEq V] [∀ v, Fintype (κM v)]

/-- **The inner product of the lattice gauge theory**, that of `L²(G^E)` with the product of the
measure `μ` of the links, for the matter states with orthonormal bases `bM`. -/
def latticeInner (ψ φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) : ℂ :=
  ∑ m : ∀ v, κM v, ∫ g : E → G, star (evalConfig (fun v ↦ (bM v).coord (m v)) g ψ) *
    evalConfig (fun v ↦ (bM v).coord (m v)) g φ ∂Measure.pi fun _ ↦ μ

/-- **The product states of an orthonormal basis of the links are orthonormal**: the inner product
is the tensor product of the inner products of the links and of the matter. -/
theorem latticeInner_eq_basisInner
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (ψ φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner bM μ ψ φ = basisInner (productBasis bM fun _ ↦ b) ψ φ := by
  classical
  set B := productBasis bM fun _ : E ↦ b with hB
  set A : ((∀ v, κM v) × (E → κ)) → (∀ v, κM v) → (E → G) → ℂ := fun p m g ↦
    evalConfig (fun v ↦ (bM v).coord (m v)) g (B p) with hA
  have hint : ∀ p q m, Integrable (fun g ↦ star (A p m g) * A q m g)
      (Measure.pi fun _ : E ↦ μ) := integrable_star_evalConfig_mul_productBasis bM μ hD
  have hval : ∀ p q m, ∫ g, star (A p m g) * A q m g ∂(Measure.pi fun _ : E ↦ μ) =
      (if p.1 = m then 1 else 0) * if p = q then 1 else 0 :=
    integral_star_evalConfig_mul_productBasis bM μ hD hU hb
  clear_value A
  have hexp : ∀ (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) m g,
      evalConfig (fun v ↦ (bM v).coord (m v)) g ψ =
        ∑ p ∈ (B.repr ψ).support, B.repr ψ p * A p m g := fun ψ m g ↦ by
    subst hA
    conv_lhs => rw [← B.linearCombination_repr ψ]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, smul_eq_mul]
  have hterm : ∀ m, ∫ g : E → G, star (evalConfig (fun v ↦ (bM v).coord (m v)) g ψ) *
      evalConfig (fun v ↦ (bM v).coord (m v)) g φ ∂(Measure.pi fun _ ↦ μ) =
      ∑ p ∈ (B.repr ψ).support, ∑ q ∈ (B.repr φ).support,
        (star (B.repr ψ p) * B.repr φ q) *
          ((if p.1 = m then 1 else 0) * if p = q then 1 else 0) := fun m ↦ by
    have h1 : ∀ g, star (evalConfig (fun v ↦ (bM v).coord (m v)) g ψ) *
        evalConfig (fun v ↦ (bM v).coord (m v)) g φ =
        ∑ p ∈ (B.repr ψ).support, ∑ q ∈ (B.repr φ).support,
          (star (B.repr ψ p) * B.repr φ q) * (star (A p m g) * A q m g) := fun g ↦ by
      rw [hexp ψ, hexp φ, star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [star_mul']
      ring
    simp only [h1]
    rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
      (hint p q m).const_mul _]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ (hint p q m).const_mul _]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [integral_const_mul, hval]
  rw [latticeInner, Finset.sum_congr rfl fun m _ ↦ hterm m, basisInner_apply, Finsupp.sum,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  have h1 : ∀ q, ∑ m, (star (B.repr ψ p) * B.repr φ q) *
      ((if p.1 = m then 1 else 0) * if p = q then 1 else 0) =
      if p = q then star (B.repr ψ p) * B.repr φ q else 0 := fun q ↦ by
    rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq, ite_eq_left_of_eq_true]
    · simp
    · simp
  rw [Finset.sum_congr rfl fun q _ ↦ h1 q, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, mul_zero]

/-! ### Positivity -/

variable (b) in
/-- The Hermitian symmetry of the inner product. -/
theorem star_latticeInner (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (ψ φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    star (latticeInner bM μ ψ φ) = latticeInner bM μ φ ψ := by
  rw [latticeInner_eq_basisInner bM μ hD hU hb, latticeInner_eq_basisInner bM μ hD hU hb,
    star_basisInner]

include hD hU in
/-- **The inner product is positive definite**, for a measure positive on open sets. -/
theorem latticeInner_self_eq_zero [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} :
    latticeInner bM μ ψ ψ = 0 ↔ ψ = 0 := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis (T := (Empty.elim : Empty → lieAlgebra D)) μ hD
    hU (fun a ↦ a.elim) fun a ↦ a.elim
  rw [latticeInner_eq_basisInner bM μ hD hU hb, basisInner_self_eq_zero_iff]

/-! ### The Hamiltonian -/

variable [DecidableEq E] (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

omit [Fintype V] [Fintype E] [∀ v, Fintype (κM v)] in
/-- **The reversed Wilson line is the adjoint of the Wilson line**, in a product basis orthonormal
for the Haar measure. -/
theorem isAdjointPair_wilsonLine [Finite V] [Finite E]
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') {x y : V} (p : Λ.Path x y)
    (i j : n) :
    IsAdjointPair (productBasis bM fun _ : E ↦ b) ((system Λ matter).wilsonLine p i j)
      ((system Λ matter).wilsonLine p.reverse j i) := by
  have h1 : ∀ a a', IsAdjointPair b (linkU D a a') (linkUrev D a' a) := fun a a' f f' ↦ by
    rw [← hb, ← hb, haarInner_linkU]
  exact GaugeSystem.isAdjointPair_wilsonLine (ML := fun _ : E ↦ Space D) (bM := bM)
    (bL := fun _ ↦ b) (link := fun _ ↦ gaugeLink D) (matter := matter)
    (fun _ ↦ h1) (fun _ a a' ↦ (h1 a' a).symm) p i j

omit [Fintype V] [Fintype E] [∀ v, Fintype (κM v)] in
/-- The reversed Wilson loop is the adjoint of the Wilson loop. -/
theorem isAdjointPair_wilsonLoop [Finite V] [Finite E]
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') {x : V} (p : Λ.Path x x) :
    IsAdjointPair (productBasis bM fun _ : E ↦ b) ((system Λ matter).wilsonLoop p)
      ((system Λ matter).wilsonLoop p.reverse) :=
  .sum _ fun i _ ↦ isAdjointPair_wilsonLine bM μ hD hU Λ matter hb p i i

variable {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}

omit [Fintype V] [∀ v, Fintype (κM v)] in
/-- **The electric Hamiltonian is symmetric**, for Hermitian generators and a real coupling. -/
theorem isAdjointPair_electric [Finite V] [μ.IsMulLeftInvariant] (hT : ∀ a, (T a).1.IsHermitian)
    (h : ∀ a, ∃ γ, IsOneParameter D (T a).1 γ)
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (g2 : ℝ) :
    IsAdjointPair (productBasis bM fun _ : E ↦ b)
      ((system Λ matter).electric fun _ ↦ ((g2 : ℂ) / 2) • casimir T)
      ((system Λ matter).electric fun _ ↦ ((g2 : ℂ) / 2) • casimir T) := by
  have h1 : IsAdjointPair b (((g2 : ℂ) / 2) • casimir T) (((g2 : ℂ) / 2) • casimir T) :=
    fun f f' ↦ by
      have h2 : star ((g2 : ℂ) / 2) = (g2 : ℂ) / 2 := by simp
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smulₛₗ, map_smul, LinearMap.smul_apply,
        ← hb, ← hb, haarInner_casimir_comm μ hD hU hT h, starRingEnd_apply, h2]
  exact .sum _ fun e _ ↦ GaugeSystem.isAdjointPair_linkEmb h1

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [Fintype V] [∀ v, Fintype (κM v)] in
/-- **The electric Hamiltonian is diagonal in the product basis** of an eigenbasis of the links,
with a coupling for every link: `H_E = Σ_e a_e λ_{y e}`. -/
theorem electric_link_productBasis [Finite V] {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (a : E → ℝ) (p : (∀ v, κM v) × (E → κ)) :
    (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T)
        (productBasis bM (fun _ ↦ b) p) =
      ((∑ e, a e * ev (p.2 e) : ℝ) : ℂ) • productBasis bM (fun _ ↦ b) p := by
  rw [GaugeSystem.electric, LinearMap.sum_apply]
  have h1 : ∀ e, (system Λ matter).linkEmb e ((a e : ℂ) • casimir T)
      (productBasis bM (fun _ ↦ b) p) =
      ((a e : ℂ) * ev (p.2 e)) • productBasis bM (fun _ ↦ b) p := fun e ↦ by
    rw [productBasis_apply]
    exact GaugeSystem.tensor_linkEmb_tprod_of_eq_smul _ _ _ e _ _ _
      (by rw [LinearMap.smul_apply, hev, smul_smul])
  rw [Finset.sum_congr rfl fun e _ ↦ h1 e, ← Finset.sum_smul]
  push_cast
  rfl

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [Fintype V] [∀ v, Fintype (κM v)] in
/-- The electric Hamiltonian in the product basis of an eigenbasis of the links,
`H_E = (g²/2) Σ_e λ_{y e}`. -/
theorem electric_productBasis [Finite V] {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (g2 : ℝ) (p : (∀ v, κM v) × (E → κ)) :
    (system Λ matter).electric (fun _ ↦ ((g2 : ℂ) / 2) • casimir T)
        (productBasis bM (fun _ ↦ b) p) =
      ((g2 / 2 * ∑ e, ev (p.2 e) : ℝ) : ℂ) • productBasis bM (fun _ ↦ b) p := by
  rw [Finset.mul_sum, ← electric_link_productBasis bM Λ matter hev fun _ ↦ g2 / 2]
  push_cast
  rfl

include hD hU in
/-- **The electric energy is nonnegative**, for Hermitian generators and `g² ≥ 0`:
`⟨ψ, H_E ψ⟩ ≥ 0`. -/
theorem latticeInner_electric_nonneg [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hT : ∀ a, (T a).1.IsHermitian) (h : ∀ a, ∃ γ, IsOneParameter D (T a).1 γ) {g2 : ℝ}
    (hg : 0 ≤ g2) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    0 ≤ latticeInner bM μ ψ
      ((system Λ matter).electric (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) ψ) := by
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ hD hU hT h
  have hev0 : ∀ k, 0 ≤ ev k := fun k ↦ by
    have h1 := haarInner_casimir_nonneg μ hD hU hT h (b k)
    classical
    rw [hb, hev, map_smul, basisInner_basis] at h1
    simpa using h1
  rw [latticeInner_eq_basisInner bM μ hD hU hb,
    basisInner_apply_of_eigenbasis _ (electric_productBasis bM Λ matter hev g2)]
  exact Complex.zero_le_real.2 (Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun e _ ↦ hev0 _)) (by positivity))

variable (V) in
/-- The orthonormal basis of the one-dimensional matter spaces of the pure theory. -/
def noMatterBasis (_ : V) : Module.Basis Unit ℂ ℂ :=
  Module.Basis.singleton Unit ℂ

omit [TopologicalSpace G] [CompactSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [IsFiniteMeasure μ] [DecidableEq E] in
/-- **The inner product of the pure theory** is that of `L²(G^E)`. -/
theorem latticeInner_noMatter (ψ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner (noMatterBasis V) μ ψ φ =
      ∫ g : E → G, star (evalConfig (fun _ ↦ LinearMap.id) g ψ) *
        evalConfig (fun _ ↦ LinearMap.id) g φ ∂Measure.pi fun _ ↦ μ := by
  have h : ∀ (v : V) (u : Unit), (noMatterBasis V v).coord u = LinearMap.id := fun v u ↦ by
    refine LinearMap.ext_ring ?_
    simp [noMatterBasis]
  simp only [latticeInner, h, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The Hamiltonian as the sum of its electric and magnetic parts. -/
theorem hamiltonian_eq_electric_add [DecidableEq ι] {P : Type*} [Fintype P]
    (hTb : IsColourBasis T) (g2 : ℂ) (plaq : P → Σ x : V, Λ.Path x x) :
    hamiltonian Λ hTb g2 plaq =
      (system Λ (noMatter V D)).electric (fun _ ↦ (g2 / 2) • casimir T) +
        (-(1 / (2 * g2))) • ∑ p, ((system Λ (noMatter V D)).wilsonLoop (plaq p).2 +
          (system Λ (noMatter V D)).wilsonLoop (plaq p).2.reverse) := by
  rw [hamiltonian_eq, GaugeSystem.electric, Finset.smul_sum, neg_smul, sub_eq_add_neg]
  simp only [map_smul]

omit [Fintype V] [∀ v, Fintype (κM v)] in
/-- The sum of the electric energy and of a real multiple of a sum of Wilson loops in both
orientations is its own adjoint, for arbitrary matter. -/
theorem isAdjointPair_electric_add_wilsonLoops [Finite V] [μ.IsMulLeftInvariant]
    {P : Type*} [Fintype P] (hT : ∀ a, (T a).1.IsHermitian)
    (h : ∀ a, ∃ γ, IsOneParameter D (T a).1 γ)
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (g2 β : ℝ)
    (plaq : P → Σ x : V, Λ.Path x x) :
    IsAdjointPair (productBasis bM fun _ : E ↦ b)
      ((system Λ matter).electric (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) +
        (β : ℂ) • ∑ p, ((system Λ matter).wilsonLoop (plaq p).2 +
          (system Λ matter).wilsonLoop (plaq p).2.reverse))
      ((system Λ matter).electric (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) +
        (β : ℂ) • ∑ p, ((system Λ matter).wilsonLoop (plaq p).2 +
          (system Λ matter).wilsonLoop (plaq p).2.reverse)) := by
  have hE := isAdjointPair_electric bM μ hD hU Λ matter hT h hb g2
  have hM := (IsAdjointPair.sum Finset.univ fun p _ ↦ (isAdjointPair_wilsonLoop bM μ hD hU Λ
    matter hb (plaq p).2).add_self_adjoint).smul (β : ℂ)
  rw [show star (β : ℂ) = β from Complex.conj_ofReal β] at hM
  exact hE.add hM

omit [∀ v, Fintype (κM v)] in
/-- The Hamiltonian is its own adjoint in a product basis orthonormal for the Haar measure. -/
theorem isAdjointPair_hamiltonian [DecidableEq ι] [μ.IsMulLeftInvariant]
    {P : Type*} [Fintype P] (hTb : IsColourBasis T) (hT : ∀ a, (T a).1.IsHermitian)
    (h : ∀ a, ∃ γ, IsOneParameter D (T a).1 γ)
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (g2 : ℝ)
    (plaq : P → Σ x : V, Λ.Path x x) :
    IsAdjointPair (productBasis (noMatterBasis V) fun _ : E ↦ b) (hamiltonian Λ hTb g2 plaq)
      (hamiltonian Λ hTb g2 plaq) := by
  have h1 := isAdjointPair_electric_add_wilsonLoops (MM := fun _ : V ↦ ℂ) (noMatterBasis V) μ hD hU
    Λ (noMatter V D) hT h hb g2 (-(1 / (2 * g2))) plaq
  have h2 : ((-(1 / (2 * g2)) : ℝ) : ℂ) = -(1 / (2 * (g2 : ℂ))) := by push_cast; rfl
  rw [h2] at h1
  rw [hamiltonian_eq_electric_add]
  exact h1

omit [∀ v, Fintype (κM v)] in
include hD hU in
/-- **The Kogut–Susskind Hamiltonian is symmetric**, for Hermitian generators and every real
coupling: `⟨H ψ, φ⟩ = ⟨ψ, H φ⟩`. -/
theorem latticeInner_hamiltonian [DecidableEq ι] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {P : Type*} [Fintype P] (hTb : IsColourBasis T) (hT : ∀ a, (T a).1.IsHermitian)
    (h : ∀ a, ∃ γ, IsOneParameter D (T a).1 γ) (g2 : ℝ) (plaq : P → Σ x : V, Λ.Path x x)
    (ψ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner (noMatterBasis V) μ (hamiltonian Λ hTb g2 plaq ψ) φ =
      latticeInner (noMatterBasis V) μ ψ (hamiltonian Λ hTb g2 plaq φ) := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU hT h
  rw [latticeInner_eq_basisInner _ μ hD hU hb, latticeInner_eq_basisInner _ μ hD hU hb]
  exact isAdjointPair_hamiltonian μ hD hU Λ hTb hT h hb g2 plaq ψ φ

end YangMills

end LGT

end
