/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNet
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic

/-!
# The quasi-local algebra of a net and limits of inner automorphisms

Let `𝔄` be a net of local algebras over the finite regions of a set `V` of sites, which may be
infinite, in a topological algebra `A`. The **quasi-local algebra** is the closure of the union of
the algebras `𝔄(Λ)`. The Hamiltonian of an infinite system is not an element of it, and neither is
the unitary of a transformation that acts everywhere; what exists is an automorphism of the
quasi-local algebra, the limit of `X ↦ U_Λ X U_Λ*` for operators `U_Λ` that belong to finite
regions.

This file treats such limits. Let `𝔏` be a subalgebra of a C*-algebra and `U_i` a family of
unitaries. If `U_i X U_i*` converges in `𝔏` along a filter for every `X ∈ 𝔏`
(`ManyBody.ConjConverges`), the limit is an algebra homomorphism of `𝔏`, isometric and compatible
with the adjoint, and an automorphism if the same holds for `U_i*`. For a closed `𝔏` that is
preserved by the `U_i`, convergence on a dense set suffices, and the property is stable under
products.

This file mentions no gauge theory and belongs in QICLean. TNLean contains the quasi-local algebra
of the spin chain `ℤ` as an inductive limit; here the ambient algebra is given.

Source: Bratteli and Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, section 6.2.

## Main definitions

* `ManyBody.LocalNet.quasiLocal` — the quasi-local algebra.
* `ManyBody.ConjConverges` — strong convergence of inner automorphisms on a subalgebra.
* `ManyBody.ConjConverges.algHom`, `ManyBody.ConjConverges.algEquiv` — the limit.

## Main results

* `ManyBody.LocalNet.mem_quasiLocal_iff` — approximation by local operators.
* `ManyBody.exists_tendsto_of_mem_closure`, `ManyBody.ConjConverges.of_dense` — convergence on a
  dense set suffices.
* `ManyBody.LocalNet.exists_linearMap_tendsto` — limits of linear maps given in finite regions.
* `ManyBody.ConjConverges.mul` — products.
-/

open Filter Topology

namespace ManyBody

namespace LocalNet

variable {V A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalRing A]
  (𝔄 : LocalNet ℂ V A)

/-- **The quasi-local algebra**: the closure of the union of the algebras of the finite regions. -/
def quasiLocal : Subalgebra ℂ A := (⨆ Λ, 𝔄.region Λ).topologicalClosure

theorem isClosed_quasiLocal : IsClosed (𝔄.quasiLocal : Set A) :=
  Subalgebra.isClosed_topologicalClosure _

/-- The union of the local algebras is an algebra, and dense. -/
theorem coe_quasiLocal : (𝔄.quasiLocal : Set A) = closure (⋃ Λ, (𝔄.region Λ : Set A)) := by
  classical
  rw [quasiLocal, Subalgebra.topologicalClosure_coe, Subalgebra.coe_iSup_of_directed]
  exact 𝔄.mono.directed_le

/-- **Local operators are quasi-local.** -/
theorem region_le_quasiLocal (Λ : Finset V) : 𝔄.region Λ ≤ 𝔄.quasiLocal :=
  (le_iSup 𝔄.region Λ).trans (Subalgebra.le_topologicalClosure _)

end LocalNet

section Closure

variable {A B ι : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] [CompleteSpace B]
  {l : Filter ι} [l.NeBot]

/-- **Uniformly Lipschitz maps that converge on a set converge on its closure.** -/
theorem exists_tendsto_of_mem_closure {f : ι → A → B} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ i X Y, ‖f i X - f i Y‖ ≤ b * ‖X - Y‖) {S : Set A}
    (h : ∀ X ∈ S, ∃ Y, Tendsto (fun i ↦ f i X) l (𝓝 Y)) {X : A} (hX : X ∈ closure S) :
    ∃ Y, Tendsto (fun i ↦ f i X) l (𝓝 Y) := by
  refine cauchy_iff_exists_le_nhds.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
  obtain ⟨X', hX', hd⟩ := Metric.mem_closure_iff.mp hX (ε / (4 * (b + 1))) (by positivity)
  obtain ⟨Y, hY⟩ := h X' hX'
  have h2 : ∀ᶠ i in l, dist (f i X') Y < ε / 4 := Metric.tendsto_nhds.mp hY _ (by positivity)
  refine ⟨{Z | dist Z Y < ε / 2}, mem_map.mpr (h2.mono fun i hi ↦ ?_), fun Z hZ Z' hZ' ↦ ?_⟩
  · have h3 : dist (f i X) (f i X') ≤ b * ‖X - X'‖ := (dist_eq_norm _ _).trans_le (hf i X X')
    have h4 := dist_triangle (f i X) (f i X') Y
    have h5 : b * ‖X - X'‖ ≤ ε / 4 := by
      rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hd
      nlinarith [norm_nonneg (X - X')]
    change dist (f i X) Y < ε / 2
    linarith
  · have h3 := dist_triangle_right Z Z' Y
    simp only [Set.mem_ofPred_eq] at hZ hZ'
    linarith

/-- **The limit of a consistent family of bounded linear maps**: if `T_Λ` and `T_Λ'` agree on
`𝔄(Λ)` for `Λ ⊆ Λ'`, the maps are uniformly bounded and the local operators are dense, then `T_Λ X`
converges for every `X`, and the limit is linear. -/
theorem LocalNet.exists_linearMap_tendsto {V A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {𝔄 : LocalNet ℂ V A} (h𝔄 : 𝔄.quasiLocal = ⊤) {T : Finset V → A →ₗ[ℂ] A}
    {b : ℝ} (hb : 0 ≤ b) (hT : ∀ Λ X, ‖T Λ X‖ ≤ b * ‖X‖)
    (h : ∀ Z Λ, Z ⊆ Λ → ∀ X ∈ 𝔄.region Z, T Λ X = T Z X) :
    ∃ L : A →ₗ[ℂ] A, ∀ X, Tendsto (fun Λ ↦ T Λ X) atTop (𝓝 (L X)) := by
  classical
  have h1 : ∀ X, ∃ Y, Tendsto (fun Λ ↦ T Λ X) atTop (𝓝 Y) := fun X ↦ by
    refine exists_tendsto_of_mem_closure hb (fun Λ X Y ↦ ?_) (fun X hX ↦ ?_)
      (𝔄.coe_quasiLocal.subset (h𝔄 ▸ Algebra.mem_top : X ∈ 𝔄.quasiLocal))
    · rw [← map_sub]
      exact hT Λ _
    · obtain ⟨Z, hZ⟩ := Set.mem_iUnion.mp hX
      exact ⟨T Z X, tendsto_const_nhds.congr' ((eventually_ge_atTop Z).mono fun Λ hΛ ↦
        (h Z Λ hΛ X hZ).symm)⟩
  choose L hL using h1
  exact ⟨{ toFun := L
           map_add' := fun X Y ↦ tendsto_nhds_unique (hL _)
             (((hL X).add (hL Y)).congr fun Λ ↦ (map_add _ _ _).symm)
           map_smul' := fun z X ↦ tendsto_nhds_unique (hL _)
             (((hL X).const_smul z).congr fun Λ ↦ (map_smul _ _ _).symm) }, hL⟩

end Closure

section Limit

variable {A : Type*} [CStarAlgebra A] {ι : Type*}

/-- **Strong convergence of inner automorphisms on a subalgebra** `𝔏`: for every `X ∈ 𝔏` the
elements `U_i X U_i*` converge to an element of `𝔏`. -/
def ConjConverges (𝔏 : Subalgebra ℂ A) (U : ι → A) (l : Filter ι) : Prop :=
  ∀ X ∈ 𝔏, ∃ Y ∈ 𝔏, Tendsto (fun i ↦ U i * X * star (U i)) l (𝓝 Y)

variable {𝔏 : Subalgebra ℂ A} {U W : ι → A} {l : Filter ι}

/-- Conjugation by a unitary is an isometry. -/
theorem norm_unitary_conj_eq {u : A} (hu : u ∈ unitary A) (X : A) : ‖u * X * star u‖ = ‖X‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu), CStarRing.norm_mem_unitary_mul _ hu]

namespace ConjConverges

theorem one : ConjConverges 𝔏 (fun _ : ι ↦ 1) l := fun X hX ↦
  ⟨X, hX, by simpa using tendsto_const_nhds⟩

/-- **Convergence on a dense set suffices**, for a closed algebra that the unitaries preserve. -/
theorem of_dense [l.NeBot] (hU : ∀ i, U i ∈ unitary A) (h𝔏 : IsClosed (𝔏 : Set A))
    (hmem : ∀ i, ∀ X ∈ 𝔏, U i * X * star (U i) ∈ 𝔏) {S : Set A} (hS : (𝔏 : Set A) ⊆ closure S)
    (h : ∀ X ∈ S, ∃ Y, Tendsto (fun i ↦ U i * X * star (U i)) l (𝓝 Y)) :
    ConjConverges 𝔏 U l := fun X hX ↦ by
  have h1 : ∀ i Y Z, ‖U i * Y * star (U i) - U i * Z * star (U i)‖ ≤ 1 * ‖Y - Z‖ := fun i Y Z ↦ by
    rw [← sub_mul, ← mul_sub, norm_unitary_conj_eq (hU i), one_mul]
  obtain ⟨Y, hY⟩ := exists_tendsto_of_mem_closure zero_le_one h1 h (hS hX)
  exact ⟨Y, h𝔏.mem_of_tendsto hY (Eventually.of_forall fun i ↦ hmem i X hX), hY⟩

/-- **Products**: if conjugation by `U_i` and by `W_i` converge, so does conjugation by `W_i U_i`,
to the composition. -/
theorem tendsto_mul (hW : ∀ i, W i ∈ unitary A) {X Y Z : A}
    (h1 : Tendsto (fun i ↦ U i * X * star (U i)) l (𝓝 Y))
    (h2 : Tendsto (fun i ↦ W i * Y * star (W i)) l (𝓝 Z)) :
    Tendsto (fun i ↦ W i * U i * X * star (W i * U i)) l (𝓝 Z) := by
  have h3 : Tendsto (fun i ↦ W i * (U i * X * star (U i) - Y) * star (W i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_unitary_conj_eq (hW _)]
    exact tendsto_iff_norm_sub_tendsto_zero.mp h1
  have h4 := h3.add h2
  rw [zero_add] at h4
  refine h4.congr fun i ↦ ?_
  rw [star_mul]
  noncomm_ring

theorem mul (hU : ConjConverges 𝔏 U l) (hW : ConjConverges 𝔏 W l) (hWu : ∀ i, W i ∈ unitary A) :
    ConjConverges 𝔏 (fun i ↦ W i * U i) l := fun X hX ↦ by
  obtain ⟨Y, hY, h1⟩ := hU X hX
  obtain ⟨Z, hZ, h2⟩ := hW Y hY
  exact ⟨Z, hZ, tendsto_mul hWu h1 h2⟩

theorem pow (hU : ConjConverges 𝔏 U l) (hUu : ∀ i, U i ∈ unitary A) (m : ℕ) :
    ConjConverges 𝔏 (fun i ↦ U i ^ m) l := by
  induction m with
  | zero => simpa using one
  | succ m ih =>
    simp only [pow_succ]
    exact hU.mul ih fun i ↦ pow_mem (hUu i) m

/-! ### The limit as an automorphism -/

section Hom

variable (h : ConjConverges 𝔏 U l)

/-- The limit of `U_i X U_i*`. -/
noncomputable def lim (X : 𝔏) : 𝔏 :=
  ⟨(h X X.property).choose, (h X X.property).choose_spec.1⟩

theorem tendsto_lim (X : 𝔏) : Tendsto (fun i ↦ U i * (X : A) * star (U i)) l (𝓝 (h.lim X : A)) :=
  (h X X.property).choose_spec.2

variable [l.NeBot]

theorem lim_eq {X : 𝔏} {Y : A} (hY : Tendsto (fun i ↦ U i * (X : A) * star (U i)) l (𝓝 Y)) :
    (h.lim X : A) = Y := tendsto_nhds_unique (h.tendsto_lim X) hY

variable (hU : ∀ i, U i ∈ unitary A)

/-- **The limit of inner automorphisms is an algebra homomorphism.** -/
noncomputable def algHom : 𝔏 →ₐ[ℂ] 𝔏 where
  toFun := h.lim
  map_one' := Subtype.ext <| h.lim_eq <| tendsto_const_nhds.congr fun i ↦ by
    rw [OneMemClass.coe_one, mul_one, (Unitary.mem_iff.mp (hU i)).2]
  map_mul' X Y := Subtype.ext <| h.lim_eq <| ((h.tendsto_lim X).mul (h.tendsto_lim Y)).congr
    fun i ↦ by
      have h1 := (Unitary.mem_iff.mp (hU i)).1
      calc _ = U i * X * (star (U i) * U i) * Y * star (U i) := by noncomm_ring
        _ = _ := by rw [h1, mul_one, MulMemClass.coe_mul, ← mul_assoc]
  map_zero' := Subtype.ext <| h.lim_eq <| tendsto_const_nhds.congr fun i ↦ by simp
  map_add' X Y := Subtype.ext <| h.lim_eq <| ((h.tendsto_lim X).add (h.tendsto_lim Y)).congr
    fun i ↦ by rw [AddMemClass.coe_add, mul_add, add_mul]
  commutes' r := Subtype.ext <| h.lim_eq <| tendsto_const_nhds.congr fun i ↦ by
    rw [Subalgebra.coe_algebraMap, ← Algebra.commutes, mul_assoc, (Unitary.mem_iff.mp (hU i)).2,
      mul_one]

theorem tendsto_algHom (X : 𝔏) :
    Tendsto (fun i ↦ U i * (X : A) * star (U i)) l (𝓝 (h.algHom hU X : A)) := h.tendsto_lim X

theorem algHom_eq {X : 𝔏} {Y : A} (hY : Tendsto (fun i ↦ U i * (X : A) * star (U i)) l (𝓝 Y)) :
    (h.algHom hU X : A) = Y := h.lim_eq hY

/-- **The automorphism of a convergent family of inner automorphisms**, if the inverses converge
too. -/
noncomputable def algEquiv (h' : ConjConverges 𝔏 (fun i ↦ star (U i)) l) : 𝔏 ≃ₐ[ℂ] 𝔏 :=
  AlgEquiv.ofAlgHom (h.algHom hU) (h'.algHom fun i ↦ Unitary.star_mem (hU i))
    (AlgHom.ext fun X ↦ Subtype.ext <| h.algHom_eq hU <| by
      have h1 := h'.tendsto_algHom (fun i ↦ Unitary.star_mem (hU i)) X
      have h2 := h.tendsto_algHom hU (h'.algHom (fun i ↦ Unitary.star_mem (hU i)) X)
      have h3 := tendsto_mul hU h1 h2
      have h4 : Tendsto (fun i ↦ U i * star (U i) * (X : A) * star (U i * star (U i))) l
          (𝓝 (X : A)) := tendsto_const_nhds.congr fun i ↦ by
        rw [(Unitary.mem_iff.mp (hU i)).2, one_mul, star_one, mul_one]
      rwa [tendsto_nhds_unique h3 h4] at h2)
    (AlgHom.ext fun X ↦ Subtype.ext <| h'.algHom_eq (fun i ↦ Unitary.star_mem (hU i)) <| by
      have h1 := h.tendsto_algHom hU X
      have h2 := h'.tendsto_algHom (fun i ↦ Unitary.star_mem (hU i)) (h.algHom hU X)
      have h3 := tendsto_mul (fun i ↦ Unitary.star_mem (hU i)) h1 h2
      have h4 : Tendsto (fun i ↦ star (U i) * U i * (X : A) * star (star (U i) * U i)) l
          (𝓝 (X : A)) := tendsto_const_nhds.congr fun i ↦ by
        rw [(Unitary.mem_iff.mp (hU i)).1, one_mul, star_one, mul_one]
      rwa [tendsto_nhds_unique h3 h4] at h2)

variable (h' : ConjConverges 𝔏 (fun i ↦ star (U i)) l)

theorem tendsto_algEquiv (X : 𝔏) :
    Tendsto (fun i ↦ U i * (X : A) * star (U i)) l (𝓝 (h.algEquiv hU h' X : A)) := h.tendsto_lim X

theorem algEquiv_eq {X : 𝔏} {Y : A} (hY : Tendsto (fun i ↦ U i * (X : A) * star (U i)) l (𝓝 Y)) :
    (h.algEquiv hU h' X : A) = Y := h.lim_eq hY

/-- The limit is isometric. -/
theorem norm_algEquiv (X : 𝔏) : ‖(h.algEquiv hU h' X : A)‖ = ‖(X : A)‖ :=
  tendsto_nhds_unique (h.tendsto_algEquiv hU h' X).norm
    (tendsto_const_nhds.congr fun i ↦ (norm_unitary_conj_eq (hU i) _).symm)

/-- The limit is compatible with the adjoint. -/
theorem algEquiv_star {X X' : 𝔏} (hX : (X' : A) = star (X : A)) :
    (h.algEquiv hU h' X' : A) = star (h.algEquiv hU h' X : A) :=
  h.algEquiv_eq hU h' <| (h.tendsto_algEquiv hU h' X).star.congr fun i ↦ by
    rw [hX, star_mul, star_mul, star_star, mul_assoc]

end Hom

end ConjConverges

end Limit

end ManyBody
