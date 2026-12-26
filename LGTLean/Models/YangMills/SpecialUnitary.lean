/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.Fermions
import LGTLean.Realization.UnitaryLink

/-!
# `SU(N)` and `U(N)` lattice gauge theory

The Yang–Mills Hamiltonian of `LGTLean/Models/YangMills/Defs.lean` for the defining representations
of `SU(N)` and `U(N)`, where all its ingredients exist and are explicit
(`LGTLean/Realization/UnitaryLink.lean`): normalized Hermitian generators `T_a`, the values of the
quadratic Casimir, and one-parameter groups through every element.

* **Strong coupling** (`LGT.YangMills.electric_wilsonLine_vacuum_specialUnitary`): a flux string
  along a path of `R` distinct links costs the electric energy `(g²/2) (N² - 1)/(2N) R`.
* **The Gauss law** (`LGT.YangMills.mem_physical_iff_gauss_specialUnitary`): a state of the pure
  theory, or of the theory with fermions, is gauge invariant if and only if
  `𝒢_v(T_a) |ψ⟩ = 0` for all vertices `v` and all generators `T_a`.

The matrices `n × n` are indexed by an arbitrary finite type `n` with `N` elements.

Sources: Zohar and Burrello, arXiv:1409.3085v2, lines 367–375; Zohar, Cirac and Reznik,
arXiv:1503.02312v2, lines 645–660 and 1095–1157.

## Main results

* `LGT.YangMills.electric_wilsonLine_vacuum_specialUnitary`,
  `LGT.YangMills.electric_wilsonLine_vacuum_unitary` — the energy of a flux string.
* `LGT.YangMills.mem_physical_iff_forall_generators` — the Gauss law for a basis of generators.
* `LGT.YangMills.mem_physical_iff_gauss_specialUnitary`,
  `LGT.YangMills.mem_physical_iff_gauss_unitary` and, with fermions,
  `LGT.YangMills.mem_physical_fermions_iff_gauss_specialUnitary`,
  `LGT.YangMills.mem_physical_fermions_iff_gauss_unitary`.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [DecidableEq E] (Λ : Lattice V E) [Fintype E] {ι : Type*} [DecidableEq ι]

/-! ### Strong coupling -/

section Strings

variable [Fintype ι] [DecidableEq V] {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)]

/-- **The energy of a flux string of `SU(N)` at strong coupling**: a string along a path `p` that
follows no link twice has the electric energy `(g²/2) (N² - 1)/(2N) |p|`.
Source: arXiv:1503.02312v2, lines 1106–1157. -/
theorem electric_wilsonLine_vacuum_specialUnitary [Nonempty n]
    (matter : ∀ v, Matter (specialUnitaryHom n) (Module.End ℂ (MM v)))
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T) (g2 : ℂ) {x y : V}
    (p : Λ.Path x y) (hp : p.links.card = p.length) (i j : n) (φ : ∀ v, MM v) :
    (system Λ matter).electric (fun _ ↦ (g2 / 2) • casimir T)
        ((system Λ matter).wilsonLine p i j (vacuum E _ φ)) =
      (g2 / 2 * (((Fintype.card n : ℂ) ^ 2 - 1) / (2 * Fintype.card n)) * p.length) •
        (system Λ matter).wilsonLine p i j (vacuum E _ φ) :=
  electric_wilsonLine_vacuum Λ matter hT.sum_mul_self_specialUnitary g2 p hp i j φ

/-- **The energy of a flux string of `U(N)` at strong coupling**: `(g²/2) (N/2)` for each link. -/
theorem electric_wilsonLine_vacuum_unitary
    (matter : ∀ v, Matter (unitaryHom n) (Module.End ℂ (MM v)))
    {T : ι → lieAlgebra (unitaryHom n)} (hT : IsColourBasis T) (g2 : ℂ) {x y : V}
    (p : Λ.Path x y) (hp : p.links.card = p.length) (i j : n) (φ : ∀ v, MM v) :
    (system Λ matter).electric (fun _ ↦ (g2 / 2) • casimir T)
        ((system Λ matter).wilsonLine p i j (vacuum E _ φ)) =
      (g2 / 2 * (Fintype.card n / 2) * p.length) •
        (system Λ matter).wilsonLine p i j (vacuum E _ φ) :=
  electric_wilsonLine_vacuum Λ matter hT.sum_mul_self_unitary g2 p hp i j φ

end Strings

/-! ### The Gauss law -/

section GaussLaw

variable {D : G →* Matrix n n ℂ} [Fintype V]

/-- **The Gauss law for a basis of generators**: if every element of the group lies on a
one-parameter group and every Hermitian element of the Lie algebra, a space closed under the
adjoint, generates one, then a state is gauge invariant if and only if the Gauss-law generators
of a spanning family `T_a` annihilate it at every vertex. -/
theorem mem_physical_iff_forall_generators [DecidableEq V] {MM : V → Type*}
    [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    {Q : ∀ v, lieAlgebra D →ₗ[ℂ] Module.End ℂ (MM v)} (hD : IsExponential D)
    (hherm : ∀ X ∈ lieAlgebra D, X.IsHermitian → ∃ γ, IsOneParameter D X γ)
    (hstar : ∀ X ∈ lieAlgebra D, Xᴴ ∈ lieAlgebra D)
    (hQ : ∀ (T : Matrix n n ℂ) (γ : ℝ → G) (hT : T ∈ lieAlgebra D), T.IsHermitian →
      IsOneParameter D T γ → ∀ v,
        IsFlowGenerator (fun t ↦ ((matter v).charge (γ t) : Module.End ℂ (MM v)))
          (Complex.I • Q v ⟨T, hT⟩))
    {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ψ ∈ (system Λ matter).physical ↔ ∀ v a, gauss Λ matter Q v (T a) ψ = 0 := by
  rw [mem_physical_iff_gauss Λ matter hD hQ]
  constructor
  · intro h v a
    let W : Submodule ℂ (lieAlgebra D) :=
      LinearMap.ker ((LinearMap.applyₗ ψ).comp (gauss Λ matter Q v))
    have hW : ∀ X (hX : X ∈ lieAlgebra D), X.IsHermitian → (⟨X, hX⟩ : lieAlgebra D) ∈ W :=
      fun X hX hXh ↦ h v ⟨X, hX⟩ hXh (hherm X hX hXh)
    have h1 : (T a).val ∈ W.map (lieAlgebra D).toSubmodule.subtype := mem_of_hermitian_parts
      ⟨_, hW _ (add_mem (T a).property (hstar _ (T a).property)) (isHermitian_add_conjTranspose _),
      rfl⟩
      ⟨_, hW _ ((lieAlgebra D).smul_mem _ (sub_mem (T a).property (hstar _ (T a).property)))
        (isHermitian_I_smul_sub_conjTranspose _), rfl⟩
    obtain ⟨Y, hY, hYT⟩ := h1
    have h2 : Y = T a := Subtype.ext hYT
    exact h2 ▸ hY
  · intro h v X _ _
    let W : Submodule ℂ (lieAlgebra D) :=
      LinearMap.ker ((LinearMap.applyₗ ψ).comp (gauss Λ matter Q v))
    have h1 : Submodule.span ℂ (Set.range T) ≤ W := Submodule.span_le.2 (by
      rintro _ ⟨a, rfl⟩
      exact h v a)
    rw [hT.span_eq] at h1
    exact h1 (Submodule.mem_top (x := X))

omit [Fintype V] in
theorem isFlowGenerator_noMatter (T : Matrix n n ℂ) (γ : ℝ → G) (hT : T ∈ lieAlgebra D) (v : V) :
    IsFlowGenerator (fun t ↦ ((noMatter V D v).charge (γ t) : Module.End ℂ ℂ))
      (Complex.I • (0 : V → lieAlgebra D →ₗ[ℂ] Module.End ℂ ℂ) v ⟨T, hT⟩) := by
  simpa [noMatter, Matter.trivial] using IsFlowGenerator.one (M := ℂ)

/-- **The Gauss law without matter**: a gauge-invariant state of the pure theory is annihilated by
the Gauss-law generators of every one-parameter group. -/
theorem gauss_noMatter_eq_zero_of_mem_physical [DecidableEq V] {X : lieAlgebra D}
    (hX : ∃ γ, IsOneParameter D X.val γ) {ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ψ ∈ (system Λ (noMatter V D)).physical) (v : V) :
    gauss Λ (noMatter V D) 0 v X ψ = 0 := by
  obtain ⟨γ, h⟩ := hX
  exact gauss_eq_zero_of_mem_physical Λ _ h X.property
    (isFlowGenerator_noMatter X.val γ X.property) hψ v

theorem conjTranspose_mem_lieAlgebra_specialUnitary (X : Matrix n n ℂ)
    (hX : X ∈ lieAlgebra (specialUnitaryHom n)) : Xᴴ ∈ lieAlgebra (specialUnitaryHom n) := by
  rw [mem_lieAlgebra_specialUnitary] at hX ⊢
  rw [trace_conjTranspose, hX, star_zero]

/-- **The Gauss law of the pure `SU(N)` theory**: a state is invariant under all gauge
transformations if and only if the divergence of the electric field vanishes at every vertex,
`(Σ_{e out of v} L_a(e) + Σ_{e into v} R_a(e)) |ψ⟩ = 0` for all generators `T_a`.
Source: arXiv:1409.3085v2, lines 367–375. -/
theorem mem_physical_iff_gauss_specialUnitary [DecidableEq V]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom n))) :
    ψ ∈ (system Λ (noMatter V (specialUnitaryHom n))).physical ↔
      ∀ v a, gauss Λ (noMatter V (specialUnitaryHom n)) 0 v (T a) ψ = 0 :=
  mem_physical_iff_forall_generators Λ _ isExponential_specialUnitary
    (fun X hX h ↦ exists_isOneParameter_specialUnitary h ((mem_lieAlgebra_specialUnitary X).1 hX))
    conjTranspose_mem_lieAlgebra_specialUnitary
    (fun T γ hT _ _ v ↦ isFlowGenerator_noMatter T γ hT v) hT ψ

/-- **The Gauss law of the pure `U(N)` theory.** -/
theorem mem_physical_iff_gauss_unitary [DecidableEq V] {T : ι → lieAlgebra (unitaryHom n)}
    (hT : IsColourBasis T) (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space (unitaryHom n))) :
    ψ ∈ (system Λ (noMatter V (unitaryHom n))).physical ↔
      ∀ v a, gauss Λ (noMatter V (unitaryHom n)) 0 v (T a) ψ = 0 :=
  mem_physical_iff_forall_generators Λ _ isExponential_unitary
    (fun _ _ h ↦ exists_isOneParameter_unitary h) (fun _ _ ↦ mem_lieAlgebra_unitary _)
    (fun T γ hT _ _ v ↦ isFlowGenerator_noMatter T γ hT v) hT ψ

variable [LinearOrder V]

omit [Fintype V] [LinearOrder V] in
theorem isFlowGenerator_colourCharge {T : Matrix n n ℂ} {γ : ℝ → G} (hT : T ∈ lieAlgebra D)
    (h : IsOneParameter D T γ) (v : V) :
    IsFlowGenerator
      (fun t ↦ ((fermions V D v).charge (γ t) : Module.End ℂ (FermionFock.Fock n)))
      (Complex.I • colourCharge V D v ⟨T, hT⟩) :=
  FermionFock.isFlowGenerator_charge h

/-- **The Gauss law of `SU(N)` with fermions** in the defining representation: a state is gauge
invariant if and only if the divergence of the electric field plus the colour charge
`ψ†T_aψ` annihilates it at every vertex. Source: arXiv:1409.3085v2, lines 367–375. -/
theorem mem_physical_fermions_iff_gauss_specialUnitary
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (ψ : (⨂[ℂ] _ : V, FermionFock.Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom n))) :
    ψ ∈ (system Λ (fermions V (specialUnitaryHom n))).physical ↔
      ∀ v a, gauss Λ (fermions V (specialUnitaryHom n)) (colourCharge V _) v (T a) ψ = 0 :=
  mem_physical_iff_forall_generators Λ (fermions V _) (Q := colourCharge V _)
    isExponential_specialUnitary
    (fun X hX h ↦ exists_isOneParameter_specialUnitary h ((mem_lieAlgebra_specialUnitary X).1 hX))
    conjTranspose_mem_lieAlgebra_specialUnitary
    (fun _ _ hT _ h v ↦ isFlowGenerator_colourCharge hT h v) hT ψ

/-- **The Gauss law of `U(N)` with fermions** in the defining representation. -/
theorem mem_physical_fermions_iff_gauss_unitary {T : ι → lieAlgebra (unitaryHom n)}
    (hT : IsColourBasis T)
    (ψ : (⨂[ℂ] _ : V, FermionFock.Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space (unitaryHom n))) :
    ψ ∈ (system Λ (fermions V (unitaryHom n))).physical ↔
      ∀ v a, gauss Λ (fermions V (unitaryHom n)) (colourCharge V _) v (T a) ψ = 0 :=
  mem_physical_iff_forall_generators Λ (fermions V _) (Q := colourCharge V _)
    isExponential_unitary
    (fun _ _ h ↦ exists_isOneParameter_unitary h) (fun _ _ ↦ mem_lieAlgebra_unitary _)
    (fun _ _ hT _ h v ↦ isFlowGenerator_colourCharge hT h v) hT ψ

end GaussLaw

end YangMills

end LGT

end
