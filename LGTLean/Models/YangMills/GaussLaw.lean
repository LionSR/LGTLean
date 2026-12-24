/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.GaussGenerator
import LGTLean.Models.YangMills.Defs
import LGTLean.Realization.RepresentativeFunctionsExp
import LGTLean.Rep.Basic

/-!
# The Gauss law of Yang–Mills theory

For the lattice gauge theory of a matrix group (`LGTLean/Models/YangMills/Defs.lean`) the generator
of the gauge transformations at the vertex `v` in the direction `X` of the Lie algebra is the
lattice divergence of the electric field plus the charge of the matter,

`𝒢_v(X) = Σ_{e out of v} E^L_e(X) + Σ_{e into v} E^R_e(X) + Q_v(X)`

(`LGT.YangMills.gauss`).

* The generators represent the Lie algebra at every vertex: `[𝒢_v(X), 𝒢_v(Y)] = 𝒢_v([X, Y])`, and
  generators at different vertices commute (`LGT.YangMills.gauss_lie`,
  `LGT.YangMills.commute_gauss_gauss_of_ne`).
* They commute with the pure Yang–Mills Hamiltonian (`LGT.YangMills.commute_gauss_hamiltonian`), an
  algebraic statement.
* They generate the finite gauge transformations: if `D(γ(t)) = exp(itT)`, the gauge
  transformation `γ(t)` at the vertex `v` and the identity elsewhere is a flow with generator
  `i 𝒢_v(T)` (`LGT.YangMills.isFlowGenerator_gauge`). Consequently, for a group in which every
  element lies on a one-parameter group, such as `U(N)` and `SU(N)`, a state is invariant under
  all gauge transformations if and only if all generators annihilate it
  (`LGT.YangMills.mem_physical_iff_gauss`): **the Gauss law `𝒢_v(T) |ψ⟩ = 0`**.

Sources: Zohar and Burrello, arXiv:1409.3085v2, lines 367–375 (`gausscharge`); Zohar, Cirac and
Reznik, arXiv:1503.02312v2, `eq:Gaugegen` (whose left generators have the opposite sign).

## Main definitions

* `LGT.YangMills.gauss` — the Gauss-law generators, with arbitrary charges at the vertices.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

section Algebraic

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq V] [DecidableEq E] {D : G →* Matrix n n 𝕜} {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)] (Λ : Lattice V E)
  (matter : ∀ v, Matter D (Module.End 𝕜 (MM v))) [Fintype E]

/-- **The Gauss-law generator of the vertex `v` in the direction `X`**: the sum of the left electric
fields of the links leaving `v`, of the right electric fields of the links entering `v`, and of
the charge `Q v X`. Source: arXiv:1409.3085v2, `gausscharge` (lines 371–375). -/
def gauss (Q : ∀ v, lieAlgebra D →ₗ[𝕜] Module.End 𝕜 (MM v)) (v : V) :
    lieAlgebra D →ₗ[𝕜] Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) where
  toFun X :=
    (system Λ matter).gauss (fun _ ↦ leftGen D X) (fun _ ↦ rightGen D X) (fun v ↦ Q v X) v
  map_add' X Y := by
    simp only [GaugeSystem.gauss, leftGen_add, rightGen_add, map_add, Finset.sum_add_distrib]
    abel
  map_smul' c X := by
    simp only [GaugeSystem.gauss, leftGen_smul, rightGen_smul, map_smul, ← Finset.smul_sum,
      smul_add, RingHom.id_apply]

theorem gauss_apply (Q : ∀ v, lieAlgebra D →ₗ[𝕜] Module.End 𝕜 (MM v)) (v : V)
    (X : lieAlgebra D) :
    gauss Λ matter Q v X =
      (system Λ matter).gauss (fun _ ↦ leftGen D X) (fun _ ↦ rightGen D X) (fun v ↦ Q v X) v :=
  rfl

variable {Q : ∀ v, lieAlgebra D →ₗ[𝕜] Module.End 𝕜 (MM v)}

/-- **The Gauss-law generators of a vertex represent the Lie algebra**:
`[𝒢_v(X), 𝒢_v(Y)] = 𝒢_v([X, Y])`, when the charges do. -/
theorem gauss_lie (hQ : ∀ v X Y, Q v X * Q v Y - Q v Y * Q v X = Q v ⁅X, Y⁆) (v : V)
    (X Y : lieAlgebra D) :
    gauss Λ matter Q v X * gauss Λ matter Q v Y - gauss Λ matter Q v Y * gauss Λ matter Q v X =
      gauss Λ matter Q v ⁅X, Y⁆ := by
  have h := (system Λ matter).gauss_mul_gauss_sub (L := fun _ ↦ leftGen D X)
    (R := fun _ ↦ rightGen D X) (L' := fun _ ↦ leftGen D Y) (R' := fun _ ↦ rightGen D Y)
    (Q := fun v ↦ Q v X) (Q' := fun v ↦ Q v Y) (fun _ ↦ commute_leftGen_rightGen X Y)
    (fun _ ↦ (commute_leftGen_rightGen Y X).symm) v
  rw [gauss_apply, gauss_apply, gauss_apply, h]
  simp only [← leftGen_lie, ← rightGen_lie, hQ]

/-- **Gauss-law generators at different vertices commute.** -/
theorem commute_gauss_gauss_of_ne {v w : V} (h : v ≠ w) (X Y : lieAlgebra D) :
    Commute (gauss Λ matter Q v X) (gauss Λ matter Q w Y) := by
  rw [gauss_apply, gauss_apply]
  exact (system Λ matter).commute_gauss_gauss_of_ne (fun _ ↦ commute_leftGen_rightGen X Y)
    (fun _ ↦ (commute_leftGen_rightGen Y X).symm) h

/-- The Gauss-law generators commute with every Wilson loop. -/
theorem commute_gauss_wilsonLoop (v : V) (X : lieAlgebra D) {x : V} (p : Λ.Path x x) :
    Commute (gauss Λ matter Q v X) ((system Λ matter).wilsonLoop p) := by
  rw [gauss_apply]
  exact GaugeSystem.commute_gauss_wilsonLoop (fun _ ↦ isGenerator_gaugeLink X) v p

/-- **The Gauss-law generators commute with the pure Yang–Mills Hamiltonian.**
Source: arXiv:1409.3085v2, lines 367–375, 397 and 407. -/
theorem commute_gauss_hamiltonian [CharZero 𝕜] [Fintype V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra D} {P : Type*} [Fintype P] (hT : IsColourBasis T)
    (g2 : 𝕜) (plaq : P → Σ x : V, Λ.Path x x) (v : V) (X : lieAlgebra D) :
    Commute (gauss Λ (noMatter V D) 0 v X) (hamiltonian Λ hT g2 plaq) := by
  rw [gauss_apply]
  exact (couplings Λ hT g2 plaq).commute_gauss_hamiltonian (fun _ ↦ isGenerator_gaugeLink X)
    (fun _ ↦ Matter.isGenerator_trivial D _ X.val)
    (fun _ ↦ (commute_casimir_leftGen hT X).symm.smul_right _)
    (fun _ ↦ (commute_casimir_rightGen T X).symm.smul_right _) (fun _ ↦ Commute.zero_left _) v

end Algebraic

/-! ### Generators and finite gauge transformations -/

section Exponential

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [DecidableEq V] [DecidableEq E] {D : G →* Matrix n n ℂ} {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] (Λ : Lattice V E)
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) [Fintype V] [Fintype E]
  {Q : ∀ v, lieAlgebra D →ₗ[ℂ] Module.End ℂ (MM v)} {T : Matrix n n ℂ} {γ : ℝ → G}

omit [Fintype V] [Fintype E] in
/-- The translations of one link in a gauge transformation at the vertex `v` are generated by the
left field if the link leaves `v` plus the right field if it enters `v`. -/
theorem isFlowGenerator_linkAct (h : IsOneParameter D T γ) (hT : T ∈ lieAlgebra D) (v : V) (e : E) :
    IsFlowGenerator (fun t ↦ ((system Λ matter).linkAct e (Pi.mulSingle v (γ t)) :
        Module.End ℂ (Space D)))
      (Complex.I • ((if Λ.src e = v then leftGen D ⟨T, hT⟩ else 0) +
        if Λ.dst e = v then rightGen D ⟨T, hT⟩ else 0)) := by
  have hL : IsFlowGenerator (fun t ↦ leftHom D ((Pi.mulSingle v (γ t) : V → G) (Λ.src e)))
      (Complex.I • if Λ.src e = v then leftGen D ⟨T, hT⟩ else 0) := by
    split_ifs with hs
    · simpa only [hs, Pi.mulSingle_eq_same] using h.isFlowGenerator_leftHom hT
    · simpa only [Pi.mulSingle_eq_of_ne hs, map_one, smul_zero] using IsFlowGenerator.one
  have hR : IsFlowGenerator (fun t ↦ rightHom D ((Pi.mulSingle v (γ t) : V → G) (Λ.dst e)))
      (Complex.I • if Λ.dst e = v then rightGen D ⟨T, hT⟩ else 0) := by
    split_ifs with hs
    · simpa only [hs, Pi.mulSingle_eq_same] using h.isFlowGenerator_rightHom hT
    · simpa only [Pi.mulSingle_eq_of_ne hs, map_one, smul_zero] using IsFlowGenerator.one
  rw [smul_add]
  refine hL.mul hR fun t ↦ ?_
  split_ifs
  · exact (commute_leftGen_rightHom _ _).smul_left _
  · rw [smul_zero]
    exact Commute.zero_left _

/-- **The Gauss-law generator generates the gauge transformations at its vertex**: if
`D(γ(t)) = exp(itT)` and the charge `Q_v(T)` generates the matter transformations, then
`d/dt Θ_{v,γ(t)} ψ = Θ_{v,γ(t)} (i 𝒢_v(T) ψ)`.
Source: arXiv:1409.3085v2, line 112 and lines 371–375. -/
theorem isFlowGenerator_gauge (h : IsOneParameter D T γ) (hT : T ∈ lieAlgebra D)
    (hQ : ∀ v, IsFlowGenerator (fun t ↦ ((matter v).charge (γ t) : Module.End ℂ (MM v)))
      (Complex.I • Q v ⟨T, hT⟩)) (v : V) :
    IsFlowGenerator
      (fun t ↦ ((system Λ matter).gauge (Pi.mulSingle v (γ t)) : Module.End ℂ _))
      (Complex.I • gauss Λ matter Q v ⟨T, hT⟩) := by
  have hcomm : ∀ (g : V → G), ((system Λ matter).gauge g : Module.End ℂ _) =
      Finset.univ.noncommProd (fun e ↦ (system Λ matter).linkEmb e ((system Λ matter).linkAct e g))
          (fun _ _ _ _ h ↦ (system Λ matter).link_commute h _ _) *
        Finset.univ.noncommProd
          (fun w ↦ (system Λ matter).matterEmb w ((matter w).charge (g w)))
          (fun _ _ _ _ h ↦ (system Λ matter).matter_commute h _ _) := fun g ↦ by
    rw [GaugeSystem.coe_gauge]
    congr 1
  have hL := IsFlowGenerator.noncommProd Finset.univ
    (A := fun e t ↦ (system Λ matter).linkEmb e
      ((system Λ matter).linkAct e (Pi.mulSingle v (γ t))))
    (a := fun e ↦ (system Λ matter).linkEmb e
      (Complex.I • ((if Λ.src e = v then leftGen D ⟨T, hT⟩ else 0) +
        if Λ.dst e = v then rightGen D ⟨T, hT⟩ else 0)))
    (fun e ↦ ((isFlowGenerator_linkAct Λ matter h hT v e).siteEnd
      (M := fun _ : E ↦ Space D)).lTensor)
    (fun _ _ _ _ _ h ↦ (system Λ matter).link_commute h _ _)
    (fun _ _ h _ ↦ (system Λ matter).link_commute h _ _)
  have hM := IsFlowGenerator.noncommProd Finset.univ
    (A := fun w t ↦ (system Λ matter).matterEmb w
      ((matter w).charge ((Pi.mulSingle v (γ t) : V → G) w)))
    (a := fun w ↦ (system Λ matter).matterEmb w (if w = v then Complex.I • Q w ⟨T, hT⟩ else 0))
    (fun w ↦ by
      have hw : IsFlowGenerator
          (fun t ↦ ((matter w).charge ((Pi.mulSingle v (γ t) : V → G) w) : Module.End ℂ (MM w)))
          (if w = v then Complex.I • Q w ⟨T, hT⟩ else 0) := by
        split_ifs with hs
        · simpa only [hs, Pi.mulSingle_eq_same] using hQ w
        · simpa only [Pi.mulSingle_eq_of_ne hs, map_one, Units.val_one] using IsFlowGenerator.one
      exact hw.siteEnd.rTensor)
    (fun _ _ _ _ _ h ↦ (system Λ matter).matter_commute h _ _)
    (fun _ _ h _ ↦ (system Λ matter).matter_commute h _ _)
  have key := hL.mul hM fun t ↦ Finset.noncommProd_commute _ _ _ _ fun w _ ↦
    Commute.sum_left _ _ _ fun e _ ↦ (system Λ matter).link_matter_commute e w _ _
  have hgen : Complex.I • gauss Λ matter Q v ⟨T, hT⟩ =
      ∑ e, (system Λ matter).linkEmb e
        (Complex.I • ((if Λ.src e = v then leftGen D ⟨T, hT⟩ else 0) +
          if Λ.dst e = v then rightGen D ⟨T, hT⟩ else 0)) +
        ∑ w, (system Λ matter).matterEmb w
          (if w = v then Complex.I • Q w ⟨T, hT⟩ else 0) := by
    have h1 : ∀ (e : E) (p : Prop) [Decidable p] (K : Module.End ℂ (Space D)),
        (system Λ matter).linkEmb e (if p then K else 0) =
          if p then (system Λ matter).linkEmb e K else 0 := fun e p _ K ↦ by
      split_ifs <;> simp
    have h2 : ∀ w, (system Λ matter).matterEmb w (if w = v then Complex.I • Q w ⟨T, hT⟩ else 0) =
        if w = v then Complex.I • (system Λ matter).matterEmb w (Q w ⟨T, hT⟩) else 0 := fun w ↦ by
      split_ifs <;> simp
    simp only [gauss_apply, GaugeSystem.gauss, map_add, map_smul, h1, h2, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_filter,
      smul_add]
  rw [hgen]
  simp only [hcomm]
  exact key

/-- **A gauge-invariant state satisfies the Gauss law** for the generator of every one-parameter
group that also generates the transformations of the matter. -/
theorem gauss_eq_zero_of_mem_physical (h : IsOneParameter D T γ) (hT : T ∈ lieAlgebra D)
    (hQ : ∀ v, IsFlowGenerator (fun t ↦ ((matter v).charge (γ t) : Module.End ℂ (MM v)))
      (Complex.I • Q v ⟨T, hT⟩)) {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ψ ∈ (system Λ matter).physical) (v : V) : gauss Λ matter Q v ⟨T, hT⟩ ψ = 0 := by
  have hone : ((system Λ matter).gauge (Pi.mulSingle v (γ 0))).val = 1 := by
    rw [h.map_zero, Pi.mulSingle_one, map_one, Units.val_one]
  simpa [Complex.I_ne_zero] using
    ((isFlowGenerator_gauge Λ matter h hT hQ v).forall_apply_eq_iff hone ψ).1 fun _ ↦
      ((system Λ matter).mem_physical_iff ψ).1 hψ _

/-- **The Gauss law**: if every element of the group lies on a one-parameter group, a state is
invariant under all gauge transformations if and only if it is annihilated by the Gauss-law
generators `𝒢_v(T)` of all vertices and of all Hermitian generators `T` of one-parameter
groups. Source: arXiv:1409.3085v2, lines 367–375. -/
theorem mem_physical_iff_gauss (hD : IsExponential D)
    (hQ : ∀ (T : Matrix n n ℂ) (γ : ℝ → G) (hT : T ∈ lieAlgebra D), T.IsHermitian →
      IsOneParameter D T γ → ∀ v,
        IsFlowGenerator (fun t ↦ ((matter v).charge (γ t) : Module.End ℂ (MM v)))
          (Complex.I • Q v ⟨T, hT⟩))
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ψ ∈ (system Λ matter).physical ↔
      ∀ v (T : lieAlgebra D), T.val.IsHermitian → (∃ γ, IsOneParameter D T.val γ) →
        gauss Λ matter Q v T ψ = 0 := by
  have hflow : ∀ (T : lieAlgebra D) (γ : ℝ → G), T.val.IsHermitian → IsOneParameter D T.val γ → ∀ v,
      (∀ t, ((system Λ matter).gauge (Pi.mulSingle v (γ t)) : Module.End ℂ _) ψ = ψ) ↔
        gauss Λ matter Q v T ψ = 0 := fun T γ hT h v ↦ by
    have hone : ((system Λ matter).gauge (Pi.mulSingle v (γ 0))).val = 1 := by
      rw [h.map_zero, Pi.mulSingle_one, map_one, Units.val_one]
    rw [(isFlowGenerator_gauge Λ matter h T.property
      (hQ T.val γ T.property hT h) v).forall_apply_eq_iff hone]
    simp [Complex.I_ne_zero]
  rw [GaugeSystem.mem_physical_iff]
  constructor
  · rintro hψ v T hT ⟨γ, h⟩
    exact gauss_eq_zero_of_mem_physical Λ matter h T.property (hQ T.val γ T.property hT h)
      ((system Λ matter).mem_physical_iff ψ |>.2 hψ) v
  · intro hψ g
    have hsingle : ∀ v (a : G),
        ((system Λ matter).gauge (Pi.mulSingle v a) : Module.End ℂ _) ψ = ψ := fun v a ↦ by
      obtain ⟨T, γ, hT, h, rfl⟩ := hD a
      exact (hflow ⟨T, h.mem_lieAlgebra⟩ γ hT h v).2 (hψ v _ hT ⟨γ, h⟩) 1
    let N : Subgroup (V → G) :=
      { carrier := {g | ((system Λ matter).gauge g : Module.End ℂ _) ψ = ψ}
        one_mem' := by simp
        mul_mem' := fun {g g'} hg hg' ↦ by
          simp only [Set.mem_ofPred_eq] at hg hg' ⊢
          rw [map_mul, Units.val_mul, mul_apply_eq_comp, hg', hg]
        inv_mem' := fun {g} hg ↦ by
          simp only [Set.mem_ofPred_eq] at hg ⊢
          conv_lhs => rw [← hg]
          rw [← mul_apply_eq_comp, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]
          rfl }
    exact Subgroup.pi_mem_of_mulSingle_mem (H := N) g fun v ↦ hsingle v (g v)

end Exponential

end YangMills

end LGT

end
