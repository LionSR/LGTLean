/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTruncation
import LGTLean.Models.YangMills.CutoffHamiltonian
import LGTLean.Reduction.ProductVacuum.Subsystem

/-!
# Wilson loops of a lattice and of a part of it

Let the links of a finite lattice `F` be links of a finite lattice `E`, by an injective map `σ`, and
let two paths `q` in `F` and `p` in `E` have corresponding steps,
`p.steps = q.steps.map (σ × id)`. The vertices need not correspond: an open box and a torus are
compared by the links of their plaquettes only.

The isometry `J : L²(G)^{⊗F} → L²(G)^{⊗E}` that puts the links outside `F` in a fixed state `b o`
intertwines the Wilson lines, `W(p) J = J W(q)` (`LGT.YangMills.linkLine_spread`). Hence the matrix
elements of the Wilson loops in the basis of the links agree
(`LGT.YangMills.cutoffLoop_submatrix`), and so do the terms of the magnetic energy
(`LGT.YangMills.cutoffInteraction_submatrix`).
-/

open ManyBody
open scoped TensorProduct Matrix

noncomputable section

namespace LGT

/-! ### The Wilson line as a product over the steps -/

section Steps

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {L : Type*} [AddCommGroup L] [Module ℂ L]
  (link : GaugeLink D (Module.End ℂ L))

/-- The matrix of operators of a step. -/
def stepLine (t : E × Bool) : Matrix n n (Module.End ℂ (⨂[ℂ] _ : E, L)) :=
  (siteEnd t.1).mapMatrix (if t.2 then link.Urev else link.U)

theorem linkLine_eq_prod_steps : ∀ {x y : V} (p : Λ.Path x y),
    linkLine (fun _ ↦ link) p = (p.steps.map (stepLine link)).prod
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by
    rw [linkLine, linkLine_eq_prod_steps p, Lattice.Path.steps_forward, List.map_cons,
      List.prod_cons]
    rfl
  | _, _, .backward e p => by
    rw [linkLine, linkLine_eq_prod_steps p, Lattice.Path.steps_backward, List.map_cons,
      List.prod_cons]
    rfl

end Steps

namespace YangMills

open ProductVacuum RepFunctions

section Spread

variable {E F : Type*} [Finite E] [Finite F] (σ : F ↪ E) {L κ : Type*} [AddCommGroup L]
  [Module ℂ L] (b : Module.Basis κ ℂ L) (o : κ)

/-- The states of the links of `F`, with the other links of `E` in the state `b o`. -/
def spread : (⨂[ℂ] _ : F, L) →ₗ[ℂ] ⨂[ℂ] _ : E, L :=
  (Basis.piTensorProduct fun _ : F ↦ b).constr ℂ fun y ↦
    Basis.piTensorProduct (fun _ : E ↦ b) (extend (X := fun _ ↦ κ) (fun _ ↦ o) σ y)

theorem spread_basis (y : F → κ) : spread σ b o (Basis.piTensorProduct (fun _ : F ↦ b) y) =
    Basis.piTensorProduct (fun _ : E ↦ b) (extend (X := fun _ ↦ κ) (fun _ ↦ o) σ y) :=
  Module.Basis.constr_basis _ _ _ _

theorem repr_spread (w : ⨂[ℂ] _ : F, L) (z : F → κ) :
    (Basis.piTensorProduct fun _ : E ↦ b).repr (spread σ b o w)
        (extend (X := fun _ ↦ κ) (fun _ ↦ o) σ z) =
      (Basis.piTensorProduct fun _ : F ↦ b).repr w z := by
  have h : Finsupp.lapply (extend (X := fun _ ↦ κ) (fun _ ↦ o) σ z) ∘ₗ
      (Basis.piTensorProduct fun _ : E ↦ b).repr.toLinearMap ∘ₗ spread σ b o =
      Finsupp.lapply z ∘ₗ (Basis.piTensorProduct fun _ : F ↦ b).repr.toLinearMap := by
    classical
    refine (Basis.piTensorProduct fun _ : F ↦ b).ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, spread_basis, LinearEquiv.coe_toLinearMap,
      Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply]
    exact if_congr (extend_injective (X := fun _ ↦ κ) (fun _ ↦ o) σ).eq_iff rfl rfl
  exact LinearMap.congr_fun h w

variable [DecidableEq E] [DecidableEq F]

omit [Finite E] [Finite F] in
theorem extend_update (y : F → κ) (f : F) (m : κ) :
    extend (X := fun _ ↦ κ) (fun _ ↦ o) σ (Function.update y f m) =
      Function.update (extend (X := fun _ ↦ κ) (fun _ ↦ o) σ y) (σ f) m := by
  funext e
  by_cases he : ∃ f', σ f' = e
  · obtain ⟨f', rfl⟩ := he
    rw [extend_apply]
    by_cases hf : f' = f
    · subst hf; simp
    · rw [Function.update_of_ne hf, Function.update_of_ne (σ.injective.ne hf), extend_apply]
  · have he' : ∀ f', σ f' ≠ e := by simpa using he
    rw [extend_of_notMem _ _ _ he', Function.update_of_ne (he' f).symm,
      extend_of_notMem _ _ _ he']

/-- An operator of a link of `F` acts on the corresponding link of `E`. -/
theorem siteEnd_spread (f : F) (A : Module.End ℂ L) (w : ⨂[ℂ] _ : F, L) :
    siteEnd (σ f) A (spread σ b o w) = spread σ b o (siteEnd f A w) := by
  have h : siteEnd (M := fun _ : E ↦ L) (σ f) A ∘ₗ spread σ b o =
      spread σ b o ∘ₗ siteEnd (M := fun _ : F ↦ L) f A := by
    refine (Basis.piTensorProduct fun _ : F ↦ b).ext fun y ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, spread_basis, Basis.piTensorProduct_apply,
      Basis.piTensorProduct_apply, GaugeSystem.siteEnd_tprod_basis,
      GaugeSystem.siteEnd_tprod_basis, extend_apply,
      map_finsuppSum]
    refine Finsupp.sum_congr fun m _ ↦ ?_
    rw [map_smul, ← extend_update, ← Basis.piTensorProduct_apply, ← Basis.piTensorProduct_apply,
      spread_basis]
  exact LinearMap.congr_fun h w

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V V' : Type*} {Λ : Lattice V E} {Λ' : Lattice V' F} (link : GaugeLink D (Module.End ℂ L))

/-- **The Wilson lines of corresponding paths are intertwined.** -/
theorem linkLine_spread {x y : V} {x' y' : V'} (p : Λ.Path x y) (q : Λ'.Path x' y')
    (h : p.steps = q.steps.map (Prod.map σ id)) (i j : n) (w : ⨂[ℂ] _ : F, L) :
    linkLine (fun _ ↦ link) p i j (spread σ b o w) =
      spread σ b o (linkLine (fun _ ↦ link) q i j w) := by
  rw [linkLine_eq_prod_steps, linkLine_eq_prod_steps, h, List.map_map]
  generalize q.steps = l
  induction l generalizing i j w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> simp
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, LinearMap.sum_apply, map_sum,
      mul_apply_eq_comp]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ih]
    exact siteEnd_spread σ b o t.1 _ _

end Spread

section Loop

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V V' E F : Type*} [DecidableEq E] [Fintype E] [DecidableEq F] [Fintype F] (Λ : Lattice V E)
  (Λ' : Lattice V' F) (σ : F ↪ E) {κ : Type*} [DecidableEq κ]
  (b : Module.Basis κ ℂ (Space D)) (s : Finset κ) (o : s)

theorem cutoffLine_apply {x y : V} (p : Λ.Path x y) (i j : n) (z y : Config fun _ : E ↦ s) :
    cutoffLine Λ b s p i j z y = (Basis.piTensorProduct fun _ : E ↦ b).repr
      (linkLine (fun _ ↦ gaugeLink D) p i j
        (Basis.piTensorProduct (fun _ : E ↦ b) fun e ↦ (y e : κ))) fun e ↦ (z e : κ) := by
  have h := congrFun (cutoffLine_mulVec Λ b s p i j (Pi.single y 1)) z
  rw [Matrix.mulVec_single_one, configCoord_apply, configEmb_single] at h
  rw [Basis.piTensorProduct_apply]
  exact h

omit [DecidableEq E] [Fintype E] [DecidableEq F] [Fintype F] [DecidableEq κ] in
theorem coe_extend (y : Config fun _ : F ↦ s) (e : E) :
    ((extend (X := fun _ ↦ s) (fun _ ↦ o) σ y e : s) : κ) =
      extend (X := fun _ ↦ κ) (fun _ ↦ (o : κ)) σ (fun f ↦ (y f : κ)) e := by
  by_cases he : ∃ f, σ f = e
  · obtain ⟨f, rfl⟩ := he
    rw [extend_apply, extend_apply]
  · have he' : ∀ f, σ f ≠ e := by simpa using he
    rw [extend_of_notMem _ _ _ he', extend_of_notMem _ _ _ he']

/-- **The matrix elements of the Wilson loops agree**, if the links outside `F` are in the state
`b o`. -/
theorem cutoffLoop_submatrix {x : V} {x' : V'} (p : Λ.Path x x) (q : Λ'.Path x' x')
    (h : p.steps = q.steps.map (Prod.map σ id)) :
    (cutoffLoop Λ b s p).submatrix (extend (X := fun _ ↦ s) (fun _ ↦ o) σ)
      (extend (X := fun _ ↦ s) (fun _ ↦ o) σ) = cutoffLoop Λ' b s q := by
  ext z y
  rw [Matrix.submatrix_apply, cutoffLoop, cutoffLoop, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cutoffLine_apply, cutoffLine_apply]
  simp only [coe_extend]
  rw [← spread_basis, linkLine_spread σ b o _ p q h, repr_spread]

variable {P P' : Type*} [Fintype P] [Fintype P'] [Finite V] [Finite V']

omit [Fintype P] [Fintype P'] in
/-- **The terms of the magnetic energy agree** for corresponding plaquettes. -/
theorem cutoffInteraction_submatrix (plaq : P → Σ x : V, Λ.Path x x)
    (plaq' : P' → Σ x : V', Λ'.Path x x) (β : P → ℂ) (β' : P' → ℂ) {p : P} {q : P'}
    (h : (plaq p).2.steps = (plaq' q).2.steps.map (Prod.map σ id)) (hβ : β p = β' q) :
    (cutoffInteraction Λ' b s plaq' β').term q =
      ((cutoffInteraction Λ b s plaq β).term p).submatrix
        (extend (X := fun _ ↦ s) (fun _ ↦ o) σ) (extend (X := fun _ ↦ s) (fun _ ↦ o) σ) := by
  have h' : (plaq p).2.reverse.steps = (plaq' q).2.reverse.steps.map (Prod.map σ id) := by
    rw [Lattice.Path.steps_reverse, Lattice.Path.steps_reverse, h]
    simp [List.map_reverse, Function.comp_def]
  change β' q • _ + star (β' q) • _ = (β p • _ + star (β p) • _ : CutoffMatrix E s).submatrix _ _
  rw [Matrix.submatrix_add, Matrix.submatrix_smul, Matrix.submatrix_smul]
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [cutoffLoop_submatrix Λ Λ' σ b s o _ _ h, cutoffLoop_submatrix Λ Λ' σ b s o _ _ h', hβ]

end Loop

end YangMills

end LGT

end
