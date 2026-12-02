/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.States.PEPS.GaugeInvariance

/-!
# The gauge-invariant PEPS of a finite group from the regular representation

The demonstration of Blanik, Garre-Rubio, Molnár, Pérez-García, Zohar and Cirac. Every virtual
leg carries the group algebra `ℂ[G]` of a finite group, with the left and right regular
representations `L_g|h⟩ = |gh⟩` and `R_g|h⟩ = |hg⁻¹⟩`. The vertex tensor is an invertible
matrix `Q` from the virtual legs at the vertex to the physical space, which is a copy of the
virtual legs, and the matter transforms by `U(g) = Q (⊗_in L_g ⊗ ⊗_out R_g) Q⁻¹`. The link
tensor is `B = Σ_{g,h} |gh⟩ ⊗ |g)(h|`, with physical link space `ℂ[G]`. The link carries the
right regular representation at its source and the left regular representation at its target.

Then the vertex tensor satisfies `eq:13` with `V_L = L`, `V_R = R`, the link tensor satisfies
`eqB`, and the state is gauge invariant.

The construction is stated on an arbitrary lattice, and on the square torus as in the source.
The matrix `Q` need only be invertible, not unitary.

**Local fix (dual legs):** the source writes `R_g^†` on the outgoing legs of `U(g)`. The
outgoing virtual legs are contracted with the bras `(h|` of the link tensors, and on kets the
operator is `R_g`; with `R_g^†` acting on kets, `g ↦ U(g)` is not a homomorphism for a
nonabelian group. See `docs/paper-gaps/bgmpzc24_regular_demonstration.tex`.

Source: arXiv:2410.18947, Section `sec:demo`, lines 488–526.

## Main definitions

* `LGT.PEPS.Regular.permHom` — the permutation representation of an action of `G` on a finite
  set.
* `LGT.PEPS.Regular.vertexRep` — `U(g) = Q (⊗_in L_g ⊗ ⊗_out R_g) Q⁻¹`.
* `LGT.PEPS.Regular.linkTensor` — `B = Σ_{g,h} |gh⟩ ⊗ |g)(h|`.

## Main results

* `LGT.PEPS.Regular.gpeps_invariant` — the state is gauge invariant.
* `LGT.PEPS.Regular.squareTorus_gpeps_invariant` — the same on the square torus.
-/

namespace LGT

namespace PEPS

namespace Regular

open TNLean.Network.DependentBondNetwork

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The permutation representation `|x⟩ ↦ |a_g x⟩` of an action of `G` on a finite set. -/
def permHom {X : Type*} [Fintype X] [DecidableEq X] (a : G → X → X) (h1 : ∀ x, a 1 x = x)
    (hm : ∀ g h x, a (g * h) x = a g (a h x)) : G →* Matrix X X ℂ where
  toFun g := Matrix.of fun y x ↦ if y = a g x then 1 else 0
  map_one' := by
    ext y x
    simp [h1, Matrix.one_apply]
  map_mul' g h := by
    ext y x
    simp [Matrix.mul_apply, hm]

omit [Fintype G] [DecidableEq G] in
theorem permHom_apply {X : Type*} [Fintype X] [DecidableEq X] (a : G → X → X)
    (h1 : ∀ x, a 1 x = x) (hm : ∀ g h x, a (g * h) x = a g (a h x)) (g : G) (y x : X) :
    permHom a h1 hm g y x = if y = a g x then 1 else 0 := rfl

/-- The left regular representation `L_g|h⟩ = |gh⟩`. -/
def leftReg : G →* Matrix G G ℂ :=
  permHom (fun g x ↦ g * x) one_mul (fun g h x ↦ mul_assoc g h x)

/-- The right regular representation `R_g|h⟩ = |hg⁻¹⟩`. -/
def rightReg : G →* Matrix G G ℂ :=
  permHom (fun g x ↦ x * g⁻¹) (fun x ↦ by simp) (fun g h x ↦ by simp [mul_assoc])

theorem leftReg_mul_inv (g : G) : leftReg g * leftReg g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem leftReg_inv_mul (g : G) : leftReg g⁻¹ * leftReg g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem rightReg_mul_inv (g : G) : rightReg g * rightReg g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- The link tensor `B = Σ_{g,h} |gh⟩ ⊗ |g)(h|`: at the physical link state `τ`, the matrix with
entry `1` at `(a, b)` when `a b = τ`. The row `a` is the virtual leg at the target of the
link. -/
def linkTensor (τ : G) : Matrix G G ℂ :=
  Matrix.of fun a b ↦ if a * b = τ then 1 else 0

/-- **`eqB`, right regular representation**: `R_g B = B V_R(g)` with `V_R = R`. Source:
arXiv:2410.18947, `eqB`, lines 447–455. -/
theorem rightReg_linkTensor (g τ : G) :
    ∑ τ', rightReg g τ τ' • linkTensor τ' = linkTensor τ * rightReg g := by
  ext a b
  simp only [rightReg, permHom_apply, linkTensor, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.mul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  apply propext
  constructor <;> intro h <;> subst h <;> simp [mul_assoc]

/-- **`eqB`, left regular representation**: `L_g B = V_L(g)⁻¹ B` with `V_L = L`. Source:
arXiv:2410.18947, `eqB`, lines 447–455. -/
theorem leftReg_linkTensor (g τ : G) :
    ∑ τ', leftReg g τ τ' • linkTensor τ' = leftReg g⁻¹ * linkTensor τ := by
  ext a b
  simp only [leftReg, permHom_apply, linkTensor, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.mul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_eq_single (a * b) (fun c hc ↦ by simp [Ne.symm hc]),
    Fintype.sum_eq_single (g * a) (fun j hj ↦ by
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      exfalso
      exact hj (by rw [h, mul_inv_cancel_left]))]
  simp [mul_assoc, eq_comm]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E)

variable (G) in
/-- The virtual configurations at a vertex, all legs carrying `ℂ[G]`. -/
abbrev Cfg (v : V) := LocalConfig Λ.src Λ.dst (fun _ : E ↦ G) v

/-- The action of `G` on the virtual configurations at a vertex: left multiplication on the
legs at the targets of links (incoming) and right multiplication by the inverse on the legs at
their sources (outgoing). -/
def act (v : V) (g : G) (η : Cfg G Λ v) : Cfg G Λ v :=
  fun p ↦ if p.1.2 then g * η p else η p * g⁻¹

omit [Fintype G] [DecidableEq G] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem act_one (v : V) (η : Cfg G Λ v) : act Λ v 1 η = η := by
  funext p
  simp [act]

omit [Fintype G] [DecidableEq G] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem act_mul (v : V) (g h : G) (η : Cfg G Λ v) :
    act Λ v (g * h) η = act Λ v g (act Λ v h η) := by
  funext p
  by_cases hp : p.1.2 <;> simp [act, hp, mul_assoc]

/-- The permutation matrix `⊗_in L_g ⊗ ⊗_out R_g` on the virtual legs at a vertex. -/
def legRep (v : V) : G →* Matrix (Cfg G Λ v) (Cfg G Λ v) ℂ :=
  permHom (act Λ v) (act_one Λ v) (act_mul Λ v)

/-- The representation `U(g) = Q (⊗_in L_g ⊗ ⊗_out R_g) Q⁻¹` of the matter at a vertex. Source:
arXiv:2410.18947, line 518. -/
def vertexRep (v : V) (Q Qinv : Matrix (Cfg G Λ v) (Cfg G Λ v) ℂ) (hQ : Qinv * Q = 1)
    (hQ' : Q * Qinv = 1) : G →* Matrix (Cfg G Λ v) (Cfg G Λ v) ℂ where
  toFun g := Q * legRep Λ v g * Qinv
  map_one' := by rw [map_one, Matrix.mul_one, hQ']
  map_mul' g h := by
    rw [map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qinv, hQ, Matrix.one_mul]

omit [Fintype V] [DecidableEq E] in
/-- The action on the virtual legs at a vertex of `L_g` at the targets and `R_g⁻¹` at the
sources is the permutation `η ↦ act g η`. -/
theorem gaugeAction_eq (v : V) (g : G) (η η' : Cfg G Λ v) :
    gaugeAction Λ (fun _ : E ↦ G) (fun _ ↦ leftReg) (fun _ g ↦ rightReg g⁻¹) g v η η' =
      if η' = act Λ v g η then 1 else 0 := by
  classical
  unfold gaugeAction endpointAction
  have h : (if η' = act Λ v g η then (1 : ℂ) else 0) =
      if ∀ p ∈ Finset.univ, η' p = act Λ v g η p then 1 else 0 := by
    simp only [funext_iff, Finset.mem_univ, true_implies]
  rw [h]
  convert Finset.prod_boole (s := Finset.univ) (p := fun p ↦ η' p = act Λ v g η p) using 2
    with p
  by_cases hp : p.1.2
  · simp [hp, act, leftReg, permHom_apply]
  · simp only [hp, Bool.false_eq_true, ite_false, rightReg, permHom_apply, inv_inv, act]
    congr 1
    exact propext ⟨fun h ↦ by rw [h, mul_inv_cancel_right], fun h ↦ by rw [h, inv_mul_cancel_right]⟩

omit [Fintype V] in
/-- **`eq:13`**: the vertex tensor `A_v(η, s) = Q_{sη}` turns `U(g)` on the matter into `L_g` on
the incoming and `R_g⁻¹` on the outgoing virtual legs. Source: arXiv:2410.18947, `eq:13`
(lines 482–483) and lines 518–519. -/
theorem vertexRep_tensor (v : V) (Q Qinv : Matrix (Cfg G Λ v) (Cfg G Λ v) ℂ) (hQ : Qinv * Q = 1)
    (hQ' : Q * Qinv = 1) (g : G) (η : Cfg G Λ v) (s : Cfg G Λ v) :
    ∑ s', vertexRep Λ v Q Qinv hQ hQ' g s s' * Q s' η =
      ∑ η', gaugeAction Λ (fun _ : E ↦ G) (fun _ ↦ leftReg) (fun _ g ↦ rightReg g⁻¹) g v η η' *
        Q s η' := by
  have h : vertexRep Λ v Q Qinv hQ hQ' g * Q = Q * legRep Λ v g := by
    change Q * legRep Λ v g * Qinv * Q = _
    rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
  have h' := congrFun (congrFun h s) η
  rw [Matrix.mul_apply, Matrix.mul_apply] at h'
  rw [h']
  simp only [gaugeAction_eq, legRep, permHom_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The state is gauge invariant.** With the vertex tensors `Q_v`, the link tensors `B`, the
matter transforming by `U(g)` and the link by `R_g` at its source and `L_g` at its target, the
state is invariant under every gauge transformation. Source: arXiv:2410.18947, lines 518–524. -/
theorem gpeps_invariant (Q Qinv : (v : V) → Matrix (Cfg G Λ v) (Cfg G Λ v) ℂ)
    (hQ : ∀ v, Qinv v * Q v = 1) (hQ' : ∀ v, Q v * Qinv v = 1) (k : V → G) :
    gaugeOp Λ (fun v ↦ vertexRep Λ v (Q v) (Qinv v) (hQ v) (hQ' v)) (fun _ ↦ rightReg)
        (fun _ ↦ leftReg) k
        (gpeps Λ (fun _ ↦ G) (fun v η s ↦ Q v s η) (fun _ ↦ linkTensor)) =
      gpeps Λ (fun _ ↦ G) (fun v η s ↦ Q v s η) (fun _ ↦ linkTensor) :=
  gaugeOp_gpeps Λ _ _ _ _ _ _ (Vt := fun _ ↦ rightReg) (Wt := fun _ g ↦ rightReg g⁻¹)
    (Vh := fun _ g ↦ leftReg g⁻¹) (Wh := fun _ ↦ leftReg)
    (fun _ ↦ rightReg_mul_inv) (fun _ ↦ leftReg_mul_inv)
    (fun _ ↦ rightReg_linkTensor) (fun _ ↦ leftReg_linkTensor)
    (fun v g η s ↦ vertexRep_tensor Λ v _ _ _ _ g η s) k

/-- **The square-lattice example**, on the `L × L` torus. Source: arXiv:2410.18947,
lines 304–347 and 488–526. -/
theorem squareTorus_gpeps_invariant (L : ℕ) [NeZero L]
    (Q Qinv : (v : ZMod L × ZMod L) → Matrix (Cfg G (squareTorus L) v) (Cfg G (squareTorus L) v) ℂ)
    (hQ : ∀ v, Qinv v * Q v = 1) (hQ' : ∀ v, Q v * Qinv v = 1) (k : ZMod L × ZMod L → G) :
    gaugeOp (squareTorus L) (fun v ↦ vertexRep (squareTorus L) v (Q v) (Qinv v) (hQ v) (hQ' v))
        (fun _ ↦ rightReg) (fun _ ↦ leftReg) k
        (gpeps (squareTorus L) (fun _ ↦ G) (fun v η s ↦ Q v s η) (fun _ ↦ linkTensor)) =
      gpeps (squareTorus L) (fun _ ↦ G) (fun v η s ↦ Q v s η) (fun _ ↦ linkTensor) :=
  gpeps_invariant (squareTorus L) Q Qinv hQ hQ' k

end Regular

end PEPS

end LGT
