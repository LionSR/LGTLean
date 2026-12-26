/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.GaugeInvariance

/-!
# The `U(1)` gauge-invariant PEPS

The abelian example of Zohar and Burrello. Every virtual leg and every link carries a flux
`l ∈ ℤ`, every vertex a charge `q ∈ ℤ`. The vertex tensor imposes the virtual Gauss law,
`A^q_η = α^q_η δ_{div η, q}` with `div η` the sum of the outgoing minus the sum of the
incoming fluxes at the vertex, and the link tensor copies the flux of the link to both of its
virtual legs, `B^l = β^l |l)(l|`. A gauge transformation `g` acts on a charge `q` by `χ(g)^q`, and
on a link with flux `l` by `χ(g)^{-l}` at its source and `χ(g)^l` at its target, for a character
`χ` of the gauge group; for `U(1)`, `χ` is the inclusion of the circle into `ℂˣ`.

The state is gauge invariant, and its coefficients are explicit: the product of the weights
`β` and `α` on configurations that satisfy the Gauss law `q_v = div τ (v)` at every vertex, and
zero otherwise.

The fluxes and charges range over arbitrary sets `F` and `C v` with values `f : F → ℤ` and
`c v : C v → ℤ`. Finite sets give a truncation of `ℤ`; `F = C v = ℤ` is the untruncated theory
(`LGTLean/Examples/PEPS/U1Untruncated.lean`). The link tensor has one nonzero entry for every flux,
and the matrices of the gauge transformations are diagonal, so the finiteness conditions of
`LGT.PEPS.rowGaugeOp_gpeps` hold in every case.

Source: Zohar and Burrello, arXiv:1511.08426, lines 336–337 (the vertex tensor) and 443–444 (the
link tensor), on the square lattice; here on an arbitrary lattice.

## Main definitions

* `LGT.PEPS.U1.vertexTensor`, `LGT.PEPS.U1.linkTensor` — the tensors.
* `LGT.PEPS.U1.charMatrix` — the diagonal matrix of a character raised to integer powers.

## Main results

* `LGT.PEPS.gpeps_diagonal` — the coefficients of a state whose link tensors are diagonal.
* `LGT.PEPS.U1.gpeps_eq` — the coefficients are the weights on gauge-invariant configurations.
* `LGT.PEPS.U1.gpeps_rowInvariant` — gauge invariance, for arbitrary sets of fluxes and charges.
* `LGT.PEPS.U1.gpeps_invariant` — gauge invariance for finite sets.
-/

namespace LGT

namespace PEPS

open TNLean.Network.DependentBondNetwork

variable {V E : Type*} [Fintype V] [Fintype E] (Λ : Lattice V E) {F : Type*} [DecidableEq F]
  {P : V → Type*}

/-- The virtual configuration at a vertex given by a configuration of the links: both virtual
legs of a link carry its flux. -/
def linkConfig (τ : E → F) (v : V) : LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v :=
  fun p ↦ τ p.val.1

/-- **The coefficients of a state with diagonal link tensors** `B_e(l) = β_e(l) |l)(l|`: the
product of the weights and of the vertex tensors at the virtual configuration copied from the
links. -/
theorem gpeps_diagonal (A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v → P v → ℂ)
    (β : E → F → ℂ) (σ : (v : V) → P v) (τ : E → F) :
    gpeps Λ (fun _ ↦ F) A (fun e l ↦ Matrix.diagonal fun l' ↦ if l' = l then β e l else 0) σ τ =
      (∏ e, β e (τ e)) * ∏ v, A v (linkConfig Λ τ v) (σ v) := by
  unfold gpeps contraction bondProd
  rw [finsum_eq_single _ (fun p ↦ τ p.1)]
  · congr 1
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp
  · intro b hb
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hb
    rw [Finset.prod_eq_zero (Finset.mem_univ p.1), zero_mul]
    rcases p with ⟨e, _ | _⟩ <;>
      simp only [Matrix.diagonal_apply] <;> split_ifs <;> simp_all

namespace U1

variable [DecidableEq V] {C : V → Type*} (f : F → ℤ) (c : (v : V) → C v → ℤ)

/-- The divergence of a virtual configuration at a vertex: the outgoing minus the incoming
fluxes. -/
def div (v : V) (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v) : ℤ :=
  ∑ p, if p.val.2 then -f (η p) else f (η p)

/-- The vertex tensor `A^q_η = α^q_η δ_{div η, q}`. Source: arXiv:1511.08426, lines 336–337. -/
def vertexTensor (α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v → C v → ℂ) (v : V)
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v) (q : C v) : ℂ :=
  if div Λ f v η = c v q then α v η q else 0

/-- The link tensor `B^l = β^l |l)(l|`. Source: arXiv:1511.08426, lines 443–444. -/
def linkTensor (β : E → F → ℂ) (e : E) (l : F) : Matrix F F ℂ :=
  Matrix.diagonal fun l' ↦ if l' = l then β e l else 0

/-- **The coefficients of the state**: on a configuration satisfying the Gauss law
`c(σ_v) = div τ (v)` at every vertex, the product of the weights; zero otherwise. -/
theorem gpeps_eq (α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v → C v → ℂ)
    (β : E → F → ℂ) (σ : (v : V) → C v) (τ : E → F) :
    gpeps Λ (fun _ ↦ F) (vertexTensor Λ f c α) (linkTensor β) σ τ =
      if ∀ v, div Λ f v (linkConfig Λ τ v) = c v (σ v) then
        (∏ e, β e (τ e)) * ∏ v, α v (linkConfig Λ τ v) (σ v) else 0 := by
  rw [show linkTensor β = fun e l ↦ Matrix.diagonal fun l' ↦ if l' = l then β e l else 0 from
    rfl, gpeps_diagonal]
  unfold vertexTensor
  split_ifs with h
  · simp [h]
  · obtain ⟨v, hv⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), mul_zero]

variable {G : Type*} [Group G] (χ : G →* ℂˣ)

/-- The diagonal matrix `|x⟩ ↦ χ(g)^{w x} |x⟩`, on a set of labels of any size. -/
def charMatrix {X : Type*} [DecidableEq X] (w : X → ℤ) (g : G) : Matrix X X ℂ :=
  Matrix.diagonal fun x ↦ ((χ g ^ w x : ℂˣ) : ℂ)

theorem rowFinite_charMatrix {X : Type*} [DecidableEq X] (w : X → ℤ) (g : G) :
    RowFinite (charMatrix χ w g) :=
  .diagonal _

theorem rowFinite_charMatrix_transpose {X : Type*} [DecidableEq X] (w : X → ℤ) (g : G) :
    RowFinite (charMatrix χ w g).transpose := by
  rw [charMatrix, Matrix.diagonal_transpose]
  exact .diagonal _

theorem charMatrix_mul_neg {X : Type*} [DecidableEq X] (w : X → ℤ) (g : G) :
    finMul (charMatrix χ w g) (charMatrix χ (fun x ↦ -w x) g) = 1 := by
  rw [charMatrix, charMatrix, finMul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [← Units.val_mul, zpow_neg, mul_inv_cancel, Units.val_one]

/-- The diagonal representation `|x⟩ ↦ χ(g)^{w x} |x⟩` by finite matrices. -/
def diagHom {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℤ) : G →* Matrix X X ℂ where
  toFun := charMatrix χ w
  map_one' := by simp [charMatrix]
  map_mul' g h := by
    rw [charMatrix, charMatrix, charMatrix, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    rw [map_mul, mul_zpow, Units.val_mul]

omit [Fintype E] in
/-- The link tensor has one nonzero entry for every flux. -/
theorem finite_linkTensor (β : E → F → ℂ) (e : E) (l : F) :
    {p : F × F | linkTensor β e l p.1 p.2 ≠ 0}.Finite :=
  (Set.finite_singleton (l, l)).subset fun p hp ↦ by
    rcases p with ⟨a, b⟩
    simp only [linkTensor, Matrix.diagonal_apply, Set.mem_ofPred_eq] at hp
    split_ifs at hp <;> simp_all

omit [Fintype E] in
/-- A diagonal operator on a diagonal link tensor: the link tensor at the flux `l` picks up the
eigenvalue at `l`, on either side. -/
theorem charMatrix_linkTensor (w : F → ℤ) (β : E → F → ℂ) (e : E) (g : G) (l a b : F) :
    ∑ᶠ l', charMatrix χ w g l l' * linkTensor β e l' a b =
        finMul (linkTensor β e l) (charMatrix χ w g) a b ∧
      ∑ᶠ l', charMatrix χ w g l l' * linkTensor β e l' a b =
        finMul (charMatrix χ w g) (linkTensor β e l) a b := by
  have h : ∑ᶠ l', charMatrix χ w g l l' * linkTensor β e l' a b =
      ((χ g ^ w l : ℂˣ) : ℂ) * linkTensor β e l a b := by
    rw [finsum_eq_single _ l fun l' hl' ↦ by
      rw [charMatrix, Matrix.diagonal_apply_ne' _ hl', zero_mul], charMatrix,
      Matrix.diagonal_apply_eq]
  rw [h]
  unfold linkTensor charMatrix
  rw [finMul_diagonal, finMul_diagonal]
  simp only [Matrix.diagonal_apply]
  constructor <;> split_ifs <;> simp_all [mul_comm]

omit [Fintype V] in
/-- The action of a gauge transformation at a vertex on the virtual legs is diagonal, with the
eigenvalue `χ(g)^{div η}`. -/
theorem gaugeAction_eq (v : V) (g : G) (η η' : LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v) :
    gaugeAction Λ (fun _ : E ↦ F) (fun _ ↦ charMatrix χ fun l ↦ -f l)
      (fun _ ↦ charMatrix χ f) g v
      η η' = if η = η' then ((χ g ^ div Λ f v η : ℂˣ) : ℂ) else 0 := by
  unfold gaugeAction endpointAction div
  split_ifs with h
  · subst h
    have hsum : ∀ (a : ℂˣ) (n : IncidentEndpoint Λ.src Λ.dst v → ℤ),
        a ^ (∑ p, n p) = ∏ p, a ^ n p := fun a n ↦ by
      induction (Finset.univ : Finset (IncidentEndpoint Λ.src Λ.dst v)) using
        Finset.cons_induction with
      | empty => simp
      | cons x s hx ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add, ih]
    rw [hsum, Units.coe_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp [charMatrix]
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    split_ifs <;> simp [charMatrix, hp, Ne.symm hp]

omit [Fintype V] in
/-- **eqsym1**: the vertex tensor turns the charge transformation `χ(g)^q` into the
transformations of the virtual legs. -/
theorem vertexTensor_sym [∀ v, DecidableEq (C v)]
    (α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v → C v → ℂ)
    (v : V) (g : G) (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v) (q : C v) :
    ∑ᶠ q', charMatrix χ (c v) g q q' * vertexTensor Λ f c α v η q' =
      ∑ᶠ η', gaugeAction Λ (fun _ : E ↦ F) (fun _ ↦ charMatrix χ fun l ↦ -f l)
        (fun _ ↦ charMatrix χ f) g v η η' * vertexTensor Λ f c α v η' q := by
  rw [finsum_eq_single _ q fun q' hq ↦ by
      rw [charMatrix, Matrix.diagonal_apply_ne' _ hq, zero_mul],
    finsum_eq_single _ η fun η' hη ↦ by rw [gaugeAction_eq, ite_eq_right hη.symm, zero_mul],
    gaugeAction_eq, ite_eq_left rfl, charMatrix, Matrix.diagonal_apply_eq]
  unfold vertexTensor
  split_ifs with h <;> simp [h]

/-- **Gauge invariance of the `U(1)` state**, for arbitrary sets of fluxes and charges: under every
gauge transformation, with the charge transforming by `χ(g)^q`, and a link of flux `l` by
`χ(g)^{-l}` at its source and `χ(g)^l` at its target. No condition is placed on the weights `α`
and `β`. Source: arXiv:1511.08426, lines 336–344 and 403–444. -/
theorem gpeps_rowInvariant [∀ v, DecidableEq (C v)]
    (α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v → C v → ℂ)
    (β : E → F → ℂ) (k : V → G) :
    rowGaugeOp Λ (fun v ↦ charMatrix χ (c v)) (fun _ ↦ charMatrix χ fun l ↦ -f l)
        (fun _ ↦ charMatrix χ f) k
        (gpeps Λ (fun _ ↦ F) (vertexTensor Λ f c α) (linkTensor β)) =
      gpeps Λ (fun _ ↦ F) (vertexTensor Λ f c α) (linkTensor β) := by
  have hinv : ∀ g, finMul (charMatrix χ (fun l ↦ -f l) g) (charMatrix χ f g) = 1 := fun g ↦ by
    simpa using charMatrix_mul_neg χ (fun l ↦ -f l) g
  exact rowGaugeOp_gpeps Λ _ _ (finite_linkTensor β) (fun _ _ ↦ rowFinite_charMatrix χ _ _)
    (fun _ _ ↦ rowFinite_charMatrix χ _ _) (fun _ _ ↦ rowFinite_charMatrix χ _ _)
    (Vt := fun _ ↦ charMatrix χ fun l ↦ -f l) (Wt := fun _ ↦ charMatrix χ f)
    (Vh := fun _ ↦ charMatrix χ f) (Wh := fun _ ↦ charMatrix χ fun l ↦ -f l)
    (fun _ _ ↦ rowFinite_charMatrix χ _ _) (fun _ _ ↦ rowFinite_charMatrix χ _ _)
    (fun _ _ ↦ rowFinite_charMatrix_transpose χ _ _)
    (fun _ _ ↦ rowFinite_charMatrix_transpose χ _ _) (fun _ g ↦ hinv g) (fun _ g ↦ hinv g)
    (fun e g l a b ↦ (charMatrix_linkTensor χ _ β e g l a b).1)
    (fun e g l a b ↦ (charMatrix_linkTensor χ _ β e g l a b).2) (vertexTensor_sym Λ f c χ α) k

/-- **Gauge invariance of the `U(1)` state for finite sets of fluxes and charges**, a truncation
of `ℤ`: the instance of `LGT.PEPS.U1.gpeps_rowInvariant` in which the diagonal matrices form
representations by finite matrices. Source: arXiv:1511.08426, lines 336–344 and 403–444. -/
theorem gpeps_invariant [Fintype F] [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)]
    (α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v → C v → ℂ)
    (β : E → F → ℂ) (k : V → G) :
    gaugeOp Λ (fun v ↦ diagHom χ (c v)) (fun _ ↦ diagHom χ fun l ↦ -f l) (fun _ ↦ diagHom χ f) k
        (gpeps Λ (fun _ ↦ F) (vertexTensor Λ f c α) (linkTensor β)) =
      gpeps Λ (fun _ ↦ F) (vertexTensor Λ f c α) (linkTensor β) :=
  gpeps_rowInvariant Λ f c χ α β k

end U1

end PEPS

end LGT
