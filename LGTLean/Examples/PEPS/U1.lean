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

The fluxes on the virtual legs range over a finite set `F` with values `f : F → ℤ`, the finite bond
dimension of the source, and the charges over a finite set `C` with values `c : C → ℤ`. The state
on links that carry all fluxes `ℤ` is an instance of
`LGT.PEPS.UntruncatedRep.tensorState_mem_physical`.

Source: Zohar and Burrello, arXiv:1511.08426, lines 336–337 (the vertex tensor) and 443–444 (the
link tensor), on the square lattice; here on an arbitrary lattice.

## Main definitions

* `LGT.PEPS.U1.vertexTensor`, `LGT.PEPS.U1.linkTensor` — the tensors.

## Main results

* `LGT.PEPS.gpeps_diagonal` — the coefficients of a state whose link tensors are diagonal.
* `LGT.PEPS.U1.gpeps_eq` — the coefficients are the weights on gauge-invariant configurations.
* `LGT.PEPS.U1.gpeps_invariant` — gauge invariance.
-/

namespace LGT

namespace PEPS

open TNLean.Network.DependentBondNetwork

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) {F : Type*} [Fintype F] [DecidableEq F] {P : V → Type*}
  [∀ v, Fintype (P v)]

/-- The virtual configuration at a vertex given by a configuration of the links: both virtual
legs of a link carry its flux. -/
def linkConfig (τ : E → F) (v : V) : LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v :=
  fun p ↦ τ p.1.1

omit [DecidableEq V] [∀ v, Fintype (P v)] in
/-- **The coefficients of a state with diagonal link tensors** `B_e(l) = β_e(l) |l)(l|`: the
product of the weights and of the vertex tensors at the virtual configuration copied from the
links. -/
theorem gpeps_diagonal (A : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v → P v → ℂ)
    (β : E → F → ℂ) (σ : (v : V) → P v) (τ : E → F) :
    gpeps Λ (fun _ ↦ F) A (fun e l ↦ Matrix.diagonal fun l' ↦ if l' = l then β e l else 0) σ τ =
      (∏ e, β e (τ e)) * ∏ v, A v (linkConfig Λ τ v) (σ v) := by
  unfold gpeps network bondWeight
  rw [Fintype.sum_eq_single (fun p ↦ τ p.1)]
  · congr 1
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp
  · intro b hb
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hb
    rw [Finset.prod_eq_zero (Finset.mem_univ p.1), zero_mul]
    rcases p with ⟨e, _ | _⟩ <;>
      simp only [Matrix.diagonal_apply] <;> split_ifs <;> simp_all

namespace U1

variable {C : V → Type*} [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)] (f : F → ℤ)
  (c : (v : V) → C v → ℤ)

/-- The divergence of a virtual configuration at a vertex: the outgoing minus the incoming
fluxes. -/
def div (v : V) (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v) : ℤ :=
  ∑ p, if p.1.2 then -f (η p) else f (η p)

/-- The vertex tensor `A^q_η = α^q_η δ_{div η, q}`. Source: arXiv:1511.08426, lines 336–337. -/
def vertexTensor (α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v → C v → ℂ) (v : V)
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v) (q : C v) : ℂ :=
  if div Λ f v η = c v q then α v η q else 0

/-- The link tensor `B^l = β^l |l)(l|`. Source: arXiv:1511.08426, lines 443–444. -/
def linkTensor (β : E → F → ℂ) (e : E) (l : F) : Matrix F F ℂ :=
  Matrix.diagonal fun l' ↦ if l' = l then β e l else 0

omit [∀ v, Fintype (C v)] [∀ v, DecidableEq (C v)] in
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

/-- The diagonal representation `|x⟩ ↦ χ(g)^{w x} |x⟩`. -/
def diagHom {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℤ) : G →* Matrix X X ℂ where
  toFun g := Matrix.diagonal fun x ↦ ((χ g ^ w x : ℂˣ) : ℂ)
  map_one' := by simp
  map_mul' g h := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    rw [map_mul, mul_zpow, Units.val_mul]

theorem diagHom_apply {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℤ) (g : G) (x y : X) :
    diagHom χ w g x y = if x = y then ((χ g ^ w x : ℂˣ) : ℂ) else 0 := by
  simp [diagHom, Matrix.diagonal_apply]

theorem diagHom_mul_neg {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℤ) (g : G) :
    diagHom χ w g * diagHom χ (fun x ↦ -w x) g = 1 := by
  simp only [diagHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext x
  rw [← Units.val_mul, zpow_neg, mul_inv_cancel, Units.val_one]

omit [Fintype E] [DecidableEq E] in
/-- A diagonal operator on a diagonal link tensor: the link tensor at the flux `l` picks up the
eigenvalue at `l`, on either side. -/
theorem diagHom_linkTensor (w : F → ℤ) (β : E → F → ℂ) (e : E) (g : G) (l : F) :
    ∑ l', diagHom χ w g l l' • linkTensor β e l' = linkTensor β e l * diagHom χ w g ∧
    ∑ l', diagHom χ w g l l' • linkTensor β e l' = diagHom χ w g * linkTensor β e l := by
  have h : ∑ l', diagHom χ w g l l' • linkTensor β e l' =
      ((χ g ^ w l : ℂˣ) : ℂ) • linkTensor β e l := by
    simp [diagHom_apply]
  refine ⟨?_, ?_⟩ <;> rw [h] <;> ext a b <;>
    simp only [linkTensor, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.mul_apply,
      diagHom_apply, smul_eq_mul] <;> split_ifs <;> simp_all [mul_comm]

omit [Fintype V] [DecidableEq E] in
/-- The action of a gauge transformation at a vertex on the virtual legs is diagonal, with the
eigenvalue `χ(g)^{div η}`. -/
theorem gaugeAction_eq (v : V) (g : G) (η η' : LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v) :
    gaugeAction Λ (fun _ : E ↦ F) (fun _ ↦ diagHom χ fun l ↦ -f l) (fun _ ↦ diagHom χ f) g v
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
    split_ifs <;> simp [diagHom_apply]
  · obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    split_ifs <;> simp [diagHom_apply, hp, Ne.symm hp]

omit [Fintype V] in
/-- **eqsym1**: the vertex tensor turns the charge transformation `χ(g)^q` into the
transformations of the virtual legs. -/
theorem vertexTensor_sym (α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v → C v → ℂ)
    (v : V) (g : G) (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v) (q : C v) :
    ∑ q', diagHom χ (c v) g q q' * vertexTensor Λ f c α v η q' =
      ∑ η', gaugeAction Λ (fun _ : E ↦ F) (fun _ ↦ diagHom χ fun l ↦ -f l)
        (fun _ ↦ diagHom χ f) g v η η' * vertexTensor Λ f c α v η' q := by
  simp only [gaugeAction_eq, diagHom_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  unfold vertexTensor
  split_ifs with h <;> simp [h]

/-- **Gauge invariance of the `U(1)` state**: under every gauge transformation, with the charge
transforming by `χ(g)^q`, and a link of flux `l` by `χ(g)^{-l}` at its source and `χ(g)^l` at
its target. Source: arXiv:1511.08426, lines 336–344 and 403–444. -/
theorem gpeps_invariant (α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ F) v → C v → ℂ)
    (β : E → F → ℂ) (k : V → G) :
    gaugeOp Λ (fun v ↦ diagHom χ (c v)) (fun _ ↦ diagHom χ fun l ↦ -f l) (fun _ ↦ diagHom χ f) k
        (gpeps Λ (fun _ ↦ F) (vertexTensor Λ f c α) (linkTensor β)) =
      gpeps Λ (fun _ ↦ F) (vertexTensor Λ f c α) (linkTensor β) :=
  gaugeOp_gpeps Λ _ _ _ _ _ _ (Vt := fun _ ↦ diagHom χ fun l ↦ -f l)
    (Wt := fun _ ↦ diagHom χ f) (Vh := fun _ ↦ diagHom χ f) (Wh := fun _ ↦ diagHom χ fun l ↦ -f l)
    (fun _ g ↦ by simpa using diagHom_mul_neg χ (fun l ↦ -f l) g)
    (fun _ g ↦ by simpa using diagHom_mul_neg χ (fun l ↦ -f l) g)
    (fun e g l ↦ (diagHom_linkTensor χ _ β e g l).1)
    (fun e g l ↦ (diagHom_linkTensor χ _ β e g l).2)
    (vertexTensor_sym Λ f c χ α) k

end U1

end PEPS

end LGT
