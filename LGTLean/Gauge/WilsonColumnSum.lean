/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.StringEnergy
import LGTLean.Gauge.TensorSystem
import LGTLean.Net.ColumnSum

/-!
# Column sums and locality of Wilson loops in a product basis

On the tensor-product gauge systems `LGT.GaugeSystem.tensor` take a basis of every matter space and
of every link space, and the product basis `|m, y⟩` of the state space (`LGT.productBasis`).

* If in the bases of the links every entry `U_{ab}` and `U'_{ab}` of the link variables is column
  bounded by `C` (`ManyBody.IsColumnBounded`), then the Wilson loop of a closed path with `k ≥ 1`
  links is column bounded by `(dim · C)^k`, where `dim` is the dimension of the representation of
  the link variables (`LGT.GaugeSystem.isColumnBounded_wilsonLoop`). The bound depends neither on
  the lattice nor on the dimension of the link spaces.
* The matrix of a Wilson loop acts on the links of its path only: its entry between `|m, y⟩` and
  `|m', y'⟩` vanishes unless `y` and `y'` agree outside the path, and does not depend on the common
  values there (`LGT.GaugeSystem.repr_wilsonLoop_eq_zero`,
  `LGT.GaugeSystem.repr_wilsonLoop_congr`).

These are the hypotheses on the magnetic term under which a weak perturbation of a product vacuum
has a gap uniform in the volume. The statements are ours; the Wilson loop as the magnetic term is
that of arXiv:1503.02312v2, lines 1075–1094.

## Main definitions

* `LGT.productBasis` — the product basis of the state space.
-/

open ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

variable {V E : Type*} {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)]
  [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} {κL : E → Type*}

/-- **The product basis** `|m, y⟩` of the state space of a tensor-product gauge system. -/
def productBasis [Finite V] [Finite E] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    (bL : ∀ e, Module.Basis (κL e) ℂ (ML e)) :
    Module.Basis ((∀ v, κM v) × (∀ e, κL e)) ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :=
  (Basis.piTensorProduct bM).tensorProduct (Basis.piTensorProduct bL)

variable [Finite V] [Finite E] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  (bL : ∀ e, Module.Basis (κL e) ℂ (ML e))

theorem productBasis_apply (p : (∀ v, κM v) × (∀ e, κL e)) :
    productBasis bM bL p =
      (PiTensorProduct.tprod ℂ fun v ↦ bM v (p.1 v)) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ fun e ↦ bL e (p.2 e) := by
  rw [productBasis, Module.Basis.tensorProduct_apply', Basis.piTensorProduct_apply,
    Basis.piTensorProduct_apply]

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {link : ∀ e, GaugeLink D (Module.End ℂ (ML e))}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}

/-- An operator on the link `e` acts on `|m, y⟩` through its matrix on the value of `y` at `e`. -/
theorem linkEmb_productBasis (e : E) (K : Module.End ℂ (ML e)) (m : ∀ v, κM v) (y : ∀ e, κL e) :
    (GaugeSystem.tensor Λ link matter).linkEmb e K (productBasis bM bL (m, y)) =
      ((bL e).repr (K (bL e (y e)))).sum fun k c ↦
        c • productBasis bM bL (m, Function.update y e k) := by
  have hupd : ∀ k, (fun e' ↦ bL e' (Function.update y e k e')) =
      Function.update (fun e' ↦ bL e' (y e')) e (bL e k) := fun k ↦ by
    funext e'
    by_cases h : e' = e
    · subst h; simp
    · simp [h]
  simp only [productBasis_apply, tensor_linkEmb_tprod, hupd]
  conv_lhs => rw [← (bL e).linearCombination_repr (K (bL e (y e))),
    Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, MultilinearMap.map_update_sum, MultilinearMap.map_update_smul,
    RingHom.id_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul]

/-- **An operator on one link has the column bound of the link.** -/
theorem isColumnBounded_linkEmb {e : E} {K : Module.End ℂ (ML e)} {C : ℝ}
    (h : IsColumnBounded (bL e) K C) :
    IsColumnBounded (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).linkEmb e K) C := by
  refine .of_basis fun ⟨m, y⟩ ↦ (le_trans ?_ (h.coeffNorm_le (y e)))
  rw [linkEmb_productBasis]
  refine (coeffNorm_sum_le _ _ _).trans_eq ?_
  simp only [coeffNorm_smul, coeffNorm_self, mul_one]
  rfl

section Bound

variable {bM bL} {C : ℝ}

/-- One more link in front of a path: the step of `LGT.GaugeSystem.isColumnBounded_wilsonLine`. -/
theorem isColumnBounded_sum_mul_wilsonLine (hC : 0 ≤ C) {x y : V} (p : Λ.Path x y)
    {A : n → Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))}
    (hA : ∀ a, IsColumnBounded (productBasis bM bL) (A a) C) {k : ℕ} (hk : p.length = k)
    (ih : ∀ {k'}, p.length = k' + 1 → ∀ i j, IsColumnBounded (productBasis bM bL)
      ((GaugeSystem.tensor Λ link matter).wilsonLine p i j)
        (Fintype.card n ^ k' * C ^ (k' + 1))) (j : n) :
    IsColumnBounded (productBasis bM bL)
      (∑ a, A a * (GaugeSystem.tensor Λ link matter).wilsonLine p a j)
      (Fintype.card n ^ k * C ^ (k + 1)) := by
  cases k with
  | zero =>
    cases p with
    | nil => simpa [Matrix.one_apply] using hA j
    | forward e p => simp [Lattice.Path.length] at hk
    | backward e p => simp [Lattice.Path.length] at hk
  | succ k' =>
    refine (IsColumnBounded.sum _ fun a _ ↦ (hA a).mul (ih hk a j) hC).mono (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

variable (hC : 0 ≤ C) (hU : ∀ e a b, IsColumnBounded (bL e) ((link e).U a b) C)
  (hU' : ∀ e a b, IsColumnBounded (bL e) ((link e).Urev a b) C)

include hC hU hU'

/-- **The column sums of a Wilson line** of `k + 1` links: at most `dim^k C^{k+1}` for every
entry. -/
theorem isColumnBounded_wilsonLine : ∀ {x y : V} (p : Λ.Path x y) {k : ℕ}, p.length = k + 1 →
    ∀ i j, IsColumnBounded (productBasis bM bL)
      ((GaugeSystem.tensor Λ link matter).wilsonLine p i j) (Fintype.card n ^ k * C ^ (k + 1))
  | _, _, .nil _, _, h, _, _ => by simp [Lattice.Path.length] at h
  | _, _, .forward e p, k, h, i, j => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    have hA : ∀ a, IsColumnBounded (productBasis bM bL)
        ((GaugeSystem.tensor Λ link matter).U e i a) C := fun a ↦
      isColumnBounded_linkEmb (Λ := Λ) (link := link) (matter := matter) bM bL (hU e i a)
    exact isColumnBounded_sum_mul_wilsonLine hC p hA (Nat.succ_injective h)
      (fun h' ↦ isColumnBounded_wilsonLine p h') j
  | _, _, .backward e p, k, h, i, j => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    have hA : ∀ a, IsColumnBounded (productBasis bM bL)
        ((GaugeSystem.tensor Λ link matter).Urev e i a) C := fun a ↦
      isColumnBounded_linkEmb (Λ := Λ) (link := link) (matter := matter) bM bL (hU' e i a)
    exact isColumnBounded_sum_mul_wilsonLine hC p hA (Nat.succ_injective h)
      (fun h' ↦ isColumnBounded_wilsonLine p h') j

/-- **The column sums of a Wilson loop.** If in the bases of the links the entries of the link
variables have column sums at most `C`, the Wilson loop of a closed path with at least one link has
column sums at most `(dim · C)^{|p|}` in the product basis, for every lattice and all link
spaces. -/
theorem isColumnBounded_wilsonLoop {x : V} (p : Λ.Path x x) (h0 : p.length ≠ 0) :
    IsColumnBounded (productBasis bM bL) ((GaugeSystem.tensor Λ link matter).wilsonLoop p)
      ((Fintype.card n * C) ^ p.length) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine (IsColumnBounded.sum Finset.univ fun i _ ↦
    isColumnBounded_wilsonLine (matter := matter) hC hU hU' p hk i i).mono (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk, Nat.succ_eq_add_one]
  ring

end Bound

/-! ### Invariant subspaces -/

omit [Finite V] [Finite E] in
/-- A subspace that is invariant under the link variables is invariant under the Wilson lines. -/
theorem wilsonLine_apply_mem (P : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)))
    (hU : ∀ e a b, ∀ ψ ∈ P, (GaugeSystem.tensor Λ link matter).U e a b ψ ∈ P)
    (hU' : ∀ e a b, ∀ ψ ∈ P, (GaugeSystem.tensor Λ link matter).Urev e a b ψ ∈ P) :
    ∀ {x y : V} (p : Λ.Path x y) (i j : n), ∀ ψ ∈ P,
      (GaugeSystem.tensor Λ link matter).wilsonLine p i j ψ ∈ P
  | _, _, .nil _, i, j, ψ, hψ => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [hψ, P.zero_mem]
  | _, _, .forward e p, i, j, ψ, hψ => by
    rw [wilsonLine_forward, Matrix.mul_apply, LinearMap.sum_apply]
    exact P.sum_mem fun a _ ↦ hU e i a _ (wilsonLine_apply_mem P hU hU' p a j ψ hψ)
  | _, _, .backward e p, i, j, ψ, hψ => by
    rw [wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply]
    exact P.sum_mem fun a _ ↦ hU' e i a _ (wilsonLine_apply_mem P hU hU' p a j ψ hψ)

/-! ### Locality -/

/-- The operator of a link that sends the basis vector `k` to `k'` and the others to zero. -/
def moveEnd (e : E) (k k' : κL e) : Module.End ℂ (ML e) :=
  ((bL e).coord k).smulRight (bL e k')

/-- An operator that commutes with the operators of the link `e` acts as the identity on that
link: its matrix entries vanish between configurations with different values at `e` and do not
depend on the common value. -/
theorem repr_update_of_commute {A : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))} {e : E}
    (hA : ∀ K, Commute ((GaugeSystem.tensor Λ link matter).linkEmb e K) A) (m m' : ∀ v, κM v)
    (y y' : ∀ e, κL e) (k k' : κL e) [Decidable (k = k')] :
    (productBasis bM bL).repr (A (productBasis bM bL (m, Function.update y e k)))
        (m', Function.update y' e k') =
      if k = k' then (productBasis bM bL).repr (A (productBasis bM bL (m, y)))
        (m', Function.update y' e (y e)) else 0 := by
  classical
  set B := productBasis bM bL with hB
  let T := (GaugeSystem.tensor Λ link matter).linkEmb e (moveEnd bL e (y e) k)
  -- the moves of the value at `e` on the product basis
  have hT : ∀ m z, T (B (m, z)) = if z e = y e then B (m, Function.update z e k) else 0 := by
    intro m z
    rw [linkEmb_productBasis]
    by_cases h : z e = y e
    · rw [ite_eq_left h, moveEnd, LinearMap.smulRight_apply, h]
      simp [Finsupp.sum_single_index, hB]
    · rw [ite_eq_right h, moveEnd, LinearMap.smulRight_apply]
      simp [h]
  have hTrepr : ∀ x, B.repr (T x) (m', Function.update y' e k') =
      if k = k' then B.repr x (m', Function.update y' e (y e)) else 0 := by
    intro x
    have h : (B.coord (m', Function.update y' e k')) ∘ₗ T =
        if k = k' then B.coord (m', Function.update y' e (y e)) else 0 := by
      refine B.ext fun ⟨m₁, z⟩ ↦ ?_
      rw [LinearMap.comp_apply, hT]
      by_cases hz : z e = y e
      · rw [ite_eq_left hz]
        by_cases hk : k = k'
        · subst hk
          simp only [ite_true, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_apply, Prod.mk.injEq]
          refine if_congr (and_congr_right fun _ ↦ ?_) rfl rfl
          constructor
          · intro h
            funext e'
            by_cases he : e' = e
            · subst he; simp [hz]
            · simpa [he] using congrFun h e'
          · rintro rfl
            simp
        · rw [ite_eq_right hk, LinearMap.zero_apply, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff]
          intro h
          exact absurd (by simpa using (congrFun (Prod.ext_iff.mp h).2 e).symm) hk
      · rw [ite_eq_right hz, map_zero]
        split_ifs
        · rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm,
            ite_eq_right_iff]
          intro h
          exact absurd (by simpa using (congrFun (Prod.ext_iff.mp h).2 e).symm) hz
        · rfl
    have h' := LinearMap.congr_fun h x
    split_ifs at h' ⊢ <;> exact h'
  have h1 : T (B (m, y)) = B (m, Function.update y e k) := by rw [hT, ite_eq_left rfl]
  have h2 := LinearMap.congr_fun (hA (moveEnd bL e (y e) k)).eq (B (m, y))
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at h2
  rw [← h1, ← hTrepr]
  exact congrArg (fun x ↦ B.repr x (m', Function.update y' e k')) h2.symm

omit [Finite V] [Finite E] in
/-- The operators of a link outside a closed path commute with its Wilson loop. -/
theorem commute_linkEmb_wilsonLoop {e : E} (K : Module.End ℂ (ML e)) {x : V}
    (p : Λ.Path x x) (he : e ∉ p.links) :
    Commute ((GaugeSystem.tensor Λ link matter).linkEmb e K)
      ((GaugeSystem.tensor Λ link matter).wilsonLoop p) :=
  Commute.sum_right _ _ _ fun i _ ↦
    (GaugeSystem.tensor Λ link matter).commute_linkEmb_wilsonLine K p he i i

/-- **The matrix of a Wilson loop vanishes between configurations that differ outside its
path.** -/
theorem repr_wilsonLoop_eq_zero {x : V} (p : Λ.Path x x) {m m' : ∀ v, κM v} {y y' : ∀ e, κL e}
    {e : E} (he : e ∉ p.links) (hy : y e ≠ y' e) :
    (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLoop p
      (productBasis bM bL (m, y))) (m', y') = 0 := by
  classical
  have h := repr_update_of_commute (Λ := Λ) (link := link) (matter := matter) bM bL
    (fun K ↦ commute_linkEmb_wilsonLoop K p he) m m' y y' (y e) (y' e)
  rwa [Function.update_eq_self, Function.update_eq_self, ite_eq_right hy] at h

/-- **The matrix of a Wilson loop does not depend on the common values outside its path.** -/
theorem repr_wilsonLoop_congr {x : V} (p : Λ.Path x x) (m m' : ∀ v, κM v)
    {y y' z z' : ∀ e, κL e} (hyz : ∀ e ∈ p.links, y e = z e) (hyz' : ∀ e ∈ p.links, y' e = z' e)
    (hy : ∀ e ∉ p.links, y e = y' e) (hz : ∀ e ∉ p.links, z e = z' e) :
    (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLoop p
        (productBasis bM bL (m, y))) (m', y') =
      (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLoop p
        (productBasis bM bL (m, z))) (m', z') := by
  classical
  have := Fintype.ofFinite E
  -- change the values outside the path one link at a time
  have key : ∀ s : Finset E, Disjoint s p.links →
      (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLoop p
        (productBasis bM bL (m, y))) (m', y') =
      (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).wilsonLoop p
        (productBasis bM bL (m, s.piecewise z y))) (m', s.piecewise z' y') := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s hes ih =>
      intro hs
      rw [Finset.disjoint_insert_left] at hs
      rw [ih hs.2, Finset.piecewise_insert, Finset.piecewise_insert, ← hz e hs.1,
        repr_update_of_commute (Λ := Λ) (link := link) (matter := matter) bM bL
          (fun K ↦ commute_linkEmb_wilsonLoop K p hs.1) m m' _ _ (z e) (z e), ite_eq_left rfl]
      congr 2
      rw [Finset.piecewise_eq_of_notMem _ _ _ hes, hy e hs.1]
      conv_rhs => rw [← Finset.piecewise_eq_of_notMem s z' y' hes, Function.update_eq_self]
  rw [key p.linksᶜ disjoint_compl_left]
  have h1 : ∀ {u w : ∀ e, κL e}, (∀ e ∈ p.links, u e = w e) → p.linksᶜ.piecewise w u = w := by
    intro u w h
    funext e
    by_cases he : e ∈ p.links
    · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simpa using he), h e he]
    · rw [Finset.piecewise_eq_of_mem _ _ _ (by simpa using he)]
  rw [h1 hyz, h1 hyz']

end GaugeSystem

end LGT

end
