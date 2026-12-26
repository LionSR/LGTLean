/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterSector
import LGTLean.Reduction.GappedVacuum

/-!
# Weakly coupled matter and links

Let the space have the basis `|y, l⟩`, `y` a configuration of finitely many states of every vertex
and `l` a configuration of the states of the links, which may be infinite in number, and let
`H = c₀ + Σ_w μ_w(y_w) + Σ_e φ(l_e) + Σ_i A_i`. Every vertex and every link has one state of energy
zero, all others have energy at least `Δ > 0`; the state of lowest energy of a vertex may depend on
the vertex. The terms `A_i` act on at most `k` vertices and links, up to phases of the basis vectors
(`LGT.IsWeaklyCoupledMatter`): the matrix elements `θ(x) ⟨x| A_i |x'⟩ θ(x')^*` are those of a local
operator, for one function `θ` of absolute value one and all `i`. In a lattice gauge theory with
fermions `θ` absorbs the Jordan–Wigner strings.

If every vertex and every link is in at most `n` of the supports, the columns of `A_i` have sums of
absolute values at most `v`, and `2 (k + 2) e n v < Δ` with Euler's number `e`, then `H` has a
unique ground state and a gap, uniformly in the volume
(`LGT.IsWeaklyCoupledMatter.exists_gapped_groundState`). With a conserved charge that is additive
over the excitations, the same holds on the configurations of charge zero, with a larger gap if
every excited configuration of charge zero has several excitations. The ground state is fixed by the
unitary symmetries that preserve the vacuum component (`LGT.IsWeaklyCoupledMatter.extend_eq`).

*The proof.* The expansion of `LGTLean/Reduction/ClusterEquation.lean` is for sites with one finite
set of labels, whose vacuum is the same at all sites. For states of the links in a finite set `F`,
vertices and links together are the sites and the pairs (state of a vertex, state of a link) the
labels (`LGT.MatterCode.encode`), after a permutation of the states of every vertex. A pair with a
nontrivial second component on a vertex, or first component on a link, does not occur; the sites
with such pairs are conserved by the terms and are a part of the charge
(`LGT.IsWeaklyCoupledMatter.codeCharge`). All states of the links follow from
`LGTLean/Reduction/GappedVacuum.lean`.

The statements mention no gauge theory; the file moves to QICLean with
`LGTLean/Reduction/ClusterEquation.lean`. The reduction to one species is the library's own.

## Main definitions

* `LGT.phasedElement` — the matrix elements after multiplication of the basis vectors with phases.
* `LGT.IsWeaklyCoupledMatter` — weakly coupled matter and links.
* `LGT.excitationNumber` — the number of vertices and links not in the vacuum state.

## Main results

* `LGT.IsWeaklyCoupledMatter.exists_groundState` — the ground state and the energies of the sectors
  for finitely many states of the links.
* `LGT.IsWeaklyCoupledMatter.exists_gapped_groundState` — **the ground state is unique and has a
  gap, uniformly in the volume**.
* `LGT.IsWeaklyCoupledMatter.extend_eq` — the symmetries of the ground state.
-/

open scoped lp InnerProductSpace

noncomputable section

namespace LGT

open Finset ManyBody FluxTail Filter ClusterAlgebra

variable {V E B Z M 𝒬 ι : Type*} [DecidableEq V] [DecidableEq E] [AddCommGroup M] [Module ℂ M]

/-! ### Matrix elements with phases -/

/-- The matrix elements of an operator after multiplication of the basis vectors with phases:
`θ(x) ⟨x| A |x'⟩ θ(x')^*`. -/
def phasedElement {X : Type*} (b : Module.Basis X ℂ M) (θ : X → ℂ) (A : Module.End ℂ M)
    (x x' : X) : ℂ := θ x * b.repr (A (b x')) x * star (θ x')

section Phased

variable {X : Type*} {b : Module.Basis X ℂ M} {θ : X → ℂ} {A : Module.End ℂ M}

theorem phasedElement_ne_zero {x x' : X} (h : phasedElement b θ A x x' ≠ 0) :
    b.repr (A (b x')) x ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul h)

theorem norm_phasedElement (hθ : ∀ x, ‖θ x‖ = 1) (x x' : X) :
    ‖phasedElement b θ A x x'‖ = ‖b.repr (A (b x')) x‖ := by
  rw [phasedElement, norm_mul, norm_mul, norm_star, hθ, hθ, one_mul, mul_one]

theorem star_phasedElement (hA : IsAdjoint b A A) (x x' : X) :
    star (phasedElement b θ A x x') = phasedElement b θ A x' x := by
  rw [phasedElement, phasedElement, star_mul', star_mul', star_star, isAdjoint_iff_repr.1 hA]
  ring

theorem star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]

theorem phasedElement_mul (hθ : ∀ x, ‖θ x‖ = 1) (x x' : X) :
    phasedElement b θ A x x' * θ x' = θ x * b.repr (A (b x')) x := by
  rw [phasedElement, mul_assoc, star_mul_self_of_norm_eq_one (hθ x'), mul_one]

end Phased

/-! ### Weakly coupled matter and links -/

/-- The number of vertices and links of a configuration that are not in the vacuum state. -/
def excitationNumber [Fintype V] [Fintype E] [DecidableEq B] [DecidableEq Z] (y₀ : V → B) (z₀ : Z)
    (x : (V → B) × (E → Z)) : ℕ :=
  (univ.filter fun w ↦ x.1 w ≠ y₀ w).card + (univ.filter fun e ↦ x.2 e ≠ z₀).card

/-- **Weakly coupled matter and links.** The space has the basis `|y, l⟩`, `y` a configuration of
the states `B` of the vertices and `l` one of the states `Z` of the links. After multiplication of
the basis vectors with the phases `θ`, the operator `A_i` acts on the vertices in `S_i` and the
links in `S'_i`, at most `k` in number: it does not change the other labels, and its matrix elements
do not depend on them. The operators are symmetric and have columns with sums of absolute values at
most `v`; every vertex and every link is in at most `n` of the sets. The energies `μ_w` of a vertex
and `φ` of a link are zero in the vacuum state, `y₀(w)` and `z₀`, and at least `Δ` in all other
states. The charge `σ` of the configurations is additive over the excitations and conserved by the
`A_i`. The coupling is weak in the sense that `2 (k + 2) e n v < Δ`, with Euler's number `e`. The
states of the links may be infinite in number. -/
structure IsWeaklyCoupledMatter [AddCommGroup 𝒬] [Fintype ι]
    (b : Module.Basis ((V → B) × (E → Z)) ℂ M) (A : ι → Module.End ℂ M)
    (θ : (V → B) × (E → Z) → ℂ) (S : ι → Finset V) (S' : ι → Finset E) (μ : V → B → ℝ) (φ : Z → ℝ)
    (σ : (V → B) × (E → Z) → 𝒬) (y₀ : V → B) (z₀ : Z) (v Δ : ℝ) (n k : ℕ) : Prop where
  norm_phase : ∀ x, ‖θ x‖ = 1
  fst_eq : ∀ i x x', b.repr (A i (b x')) x ≠ 0 → ∀ w ∉ S i, x.1 w = x'.1 w
  snd_eq : ∀ i x x', b.repr (A i (b x')) x ≠ 0 → ∀ e ∉ S' i, x.2 e = x'.2 e
  update_fst : ∀ i x x', ∀ w ∉ S i, x.1 w = x'.1 w → ∀ a,
    phasedElement b θ (A i) (Function.update x.1 w a, x.2) (Function.update x'.1 w a, x'.2) =
      phasedElement b θ (A i) x x'
  update_snd : ∀ i x x', ∀ e ∉ S' i, x.2 e = x'.2 e → ∀ z,
    phasedElement b θ (A i) (x.1, Function.update x.2 e z) (x'.1, Function.update x'.2 e z) =
      phasedElement b θ (A i) x x'
  charge_eq : ∀ i x x', b.repr (A i (b x')) x ≠ 0 → σ x = σ x'
  charge_add : ∀ x (C : Finset V) (C' : Finset E),
    σ x = σ (C.piecewise x.1 y₀, C'.piecewise x.2 fun _ ↦ z₀) +
      σ (C.piecewise y₀ x.1, C'.piecewise (fun _ ↦ z₀) x.2)
  isAdjoint : ∀ i, IsAdjoint b (A i) (A i)
  isColumnBounded : ∀ i, IsColumnBounded b (A i) v
  mass_vacuum : ∀ w, μ w (y₀ w) = 0
  le_mass : ∀ w a, a ≠ y₀ w → Δ ≤ μ w a
  energy_zero : φ z₀ = 0
  le_energy : ∀ z ≠ z₀, Δ ≤ φ z
  card_le : ∀ i, (S i).card + (S' i).card ≤ k
  card_filter_fst_le : ∀ w, (univ.filter fun i ↦ w ∈ S i).card ≤ n
  card_filter_snd_le : ∀ e, (univ.filter fun i ↦ e ∈ S' i).card ≤ n
  gap_pos : 0 < Δ
  card_pos : 0 < k
  zero_le : 0 ≤ v
  small : 2 * (k + 2) * Real.exp 1 * n * v < Δ

/-! ### The encoding by uniform labels -/

namespace MatterCode

variable {F : Type*} [DecidableEq B] (c : F → Z) (y₀ : V → B) (a₀ : B) (f₀ : F)

/-- The uniform label of a state of a vertex: the vacuum state becomes `a₀`. -/
def relabel (w : V) : B ≃ B := Equiv.swap (y₀ w) a₀

omit [DecidableEq V] in
theorem relabel_symm_apply (w : V) : (relabel y₀ a₀ w).symm a₀ = y₀ w := by
  rw [relabel, Equiv.symm_swap, Equiv.swap_apply_right]

/-- The code of a configuration: a pair of labels on every vertex and on every link, the second of
which is trivial on the vertices and the first on the links. -/
def encode (x : (V → B) × (E → F)) : V ⊕ E → B × F :=
  Sum.elim (fun w ↦ (relabel y₀ a₀ w (x.1 w), f₀)) fun e ↦ (a₀, x.2 e)

/-- The configuration of a code. -/
def decode (l : V ⊕ E → B × F) : (V → B) × (E → Z) :=
  (fun w ↦ (relabel y₀ a₀ w).symm (l (.inl w)).1, fun e ↦ c (l (.inr e)).2)

/-- The label at a site is one that occurs in the code of a configuration. -/
def IsProper (l : V ⊕ E → B × F) : V ⊕ E → Prop :=
  Sum.elim (fun w ↦ (l (.inl w)).2 = f₀) fun e ↦ (l (.inr e)).1 = a₀

variable {c y₀ a₀ f₀}

omit [DecidableEq V] [DecidableEq E] in
theorem decode_encode (x : (V → B) × (E → F)) :
    decode c y₀ a₀ (encode y₀ a₀ f₀ x) = (x.1, fun e ↦ c (x.2 e)) := by
  simp [decode, encode]

omit [DecidableEq V] [DecidableEq E] in
theorem isProper_encode (x : (V → B) × (E → F)) (s : V ⊕ E) :
    IsProper a₀ f₀ (encode y₀ a₀ f₀ x) s := by
  rcases s with w | e <;> simp [IsProper, encode]

omit [DecidableEq V] [DecidableEq E] in
theorem encode_injective : Function.Injective (encode (E := E) y₀ a₀ f₀) := fun x x' h ↦ by
  refine Prod.ext (funext fun w ↦ ?_) (funext fun e ↦ ?_)
  · have h1 := congrFun h (.inl w)
    simp only [encode, Sum.elim_inl, Prod.mk.injEq, and_true] at h1
    exact (relabel y₀ a₀ w).injective h1
  · have h1 := congrFun h (.inr e)
    simp only [encode, Sum.elim_inr, Prod.mk.injEq, true_and] at h1
    exact h1

omit [DecidableEq V] [DecidableEq E] in
/-- A code with proper labels is determined by its configuration. -/
theorem eq_of_decode_eq (hc : Function.Injective c) {l l' : V ⊕ E → B × F}
    (h : decode c y₀ a₀ l = decode c y₀ a₀ l') {s : V ⊕ E} (h1 : IsProper a₀ f₀ l s)
    (h2 : IsProper a₀ f₀ l' s) : l s = l' s := by
  rcases s with w | e
  · refine Prod.ext ?_ (Eq.trans h1 (Eq.symm h2))
    exact (relabel y₀ a₀ w).symm.injective (congrFun (congrArg Prod.fst h) w)
  · exact Prod.ext (Eq.trans h1 (Eq.symm h2)) (hc (congrFun (congrArg Prod.snd h) e))

omit [DecidableEq V] [DecidableEq E] in
theorem exists_encode_eq {l : V ⊕ E → B × F} (h : ∀ s, IsProper a₀ f₀ l s) :
    ∃ x, encode y₀ a₀ f₀ x = l := by
  refine ⟨(fun w ↦ (relabel y₀ a₀ w).symm (l (.inl w)).1, fun e ↦ (l (.inr e)).2),
    funext fun s ↦ ?_⟩
  rcases s with w | e
  · have h1 : (l (.inl w)).2 = f₀ := h (.inl w)
    simp [encode, ← h1]
  · have h1 : (l (.inr e)).1 = a₀ := h (.inr e)
    simp [encode, ← h1]

theorem decode_update_inl (l : V ⊕ E → B × F) (w : V) (p : B × F) :
    decode c y₀ a₀ (Function.update l (.inl w) p) =
      (Function.update (decode c y₀ a₀ l).1 w ((relabel y₀ a₀ w).symm p.1),
        (decode c y₀ a₀ l).2) := by
  refine Prod.ext (funext fun w' ↦ ?_) (funext fun e ↦ ?_)
  · by_cases h : w' = w
    · subst h
      simp [decode]
    · simp [decode, h]
  · simp [decode]

theorem decode_update_inr (l : V ⊕ E → B × F) (e : E) (p : B × F) :
    decode c y₀ a₀ (Function.update l (.inr e) p) =
      ((decode c y₀ a₀ l).1, Function.update (decode c y₀ a₀ l).2 e (c p.2)) := by
  refine Prod.ext (funext fun w' ↦ ?_) (funext fun e' ↦ ?_)
  · simp [decode]
  · by_cases h : e' = e
    · subst h
      simp [decode]
    · simp [decode, h]

omit [DecidableEq B] in
theorem isProper_update_of_ne {l : V ⊕ E → B × F} {s s' : V ⊕ E} (h : s ≠ s') (p : B × F) :
    IsProper a₀ f₀ (Function.update l s' p) s ↔ IsProper a₀ f₀ l s := by
  rcases s with w | e <;> simp only [IsProper, Sum.elim_inl, Sum.elim_inr,
    Function.update_of_ne h]

section Restrict

variable [Zero (B × F)] (h0 : (0 : B × F) = (a₀, f₀))

include h0

omit [DecidableEq B] in
theorem isProper_restrict (A : Finset (V ⊕ E)) (l : V ⊕ E → B × F) (s : V ⊕ E) :
    IsProper a₀ f₀ (restrict A l) s ↔ (s ∈ A → IsProper a₀ f₀ l s) := by
  rcases s with w | e <;> simp only [IsProper, Sum.elim_inl, Sum.elim_inr, restrict_apply] <;>
    split_ifs with h <;> simp [h, h0]

theorem decode_restrict (A : Finset (V ⊕ E)) (l : V ⊕ E → B × F) :
    decode c y₀ a₀ (restrict A l) = (A.toLeft.piecewise (decode c y₀ a₀ l).1 y₀,
      A.toRight.piecewise (decode c y₀ a₀ l).2 fun _ ↦ c f₀) := by
  refine Prod.ext (funext fun w ↦ ?_) (funext fun e ↦ ?_)
  · by_cases h : (.inl w : V ⊕ E) ∈ A
    · simp [decode, restrict_apply, h, Finset.piecewise]
    · simp [decode, restrict_apply, h, Finset.piecewise, h0, relabel_symm_apply]
  · by_cases h : (.inr e : V ⊕ E) ∈ A
    · simp [decode, restrict_apply, h, Finset.piecewise]
    · simp [decode, restrict_apply, h, Finset.piecewise, h0]

theorem decode_restrict_compl [Fintype V] [Fintype E] (A : Finset (V ⊕ E)) (l : V ⊕ E → B × F) :
    decode c y₀ a₀ (restrict Aᶜ l) = (A.toLeft.piecewise y₀ (decode c y₀ a₀ l).1,
      A.toRight.piecewise (fun _ ↦ c f₀) (decode c y₀ a₀ l).2) := by
  rw [decode_restrict h0]
  refine Prod.ext (funext fun w ↦ ?_) (funext fun e ↦ ?_)
  · by_cases h : (.inl w : V ⊕ E) ∈ A <;> simp [h, Finset.piecewise]
  · by_cases h : (.inr e : V ⊕ E) ∈ A <;> simp [h, Finset.piecewise]

end Restrict

open Classical in
/-- **The kernel of a term in the uniform labels**: the matrix element of the configurations, if the
codes agree outside `S` and have proper labels in `S`, and zero otherwise. -/
def codeKernel (c : F → Z) (y₀ : V → B) (a₀ : B) (f₀ : F)
    (K : (V → B) × (E → Z) → (V → B) × (E → Z) → ℂ) (S : Finset (V ⊕ E))
    (l l' : V ⊕ E → B × F) : ℂ :=
  if (∀ s ∉ S, l s = l' s) ∧ ∀ s ∈ S, IsProper a₀ f₀ l s ∧ IsProper a₀ f₀ l' s then
    K (decode c y₀ a₀ l) (decode c y₀ a₀ l') else 0

omit [DecidableEq V] [DecidableEq E] in
theorem codeKernel_ne_zero {K : (V → B) × (E → Z) → (V → B) × (E → Z) → ℂ} {S : Finset (V ⊕ E)}
    {l l' : V ⊕ E → B × F} (h : codeKernel c y₀ a₀ f₀ K S l l' ≠ 0) :
    (∀ s ∉ S, l s = l' s) ∧ (∀ s ∈ S, IsProper a₀ f₀ l s ∧ IsProper a₀ f₀ l' s) ∧
      K (decode c y₀ a₀ l) (decode c y₀ a₀ l') ≠ 0 := by
  rw [codeKernel] at h
  split_ifs at h with h1
  · exact ⟨h1.1, h1.2, h⟩
  · exact absurd rfl h

omit [DecidableEq V] [DecidableEq E] in
/-- The proper sites are conserved. -/
theorem isProper_iff_of_codeKernel_ne_zero {K : (V → B) × (E → Z) → (V → B) × (E → Z) → ℂ}
    {S : Finset (V ⊕ E)} {l l' : V ⊕ E → B × F} (h : codeKernel c y₀ a₀ f₀ K S l l' ≠ 0)
    (s : V ⊕ E) : IsProper a₀ f₀ l s ↔ IsProper a₀ f₀ l' s := by
  obtain ⟨h1, h2, -⟩ := codeKernel_ne_zero h
  by_cases hs : s ∈ S
  · exact iff_of_true (h2 s hs).1 (h2 s hs).2
  · rcases s with w | e <;> simp only [IsProper, Sum.elim_inl, Sum.elim_inr, h1 _ hs]

/-- **The kernel of a term in the uniform labels is local.** -/
theorem isLocalKernel_codeKernel [Fintype V] [Fintype E] [Fintype B] [Fintype F]
    (hc : Function.Injective c) {K : (V → B) × (E → Z) → (V → B) × (E → Z) → ℂ} {S : Finset V}
    {S' : Finset E} {v : ℝ}
    (h1 : ∀ x x', ∀ w ∉ S, x.1 w = x'.1 w → ∀ a,
      K (Function.update x.1 w a, x.2) (Function.update x'.1 w a, x'.2) = K x x')
    (h2 : ∀ x x', ∀ e ∉ S', x.2 e = x'.2 e → ∀ z,
      K (x.1, Function.update x.2 e z) (x'.1, Function.update x'.2 e z) = K x x')
    (hv : ∀ (P : Finset ((V → B) × (E → Z))) x', ∑ x ∈ P, ‖K x x'‖ ≤ v) :
    IsLocalKernel (codeKernel c y₀ a₀ f₀ K (S.disjSum S')) (S.disjSum S') v where
  eq_of_ne_zero l l' h := (codeKernel_ne_zero h).1
  update l l' s hs hl p := by
    have h3 : ((∀ s' ∉ S.disjSum S', Function.update l s p s' = Function.update l' s p s') ∧
        ∀ s' ∈ S.disjSum S', IsProper a₀ f₀ (Function.update l s p) s' ∧
          IsProper a₀ f₀ (Function.update l' s p) s') ↔
        (∀ s' ∉ S.disjSum S', l s' = l' s') ∧
          ∀ s' ∈ S.disjSum S', IsProper a₀ f₀ l s' ∧ IsProper a₀ f₀ l' s' := by
      refine and_congr (forall₂_congr fun s' _ ↦ ?_) (forall₂_congr fun s' hs' ↦ ?_)
      · by_cases h : s' = s
        · subst h
          simp [hl]
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      · have h : s' ≠ s := fun h ↦ hs (h ▸ hs')
        rw [isProper_update_of_ne h, isProper_update_of_ne h]
    have h4 : K (decode c y₀ a₀ (Function.update l s p)) (decode c y₀ a₀ (Function.update l' s p)) =
        K (decode c y₀ a₀ l) (decode c y₀ a₀ l') := by
      rcases s with w | e
      · rw [decode_update_inl, decode_update_inl]
        exact h1 _ _ w (fun h ↦ hs (inl_mem_disjSum.2 h)) (by simp only [decode, hl]) _
      · rw [decode_update_inr, decode_update_inr]
        exact h2 _ _ e (fun h ↦ hs (inr_mem_disjSum.2 h)) (by simp only [decode, hl]) _
    unfold codeKernel
    split_ifs with h5 h6 h6
    · exact h4
    · exact absurd (h3.1 h5) h6
    · exact absurd (h3.2 h6) h5
    · rfl
  sum_le l' := by
    classical
    set T : Finset (V ⊕ E → B × F) := univ.filter fun l ↦
      codeKernel c y₀ a₀ f₀ K (S.disjSum S') l l' ≠ 0 with hT
    have h3 : Set.InjOn (decode c y₀ a₀) (T : Set (V ⊕ E → B × F)) := fun l₁ hl₁ l₂ hl₂ h ↦ by
      obtain ⟨h4, h5, -⟩ := codeKernel_ne_zero (mem_filter.1 (mem_coe.1 hl₁)).2
      obtain ⟨h6, h7, -⟩ := codeKernel_ne_zero (mem_filter.1 (mem_coe.1 hl₂)).2
      funext s
      by_cases hs : s ∈ S.disjSum S'
      · exact eq_of_decode_eq hc h (h5 s hs).1 (h7 s hs).1
      · rw [h4 s hs, h6 s hs]
    calc ∑ l, ‖codeKernel c y₀ a₀ f₀ K (S.disjSum S') l l'‖
        = ∑ l ∈ T, ‖codeKernel c y₀ a₀ f₀ K (S.disjSum S') l l'‖ := by
          refine (sum_subset (subset_univ _) fun l _ hl ↦ ?_).symm
          rw [norm_eq_zero]
          by_contra h
          exact hl (mem_filter.2 ⟨mem_univ _, h⟩)
      _ = ∑ l ∈ T, ‖K (decode c y₀ a₀ l) (decode c y₀ a₀ l')‖ := by
          refine sum_congr rfl fun l hl ↦ ?_
          obtain ⟨h4, h5, -⟩ := codeKernel_ne_zero (mem_filter.1 hl).2
          rw [codeKernel, ite_eq_left ⟨h4, h5⟩]
      _ = ∑ x ∈ T.image (decode c y₀ a₀), ‖K x (decode c y₀ a₀ l')‖ :=
          (sum_image (f := fun x ↦ ‖K x (decode c y₀ a₀ l')‖) h3).symm
      _ ≤ v := hv _ _

omit [DecidableEq V] [DecidableEq E] in
/-- The kernel of a term between the codes of two configurations. -/
theorem codeKernel_encode {K : (V → B) × (E → Z) → (V → B) × (E → Z) → ℂ} {S : Finset V}
    {S' : Finset E} (hc : Function.Injective c)
    (h1 : ∀ x x', K x x' ≠ 0 → ∀ w ∉ S, x.1 w = x'.1 w)
    (h2 : ∀ x x', K x x' ≠ 0 → ∀ e ∉ S', x.2 e = x'.2 e) (x x' : (V → B) × (E → F)) :
    codeKernel c y₀ a₀ f₀ K (S.disjSum S') (encode y₀ a₀ f₀ x) (encode y₀ a₀ f₀ x') =
      K (x.1, fun e ↦ c (x.2 e)) (x'.1, fun e ↦ c (x'.2 e)) := by
  rw [codeKernel, decode_encode, decode_encode]
  split_ifs with h
  · rfl
  · by_contra h3
    have h3 := Ne.symm h3
    refine h ⟨fun s hs ↦ ?_, fun s _ ↦ ⟨isProper_encode x s, isProper_encode x' s⟩⟩
    rcases s with w | e
    · have h4 := h1 _ _ h3 w fun h ↦ hs (inl_mem_disjSum.2 h)
      dsimp only at h4
      simp only [encode, Sum.elim_inl, h4]
    · have h4 := hc (h2 _ _ h3 e fun h ↦ hs (inr_mem_disjSum.2 h))
      simp only [encode, Sum.elim_inr, h4]

omit [DecidableEq V] [DecidableEq E] in
theorem star_codeKernel {K : (V → B) × (E → Z) → (V → B) × (E → Z) → ℂ} {S : Finset (V ⊕ E)}
    (hK : ∀ x x', star (K x x') = K x' x) (l l' : V ⊕ E → B × F) :
    codeKernel c y₀ a₀ f₀ K S l l' = star (codeKernel c y₀ a₀ f₀ K S l' l) := by
  have h : ((∀ s ∉ S, l s = l' s) ∧ ∀ s ∈ S, IsProper a₀ f₀ l s ∧ IsProper a₀ f₀ l' s) ↔
      (∀ s ∉ S, l' s = l s) ∧ ∀ s ∈ S, IsProper a₀ f₀ l' s ∧ IsProper a₀ f₀ l s :=
    and_congr (forall₂_congr fun _ _ ↦ eq_comm) (forall₂_congr fun _ _ ↦ and_comm)
  unfold codeKernel
  split_ifs with h1 h2 h2
  · exact (hK _ _).symm
  · exact absurd (h.1 h1) h2
  · exact absurd (h.2 h2) h1
  · exact (star_zero ℂ).symm

/-- A sum over the codes of a function that vanishes unless all labels are proper. -/
theorem sum_eq_sum_encode [Fintype V] [Fintype E] [Fintype B] [Fintype F] {R : Type*}
    [AddCommMonoid R] (f : (V ⊕ E → B × F) → R)
    (hf : ∀ l, f l ≠ 0 → ∀ s, IsProper a₀ f₀ l s) : ∑ l, f l = ∑ x, f (encode y₀ a₀ f₀ x) := by
  classical
  rw [← sum_image (f := f) (s := univ) (g := encode (E := E) y₀ a₀ f₀)
    fun x _ x' _ h ↦ encode_injective h]
  refine (sum_subset (subset_univ _) fun l _ hl ↦ ?_).symm
  by_contra h
  obtain ⟨x, rfl⟩ := exists_encode_eq (y₀ := y₀) (hf l h)
  exact hl (mem_image_of_mem _ (mem_univ x))

end MatterCode

/-! ### The ground state on finitely many labels -/

namespace IsWeaklyCoupledMatter

open MatterCode

variable [Fintype V] [Fintype E] [Fintype B] [DecidableEq B] [DecidableEq Z] [AddCommGroup 𝒬]
  [Fintype ι] {b : Module.Basis ((V → B) × (E → Z)) ℂ M} {A : ι → Module.End ℂ M}
  {θ : (V → B) × (E → Z) → ℂ} {S : ι → Finset V} {S' : ι → Finset E} {μ : V → B → ℝ} {φ : Z → ℝ}
  {σ : (V → B) × (E → Z) → 𝒬} {y₀ : V → B} {z₀ : Z} {v Δ : ℝ} {n k : ℕ}

omit [Fintype V] [Fintype E] [Fintype B] [DecidableEq B] [DecidableEq Z] in
theorem fst_eq_of_phasedElement (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) (i : ι)
    (x x' : (V → B) × (E → Z)) (hx : phasedElement b θ (A i) x x' ≠ 0) :
    ∀ w ∉ S i, x.1 w = x'.1 w :=
  h.fst_eq i x x' (phasedElement_ne_zero hx)

omit [Fintype V] [Fintype E] [Fintype B] [DecidableEq B] [DecidableEq Z] in
theorem snd_eq_of_phasedElement (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) (i : ι)
    (x x' : (V → B) × (E → Z)) (hx : phasedElement b θ (A i) x x' ≠ 0) :
    ∀ e ∉ S' i, x.2 e = x'.2 e :=
  h.snd_eq i x x' (phasedElement_ne_zero hx)

omit [Fintype B] in
/-- The energy of a configuration is at least `Δ` times the number of excitations. -/
theorem mul_excitationNumber_le (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k)
    (x : (V → B) × (E → Z)) :
    Δ * excitationNumber y₀ z₀ x ≤ ∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e) := by
  rw [excitationNumber, Nat.cast_add, mul_add]
  refine add_le_add ?_ ?_
  · rw [mul_comm, ← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun w ↦ μ w (x.1 w)) _ fun w hw ↦
      h.le_mass w _ (mem_filter.1 hw).2).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ ↦ ?_)
    by_cases hw : x.1 w = y₀ w
    · rw [hw, h.mass_vacuum]
    · exact h.gap_pos.le.trans (h.le_mass w _ hw)
  · rw [mul_comm, ← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun e ↦ φ (x.2 e)) _ fun e he ↦
      h.le_energy _ (mem_filter.1 he).2).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ ↦ ?_)
    by_cases he : x.2 e = z₀
    · rw [he, h.energy_zero]
    · exact h.gap_pos.le.trans (h.le_energy _ he)

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
/-- The number of excited sites of a code with proper labels. -/
theorem size_eq_excitationNumber {F : Type*} [DecidableEq F] {c : F → Z}
    (hc : Function.Injective c) {a₀ : B} {f₀ : F} (hf₀ : c f₀ = z₀) [Zero (B × F)]
    (h0 : (0 : B × F) = (a₀, f₀)) {l : V ⊕ E → B × F} (hl : ∀ s, IsProper a₀ f₀ l s) :
    size l = excitationNumber y₀ z₀ (decode c y₀ a₀ l) := by
  obtain ⟨x, rfl⟩ := exists_encode_eq (y₀ := y₀) hl
  have h1 : ∀ w, encode y₀ a₀ f₀ x (.inl w) ≠ 0 ↔ x.1 w ≠ y₀ w := fun w ↦ by
    rw [h0, encode, Sum.elim_inl, Ne, Prod.mk.injEq, and_iff_left rfl, relabel,
      Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have h2 : ∀ e, encode y₀ a₀ f₀ x (.inr e) ≠ 0 ↔ c (x.2 e) ≠ z₀ := fun e ↦ by
    rw [h0, encode, Sum.elim_inr, Ne, Prod.mk.injEq, and_iff_right rfl, ← hf₀, hc.ne_iff]
  rw [decode_encode, size, excitationNumber, excited, card_filter, card_filter, card_filter,
    Fintype.sum_sum_type]
  simp only [h1, h2]

open Classical in
/-- The charge of a code: the sites with labels that are not proper, and the charge of the
configuration. -/
def codeCharge {F : Type*} (σ : (V → B) × (E → Z) → 𝒬) (c : F → Z) (y₀ : V → B) (a₀ : B) (f₀ : F)
    (l : V ⊕ E → B × F) : (V ⊕ E → ℤ) × 𝒬 :=
  (fun s ↦ if IsProper a₀ f₀ l s then 0 else 1, σ (decode c y₀ a₀ l))

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype B] [DecidableEq Z]
  [AddCommGroup 𝒬] in
theorem codeCharge_eq_zero_iff {F : Type*} {c : F → Z} {a₀ : B} {f₀ : F} {l : V ⊕ E → B × F}
    {q : 𝒬} : codeCharge σ c y₀ a₀ f₀ l = (0, q) ↔
      (∀ s, IsProper a₀ f₀ l s) ∧ σ (decode c y₀ a₀ l) = q := by
  rw [codeCharge, Prod.mk.injEq, funext_iff]
  refine and_congr (forall_congr' fun s ↦ ?_) Iff.rfl
  by_cases h : IsProper a₀ f₀ l s <;> simp [h]

omit [Fintype B] [DecidableEq Z] in
/-- The charge of a code is additive over the excitations. -/
theorem codeCharge_add (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) {F : Type*}
    {c : F → Z} {a₀ : B} {f₀ : F} (hf₀ : c f₀ = z₀) [Zero (B × F)] (h0 : (0 : B × F) = (a₀, f₀))
    (l : V ⊕ E → B × F) (T : Finset (V ⊕ E)) : codeCharge σ c y₀ a₀ f₀ l =
      codeCharge σ c y₀ a₀ f₀ (restrict T l) + codeCharge σ c y₀ a₀ f₀ (restrict Tᶜ l) := by
  refine Prod.ext (funext fun s ↦ ?_) ?_
  · have h1 := isProper_restrict h0 T l s
    have h2 := isProper_restrict h0 Tᶜ l s
    rw [mem_compl] at h2
    simp only [codeCharge, Prod.mk_add_mk, Pi.add_apply]
    split_ifs <;> first | rfl | (exfalso; tauto)
  · simp only [codeCharge, Prod.mk_add_mk]
    rw [decode_restrict_compl h0, decode_restrict h0, hf₀]
    exact h.charge_add _ _ _

omit [Fintype V] [Fintype E] [Fintype B] [DecidableEq Z] in
/-- The charge of a code is conserved. -/
theorem codeCharge_eq_of_codeKernel (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k)
    {F : Type*} {c : F → Z} {a₀ : B} {f₀ : F} (i : ι) {l l' : V ⊕ E → B × F}
    (hl : codeKernel c y₀ a₀ f₀ (phasedElement b θ (A i)) ((S i).disjSum (S' i)) l l' ≠ 0) :
    codeCharge σ c y₀ a₀ f₀ l = codeCharge σ c y₀ a₀ f₀ l' := by
  refine Prod.ext (funext fun s ↦ ?_)
    (h.charge_eq i _ _ (phasedElement_ne_zero (codeKernel_ne_zero hl).2.2))
  have h1 := isProper_iff_of_codeKernel_ne_zero hl s
  simp only [codeCharge]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- **The weakly coupled system in the uniform labels.** -/
theorem isClusterSystem (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) {F : Type*}
    [Fintype F] [DecidableEq F] {c : F → Z} (hc : Function.Injective c) {a₀ : B} {f₀ : F}
    (hf₀ : c f₀ = z₀) [Zero (B × F)] (h0 : (0 : B × F) = (a₀, f₀)) :
    IsClusterSystem (fun l : V ⊕ E → B × F ↦ ∑ w, μ w ((decode c y₀ a₀ l).1 w) +
        ∑ e, φ ((decode c y₀ a₀ l).2 e))
      (fun i ↦ ofKernel (codeKernel c y₀ a₀ f₀ (phasedElement b θ (A i)) ((S i).disjSum (S' i))))
      (fun i ↦ (S i).disjSum (S' i)) (fun l ↦ codeCharge σ c y₀ a₀ f₀ l = 0) v Δ n k where
  add l T _ := by
    rw [decode_restrict h0, decode_restrict_compl h0, hf₀, add_add_add_comm, ← sum_add_distrib,
      ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w ∈ T.toLeft <;> simp [hw, h.mass_vacuum]
    · refine sum_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ T.toRight <;> simp [he, h.energy_zero]
  isLocalTerm i := (isLocalKernel_codeKernel hc (h.update_fst i) (h.update_snd i) fun P x' ↦ by
    refine le_trans (le_of_eq (sum_congr rfl fun x _ ↦ norm_phasedElement h.norm_phase x x'))
      ((sum_le_normOne (b := b) (A i (b x')) P).trans (h.isColumnBounded i x'))).isLocalTerm
  card_le i := by
    rw [card_disjSum]
    exact h.card_le i
  card_filter_le s := by
    rcases s with w | e
    · simpa only [inl_mem_disjSum] using h.card_filter_fst_le w
    · simpa only [inr_mem_disjSum] using h.card_filter_snd_le e
  neutral_zero := by
    have h1 := h.codeCharge_add hf₀ h0 0 ∅
    have h2 : ∀ T : Finset (V ⊕ E), restrict T (0 : V ⊕ E → B × F) = 0 := fun T ↦
      funext fun s ↦ by rw [restrict_apply, Pi.zero_apply, ite_self]
    rwa [h2, h2, left_eq_add] at h1
  neutral_add l T _ h1 h2 := by rw [h.codeCharge_add hf₀ h0 l T, h1, h2, add_zero]
  neutral_map i f hf l hl := by
    rw [ofKernel_apply] at hl
    obtain ⟨l', _, h1⟩ := exists_ne_zero_of_sum_ne_zero hl
    rw [h.codeCharge_eq_of_codeKernel i (left_ne_zero_of_mul h1)]
    exact hf l' (right_ne_zero_of_mul h1)
  mul_size_le l hl := by
    rw [size_eq_excitationNumber hc hf₀ h0 (codeCharge_eq_zero_iff.1 hl).1]
    exact h.mul_excitationNumber_le _
  gap_pos := h.gap_pos
  card_pos := h.card_pos
  zero_le := h.zero_le
  small := h.small

/-- **The ground state and the energies of the sectors** on the configurations with states of the
links in a finite set `F` containing the vacuum: there are a vector `Ω` of charge zero, with the
vacuum component one, and a real `E₁` such that `Ω` is an eigenvector of the compression of
`H = d + Σ_i A_i` with the eigenvalue `E₁`, and the energy of the vectors of charge `q` orthogonal
to `Ω` is at least `E₁ + κ` for every lower bound `κ` of
`Σ_w μ_w(y_w) + Σ_e φ(l_e) - 2 e n v |x|` over the configurations `x = (y, l)` of charge `q` other
than the vacuum, `|x|` the number of excitations. -/
theorem exists_groundState [Nonempty B] (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k)
    {d : (V → B) × (E → Z) → ℝ} {c₀ : ℝ}
    (hd : ∀ x, d x = c₀ + (∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e))) {F : Finset Z} (hF : z₀ ∈ F) :
    ∃ (Ω : M) (E₁ : ℝ), b.repr Ω (y₀, fun _ ↦ z₀) = 1 ∧
      (∀ x, b.repr Ω x ≠ 0 → (∀ e, x.2 e ∈ F) ∧ σ x = 0) ∧
      (∀ y, (∀ x, b.repr y x ≠ 0 → ∀ e, x.2 e ∈ F) →
        basisInner b y ((diagOp b d + ∑ i, A i) Ω) = E₁ * basisInner b y Ω) ∧
      ∀ (q : 𝒬) (κ : ℝ), (∀ x : (V → B) × (E → Z), (∀ e, x.2 e ∈ F) → x ≠ (y₀, fun _ ↦ z₀) →
          σ x = q → κ ≤ ∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e) -
            2 * Real.exp 1 * n * v * excitationNumber y₀ z₀ x) →
        ∀ y, (∀ x, b.repr y x ≠ 0 → (∀ e, x.2 e ∈ F) ∧ σ x = q) → basisInner b Ω y = 0 →
          (E₁ + κ) * (basisInner b y y).re ≤
            (basisInner b y ((diagOp b d + ∑ i, A i) y)).re := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty B›
  let f₀ : F := ⟨z₀, hF⟩
  let _ : Zero (B × F) := ⟨(a₀, f₀)⟩
  have h0 : (0 : B × F) = (a₀, f₀) := rfl
  let c : F → Z := Subtype.val
  have hc : Function.Injective c := Subtype.val_injective
  have hcs := h.isClusterSystem hc (f₀ := f₀) rfl h0
  have hstar : ∀ i l l', codeKernel c y₀ a₀ f₀ (phasedElement b θ (A i)) ((S i).disjSum (S' i)) l l'
      = star (codeKernel c y₀ a₀ f₀ (phasedElement b θ (A i)) ((S i).disjSum (S' i)) l' l) :=
    fun i ↦ star_codeKernel fun x x' ↦ star_phasedElement (h.isAdjoint i) x x'
  obtain ⟨Ω₀, E₀, hΩ0, hΩσ, hΩe, hgap⟩ := hcs.exists_groundState hstar
    (fun l T _ ↦ h.codeCharge_add rfl h0 l T) fun i l l' hl ↦ h.codeCharge_eq_of_codeKernel i hl
  set ν : (V ⊕ E → B × F) → ℝ := fun l ↦ ∑ w, μ w ((decode c y₀ a₀ l).1 w) +
    ∑ e, φ ((decode c y₀ a₀ l).2 e) with hν
  set K : ι → (V ⊕ E → B × F) → (V ⊕ E → B × F) → ℂ := fun i ↦
    codeKernel c y₀ a₀ f₀ (phasedElement b θ (A i)) ((S i).disjSum (S' i)) with hK
  -- the embedding of the configurations
  let j : (V → B) × (E → F) ↪ (V → B) × (E → Z) := ⟨fun x ↦ (x.1, fun e ↦ c (x.2 e)),
    fun x x' hx ↦ Prod.ext (Prod.ext_iff.1 hx).1
      (funext fun e ↦ hc (congrFun (Prod.ext_iff.1 hx).2 e))⟩
  have hj : ∀ x, decode c y₀ a₀ (encode y₀ a₀ f₀ x) = j x := decode_encode
  have hrange : ∀ x : (V → B) × (E → Z), (∀ e, x.2 e ∈ F) → x ∈ Set.range j := fun x hx ↦
    ⟨(x.1, fun e ↦ ⟨x.2 e, hx e⟩), rfl⟩
  -- the function of a vector
  let u : M → (V ⊕ E → B × F) → ℂ := fun y l ↦
    if ∀ s, IsProper a₀ f₀ l s then θ (decode c y₀ a₀ l) * b.repr y (decode c y₀ a₀ l) else 0
  have hu : ∀ y x, u y (encode y₀ a₀ f₀ x) = θ (j x) * b.repr y (j x) := fun y x ↦ by
    simp only [u, isProper_encode, implies_true, ite_true, hj]
  have hu0 : ∀ y l, u y l ≠ 0 → ∀ s, IsProper a₀ f₀ l s := fun y l hl ↦
    by_contra fun h1 ↦ hl (ite_eq_right h1)
  have hθ : ∀ x, star (θ x) * θ x = 1 := fun x ↦ star_mul_self_of_norm_eq_one (h.norm_phase x)
  have hinner : ∀ y, (∀ x, b.repr y x ≠ 0 → ∀ e, x.2 e ∈ F) → ∀ (y' : M)
      (g : (V ⊕ E → B × F) → ℂ), (∀ x, g (encode y₀ a₀ f₀ x) = θ (j x) * b.repr y' (j x)) →
        basisInner b y y' = ∑ l, star (u y l) * g l := fun y hy y' g hg ↦ by
    rw [basisInner_eq_sum_of_range (b := b) j (fun x hx ↦ hrange x (hy x hx)),
      sum_eq_sum_encode (y₀ := y₀) _ fun l hl ↦ hu0 y l fun h1 ↦ hl (by
        rw [h1, star_zero, zero_mul])]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hu, hg, star_mul']
    linear_combination (-(star (b.repr y (j x)) * b.repr y' (j x))) * hθ (j x)
  -- the Hamiltonian
  have hH : ∀ y, (∀ x, b.repr y x ≠ 0 → ∀ e, x.2 e ∈ F) → ∀ x,
      (c₀ : ℂ) * u y (encode y₀ a₀ f₀ x) + (ν (encode y₀ a₀ f₀ x) * u y (encode y₀ a₀ f₀ x) +
        ∑ i, ∑ l', K i (encode y₀ a₀ f₀ x) l' * u y l') =
          θ (j x) * b.repr ((diagOp b d + ∑ i, A i) y) (j x) := fun y hy x ↦ by
    rw [LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, Finsupp.add_apply,
      Finsupp.finsetSum_apply, repr_diagOp, hd, mul_add, mul_sum]
    have h1 : ∀ i, ∑ l', K i (encode y₀ a₀ f₀ x) l' * u y l' =
        θ (j x) * b.repr (A i y) (j x) := fun i ↦ by
      rw [sum_eq_sum_encode (y₀ := y₀) _ fun l hl ↦ hu0 y l (right_ne_zero_of_mul hl),
        repr_map_of_range (b := b) j (fun x hx ↦ hrange x (hy x hx)), mul_sum]
      refine sum_congr rfl fun x' _ ↦ ?_
      have h2 : K i (encode y₀ a₀ f₀ x) (encode y₀ a₀ f₀ x') =
          phasedElement b θ (A i) (j x) (j x') :=
        codeKernel_encode hc (h.fst_eq_of_phasedElement i) (h.snd_eq_of_phasedElement i) x x'
      rw [h2, hu, ← mul_assoc, phasedElement_mul h.norm_phase, mul_assoc]
    rw [sum_congr rfl fun i _ ↦ h1 i, hu, ← add_assoc]
    congr 1
    simp only [hν, hj]
    push_cast
    ring
  -- the vector
  set t : ℂ := θ (y₀, fun _ ↦ z₀) with ht
  set Ω : M := ∑ x, (t * (star (θ (j x)) * Ω₀ (encode y₀ a₀ f₀ x))) • b (j x) with hΩ
  have hΩr : ∀ x, b.repr Ω (j x) = t * (star (θ (j x)) * Ω₀ (encode y₀ a₀ f₀ x)) := fun x ↦ by
    rw [hΩ, map_sum, Finsupp.finsetSum_apply, sum_eq_single x]
    · simp
    · intro x' _ hx
      rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
      exact fun h1 ↦ hx (j.injective h1).symm
    · exact fun h1 ↦ absurd (mem_univ _) h1
  have hΩx : ∀ x, b.repr Ω x ≠ 0 → x ∈ Set.range j := fun x hx ↦ by
    rw [hΩ, map_sum, Finsupp.finsetSum_apply] at hx
    obtain ⟨x', _, h1⟩ := exists_ne_zero_of_sum_ne_zero hx
    refine ⟨x', ?_⟩
    by_contra h2
    refine h1 ?_
    rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm h2), smul_zero]
  have hΩF : ∀ x, b.repr Ω x ≠ 0 → ∀ e, x.2 e ∈ F := fun x hx e ↦ by
    obtain ⟨x', rfl⟩ := hΩx x hx
    exact (x'.2 e).2
  have hΩs : ∀ l, Ω₀ l ≠ 0 → (∀ s, IsProper a₀ f₀ l s) ∧ σ (decode c y₀ a₀ l) = 0 := fun l hl ↦
    codeCharge_eq_zero_iff.1 (hΩσ l hl)
  have hΩu : ∀ l, u Ω l = t * Ω₀ l := fun l ↦ by
    by_cases hl : ∀ s, IsProper a₀ f₀ l s
    · obtain ⟨x, rfl⟩ := exists_encode_eq (y₀ := y₀) hl
      rw [hu, hΩr]
      linear_combination (t * Ω₀ (encode y₀ a₀ f₀ x)) * hθ (j x)
    · have h1 : Ω₀ l = 0 := by_contra fun h1 ↦ hl (hΩs l h1).1
      rw [h1, mul_zero]
      exact ite_eq_right hl
  have henc : encode y₀ a₀ f₀ (y₀, fun _ ↦ f₀) = (0 : V ⊕ E → B × F) := funext fun s ↦ by
    rcases s with w | e
    · simp [encode, relabel, h0]
    · simp [encode, h0]
  have hvac : j (y₀, fun _ ↦ f₀) = (y₀, fun _ ↦ z₀) := rfl
  refine ⟨Ω, c₀ + E₀, ?_, fun x hx ↦ ⟨hΩF x hx, ?_⟩, fun y hy ↦ ?_, fun q κ hκ y hy hy0 ↦ ?_⟩
  · rw [← hvac, hΩr, henc, hΩ0, mul_one, hvac, mul_comm]
    exact hθ _
  · obtain ⟨x, rfl⟩ := hΩx x hx
    rw [hΩr] at hx
    have h1 := (hΩs _ (right_ne_zero_of_mul (right_ne_zero_of_mul hx))).2
    rwa [hj] at h1
  · rw [hinner y hy _ (fun l ↦ ((c₀ + E₀ : ℝ) : ℂ) * u Ω l) fun x ↦ ?_,
      hinner y hy Ω (u Ω) (hu Ω), mul_sum]
    · refine sum_congr rfl fun l _ ↦ ?_
      ring
    · rw [← hH Ω hΩF x]
      simp only [hΩu, mul_left_comm _ t, ← mul_sum]
      have h1 := hΩe (encode y₀ a₀ f₀ x)
      push_cast
      linear_combination (-t) * h1
  · have hyF := fun x hx ↦ (hy x hx).1
    have h1 := hgap (0, q) κ (fun l hl hq ↦ by
        obtain ⟨h1, h2⟩ := codeCharge_eq_zero_iff.1 hq
        rw [size_eq_excitationNumber hc rfl h0 h1]
        refine hκ _ (fun e ↦ (l (.inr e)).2.2) (fun h3 ↦ hl ?_) h2
        rw [← henc]
        refine funext fun s ↦ eq_of_decode_eq (y₀ := y₀) hc ?_ (h1 s) (isProper_encode _ s)
        rw [h3, hj, hvac])
      (u y) (fun l hl ↦ codeCharge_eq_zero_iff.2 ⟨hu0 y l hl, ?_⟩) ?_
    · have h2 : (basisInner b y y).re = ∑ l, ‖u y l‖ ^ 2 := by
        rw [hinner y hyF y (u y) (hu y), Complex.re_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have h3 : (basisInner b y ((diagOp b d + ∑ i, A i) y)).re = c₀ * (basisInner b y y).re +
          (∑ l, star (u y l) * (ν l * u y l + ∑ i, ∑ l', K i l l' * u y l')).re := by
        rw [← Complex.re_ofReal_mul, ← Complex.add_re, hinner y hyF _ (fun l ↦ (c₀ : ℂ) * u y l +
            (ν l * u y l + ∑ i, ∑ l', K i l l' * u y l')) (hH y hyF),
          hinner y hyF y (u y) (hu y), mul_sum, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun l _ ↦ ?_
        ring
      rw [h3, h2]
      linarith
    · have h2 : b.repr y (decode c y₀ a₀ l) ≠ 0 := by
        have h3 : u y l = θ (decode c y₀ a₀ l) * b.repr y (decode c y₀ a₀ l) :=
          ite_eq_left (hu0 y l hl)
        rw [h3] at hl
        exact right_ne_zero_of_mul hl
      exact (hy _ h2).2
    · rw [hinner Ω hΩF y (u y) (hu y)] at hy0
      simp only [hΩu, star_mul', mul_assoc, ← mul_sum] at hy0
      refine (mul_eq_zero.1 hy0).resolve_left ?_
      rw [star_eq_zero, ← norm_eq_zero, h.norm_phase]
      exact one_ne_zero

/-! ### The gapped ground state for all labels -/

omit [Fintype V] [Fintype E] [Fintype B] [DecidableEq B] [DecidableEq Z] in
theorem sub_pos (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) :
    0 < Δ - 2 * Real.exp 1 * n * v := by
  have h1 : (0 : ℝ) ≤ Real.exp 1 * n * v :=
    mul_nonneg (mul_nonneg (Real.exp_pos 1).le n.cast_nonneg) h.zero_le
  have h2 : (0 : ℝ) ≤ k * (Real.exp 1 * n * v) := mul_nonneg k.cast_nonneg h1
  linarith [h.small, show 2 * ((k : ℝ) + 2) * Real.exp 1 * n * v =
    2 * (k * (Real.exp 1 * n * v)) + 4 * (Real.exp 1 * n * v) by ring,
    show 2 * Real.exp 1 * n * v = 2 * (Real.exp 1 * n * v) by ring]

omit [Fintype V] [Fintype E] [Fintype B] [DecidableEq B] [DecidableEq Z] in
/-- The system without its charge. -/
theorem forget (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) :
    IsWeaklyCoupledMatter b A θ S S' μ φ (fun _ ↦ (0 : ℤ)) y₀ z₀ v Δ n k :=
  { h with
    charge_eq := fun _ _ _ _ ↦ rfl
    charge_add := fun _ _ _ ↦ (add_zero 0).symm }

omit [Fintype B] in
/-- A configuration with at least `m` excitations contributes at least `m (Δ - 2 e n v)`. -/
theorem mul_sub_le (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k)
    {x : (V → B) × (E → Z)} {m : ℕ} (hm : m ≤ excitationNumber y₀ z₀ x) :
    m * (Δ - 2 * Real.exp 1 * n * v) ≤ ∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e) -
      2 * Real.exp 1 * n * v * excitationNumber y₀ z₀ x := by
  have h1 := h.mul_excitationNumber_le x
  have h2 : (m : ℝ) * (Δ - 2 * Real.exp 1 * n * v) ≤
      excitationNumber y₀ z₀ x * (Δ - 2 * Real.exp 1 * n * v) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) h.sub_pos.le
  linarith

omit [DecidableEq V] [DecidableEq E] [Fintype B] in
theorem one_le_excitationNumber {x : (V → B) × (E → Z)} (hx : x ≠ (y₀, fun _ ↦ z₀)) :
    1 ≤ excitationNumber y₀ z₀ x := by
  by_contra h1
  rw [excitationNumber, not_le, Nat.lt_one_iff, Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero,
    filter_eq_empty_iff, filter_eq_empty_iff] at h1
  exact hx (Prod.ext (funext fun w ↦ not_not.1 (h1.1 (mem_univ w)))
    (funext fun e ↦ not_not.1 (h1.2 (mem_univ e))))

/-- **The gapped vacuum** on the configurations of charge zero with the states of the links in a
finite set `F` containing the vacuum. -/
theorem exists_isGappedVacuum [Nonempty B]
    (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) {d : (V → B) × (E → Z) → ℝ} {c₀ : ℝ}
    (hd : ∀ x, d x = c₀ + (∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e))) {κ : ℝ}
    (hκ : ∀ x ≠ (y₀, fun _ ↦ z₀), σ x = 0 → κ ≤ ∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e) -
      2 * Real.exp 1 * n * v * excitationNumber y₀ z₀ x) {F : Finset Z} (hF : z₀ ∈ F) :
    ∃ Ω E₁, IsGappedVacuum b (diagOp b d + ∑ i, A i) {x | σ x = 0 ∧ ∀ e, x.2 e ∈ F}
      (y₀, fun _ ↦ z₀) κ Ω E₁ := by
  obtain ⟨Ω, E₁, hΩ0, hΩ, hΩe, hgap⟩ := h.exists_groundState hd hF
  exact ⟨Ω, E₁, hΩ0, fun x hx ↦ (hΩ x hx).symm, fun y hy ↦ hΩe y fun x hx ↦ (hy x hx).2,
    fun y hy h0 ↦ hgap 0 κ (fun x _ hx hσ ↦ hκ x hx hσ) y (fun x hx ↦ (hy x hx).symm) h0⟩

/-- Every finite set of configurations of charge zero is contained in a set with a gapped vacuum:
the configurations of charge zero with the states of the links in a finite set `F`, which can be
taken in a cofinal family `G`. -/
theorem exists_isGappedVacuum_of_finset [Nonempty B]
    (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) {d : (V → B) × (E → Z) → ℝ} {c₀ : ℝ}
    (hd : ∀ x, d x = c₀ + (∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e))) {κ : ℝ}
    (hκ : ∀ x ≠ (y₀, fun _ ↦ z₀), σ x = 0 → κ ≤ ∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e) -
      2 * Real.exp 1 * n * v * excitationNumber y₀ z₀ x) {G : Finset Z → Prop}
    (hG : ∀ F, ∃ F', F ⊆ F' ∧ G F') (P : Finset ((V → B) × (E → Z)))
    (hP : (P : Set ((V → B) × (E → Z))) ⊆ {x | σ x = 0}) :
    ∃ F, G F ∧ (P : Set ((V → B) × (E → Z))) ⊆ {x | σ x = 0 ∧ ∀ e, x.2 e ∈ F} ∧
      ∃ Ω E₁, IsGappedVacuum b (diagOp b d + ∑ i, A i) {x | σ x = 0 ∧ ∀ e, x.2 e ∈ F}
        (y₀, fun _ ↦ z₀) κ Ω E₁ := by
  classical
  obtain ⟨F, hF, hGF⟩ := hG (insert z₀ (P.biUnion fun x ↦ univ.image x.2))
  refine ⟨F, hGF, fun x hx ↦ ⟨hP hx, fun e ↦ hF (mem_insert_of_mem
      (mem_biUnion.2 ⟨x, mem_coe.1 hx, mem_image_of_mem _ (mem_univ e)⟩))⟩,
    h.exists_isGappedVacuum hd hκ (hF (mem_insert_self z₀ _))⟩

omit [Fintype V] [Fintype E] [Fintype B] [DecidableEq B] [DecidableEq Z] in
/-- The sum of the terms is bounded. -/
theorem isBoundedBy_sum (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) :
    IsBoundedBy b (∑ i, A i) (∑ _i : ι, v) :=
  (IsColumnBounded.sum _ fun i _ ↦ h.isColumnBounded i).isBoundedBy
    (sum_nonneg fun _ _ ↦ h.zero_le) (IsAdjoint.sum _ fun i _ ↦ h.isAdjoint i)

omit [DecidableEq V] [DecidableEq E] [DecidableEq B] [DecidableEq Z] in
/-- There are finitely many configurations below every energy, if this is so for the states of a
link. -/
theorem tendsto_energy [DecidableEq V] [DecidableEq E]
    (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) {d : (V → B) × (E → Z) → ℝ} {c₀ : ℝ}
    (hd : ∀ x, d x = c₀ + (∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e))) (hφ : ∀ C, {z | φ z ≤ C}.Finite) :
    Tendsto d cofinite atTop := by
  classical
  have hφ0 : ∀ z, 0 ≤ φ z := fun z ↦ by
    by_cases hz : z = z₀
    · rw [hz, h.energy_zero]
    · exact h.gap_pos.le.trans (h.le_energy z hz)
  have hμ0 : ∀ w a, 0 ≤ μ w a := fun w a ↦ by
    by_cases ha : a = y₀ w
    · rw [ha, h.mass_vacuum]
    · exact h.gap_pos.le.trans (h.le_mass w a ha)
  refine tendsto_atTop.2 fun C ↦ ?_
  rw [eventually_cofinite]
  refine (Set.finite_univ.prod (Set.Finite.pi' fun _ : E ↦ hφ (C - c₀))).subset fun x hx ↦ ?_
  refine ⟨Set.mem_univ _, fun e ↦ ?_⟩
  have h1 : d x < C := not_le.1 hx
  rw [hd] at h1
  have h2 : φ (x.2 e) ≤ ∑ e, φ (x.2 e) :=
    single_le_sum (f := fun e ↦ φ (x.2 e)) (fun _ _ ↦ hφ0 _) (mem_univ e)
  have h3 : 0 ≤ ∑ w, μ w (x.1 w) := sum_nonneg fun w _ ↦ hμ0 w _
  change φ (x.2 e) ≤ C - c₀
  linarith

/-- **The ground state of weakly coupled matter and links is unique and has a gap, uniformly in the
volume.** Suppose that there are finitely many states of a link below every energy, and let `κ > 0`
be a lower bound of `Σ_w μ_w(y_w) + Σ_e φ(l_e) - 2 e n v |x|` over the configurations `x = (y, l)`
of charge zero other than the vacuum, `|x|` the number of excitations; `κ = Δ - 2 e n v` is always
possible. Let `E₀` be the least energy of the states of finite support and charge zero. There is a
normalized `ψ` of charge zero with `H ψ = E₀ ψ`; the energy of the states of finite support and
charge zero that are orthogonal to `ψ` is at least `(E₀ + κ) ‖·‖²`; and every square-summable
solution of `H u = E₀ u` of charge zero is a multiple of `ψ`. -/
theorem exists_gapped_groundState [Nonempty B]
    (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) {d : (V → B) × (E → Z) → ℝ} {c₀ : ℝ}
    (hd : ∀ x, d x = c₀ + (∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e))) (hφ : ∀ C, {z | φ z ≤ C}.Finite)
    {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ x ≠ (y₀, fun _ ↦ z₀), σ x = 0 → κ ≤ ∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e) -
      2 * Real.exp 1 * n * v * excitationNumber y₀ z₀ x) :
    ∃ ψ : ℓ²((V → B) × (E → Z), ℂ), ‖ψ‖ = 1 ∧ (∀ x, σ x ≠ 0 → ψ x = 0) ∧
      (∀ x, actL2 b (diagOp b d + ∑ i, A i) ψ x =
        groundEnergyOn b (diagOp b d + ∑ i, A i) {x | σ x = 0} * ψ x) ∧
      (∀ y, (∀ x, b.repr y x ≠ 0 → σ x = 0) → ⟪ψ, toL2 b y⟫_ℂ = 0 →
        (groundEnergyOn b (diagOp b d + ∑ i, A i) {x | σ x = 0} + κ) * (basisInner b y y).re ≤
          (basisInner b y ((diagOp b d + ∑ i, A i) y)).re) ∧
      ∀ u : ℓ²((V → B) × (E → Z), ℂ), (∀ x, σ x ≠ 0 → u x = 0) →
        (∀ x, actL2 b (diagOp b d + ∑ i, A i) u x =
          groundEnergyOn b (diagOp b d + ∑ i, A i) {x | σ x = 0} * u x) → u = ⟪ψ, u⟫_ℂ • ψ := by
  classical
  have hc0 : (0 : ℝ) ≤ ∑ _i : ι, v := sum_nonneg fun _ _ ↦ h.zero_le
  have hadj : IsAdjoint b (∑ i, A i) (∑ i, A i) := IsAdjoint.sum _ fun i _ ↦ h.isAdjoint i
  refine exists_gapped_groundState_of_exhaustion (T := {x : (V → B) × (E → Z) | σ x = 0})
    (x₀ := (y₀, fun _ ↦ z₀)) hc0 h.isBoundedBy_sum hadj (h.tendsto_energy hd hφ) hκ0
    (fun P hP ↦ ?_) fun x x' hx hx' ↦ ?_
  · obtain ⟨F, -, h1, h2⟩ := h.exists_isGappedVacuum_of_finset hd hκ (G := fun _ ↦ True)
      (fun F ↦ ⟨F, subset_rfl, trivial⟩) P hP
    exact ⟨{x | σ x = 0 ∧ ∀ e, x.2 e ∈ F}, fun x hx ↦ hx.1, h1, h2⟩
  · rw [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply] at hx
    obtain ⟨i, _, h1⟩ := exists_ne_zero_of_sum_ne_zero hx
    exact (h.charge_eq i x x' h1).symm.trans hx'

/-- **The ground state is fixed by the unitary symmetries that preserve the vacuum component.** Let
`U` be a unitary operator that commutes with `H`, conserves the charge and preserves the vacuum
component, and that maps the configurations with the states of the links in `F` to each other, for
the sets `F` of a cofinal family `G`. It fixes the ground state. -/
theorem extend_eq [Nonempty B]
    (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) {d : (V → B) × (E → Z) → ℝ} {c₀ : ℝ}
    (hd : ∀ x, d x = c₀ + (∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e))) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ x ≠ (y₀, fun _ ↦ z₀), σ x = 0 → κ ≤ ∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e) -
      2 * Real.exp 1 * n * v * excitationNumber y₀ z₀ x) {G : Finset Z → Prop}
    (hG : ∀ F, ∃ F', F ⊆ F' ∧ G F') (U : (Module.End ℂ M)ˣ)
    (hU : IsAdjoint b (U : Module.End ℂ M) (U⁻¹ : (Module.End ℂ M)ˣ))
    (hcomm : Commute (U : Module.End ℂ M) (diagOp b d + ∑ i, A i))
    (hU0 : ∀ y, b.repr ((U : Module.End ℂ M) y) (y₀, fun _ ↦ z₀) = b.repr y (y₀, fun _ ↦ z₀))
    (hUσ : ∀ x x', b.repr ((U : Module.End ℂ M) (b x')) x ≠ 0 → σ x = σ x')
    (hUG : ∀ F, G F → ∀ x x', b.repr ((U : Module.End ℂ M) (b x')) x ≠ 0 →
      ∀ e, x.2 e ∈ F ↔ x'.2 e ∈ F) {ψ : ℓ²((V → B) × (E → Z), ℂ)}
    (hψT : ∀ x, σ x ≠ 0 → ψ x = 0)
    (hψ : ∀ x, actL2 b (diagOp b d + ∑ i, A i) ψ x =
      groundEnergyOn b (diagOp b d + ∑ i, A i) {x | σ x = 0} * ψ x)
    (hgap : ∀ y, (∀ x, b.repr y x ≠ 0 → σ x = 0) → ⟪ψ, toL2 b y⟫_ℂ = 0 →
      (groundEnergyOn b (diagOp b d + ∑ i, A i) {x | σ x = 0} + κ) * (basisInner b y y).re ≤
        (basisInner b y ((diagOp b d + ∑ i, A i) y)).re)
    (huniq : ∀ u : ℓ²((V → B) × (E → Z), ℂ), (∀ x, σ x ≠ 0 → u x = 0) →
      (∀ x, actL2 b (diagOp b d + ∑ i, A i) u x =
        groundEnergyOn b (diagOp b d + ∑ i, A i) {x | σ x = 0} * u x) → u = ⟪ψ, u⟫_ℂ • ψ) :
    extend b (U : Module.End ℂ M) ψ = ψ := by
  refine extend_eq_of_exhaustion (T := {x : (V → B) × (E → Z) | σ x = 0})
    (x₀ := (y₀, fun _ ↦ z₀)) (IsAdjoint.sum _ fun i _ ↦ h.isAdjoint i) hκ0 U hU hcomm hU0
    (fun x x' hx ↦ by rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hUσ x x' hx]) (fun P hP ↦ ?_)
    hψT hψ hgap huniq
  obtain ⟨F, hGF, h1, h2⟩ := h.exists_isGappedVacuum_of_finset hd hκ hG P hP
  refine ⟨{x | σ x = 0 ∧ ∀ e, x.2 e ∈ F}, fun x hx ↦ hx.1, h1, fun x x' hx ↦ ?_, h2⟩
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hUσ x x' hx]
  exact and_congr Iff.rfl (forall_congr' (hUG F hGF x x' hx))

end IsWeaklyCoupledMatter

end LGT
