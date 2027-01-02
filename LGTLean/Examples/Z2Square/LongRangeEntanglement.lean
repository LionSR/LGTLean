/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.LocalOrderPhases

/-!
# The toric code in two fields: no low state is prepared by a circuit of bounded depth

The four low states of the toric code in two fields, `LGT.Z2.IsLowStates`, at a point `(κ, h)` with
local indistinguishability, `LGT.Z2.HasTwoFieldLocalOrder`.

* `LGT.Z2.IsCircuit s D U`: `U` is a product of `D` layers, each a product of commuting unitary
  gates on squares of side `s`, and `LGT.Z2.IsProductState`.
* `LGT.Z2.Spreads U R`: `U` is unitary and maps the operators on a square to operators on the square
  that is larger by `R` on each side. `LGT.Z2.IsCircuit.spreads`: this holds for circuits with
  `R = D s`.
* `LGT.Z2.HasTwoFieldLocalOrder.not_circuit`: **for all `s`, `D` and all large `L`, every unit
  vector `χ` in the span of the four low states and every state `U Ω`, `U` a circuit of depth `D`
  with gates of side `s` and `Ω` a product state, satisfy `‖χ - U Ω‖ ≥ 1 / (2 L)`.**
* `LGT.Z2.exists_lowStates_not_circuit`: this holds in a rectangle `|κ| ≤ κ₀`, `|h| ≤ h₀` for every
  `κ₀ < l b / 2`, `l` the critical value of the `ℤ₂` gauge theory.

* `LGT.Z2.square_fidelity_bound` gives a stronger estimate if squares of
  side `r + 2R` have error `ε` in every matrix entry. For a unitary of
  range `R`, the squared overlap with its output from the all-up state is
  at most `1 - (r / L)² + 32 ε`. See `CircuitFidelity` for its application
  when `r` is proportional to `L`.

*Proof.* Every product input is obtained from the all-up state by a layer
of single-link gates. Absorb that layer into the circuit `U`. For each
square of side `r`, conjugate its projection onto the event that at least
one link is down by `U`. This test vanishes on the circuit output. Its
expectation in `χ` is at most one minus the squared overlap. In a unit vector
of the band orthogonal to the output, the expectation is at most `32 ε`
larger. But every configuration other than the all-up one fails the test
for at least `r²` translates. Averaging proves the estimate.

The pullback of local indistinguishability through a short evolution is the
argument of S. Bravyi, M. B. Hastings and F. Verstraete,
arXiv:quant-ph/0603121, lines 285–318. Here the range is an exact bound on
the enlargement of supports, and the circuit acts on the links alone.

## Main definitions

* `LGT.Z2.linkAlgebra`, `LGT.Z2.Spreads`, `LGT.Z2.IsGate`, `LGT.Z2.IsLayer`, `LGT.Z2.IsCircuit`,
  `LGT.Z2.IsProductState`.
-/

open Finset ManyBody

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L

local notation "ℰ" => (ZMod L × ZMod L) × Bool

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-! ### Operators on disjoint sets of links -/

/-- The operators on a set of links. -/
def linkAlgebra (S : Set ℰ) : Subalgebra ℂ (Module.End ℂ 𝓗) :=
  Algebra.adjoin ℂ {O | ∃ e, e ∈ S ∧ (O = linkZ L e ∨ O = linkX L e)}

/-- The algebra of a square is the algebra of the set of its links. -/
theorem squareAlgebra_eq (v : 𝒱) (r : ℕ) : squareAlgebra v r = linkAlgebra {e | InSquare v r e} :=
  rfl

/-- The algebra of a square is contained in that of any square that contains its links. -/
theorem squareAlgebra_le {v v' : 𝒱} {r r' : ℕ} (h : ∀ e, InSquare v r e → InSquare v' r' e) :
    squareAlgebra v r ≤ squareAlgebra v' r' :=
  Algebra.adjoin_mono fun _ ⟨e, he, h1⟩ ↦ ⟨e, h e he, h1⟩

theorem linkAlgebra_singleton_le {v : 𝒱} {r : ℕ} {e : ℰ} (h : InSquare v r e) :
    linkAlgebra {e} ≤ squareAlgebra v r :=
  Algebra.adjoin_mono fun _ ⟨_, he, h1⟩ ↦ ⟨e, h, he ▸ h1⟩

/-- **Operators on disjoint sets of links commute.** -/
theorem commute_of_disjoint {S S' : Set ℰ} (h : ∀ e ∈ S, e ∉ S') {O O' : Module.End ℂ 𝓗}
    (hO : O ∈ linkAlgebra S) (hO' : O' ∈ linkAlgebra S') : Commute O O' := by
  have hZZ : ∀ e e' : ℰ, Commute (linkZ L e) (linkZ L e') := fun e e' ↦
    LinearMap.ext fun φ ↦ linkFun_injective (funext fun g ↦ by
      simp only [mul_apply_eq_comp, linkFun_linkZ]
      ring)
  have hXX : ∀ e e' : ℰ, Commute (linkX L e) (linkX L e') := fun e e' ↦
    LinearMap.ext fun φ ↦ linkFun_injective (funext fun g ↦ by
      simp only [mul_apply_eq_comp, linkFun_linkX]
      rw [mul_right_comm])
  have hZX : ∀ e e' : ℰ, e ≠ e' → Commute (linkZ L e) (linkX L e') := fun e e' hee ↦
    LinearMap.ext fun φ ↦ linkFun_injective (funext fun g ↦ by
      simp only [mul_apply_eq_comp, linkFun_linkX, linkFun_linkZ, Pi.mul_apply]
      rw [Pi.mulSingle_eq_of_ne hee, mul_one])
  refine Algebra.adjoin_induction (p := fun O _ ↦ Commute O O') ?_ ?_ ?_ ?_ hO
  · rintro O ⟨e, he, h1⟩
    refine Algebra.adjoin_induction (p := fun O' _ ↦ Commute O O') ?_ ?_ ?_ ?_ hO'
    · rintro O' ⟨e', he', h2⟩
      have hee : e ≠ e' := fun h3 ↦ h e he (h3 ▸ he')
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      exacts [hZZ e e', hZX e e' hee, (hZX e' e hee.symm).symm, hXX e e']
    · exact fun c ↦ (Algebra.commutes c O).symm
    · exact fun _ _ _ _ h1 h2 ↦ h1.add_right h2
    · exact fun _ _ _ _ h1 h2 ↦ h1.mul_right h2
  · exact fun c ↦ Algebra.commutes c O'
  · exact fun _ _ _ _ h1 h2 ↦ h1.add_left h2
  · exact fun _ _ _ _ h1 h2 ↦ h1.mul_left h2

/-- A square that meets another one is in a larger square around it. -/
theorem InSquare.enlarge {v w : 𝒱} {r s : ℕ} {e : ℰ} (h1 : InSquare v r e) (h2 : InSquare w s e)
    {f : ℰ} (hf : InSquare w s f) :
    InSquare (v.1 - (s : ZMod L), v.2 - (s : ZMod L)) (r + 2 * s) f := by
  obtain ⟨i, j, hi, hj, h1⟩ := h1
  obtain ⟨i', j', hi', hj', h2⟩ := h2
  obtain ⟨a, b, ha, hb, h3⟩ := hf
  obtain ⟨h4, h5⟩ := Prod.mk.inj (h1.symm.trans h2)
  refine ⟨i + (s - i') + a, j + (s - j') + b, by omega, by omega, h3.trans (Prod.ext ?_ ?_)⟩
  · push_cast [Nat.cast_sub hi'.le]
    linear_combination -h4
  · push_cast [Nat.cast_sub hj'.le]
    linear_combination -h5

/-! ### Unitary operators that enlarge squares by a fixed amount -/

/-- **A unitary operator that enlarges squares by at most `R`** on each side. -/
def Spreads (U : 𝓗 ≃ₗ[ℂ] 𝓗) (R : ℕ) : Prop :=
  (∀ φ φ', stateInner L (U φ) (U φ') = stateInner L φ φ') ∧
    ∀ (v : 𝒱) (r : ℕ), ∀ O ∈ squareAlgebra v r,
      U.toLinearMap ∘ₗ O ∘ₗ U.symm.toLinearMap ∈
        squareAlgebra (v.1 - (R : ZMod L), v.2 - (R : ZMod L)) (r + 2 * R)

/-- The identity does not enlarge squares. -/
theorem spreads_one : Spreads (1 : 𝓗 ≃ₗ[ℂ] 𝓗) 0 := by
  refine ⟨fun _ _ ↦ rfl, fun v r O hO ↦ ?_⟩
  have h1 : ((v.1 - ((0 : ℕ) : ZMod L), v.2 - ((0 : ℕ) : ZMod L)) : 𝒱) = v := by simp
  rw [h1]
  exact hO

/-- If `U` enlarges squares by at most `R` and `V` by at most `R'`, then `U V` enlarges them by at
most `R' + R`. -/
theorem Spreads.mul {U V : 𝓗 ≃ₗ[ℂ] 𝓗} {R R' : ℕ} (hU : Spreads U R) (hV : Spreads V R') :
    Spreads (U * V) (R' + R) := by
  refine ⟨fun φ φ' ↦ (hU.1 _ _).trans (hV.1 _ _), fun v r O hO ↦ ?_⟩
  have h1 := hU.2 _ _ _ (hV.2 v r O hO)
  have h2 : ((v.1 - (R' : ZMod L) - (R : ZMod L), v.2 - (R' : ZMod L) - (R : ZMod L)) : 𝒱) =
      (v.1 - ((R' + R : ℕ) : ZMod L), v.2 - ((R' + R : ℕ) : ZMod L)) := by
    push_cast
    exact Prod.ext (by ring) (by ring)
  have h3 : r + 2 * R' + 2 * R = r + 2 * (R' + R) := by ring
  rw [h2, h3] at h1
  exact h1

/-- **A gate**: a unitary operator on a square of side `s`. -/
def IsGate (s : ℕ) (G : 𝓗 ≃ₗ[ℂ] 𝓗) : Prop :=
  (∀ φ φ', stateInner L (G φ) (G φ') = stateInner L φ φ') ∧ ∃ w : 𝒱,
    G.toLinearMap ∈ squareAlgebra w s ∧ G.symm.toLinearMap ∈ squareAlgebra w s

/-- **A layer**: a product of commuting gates on squares of side `s`, for instance of gates on
disjoint squares. -/
def IsLayer (s : ℕ) (W : 𝓗 ≃ₗ[ℂ] 𝓗) : Prop :=
  ∃ l : List (𝓗 ≃ₗ[ℂ] 𝓗), (∀ G ∈ l, IsGate s G) ∧ l.Pairwise Commute ∧ W = l.prod

/-- **A circuit** of depth `D` with gates on squares of side `s`. -/
inductive IsCircuit (s : ℕ) : ℕ → (𝓗 ≃ₗ[ℂ] 𝓗) → Prop
  | one : IsCircuit s 0 1
  | mul {D : ℕ} {W V : 𝓗 ≃ₗ[ℂ] 𝓗} (hW : IsLayer s W) (hV : IsCircuit s D V) :
    IsCircuit s (D + 1) (W * V)

theorem toLinearMap_mul (U V : 𝓗 ≃ₗ[ℂ] 𝓗) :
    (U * V).toLinearMap = (U.toLinearMap * V.toLinearMap : Module.End ℂ 𝓗) := rfl

theorem symm_toLinearMap_mul (U V : 𝓗 ≃ₗ[ℂ] 𝓗) :
    (U * V).symm.toLinearMap = (V.symm.toLinearMap * U.symm.toLinearMap : Module.End ℂ 𝓗) := rfl

/-- **A layer enlarges squares by at most `s`**: the gates that do not meet the square drop out. -/
theorem IsLayer.spreads {s : ℕ} {W : 𝓗 ≃ₗ[ℂ] 𝓗} (H : IsLayer s W) : Spreads W s := by
  classical
  obtain ⟨l, hl, hcomm, rfl⟩ := H
  refine ⟨?_, fun v r O hO ↦ ?_⟩
  · exact List.prod_induction (fun G : 𝓗 ≃ₗ[ℂ] 𝓗 ↦ ∀ φ φ', stateInner L (G φ) (G φ') =
      stateInner L φ φ') (fun G G' h h' φ φ' ↦ (h _ _).trans (h' _ _)) (fun _ _ ↦ rfl)
      fun G hG ↦ (hl G hG).1
  set A := squareAlgebra (L := L) (v.1 - (s : ZMod L), v.2 - (s : ZMod L)) (r + 2 * s) with hA
  let p : (𝓗 ≃ₗ[ℂ] 𝓗) → Prop := fun G ↦ G.toLinearMap ∈ A ∧ G.symm.toLinearMap ∈ A
  have hOA : O ∈ A := by
    refine squareAlgebra_le (fun e he ↦ ?_) hO
    obtain ⟨i, j, hi, hj, h⟩ := he
    refine ⟨i + s, j + s, by omega, by omega, h.trans (Prod.ext ?_ ?_)⟩ <;> push_cast <;> ring
  have hfar : ∀ G ∈ l, ¬p G → Commute G.toLinearMap O := fun G hG hp ↦ by
    obtain ⟨-, w, h1, h2⟩ := hl G hG
    rw [squareAlgebra_eq] at hO
    refine commute_of_disjoint (fun e he he' ↦ hp ?_) (squareAlgebra_eq w s ▸ h1) hO
    have h3 : squareAlgebra w s ≤ A := squareAlgebra_le fun f hf ↦ InSquare.enlarge he' he hf
    exact ⟨h3 h1, h3 h2⟩
  have hperm : (l.filter p ++ l.filter fun G ↦ !decide (p G)).prod = l.prod :=
    (List.filter_append_perm _ l).symm.prod_eq' hcomm |>.symm
  rw [← hperm, List.prod_append, toLinearMap_mul, symm_toLinearMap_mul]
  set M := (l.filter p).prod
  set N := (l.filter fun G ↦ !decide (p G)).prod with hN
  have hM : p M := by
    refine List.prod_induction p (fun G G' h h' ↦ ⟨?_, ?_⟩) ⟨A.one_mem, A.one_mem⟩ fun G hG ↦
      of_decide_eq_true (List.mem_filter.1 hG).2
    · rw [toLinearMap_mul]; exact A.mul_mem h.1 h'.1
    · rw [symm_toLinearMap_mul]; exact A.mul_mem h'.2 h.2
  have hNO : Commute N.toLinearMap O := by
    refine List.prod_induction (fun G : 𝓗 ≃ₗ[ℂ] 𝓗 ↦ Commute G.toLinearMap O)
      (fun G G' h h' ↦ ?_) (Commute.one_left O) fun G hG ↦ ?_
    · rw [toLinearMap_mul]; exact h.mul_left h'
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hG
      exact hfar G h1 (by simpa using h2)
  have h1 : (M.toLinearMap * N.toLinearMap : Module.End ℂ 𝓗) ∘ₗ O ∘ₗ
      (N.symm.toLinearMap * M.symm.toLinearMap : Module.End ℂ 𝓗) =
        M.toLinearMap * O * M.symm.toLinearMap := LinearMap.ext fun φ ↦ by
    have h2 := LinearMap.congr_fun hNO.eq (N.symm (M.symm φ))
    change M (N (O (N.symm (M.symm φ)))) = M (O (M.symm φ))
    change N (O (N.symm (M.symm φ))) = O (N (N.symm (M.symm φ))) at h2
    rw [h2, LinearEquiv.apply_symm_apply]
  rw [h1]
  exact A.mul_mem (A.mul_mem hM.1 hOA) hM.2

/-- **The light cone of a circuit**: depth `D` with gates of side `s` enlarges squares by at most
`D s` on each side. -/
theorem IsCircuit.spreads {s D : ℕ} {U : 𝓗 ≃ₗ[ℂ] 𝓗} (H : IsCircuit s D U) :
    Spreads U (D * s) := by
  induction H with
  | one => rw [zero_mul]; exact spreads_one
  | mul hW _ ih => rw [add_mul, one_mul]; exact hW.spreads.mul ih

/-! ### Product states -/

variable (L) in
/-- The state with `Z_e = 1` on all links. -/
def upState : 𝓗 := (linkEquiv L).symm fun g ↦ ∏ e, if g e = 1 then 1 else 0

/-- The wave function of the state with `Z_e = 1` on all links is one at the configuration `1` and
zero elsewhere, as a product over the links. -/
theorem linkFun_upState (g : 𝒞) : linkFun (upState L) g = ∏ e, if g e = 1 then (1 : ℂ) else 0 :=
  congrFun ((linkEquiv L).apply_symm_apply _) g

/-- **A product state** of unit vectors on the links. -/
def IsProductState (Ω : 𝓗) : Prop :=
  ∃ ω : ℰ → ℤˣ → ℂ, (∀ e, ‖ω e 1‖ ^ 2 + ‖ω e (-1)‖ ^ 2 = 1) ∧
    ∀ g, linkFun Ω g = ∏ e, ω e (g e)

theorem linkFun_add' (φ φ' : 𝓗) (g : 𝒞) : linkFun (φ + φ') g = linkFun φ g + linkFun φ' g :=
  congrFun (map_add (linkFunHom (L := L)) φ φ') g

theorem linkFun_smul' (z : ℂ) (φ : 𝓗) (g : 𝒞) : linkFun (z • φ) g = z * linkFun φ g :=
  congrFun (linkFun_smul z φ) g

/-- The matrix with the rows `(a, -b*)`, `(b, a*)` on one link. -/
def siteOperator (e : ℰ) (a b : ℂ) : Module.End ℂ 𝓗 :=
  ((a + star a) / 2) • 1 + ((a - star a) / 2) • linkZ L e + ((b - star b) / 2) • linkX L e +
    (-((b + star b) / 2)) • (linkZ L e * linkX L e)

/-- The operator `siteOperator e a b` on the wave functions. -/
theorem linkFun_siteOperator (e : ℰ) (a b : ℂ) (φ : 𝓗) (g : 𝒞) :
    linkFun (siteOperator e a b φ) g =
      if g e = 1 then a * linkFun φ g - star b * linkFun φ (g * Pi.mulSingle e (-1))
      else star a * linkFun φ g + b * linkFun φ (g * Pi.mulSingle e (-1)) := by
  have h1 : linkFun (siteOperator e a b φ) g = (a + star a) / 2 * linkFun φ g +
      (a - star a) / 2 * linkFun (linkZ L e φ) g + (b - star b) / 2 * linkFun (linkX L e φ) g +
        -((b + star b) / 2) * linkFun (linkZ L e (linkX L e φ)) g := by
    simp only [← linkFun_smul', ← linkFun_add']
    rfl
  rw [h1]
  simp only [linkFun_linkZ, linkFun_linkX]
  rcases Int.units_eq_one_or (g e) with h | h
  · rw [ite_eq_left h, h]
    push_cast
    ring
  · rw [ite_eq_right (by rw [h]; decide), h]
    push_cast
    ring

theorem siteOperator_mul (e : ℰ) {a b : ℂ} (h : a * star a + b * star b = 1) (φ : 𝓗) :
    siteOperator e a b (siteOperator e (star a) (-b) φ) = φ := by
  refine linkFun_injective (funext fun g ↦ ?_)
  have h0 : g * Pi.mulSingle e (-1) * Pi.mulSingle e (-1) = g := by
    rw [mul_assoc, ← Pi.mulSingle_mul, neg_one_mul, neg_neg, Pi.mulSingle_one, mul_one]
  simp only [linkFun_siteOperator, h0, Pi.mul_apply, Pi.mulSingle_eq_same, star_star, star_neg]
  rcases Int.units_eq_one_or (g e) with h1 | h1
  · simp only [h1, one_mul, reduceIte, show (-1 : ℤˣ) ≠ 1 by decide]
    linear_combination linkFun φ g * h
  · simp only [h1, mul_neg, mul_one, neg_neg, reduceIte, show (-1 : ℤˣ) ≠ 1 by decide]
    linear_combination linkFun φ g * h

/-- The unitary operator on one link. -/
def siteGate (e : ℰ) (a b : ℂ) (h : a * star a + b * star b = 1) : 𝓗 ≃ₗ[ℂ] 𝓗 :=
  LinearEquiv.ofLinearMap (siteOperator e a b) (siteOperator e (star a) (-b))
    (LinearMap.ext fun φ ↦ siteOperator_mul e h φ) (LinearMap.ext fun φ ↦ by
      have h1 := siteOperator_mul e (a := star a) (b := -b)
        (by rw [star_star, star_neg]; linear_combination h) φ
      rwa [star_star, neg_neg] at h1)

/-- The operator `siteOperator e a b` acts on the link `e` only. -/
theorem siteOperator_mem (e : ℰ) (a b : ℂ) : siteOperator e a b ∈ linkAlgebra (L := L) {e} := by
  have hZ : linkZ L e ∈ linkAlgebra (L := L) {e} := Algebra.subset_adjoin ⟨e, rfl, .inl rfl⟩
  have hX : linkX L e ∈ linkAlgebra (L := L) {e} := Algebra.subset_adjoin ⟨e, rfl, .inr rfl⟩
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _
    (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _) (Subalgebra.smul_mem _ hZ _))
      (Subalgebra.smul_mem _ hX _)) (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hZ hX) _)

theorem inSquare_self (e : ℰ) {s : ℕ} (hs : 0 < s) : InSquare e.1 s e :=
  ⟨0, 0, hs, hs, by simp⟩

/-- If `|a|² + |b|² = 1`, the operator `siteOperator e a b` preserves the inner product. -/
theorem stateInner_siteOperator (e : ℰ) {a b : ℂ} (h : a * star a + b * star b = 1) (φ φ' : 𝓗) :
    stateInner L (siteOperator e a b φ) (siteOperator e a b φ') = stateInner L φ φ' := by
  have h2 : ∀ F : 𝒞 → ℂ, ∑ g, F g = (∑ g, (F g + F (g * Pi.mulSingle e (-1)))) / 2 := fun F ↦ by
    rw [sum_add_distrib]
    have h3 := Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle e (-1) : 𝒞)) F
    simp only [Equiv.coe_mulRight] at h3
    rw [h3]
    ring
  rw [stateInner_eq_sum, stateInner_eq_sum, h2, h2 fun g ↦ star (linkFun φ g) * linkFun φ' g]
  congr 1
  refine sum_congr rfl fun g _ ↦ ?_
  have h0 : g * Pi.mulSingle e (-1) * Pi.mulSingle e (-1) = g := by
    rw [mul_assoc, ← Pi.mulSingle_mul, neg_one_mul, neg_neg, Pi.mulSingle_one, mul_one]
  simp only [linkFun_siteOperator, h0, Pi.mul_apply, Pi.mulSingle_eq_same]
  set x := linkFun φ g
  set y := linkFun φ (g * Pi.mulSingle e (-1))
  set x' := linkFun φ' g
  set y' := linkFun φ' (g * Pi.mulSingle e (-1))
  rcases Int.units_eq_one_or (g e) with h1 | h1
  · simp only [h1, one_mul, reduceIte, show (-1 : ℤˣ) ≠ 1 by decide, star_sub, star_add,
      star_mul', star_star]
    linear_combination (star x * x' + star y * y') * h
  · simp only [h1, mul_neg, mul_one, neg_neg, reduceIte, show (-1 : ℤˣ) ≠ 1 by decide, star_sub,
      star_add, star_mul', star_star]
    linear_combination (star x * x' + star y * y') * h

/-- The unitary operator `siteGate` on one link is a gate of side `s` for every `s > 0`. -/
theorem isGate_siteGate {s : ℕ} (hs : 0 < s) (e : ℰ) {a b : ℂ}
    (h : a * star a + b * star b = 1) : IsGate s (siteGate e a b h) := by
  have hsub : linkAlgebra (L := L) {e} ≤ squareAlgebra e.1 s :=
    linkAlgebra_singleton_le (inSquare_self e hs)
  have h1 : (siteGate e a b h).toLinearMap = siteOperator e a b := rfl
  have h2 : (siteGate e a b h).symm.toLinearMap = siteOperator e (star a) (-b) := rfl
  refine ⟨stateInner_siteOperator e h, e.1, ?_, ?_⟩
  · rw [h1]
    exact hsub (siteOperator_mem e a b)
  · rw [h2]
    exact hsub (siteOperator_mem e _ _)

/-- **A product state is prepared by one layer** from the state with `Z_e = 1` on all links. -/
theorem IsProductState.exists_layer {s : ℕ} (hs : 0 < s) {Ω : 𝓗} (H : IsProductState Ω) :
    ∃ W, IsLayer s W ∧ W (upState L) = Ω := by
  classical
  obtain ⟨ω, hω, H⟩ := H
  have hab : ∀ e, ω e 1 * star (ω e 1) + ω e (-1) * star (ω e (-1)) = 1 := fun e ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.mul_conj']
    exact_mod_cast hω e
  let G : ℰ → (𝓗 ≃ₗ[ℂ] 𝓗) := fun e ↦ siteGate e (ω e 1) (ω e (-1)) (hab e)
  have key : ∀ l : List ℰ, l.Nodup → ∀ g : 𝒞, linkFun ((l.map G).prod (upState L)) g =
      ∏ e, if e ∈ l then ω e (g e) else if g e = 1 then 1 else 0 := fun l ↦ by
    induction l with
    | nil => exact fun _ g ↦ by simpa using linkFun_upState g
    | cons e l ih =>
      intro hnd g
      obtain ⟨hel, hnd⟩ := List.nodup_cons.1 hnd
      have ih := ih hnd
      set Φ := (l.map G).prod (upState L)
      have h1 : linkFun (((e :: l).map G).prod (upState L)) g =
          linkFun (siteOperator e (ω e 1) (ω e (-1)) Φ) g := by
        rw [List.map_cons, List.prod_cons]
        rfl
      -- the factor of `e`
      set P := ∏ e' ∈ univ.erase e, if e' ∈ l then ω e' (g e') else if g e' = 1 then (1 : ℂ) else 0
        with hP
      have h2 : linkFun Φ g = (if g e = 1 then 1 else 0) * P := by
        rw [ih, ← mul_prod_erase univ _ (mem_univ e), ite_eq_right hel]
      have h3 : linkFun Φ (g * Pi.mulSingle e (-1)) = (if g e = 1 then 0 else 1) * P := by
        rw [ih, ← mul_prod_erase univ _ (mem_univ e), ite_eq_right hel]
        congr 1
        · rw [Pi.mul_apply, Pi.mulSingle_eq_same]
          rcases Int.units_eq_one_or (g e) with h | h <;> simp [h]
        · refine prod_congr rfl fun e' he' ↦ ?_
          rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (ne_of_mem_erase he'), mul_one]
      have h4 : (∏ e', if e' ∈ e :: l then ω e' (g e') else if g e' = 1 then (1 : ℂ) else 0) =
          ω e (g e) * P := by
        rw [← mul_prod_erase univ _ (mem_univ e), ite_eq_left (List.mem_cons_self ..)]
        congr 1
        refine prod_congr rfl fun e' he' ↦ ?_
        have h5 : e' ∈ e :: l ↔ e' ∈ l := by simp [ne_of_mem_erase he']
        simp only [h5]
      rw [h1, linkFun_siteOperator, h2, h3, h4]
      rcases Int.units_eq_one_or (g e) with h | h <;> simp [h]
  refine ⟨(univ.toList.map G).prod, ⟨univ.toList.map G, fun G' hG' ↦ ?_, ?_, rfl⟩,
    linkFun_injective (funext fun g ↦ ?_)⟩
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hG'
    exact isGate_siteGate hs e (hab e)
  · rw [List.pairwise_map]
    refine (nodup_toList (univ : Finset ℰ)).imp fun {e e'} hee ↦ ?_
    have h1 := commute_of_disjoint (S := {e}) (S' := {e'}) (fun _ h1 h2 ↦ hee (h1.symm.trans h2))
      (siteOperator_mem e (ω e 1) (ω e (-1))) (siteOperator_mem e' (ω e' 1) (ω e' (-1)))
    exact LinearEquiv.ext fun φ ↦ LinearMap.congr_fun h1.eq φ
  · rw [key _ (nodup_toList _), H]
    simp

/-! ### The lower bound -/

/-- The projection on `Z_e = -1`. -/
def downProjection (e : ℰ) : Module.End ℂ 𝓗 := (1 / 2 : ℂ) • (1 : Module.End ℂ 𝓗) +
  (-(1 / 2) : ℂ) • linkZ L e

/-- The projection on `Z_e = -1` on the wave functions. -/
theorem linkFun_downProjection (e : ℰ) (φ : 𝓗) (g : 𝒞) :
    linkFun (downProjection e φ) g = if g e = 1 then 0 else linkFun φ g := by
  have h1 : linkFun (downProjection e φ) g = 1 / 2 * linkFun φ g +
      -(1 / 2) * linkFun (linkZ L e φ) g := by
    simp only [← linkFun_smul', ← linkFun_add']
    rfl
  rw [h1, linkFun_linkZ]
  rcases Int.units_eq_one_or (g e) with h | h
  · rw [ite_eq_left h, h]
    push_cast
    ring
  · rw [ite_eq_right (by rw [h]; decide), h]
    push_cast
    ring

/-- The weight of the configurations with `g_e = -1`. -/
theorem stateInner_downProjection (e : ℰ) (φ : 𝓗) : stateInner L φ (downProjection e φ) =
    ((∑ g : 𝒞, if g e = 1 then 0 else ‖linkFun φ g‖ ^ 2 : ℝ) : ℂ) := by
  rw [stateInner_eq_sum]
  push_cast
  refine sum_congr rfl fun g _ ↦ ?_
  rw [linkFun_downProjection]
  split_ifs
  · simp
  · rw [Complex.star_def, Complex.conj_mul']
    push_cast
    rfl

/-- **The expectation in a unit vector of the span** of a nearly scalar operator. -/
theorem norm_expectation_sub_le {ψ : Fin 4 → 𝓗} {O : Module.End ℂ 𝓗} {ε : ℝ} {z : ℂ}
    (hz : ∀ i j, ‖stateInner L (ψ i) (O (ψ j)) - if i = j then z else 0‖ ≤ ε) {c : Fin 4 → ℂ}
    (hc : ∑ i, ‖c i‖ ^ 2 = 1) :
    ‖stateInner L (∑ i, c i • ψ i) (O (∑ i, c i • ψ i)) - z‖ ≤ 16 * ε := by
  have h1 : stateInner L (∑ i, c i • ψ i) (O (∑ i, c i • ψ i)) =
      ∑ i, ∑ j, star (c i) * c j * stateInner L (ψ i) (O (ψ j)) := by
    rw [map_sum, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smulₛₗ, LinearMap.smul_apply, map_smul, map_smul, starRingEnd_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  have h2 : ∑ i, ∑ j, star (c i) * c j * (if i = j then z else 0) = z := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, reduceIte]
    rw [← sum_mul]
    have h3 : ∑ i, star (c i) * c i = 1 := by
      simp only [Complex.star_def, Complex.conj_mul']
      exact_mod_cast hc
    rw [h3, one_mul]
  have h4 : ∀ i, ‖c i‖ ≤ 1 := fun i ↦ by
    have h5 := single_le_sum (f := fun i ↦ ‖c i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
    rw [hc] at h5
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h5
  conv_lhs => rw [h1, ← h2, ← sum_sub_distrib]
  simp only [← sum_sub_distrib, ← mul_sub]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum (g := fun _ ↦ ε) fun j _ ↦ ?_)).trans (le_of_eq ?_))
  · rw [norm_mul, norm_mul, norm_star]
    calc _ ≤ 1 * ε := mul_le_mul ((mul_le_mul (h4 i) (h4 j) (norm_nonneg _) zero_le_one).trans
          (one_mul 1).le) (hz i j) (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  · simp
    ring

/-- A unit vector that is orthogonal to a given one. -/
theorem exists_orthogonal (c : Fin 4 → ℂ) :
    ∃ d : Fin 4 → ℂ, ∑ i, ‖d i‖ ^ 2 = 1 ∧ ∑ i, star (c i) * d i = 0 := by
  by_cases h : ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 = 0
  · have h0 : c 0 = 0 := by
      have := sq_nonneg ‖c 1‖
      have h1 : ‖c 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖c 0‖]
      simpa using h1
    exact ⟨![1, 0, 0, 0], by simp [Fin.sum_univ_four], by simp [Fin.sum_univ_four, h0]⟩
  · set n := ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 with hn
    have hn0 : 0 < n := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have h1 : ‖((√n : ℝ) : ℂ)‖ ^ 2 = n := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hn0.le]
    refine ⟨![-star (c 1) / (√n : ℝ), star (c 0) / (√n : ℝ), 0, 0], ?_, ?_⟩
    · simp only [Fin.sum_univ_four, Matrix.cons_val, norm_div, norm_neg, norm_star, div_pow, h1,
        norm_zero]
      field_simp
      rw [hn]
      ring
    · simp only [Fin.sum_univ_four, Matrix.cons_val, mul_zero, add_zero]
      ring

/-- All the links of a square have `Z = 1`. -/
def AllUp (v : 𝒱) (r : ℕ) (g : 𝒞) : Prop := ∀ e, InSquare v r e → g e = 1

open scoped Classical in
private theorem exists_failure_projection (v : 𝒱) (r : ℕ) :
    ∃ P ∈ squareAlgebra v r, ∀ (φ : 𝓗) (g : 𝒞),
      linkFun (P φ) g = if AllUp v r g then 0 else linkFun φ g := by
  classical
  have hsub (P Q : Module.End ℂ 𝓗) (φ : 𝓗) (g : 𝒞) :
      linkFun ((P + (-1 : ℂ) • Q) φ) g = linkFun (P φ) g - linkFun (Q φ) g := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, linkFun_add', linkFun_smul']
    ring
  have closed (P Q : Module.End ℂ 𝓗) (hp : P ∈ squareAlgebra v r) (hq : Q ∈ squareAlgebra v r) :
      P + (-1 : ℂ) • Q ∈ squareAlgebra v r :=
    Subalgebra.add_mem _ hp (Subalgebra.smul_mem _ hq _)
  have aux (S : Finset ℰ) (hS : ∀ e ∈ S, InSquare v r e) :
      ∃ Q ∈ squareAlgebra v r, ∀ (φ : 𝓗) (g : 𝒞),
        linkFun (Q φ) g = if ∀ e ∈ S, g e = 1 then linkFun φ g else 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, Subalgebra.one_mem _, by simp⟩
    | @insert e S _ ih =>
      obtain ⟨Q, hQ, h⟩ := ih (fun f hf ↦ hS f (mem_insert_of_mem hf))
      have hZ : linkZ L e ∈ squareAlgebra v r :=
        Algebra.subset_adjoin ⟨e, hS e (mem_insert_self ..), .inl rfl⟩
      have hP : downProjection e ∈ squareAlgebra v r :=
        Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
          (Subalgebra.smul_mem _ hZ _)
      refine ⟨Q + (-1 : ℂ) • (downProjection e * Q), closed _ _ hQ
        (Subalgebra.mul_mem _ hP hQ), fun φ g ↦ ?_⟩
      rw [hsub, mul_apply_eq_comp, linkFun_downProjection, h]
      by_cases hg : g e = 1 <;> simp only [forall_mem_insert, hg, true_and, false_and,
        ite_true, ite_false, sub_zero, sub_self]
  obtain ⟨Q, hQ, h⟩ := aux (univ.filter (InSquare v r)) (fun e he ↦ (mem_filter.mp he).2)
  refine ⟨1 + (-1 : ℂ) • Q, closed _ _ (Subalgebra.one_mem _) hQ, fun φ g ↦ ?_⟩
  rw [hsub, one_apply_eq_self, h]
  by_cases hg : AllUp v r g
  · rw [ite_eq_left hg, ite_eq_left (fun e he ↦ hg e (mem_filter.mp he).2), sub_self]
  · rw [ite_eq_right hg, ite_eq_right (fun h' ↦ hg
      (fun e he ↦ h' e (mem_filter.mpr ⟨mem_univ _, he⟩))), sub_zero]

open scoped Classical in
/-- Each configuration different from the all-up configuration is seen by at least `r²` of the
`L²` translated squares. In fact one link with `Z = -1` suffices. -/
theorem card_failure_squares {r : ℕ} (hr : r ≤ L) {g : 𝒞} (hg : g ≠ 1) :
    r ^ 2 ≤ #{v : 𝒱 | ¬ AllUp v r g} := by
  obtain ⟨e, he⟩ : ∃ e, g e ≠ 1 := by
    by_contra! h
    exact hg (funext h)
  let f : Fin r × Fin r → 𝒱 := fun p ↦ (e.1.1 - p.1.val, e.1.2 - p.2.val)
  have hi {i j : Fin r} (h : (i.val : ZMod L) = j.val) : i = j := by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hr),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hr)] at hv
    exact Fin.ext hv
  rw [show r ^ 2 = #(univ : Finset (Fin r × Fin r)) by simp [sq]]
  refine card_le_card_of_injOn f (fun p _ ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩)
    (fun p _ q _ h ↦ ?_)
  · exact fun h ↦ he (h e ⟨p.1, p.2, p.1.isLt, p.2.isLt, by simp [f]⟩)
  · exact Prod.ext (hi (sub_right_inj.mp (congrArg Prod.fst h)))
      (hi (sub_right_inj.mp (congrArg Prod.snd h)))

theorem linkFun_upState_eq (g : 𝒞) :
    linkFun (upState L) g = if g = 1 then 1 else 0 := by
  rw [linkFun_upState]
  by_cases h : g = 1
  · subst h
    simp
  · obtain ⟨e, he⟩ : ∃ e, g e ≠ 1 := by
      by_contra! h1
      exact h (funext h1)
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ e) (ite_eq_right he)

/-- The inner product with the state with `Z_e = 1` on all links is the value of the wave function
at the configuration `1`. -/
theorem stateInner_upState (φ : 𝓗) : stateInner L (upState L) φ = linkFun φ 1 := by
  rw [stateInner_eq_sum]
  simp [linkFun_upState_eq, ite_mul]

/-- A unitary operator with `Spreads` preserves the norm of the wave functions. -/
theorem Spreads.norm_sq {U : 𝓗 ≃ₗ[ℂ] 𝓗} {R : ℕ} (hU : Spreads U R) (φ : 𝓗) :
    ∑ g, ‖linkFun (U φ) g‖ ^ 2 = ∑ g, ‖linkFun φ g‖ ^ 2 := by
  have h := hU.1 φ φ
  rw [stateInner_self_eq, stateInner_self_eq] at h
  exact_mod_cast h

private def failureWeight (r : ℕ) (φ : 𝓗) (v : 𝒱) : ℝ :=
  open scoped Classical in
  ∑ g : 𝒞, if AllUp v r g then 0 else ‖linkFun φ g‖ ^ 2

private theorem failureWeight_le_one_sub {r : ℕ} {φ : 𝓗} (hφ1 : ∑ g : 𝒞, ‖linkFun φ g‖ ^ 2 = 1)
    (v : 𝒱) : failureWeight r φ v ≤ 1 - ‖linkFun φ 1‖ ^ 2 := by
  classical
  unfold failureWeight
  rw [← hφ1, ← sum_erase_eq_sub (mem_univ _)]
  conv_lhs => rw [← add_sum_erase _ _ (mem_univ (1 : 𝒞)), ite_eq_left
    (show AllUp v r 1 from fun _ _ ↦ rfl), zero_add]
  refine sum_le_sum fun g _ ↦ ?_
  split <;> first | positivity | exact le_rfl

private theorem sq_le_sum_failureWeight {r : ℕ} (hr : r ≤ L) {φ : 𝓗}
    (hφ1 : ∑ g : 𝒞, ‖linkFun φ g‖ ^ 2 = 1) (hφ0 : linkFun φ 1 = 0) :
    (r : ℝ) ^ 2 ≤ ∑ v : 𝒱, failureWeight r φ v := by
  classical
  unfold failureWeight
  rw [sum_comm]
  conv_lhs => rw [← mul_one ((r : ℝ) ^ 2), ← hφ1, mul_sum]
  refine sum_le_sum fun g _ ↦ ?_
  by_cases h : g = 1
  · simp [h, hφ0]
  · have hcount := card_failure_squares hr h
    have ha : (∑ v : 𝒱, if AllUp v r g then (0 : ℝ) else ‖linkFun φ g‖ ^ 2) =
        ∑ _v ∈ univ.filter (fun v ↦ ¬ AllUp v r g), ‖linkFun φ g‖ ^ 2 := by
      rw [sum_filter]
      exact sum_congr rfl fun v _ ↦ by by_cases hv : AllUp v r g <;> simp [hv]
    rw [ha, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (sq_nonneg _)

private theorem failureWeight_sub_le {r R : ℕ} {ψ : Fin 4 → 𝓗} {ε : ℝ}
    (hloc : ∀ v : 𝒱, ∀ O ∈ squareAlgebra v (r + 2 * R), HasNormLE O 1 → IsNearlyScalar ψ O ε)
    {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hU : Spreads U R) {c d : Fin 4 → ℂ}
    (hc1 : ∑ i, ‖c i‖ ^ 2 = 1) (hd1 : ∑ i, ‖d i‖ ^ 2 = 1) (v : 𝒱) :
    failureWeight r (U.symm (∑ i, d i • ψ i)) v - failureWeight r (U.symm (∑ i, c i • ψ i)) v ≤
      32 * ε := by
  classical
  have hnorm := hU.norm_sq
  obtain ⟨P, h1, hP⟩ := exists_failure_projection v r
  set O : Module.End ℂ 𝓗 := U.toLinearMap ∘ₗ P ∘ₗ U.symm.toLinearMap
  have h2 : HasNormLE O 1 := fun φ ↦ by
    have h3 : O φ = U (P (U.symm φ)) := rfl
    have h4 := hnorm (U.symm φ)
    rw [U.apply_symm_apply] at h4
    rw [h3, hnorm, h4, one_pow, one_mul]
    refine sum_le_sum fun g _ ↦ ?_
    rw [hP]
    split_ifs
    · simp
    · exact le_rfl
  obtain ⟨z, hz⟩ := hloc _ O (hU.2 _ _ _ h1) h2
  have h3 : ∀ φ, stateInner L φ (O φ) = (failureWeight r (U.symm φ) v : ℂ) := fun φ ↦ by
    have h4 : O φ = U (P (U.symm φ)) := rfl
    have h5 := hU.1 (U.symm φ) (P (U.symm φ))
    rw [U.apply_symm_apply] at h5
    rw [h4, h5, stateInner_eq_sum]
    unfold failureWeight
    push_cast
    refine sum_congr rfl fun g _ ↦ ?_
    rw [hP]
    split <;> simp [Complex.conj_mul']
  have h4 := norm_expectation_sub_le hz hc1
  have h5 := norm_expectation_sub_le hz hd1
  rw [h3] at h4 h5
  have h6 : ‖((failureWeight r (U.symm (∑ i, d i • ψ i)) v -
      failureWeight r (U.symm (∑ i, c i • ψ i)) v : ℝ) : ℂ)‖ ≤ 32 * ε := by
    have h7 := norm_sub_le ((failureWeight r (U.symm (∑ i, d i • ψ i)) v : ℂ) - z)
      ((failureWeight r (U.symm (∑ i, c i • ψ i)) v : ℂ) - z)
    rw [sub_sub_sub_cancel_right] at h7
    push_cast
    linarith
  rw [Complex.norm_real, Real.norm_eq_abs] at h6
  exact (le_abs_self _).trans h6

/-- A bound on the squared overlap with a circuit output. The square
measurements have error `ε` in each matrix entry. Pull them back through
the circuit and average over translations. This gives an area fraction
in place of the inverse volume loss for a single link.
Compare the light cone argument of arXiv:quant-ph/0603121, lines 285–318. -/
theorem square_fidelity_bound {r R : ℕ} (hr : r ≤ L) {ψ : Fin 4 → 𝓗} {ε : ℝ}
    (horth : ∀ i j, stateInner L (ψ i) (ψ j) = if i = j then 1 else 0)
    (hloc : ∀ v : 𝒱, ∀ O ∈ squareAlgebra v (r + 2 * R), HasNormLE O 1 → IsNearlyScalar ψ O ε)
    {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hU : Spreads U R) {χ : 𝓗} (hχ : χ ∈ Submodule.span ℂ (Set.range ψ))
    (hχ1 : ∑ g : 𝒞, ‖linkFun χ g‖ ^ 2 = 1) :
    (r : ℝ) ^ 2 ≤ L ^ 2 * (1 - ‖stateInner L (U (upState L)) χ‖ ^ 2 + 32 * ε) := by
  classical
  have hnorm := hU.norm_sq
  have hinner : ∀ c d : Fin 4 → ℂ, stateInner L (∑ i, c i • ψ i) (∑ i, d i • ψ i) =
      ∑ i, star (c i) * d i := fun c d ↦ by
    rw [map_sum (stateInner L), LinearMap.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_smulₛₗ, LinearMap.smul_apply, map_sum, starRingEnd_apply, smul_eq_mul]
    congr 1
    simp only [map_smul, horth, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
      reduceIte]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hχ
  have hunit : ∀ d : Fin 4 → ℂ, ∑ g : 𝒞, ‖linkFun (∑ i, d i • ψ i) g‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 :=
    fun d ↦ by
      have h1 := hinner d d
      rw [stateInner_self_eq] at h1
      simp only [Complex.star_def, Complex.conj_mul'] at h1
      exact_mod_cast h1
  have hc1 : ∑ i, ‖c i‖ ^ 2 = 1 := by rw [← hunit, hc, hχ1]
  obtain ⟨d, hd1, hd⟩ :=
    exists_orthogonal (fun i ↦ star (stateInner L (U (upState L)) (ψ i)))
  set η := ∑ i, d i • ψ i with hη
  have hη1 : ∑ g : 𝒞, ‖linkFun η g‖ ^ 2 = 1 := (hunit d).trans hd1
  have hη0 : stateInner L (U (upState L)) η = 0 := by
    rw [hη, map_sum]
    simp only [map_smul, smul_eq_mul]
    simpa only [star_star, mul_comm] using hd
  have hover (φ : 𝓗) : stateInner L (U (upState L)) φ = linkFun (U.symm φ) 1 := by
    rw [← stateInner_upState, ← hU.1 (upState L) (U.symm φ), U.apply_symm_apply]
  rw [hover] at hη0 ⊢
  have hχ'1 : ∑ g, ‖linkFun (U.symm χ) g‖ ^ 2 = 1 := by
    rw [← hnorm, U.apply_symm_apply, hχ1]
  have hη'1 : ∑ g, ‖linkFun (U.symm η) g‖ ^ 2 = 1 := by
    rw [← hnorm, U.apply_symm_apply, hη1]
  have hlow := sq_le_sum_failureWeight hr hη'1 hη0
  have hwη (v : 𝒱) : failureWeight r (U.symm η) v ≤ 1 - ‖linkFun (U.symm χ) 1‖ ^ 2 + 32 * ε := by
    have hsub := failureWeight_sub_le hloc hU hc1 hd1 v
    rw [hc, ← hη] at hsub
    linarith [failureWeight_le_one_sub (r := r) hχ'1 v]
  refine hlow.trans ((sum_le_sum fun v _ ↦ hwη v).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, ZMod.card]
  push_cast
  rw [sq (L : ℝ)]

/-- **The estimate on one torus**: `1 - δ ≤ 2 L² (δ + 32 ε)`. Here `χ` is a unit vector in the span
of the four states, `δ` is the square of its distance from `U Ω₀`, where `Ω₀` is the state with
`Z_e = 1` on all links and `U` enlarges squares by at most `R`, and `ε` is the error of the local
indistinguishability on squares of side `1 + 2R`. -/
theorem one_sub_le_of_spreads {R : ℕ} {ψ : Fin 4 → 𝓗} {ε : ℝ}
    (horth : ∀ i j, stateInner L (ψ i) (ψ j) = if i = j then 1 else 0)
    (hloc : ∀ v : 𝒱, ∀ O ∈ squareAlgebra v (1 + 2 * R), HasNormLE O 1 → IsNearlyScalar ψ O ε)
    {U : 𝓗 ≃ₗ[ℂ] 𝓗} (hU : Spreads U R) {χ : 𝓗} (hχ : χ ∈ Submodule.span ℂ (Set.range ψ))
    (hχ1 : ∑ g : 𝒞, ‖linkFun χ g‖ ^ 2 = 1) {δ : ℝ}
    (hδ : ∑ g : 𝒞, ‖linkFun χ g - linkFun (U (upState L)) g‖ ^ 2 = δ) :
    1 - δ ≤ 2 * L ^ 2 * (δ + 32 * ε) := by
  classical
  have hnorm := hU.norm_sq
  have hlin : ∀ φ φ' : 𝓗, linkFun (φ - φ') = linkFun φ - linkFun φ' :=
    fun φ φ' ↦ map_sub (linkFunHom (L := L)) φ φ'
  have hmain := square_fidelity_bound (r := 1) NeZero.one_le horth hloc hU hχ hχ1
  set χ' := U.symm χ
  have hχU : U χ' = χ := U.apply_symm_apply χ
  have hδ' : ∑ g : 𝒞, ‖linkFun χ' g - linkFun (upState L) g‖ ^ 2 = δ := by
    have h1 := hnorm (χ' - upState L)
    rw [map_sub, hχU, hlin, hlin] at h1
    exact h1.symm.trans hδ
  have hs : stateInner L (U (upState L)) χ = linkFun χ' 1 := by
    rw [← stateInner_upState, ← hU.1 (upState L) χ', hχU]
  rw [hs, Nat.cast_one, one_pow] at hmain
  have hχ' : ∑ g, ‖linkFun χ' g‖ ^ 2 = 1 := by rw [← hnorm, hχU, hχ1]
  have hle : 1 - ‖linkFun χ' 1‖ ^ 2 ≤ δ := by
    rw [← hχ', ← sum_erase_eq_sub (mem_univ _), ← hδ']
    refine (sum_le_sum fun g hg ↦ ?_).trans (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
    rw [linkFun_upState_eq, ite_eq_right (ne_of_mem_erase hg), sub_zero]
  have hc : 0 ≤ δ := hδ' ▸ sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [mul_le_mul_of_nonneg_left hle (sq_nonneg (L : ℝ))]

/-! ### The theorems -/

/-- **No low state is close to a product state after a unitary operator with a bounded light cone.**
The distance is at least `1 / (2 L)`, for all large `L`. -/
theorem HasTwoFieldLocalOrder.not_spreads {κ b J h : ℝ} (H : HasTwoFieldLocalOrder κ b J h) :
    ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∃ L₁ : ℕ → ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        IsLowStates L κ b J h C c g ψ ∧ ∀ R, L₁ R ≤ L → ∀ U, Spreads U R →
          ∀ χ ∈ Submodule.span ℂ (Set.range ψ), ∑ g, ‖linkFun χ g‖ ^ 2 = 1 →
            (1 / (2 * L)) ^ 2 ≤ ∑ g, ‖linkFun χ g - linkFun (U (upState L)) g‖ ^ 2 := by
  obtain ⟨C, c, g, hc, hg, L₀, C', c', L', hc', H⟩ := H
  -- the error is smaller than `1 / L²`
  have hsmall : ∀ r, ∃ N : ℕ, ∀ L : ℕ, N ≤ L →
      64 * (L : ℝ) ^ 2 * (C' r * Real.exp (-(c' r * L))) ≤ 1 / 4 := fun r ↦ by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (hc' r))
    have h2 := h1.const_mul (64 * C' r / c' r ^ 2)
    rw [mul_zero] at h2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))
    refine ⟨N, fun L hL ↦ (le_of_eq ?_).trans (hN L hL)⟩
    have := (hc' r).ne'
    simp only [Function.comp_apply]
    field_simp
  choose N hN using hsmall
  refine ⟨C, c, g, hc, hg, L₀, fun R ↦ max (L' (1 + 2 * R)) (N (1 + 2 * R)), fun L _ hL ↦ ?_⟩
  obtain ⟨ψ, h1, h2⟩ := H L hL
  refine ⟨ψ, h1, fun R hR U hU χ hχ hχ1 ↦ ?_⟩
  obtain ⟨hR1, hR2⟩ := max_le_iff.1 hR
  have h3 := one_sub_le_of_spreads (ε := C' (1 + 2 * R) * Real.exp (-(c' (1 + 2 * R) * L))) h1.1
    (fun v O hO hO1 ↦ by simpa only [one_mul] using h2 _ hR1 v O hO 1 zero_le_one hO1) hU hχ hχ1 rfl
  have h4 := hN _ L hR2
  set δ := ∑ g, ‖linkFun χ g - linkFun (U (upState L)) g‖ ^ 2
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  by_contra h5
  rw [not_le, div_pow, one_pow, lt_div_iff₀ (by positivity), mul_pow] at h5
  have h6 : 0 ≤ δ := sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [mul_nonneg h6 (sub_nonneg.2 (one_le_pow₀ (n := 2) hL1))]

/-- **No low state is prepared by a circuit of bounded depth.** For all `s`, `D` and all large `L`,
every unit vector in the span of the four low states has at least the distance `1 / (2 L)` from
every state that a circuit of depth `D` with gates on squares of side `s` makes of a product state.
-/
theorem HasTwoFieldLocalOrder.not_circuit {κ b J h : ℝ} (H : HasTwoFieldLocalOrder κ b J h) :
    ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∃ L₁ : ℕ → ℕ → ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        IsLowStates L κ b J h C c g ψ ∧ ∀ s D, L₁ s D ≤ L → ∀ U Ω, IsCircuit s D U →
          IsProductState Ω → ∀ χ ∈ Submodule.span ℂ (Set.range ψ),
            ∑ g, ‖linkFun χ g‖ ^ 2 = 1 →
              (1 / (2 * L)) ^ 2 ≤ ∑ g, ‖linkFun χ g - linkFun (U Ω) g‖ ^ 2 := by
  obtain ⟨C, c, g, hc, hg, L₀, L₁, H⟩ := H.not_spreads
  refine ⟨C, c, g, hc, hg, L₀, fun s D ↦ L₁ (1 + D * s), fun L _ hL ↦ ?_⟩
  obtain ⟨ψ, h1, h2⟩ := H L hL
  refine ⟨ψ, h1, fun s D hs U Ω hU hΩ χ hχ hχ1 ↦ ?_⟩
  obtain ⟨W, hW, rfl⟩ := hΩ.exists_layer one_pos
  exact h2 _ hs (U * W) (hU.spreads.mul hW.spreads) χ hχ hχ1

/-- **The deconfined phase is not connected to product states by circuits of bounded depth**, up to
the critical point. `l` is the critical value of the `ℤ₂` gauge theory. See the module docstring. -/
theorem exists_lowStates_not_circuit : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J κ₀ : ℝ}, 0 < b → 0 < J → κ₀ < l * b / 2 →
      ∃ h₀ > 0, ∀ κ h : ℝ, |κ| ≤ κ₀ → |h| ≤ h₀ →
        ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∃ L₁ : ℕ → ℕ → ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
          ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
            IsLowStates L κ b J h C c g ψ ∧ ∀ s D, L₁ s D ≤ L → ∀ U Ω, IsCircuit s D U →
              IsProductState Ω → ∀ χ ∈ Submodule.span ℂ (Set.range ψ),
                ∑ g, ‖linkFun χ g‖ ^ 2 = 1 →
                  (1 / (2 * L)) ^ 2 ≤ ∑ g, ‖linkFun χ g - linkFun (U Ω) g‖ ^ 2 := by
  obtain ⟨l, hl, h1, h2⟩ := exists_twoFieldLocalOrder_rectangle
  refine ⟨l, hl, h1, fun {b J κ₀} hb hJ hκ₀ ↦ ?_⟩
  obtain ⟨h₀, hh₀, h3⟩ := h2 hb hJ hκ₀
  exact ⟨h₀, hh₀, fun κ h hκ hh ↦ (h3 κ h hκ hh).not_circuit⟩

end LGT.Z2

end
