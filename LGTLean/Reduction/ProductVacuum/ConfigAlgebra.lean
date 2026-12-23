/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.L1Operator
import QICLean.ManyBody.Sites.Support

/-!
# Creation operators over a product vacuum

A system of finitely many sites has at every site `e` a finite basis `X e` with a marked state
`o e`, the vacuum of the site. The *excited* sites of a configuration `x` are those with
`x e ≠ o e`. The creation operator of `x` places the excitations of `x` on a configuration that
is in the vacuum at these sites, `|y⟩ ↦ |x ∪ y⟩`, and annihilates the others. Creation operators
commute, they have norm at most one on `ℓ¹`, and the creation operator of `x` applied to the
vacuum `|o⟩` is `|x⟩`. So the functions on configurations form a commutative algebra, the operator
`creation o T = Σ_x T(x) a†_x` being multiplication by `T`.

An operator supported on a set of sites commutes with the creation operators of the
configurations that are not excited there, and a function `w` of the configuration that does not
see the excitations of `T` commutes with `creation o T`. A function `ε` that is additive over
disjoint excitations, such as a sum of one-site energies, acts as a derivation:
`[ε, creation o T] = creation o (ε T)`.

This file mentions no gauge theory; it belongs in QICLean. It is stated here for the
perturbation of product vacua (`LGTLean/Reduction/ProductVacuum/Gap.lean`).

## Main definitions

* `LGT.ProductVacuum.excited`, `LGT.ProductVacuum.join` — the excited sites of a configuration,
  and the union of the excitations of two configurations.
* `LGT.ProductVacuum.create`, `LGT.ProductVacuum.creation` — the creation operators.

## Main results

* `LGT.ProductVacuum.commute_creation` — creation operators commute.
* `LGT.ProductVacuum.commute_creation_ofMatrix`, `LGT.ProductVacuum.commute_creation_diag` —
  the operators commuting with a creation operator.
* `LGT.ProductVacuum.diag_mul_creation` — additive functions are derivations.
-/

open ManyBody

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (o : Config X)

/-- The excited sites of a configuration: those not in the vacuum state. -/
def excited (x : Config X) : Finset E :=
  Finset.univ.filter fun e ↦ x e ≠ o e

omit [DecidableEq E] [∀ e, Fintype (X e)] in
@[simp]
theorem mem_excited {x : Config X} {e : E} : e ∈ excited o x ↔ x e ≠ o e := by
  simp [excited]

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem excited_eq_empty_iff {x : Config X} : excited o x = ∅ ↔ x = o := by
  simp [Finset.ext_iff, funext_iff]

omit [DecidableEq E] [∀ e, Fintype (X e)] in
/-- A configuration other than the vacuum has an excited site. -/
theorem one_le_card_excited {x : Config X} (hx : x ≠ o) : 1 ≤ (excited o x).card := by
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, excited_eq_empty_iff]
  exact hx

/-- Two configurations have no common excited site. -/
abbrev Apart (x y : Config X) : Prop :=
  ∀ e, x e = o e ∨ y e = o e

/-- The union of the excitations of `x` and `y`: the state of `x` where `x` is excited, that of `y`
elsewhere. -/
def join (x y : Config X) : Config X := fun e ↦ if x e = o e then y e else x e

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
@[simp]
theorem join_vacuum (x : Config X) : join o x o = x := by
  funext e
  by_cases h : x e = o e <;> simp [join, h]

/-- **The creation operator** of the excitations of `x`: `|y⟩ ↦ |x ∪ y⟩` if `x` and `y` have no
common excited site, and `|y⟩ ↦ 0` otherwise. -/
def create (x : Config X) : L1 (Config X) →L[ℂ] L1 (Config X) :=
  ofColumns fun y ↦ if Apart o x y then ket (join o x y) else 0

theorem create_ket (x y : Config X) :
    create o x (ket y) = if Apart o x y then ket (join o x y) else 0 :=
  ofColumns_ket _ y

theorem create_vacuum (x : Config X) : create o x (ket o) = ket x := by
  rw [create_ket, ite_eq_left fun _ ↦ Or.inr rfl, join_vacuum]

theorem norm_create_le (x : Config X) : ‖create o x‖ ≤ 1 :=
  norm_le_of_ket zero_le_one fun y ↦ by
    rw [create_ket]
    split_ifs <;> simp [norm_ket]

/-- Creation operators commute. -/
theorem commute_create (x y : Config X) : Commute (create o x) (create o y) := by
  refine ext_ket fun z ↦ ?_
  have key : ∀ x y : Config X, (create o x * create o y) (ket z) =
      if Apart o y z ∧ Apart o x z ∧ Apart o x y then ket (join o x (join o y z)) else 0 := by
    intro x y
    rw [mul_apply_eq_comp, create_ket o y]
    by_cases hyz : Apart o y z
    · rw [ite_eq_left hyz, create_ket]
      refine if_congr ?_ rfl rfl
      refine ⟨fun h ↦ ⟨hyz, fun e ↦ ?_, fun e ↦ ?_⟩, fun ⟨_, h1, h2⟩ e ↦ ?_⟩
      · have := h e
        have := hyz e
        grind [join]
      · have := h e
        grind [join]
      · have := h1 e
        have := h2 e
        grind [join]
    · rw [ite_eq_right hyz, map_zero, ite_eq_right fun h ↦ hyz h.1]
  rw [key, key]
  by_cases h : Apart o y z ∧ Apart o x z ∧ Apart o x y
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, fun e ↦ (h.2.2 e).symm⟩]
    congr 1
    funext e
    have := h.2.2 e
    grind [join]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ⟨h'.2.1, h'.1, fun e ↦ (h'.2.2 e).symm⟩]

/-- **The creation operator of a function** `T` of the configuration, `Σ_x T(x) a†_x`:
multiplication by `T` in the algebra of excitations. -/
def creation (T : Config X → ℂ) : L1 (Config X) →L[ℂ] L1 (Config X) :=
  ∑ x, T x • create o x

theorem creation_ket (T : Config X → ℂ) (y : Config X) :
    creation o T (ket y) = ∑ x, T x • create o x (ket y) := by
  simp [creation]

theorem creation_vacuum_apply (T : Config X → ℂ) (x : Config X) :
    creation o T (ket o) x = T x := by
  simp [creation_ket, create_vacuum, ket_apply]

theorem creation_add (S T : Config X → ℂ) :
    creation o (S + T) = creation o S + creation o T := by
  simp [creation, add_smul, Finset.sum_add_distrib]

theorem norm_creation_le (T : Config X → ℂ) : ‖creation o T‖ ≤ ∑ x, ‖T x‖ :=
  norm_sum_le_of_le _ fun x _ ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_create_le o x)

theorem continuous_creation : Continuous (creation o) := by
  unfold creation
  fun_prop

theorem commute_creation (S T : Config X → ℂ) : Commute (creation o S) (creation o T) :=
  Commute.sum_left _ _ _ fun x _ ↦ Commute.sum_right _ _ _ fun y _ ↦
    ((commute_create o x y).smul_left _).smul_right _

/-- An operator that commutes with the creation operators of the configurations on which `T` does
not vanish commutes with `creation o T`. -/
theorem commute_creation_of_forall {T : Config X → ℂ} {A : L1 (Config X) →L[ℂ] L1 (Config X)}
    (h : ∀ x, T x ≠ 0 → Commute (create o x) A) : Commute (creation o T) A :=
  Commute.sum_left _ _ _ fun x _ ↦ by
    by_cases hx : T x = 0
    · rw [hx, zero_smul]
      exact Commute.zero_left _
    · exact (h x hx).smul_left _

/-- **A supported operator commutes with the creation of excitations elsewhere.** -/
theorem commute_create_ofMatrix {A : Matrix (Config X) (Config X) ℂ} {S : Finset E}
    (hA : A ∈ supportedOperators X S) {x : Config X} (hx : ∀ e ∈ S, x e = o e) :
    Commute (create o x) (ofMatrix A) := by
  obtain ⟨h0, h1⟩ := mem_supportedOperators_iff.mp hA
  refine ext_ket fun y ↦ ?_
  ext w
  rw [mul_apply_eq_comp, mul_apply_eq_comp, create_ket,
    apply_eq_sum (create o x)]
  simp only [ofMatrix_ket_apply, create_ket, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hxy : Apart o x y
  · rw [ite_eq_left hxy, ofMatrix_ket_apply]
    by_cases hw : ∀ e ∉ S, w e = join o x y e
    · -- The configuration `w` with the excitations of `x` removed.
      set z : Config X := fun e ↦ if x e = o e then w e else o e with hz
      have hxz : Apart o x z := fun e ↦ by
        by_cases h : x e = o e
        · exact Or.inl h
        · exact Or.inr (by simp [hz, h])
      have hjz : join o x z = w := by
        funext e
        by_cases h : x e = o e
        · simp [join, hz, h]
        · have := hw e fun he ↦ h (hx e he)
          simp [join, h, this]
      have hzy : ∀ e ∉ S, z e = y e := fun e he ↦ by
        have := hw e he
        have := hxy e
        grind [join]
      rw [Finset.sum_eq_single z]
      · rw [ite_eq_left hxz, hjz, ket_apply, ite_eq_left rfl, mul_one]
        refine (h1 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_) hw hzy).symm
        · simp [hz, hx e he]
        · simp [join, hx e he]
      · intro z' _ hne
        by_cases hz' : ∀ e ∉ S, z' e = y e
        · split_ifs with h
          · rw [ket_apply, ite_eq_right, mul_zero]
            rintro rfl
            refine hne (funext fun e ↦ ?_)
            have := h e
            grind [join]
          · simp
        · push Not at hz'
          rw [h0 _ _ hz', zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [h0 _ _ (by push Not at hw; exact hw)]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzy : ∀ e ∉ S, z e = y e
      · split_ifs with h
        · rw [ket_apply, ite_eq_right, mul_zero]
          rintro rfl
          exact hw fun e he ↦ by simp [join, hzy e he]
        · simp
      · push Not at hzy
        rw [h0 _ _ hzy, zero_mul]
  · rw [ite_eq_right hxy, map_zero]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hzy : ∀ e ∉ S, z e = y e
    · rw [ite_eq_right, PiLp.zero_apply, mul_zero]
      refine fun h ↦ hxy fun e ↦ ?_
      by_cases he : e ∈ S
      · exact Or.inl (hx e he)
      · rw [← hzy e he]
        exact h e
    · push Not at hzy
      rw [h0 _ _ hzy, zero_mul]

/-- A supported operator commutes with `creation o T` when the configurations on which `T` does
not vanish are not excited on its support. -/
theorem commute_creation_ofMatrix {A : Matrix (Config X) (Config X) ℂ} {S : Finset E}
    (hA : A ∈ supportedOperators X S) {T : Config X → ℂ}
    (hT : ∀ x, T x ≠ 0 → ∀ e ∈ S, x e = o e) : Commute (creation o T) (ofMatrix A) :=
  commute_creation_of_forall o fun x hx ↦ commute_create_ofMatrix o hA (hT x hx)

/-- A function of the configuration that does not change when the excitations of `T` are added
commutes with `creation o T`. -/
theorem commute_creation_diag {w : Config X → ℂ} {T : Config X → ℂ}
    (h : ∀ x, T x ≠ 0 → ∀ y, Apart o x y → w (join o x y) = w y) :
    Commute (creation o T) (diag w) :=
  commute_creation_of_forall o fun x hx ↦ ext_ket fun y ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_ket, map_smul,
      create_ket]
    split_ifs with hxy
    · rw [diag_ket, h x hx y hxy]
    · simp

/-- An additive function `ε` satisfies `ε a†_x = a†_x ε + ε(x) a†_x`. -/
theorem diag_mul_create {ε : Config X → ℂ}
    (hε : ∀ x y, Apart o x y → ε (join o x y) = ε x + ε y) (x : Config X) :
    diag ε * create o x = create o x * diag ε + ε x • create o x := by
  refine ext_ket fun y ↦ ?_
  simp only [mul_apply_eq_comp, add_apply, smul_apply, diag_ket, map_smul, create_ket]
  split_ifs with hxy
  · rw [diag_ket, hε x y hxy]
    module
  · simp

/-- **An additive function is a derivation**: if `ε(x ∪ y) = ε(x) + ε(y)` for configurations with
no common excited site, then `ε a†(T) = a†(T) ε + a†(ε T)`. -/
theorem diag_mul_creation {ε : Config X → ℂ}
    (hε : ∀ x y, Apart o x y → ε (join o x y) = ε x + ε y) (T : Config X → ℂ) :
    diag ε * creation o T = creation o T * diag ε + creation o fun x ↦ ε x * T x := by
  simp only [creation, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_smul_comm, diag_mul_create o hε, smul_mul_assoc]
  module

end ProductVacuum

end LGT

end
