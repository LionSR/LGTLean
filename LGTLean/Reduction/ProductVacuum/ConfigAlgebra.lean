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
is in the vacuum at these sites, `|y⟩ ↦ |x ∪ y⟩`, and annihilates the others. The
creation operator of `x` applied to the vacuum `|o⟩` is `|x⟩`. So the functions on
configurations form an algebra, the operator `creation σ T = Σ_x T(x) a†_x` being multiplication by
`T`.

**Exchange factors.** The excitations may be created with a factor, `|y⟩ ↦ σ(x, y) |x ∪ y⟩`, with
`σ` an exchange factor (`LGT.ProductVacuum.ExchangeFactor`). For spins and bosons `σ = 1` and the
algebra is commutative. For fermions `σ(x, y)` is the sign that orders the fermions of `x` and `y`,
relative to the vacuum `o`; the creation operator of a configuration of even total parity commutes
with all others. Such configurations are called central. Example: two modes in the order
`1 < 2` have `a†_1 |2⟩ = |12⟩` and `a†_2 |1⟩ = -|12⟩`; the pair `{1, 2}` is central, and `{1}` and
`{2}` are not.

An operator supported on a set of sites, or for fermions an even operator of the modes of these
sites (`LGT.ProductVacuum.IsLocal`), commutes with the creation operators of the
configurations that are not excited there, and a function `w` of the configuration that does not
see the excitations of `T` commutes with `creation σ T`. A function `ε` that is additive over
disjoint excitations, such as a sum of one-site energies, acts as a derivation:
`[ε, creation σ T] = creation σ (ε T)`.

This file mentions no gauge theory; it belongs in QICLean. It is stated here for the
perturbation of product vacua (`LGTLean/Reduction/ProductVacuum/Gap.lean`).

## Main definitions

* `LGT.ProductVacuum.excited`, `LGT.ProductVacuum.join` — the excited sites of a configuration,
  and the union of the excitations of two configurations.
* `LGT.ProductVacuum.ExchangeFactor`, `LGT.ProductVacuum.ExchangeFactor.IsCentral`.
* `LGT.ProductVacuum.IsLocal` — local matrices for an exchange factor.
* `LGT.ProductVacuum.create`, `LGT.ProductVacuum.creation` — the creation operators.

## Main results

* `LGT.ProductVacuum.commute_creation` — creation operators of central functions commute with all.
* `LGT.ProductVacuum.IsLocal.commute_creation`, `LGT.ProductVacuum.commute_creation_diag` —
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

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem join_comm {x y : Config X} (h : Apart o x y) : join o x y = join o y x := by
  funext e
  have := h e
  grind [join]

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem join_assoc (x y z : Config X) : join o (join o x y) z = join o x (join o y z) := by
  funext e
  grind [join]

/-! ### Exchange factors -/

/-- **An exchange factor**: numbers `σ(x, y)` of modulus one for the order in which the excitations
of `x` and `y` are created, `a†_x |y⟩ = σ(x, y) |x ∪ y⟩`. They depend on the states of the excited
sites, not only on the set of these sites. The condition is that
`a†_x a†_y = σ(x, y) a†_{x ∪ y}` for configurations without a common excited site. For bosons and
spins `σ = 1` (`LGT.ProductVacuum.ExchangeFactor.trivial`); for fermions it is a sign, the one of
the Jordan–Wigner strings. -/
structure ExchangeFactor where
  /-- The factor `σ(x, y)`. -/
  factor : Config X → Config X → ℂ
  /-- The factors have modulus one. -/
  norm_factor : ∀ x y, ‖factor x y‖ = 1
  /-- `a†_x |o⟩ = |x⟩`. -/
  factor_vacuum : ∀ x, factor x o = 1
  /-- The product of creation operators is associative. -/
  cocycle : ∀ x y z, Apart o x y → Apart o x z → Apart o y z →
    factor y z * factor x (join o y z) = factor x y * factor (join o x y) z

/-- The exchange factor of bosons and spins. -/
def ExchangeFactor.trivial : ExchangeFactor o where
  factor _ _ := 1
  norm_factor _ _ := norm_one
  factor_vacuum _ := rfl
  cocycle _ _ _ _ _ _ := rfl

variable {o} (σ : ExchangeFactor o)

/-- **A central configuration**: its excitations, taken together, can be exchanged with all others
without a factor. For fermions these are the configurations of even total parity, whose separate
excitations may be odd. -/
def ExchangeFactor.IsCentral (x : Config X) : Prop :=
  ∀ y, Apart o x y → σ.factor x y = σ.factor y x

/-- A function of the configuration that vanishes outside the central configurations. -/
def ExchangeFactor.IsCentralFun (T : Config X → ℂ) : Prop :=
  ∀ x, T x ≠ 0 → σ.IsCentral x

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
/-- The creation of the vacuum configuration has the factor one. -/
theorem ExchangeFactor.factor_vacuum_left (σ : ExchangeFactor o) (y : Config X) :
    σ.factor o y = 1 := by
  have h1 := σ.cocycle o o y (fun _ ↦ .inl rfl) (fun _ ↦ .inl rfl) fun _ ↦ .inl rfl
  have h2 : join o o y = y := funext fun e ↦ by simp [join]
  rw [h2, σ.factor_vacuum, one_mul, join_vacuum] at h1
  have h3 : σ.factor o y ≠ 0 := fun h0 ↦ by simpa [h0] using σ.norm_factor o y
  exact mul_left_cancel₀ h3 (h1.trans (mul_one _).symm)

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem ExchangeFactor.isCentral_trivial (x : Config X) : (trivial o).IsCentral x :=
  fun _ _ ↦ rfl

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem ExchangeFactor.isCentralFun_trivial (T : Config X → ℂ) : (trivial o).IsCentralFun T :=
  fun _ _ ↦ isCentral_trivial _

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
variable {σ} in
/-- A function that vanishes where a central function does is central. -/
theorem ExchangeFactor.IsCentralFun.mono {S T : Config X → ℂ} (hT : σ.IsCentralFun T)
    (h : ∀ x, S x ≠ 0 → T x ≠ 0) : σ.IsCentralFun S :=
  fun x hx ↦ hT x (h x hx)

/-! ### Creation operators -/

/-- **The creation operator** of the excitations of `x`: `|y⟩ ↦ σ(x, y) |x ∪ y⟩` if `x` and `y` have
no common excited site, and `|y⟩ ↦ 0` otherwise. -/
def create (x : Config X) : L1 (Config X) →L[ℂ] L1 (Config X) :=
  ofColumns fun y ↦ if Apart o x y then σ.factor x y • ket (join o x y) else 0

theorem create_ket (x y : Config X) :
    create σ x (ket y) = if Apart o x y then σ.factor x y • ket (join o x y) else 0 :=
  ofColumns_ket _ y

theorem create_trivial_ket (x y : Config X) :
    create (.trivial o) x (ket y) = if Apart o x y then ket (join o x y) else 0 := by
  rw [create_ket]
  exact if_congr Iff.rfl (one_smul ℂ _) rfl

theorem create_vacuum (x : Config X) : create σ x (ket o) = ket x := by
  rw [create_ket, ite_eq_left fun _ ↦ Or.inr rfl, join_vacuum, σ.factor_vacuum, one_smul]

variable {σ} in
/-- The creation operator of a central configuration commutes with all creation operators. -/
theorem commute_create {x : Config X} (hx : σ.IsCentral x) (y : Config X) :
    Commute (create σ x) (create σ y) := by
  refine ext_ket fun z ↦ ?_
  have key : ∀ x y : Config X, (create σ x * create σ y) (ket z) =
      if Apart o y z ∧ Apart o x z ∧ Apart o x y then
        (σ.factor x y * σ.factor (join o x y) z) • ket (join o (join o x y) z) else 0 := by
    intro x y
    rw [mul_apply_eq_comp, create_ket σ y]
    by_cases hyz : Apart o y z
    · rw [ite_eq_left hyz, map_smul, create_ket, smul_ite, smul_zero, smul_smul]
      have hiff : Apart o x (join o y z) ↔ Apart o y z ∧ Apart o x z ∧ Apart o x y := by
        refine ⟨fun h ↦ ⟨hyz, fun e ↦ ?_, fun e ↦ ?_⟩, fun ⟨_, h1, h2⟩ e ↦ ?_⟩
        · have := h e
          have := hyz e
          grind [join]
        · have := h e
          grind [join]
        · have := h1 e
          have := h2 e
          grind [join]
      by_cases h : Apart o x (join o y z)
      · obtain ⟨-, h1, h2⟩ := hiff.1 h
        rw [ite_eq_left h, ite_eq_left (hiff.1 h), σ.cocycle x y z h2 h1 hyz, join_assoc]
      · rw [ite_eq_right h, ite_eq_right (hiff.not.1 h)]
    · rw [ite_eq_right hyz, map_zero, ite_eq_right fun h ↦ hyz h.1]
  rw [key, key]
  by_cases h : Apart o y z ∧ Apart o x z ∧ Apart o x y
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, fun e ↦ (h.2.2 e).symm⟩, hx y h.2.2,
      join_comm o h.2.2]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ⟨h'.2.1, h'.1, fun e ↦ (h'.2.2 e).symm⟩]

/-- **The creation operator of a function** `T` of the configuration, `Σ_x T(x) a†_x`:
multiplication by `T` in the algebra of excitations. -/
def creation (T : Config X → ℂ) : L1 (Config X) →L[ℂ] L1 (Config X) :=
  ∑ x, T x • create σ x

theorem creation_ket (T : Config X → ℂ) (y : Config X) :
    creation σ T (ket y) = ∑ x, T x • create σ x (ket y) := by
  simp [creation]

theorem creation_vacuum_apply (T : Config X → ℂ) (x : Config X) :
    creation σ T (ket o) x = T x := by
  simp [creation_ket, create_vacuum, ket_apply]

theorem creation_add (S T : Config X → ℂ) :
    creation σ (S + T) = creation σ S + creation σ T := by
  simp [creation, add_smul, Finset.sum_add_distrib]

theorem creation_zero : creation σ (0 : Config X → ℂ) = 0 := by
  have h := creation_add σ (0 : Config X → ℂ) 0
  rwa [add_zero, left_eq_add] at h

theorem creation_neg (T : Config X → ℂ) : creation σ (-T) = -creation σ T := by
  have h := creation_add σ T (-T)
  rw [add_neg_cancel, creation_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem continuous_creation : Continuous (creation σ) := by
  unfold creation
  fun_prop

variable {σ} in
/-- The creation operator of a central function commutes with all others. -/
theorem commute_creation {T : Config X → ℂ} (hT : σ.IsCentralFun T) (S : Config X → ℂ) :
    Commute (creation σ T) (creation σ S) :=
  Commute.sum_left _ _ _ fun x _ ↦ Commute.sum_right _ _ _ fun y _ ↦ by
    by_cases hx : T x = 0
    · rw [hx, zero_smul]
      exact Commute.zero_left _
    · exact ((commute_create (hT x hx) y).smul_left _).smul_right _

/-- An operator that commutes with the creation operators of the configurations on which `T` does
not vanish commutes with `creation σ T`. -/
theorem commute_creation_of_forall {T : Config X → ℂ} {A : L1 (Config X) →L[ℂ] L1 (Config X)}
    (h : ∀ x, T x ≠ 0 → Commute (create σ x) A) : Commute (creation σ T) A :=
  Commute.sum_left _ _ _ fun x _ ↦ by
    by_cases hx : T x = 0
    · rw [hx, zero_smul]
      exact Commute.zero_left _
    · exact (h x hx).smul_left _

/-! ### Local matrices -/

/-- **A matrix local on `S`** for the exchange factor `σ`: it commutes with the creation of
excitations outside `S`, and does not change which sites outside `S` are excited. For `σ = 1` the
matrices supported on `S` are local (`LGT.ProductVacuum.isLocal_of_mem_supportedOperators`); for
fermions, the even operators of the modes of `S`, whose matrices carry the strings of the sites
between those of `S`. -/
structure IsLocal (S : Finset E) (A : Matrix (Config X) (Config X) ℂ) : Prop where
  /-- The matrix commutes with the creation of excitations outside `S`. -/
  commute : ∀ x : Config X, (∀ e ∈ S, x e = o e) → Commute (create σ x) (ofMatrix A)
  /-- The matrix preserves the set of excited sites outside `S`. -/
  excited_iff : ∀ x y, A x y ≠ 0 → ∀ e ∉ S, (x e = o e ↔ y e = o e)

variable {σ} in
/-- **Local matrices by their entries**: a matrix `A` that changes no site outside `S` is local if
its entries between configurations with additional excitations `x` outside `S` are given by
`⟨x ∪ z| A |x ∪ y⟩ σ(x, y) = σ(x, z) ⟨z| A |y⟩`. -/
theorem isLocal_of_apply {A : Matrix (Config X) (Config X) ℂ} {S : Finset E}
    (h0 : ∀ z y, A z y ≠ 0 → ∀ e ∉ S, z e = y e)
    (h1 : ∀ x y z, (∀ e ∈ S, x e = o e) → Apart o x y → Apart o x z → (∀ e ∉ S, z e = y e) →
      A (join o x z) (join o x y) * σ.factor x y = σ.factor x z * A z y) : IsLocal σ S A := by
  refine ⟨fun x hx ↦ ext_ket fun y ↦ ?_, fun x y hxy e he ↦ by rw [h0 x y hxy e he]⟩
  have h0' : ∀ z y, ¬ (∀ e ∉ S, z e = y e) → A z y = 0 := fun z y h ↦
    not_not.1 fun h' ↦ h (h0 z y h')
  ext w
  rw [mul_apply_eq_comp, mul_apply_eq_comp, create_ket,
    apply_eq_sum (create σ x)]
  simp only [ofMatrix_ket_apply, create_ket, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hxy : Apart o x y
  · rw [ite_eq_left hxy, map_smul, PiLp.smul_apply, smul_eq_mul, ofMatrix_ket_apply]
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
      · rw [ite_eq_left hxz, hjz, PiLp.smul_apply, ket_apply, ite_eq_left rfl, smul_eq_mul, mul_one,
          mul_comm, ← h1 x y z hx hxy hxz hzy, hjz, mul_comm]
      · intro z' _ hne
        by_cases hz' : ∀ e ∉ S, z' e = y e
        · split_ifs with h
          · rw [PiLp.smul_apply, ket_apply, ite_eq_right, smul_zero, mul_zero]
            rintro rfl
            refine hne (funext fun e ↦ ?_)
            have := h e
            grind [join]
          · simp
        · rw [h0' _ _ hz', zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [h0' _ _ hw, mul_zero]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzy : ∀ e ∉ S, z e = y e
      · split_ifs with h
        · rw [PiLp.smul_apply, ket_apply, ite_eq_right, smul_zero, mul_zero]
          rintro rfl
          exact hw fun e he ↦ by simp [join, hzy e he]
        · simp
      · rw [h0' _ _ hzy, zero_mul]
  · rw [ite_eq_right hxy, map_zero]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hzy : ∀ e ∉ S, z e = y e
    · rw [ite_eq_right, PiLp.zero_apply, mul_zero]
      refine fun h ↦ hxy fun e ↦ ?_
      by_cases he : e ∈ S
      · exact Or.inl (hx e he)
      · rw [← hzy e he]
        exact h e
    · rw [h0' _ _ hzy, zero_mul]

/-- **A supported matrix is local** for the trivial exchange factor: it commutes with the creation
of excitations elsewhere. -/
theorem isLocal_of_mem_supportedOperators {A : Matrix (Config X) (Config X) ℂ} {S : Finset E}
    (hA : A ∈ supportedOperators X S) : IsLocal (.trivial o) S A := by
  obtain ⟨h0, h1⟩ := mem_supportedOperators_iff.mp hA
  refine isLocal_of_apply (fun z y h e he ↦ by_contra fun hne ↦ h (h0 z y ⟨e, he, hne⟩))
    fun x y z hx hxy hxz hzy ↦ ?_
  change _ * (1 : ℂ) = 1 * _
  rw [mul_one, one_mul]
  refine h1 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e he ↦ ?_) hzy
  · simp [join, hx e he]
  · simp [join, hx e he]
  · simp [join, hzy e he]

variable {σ} in
/-- A local matrix commutes with `creation σ T` when the configurations on which `T` does not vanish
are not excited on its support. -/
theorem IsLocal.commute_creation {A : Matrix (Config X) (Config X) ℂ} {S : Finset E}
    (hA : IsLocal σ S A) {T : Config X → ℂ}
    (hT : ∀ x, T x ≠ 0 → ∀ e ∈ S, x e = o e) : Commute (creation σ T) (ofMatrix A) :=
  commute_creation_of_forall σ fun x hx ↦ hA.commute x (hT x hx)

/-- A function of the configuration that does not change when the excitations of `T` are added
commutes with `creation σ T`. -/
theorem commute_creation_diag {w : Config X → ℂ} {T : Config X → ℂ}
    (h : ∀ x, T x ≠ 0 → ∀ y, Apart o x y → w (join o x y) = w y) :
    Commute (creation σ T) (diag w) :=
  commute_creation_of_forall σ fun x hx ↦ ext_ket fun y ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_ket, map_smul,
      create_ket]
    split_ifs with hxy
    · rw [map_smul, diag_ket, h x hx y hxy, smul_comm]
    · simp

/-- An additive function `ε` satisfies `ε a†_x = a†_x ε + ε(x) a†_x`. -/
theorem diag_mul_create {ε : Config X → ℂ}
    (hε : ∀ x y, Apart o x y → ε (join o x y) = ε x + ε y) (x : Config X) :
    diag ε * create σ x = create σ x * diag ε + ε x • create σ x := by
  refine ext_ket fun y ↦ ?_
  simp only [mul_apply_eq_comp, add_apply, smul_apply, diag_ket, map_smul, create_ket]
  split_ifs with hxy
  · rw [map_smul, diag_ket, hε x y hxy]
    module
  · simp

/-- **An additive function is a derivation**: if `ε(x ∪ y) = ε(x) + ε(y)` for configurations with
no common excited site, then `ε a†(T) = a†(T) ε + a†(ε T)`. -/
theorem diag_mul_creation {ε : Config X → ℂ}
    (hε : ∀ x y, Apart o x y → ε (join o x y) = ε x + ε y) (T : Config X → ℂ) :
    diag ε * creation σ T = creation σ T * diag ε + creation σ fun x ↦ ε x * T x := by
  simp only [creation, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_smul_comm, diag_mul_create σ hε, smul_mul_assoc]
  module

/-- The configuration `z` with the excitations of `x` removed. -/
def removeExc {E : Type*} {X : E → Type*} [∀ e, DecidableEq (X e)] (o x z : Config X) : Config X :=
    fun e ↦ if x e = o e then z e else o e

end ProductVacuum

end LGT

end
