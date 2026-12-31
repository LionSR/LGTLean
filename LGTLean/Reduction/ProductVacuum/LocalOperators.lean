/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMaxValue
import LGTLean.Reduction.ProductVacuum.ConfigAlgebra
import QICLean.Algebra.Combinatorics.BinaryCharacterSum
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Local operators over a product basis with infinitely many states per site

Let a complex vector space `M` have a basis `b` labelled by the configurations `x = (x e)_e` of
finitely many sites, each with an arbitrary set `X e` of states, finite or not, and a marked state
`o e`, the vacuum of the site. This file has

* the exchange factor of fermions (`LGT.ProductVacuum.ExchangeFactor.fermionic`): the states of the
  sites have parities `p e : X e → ℤ/2`, with `p e (o e) = 0`, and `σ(x, y)` is the sign of the
  number of pairs of an odd state of `x` at `e` and an odd state of `y` at a site before `e`;
* the creation operators on `M` (`LGT.ProductVacuum.createEnd`) and the algebra of the operators
  local on a set of sites (`LGT.ProductVacuum.localAlgebra`): those commuting with the creation of
  excitations elsewhere and with the projections on the excited states of the other sites;
* the operators of one site, with a Jordan–Wigner string if they are odd: the even ones are local,
  the odd ones commute with the creation operator of `x` up to the parity of `x`, so that a product
  with two odd factors is local (`LGT.ProductVacuum.IsOddLocal.mul_mul_mem`);
* the matrices of the operators on finitely many states of every site
  (`LGT.ProductVacuum.siteMatrix`): the matrix of a local operator is local, and has at most the
  norm of the operator.

**Parities are relative to the vacuum.** `p e a` is the parity of the state `a` minus the one of the
vacuum state `o e`. A site may be filled in the vacuum, as with a staggered mass; then its excited
states contain holes, and its odd states are those with an odd number of holes. The parity belongs
to the state and not to the site: a site with several modes has excited states of both parities.

*The smallest case.* Three sites `1 < 2 < 3` with one mode each, empty in the vacuum,
`|x⟩ = c†_1^{x_1} c†_2^{x_2} c†_3^{x_3} |0⟩`, the hopping `A = c†_1 c_3 + c†_3 c_1` and the
excitation `x = {2}`. Here `A |3⟩ = |1⟩` and `A |23⟩ = -|12⟩`, because of the string at `2`. On the
other hand `a†_2 |3⟩ = |23⟩` and `a†_2 |1⟩ = -|12⟩`. So `A a†_2 |3⟩ = -|12⟩ = a†_2 A |3⟩`: the sign
of the string is the one of the exchange factor, and the hopping between `1` and `3` commutes with
the odd creation operator between them. For two sites, one filled in the vacuum, the hopping creates
a pair of a particle and a hole, two odd excitations of even total parity.

This file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] {X : E → Type*} [∀ e, DecidableEq (X e)]

/-! ### The exchange factor of fermions -/

section Fermionic

/-- The parity of a configuration: the sum of the parities of the states of the sites. -/
def parity (p : ∀ e, X e → ZMod 2) (x : Config X) : ZMod 2 :=
  ∑ e, p e (x e)

variable (p : ∀ e, X e → ZMod 2) (r : E → E → Prop) [DecidableRel r]

/-- The number modulo two of pairs of an odd state of `x` at `e` and an odd state of `y` at a site
`e'` before `e`. -/
def exchangeExponent (x y : Config X) : ZMod 2 :=
  ∑ e, ∑ e', if r e' e then p e (x e) * p e' (y e') else 0

/-- The sign `(-1)^a` of `a : ℤ/2`. -/
def sign (a : ZMod 2) : ℂ :=
  (-1) ^ a.val

theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b :=
  ZMod.neg_one_pow_val_add a b

@[simp]
theorem sign_zero : sign 0 = 1 := by simp [sign]

theorem sign_mul_self (a : ZMod 2) : sign a * sign a = 1 := by
  rw [← sign_add, CharTwo.add_self_eq_zero, sign_zero]

theorem norm_sign (a : ZMod 2) : ‖sign a‖ = 1 := by
  simp [sign]

theorem sign_one : sign 1 = -1 := by
  rw [sign, ZMod.val_one, pow_one]

theorem sign_injective : Function.Injective sign := by
  have h : ∀ a : ZMod 2, sign a = if a = 0 then 1 else -1 := fun a ↦ by
    have : a = 0 ∨ a = 1 := by
      revert a
      decide
    rcases this with rfl | rfl <;> simp [sign_one]
  intro a b hab
  rw [h, h] at hab
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  split_ifs at hab with ha hb hb
  · rw [ha, hb]
  · exact absurd hab h1
  · exact absurd hab.symm h1
  · revert a b
    decide

/-- States with opposite signs differ by one in parity. -/
theorem eq_add_one_of_neg_sign {a a' : ZMod 2} (h : -sign a = sign a') : a' = a + 1 := by
  refine sign_injective ?_
  rw [sign_add, ← h, sign_one, mul_neg, mul_one]

variable {o : Config X}

omit [Fintype E] in
theorem parity_join_apply {p : ∀ e, X e → ZMod 2} (hp : ∀ e, p e (o e) = 0) {x y : Config X}
    (h : Apart o x y) (e : E) : p e (join o x y e) = p e (x e) + p e (y e) := by
  have := h e
  by_cases hx : x e = o e
  · simp [join, hx, hp]
  · have hy : y e = o e := this.resolve_left hx
    simp [join, hx, hy, hp]

theorem parity_join {p : ∀ e, X e → ZMod 2} (hp : ∀ e, p e (o e) = 0) {x y : Config X}
    (h : Apart o x y) : parity p (join o x y) = parity p x + parity p y := by
  simp only [parity, parity_join_apply hp h, Finset.sum_add_distrib]

theorem exchangeExponent_join_left (hp : ∀ e, p e (o e) = 0) {x y : Config X} (h : Apart o x y)
    (z : Config X) : exchangeExponent p r (join o x y) z =
      exchangeExponent p r x z + exchangeExponent p r y z := by
  simp only [exchangeExponent, parity_join_apply hp h, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
  split_ifs <;> simp

theorem exchangeExponent_join_right (hp : ∀ e, p e (o e) = 0) {x y : Config X} (h : Apart o x y)
    (z : Config X) : exchangeExponent p r z (join o x y) =
      exchangeExponent p r z x + exchangeExponent p r z y := by
  simp only [exchangeExponent, parity_join_apply hp h, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
  split_ifs <;> simp

/-- **The exchange factor of fermions** for the parities `p` of the states relative to the vacuum
and an order `r` of the sites: `σ(x, y)` is minus one to the number of pairs of an odd state of `x`
at `e` and an odd state of `y` at a site before `e`. Sites without odd states, such as the links of
a gauge theory, need not be ordered. -/
def ExchangeFactor.fermionic (hp : ∀ e, p e (o e) = 0) : ExchangeFactor o where
  factor x y := sign (exchangeExponent p r x y)
  norm_factor _ _ := norm_sign _
  factor_vacuum x := by simp [exchangeExponent, hp]
  cocycle x y z hxy _ hyz := by
    rw [← sign_add, ← sign_add, exchangeExponent_join_right p r hp hyz,
      exchangeExponent_join_left p r hp hxy]
    congr 1
    ring

/-- **The order of the odd sites**: of two different sites that both have odd states exactly one is
before the other. -/
def IsOddOrder : Prop :=
  ∀ e e' a a', e ≠ e' → p e a = 1 → p e' a' = 1 → (r e e' ↔ ¬ r e' e)

variable {p r}

omit [Fintype E] [∀ e, DecidableEq (X e)] in
theorem IsOddOrder.ite_add_ite (hr : IsOddOrder p r) {e e' : E} (hne : e ≠ e') (a : X e)
    (a' : X e') : (if r e' e then p e a * p e' a' else 0) +
      (if r e e' then p e a * p e' a' else 0) = p e a * p e' a' := by
  rcases Hypercube.zmod_two_eq_zero_or_one (p e a) with h | h
  · simp [h]
  rcases Hypercube.zmod_two_eq_zero_or_one (p e' a') with h' | h'
  · simp [h']
  have := hr e e' a a' hne h h'
  by_cases h1 : r e' e <;> simp [h1, this]

/-- **The configurations of even parity are central.** -/
theorem isCentral_fermionic (hp : ∀ e, p e (o e) = 0) (hr : IsOddOrder p r) {x : Config X}
    (hx : parity p x = 0) : (ExchangeFactor.fermionic p r hp).IsCentral x := by
  intro y hxy
  change sign _ = sign _
  have h : exchangeExponent p r x y + exchangeExponent p r y x = parity p x * parity p y := by
    have h1 : exchangeExponent p r y x =
        ∑ e, ∑ e', if r e e' then p e (x e) * p e' (y e') else 0 := by
      rw [exchangeExponent, Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ by rw [mul_comm]
    rw [h1, exchangeExponent, parity, parity, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    by_cases he : e = e'
    · subst he
      have h0 : p e (x e) * p e (y e) = 0 := by
        rcases hxy e with h | h <;> simp [h, hp]
      simp [h0]
    · exact hr.ite_add_ite he _ _
  rw [hx, zero_mul, ← CharTwo.sub_eq_add, sub_eq_zero] at h
  rw [h]

end Fermionic

/-! ### Creation operators and local operators on the space -/

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis (Config X) ℂ M)
  {o : Config X} (σ : ExchangeFactor o)

/-- The creation operator of the excitations of `x` on the space with the basis `b`. -/
def createEnd (x : Config X) : Module.End ℂ M :=
  b.constr ℂ fun y ↦ if Apart o x y then σ.factor x y • b (join o x y) else 0

theorem createEnd_basis (x y : Config X) :
    createEnd b σ x (b y) = if Apart o x y then σ.factor x y • b (join o x y) else 0 :=
  b.constr_basis ℂ _ y

variable (o) in
/-- The projection on the configurations that are excited at the site `e`. -/
def excitedProj (e : E) : Module.End ℂ M :=
  b.constr ℂ fun y ↦ if y e = o e then 0 else b y

omit [Fintype E] in
theorem excitedProj_basis (e : E) (y : Config X) :
    excitedProj b o e (b y) = if y e = o e then 0 else b y :=
  b.constr_basis ℂ _ y

omit [Fintype E] in
theorem repr_excitedProj (e : E) (m : M) (z : Config X) :
    b.repr (excitedProj b o e m) z = if z e = o e then 0 else b.repr m z := by
  have h : (Finsupp.lapply z ∘ₗ b.repr.toLinearMap) ∘ₗ excitedProj b o e =
      (if z e = o e then 0 else 1 : ℂ) • Finsupp.lapply z ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, excitedProj_basis]
    by_cases hzy : y = z
    · subst hzy
      split_ifs <;> simp
    · split_ifs <;> simp [hzy]
  have h' := LinearMap.congr_fun h m
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at h'
  refine h'.trans ?_
  split_ifs <;> simp

/-- **The algebra of the operators local on `S`**: they commute with the creation of excitations
outside `S` and with the projections on the excited states of the sites outside `S`. -/
def localAlgebra (S : Finset E) : Subalgebra ℂ (Module.End ℂ M) :=
  Subalgebra.centralizer ℂ ({A | ∃ x : Config X, (∀ e ∈ S, x e = o e) ∧ A = createEnd b σ x} ∪
    {A | ∃ e ∉ S, A = excitedProj b o e})

variable {b σ}

theorem mem_localAlgebra_iff {S : Finset E} {A : Module.End ℂ M} :
    A ∈ localAlgebra b σ S ↔ (∀ x : Config X, (∀ e ∈ S, x e = o e) → Commute A (createEnd b σ x)) ∧
      ∀ e ∉ S, Commute A (excitedProj b o e) := by
  rw [localAlgebra, Subalgebra.mem_centralizer_iff]
  constructor
  · exact fun h ↦ ⟨fun x hx ↦ (h _ (Or.inl ⟨x, hx, rfl⟩)).symm,
      fun e he ↦ (h _ (Or.inr ⟨e, he, rfl⟩)).symm⟩
  · rintro ⟨h1, h2⟩ _ (⟨x, hx, rfl⟩ | ⟨e, he, rfl⟩)
    · exact (h1 x hx).symm
    · exact (h2 e he).symm

theorem localAlgebra_mono {S S' : Finset E} (h : S ⊆ S') :
    localAlgebra b σ S ≤ localAlgebra b σ S' := fun _ hA ↦ by
  rw [mem_localAlgebra_iff] at hA ⊢
  exact ⟨fun x hx ↦ hA.1 x fun e he ↦ hx e (h he), fun e he ↦ hA.2 e fun he' ↦ he (h he')⟩

/-! ### Operators of one site, with and without a string -/

section Site

variable [DecidableEq E]

variable (b) in
/-- **An operator of the site `e`**, with a sign `s` that depends on the configuration: it maps
`|y⟩` to `s(y) Σ_a c(y_e)_a |y with a at e⟩`. For `s = 1` it is an operator of the site; for a
fermionic operator `s` is its string. -/
def IsSiteOperator (e : E) (s : Config X → ℂ) (c : X e → X e →₀ ℂ) (A : Module.End ℂ M) : Prop :=
  ∀ y, A (b y) = s y • Finsupp.linearCombination ℂ (fun a ↦ b (Function.update y e a)) (c (y e))

omit [Fintype E] in
/-- An operator of a site commutes with the projections of the other sites. -/
theorem IsSiteOperator.commute_excitedProj {e : E} {s : Config X → ℂ} {c : X e → X e →₀ ℂ}
    {A : Module.End ℂ M} (hA : IsSiteOperator b e s c A) {e' : E} (he : e' ≠ e) :
    Commute A (excitedProj b o e') := by
  refine b.ext fun y ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, excitedProj_basis, hA, map_smul]
  have h : excitedProj b o e' (Finsupp.linearCombination ℂ (fun a ↦ b (Function.update y e a))
      (c (y e))) = if y e' = o e' then 0 else
        Finsupp.linearCombination ℂ (fun a ↦ b (Function.update y e a)) (c (y e)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_smul, excitedProj_basis, Function.update_of_ne he]
    split_ifs <;> simp
  rw [h]
  split_ifs
  · simp
  · rw [hA]

variable {p : ∀ e, X e → ZMod 2} {r : E → E → Prop} [DecidableRel r]

/-- **An operator of one site that shifts the parity by `q`, with its string**, commutes with the
creation of the excitations `x` elsewhere up to the sign `(-1)^{q |x|}`, `|x|` the parity of `x`. -/
theorem IsSiteOperator.mul_createEnd (hp : ∀ e, p e (o e) = 0) (hr : IsOddOrder p r) {e : E}
    {c : X e → X e →₀ ℂ} {q : ZMod 2} (hc : ∀ a a', c a a' ≠ 0 → p e a' = p e a + q)
    {A : Module.End ℂ M}
    (hA : IsSiteOperator b e (fun y ↦ sign (q * ∑ l, if r l e then p l (y l) else 0)) c A)
    {x : Config X} (hx : x e = o e) :
    A * createEnd b (.fermionic p r hp) x =
      sign (q * parity p x) • (createEnd b (.fermionic p r hp) x * A) := by
  refine b.ext fun y ↦ ?_
  rw [mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp, createEnd_basis, hA y,
    map_smul, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  have hap : ∀ a, Apart o x (Function.update y e a) ↔ Apart o x y := fun a ↦
    forall_congr' fun e' ↦ by
      by_cases he : e' = e
      · subst he
        simp [hx]
      · rw [Function.update_of_ne he]
  simp only [map_smul, createEnd_basis, hap]
  by_cases hxy : Apart o x y
  swap
  · simp [hxy]
  have hj : join o x y e = y e := by simp [join, hx]
  have hju : ∀ a, join o x (Function.update y e a) = Function.update (join o x y) e a := fun a ↦ by
    funext e'
    by_cases he : e' = e
    · subst he
      simp [join, hx]
    · simp [join, Function.update_of_ne he]
  simp only [ite_eq_left hxy, map_smul, hA (join o x y), hj, hju, Finsupp.linearCombination_apply,
    Finsupp.sum, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' := hc _ _ (Finsupp.mem_support_iff.1 ha)
  congr 1
  change sign (exchangeExponent p r x y) * (sign _ * _) =
    sign _ * (sign _ * (_ * sign (exchangeExponent p r x (Function.update y e a))))
  -- The change of the exchange factor.
  have h1 : exchangeExponent p r x (Function.update y e a) =
      exchangeExponent p r x y + q * ∑ l, if r e l then p l (x l) else 0 := by
    simp only [exchangeExponent, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e),
      ← Finset.sum_erase_add (a := e) _ _ (Finset.mem_univ e), Function.update_self, ha', add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun e' he' ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
    · split_ifs <;> ring
  -- The string of `x`.
  have h2 : q * parity p x = q * (∑ l, if r l e then p l (x l) else 0) +
      q * ∑ l, if r e l then p l (x l) else 0 := by
    rcases Hypercube.zmod_two_eq_zero_or_one q with h | h
    · simp [h]
    subst h
    have hodd : ∃ a'', p e a'' = 1 := by
      rcases Hypercube.zmod_two_eq_zero_or_one (p e (y e)) with h0 | h0
      · exact ⟨a, by rw [ha', h0, zero_add]⟩
      · exact ⟨_, h0⟩
    obtain ⟨a'', h''⟩ := hodd
    rw [one_mul, one_mul, one_mul, parity, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l = e
    · subst hl
      simp [hx, hp]
    · have h3 := hr.ite_add_ite hl (x l) a''
      rw [h'', mul_one, add_comm] at h3
      exact h3.symm
  have h3 : (∑ l, if r l e then p l (join o x y l) else 0) =
      (∑ l, if r l e then p l (x l) else 0) + ∑ l, if r l e then p l (y l) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [parity_join_apply hp hxy]
    split_ifs <;> simp
  rw [h1, h2, h3, mul_add, sign_add, sign_add, sign_add]
  have h4 := sign_mul_self (q * ∑ l, if r e l then p l (x l) else 0)
  linear_combination (-(sign (exchangeExponent p r x y) *
    sign (q * ∑ l, if r l e then p l (x l) else 0) *
    sign (q * ∑ l, if r l e then p l (y l) else 0) * c (y e) a)) * h4

/-- **An even operator of a site is local.** -/
theorem IsSiteOperator.mem_localAlgebra (hp : ∀ e, p e (o e) = 0) (hr : IsOddOrder p r) {e : E}
    {c : X e → X e →₀ ℂ} (hc : ∀ a a', c a a' ≠ 0 → p e a' = p e a) {A : Module.End ℂ M}
    (hA : IsSiteOperator b e (fun _ ↦ 1) c A) {S : Finset E} (he : e ∈ S) :
    A ∈ localAlgebra b (.fermionic p r hp) S := by
  refine mem_localAlgebra_iff.2 ⟨fun x hx ↦ ?_, fun e' he' ↦
    hA.commute_excitedProj fun h ↦ he' (h ▸ he)⟩
  have h := IsSiteOperator.mul_createEnd (q := 0) hp hr (fun a a' h ↦ by rw [hc a a' h, add_zero])
    (A := A) (by simpa using hA) (hx e he)
  rw [zero_mul, sign_zero, one_smul] at h
  exact h

variable (b) in
/-- **An odd operator local on `S`**: it commutes with the creation of the excitations `x` outside
`S` up to the parity of `x`, and with the projections on the excited states of the sites outside
`S`. -/
structure IsOddLocal (p : ∀ e, X e → ZMod 2) (σ : ExchangeFactor o) (S : Finset E)
    (A : Module.End ℂ M) : Prop where
  mul_createEnd : ∀ x : Config X, (∀ e ∈ S, x e = o e) →
    A * createEnd b σ x = sign (parity p x) • (createEnd b σ x * A)
  commute_excitedProj : ∀ e ∉ S, Commute A (excitedProj b o e)

/-- **An odd operator of a site with its string is odd and local.** -/
theorem IsSiteOperator.isOddLocal (hp : ∀ e, p e (o e) = 0) (hr : IsOddOrder p r) {e : E}
    {c : X e → X e →₀ ℂ} (hc : ∀ a a', c a a' ≠ 0 → p e a' = p e a + 1) {A : Module.End ℂ M}
    (hA : IsSiteOperator b e (fun y ↦ sign (∑ l, if r l e then p l (y l) else 0)) c A)
    {S : Finset E} (he : e ∈ S) : IsOddLocal b p (.fermionic p r hp) S A where
  mul_createEnd x hx := by
    have h := IsSiteOperator.mul_createEnd (q := 1) hp hr hc (A := A) (by simpa using hA) (hx e he)
    simpa using h
  commute_excitedProj e' he' := hA.commute_excitedProj fun h ↦ he' (h ▸ he)

omit [DecidableEq E] in
/-- **A product with two odd factors is local.** -/
theorem IsOddLocal.mul_mul_mem {S : Finset E} {A B C : Module.End ℂ M} (hA : IsOddLocal b p σ S A)
    (hC : C ∈ localAlgebra b σ S) (hB : IsOddLocal b p σ S B) : A * C * B ∈ localAlgebra b σ S := by
  rw [mem_localAlgebra_iff] at hC ⊢
  refine ⟨fun x hx ↦ ?_, fun e he ↦
    ((hA.commute_excitedProj e he).mul_left (hC.2 e he)).mul_left (hB.commute_excitedProj e he)⟩
  change A * C * B * createEnd b σ x = createEnd b σ x * (A * C * B)
  rw [mul_assoc, hB.mul_createEnd x hx, mul_smul_comm, ← mul_assoc, mul_assoc A C,
    (hC.1 x hx).eq, ← mul_assoc, hA.mul_createEnd x hx, smul_mul_assoc, smul_mul_assoc, smul_smul,
    sign_mul_self, one_smul]
  simp only [mul_assoc]

end Site

/-! ### The matrix on finitely many states of every site -/

section Matrix

variable [DecidableEq E] (s : ∀ e, Finset (X e))

/-- The configurations of the chosen states as configurations of all states. -/
def incl (y : Config fun e ↦ s e) : Config X := fun e ↦ (y e : X e)

omit [Fintype E] [∀ e, DecidableEq (X e)] [DecidableEq E] in
theorem incl_injective : Function.Injective (incl s) := fun _ _ h ↦
  funext fun e ↦ Subtype.ext (congrFun h e)

variable {s} in
omit [Fintype E] [DecidableEq E] in
theorem incl_join {o' : Config fun e ↦ s e} (ho : incl s o' = o) (x y : Config fun e ↦ s e) :
    incl s (join o' x y) = join o (incl s x) (incl s y) := by
  subst ho
  funext e
  simp only [incl, join, Subtype.ext_iff]
  split_ifs with h <;> simp [h]

variable {s} in
omit [Fintype E] [∀ e, DecidableEq (X e)] [DecidableEq E] in
theorem apart_incl {o' : Config fun e ↦ s e} (ho : incl s o' = o) (x y : Config fun e ↦ s e) :
    Apart o (incl s x) (incl s y) ↔ Apart o' x y := by
  subst ho
  simp only [Apart, incl, Subtype.ext_iff]

/-- The exchange factor on the configurations of the chosen states. -/
def ExchangeFactor.restrict (σ : ExchangeFactor o) {o' : Config fun e ↦ s e}
    (ho : incl s o' = o) : ExchangeFactor o' where
  factor x y := σ.factor (incl s x) (incl s y)
  norm_factor _ _ := σ.norm_factor _ _
  factor_vacuum x := by rw [ho, σ.factor_vacuum]
  cocycle x y z hxy hxz hyz := by
    rw [incl_join ho, incl_join ho]
    exact σ.cocycle _ _ _ ((apart_incl ho _ _).2 hxy) ((apart_incl ho _ _).2 hxz)
      ((apart_incl ho _ _).2 hyz)

variable (b) in
/-- The state with given amplitudes on the configurations of the chosen states. -/
def siteEmb : (Config (fun e ↦ s e) → ℂ) →ₗ[ℂ] M :=
  Fintype.linearCombination ℂ fun y ↦ b (incl s y)

variable (b) in
/-- The amplitudes of a state on the configurations of the chosen states. -/
def siteCoord : M →ₗ[ℂ] (Config (fun e ↦ s e) → ℂ) :=
  LinearMap.pi fun z ↦ Finsupp.lapply (incl s z) ∘ₗ b.repr.toLinearMap

variable (b) in
/-- **The matrix of an operator** on the configurations of the chosen states. -/
def siteMatrix (A : Module.End ℂ M) : Matrix (Config fun e ↦ s e) (Config fun e ↦ s e) ℂ :=
  Matrix.of fun z y ↦ b.repr (A (b (incl s y))) (incl s z)

omit [∀ e, DecidableEq (X e)] [Fintype E] [DecidableEq E] in
theorem siteCoord_apply (m : M) (z : Config fun e ↦ s e) :
    siteCoord b s m z = b.repr m (incl s z) := rfl

omit [∀ e, DecidableEq (X e)] in
theorem siteEmb_single (y : Config fun e ↦ s e) [DecidableEq (Config fun e ↦ s e)] :
    siteEmb b s (Pi.single y 1) = b (incl s y) := by
  simp [siteEmb]

omit [∀ e, DecidableEq (X e)] in
theorem siteCoord_siteEmb (f : Config (fun e ↦ s e) → ℂ) : siteCoord b s (siteEmb b s f) = f := by
  classical
  funext z
  rw [siteCoord_apply, siteEmb, Fintype.linearCombination_apply, map_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, (incl_injective s).eq_iff]

omit [∀ e, DecidableEq (X e)] in
theorem siteEmb_injective : Function.Injective (siteEmb b s) :=
  Function.LeftInverse.injective (siteCoord_siteEmb s)

omit [∀ e, DecidableEq (X e)] in
theorem siteMatrix_mulVec (A : Module.End ℂ M) (f : Config (fun e ↦ s e) → ℂ) :
    siteMatrix b s A *ᵥ f = siteCoord b s (A (siteEmb b s f)) := by
  funext z
  rw [siteCoord_apply, siteEmb, Fintype.linearCombination_apply, map_sum, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

omit [∀ e, DecidableEq (X e)] in
theorem basisInner_siteEmb (f : Config (fun e ↦ s e) → ℂ) (m : M) :
    basisInner b (siteEmb b s f) m =
      basisInner (Pi.basisFun ℂ (Config fun e ↦ s e)) f (siteCoord b s m) := by
  rw [siteEmb, Fintype.linearCombination_apply, map_sum, LinearMap.sum_apply,
    basisInner_eq_sum _ (Finset.subset_univ _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smulₛₗ, LinearMap.smul_apply, basisInner_basis_left, Pi.basisFun_repr, Pi.basisFun_repr]
  rfl

/-- **The matrix of a bounded operator** has at most the norm of the operator. -/
theorem norm_siteMatrix_le {A : Module.End ℂ M} {v : ℝ} (hv : 0 ≤ v)
    (hA : ∀ m, (basisInner b (A m) (A m)).re ≤ v ^ 2 * (basisInner b m m).re) :
    ‖siteMatrix b s A‖ ≤ v := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hv fun f ↦ ?_
  obtain ⟨f, rfl⟩ := (WithLp.equiv 2 _).symm.surjective f
  change ‖WithLp.toLp 2 (siteMatrix b s A *ᵥ f)‖ ≤ v * ‖WithLp.toLp 2 f‖
  refine le_of_sq_le_sq ?_ (by positivity)
  have h2 : (basisInner b (siteEmb b s f) (siteEmb b s f)).re = ‖WithLp.toLp 2 f‖ ^ 2 := by
    rw [basisInner_siteEmb, siteCoord_siteEmb, basisInner_eq_sum _ (Finset.subset_univ _),
      EuclideanSpace.norm_sq_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Pi.basisFun_repr]
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [mul_pow, ← h2]
  refine le_trans ?_ (hA _)
  rw [EuclideanSpace.norm_sq_eq]
  calc _ = ∑ z ∈ Finset.univ.map ⟨_, incl_injective s⟩, ‖b.repr (A (siteEmb b s f)) z‖ ^ 2 := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun z _ ↦ congrArg (‖·‖ ^ 2)
          (congrFun (siteMatrix_mulVec s A f) z)
    _ ≤ _ := sum_norm_repr_sq_le _ _

variable {s}

theorem siteCoord_createEnd {o' : Config fun e ↦ s e} (ho : incl s o' = o)
    (x : Config fun e ↦ s e) (m : M) :
    siteCoord b s (createEnd b σ (incl s x) m) =
      WithLp.ofLp (create (σ.restrict s ho) x (WithLp.toLp 1 (siteCoord b s m))) := by
  let c : (Config (fun e ↦ s e) → ℂ) →ₗ[ℂ] (Config (fun e ↦ s e) → ℂ) :=
    (WithLp.linearEquiv 1 ℂ _).toLinearMap ∘ₗ
      (create (σ.restrict s ho) x).toLinearMap ∘ₗ (WithLp.linearEquiv 1 ℂ _).symm.toLinearMap
  change (siteCoord b s ∘ₗ createEnd b σ (incl s x)) m = (c ∘ₗ siteCoord b s) m
  congr 1
  refine b.ext fun y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, createEnd_basis]
  by_cases hy : ∃ y', incl s y' = y
  · obtain ⟨y, rfl⟩ := hy
    have h1 : ∀ y, siteCoord b s (b (incl s y)) = Pi.single y 1 := fun y ↦ by
      rw [← siteEmb_single, siteCoord_siteEmb]
    rw [h1]
    change _ = WithLp.ofLp (create (σ.restrict s ho) x (ket y))
    rw [create_ket]
    simp only [apart_incl ho]
    split_ifs
    · rw [← incl_join ho, map_smul, h1]
      rfl
    · simp
  · have h0 : ∀ y : Config X, (¬ ∃ y', incl s y' = y) → siteCoord b s (b y) = 0 := fun y hy ↦ by
      funext z
      rw [siteCoord_apply, b.repr_self, Finsupp.single_apply, ite_eq_right fun h ↦ hy ⟨z, h.symm⟩]
      rfl
    rw [h0 y hy, map_zero]
    split_ifs with h
    · rw [map_smul, h0, smul_zero]
      rintro ⟨z, hz⟩
      -- A state of `y` that is not chosen is not the vacuum, so it stays.
      have hmem : ∀ e, y e ∈ s e := fun e ↦ by
        by_cases hye : y e = o e
        · rw [hye, ← ho]
          exact (o' e).property
        · have h1 := congrFun hz e
          rw [join, ite_eq_left ((h e).resolve_right hye)] at h1
          exact h1 ▸ (z e).property
      exact hy ⟨fun e ↦ ⟨y e, hmem e⟩, rfl⟩
    · rw [map_zero]

/-- **The matrix of a local operator is local.** -/
theorem isLocal_siteMatrix {o' : Config fun e ↦ s e} (ho : incl s o' = o) {S : Finset E}
    {A : Module.End ℂ M} (hA : A ∈ localAlgebra b σ S) :
    IsLocal (σ.restrict s ho) S (siteMatrix b s A) := by
  obtain ⟨h1, h2⟩ := mem_localAlgebra_iff.1 hA
  refine ⟨fun x hx ↦ ext_ket fun y ↦ ?_, fun z y hzy e he ↦ ?_⟩
  · have hket : ∀ y, ofMatrix (siteMatrix b s A) (ket y) =
        WithLp.toLp 1 (siteCoord b s (A (b (incl s y)))) := fun y ↦ by
      ext z
      rw [ofMatrix_ket_apply]
      rfl
    have hx' : ∀ e ∈ S, incl s x e = o e := fun e he ↦ by
      rw [← ho]
      exact congrArg Subtype.val (hx e he)
    have h3 := LinearMap.congr_fun (h1 _ hx').eq (b (incl s y))
    rw [mul_apply_eq_comp, mul_apply_eq_comp, createEnd_basis] at h3
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hket, create_ket]
    have h4 : create (σ.restrict s ho) x (WithLp.toLp 1 (siteCoord b s (A (b (incl s y))))) =
        WithLp.toLp 1 (siteCoord b s (createEnd b σ (incl s x) (A (b (incl s y))))) := by
      rw [siteCoord_createEnd ho]
    rw [h4, ← h3]
    simp only [apart_incl ho]
    split_ifs
    · rw [map_smul, map_smul, map_smul, hket, incl_join ho]
      rfl
    · simp
  · have h3 := congrArg (fun m ↦ b.repr m (incl s z))
      (LinearMap.congr_fun (h2 e he).eq (b (incl s y)))
    simp only [mul_apply_eq_comp, excitedProj_basis, repr_excitedProj] at h3
    have h4 : ∀ x : Config fun e ↦ s e, x e = o' e ↔ incl s x e = o e := fun x ↦ by
      rw [← ho, incl, incl, Subtype.ext_iff]
    rw [h4, h4]
    by_cases hz : incl s z e = o e <;> by_cases hy : incl s y e = o e
    · simp [hz, hy]
    · rw [ite_eq_right hy, ite_eq_left hz] at h3
      exact absurd h3 hzy
    · rw [ite_eq_left hy, ite_eq_right hz, map_zero, map_zero] at h3
      exact absurd h3.symm hzy
    · simp [hz, hy]

end Matrix

end ProductVacuum

end LGT

end
