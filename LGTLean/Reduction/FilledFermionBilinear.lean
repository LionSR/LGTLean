/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectiveSeries
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Fermions confined to a set of modes, to fourth order in the hopping

Fermions with modes `n` act on a complex vector space `M` through operators `c a`, `cdag a` with
the canonical anticommutation relations (`LGT.IsCAR`). They hop with amplitudes that are
operators commuting with the modes (`LGT.FermionHopping.modeCommutant`), such as the link
operators of a gauge field: `Σ_{ab} A_{ab} c†_a c_b` (`LGT.FermionHopping.bilinear`). A set `S` of
modes is preferred: the penalty `Σ_{r ∈ S} (1 - n_r)` counts the holes in `S`
(`LGT.FermionHopping.holes`), and the filled states are those with exactly the modes of `S`
occupied (`LGT.FermionHopping.filled`).

For the Hamiltonian `λ Σ_{r ∈ S} (1 - n_r) + h + ε Σ_{ab} A_{ab} c†_a c_b`, with `h` any operator
commuting with the modes, the first four orders in the perturbation `h + ε Σ A_{ab} c†_a c_b` of
the effective Hamiltonian (`LGT.EffectiveSeries`) are computed on the filled states. With
`τ(X) = Σ_{r ∈ S} Σ_{m ∉ S} A_{rm} X A_{mr}` and `W_{ab} = Σ_{m ∉ S} A_{am} A_{mb}` the amplitude
of two hops through an unpreferred mode:

* first order `h`; second order `-(ε² / λ) τ(1)`;
* third order `(ε² / λ²) (τ(h) - ½ {τ(1), h})`;
* fourth order `-(ε² / λ³) (τ(h²) - τ(h) h - h τ(h) + ½ {τ(1), h²})
  - (ε⁴ / λ³) Σ_{r ∈ S} (Σ_{y ∉ S} W_{ry} W_{yr} - Σ_{y ∈ S} W_{ry} W_{yr})`.

The fermions are not independent: they block each other and may be exchanged. In the last sum the
first part is one fermion making four hops, and the second is what blocking and exchange leave of
the processes with two excited fermions after the disconnected products have cancelled against
the anticommutator `½ {P V K² V P, P V K V P}`; its sign is that of the exchange of two fermions.
No condition on the number of modes, no norm and no bound on `h` enter, so `M` may contain the
untruncated link space of a `U(1)` gauge field and `h` may be its electric energy.

The hypotheses (`LGT.FermionHopping.IsConfinedHopping`) are that the amplitudes commute with each
other, that no hop joins two preferred modes, and that no three hops lead from a preferred mode
through two others back to a preferred one (as when the hops join two sublattices).

The statements mention no gauge theory and belong in QICLean, with `LGT.EffectiveSeries`; they move
there with it.

## Main definitions

* `LGT.IsCAR` — the canonical anticommutation relations.
* `LGT.FermionHopping.bilinear` — `Σ A_{ab} c†_a c_b`.
* `LGT.FermionHopping.holes`, `LGT.FermionHopping.filled` — the number of holes in `S` and the
  states with exactly the modes of `S` occupied.
* `LGT.FermionHopping.returnSum`, `LGT.FermionHopping.loopSum` — `τ(X)` and the sum over four hops.

## Main results

* `LGT.FermionHopping.bilinear_mul_bilinear_sub` — the commutator of two bilinears.
* `LGT.FermionHopping.IsConfinedHopping.first_apply`, `second_apply`, `third_apply`,
  `fourth_apply` — the four orders on the filled states.
-/

noncomputable section

namespace LGT

/-- **The canonical anticommutation relations** of a family of annihilation operators `c a` and
creation operators `cdag a` in a ring. -/
structure IsCAR {n 𝒜 : Type*} [DecidableEq n] [Ring 𝒜] (c cdag : n → 𝒜) : Prop where
  c_c : ∀ a b, c a * c b + c b * c a = 0
  cdag_cdag : ∀ a b, cdag a * cdag b + cdag b * cdag a = 0
  c_cdag : ∀ a b, c a * cdag b + cdag b * c a = if a = b then 1 else 0

namespace FermionHopping

variable {n M : Type*} [DecidableEq n] [AddCommGroup M] [Module ℂ M]

/-- **The operators commuting with the modes**: those of the other degrees of freedom, such as the
link operators of a gauge field. -/
def modeCommutant (c cdag : n → Module.End ℂ M) : Subalgebra ℂ (Module.End ℂ M) :=
  Subalgebra.centralizer ℂ (Set.range c ∪ Set.range cdag)

/-- **The filled states**: exactly the modes of `S` are occupied. -/
def filled (c cdag : n → Module.End ℂ M) (S : Finset n) : Submodule ℂ M :=
  (⨅ a ∉ S, LinearMap.ker (c a)) ⊓ ⨅ a ∈ S, LinearMap.ker (cdag a)

variable {c cdag : n → Module.End ℂ M} {S : Finset n} {x : M}

omit [DecidableEq n] in
theorem mem_filled :
    x ∈ filled c cdag S ↔ (∀ a ∉ S, c a x = 0) ∧ ∀ a ∈ S, cdag a x = 0 := by
  simp [filled]

omit [DecidableEq n] in
theorem mem_modeCommutant {X : Module.End ℂ M} :
    X ∈ modeCommutant c cdag ↔ (∀ a, Commute (c a) X) ∧ ∀ a, Commute (cdag a) X := by
  simp only [modeCommutant, Subalgebra.mem_centralizer_iff, Set.mem_union, Set.mem_range, or_imp,
    forall_and, forall_exists_index, forall_apply_eq_imp_iff]
  rfl

omit [DecidableEq n] in
/-- Operators commuting with the modes preserve the filled states. -/
theorem apply_mem_filled {X : Module.End ℂ M} (hX : X ∈ modeCommutant c cdag)
    (hx : x ∈ filled c cdag S) : X x ∈ filled c cdag S := by
  rw [mem_modeCommutant] at hX
  rw [mem_filled] at hx ⊢
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rw [← Module.End.mul_apply, (hX.1 a).eq, Module.End.mul_apply, hx.1 a ha, map_zero]
  · rw [← Module.End.mul_apply, (hX.2 a).eq, Module.End.mul_apply, hx.2 a ha, map_zero]

variable [Fintype n]

/-- **The bilinear** `Σ_{ab} A_{ab} c†_a c_b` of a matrix of operators commuting with the modes. -/
def bilinear (c cdag : n → Module.End ℂ M) (A : Matrix n n (Module.End ℂ M)) : Module.End ℂ M :=
  ∑ a, ∑ b, A a b * (cdag a * c b)

omit [DecidableEq n] in
theorem bilinear_add (A B : Matrix n n (Module.End ℂ M)) :
    bilinear c cdag (A + B) = bilinear c cdag A + bilinear c cdag B := by
  simp only [bilinear, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq n] in
theorem bilinear_sub (A B : Matrix n n (Module.End ℂ M)) :
    bilinear c cdag (A - B) = bilinear c cdag A - bilinear c cdag B := by
  simp only [bilinear, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [Fintype n] in
/-- `c†_a c_b c†_i c_j = δ_{bi} c†_a c_j - c†_a c†_i c_b c_j`. -/
theorem hop_mul_hop (h : IsCAR c cdag) (a b i j : n) :
    cdag a * c b * (cdag i * c j) =
      (if b = i then cdag a * c j else 0) - cdag a * cdag i * (c b * c j) := by
  rw [show cdag a * c b * (cdag i * c j) = cdag a * (c b * cdag i) * c j by noncomm_ring,
    eq_sub_of_add_eq (h.c_cdag b i)]
  split_ifs <;> noncomm_ring

omit [Fintype n] in
/-- The commutator of two hops. -/
theorem hop_mul_hop_sub (h : IsCAR c cdag) (a b i j : n) :
    cdag a * c b * (cdag i * c j) - cdag i * c j * (cdag a * c b) =
      (if b = i then cdag a * c j else 0) - if j = a then cdag i * c b else 0 := by
  rw [hop_mul_hop h, hop_mul_hop h, eq_neg_of_add_eq_zero_left (h.cdag_cdag i a),
    eq_neg_of_add_eq_zero_left (h.c_c j b)]
  noncomm_ring

section Sums

variable {R : Type*} [AddCommMonoid R] (f : n → n → n → n → R)

omit [DecidableEq n] in
private theorem sum_comm_pairs :
    ∑ i, ∑ j, ∑ a, ∑ b, f a b i j = ∑ a, ∑ b, ∑ i, ∑ j, f a b i j := by
  simpa only [Fintype.sum_prod_type] using
    Finset.sum_comm (s := (Finset.univ : Finset (n × n))) (t := (Finset.univ : Finset (n × n)))
      (f := fun p q ↦ f q.1 q.2 p.1 p.2)

private theorem sum_contract_inner :
    ∑ a, ∑ b, ∑ i, ∑ j, (if b = i then f a b i j else 0) = ∑ a, ∑ j, ∑ b, f a b b j := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm (f := fun j b ↦ f a b b j)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_ite_eq]; simp

private theorem sum_contract_outer :
    ∑ a, ∑ b, ∑ i, ∑ j, (if j = a then f a b i j else 0) = ∑ i, ∑ b, ∑ a, f a b i a := by
  have h (a b i : n) : ∑ j, (if j = a then f a b i j else 0) = f a b i a := by simp
  simp only [h]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i b ↦ ∑ a, f a b i a)]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm

end Sums

/-- **The commutator of two bilinears with commuting amplitudes** is the bilinear of the
commutator. -/
theorem bilinear_mul_bilinear_sub (h : IsCAR c cdag) {A B : Matrix n n (Module.End ℂ M)}
    (hA : ∀ a b, A a b ∈ modeCommutant c cdag) (hB : ∀ a b, B a b ∈ modeCommutant c cdag)
    (hAB : ∀ a b i j, Commute (A a b) (B i j)) :
    bilinear c cdag A * bilinear c cdag B - bilinear c cdag B * bilinear c cdag A =
      bilinear c cdag (A * B - B * A) := by
  simp only [mem_modeCommutant] at hA hB
  have hc {X Y : Module.End ℂ M} (a b i j : n)
      (hX : (∀ a, Commute (c a) X) ∧ ∀ a, Commute (cdag a) X) :
      Y * (cdag a * c b) * (X * (cdag i * c j)) = Y * X * (cdag a * c b * (cdag i * c j)) := by
    rw [mul_assoc Y, ← mul_assoc _ X, (((hX.2 a).mul_left (hX.1 b))).eq]
    simp only [mul_assoc]
  have key (a b i j : n) : A a b * (cdag a * c b) * (B i j * (cdag i * c j)) -
      B i j * (cdag i * c j) * (A a b * (cdag a * c b)) =
        (if b = i then A a b * B i j * (cdag a * c j) else 0) -
          if j = a then B i j * A a b * (cdag i * c b) else 0 := by
    rw [hc _ _ _ _ (hB i j), hc _ _ _ _ (hA a b), ← (hAB a b i j).eq, ← mul_sub,
      hop_mul_hop_sub h, mul_sub, mul_ite, mul_ite, mul_zero]
  have h1 : bilinear c cdag A * bilinear c cdag B =
      ∑ a, ∑ b, ∑ i, ∑ j, A a b * (cdag a * c b) * (B i j * (cdag i * c j)) := by
    simp_rw [bilinear, Finset.sum_mul, Finset.mul_sum]
  have h2 : bilinear c cdag B * bilinear c cdag A =
      ∑ a, ∑ b, ∑ i, ∑ j, B i j * (cdag i * c j) * (A a b * (cdag a * c b)) := by
    rw [← sum_comm_pairs]
    simp_rw [bilinear, Finset.sum_mul, Finset.mul_sum]
  rw [h1, h2, bilinear_sub]
  simp only [← Finset.sum_sub_distrib, key]
  simp only [Finset.sum_sub_distrib, sum_contract_inner, sum_contract_outer, bilinear,
    Matrix.mul_apply, Finset.sum_mul]

/-- **Two bilinears on a filled state**, the first annihilating the filled states: the hops
compose. -/
theorem bilinear_bilinear_apply (h : IsCAR c cdag) {A B : Matrix n n (Module.End ℂ M)}
    (hA : ∀ a, ∀ b ∈ S, A a b = 0) (hB : ∀ a b, B a b ∈ modeCommutant c cdag)
    (hx : x ∈ filled c cdag S) :
    bilinear c cdag A (bilinear c cdag B x) = bilinear c cdag (A * B) x := by
  simp only [mem_modeCommutant] at hB
  rw [mem_filled] at hx
  have key (a b i j : n) : (A a b * (cdag a * c b)) ((B i j * (cdag i * c j)) x) =
      if b = i then (A a b * B i j * (cdag a * c j)) x else 0 := by
    by_cases hb : b ∈ S
    · simp [hA a b hb]
    · have h0 : (cdag a * cdag i * (c b * c j)) x = 0 := by
        rw [eq_neg_of_add_eq_zero_left (h.c_c b j)]
        simp [hx.1 b hb]
      rw [← Module.End.mul_apply, mul_assoc, ← mul_assoc _ (B i j),
        ((hB i j).2 a |>.mul_left ((hB i j).1 b)).eq, mul_assoc (B i j), hop_mul_hop h, ← mul_assoc,
        mul_sub, LinearMap.sub_apply, Module.End.mul_apply _ (cdag a * cdag i * _), h0, map_zero,
        sub_zero]
      split_ifs <;> simp
  simp only [bilinear, LinearMap.sum_apply, map_sum, Matrix.mul_apply, Finset.sum_mul]
  rw [← sum_contract_inner fun a b i j ↦ (A a b * B i j * (cdag a * c j)) x]
  simp only [key]
  exact sum_comm_pairs fun a b i j ↦ if b = i then (A a b * B i j * (cdag a * c j)) x else 0

/-- **A bilinear on a filled state** when no hop leads out of `S`: the trace of the amplitudes
over `S`. -/
theorem bilinear_apply_filled (h : IsCAR c cdag) {A : Matrix n n (Module.End ℂ M)}
    (hA : ∀ a ∉ S, ∀ b ∈ S, A a b = 0) (hx : x ∈ filled c cdag S) :
    bilinear c cdag A x = (∑ r ∈ S, A r r) x := by
  rw [mem_filled] at hx
  have key (a b : n) : (A a b * (cdag a * c b)) x =
      if b = a then if a ∈ S then A a a x else 0 else 0 := by
    by_cases ha : a ∈ S
    · rw [eq_sub_of_add_eq' (h.c_cdag b a), mul_sub, LinearMap.sub_apply]
      simp only [Module.End.mul_apply, hx.2 a ha, map_zero, sub_zero]
      split_ifs with hab <;> simp [hab]
    · by_cases hb : b ∈ S
      · simp [hA a ha b hb, ha]
      · simp [hx.1 b hb, ha]
  simp only [bilinear, LinearMap.sum_apply, key, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_mem, Finset.univ_inter]

/-! ### The number of holes -/

omit [Fintype n] in
/-- **The number of holes** `Σ_{r ∈ S} (1 - n_r)` in the set `S` of preferred modes. -/
def holes (c cdag : n → Module.End ℂ M) (S : Finset n) : Module.End ℂ M :=
  ∑ r ∈ S, (1 - cdag r * c r)

omit [Fintype n] in
theorem holes_apply_filled (h : IsCAR c cdag) (hx : x ∈ filled c cdag S) :
    holes c cdag S x = 0 := by
  rw [mem_filled] at hx
  rw [holes, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have h1 := h.c_cdag r r
  rw [ite_eq_left rfl] at h1
  rw [← h1, add_sub_cancel_right, Module.End.mul_apply, hx.2 r hr, map_zero]

omit [DecidableEq n] [Fintype n] in
omit [Fintype n] in
/-- Operators commuting with the modes preserve the number of holes. -/
theorem holes_apply_of_mem {X : Module.End ℂ M} (hX : X ∈ modeCommutant c cdag) (z : M) :
    holes c cdag S (X z) = X (holes c cdag S z) := by
  rw [mem_modeCommutant] at hX
  have h : Commute (holes c cdag S) X :=
    Commute.sum_left _ _ _ fun r _ ↦ (Commute.one_left X).sub_left ((hX.2 r).mul_left (hX.1 r))
  rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply]

/-- **A bilinear whose hops all change the number of holes by `k`** raises it by `k`. -/
theorem holes_apply_bilinear (h : IsCAR c cdag) {A : Matrix n n (Module.End ℂ M)}
    (hA : ∀ a b, A a b ∈ modeCommutant c cdag) {k : ℂ}
    (hk : ∀ a b, A a b = 0 ∨ (if b ∈ S then 1 else 0) - (if a ∈ S then 1 else 0) = k) (z : M) :
    holes c cdag S (bilinear c cdag A z) =
      bilinear c cdag A (holes c cdag S z) + k • bilinear c cdag A z := by
  have h1 (a b : n) : holes c cdag S * (cdag a * c b) - cdag a * c b * holes c cdag S =
      ((if b ∈ S then 1 else 0) - (if a ∈ S then 1 else 0) : ℂ) • (cdag a * c b) := by
    have h2 (r : n) : (1 - cdag r * c r) * (cdag a * c b) - cdag a * c b * (1 - cdag r * c r) =
        (if r = b then cdag a * c b else 0) - if r = a then cdag a * c b else 0 := by
      have h3 := hop_mul_hop_sub h r r a b
      have h6 : (if r = b then cdag a * c b else 0) = if b = r then cdag a * c r else 0 := by
        by_cases hb : r = b
        · subst hb; rfl
        · rw [ite_eq_right hb, ite_eq_right (Ne.symm hb)]
      have h7 : (if r = a then cdag a * c b else 0) = if r = a then cdag r * c b else 0 := by
        by_cases ha : r = a
        · subst ha; rfl
        · rw [ite_eq_right ha, ite_eq_right ha]
      rw [h6, h7]
      rw [← neg_inj, neg_sub (ite _ _ _), ← h3]
      noncomm_ring
    simp only [holes, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, h2]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', sub_smul, ite_smul, one_smul, zero_smul]
  have h4 (a b : n) : holes c cdag S ((A a b * (cdag a * c b)) z) =
      (A a b * (cdag a * c b)) (holes c cdag S z) + k • (A a b * (cdag a * c b)) z := by
    rcases hk a b with h0 | h0
    · simp [h0]
    · have h5 := LinearMap.congr_fun (h1 a b) z
      rw [h0, LinearMap.sub_apply, sub_eq_iff_eq_add', LinearMap.smul_apply] at h5
      rw [Module.End.mul_apply, holes_apply_of_mem (hA a b), ← Module.End.mul_apply (holes _ _ _),
        h5, map_add, map_smul]
      rfl
  simp only [bilinear, LinearMap.sum_apply, map_sum, h4, Finset.sum_add_distrib, Finset.smul_sum]

/-! ### Hops out of, into and outside the preferred modes -/

/-- The hops from the modes of `T` to the modes of `T'`. -/
def restrictHops (T' T : Finset n) (A : Matrix n n (Module.End ℂ M)) :
    Matrix n n (Module.End ℂ M) :=
  Matrix.of fun a b ↦ if a ∈ T' ∧ b ∈ T then A a b else 0

omit [Fintype n] in
theorem restrictHops_apply {T' T : Finset n} (A : Matrix n n (Module.End ℂ M))
    {a b : n} (ha : a ∈ T') (hb : b ∈ T) : restrictHops T' T A a b = A a b :=
  ite_eq_left ⟨ha, hb⟩

omit [Fintype n] in
theorem restrictHops_of_notMem_left {T' : Finset n} (T : Finset n)
    (A : Matrix n n (Module.End ℂ M)) {a : n} (ha : a ∉ T') (b : n) :
    restrictHops T' T A a b = 0 :=
  ite_eq_right fun h ↦ ha h.1

omit [Fintype n] in
theorem restrictHops_of_notMem_right (T' : Finset n) {T : Finset n}
    (A : Matrix n n (Module.End ℂ M)) (a : n) {b : n} (hb : b ∉ T) :
    restrictHops T' T A a b = 0 :=
  ite_eq_right fun h ↦ hb h.2

/-- **Hopping of fermions with preferred modes `S`**: the amplitudes commute with the modes and
with each other, no hop joins two preferred modes, and no three hops lead from a preferred mode
through two others to a preferred one. -/
structure IsConfinedHopping (c cdag : n → Module.End ℂ M) (S : Finset n)
    (A : Matrix n n (Module.End ℂ M)) : Prop where
  isCAR : IsCAR c cdag
  mem : ∀ a b, A a b ∈ modeCommutant c cdag
  comm : ∀ a b i j, Commute (A a b) (A i j)
  preferred : ∀ a ∈ S, ∀ b ∈ S, A a b = 0
  no_three : ∀ r' ∈ S, ∀ m' ∉ S, ∀ m ∉ S, ∀ r ∈ S, A r' m' = 0 ∨ A m' m = 0 ∨ A m r = 0

/-- `τ(X) = Σ_{r ∈ S} Σ_{m ∉ S} A_{rm} X A_{mr}`: a fermion leaves its mode, `X` acts, and it
returns. -/
def returnSum (S : Finset n) (A : Matrix n n (Module.End ℂ M)) (X : Module.End ℂ M) :
    Module.End ℂ M :=
  ∑ r ∈ S, ∑ m ∈ Sᶜ, A r m * X * A m r

/-- `W_{ab} = Σ_{m ∉ S} A_{am} A_{mb}`: two hops through a mode outside `S`. -/
def twoHop (S : Finset n) (A : Matrix n n (Module.End ℂ M)) (a b : n) : Module.End ℂ M :=
  ∑ m ∈ Sᶜ, A a m * A m b

/-- **The sum over four hops**: those of one fermion through a mode outside `S`, minus those
through another preferred mode, which exchange two fermions. -/
def loopSum (S : Finset n) (A : Matrix n n (Module.End ℂ M)) : Module.End ℂ M :=
  ∑ r ∈ S, (∑ y ∈ Sᶜ, twoHop S A r y * twoHop S A y r - ∑ y ∈ S, twoHop S A r y * twoHop S A y r)

namespace IsConfinedHopping

variable {A : Matrix n n (Module.End ℂ M)}

/-- The hops creating a hole. -/
local notation "E₊" => bilinear c cdag (restrictHops Sᶜ S A)

/-- The hops filling a hole. -/
local notation "E₋" => bilinear c cdag (restrictHops S Sᶜ A)

/-- The hops outside the preferred modes. -/
local notation "E₀" => bilinear c cdag (restrictHops Sᶜ Sᶜ A)

theorem bilinear_eq (hA : IsConfinedHopping c cdag S A) :
    bilinear c cdag A = E₊ + E₋ + E₀ := by
  rw [← bilinear_add, ← bilinear_add]
  congr 1
  ext1 a b
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp only [restrictHops, Matrix.add_apply, Matrix.of_apply, Finset.mem_compl, ha, hb,
      not_true_eq_false, not_false_eq_true, and_false, and_true, and_self, ite_true,
      ite_false, add_zero, zero_add]
  exact hA.preferred a ha b hb

omit [Fintype n] in
theorem restrictHops_mem (hA : IsConfinedHopping c cdag S A) (T' T : Finset n) (a b : n) :
    restrictHops T' T A a b ∈ modeCommutant c cdag := by
  rw [restrictHops, Matrix.of_apply]
  split_ifs
  exacts [hA.mem a b, zero_mem _]

variable {X Y : Module.End ℂ M}

omit [DecidableEq n] in
/-- An operator commuting with the modes after a bilinear. -/
theorem _root_.LGT.FermionHopping.apply_bilinear (X : Module.End ℂ M)
    (B : Matrix n n (Module.End ℂ M)) (z : M) :
    X (bilinear c cdag B z) = bilinear c cdag (X • B) z := by
  simp only [bilinear, LinearMap.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Module.End.mul_apply]

theorem fill_apply (hA : IsConfinedHopping c cdag S A) (hx : x ∈ filled c cdag S) :
    E₋ x = 0 := by
  rw [bilinear_apply_filled hA.isCAR (fun a ha b _ ↦ by simp [restrictHops, ha]) hx,
    Finset.sum_eq_zero fun r hr ↦ by simp [restrictHops, hr], LinearMap.zero_apply]

theorem wander_apply (hA : IsConfinedHopping c cdag S A) (hx : x ∈ filled c cdag S) :
    E₀ x = 0 := by
  rw [bilinear_apply_filled hA.isCAR (fun a _ b hb ↦ by simp [restrictHops, hb]) hx,
    Finset.sum_eq_zero fun r hr ↦ by simp [restrictHops, hr], LinearMap.zero_apply]

/-- The amplitude of two hops through a mode outside `S`, with `X` between them. -/
theorem _root_.LGT.FermionHopping.restrictHops_mul_apply (T' T : Finset n) (r y : n) :
    (restrictHops T' Sᶜ A * (X • restrictHops Sᶜ T A)) r y =
      if r ∈ T' ∧ y ∈ T then ∑ m ∈ Sᶜ, A r m * X * A m y else 0 := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ Sᶜ) fun m _ hm ↦ by
    rw [restrictHops_of_notMem_right _ _ _ hm, zero_mul]]
  split_ifs with h
  · exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, restrictHops_apply _ h.1 hm, restrictHops_apply _ hm h.2,
        mul_assoc]
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases not_and_or.mp h with h | h
    · rw [restrictHops_of_notMem_left _ _ h, zero_mul]
    · rw [Matrix.smul_apply, restrictHops_of_notMem_right _ _ _ h, smul_zero, mul_zero]

theorem _root_.LGT.FermionHopping.restrictHops_mul_eq_twoHop (T' T : Finset n) (r y : n) :
    (restrictHops T' Sᶜ A * restrictHops Sᶜ T A) r y =
      if r ∈ T' ∧ y ∈ T then twoHop S A r y else 0 := by
  have h := restrictHops_mul_apply (S := S) (A := A) (X := 1) T' T r y
  simp only [one_smul, mul_one] at h
  exact h

omit [DecidableEq n] in
theorem _root_.LGT.FermionHopping.matrix_mul_mem {B C : Matrix n n (Module.End ℂ M)}
    (hB : ∀ a b, B a b ∈ modeCommutant c cdag) (hC : ∀ a b, C a b ∈ modeCommutant c cdag)
    (a b : n) : (B * C) a b ∈ modeCommutant c cdag := by
  rw [Matrix.mul_apply]
  exact sum_mem fun m _ ↦ mul_mem (hB a m) (hC m b)

/-- A matrix leading into the modes outside `S` ends where it starts from outside `S`. -/
private theorem right_zero (T : Finset n) : ∀ a, ∀ b ∈ S, restrictHops T Sᶜ A a b = 0 :=
  fun a _ hb ↦ restrictHops_of_notMem_right _ _ a (Finset.notMem_compl.mpr hb)

private theorem mul_left_zero (T : Finset n) (B : Matrix n n (Module.End ℂ M)) {a : n}
    (ha : a ∉ S) (b : n) : (restrictHops S T A * B) a b = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [restrictHops_of_notMem_left _ _ ha, zero_mul]

/-- A fermion leaves its mode, `X` acts, and it returns. -/
theorem fill_excite (hA : IsConfinedHopping c cdag S A) (hX : X ∈ modeCommutant c cdag)
    (hx : x ∈ filled c cdag S) : E₋ (X (E₊ x)) = returnSum S A X x := by
  rw [apply_bilinear, bilinear_bilinear_apply (B := X • restrictHops Sᶜ S A) hA.isCAR
    (right_zero _) (fun a b ↦ mul_mem hX (hA.restrictHops_mem _ _ a b)) hx,
    bilinear_apply_filled hA.isCAR (fun a ha b _ ↦ mul_left_zero _ _ ha b) hx]
  congr 1
  exact Finset.sum_congr rfl fun r hr ↦ by rw [restrictHops_mul_apply, ite_eq_left ⟨hr, hr⟩]

/-- No fermion returns after three hops. -/
theorem fill_wander_excite (hA : IsConfinedHopping c cdag S A) (hX : X ∈ modeCommutant c cdag)
    (hY : Y ∈ modeCommutant c cdag) (hx : x ∈ filled c cdag S) :
    E₋ (X (E₀ (Y (E₊ x)))) = 0 := by
  have h1 (a b : n) : (Y • restrictHops Sᶜ S A) a b ∈ modeCommutant c cdag :=
    mul_mem hY (hA.restrictHops_mem _ _ a b)
  have h2 := matrix_mul_mem (hA.restrictHops_mem Sᶜ Sᶜ) h1
  rw [apply_bilinear Y, bilinear_bilinear_apply (B := Y • restrictHops Sᶜ S A) hA.isCAR
    (right_zero _) h1 hx, apply_bilinear X,
    bilinear_bilinear_apply (B := X • (restrictHops Sᶜ Sᶜ A * (Y • restrictHops Sᶜ S A)))
      hA.isCAR (right_zero _) (fun a b ↦ mul_mem hX (h2 a b)) hx]
  have h3 : restrictHops S Sᶜ A * (X • (restrictHops Sᶜ Sᶜ A * (Y • restrictHops Sᶜ S A))) = 0 := by
    ext1 r' r
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m' _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [restrictHops, Matrix.of_apply, Finset.mem_compl]
    split_ifs with h h' h'' <;> try simp only [zero_mul, mul_zero]
    rcases hA.no_three r' h.1 m' h.2 m h'.2 r h''.2 with h | h | h <;>
      simp only [h, zero_mul, mul_zero]
  rw [h3]
  simp [bilinear]

/-- One fermion makes four hops. -/
theorem fill_wander_wander_excite (hA : IsConfinedHopping c cdag S A)
    (hx : x ∈ filled c cdag S) :
    E₋ (E₀ (E₀ (E₊ x))) = (∑ r ∈ S, ∑ y ∈ Sᶜ, twoHop S A r y * twoHop S A y r) x := by
  have h0 := hA.restrictHops_mem Sᶜ Sᶜ
  have h1 := hA.restrictHops_mem Sᶜ S
  rw [bilinear_bilinear_apply hA.isCAR (right_zero _) h1 hx,
    bilinear_bilinear_apply hA.isCAR (right_zero _) (matrix_mul_mem h0 h1) hx,
    bilinear_bilinear_apply hA.isCAR (right_zero _) (matrix_mul_mem h0 (matrix_mul_mem h0 h1)) hx,
    bilinear_apply_filled hA.isCAR (fun a ha b _ ↦ mul_left_zero _ _ ha b) hx, ← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ Sᶜ) fun y _ hy ↦ by
    rw [restrictHops_mul_eq_twoHop, ite_eq_right fun h ↦ hy h.2, zero_mul]]
  exact Finset.sum_congr rfl fun y hy ↦ by
    rw [restrictHops_mul_eq_twoHop, restrictHops_mul_eq_twoHop, ite_eq_left ⟨hr, hy⟩,
      ite_eq_left ⟨hy, hr⟩]

theorem returnSum_one_mem (hA : IsConfinedHopping c cdag S A) :
    returnSum S A 1 ∈ modeCommutant c cdag :=
  sum_mem fun r _ ↦ sum_mem fun m _ ↦ mul_mem (mul_mem (hA.mem r m) (one_mem _)) (hA.mem m r)

/-- Two fermions leave their modes and return. -/
theorem fill_fill_excite_excite (hA : IsConfinedHopping c cdag S A)
    (hx : x ∈ filled c cdag S) :
    E₋ (E₋ (E₊ (E₊ x))) = (2 : ℂ) • ((returnSum S A 1 * returnSum S A 1) x -
      (∑ r ∈ S, ∑ y ∈ S, twoHop S A r y * twoHop S A y r) x) := by
  have hmF := hA.restrictHops_mem S Sᶜ
  have hmG := hA.restrictHops_mem Sᶜ S
  have hmFG := matrix_mul_mem hmF hmG
  have hcom (T₁ T₂ T₃ T₄ : Finset n) (a b i j : n) :
      Commute (restrictHops T₁ T₂ A a b) (restrictHops T₃ T₄ A i j) := by
    simp only [restrictHops, Matrix.of_apply]
    split_ifs
    exacts [hA.comm a b i j, Commute.zero_right _, Commute.zero_left _, Commute.zero_right _]
  have hGG : restrictHops S Sᶜ A * restrictHops Sᶜ S A * restrictHops Sᶜ S A = 0 := by
    ext1 a b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m ∈ S
    · rw [restrictHops_of_notMem_left (T' := Sᶜ) _ _ (Finset.notMem_compl.mpr hm), mul_zero]
    · rw [restrictHops_mul_eq_twoHop, ite_eq_right fun h ↦ hm h.2, zero_mul]
  have h3 : E₋ (E₊ x) = returnSum S A 1 x := by
    simpa only [Module.End.one_apply] using hA.fill_excite (one_mem _) hx
  have h4 : E₋ (E₊ (returnSum S A 1 x)) = (returnSum S A 1 * returnSum S A 1) x := by
    simpa only [Module.End.one_apply, Module.End.mul_apply] using
      hA.fill_excite (one_mem _) (apply_mem_filled hA.returnSum_one_mem hx)
  have hτx : bilinear c cdag (restrictHops S Sᶜ A * restrictHops Sᶜ S A) x =
      returnSum S A 1 x := by
    rw [← h3, bilinear_bilinear_apply hA.isCAR (right_zero _) hmG hx]
  have h1 (z : M) : E₋ (E₊ z) =
      E₊ (E₋ z) + bilinear c cdag (restrictHops S Sᶜ A * restrictHops Sᶜ S A) z -
        bilinear c cdag (restrictHops Sᶜ S A * restrictHops S Sᶜ A) z := by
    have h := LinearMap.congr_fun
      (bilinear_mul_bilinear_sub hA.isCAR hmF hmG (hcom _ _ _ _)) z
    rw [bilinear_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_iff_eq_add'] at h
    rw [← Module.End.mul_apply, h, add_sub_assoc]
    rfl
  have h2 : bilinear c cdag (restrictHops S Sᶜ A * restrictHops Sᶜ S A) (E₊ x) =
      E₊ (returnSum S A 1 x) - bilinear c cdag
        (restrictHops Sᶜ S A * (restrictHops S Sᶜ A * restrictHops Sᶜ S A)) x := by
    have h := LinearMap.congr_fun
      (bilinear_mul_bilinear_sub (A := restrictHops S Sᶜ A * restrictHops Sᶜ S A)
        (B := restrictHops Sᶜ S A) hA.isCAR hmFG hmG
        (fun a b i j ↦ by
          rw [Matrix.mul_apply]
          exact Commute.sum_left _ _ _ fun m _ ↦
            (hcom _ _ _ _ a m i j).mul_left (hcom _ _ _ _ m b i j))) x
    rw [hGG, bilinear_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_iff_eq_add'] at h
    rw [← hτx, ← Module.End.mul_apply, h]
    simp [bilinear, sub_eq_add_neg]
  have h5 : E₋ (bilinear c cdag
      (restrictHops Sᶜ S A * (restrictHops S Sᶜ A * restrictHops Sᶜ S A)) x) =
      (∑ r ∈ S, ∑ y ∈ S, twoHop S A r y * twoHop S A y r) x := by
    rw [bilinear_bilinear_apply hA.isCAR (right_zero _) (matrix_mul_mem hmG hmFG) hx,
      bilinear_apply_filled hA.isCAR (fun a ha b _ ↦ mul_left_zero _ _ ha b) hx, ← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ S) fun y _ hy ↦ by
      rw [restrictHops_mul_eq_twoHop, ite_eq_right fun h ↦ hy h.2, zero_mul]]
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [restrictHops_mul_eq_twoHop, restrictHops_mul_eq_twoHop, ite_eq_left ⟨hr, hy⟩,
        ite_eq_left ⟨hy, hr⟩]
  have h6 : bilinear c cdag (restrictHops Sᶜ S A * restrictHops S Sᶜ A) (E₊ x) =
      bilinear c cdag
        (restrictHops Sᶜ S A * (restrictHops S Sᶜ A * restrictHops Sᶜ S A)) x := by
    rw [bilinear_bilinear_apply hA.isCAR (fun a b hb ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [right_zero _ m b hb, mul_zero]) hmG hx, mul_assoc]
  rw [h1, h3, h2, h6, map_sub, map_add, map_sub, h4, h5]
  module

/-! ### The orders of the effective Hamiltonian -/

section Orders

variable {l ε : ℂ} {h P K : Module.End ℂ M}

theorem holes_excite (hA : IsConfinedHopping c cdag S A) {k : ℂ} {z : M}
    (hz : holes c cdag S z = k • z) : holes c cdag S (E₊ z) = (k + 1) • E₊ z := by
  rw [holes_apply_bilinear hA.isCAR (hA.restrictHops_mem _ _) (k := 1) (fun a b ↦ ?_), hz, map_smul,
    add_smul]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [restrictHops, ha, hb]

theorem holes_fill (hA : IsConfinedHopping c cdag S A) {k : ℂ} {z : M}
    (hz : holes c cdag S z = k • z) : holes c cdag S (E₋ z) = (k - 1) • E₋ z := by
  rw [holes_apply_bilinear hA.isCAR (hA.restrictHops_mem _ _) (k := -1) (fun a b ↦ ?_), hz,
    map_smul, sub_eq_add_neg, add_smul]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [restrictHops, ha, hb]

theorem holes_wander (hA : IsConfinedHopping c cdag S A) {k : ℂ} {z : M}
    (hz : holes c cdag S z = k • z) : holes c cdag S (E₀ z) = k • E₀ z := by
  rw [holes_apply_bilinear hA.isCAR (hA.restrictHops_mem _ _) (k := 0) (fun a b ↦ ?_), hz,
    map_smul, zero_smul, add_zero]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [restrictHops, ha, hb]

omit [DecidableEq n] [Fintype n] in
theorem holes_mem {k : ℂ} {z : M} (hX : X ∈ modeCommutant c cdag)
    (hz : holes c cdag S z = k • z) : holes c cdag S (X z) = k • X z := by
  rw [holes_apply_of_mem hX, hz, map_smul]

theorem perturbation_apply (hA : IsConfinedHopping c cdag S A) (z : M) :
    (h + ε • bilinear c cdag A) z = h z + ε • E₊ z + ε • E₋ z + ε • E₀ z := by
  rw [hA.bilinear_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.add_apply, smul_add, smul_add, add_assoc, add_assoc, add_assoc]

section Resolvent

variable (hK : IsReducedResolvent (l • holes c cdag S) P K) (hl : l ≠ 0)

include hK

omit [DecidableEq n] [Fintype n] in
theorem proj_of_zero {z : M} (hz : holes c cdag S z = (0 : ℂ) • z) : P z = z :=
  hK.proj_apply_of_ker (by rw [LinearMap.smul_apply, hz, zero_smul, smul_zero])

omit [DecidableEq n] [Fintype n] in
theorem resolvent_of_zero {z : M} (hz : holes c cdag S z = (0 : ℂ) • z) : K z = 0 :=
  hK.apply_of_ker (by rw [LinearMap.smul_apply, hz, zero_smul, smul_zero])

include hl

omit [DecidableEq n] [Fintype n] in
theorem proj_of_ne {k : ℂ} (hk : k ≠ 0) {z : M} (hz : holes c cdag S z = k • z) : P z = 0 :=
  hK.proj_apply_of_eigen (mul_ne_zero hl hk) (by rw [LinearMap.smul_apply, hz, smul_smul])

omit [DecidableEq n] [Fintype n] in
theorem resolvent_of_ne {k : ℂ} (hk : k ≠ 0) {z : M} (hz : holes c cdag S z = k • z) :
    K z = (l * k)⁻¹ • z :=
  hK.apply_of_eigen (mul_ne_zero hl hk) (by rw [LinearMap.smul_apply, hz, smul_smul])

variable (hA : IsConfinedHopping c cdag S A) (hh : h ∈ modeCommutant c cdag)

include hA hh

private theorem proj_perturb_one {z : M} (hz : holes c cdag S z = (1 : ℂ) • z) :
    P ((h + ε • bilinear c cdag A) z) = ε • E₋ z := by
  rw [hA.perturbation_apply, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    proj_of_ne hK hl one_ne_zero (holes_mem hh hz),
    proj_of_ne hK hl (by norm_num) (hA.holes_excite hz),
    proj_of_zero hK (by simpa using hA.holes_fill hz),
    proj_of_ne hK hl one_ne_zero (hA.holes_wander hz)]
  simp

private theorem proj_perturb_of_ne {k : ℂ} (h0 : k ≠ 0) (h1 : k + 1 ≠ 0) (h2 : k - 1 ≠ 0) {z : M}
    (hz : holes c cdag S z = k • z) : P ((h + ε • bilinear c cdag A) z) = 0 := by
  rw [hA.perturbation_apply, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    proj_of_ne hK hl h0 (holes_mem hh hz), proj_of_ne hK hl h1 (hA.holes_excite hz),
    proj_of_ne hK hl h2 (hA.holes_fill hz), proj_of_ne hK hl h0 (hA.holes_wander hz)]
  simp

private theorem resolvent_perturb_one {z : M} (hz : holes c cdag S z = (1 : ℂ) • z) :
    K ((h + ε • bilinear c cdag A) z) =
      l⁻¹ • h z + (ε * (l * 2)⁻¹) • E₊ z + (ε * l⁻¹) • E₀ z := by
  rw [hA.perturbation_apply, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    resolvent_of_ne hK hl one_ne_zero (holes_mem hh hz),
    resolvent_of_ne hK hl (by norm_num) (hA.holes_excite hz),
    resolvent_of_zero hK (by simpa using hA.holes_fill hz),
    resolvent_of_ne hK hl one_ne_zero (hA.holes_wander hz)]
  simp only [smul_zero, add_zero, mul_one, smul_smul, one_add_one_eq_two]

private theorem resolvent_perturb_two {z : M} (hz : holes c cdag S z = (2 : ℂ) • z) :
    K ((h + ε • bilinear c cdag A) z) =
      (l * 2)⁻¹ • h z + (ε * (l * 3)⁻¹) • E₊ z + (ε * l⁻¹) • E₋ z + (ε * (l * 2)⁻¹) • E₀ z := by
  have h1 : (2 : ℂ) - 1 = 1 := by norm_num
  have h2 : (2 : ℂ) + 1 = 3 := by norm_num
  rw [hA.perturbation_apply, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    resolvent_of_ne hK hl two_ne_zero (holes_mem hh hz),
    resolvent_of_ne hK hl (by norm_num) (hA.holes_excite hz),
    resolvent_of_ne hK hl (by norm_num) (hA.holes_fill hz),
    resolvent_of_ne hK hl two_ne_zero (hA.holes_wander hz), h1, h2]
  simp only [mul_one, smul_smul]

variable (hx : x ∈ filled c cdag S)

include hx

omit hK hl hh in
private theorem holes_excite_filled : holes c cdag S (E₊ x) = (1 : ℂ) • E₊ x := by
  simpa using hA.holes_excite (k := 0) (z := x) (by rw [holes_apply_filled hA.isCAR hx, zero_smul])

omit hK hl hh in
private theorem perturb_filled :
    (h + ε • bilinear c cdag A) x = h x + ε • E₊ x := by
  rw [hA.perturbation_apply, hA.fill_apply hx, hA.wander_apply hx, smul_zero, add_zero, add_zero]

omit [Fintype n] hl hh in
private theorem proj_filled : P x = x :=
  proj_of_zero hK (by rw [holes_apply_filled hA.isCAR hx, zero_smul])

/-- **First order**: the effective Hamiltonian is `h`. -/
theorem first_apply : EffectiveSeries.first P (h + ε • bilinear c cdag A) x = h x := by
  have h1 := proj_filled hK hA hx
  rw [EffectiveSeries.first, Module.End.mul_apply, Module.End.mul_apply, h1,
    perturb_filled hA hx, map_add, map_smul,
    proj_filled hK hA (apply_mem_filled hh hx),
    proj_of_ne hK hl one_ne_zero (holes_excite_filled hA hx), smul_zero, add_zero]

private theorem resolvent_filled :
    K ((h + ε • bilinear c cdag A) x) = (ε * l⁻¹) • E₊ x := by
  rw [perturb_filled hA hx, map_add, map_smul,
    resolvent_of_zero hK (by
      rw [holes_apply_filled hA.isCAR (apply_mem_filled hh hx), zero_smul]),
    resolvent_of_ne hK hl one_ne_zero (holes_excite_filled hA hx), zero_add, mul_one,
    smul_smul]

omit hh in
private theorem resolvent_excite : K (E₊ x) = l⁻¹ • E₊ x := by
  rw [resolvent_of_ne hK hl one_ne_zero (holes_excite_filled hA hx), mul_one]

private theorem word_two :
    (P * (h + ε • bilinear c cdag A) * K * (h + ε • bilinear c cdag A) * P) x =
      (ε ^ 2 * l⁻¹) • returnSum S A 1 x := by
  have h1 := hA.fill_excite (one_mem _) hx
  simp only [Module.End.one_apply] at h1
  simp only [Module.End.mul_apply]
  rw [proj_filled hK hA hx, resolvent_filled hK hl hA hh hx, map_smul, map_smul,
    proj_perturb_one hK hl hA hh (holes_excite_filled hA hx), h1, smul_smul]
  ring_nf

private theorem word_admixture :
    (P * (h + ε • bilinear c cdag A) * K * K * (h + ε • bilinear c cdag A) * P) x =
      (ε ^ 2 * l⁻¹ ^ 2) • returnSum S A 1 x := by
  have h1 := hA.fill_excite (one_mem _) hx
  simp only [Module.End.one_apply] at h1
  simp only [Module.End.mul_apply]
  rw [proj_filled hK hA hx, resolvent_filled hK hl hA hh hx, map_smul,
    resolvent_excite hK hl hA hx, map_smul, map_smul, map_smul, map_smul,
    proj_perturb_one hK hl hA hh (holes_excite_filled hA hx), h1, smul_smul, smul_smul]
  ring_nf

private theorem word_admixture_cube :
    (P * (h + ε • bilinear c cdag A) * K * K * K * (h + ε • bilinear c cdag A) * P) x =
      (ε ^ 2 * l⁻¹ ^ 3) • returnSum S A 1 x := by
  have h1 := hA.fill_excite (one_mem _) hx
  simp only [Module.End.one_apply] at h1
  simp only [Module.End.mul_apply]
  rw [proj_filled hK hA hx, resolvent_filled hK hl hA hh hx]
  simp only [map_smul, resolvent_excite hK hl hA hx]
  rw [proj_perturb_one hK hl hA hh (holes_excite_filled hA hx), h1, smul_smul, smul_smul,
    smul_smul]
  ring_nf

/-- `P A K A K A x`, and the same with `K²` in place of the last `K`. -/
private theorem proj_perturb_resolvent_excite :
    P ((h + ε • bilinear c cdag A) (K ((h + ε • bilinear c cdag A) (E₊ x)))) =
      (ε * l⁻¹) • returnSum S A h x := by
  have he := holes_excite_filled hA hx
  have h2 : E₋ (E₀ (E₊ x)) = 0 := by
    simpa only [Module.End.one_apply] using
      hA.fill_wander_excite (one_mem _) (one_mem _) hx
  rw [resolvent_perturb_one hK hl hA hh he]
  simp only [map_add, map_smul]
  rw [proj_perturb_one hK hl hA hh (holes_mem hh he),
    proj_perturb_of_ne hK hl hA hh (by norm_num) (by norm_num) (by norm_num)
      (hA.holes_excite he),
    proj_perturb_one hK hl hA hh (hA.holes_wander he), h2, hA.fill_excite hh hx, smul_zero,
    smul_zero, smul_zero, add_zero, add_zero, smul_smul, mul_comm]

private theorem word_three :
    (P * (h + ε • bilinear c cdag A) * K * (h + ε • bilinear c cdag A) * K *
      (h + ε • bilinear c cdag A) * P) x = (ε ^ 2 * l⁻¹ ^ 2) • returnSum S A h x := by
  simp only [Module.End.mul_apply]
  rw [proj_filled hK hA hx, resolvent_filled hK hl hA hh hx]
  simp only [map_smul]
  rw [proj_perturb_resolvent_excite hK hl hA hh hx, smul_smul]
  ring_nf

private theorem word_three_right :
    (P * (h + ε • bilinear c cdag A) * K * (h + ε • bilinear c cdag A) * K * K *
      (h + ε • bilinear c cdag A) * P) x = (ε ^ 2 * l⁻¹ ^ 3) • returnSum S A h x := by
  simp only [Module.End.mul_apply]
  rw [proj_filled hK hA hx, resolvent_filled hK hl hA hh hx, map_smul,
    resolvent_excite hK hl hA hx]
  simp only [map_smul]
  rw [proj_perturb_resolvent_excite hK hl hA hh hx, smul_smul, smul_smul]
  ring_nf

private theorem word_three_left :
    (P * (h + ε • bilinear c cdag A) * K * K * (h + ε • bilinear c cdag A) * K *
      (h + ε • bilinear c cdag A) * P) x = (ε ^ 2 * l⁻¹ ^ 3) • returnSum S A h x := by
  have he := holes_excite_filled hA hx
  have h2 : E₋ (E₀ (E₊ x)) = 0 := by
    simpa only [Module.End.one_apply] using
      hA.fill_wander_excite (one_mem _) (one_mem _) hx
  simp only [Module.End.mul_apply]
  rw [proj_filled hK hA hx, resolvent_filled hK hl hA hh hx]
  simp only [map_smul]
  rw [resolvent_perturb_one hK hl hA hh he]
  simp only [map_add, map_smul]
  rw [resolvent_of_ne hK hl one_ne_zero (holes_mem hh he),
    resolvent_of_ne hK hl (by norm_num) (hA.holes_excite he),
    resolvent_of_ne hK hl one_ne_zero (hA.holes_wander he)]
  simp only [map_smul]
  rw [proj_perturb_one hK hl hA hh (holes_mem hh he),
    proj_perturb_of_ne hK hl hA hh (by norm_num) (by norm_num) (by norm_num)
      (hA.holes_excite he),
    proj_perturb_one hK hl hA hh (hA.holes_wander he), h2, hA.fill_excite hh hx, mul_one]
  simp only [smul_zero, add_zero, smul_smul]
  ring_nf

private theorem word_four :
    (P * (h + ε • bilinear c cdag A) * K * (h + ε • bilinear c cdag A) * K *
      (h + ε • bilinear c cdag A) * K * (h + ε • bilinear c cdag A) * P) x =
      (ε ^ 2 * l⁻¹ ^ 3) • returnSum S A (h * h) x +
        (ε ^ 4 * l⁻¹ ^ 3) • ((returnSum S A 1 * returnSum S A 1) x + loopSum S A x) := by
  have he := holes_excite_filled hA hx
  have hee : holes c cdag S (E₊ (E₊ x)) = (2 : ℂ) • E₊ (E₊ x) := by
    rw [hA.holes_excite he, one_add_one_eq_two]
  have hw1 : E₋ (h (E₀ (E₊ x))) = 0 := by
    simpa only [Module.End.one_apply] using hA.fill_wander_excite hh (one_mem _) hx
  have hw2 : E₋ (E₀ (h (E₊ x))) = 0 := by
    simpa only [Module.End.one_apply] using hA.fill_wander_excite (one_mem _) hh hx
  have hw3 : E₋ (h (h (E₊ x))) = returnSum S A (h * h) x := by
    simpa only [Module.End.mul_apply] using hA.fill_excite (mul_mem hh hh) hx
  have hfill := hA.holes_fill hee
  rw [show (2 : ℂ) - 1 = 1 by norm_num] at hfill
  have h2 (z : M) (k : ℂ) (hk : k = 2 ∨ k = 3) (hz : holes c cdag S z = k • z) :
      P ((h + ε • bilinear c cdag A) z) = 0 :=
    proj_perturb_of_ne hK hl hA hh (by rcases hk with rfl | rfl <;> norm_num)
      (by rcases hk with rfl | rfl <;> norm_num) (by rcases hk with rfl | rfl <;> norm_num) hz
  simp only [Module.End.mul_apply]
  rw [proj_filled hK hA hx, resolvent_filled hK hl hA hh hx]
  simp only [map_smul]
  rw [resolvent_perturb_one hK hl hA hh he]
  simp only [map_add, map_smul]
  rw [resolvent_perturb_one hK hl hA hh (holes_mem hh he),
    resolvent_perturb_two hK hl hA hh hee,
    resolvent_perturb_one hK hl hA hh (hA.holes_wander he)]
  simp only [map_add, map_smul]
  rw [proj_perturb_one hK hl hA hh (holes_mem hh (holes_mem hh he)),
    h2 _ _ (.inl one_add_one_eq_two) (hA.holes_excite (holes_mem hh he)),
    proj_perturb_one hK hl hA hh (hA.holes_wander (holes_mem hh he)),
    h2 _ _ (.inl rfl) (holes_mem hh hee),
    h2 _ _ (.inr (by norm_num)) (hA.holes_excite hee),
    proj_perturb_one hK hl hA hh hfill,
    h2 _ _ (.inl rfl) (hA.holes_wander hee),
    proj_perturb_one hK hl hA hh (holes_mem hh (hA.holes_wander he)),
    h2 _ _ (.inl one_add_one_eq_two) (hA.holes_excite (hA.holes_wander he)),
    proj_perturb_one hK hl hA hh (hA.holes_wander (hA.holes_wander he)), hw1, hw2, hw3,
    hA.fill_wander_wander_excite hx, hA.fill_fill_excite_excite hx, loopSum,
    Finset.sum_sub_distrib, LinearMap.sub_apply]
  match_scalars <;> field_simp

/-- **Second order**: `-(ε² / l) τ(1)`, each fermion leaving its mode and returning. -/
theorem second_apply : EffectiveSeries.second P K (h + ε • bilinear c cdag A) x =
    -(ε ^ 2 / l) • returnSum S A 1 x := by
  rw [EffectiveSeries.second, LinearMap.neg_apply, word_two hK hl hA hh hx, neg_smul,
    div_eq_mul_inv]

/-- **Third order**: `(ε² / l²) (τ(h) - ½ (τ(1) h + h τ(1)))`. -/
theorem third_apply : EffectiveSeries.third P K (h + ε • bilinear c cdag A) x =
    (ε ^ 2 / l ^ 2) • (returnSum S A h - (2⁻¹ : ℂ) • (returnSum S A 1 * h + h * returnSum S A 1)) x
    := by
  have h1 := apply_mem_filled hh hx
  have h2 := apply_mem_filled hA.returnSum_one_mem hx
  rw [EffectiveSeries.third, LinearMap.sub_apply, word_three hK hl hA hh hx, LinearMap.smul_apply,
    LinearMap.add_apply, Module.End.mul_apply _ (EffectiveSeries.first P _),
    first_apply hK hl hA hh hx, word_admixture hK hl hA hh h1,
    Module.End.mul_apply (EffectiveSeries.first P _), word_admixture hK hl hA hh hx, map_smul,
    first_apply hK hl hA hh h2]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply]
  match_scalars <;> field_simp

omit hK hl hA hh hx in
/-- The fourth order as a combination of words, applied to a vector. -/
private theorem fourth_words (w₄ w₂ a₂ a₃ t t' f : Module.End ℂ M) (x : M) :
    (-w₄ + (2⁻¹ : ℂ) • (a₂ * w₂ + w₂ * a₂) + (2⁻¹ : ℂ) • ((t + t') * f + f * (t + t')) -
      (2⁻¹ : ℂ) • (a₃ * (f * f) + f * f * a₃)) x =
      -w₄ x + (2⁻¹ : ℂ) • (a₂ (w₂ x) + w₂ (a₂ x)) +
        (2⁻¹ : ℂ) • (t (f x) + t' (f x) + (f (t x) + f (t' x))) -
        (2⁻¹ : ℂ) • (a₃ (f (f x)) + f (f (a₃ x))) := by
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    Module.End.mul_apply, map_add]

/-- **Fourth order**: with `h` acting while one fermion is away from its mode, and the sum over
four hops. The products `τ(1)²` of independent excitations cancel. -/
theorem fourth_apply : EffectiveSeries.fourth P K (h + ε • bilinear c cdag A) x =
    -(ε ^ 2 / l ^ 3) • (returnSum S A (h * h) - returnSum S A h * h - h * returnSum S A h +
      (2⁻¹ : ℂ) • (returnSum S A 1 * (h * h) + h * h * returnSum S A 1)) x -
      (ε ^ 4 / l ^ 3) • loopSum S A x := by
  have hret {X : Module.End ℂ M} (hX : X ∈ modeCommutant c cdag) :
      returnSum S A X ∈ modeCommutant c cdag :=
    sum_mem fun r _ ↦ sum_mem fun m _ ↦ mul_mem (mul_mem (hA.mem r m) hX) (hA.mem m r)
  have h1 := apply_mem_filled hh hx
  have h2 := apply_mem_filled hh h1
  have h3 := apply_mem_filled hA.returnSum_one_mem hx
  have h4 := apply_mem_filled hh h3
  have h5 := apply_mem_filled (hret hh) hx
  rw [EffectiveSeries.fourth, fourth_words, word_four hK hl hA hh hx, word_two hK hl hA hh hx,
    word_admixture hK hl hA hh hx, first_apply hK hl hA hh hx, first_apply hK hl hA hh h1,
    word_three_left hK hl hA hh hx, word_three_right hK hl hA hh hx,
    word_three_left hK hl hA hh h1, word_three_right hK hl hA hh h1,
    word_admixture_cube hK hl hA hh hx, word_admixture_cube hK hl hA hh h2]
  simp only [map_smul]
  rw [word_two hK hl hA hh h3, word_admixture hK hl hA hh h3, first_apply hK hl hA hh h3,
    first_apply hK hl hA hh h4, first_apply hK hl hA hh h5]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]
  match_scalars <;> field_simp <;> ring

end Resolvent

end Orders

end IsConfinedHopping

end FermionHopping

end LGT
