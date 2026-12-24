/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Reduction.FilledFermionBilinear

/-!
# The loop method with a `U(1)` gauge field, order by order

Auxiliary fermions of several species hop on a lattice with the link variables of a `U(1)` gauge
field, `H_int = ε Σ_{s,e} (ψ†_{s, src e} U_e ψ_{s, dst e} + h.c.)`, and a constraint of strength `λ`
holds them at their vertices at rest. The electric energy `H_E = μ Σ_e L_e²`, `μ = g² / 2`, is part
of the perturbation. The orders of the effective Hamiltonian in `H_E + H_int`
(`LGT.EffectiveSeries`) are computed on the states whose fermions are all at rest, on any finite
lattice every link of which has exactly one end at rest. The link spaces are those of the full
`U(1)`: only the commutation relations of the fluxes and the link variables are used, and no bound
on `H_E` is assumed.

* First order: `H_E`.
* Second order: the constant `-(ε² / λ) |E|`.
* Third order: `(ε² μ / λ²) (|E| - 2 Σ_v div_v L)`, the sum over the vertices at rest.
* Fourth order: `-(ε² μ² / λ³) (|E| + 4 Σ_e L_e² - 4 Σ_v div_v L)` and the sum over four hops.

On the states obeying the Gauss law the divergences are constants. The square torus, where the sum
over four hops gives the plaquette term, is in `LGTLean/Examples/LoopMethodTorus.lean`, and the
realization on the Fock space and the flux basis in `LGTLean/Examples/LoopMethodFock.lean`.

Source: Zohar, Cirac, Reznik, arXiv:1303.5040v3, lines 1031–1134. The source prints
`+μ² ε² / λ³` for the coefficient `-4 μ² ε² / λ³` of `Σ_e L_e²` in fourth order; see
`docs/paper-gaps/zcr13_loop_electric_term.tex`.

## Main definitions

* `LGT.LoopMethodSeries.FluxFermions` — the fermions and the gauge field.
* `LGT.LoopMethodSeries.IsRestPattern` — the condition on the vertices at rest.
* `LGT.LoopMethodSeries.FluxFermions.hopping`, `electric`, `constraint`, `gauss`.

## Main results

* `LGT.LoopMethodSeries.FluxFermions.first_apply`, `second_apply`, `third_apply`, `fourth_apply`.
* `LGT.LoopMethodSeries.FluxFermions.commute_gauss_hopping` — the hopping is gauge invariant.
-/

noncomputable section

namespace LGT

namespace LoopMethodSeries

open FermionHopping

variable {σ V E M : Type*} [DecidableEq σ] [DecidableEq V] [DecidableEq E]
  [AddCommGroup M] [Module ℂ M]

variable (σ V E M) in
/-- **Fermions of the species `σ` on the vertices and a `U(1)` gauge field on the links**, acting
on a space `M`: modes with the canonical anticommutation relations, the operators `shift w` raising
the flux by `w : E → ℤ`, a representation of the group `ℤ^E`, and the electric fields `L e`, with
`L_e shift(w) = shift(w) (L_e + w_e)`. The link variable is `U_e = shift(1_e)`, with
`[L_e, U_e] = U_e`. -/
structure FluxFermions where
  /-- The annihilation operators. -/
  c : σ × V → Module.End ℂ M
  /-- The creation operators. -/
  cdag : σ × V → Module.End ℂ M
  /-- The operator raising the fluxes. -/
  shift : Multiplicative (E → ℤ) →* Module.End ℂ M
  /-- The electric field of a link. -/
  field : E → Module.End ℂ M
  isCAR : IsCAR c cdag
  shift_mem : ∀ w, shift w ∈ modeCommutant c cdag
  field_mem : ∀ e, field e ∈ modeCommutant c cdag
  commute_field : ∀ e e', Commute (field e) (field e')
  field_mul_shift : ∀ e (w : E → ℤ), field e * shift (.ofAdd w) =
    shift (.ofAdd w) * (field e + (w e : ℂ) • 1)

namespace FluxFermions

variable (F : FluxFermions σ V E M) (Λ : Lattice V E)

/-- The operator raising the flux by `w`, written additively. -/
def raiseBy (w : E → ℤ) : Module.End ℂ M :=
  F.shift (.ofAdd w)

omit [DecidableEq E] in
theorem raiseBy_mul (w w' : E → ℤ) : F.raiseBy w * F.raiseBy w' = F.raiseBy (w + w') := by
  rw [raiseBy, raiseBy, raiseBy, ofAdd_add, map_mul]

omit [DecidableEq E] in
@[simp]
theorem raiseBy_zero : F.raiseBy 0 = 1 := by
  rw [raiseBy, ofAdd_zero, map_one]

omit [DecidableEq E] in
theorem commute_raiseBy (w w' : E → ℤ) : Commute (F.raiseBy w) (F.raiseBy w') := by
  rw [Commute, SemiconjBy, raiseBy_mul, raiseBy_mul, add_comm]

/-- **The hopping** `Σ_{s,e} (ψ†_{s, src e} U_e ψ_{s, dst e} + h.c.)`. Source: arXiv:1303.5040v3,
lines 1042–1046. -/
def hopping [Fintype σ] [Fintype E] : Module.End ℂ M :=
  ∑ s, ∑ e, (F.raiseBy (Pi.single e 1) * (F.cdag (s, Λ.src e) * F.c (s, Λ.dst e)) +
    F.raiseBy (-Pi.single e 1) * (F.cdag (s, Λ.dst e) * F.c (s, Λ.src e)))

/-- **The electric energy** `μ Σ_e L_e²`, `μ = g² / 2`. Source: arXiv:1303.5040v3, line 1037. -/
def electric [Fintype E] (μ : ℂ) : Module.End ℂ M :=
  μ • ∑ e, F.field e * F.field e

/-- **The constraint** `H_C = -λ Σ_{s,v} F_s(v) ψ†_{s,v} ψ_{s,v}`: `F_s(v) = 1` when the species `s`
rests at the vertex `v`. Source: arXiv:1303.5040v3, lines 1048–1052. -/
def constraint [Fintype σ] [Fintype V] (rest : V → Option σ) (l : ℂ) : Module.End ℂ M :=
  -(l • ∑ v, ∑ s, if rest v = some s then F.cdag (s, v) * F.c (s, v) else 0)

end FluxFermions

variable [Fintype σ] [Fintype V] [Fintype E]

/-- The modes at rest: the species `s` at the vertices `v` with `rest v = some s`. -/
def restModes (rest : V → Option σ) : Finset (σ × V) :=
  Finset.univ.filter fun p ↦ rest p.2 = some p.1

omit [DecidableEq V] in
@[simp]
theorem mem_restModes {rest : V → Option σ} {p : σ × V} :
    p ∈ restModes rest ↔ rest p.2 = some p.1 := by
  simp [restModes]

/-- **The geometry of the loop method**: every link has exactly one end at which a species rests,
and no two links join the same two vertices. Source: arXiv:1303.5040v3, lines 1053–1056 and 1112
("each link is a neighbor of exactly one even vertex"). -/
structure IsRestPattern (Λ : Lattice V E) (rest : V → Option σ) : Prop where
  one_end : ∀ e, (rest (Λ.src e)).isSome = !(rest (Λ.dst e)).isSome
  simple : ∀ e e', Λ.src e = Λ.src e' → Λ.dst e = Λ.dst e' → e = e'
  simple' : ∀ e e', Λ.src e = Λ.dst e' → Λ.dst e ≠ Λ.src e'

variable {Λ : Lattice V E} {rest : V → Option σ} (F : FluxFermions σ V E M)

namespace FluxFermions

/-- The amplitudes of the hopping: a fermion moves from the vertex of the column to that of the
row. -/
def hopMatrix (Λ : Lattice V E) : Matrix (σ × V) (σ × V) (Module.End ℂ M) :=
  Matrix.of fun p q ↦ if p.1 = q.1 then ∑ e,
    ((if Λ.src e = p.2 ∧ Λ.dst e = q.2 then F.raiseBy (Pi.single e 1) else 0) +
      if Λ.dst e = p.2 ∧ Λ.src e = q.2 then F.raiseBy (-Pi.single e 1) else 0) else 0

theorem bilinear_hopMatrix : bilinear F.c F.cdag (F.hopMatrix Λ) = F.hopping Λ := by
  have h1 (s : σ) (e : E) (a b : V) (X : Module.End ℂ M) :
      ∑ x, ∑ y, (if a = x ∧ b = y then X * (F.cdag (s, x) * F.c (s, y)) else 0) =
        X * (F.cdag (s, a) * F.c (s, b)) := by
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have h2 (s : σ) (x : V) : ∑ t, ∑ y, F.hopMatrix Λ (s, x) (t, y) * (F.cdag (s, x) * F.c (t, y)) =
      ∑ y, F.hopMatrix Λ (s, x) (s, y) * (F.cdag (s, x) * F.c (s, y)) :=
    Finset.sum_eq_single s (fun t _ ht ↦ Finset.sum_eq_zero fun y _ ↦ by
      simp [hopMatrix, Ne.symm ht]) (by simp)
  simp only [bilinear, Fintype.sum_prod_type, h2, hopping]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [hopMatrix, Matrix.of_apply, ite_true, Finset.sum_mul, add_mul, ite_mul, zero_mul]
  symm
  calc _ = ∑ e, ∑ x, ∑ y,
        ((if Λ.src e = x ∧ Λ.dst e = y then F.raiseBy (Pi.single e 1) *
            (F.cdag (s, x) * F.c (s, y)) else 0) +
          if Λ.dst e = x ∧ Λ.src e = y then F.raiseBy (-Pi.single e 1) *
            (F.cdag (s, x) * F.c (s, y)) else 0) := by
        simp only [Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun e _ ↦ (h1 s e _ _ _).symm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm

omit [DecidableEq E] [Fintype E] in
theorem constraint_add_card (l : ℂ) :
    F.constraint rest l + (l * (restModes rest).card) • (1 : Module.End ℂ M) =
      l • holes F.c F.cdag (restModes rest) := by
  rw [holes, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, constraint,
    smul_sub, smul_smul, neg_add_eq_sub, restModes, Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_comm]

theorem isConfinedHopping (h : IsRestPattern Λ rest) :
    IsConfinedHopping F.c F.cdag (restModes rest) (F.hopMatrix Λ) := by
  have hzero {s : σ} {x y : V} (hxy : (rest x).isSome = (rest y).isSome) :
      F.hopMatrix Λ (s, x) (s, y) = 0 := by
    rw [hopMatrix, Matrix.of_apply, ite_eq_left rfl]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have he := h.one_end e
    rw [ite_eq_right, ite_eq_right, add_zero] <;> rintro ⟨rfl, rfl⟩
    · exact Bool.not_ne_self _ (he.symm.trans hxy.symm)
    · exact Bool.not_ne_self _ (he.symm.trans hxy)
  have hne {s t : σ} (x y : V) (hst : s ≠ t) : F.hopMatrix Λ (s, x) (t, y) = 0 := ite_eq_right hst
  refine ⟨F.isCAR, fun p q ↦ ?_, fun p q p' q' ↦ ?_, ?_, ?_⟩
  · rw [hopMatrix, Matrix.of_apply]
    split_ifs
    · refine sum_mem fun e _ ↦ add_mem ?_ ?_ <;> split_ifs
      exacts [F.shift_mem _, zero_mem _, F.shift_mem _, zero_mem _]
    · exact zero_mem _
  · have h1 (p q : σ × V) (X : Module.End ℂ M) (hX : ∀ w, Commute (F.raiseBy w) X) :
        Commute (F.hopMatrix Λ p q) X := by
      rw [hopMatrix, Matrix.of_apply]
      split_ifs
      · refine Commute.sum_left _ _ _ fun e _ ↦ Commute.add_left ?_ ?_ <;> split_ifs
        exacts [hX _, Commute.zero_left _, hX _, Commute.zero_left _]
      · exact Commute.zero_left _
    exact h1 p q _ fun w ↦ (h1 p' q' _ fun w' ↦ F.commute_raiseBy w' w).symm
  · rintro ⟨s, x⟩ hx ⟨t, y⟩ hy
    rw [mem_restModes] at hx hy
    by_cases hst : s = t
    · subst hst
      exact hzero (by simp only at hx hy; rw [hx, hy])
    · exact hne x y hst
  · rintro ⟨s', x'⟩ hx' ⟨t', y'⟩ hy' ⟨t, y⟩ hy ⟨s, x⟩ hx
    rw [mem_restModes] at hx hy hx' hy'
    simp only at hx hy hx' hy'
    by_cases h1 : s' = t'; swap
    · exact .inl (hne _ _ h1)
    by_cases h2 : t' = t; swap
    · exact .inr (.inl (hne _ _ h2))
    by_cases h3 : t = s; swap
    · exact .inr (.inr (hne _ _ h3))
    subst h1 h2 h3
    by_cases h4 : (rest y').isSome
    · exact .inl (hzero (by rw [hx', h4]; rfl))
    · by_cases h5 : (rest y).isSome
      · exact .inr (.inr (hzero (by rw [hx, h5]; rfl)))
      · exact .inr (.inl (hzero (by simp_all)))

/-- The sign of a link: `1` for a positive link, which starts at a vertex at rest, `-1` for a
negative one, which ends there. Source: arXiv:1303.5040v3, lines 1101–1102. -/
def linkSign (Λ : Lattice V E) (rest : V → Option σ) (e : E) : ℤ :=
  if (rest (Λ.src e)).isSome then 1 else -1

omit [Fintype σ] [Fintype V] in
theorem hopMatrix_src_dst (h : IsRestPattern Λ rest) (s : σ) (e : E) :
    F.hopMatrix Λ (s, Λ.src e) (s, Λ.dst e) = F.raiseBy (Pi.single e 1) := by
  rw [hopMatrix, Matrix.of_apply, ite_eq_left rfl, Finset.sum_eq_single e]
  · rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right fun h' ↦ h.simple' e e h'.2 h'.1, add_zero]
  · intro e' _ he'
    rw [ite_eq_right fun h' ↦ he' (h.simple e' e h'.1 h'.2),
      ite_eq_right fun h' ↦ h.simple' e' e h'.2 h'.1, add_zero]
  · simp

omit [Fintype σ] [Fintype V] in
theorem hopMatrix_dst_src (h : IsRestPattern Λ rest) (s : σ) (e : E) :
    F.hopMatrix Λ (s, Λ.dst e) (s, Λ.src e) = F.raiseBy (-Pi.single e 1) := by
  rw [hopMatrix, Matrix.of_apply, ite_eq_left rfl, Finset.sum_eq_single e]
  · rw [ite_eq_right fun h' ↦ h.simple' e e h'.1 h'.2, ite_eq_left ⟨rfl, rfl⟩, zero_add]
  · intro e' _ he'
    rw [ite_eq_right fun h' ↦ h.simple' e' e h'.1 h'.2,
      ite_eq_right fun h' ↦ he' (h.simple e' e h'.2 h'.1), add_zero]
  · simp

/-- **A fermion leaves its vertex and returns, on every link once.** -/
theorem returnSum_hopMatrix (h : IsRestPattern Λ rest) (X : Module.End ℂ M) :
    returnSum (restModes rest) (F.hopMatrix Λ) X =
      ∑ e, F.raiseBy (Pi.single e (linkSign Λ rest e)) * X *
        F.raiseBy (-Pi.single e (linkSign Λ rest e)) := by
  have hs (e : E) : ∃ s, (rest (Λ.src e) = some s ∧ rest (Λ.dst e) = none) ∨
      (rest (Λ.src e) = none ∧ rest (Λ.dst e) = some s) := by
    have he := h.one_end e
    rcases h1 : rest (Λ.src e) with _ | s <;> rcases h2 : rest (Λ.dst e) with _ | t <;>
      simp_all
  choose sp hsp using hs
  rw [returnSum, ← Finset.sum_product']
  symm
  refine Finset.sum_of_injOn (fun e ↦ if (rest (Λ.src e)).isSome then
    ((sp e, Λ.src e), (sp e, Λ.dst e)) else ((sp e, Λ.dst e), (sp e, Λ.src e))) ?_ ?_ ?_ ?_
  · intro e _ e' _ hee
    rcases hsp e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hsp e' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      simp only [h1, h3, Option.isSome_some, Option.isSome_none, ite_true, Bool.false_eq_true,
        ite_false, Prod.mk.injEq] at hee
    · exact h.simple e e' hee.1.2 hee.2.2
    · exact absurd hee.2.2 (h.simple' e e' hee.1.2)
    · exact absurd hee.1.2 (h.simple' e e' hee.2.2)
    · exact h.simple e e' hee.2.2 hee.1.2
  · intro e _
    rcases hsp e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · rintro ⟨⟨s, x⟩, ⟨t, y⟩⟩ hp hne
    simp only [Finset.mem_product, mem_restModes, Finset.mem_compl] at hp
    by_contra h0
    have hst : s = t := by
      by_contra hst
      exact h0 (by rw [hopMatrix, Matrix.of_apply, ite_eq_right hst, zero_mul, zero_mul])
    subst hst
    have h1 : F.hopMatrix Λ (s, x) (s, y) ≠ 0 := fun h1 ↦ h0 (by rw [h1, zero_mul, zero_mul])
    rw [hopMatrix, Matrix.of_apply, ite_eq_left rfl] at h1
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    refine hne ⟨e, by simp, ?_⟩
    by_cases h2 : Λ.src e = x ∧ Λ.dst e = y
    · obtain ⟨rfl, rfl⟩ := h2
      rcases hsp e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    · by_cases h3 : Λ.dst e = x ∧ Λ.src e = y
      · obtain ⟨rfl, rfl⟩ := h3
        rcases hsp e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      · exact absurd (by rw [ite_eq_right h2, ite_eq_right h3, add_zero]) he
  · intro e _
    rcases hsp e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [linkSign, h1, Option.isSome_some, Option.isSome_none, ite_true,
        Bool.false_eq_true, ite_false, F.hopMatrix_src_dst h, F.hopMatrix_dst_src h, neg_neg,
        Pi.single_neg]

/-! ### The electric energy -/

omit [DecidableEq E] [Fintype σ] [Fintype V] [Fintype E] in
/-- `shift(w) L_e shift(-w) = L_e - w_e`. -/
theorem raiseBy_mul_field_mul (w : E → ℤ) (e : E) :
    F.raiseBy w * F.field e * F.raiseBy (-w) = F.field e - (w e : ℂ) • 1 := by
  have h1 := F.field_mul_shift e w
  have h2 : F.raiseBy w * F.raiseBy (-w) = 1 := by rw [raiseBy_mul, add_neg_cancel, raiseBy_zero]
  change F.field e * F.raiseBy w = F.raiseBy w * (F.field e + _) at h1
  rw [mul_add, mul_smul_comm, mul_one, ← sub_eq_iff_eq_add] at h1
  rw [← h1, sub_mul, mul_assoc, h2, smul_mul_assoc, h2, mul_one]

omit [Fintype σ] [Fintype V] in
/-- The electric energy seen by a fermion away from its vertex: on a positive link
`U h U† = h + μ (1 - 2 L_e)`, on a negative one `U† h U = h + μ (1 + 2 L_e)`. Source:
arXiv:1303.5040v3, lines 1103–1110. -/
theorem raiseBy_mul_electric_mul (μ : ℂ) (e : E) {s : ℤ} (hs : s * s = 1) :
    F.raiseBy (Pi.single e s) * F.electric μ * F.raiseBy (-Pi.single e s) =
      F.electric μ + μ • (1 - (2 * s : ℂ) • F.field e) := by
  have h2 : F.raiseBy (-Pi.single e s) * F.raiseBy (Pi.single e s) = 1 := by
    rw [raiseBy_mul, neg_add_cancel, raiseBy_zero]
  have h3 (e' : E) : F.raiseBy (Pi.single e s) * (F.field e' * F.field e') *
      F.raiseBy (-Pi.single e s) = F.field e' * F.field e' +
        if e' = e then 1 - (2 * s : ℂ) • F.field e else 0 := by
    calc _ = F.raiseBy (Pi.single e s) * F.field e' *
          (F.raiseBy (-Pi.single e s) * F.raiseBy (Pi.single e s)) * F.field e' *
            F.raiseBy (-Pi.single e s) := by rw [h2, mul_one]; simp only [mul_assoc]
      _ = (F.raiseBy (Pi.single e s) * F.field e' * F.raiseBy (-Pi.single e s)) *
          (F.raiseBy (Pi.single e s) * F.field e' * F.raiseBy (-Pi.single e s)) := by
        simp only [mul_assoc]
      _ = _ := by
        rw [raiseBy_mul_field_mul]
        have hs' : (s : ℂ) * s = 1 := by exact_mod_cast hs
        split_ifs with he
        · subst he
          simp only [Pi.single_eq_same, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
            mul_one]
          match_scalars <;> grind
        · simp [Pi.single_eq_of_ne he]
  rw [electric, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_add]

omit [DecidableEq E] [Fintype σ] [Fintype V] in
theorem electric_mem (μ : ℂ) : F.electric μ ∈ modeCommutant F.c F.cdag :=
  Subalgebra.smul_mem _ (sum_mem fun e _ ↦ mul_mem (F.field_mem e) (F.field_mem e)) _

/-- The shift of the electric energy by a fermion away from its vertex on the link `e`. -/
def linkShift (Λ : Lattice V E) (rest : V → Option σ) (e : E) : Module.End ℂ M :=
  1 - (2 * linkSign Λ rest e : ℂ) • F.field e

omit [DecidableEq σ] [DecidableEq V] [DecidableEq E] [Fintype σ] [Fintype V] [Fintype E] in
theorem linkSign_mul_self (e : E) : linkSign Λ rest e * linkSign Λ rest e = 1 := by
  rw [linkSign]; split_ifs <;> rfl

theorem returnSum_one (h : IsRestPattern Λ rest) :
    returnSum (restModes rest) (F.hopMatrix Λ) 1 = (Fintype.card E : ℂ) • 1 := by
  rw [F.returnSum_hopMatrix h]
  simp [raiseBy_mul, raiseBy_zero, Nat.cast_smul_eq_nsmul]

theorem returnSum_electric (h : IsRestPattern Λ rest) (μ : ℂ) :
    returnSum (restModes rest) (F.hopMatrix Λ) (F.electric μ) =
      (Fintype.card E : ℂ) • F.electric μ + μ • ∑ e, F.linkShift Λ rest e := by
  rw [F.returnSum_hopMatrix h]
  simp only [F.raiseBy_mul_electric_mul μ _ (linkSign_mul_self _), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Finset.smul_sum, Nat.cast_smul_eq_nsmul, linkShift]

theorem returnSum_electric_sq (h : IsRestPattern Λ rest) (μ : ℂ) :
    returnSum (restModes rest) (F.hopMatrix Λ) (F.electric μ * F.electric μ) =
      ∑ e, (F.electric μ + μ • F.linkShift Λ rest e) *
        (F.electric μ + μ • F.linkShift Λ rest e) := by
  rw [F.returnSum_hopMatrix h]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h2 : F.raiseBy (-Pi.single e (linkSign Λ rest e)) *
      F.raiseBy (Pi.single e (linkSign Λ rest e)) = 1 := by
    rw [raiseBy_mul, neg_add_cancel, raiseBy_zero]
  rw [linkShift, ← F.raiseBy_mul_electric_mul μ e (linkSign_mul_self e)]
  calc _ = F.raiseBy (Pi.single e (linkSign Λ rest e)) * F.electric μ *
        (F.raiseBy (-Pi.single e (linkSign Λ rest e)) *
          F.raiseBy (Pi.single e (linkSign Λ rest e))) * F.electric μ *
            F.raiseBy (-Pi.single e (linkSign Λ rest e)) := by
        rw [h2, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

omit [DecidableEq E] [Fintype σ] in
/-- **The sum over the links is a sum of divergences**: `Σ_e s_e L_e = Σ_v div_v L` over the
vertices at rest. Source: arXiv:1303.5040v3, lines 1111–1114. -/
theorem sum_linkSign_smul_field (h : IsRestPattern Λ rest) :
    ∑ e, (linkSign Λ rest e : ℂ) • F.field e =
      ∑ v with (rest v).isSome, Λ.divergence F.field v := by
  simp only [Lattice.divergence, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter _), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, linkSign,
    h.one_end e]
  cases (rest (Λ.dst e)).isSome <;> simp

/-! ### The orders of the effective Hamiltonian -/

section Orders

variable {l ε μ : ℂ} {P K : Module.End ℂ M} {x : M} (h : IsRestPattern Λ rest)
  (hK : IsReducedResolvent (l • holes F.c F.cdag (restModes rest)) P K) (hl : l ≠ 0)
  (hx : x ∈ filled F.c F.cdag (restModes rest))

include h hK hl hx

/-- **First order**: `P₀ H₁ P₀ = H_E`. Source: arXiv:1303.5040v3, line 1080. -/
theorem first_apply :
    EffectiveSeries.first P (F.electric μ + ε • F.hopping Λ) x = F.electric μ x := by
  rw [← F.bilinear_hopMatrix]
  exact IsConfinedHopping.first_apply hK hl (F.isConfinedHopping h) (F.electric_mem μ) hx

/-- **Second order**: the constant `-(ε² / λ) |E|`. Source: arXiv:1303.5040v3,
lines 1080–1083. -/
theorem second_apply :
    EffectiveSeries.second P K (F.electric μ + ε • F.hopping Λ) x =
      -(ε ^ 2 / l * Fintype.card E) • x := by
  rw [← F.bilinear_hopMatrix,
    IsConfinedHopping.second_apply hK hl (F.isConfinedHopping h) (F.electric_mem μ) hx,
    F.returnSum_one h, LinearMap.smul_apply, Module.End.one_apply, smul_smul, neg_mul]

/-- **Third order**: `(ε² μ / λ²) (|E| - 2 Σ_v div_v L)`, the sum over the vertices at rest.
Source: arXiv:1303.5040v3, lines 1094–1115. -/
theorem third_apply :
    EffectiveSeries.third P K (F.electric μ + ε • F.hopping Λ) x =
      (ε ^ 2 * μ / l ^ 2) • ((Fintype.card E : ℂ) • x -
        (2 : ℂ) • (∑ v with (rest v).isSome, Λ.divergence F.field v) x) := by
  rw [← F.bilinear_hopMatrix,
    IsConfinedHopping.third_apply hK hl (F.isConfinedHopping h) (F.electric_mem μ) hx,
    F.returnSum_one h, F.returnSum_electric h, ← F.sum_linkSign_smul_field h]
  simp only [linkShift, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, mul_smul, ← Finset.smul_sum]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.one_apply, map_smul]
  match_scalars <;> field_simp; ring

/-- **Fourth order**: the renormalization of the electric energy, `-(4 ε² μ² / λ³) Σ_e L_e²`, with
a constant and a sum of divergences, and the sum over four hops. Source: arXiv:1303.5040v3,
lines 1117–1134, where the coefficient of `Σ_e L_e²` is printed as `+ε² μ² / λ³`. -/
theorem fourth_apply :
    EffectiveSeries.fourth P K (F.electric μ + ε • F.hopping Λ) x =
      -(ε ^ 2 * μ ^ 2 / l ^ 3) • ((Fintype.card E : ℂ) • x +
        (4 : ℂ) • (∑ e, F.field e * F.field e) x -
        (4 : ℂ) • (∑ v with (rest v).isSome, Λ.divergence F.field v) x) -
      (ε ^ 4 / l ^ 3) • loopSum (restModes rest) (F.hopMatrix Λ) x := by
  rw [← F.bilinear_hopMatrix,
    IsConfinedHopping.fourth_apply hK hl (F.isConfinedHopping h) (F.electric_mem μ) hx,
    F.returnSum_one h, F.returnSum_electric h, F.returnSum_electric_sq h]
  congr 1
  have h1 (e : E) : F.linkShift Λ rest e * F.linkShift Λ rest e =
      1 + (4 : ℂ) • (F.field e * F.field e) -
        (4 : ℂ) • ((linkSign Λ rest e : ℂ) • F.field e) := by
    have hs : (linkSign Λ rest e : ℂ) * linkSign Λ rest e = 1 := by
      exact_mod_cast linkSign_mul_self e
    simp only [linkShift, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    match_scalars <;> grind
  have h2 : (∑ e, (F.electric μ + μ • F.linkShift Λ rest e) *
        (F.electric μ + μ • F.linkShift Λ rest e)) =
      (Fintype.card E : ℂ) • (F.electric μ * F.electric μ) +
        μ • (F.electric μ * ∑ e, F.linkShift Λ rest e) +
        μ • ((∑ e, F.linkShift Λ rest e) * F.electric μ) +
        μ ^ 2 • ((Fintype.card E : ℂ) • 1 + (4 : ℂ) • (∑ e, F.field e * F.field e) -
          (4 : ℂ) • ∑ v with (rest v).isSome, Λ.divergence F.field v) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, Finset.sum_add_distrib,
      ← Finset.smul_sum, Finset.sum_sub_distrib, F.sum_linkSign_smul_field h, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    module
  rw [h2]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.one_apply, map_smul, map_add]
  module

end Orders

/-! ### The Gauss law -/

/-- The Gauss operator `div_v L - Σ_s ψ†_{s,v} ψ_{s,v}`. Source: arXiv:1303.5040v3,
lines 1069–1071 and 1113–1115. -/
def gauss (Λ : Lattice V E) (v : V) : Module.End ℂ M :=
  Λ.divergence F.field v - ∑ s, F.cdag (s, v) * F.c (s, v)

omit [DecidableEq E] [Fintype σ] [Fintype V] in
theorem divergence_mul_raiseBy (w : E → ℤ) (v : V) :
    Λ.divergence F.field v * F.raiseBy w =
      F.raiseBy w * (Λ.divergence F.field v + ((Λ.divergence w v : ℤ) : ℂ) • 1) := by
  have h1 (e : E) : F.field e * F.raiseBy w = F.raiseBy w * (F.field e + w e • 1) := by
    rw [← Int.cast_smul_eq_zsmul ℂ]; exact F.field_mul_shift e w
  have h2 : Λ.divergence (fun e ↦ F.field e + w e • (1 : Module.End ℂ M)) v =
      Λ.divergence F.field v + ((Λ.divergence w v : ℤ) : ℂ) • 1 := by
    rw [Int.cast_smul_eq_zsmul, ← Lattice.divergence_zsmul_right]
    exact Lattice.divergence_add _ _ _
  rw [← h2]
  simp only [Lattice.divergence, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, ite_mul,
    mul_ite, zero_mul, mul_zero, h1]

omit [DecidableEq E] [Fintype V] [Fintype E] in
/-- The number of fermions at a vertex counts the fermion created there. -/
theorem sum_number_mul_cdag (v : V) (p : σ × V) :
    (∑ s, F.cdag (s, v) * F.c (s, v)) * F.cdag p =
      F.cdag p * ((∑ s, F.cdag (s, v) * F.c (s, v)) + (if p.2 = v then 1 else 0 : ℂ) • 1) := by
  have h1 (q : σ × V) : F.cdag q * F.c q * F.cdag p =
      F.cdag p * (F.cdag q * F.c q) + if q = p then F.cdag p else 0 := by
    have h2 := F.isCAR.c_cdag q p
    have h3 := F.isCAR.cdag_cdag q p
    rw [← eq_sub_iff_add_eq] at h2
    rw [add_eq_zero_iff_eq_neg] at h3
    rw [mul_assoc, h2, mul_sub, ← mul_assoc, h3, neg_mul, sub_neg_eq_add, add_comm, mul_assoc]
    split_ifs with h
    · rw [mul_one, h]
    · rw [mul_zero]
  obtain ⟨s, x⟩ := p
  simp only [Finset.sum_mul, h1, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Prod.mk.injEq]
  congr 1
  by_cases h : x = v
  · simp [h]
  · simp [h, Ne.symm h]

omit [DecidableEq E] [Fintype V] [Fintype E] in
/-- The number of fermions at a vertex counts the fermion removed there. -/
theorem sum_number_mul_c (v : V) (p : σ × V) :
    (∑ s, F.cdag (s, v) * F.c (s, v)) * F.c p =
      F.c p * ((∑ s, F.cdag (s, v) * F.c (s, v)) - (if p.2 = v then 1 else 0 : ℂ) • 1) := by
  have h1 (q : σ × V) : F.cdag q * F.c q * F.c p =
      F.c p * (F.cdag q * F.c q) - if q = p then F.c p else 0 := by
    have h2 := F.isCAR.c_cdag p q
    have h3 := F.isCAR.c_c q p
    rw [← eq_sub_iff_add_eq'] at h2
    rw [add_eq_zero_iff_eq_neg] at h3
    rw [mul_assoc, h3, mul_neg, ← mul_assoc, h2, sub_mul, neg_sub, mul_assoc]
    rcases eq_or_ne p q with rfl | h
    · simp
    · simp [h, h.symm]
  obtain ⟨s, x⟩ := p
  simp only [Finset.sum_mul, h1, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Prod.mk.injEq]
  congr 1
  by_cases h : x = v
  · simp [h]
  · simp [h, Ne.symm h]

omit [DecidableEq E] [Fintype σ] [Fintype V] in
theorem commute_divergence {X : Module.End ℂ M} (h : ∀ e, Commute (F.field e) X) (v : V) :
    Commute (Λ.divergence F.field v) X :=
  .sub_left (.sum_left _ _ _ fun e _ ↦ by split_ifs <;> simp [h e])
    (.sum_left _ _ _ fun e _ ↦ by split_ifs <;> simp [h e])

omit [DecidableEq E] [Fintype σ] [Fintype V] [Fintype E] in
theorem commute_of_mem {X : Module.End ℂ M} (hX : X ∈ modeCommutant F.c F.cdag) (p q : σ × V) :
    Commute X (F.cdag p * F.c q) := by
  rw [modeCommutant, Subalgebra.mem_centralizer_iff] at hX
  exact .mul_right (hX _ (.inr ⟨p, rfl⟩)).symm (hX _ (.inl ⟨q, rfl⟩)).symm

omit [Fintype V] in
/-- **The hopping is gauge invariant.** Source: arXiv:1303.5040v3, lines 1069–1071. -/
theorem commute_gauss_hopping (v : V) : Commute (F.gauss Λ v) (F.hopping Λ) := by
  have key (w : E → ℤ) (p q : σ × V) (h : ((Λ.divergence w v : ℤ) : ℂ) =
      (if p.2 = v then 1 else 0) - if q.2 = v then 1 else 0) :
      Commute (F.gauss Λ v) (F.raiseBy w * (F.cdag p * F.c q)) := by
    have h1 := (F.commute_divergence (Λ := Λ) (fun e ↦ F.commute_of_mem (F.field_mem e) p q) v).eq
    have h2 : (∑ s, F.cdag (s, v) * F.c (s, v)) * F.raiseBy w =
        F.raiseBy w * ∑ s, F.cdag (s, v) * F.c (s, v) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ (F.commute_of_mem (F.shift_mem _) _ _).eq.symm
    have h3 : (∑ s, F.cdag (s, v) * F.c (s, v)) * (F.cdag p * F.c q) =
        F.cdag p * F.c q * ((∑ s, F.cdag (s, v) * F.c (s, v)) + ((Λ.divergence w v : ℤ) : ℂ) • 1)
          := by
      rw [← mul_assoc, F.sum_number_mul_cdag, mul_assoc, add_mul, F.sum_number_mul_c, h]
      simp only [mul_add, mul_sub, sub_smul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
        mul_assoc]
      abel
    rw [Commute, SemiconjBy, gauss, sub_mul, ← mul_assoc _ (F.raiseBy w),
      ← mul_assoc _ (F.raiseBy w), F.divergence_mul_raiseBy, h2, mul_assoc, mul_assoc, h3, add_mul,
      h1]
    simp only [mul_add, mul_sub, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, mul_assoc]
    abel
  have hd (e : E) : ((Λ.divergence (Pi.single e (1 : ℤ)) v : ℤ) : ℂ) =
      (if Λ.src e = v then 1 else 0) - if Λ.dst e = v then 1 else 0 := by
    simp [Lattice.divergence, Pi.single_apply, ← Finset.sum_filter]
  refine .sum_right _ _ _ fun s _ ↦ .sum_right _ _ _ fun e _ ↦ .add_right ?_ ?_
  · exact key _ _ _ (hd e)
  · refine key _ _ _ ?_
    rw [Lattice.divergence_neg, Int.cast_neg, hd, neg_sub]

omit [DecidableEq E] [Fintype E] in
/-- On the filled states one fermion sits at every vertex at rest, and none elsewhere. -/
theorem sum_number_apply {x : M} (hx : x ∈ filled F.c F.cdag (restModes rest)) (v : V) :
    (∑ s, F.cdag (s, v) * F.c (s, v)) x = (if (rest v).isSome then 1 else 0 : ℂ) • x := by
  rw [mem_filled] at hx
  have h1 (s : σ) : F.cdag (s, v) (F.c (s, v) x) = if rest v = some s then x else 0 := by
    split_ifs with hs
    · have h2 := LinearMap.congr_fun (F.isCAR.c_cdag (s, v) (s, v)) x
      rw [ite_eq_left rfl] at h2
      simpa [hx.2 (s, v) (by simpa using hs)] using h2
    · rw [hx.1 (s, v) (by simpa using hs), map_zero]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, h1]
  rcases rest v with _ | s <;> simp

omit [DecidableEq E] in
/-- On the filled states with static charges `q`, the divergence of the electric field is `q_v`
increased by the fermion resting at `v`. -/
theorem divergence_apply {x : M} (hx : x ∈ filled F.c F.cdag (restModes rest)) {v : V} {q : ℂ}
    (hq : F.gauss Λ v x = q • x) :
    Λ.divergence F.field v x = (q + if (rest v).isSome then 1 else 0) • x := by
  rw [gauss, LinearMap.sub_apply, sub_eq_iff_eq_add, F.sum_number_apply hx] at hq
  rw [hq, add_smul]

omit [DecidableEq E] [Fintype σ] [Fintype V] in
/-- On a state with definite fluxes the divergence of the electric field is that of the fluxes. -/
theorem divergence_apply_of_field {x : M} {k : E → ℤ} (hk : ∀ e, F.field e x = (k e : ℂ) • x)
    (v : V) : Λ.divergence F.field v x = ((Λ.divergence k v : ℤ) : ℂ) • x := by
  simp only [Lattice.divergence, LinearMap.sub_apply, LinearMap.sum_apply, apply_ite
    (fun X : Module.End ℂ M ↦ X x), hk, LinearMap.zero_apply, Int.cast_sub, Int.cast_sum, sub_smul,
    Finset.sum_smul, apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero, ite_smul, zero_smul]

end FluxFermions

end LoopMethodSeries

end LGT
