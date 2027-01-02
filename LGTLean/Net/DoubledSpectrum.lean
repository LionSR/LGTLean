/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.MinMaxValue

/-!
# The min–max sequence of two identical copies

Suppose a space of trial vectors splits as an orthogonal direct sum of
two copies of another space, both for the norm and for the Hamiltonian
form. Then the min–max sequence of the first space consists of two copies
of every entry of the second, counting from index zero.

The proof works at the level of Rayleigh bounds, including an attained
endpoint. Neither boundedness of the operator nor completeness of the
space is required. The main step is elementary inertia theory. If a
Hermitian form on two copies has a nonpositive subspace of dimension
`2k+1` then the original form has one of dimension `k+1`.
-/

open Module

noncomputable section

namespace ManyBody

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

private theorem subspace_of_finrank_le {W : Submodule ℂ M} {n : ℕ} (hn : n ≤ finrank ℂ W) :
    ∃ U : Submodule ℂ M, U ≤ W ∧ finrank ℂ U = n := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hn
  let L := Submodule.span ℂ (Set.range v)
  refine ⟨L.map W.subtype, Submodule.map_subtype_le _ _, ?_⟩
  rw [← (Submodule.equivMapOfInjective W.subtype W.injective_subtype L).finrank_eq]
  simpa using finrank_span_eq_card hv

private theorem dim_prod (U V : Submodule ℂ M) [Module.Finite ℂ U] [Module.Finite ℂ V] :
    finrank ℂ (U.prod V) = finrank ℂ U + finrank ℂ V := by
  rw [(Submodule.prodEquiv U V).finrank_eq, finrank_prod]

variable {B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ}

private theorem nonpos_sup_line (hB : ∀ x y, star (B x y) = B y x)
    {U : Submodule ℂ M} {x : M} (hU : ∀ y ∈ U, (B y y).re ≤ 0)
    (hx : (B x x).re ≤ 0) (ho : ∀ y ∈ U, B x y = 0) :
    ∀ z ∈ U ⊔ ℂ ∙ x, (B z z).re ≤ 0 := by
  intro z hz
  obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
  have hyx : B y x = 0 := by rw [← hB, ho y hy, star_zero]
  simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, hyx, ho y hy, mul_zero, zero_add, add_zero]
  rw [← mul_assoc, mul_comm c, ← Complex.normSq_eq_conj_mul_self, Complex.add_re,
    Complex.re_ofReal_mul]
  exact add_nonpos (hU y hy) (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hx)

private theorem projected_dimension (W : Submodule ℂ (M × M)) [Module.Finite ℂ W] :
    finrank ℂ W ≤ finrank ℂ (W.map (LinearMap.fst ℂ M M)) +
      finrank ℂ (W.map (LinearMap.snd ℂ M M)) := by
  have : Module.Finite ℂ ↥((W.map (LinearMap.fst ℂ M M)).prod
      (W.map (LinearMap.snd ℂ M M))) := Module.Finite.of_injective
        (Submodule.prodEquiv _ _).toLinearMap (Submodule.prodEquiv _ _).injective
  rw [← dim_prod]
  exact Submodule.finrank_mono fun x hx ↦ ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩

/-- A nonpositive trial space on two copies yields one of at least
half its dimension, rounded up, on one copy. -/
theorem exists_nonpos_of_double (hB : ∀ x y, star (B x y) = B y x)
    {S : Submodule ℂ M} {W : Submodule ℂ (M × M)} {k : ℕ}
    (hW : W ≤ S.prod S) (hk : 2 * k < finrank ℂ W)
    (hb : ∀ z ∈ W, (B z.1 z.1).re + (B z.2 z.2).re ≤ 0) :
    ∃ U : Submodule ℂ M, U ≤ S ∧ finrank ℂ U = k + 1 ∧ ∀ x ∈ U, (B x x).re ≤ 0 := by
  induction k using Nat.strong_induction_on generalizing S W with
  | ind k ih =>
    have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
    by_cases hn : ∀ x ∈ S, 0 ≤ (B x x).re
    · have hdim := projected_dimension W
      by_cases h : k + 1 ≤ finrank ℂ (W.map (LinearMap.fst ℂ M M))
      · obtain ⟨U, hU, hdim⟩ := subspace_of_finrank_le h
        refine ⟨U, hU.trans ?_, hdim, fun y hy ↦ ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          exact (hW hx).1
        obtain ⟨x, hx, rfl⟩ := hU hy
        exact (le_add_of_nonneg_right (hn _ (hW hx).2)).trans (hb x hx)
      · have ht : k + 1 ≤ finrank ℂ (W.map (LinearMap.snd ℂ M M)) := by omega
        obtain ⟨U, hU, hdim⟩ := subspace_of_finrank_le ht
        refine ⟨U, hU.trans ?_, hdim, fun y hy ↦ ?_⟩
        · rintro _ ⟨x, hx, rfl⟩
          exact (hW hx).2
        obtain ⟨x, hx, rfl⟩ := hU hy
        exact (le_add_of_nonneg_left (hn _ (hW hx).1)).trans (hb x hx)
    push Not at hn
    obtain ⟨x, hx, hn⟩ := hn
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hn
    let K := S ⊓ LinearMap.ker (B x)
    have hu : ∃ U : Submodule ℂ M, U ≤ K ∧ finrank ℂ U = k ∧ Module.Finite ℂ U ∧
        ∀ v ∈ U, (B v v).re ≤ 0 := by
      cases k with
      | zero => exact ⟨⊥, bot_le, by simp, inferInstance, by simp⟩
      | succ k =>
        let f := ((B x).prodMap (B x)).domRestrict W
        let W' := (LinearMap.ker f).map W.subtype
        have hr : finrank ℂ (LinearMap.range f) ≤ 2 := by
          simpa only [finrank_prod, finrank_self, one_add_one_eq_two] using
            (LinearMap.range f).finrank_le
        have hd : 2 * k < finrank ℂ W' := by
          unfold W'
          rw [← (Submodule.equivMapOfInjective W.subtype
            W.injective_subtype (LinearMap.ker f)).finrank_eq]
          have := LinearMap.finrank_range_add_finrank_ker f
          omega
        suffices h : W' ≤ K.prod K ∧
            ∀ z ∈ W', (B z.1 z.1).re + (B z.2 z.2).re ≤ 0 by
          obtain ⟨U, hU, hu, hb'⟩ := ih k (Nat.lt_succ_self k) h.1 hd h.2
          exact ⟨U, hU, hu, Module.finite_of_finrank_pos (by omega), hb'⟩
        constructor
        · rintro _ ⟨y, hy, rfl⟩
          change (B x y.val.1, B x y.val.2) = (0, 0) at hy
          exact ⟨⟨(hW y.property).1, congrArg Prod.fst hy⟩,
            (hW y.property).2, congrArg Prod.snd hy⟩
        · rintro _ ⟨y, _, rfl⟩
          exact hb _ y.property
    obtain ⟨U, hU, hu, hfin, hb'⟩ := hu
    have ho : ∀ y ∈ U, B x y = 0 := fun _ hy ↦ (hU hy).2
    have hdis : Disjoint U (ℂ ∙ x) :=
      Submodule.disjoint_span_singleton.mpr fun h ↦ by
        have he := ho x h
        simp [he] at hn
    refine ⟨U ⊔ ℂ ∙ x, sup_le (hU.trans inf_le_left)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hx), ?_, nonpos_sup_line hB hb' hn.le ho⟩
    have := Submodule.finrank_sup_add_finrank_inf_eq U (ℂ ∙ x)
    rw [hdis.eq_bot, finrank_bot, add_zero, hu, finrank_span_singleton hx0] at this
    exact this

private theorem dim_map_of_leftInverse {N : Type*} [AddCommGroup N] [Module ℂ N]
    (W : Submodule ℂ M) (f : M →ₗ[ℂ] N) (g : N →ₗ[ℂ] M)
    (h : ∀ x ∈ W, g (f x) = x) : finrank ℂ (W.map f) = finrank ℂ W := by
  rw [← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj ?_
  intro x y he
  exact Subtype.ext ((h x x.property).symm.trans ((congrArg g he).trans (h y y.property)))

variable {κ : Type*} {b : Basis κ ℂ M} {T : Module.End ℂ M} {L S : Submodule ℂ M}

/-- A decomposition into two identical orthogonal sectors repeats each
variational level twice, including multiplicity. The hypotheses on `f`
and `g` concern only the specified subspaces. No completeness or spectral
assumption is needed. -/
theorem minMaxBoundsOn_double (hT : IsAdjoint b T T)
    (f : M →ₗ[ℂ] M × M) (g : M × M →ₗ[ℂ] M)
    (hf : ∀ z ∈ L, f z ∈ S.prod S ∧ g (f z) = z)
    (hg : ∀ w ∈ S.prod S, g w ∈ L ∧ f (g w) = w)
    (hn : ∀ w ∈ S.prod S, basisInner b (g w) (g w) =
        basisInner b w.1 w.1 + basisInner b w.2 w.2)
    (he : ∀ w ∈ S.prod S, basisInner b (g w) (T (g w)) =
        basisInner b w.1 (T w.1) + basisInner b w.2 (T w.2))
    (k : ℕ) : minMaxBoundsOn b T L k = minMaxBoundsOn b T S (k / 2) := by
  ext a
  let Q : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ := (basisInner b).compl₂ T - (a : ℂ) • basisInner b
  have hQ (x y : M) : Q x y = basisInner b x (T y) - (a : ℂ) * basisInner b x y := rfl
  have hs (x y : M) : star (Q x y) = Q y x := by
    rw [hQ, hQ, star_sub, star_mul', star_basisInner, star_basisInner, hT, Complex.star_def,
      Complex.conj_ofReal]
  have hq (x : M) : (Q x x).re ≤ 0 ↔
      (basisInner b x (T x)).re ≤ a * (basisInner b x x).re := by
    rw [hQ, Complex.sub_re, Complex.re_ofReal_mul, sub_nonpos]
  have hsum (w : M × M) (hw : w ∈ S.prod S) :
      (Q (g w) (g w)).re = (Q w.1 w.1).re + (Q w.2 w.2).re := by
    rw [hQ, hn w hw, he w hw, hQ, hQ, ← Complex.add_re]
    congr 1
    ring
  constructor
  · rintro ⟨W, hW, hdim, hr⟩
    have hw : W.map f ≤ S.prod S := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hf x (hW hx)).1
    have ht : 2 * (k / 2) < finrank ℂ (W.map f) := by
      rw [dim_map_of_leftInverse W f g (fun x hx ↦ (hf x (hW hx)).2), hdim]
      omega
    have hp : ∀ w ∈ W.map f, (Q w.1 w.1).re + (Q w.2 w.2).re ≤ 0 := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hy, hgf⟩ := hf x (hW hx)
      rw [← hsum _ hy, hgf, hq]
      exact hr x hx
    obtain ⟨U, hU, hdim', hu⟩ := exists_nonpos_of_double hs hw ht hp
    exact ⟨U, hU, hdim', fun x hx ↦ (hq _).mp (hu x hx)⟩
  · rintro ⟨U, hU, hdim, hr⟩
    have : Module.Finite ℂ U := Module.finite_of_finrank_pos (by omega)
    have hu : U.prod U ≤ S.prod S := fun _ h ↦ ⟨hU h.1, hU h.2⟩
    have hd : k + 1 ≤ finrank ℂ ((U.prod U).map g) := by
      rw [dim_map_of_leftInverse _ g f (fun w hw ↦ (hg w (hu hw)).2), dim_prod, hdim]
      omega
    obtain ⟨W, hW, hdim'⟩ := subspace_of_finrank_le hd
    refine ⟨W, hW.trans ?_, hdim', fun x hx ↦ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (hg w (hu hw)).1
    obtain ⟨w, hw, rfl⟩ := hW hx
    rw [← hq, hsum w (hu hw)]
    exact add_nonpos ((hq _).mpr (hr _ hw.1)) ((hq _).mpr (hr _ hw.2))

end ManyBody
