/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.StatesProjection
import LGTLean.Reduction.ProductVacuum.FermionNetDynamics
import LGTLean.Reduction.ProductVacuum.ParityParts
import LGTLean.Reduction.SiteNet

/-!
# The net of the even operators of fermions on infinitely many sites

Let the states of the sites `𝔼`, finite or infinite in number, have parities `p`, and let the
Jordan–Wigner string of the site `e` pass through **finitely many** sites `N e`: if the sites are
numbered, the sites with a smaller number. The strings are then operators on finitely many sites,
and the even operators of the fermions form a net of local algebras in the bounded operators on
`ℓ²(𝔼 → κ)` (`LGT.ProductVacuum.stringNet`), as on finitely many sites
(`LGTLean/Reduction/ProductVacuum/FermionNet.lean`).

*The definition.* For a finite set `S` of sites let `W_S` be the sign of the pairs of an odd state
at a site `e'` of `S` and an odd state outside `S` in the string of `e'`
(`LGT.ProductVacuum.stringExponent`). It is a sign of finitely many sites. A bounded operator `O`
belongs to the region `S` if `W_S O W_S` is an operator on the tensor factors of `S`, and `O`
commutes with the parity of the sites of `S`. The total parity is not defined, and not needed,
because `O` does not change the other sites. A hop from `x` to `y` belongs to the region of `x`, `y`
and its link, although the string between them can be long: the length of the strings does not enter
the locality in this net.

* `LGT.ProductVacuum.stringRegion_eq_fermionRegion`: on finitely many sites this is the net of
  `LGT.ProductVacuum.fermionNet`.
* `LGT.ProductVacuum.stringRegion_le_configNet`: an operator of the region `S` is one on the tensor
  factors of `S` and of the strings of its sites. So the local operators are in the C*-algebra of
  the operators on finitely many sites.
* `LGT.FluxTail.isCommutantNet_stringNet`, `LGT.FluxTail.isSiteNet_stringNet`: the regions are
  commutants, and their operators leave the other sites unchanged.
* `LGT.FluxTail.isOnSite_tailEnergy`: the formal sum `Σ_e u_e` over all sites of functions of single
  sites, unbounded in general, taken relative to one configuration of every class of configurations
  that differ on finitely many sites (`LGT.FluxTail.tailEnergy`), is on-site.

So the propagation bounds of `LGTLean/Reduction/LocalDynamics.lean` and the dynamics in infinite
volume of `LGTLean/Reduction/InfiniteVolume.lean` hold for fermions with their strings.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace ProductVacuum

variable {𝔼 κ : Type*} [DecidableEq 𝔼] (p : 𝔼 → κ → ZMod 2) (N : 𝔼 → Finset 𝔼)

/-- The site `e` is in the string of the site `e'`. -/
abbrev inString (e' e : 𝔼) : Prop := e ∈ N e'

/-- The exponent of the sign of the strings of the sites of `S`, outside `S`. -/
def stringExponent (S : Finset 𝔼) : (𝔼 → κ) → ZMod 2 :=
  pairExponent p (inString N) (S.biUnion N \ S) S

variable {p N}

omit [DecidableEq 𝔼] in
theorem parityOn_congr {S : Finset 𝔼} {x x' : 𝔼 → κ} (h : ∀ e ∈ S, x e = x' e) :
    parityOn p S x = parityOn p S x' := Finset.sum_congr rfl fun e he ↦ by rw [h e he]

/-- The exponent can be taken over every finite set that contains the strings. -/
theorem stringExponent_eq {S T : Finset 𝔼} (h : S.biUnion N ⊆ T) :
    stringExponent p N S = pairExponent p (inString N) (T \ S) S := by
  funext x
  refine Finset.sum_subset (Finset.sdiff_subset_sdiff h subset_rfl) fun e he he' ↦
    Finset.sum_eq_zero fun e' h' ↦ ite_eq_right fun h1 ↦ he' ?_
  exact Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨e', h', h1⟩, (Finset.mem_sdiff.1 he).2⟩

variable (p N) in
/-- The algebra of a region of the net of the even operators. -/
def stringRegion (S : Finset 𝔼) : Subalgebra ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  ((configNet 𝔼 κ).region S).comap
      (conjAlgEquiv ℂ (signUnit (stringExponent p N S))).toAlgHom ⊓
    Subalgebra.centralizer ℂ {signOp (parityOn p S)}

theorem mem_stringRegion {S : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} :
    O ∈ stringRegion p N S ↔
      signOp (stringExponent p N S) * O * signOp (stringExponent p N S) ∈
          (configNet 𝔼 κ).region S ∧ Commute O (signOp (parityOn p S)) := by
  rw [stringRegion, Algebra.mem_inf]
  refine and_congr Iff.rfl ?_
  rw [Subalgebra.mem_centralizer_iff]
  exact ⟨fun h ↦ (h _ rfl).symm, fun h ↦ by rintro _ rfl; exact h.eq.symm⟩

/-- An operator of the region `S` does not change the states of the sites outside `S`. -/
theorem apply_eq_zero_of_mem_stringRegion {S : Finset 𝔼}
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ stringRegion p N S) {x y : 𝔼 → κ}
    (h : ∃ e ∉ S, x e ≠ y e) : O (ketL2 y) x = 0 := by
  have h1 := (mem_configNet_region_iff.1 (mem_stringRegion.1 hO).1).1 x y h
  rw [signOp_mul_mul_apply] at h1
  exact (mul_eq_zero.1 h1).resolve_left (sign_ne_zero' _)

omit [DecidableEq 𝔼] in
/-- Conjugation with a sign that does not depend on the other sites. -/
theorem signOp_conj_mem_configNet {S : Finset 𝔼} {a : (𝔼 → κ) → ZMod 2}
    (ha : ∀ x x' : 𝔼 → κ, (∀ e ∈ S, x e = x' e) → a x = a x')
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ (configNet 𝔼 κ).region S) :
    signOp a * O * signOp a ∈ (configNet 𝔼 κ).region S := by
  rw [mem_configNet_region_iff] at hO ⊢
  refine ⟨fun x y h ↦ by rw [signOp_mul_mul_apply, hO.1 x y h, mul_zero],
    fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
  rw [signOp_mul_mul_apply, signOp_mul_mul_apply, hO.2 x y x' y' h1 h2 h3 h4, ha x x' h1,
    ha y y' h2]

omit [DecidableEq 𝔼] in
/-- Conjugation with a sign that the operator preserves. -/
theorem signOp_conj_eq {a : (𝔼 → κ) → ZMod 2} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (h : ∀ x y, O (ketL2 y) x ≠ 0 → a x = a y) : signOp a * O * signOp a = O := by
  rw [← (commute_signOp_iff.2 h).eq, mul_assoc, signOp_mul_self, mul_one]

/-- Conjugation with a sign of sites that the operator does not change. -/
theorem signOp_conj_pairExponent {S T T' : Finset 𝔼} (hT : Disjoint T S) (hT' : Disjoint T' S)
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : ∀ x y, (∃ e ∉ S, x e ≠ y e) → O (ketL2 y) x = 0) :
    signOp (pairExponent p (inString N) T T') * O * signOp (pairExponent p (inString N) T T') = O :=
  signOp_conj_eq fun x y hxy ↦ by
    have h2 : ∀ e ∉ S, x e = y e := fun e he ↦ by_contra fun hne ↦ hxy (hO x y ⟨e, he, hne⟩)
    exact pairExponent_congr (fun e he ↦ h2 e (Finset.disjoint_left.1 hT he))
      fun e he ↦ h2 e (Finset.disjoint_left.1 hT' he)

omit [DecidableEq 𝔼] in
theorem signOp_conj_add (a a' : (𝔼 → κ) → ZMod 2) (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    signOp (a + a') * O * signOp (a + a') = signOp a' * (signOp a * O * signOp a) * signOp a' := by
  rw [← signOp_mul a a']
  nth_rw 1 [signOp_mul a a', add_comm, ← signOp_mul]
  simp only [mul_assoc]

omit [DecidableEq 𝔼] in
/-- An operator that does not change the sites outside `S` and commutes with the parity of `S`
commutes with the parity of every larger set. -/
theorem commute_parityOn {S S' : Finset 𝔼} (h : S ⊆ S') {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : ∀ x y, (∃ e ∉ S, x e ≠ y e) → O (ketL2 y) x = 0) :
    Commute O (signOp (parityOn p S')) ↔ Commute O (signOp (parityOn p S)) := by
  classical
  rw [commute_signOp_iff, commute_signOp_iff]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun hxy ↦ ?_
  have h2 : parityOn p (S' \ S) x = parityOn p (S' \ S) y := parityOn_congr fun e he ↦
    by_contra fun hne ↦ hxy (hO x y ⟨e, (Finset.mem_sdiff.1 he).2, hne⟩)
  have h3 : ∀ z : 𝔼 → κ, parityOn p S' z = parityOn p (S' \ S) z + parityOn p S z := fun z ↦
    (Finset.sum_sdiff h).symm
  rw [h3, h3, h2, add_right_inj]

theorem stringRegion_mono : Monotone (stringRegion p N : Finset 𝔼 → _) := fun S S' h O hO ↦ by
  have h0 := fun x y ↦ apply_eq_zero_of_mem_stringRegion hO (x := x) (y := y)
  rw [mem_stringRegion] at hO ⊢
  refine ⟨?_, (commute_parityOn h h0).2 hO.2⟩
  obtain ⟨T, hT⟩ : ∃ T, T = S' \ S := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = S'.biUnion N \ S' := ⟨_, rfl⟩
  have hST : Disjoint S T := hT ▸ Finset.disjoint_sdiff
  have hS' : S' = S ∪ T := by rw [hT, Finset.union_sdiff_of_subset h]
  have hRS' : Disjoint R S' := hR ▸ Finset.sdiff_disjoint
  have hRT : Disjoint R T := hRS'.mono_right (hT ▸ Finset.sdiff_subset)
  have hc : (S'.biUnion N ∪ S') \ S = R ∪ T := by
    ext e
    have := @h e
    simp only [hR, hT, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h1 : stringExponent p N S' = stringExponent p N S + pairExponent p (inString N) R T +
      pairExponent p (inString N) T S := by
    funext x
    rw [stringExponent_eq (S := S) ((Finset.biUnion_subset_biUnion_of_subset_left N h).trans
      (Finset.subset_union_left (s₂ := S'))), hc, Pi.add_apply, Pi.add_apply,
      pairExponent_union_left p _ hRT S x, stringExponent, ← hR]
    nth_rw 1 [hS']
    rw [pairExponent_union_right p _ _ hST x]
    linear_combination -(CharTwo.add_self_eq_zero (pairExponent p (inString N) T S x))
  rw [h1, signOp_conj_add, signOp_conj_add]
  refine signOp_conj_mem_configNet (fun x x' hx ↦ pairExponent_congr
    (fun e he ↦ hx e (hS' ▸ Finset.mem_union_right _ he)) fun e he ↦ hx e (h he)) ?_
  rw [signOp_conj_pairExponent (hRS'.mono_right h) hST.symm (mem_configNet_region_iff.1 hO.1).1]
  exact (configNet 𝔼 κ).mono h hO.1

/-- **The even operators of disjoint sets commute.** Of two different sites with odd states exactly
one is in the string of the other. -/
theorem commute_of_mem_stringRegion (hN : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p (inString N))
    {S S' : Finset 𝔼} (h : Disjoint S S') {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ stringRegion p N S) (hO' : O' ∈ stringRegion p N S') : Commute O O' := by
  have h0 := fun x y ↦ apply_eq_zero_of_mem_stringRegion hO (x := x) (y := y)
  have h0' := fun x y ↦ apply_eq_zero_of_mem_stringRegion hO' (x := x) (y := y)
  rw [mem_stringRegion] at hO hO'
  set r := inString N with hr
  obtain ⟨R, hR⟩ : ∃ R, R = (S.biUnion N ∪ S'.biUnion N) \ (S ∪ S') := ⟨_, rfl⟩
  have hRu : Disjoint R (S ∪ S') := hR ▸ Finset.sdiff_disjoint
  have hRS : Disjoint R S := hRu.mono_right Finset.subset_union_left
  have hRS' : Disjoint R S' := hRu.mono_right Finset.subset_union_right
  have hdisj := fun e (he : e ∈ S) (he' : e ∈ S') ↦ Finset.disjoint_left.1 h he he'
  have hc : (S.biUnion N ∪ S'.biUnion N ∪ (S ∪ S')) \ S = R ∪ S' := by
    ext e
    have := hdisj e
    simp only [hR, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hc' : (S.biUnion N ∪ S'.biUnion N ∪ (S ∪ S')) \ S' = R ∪ S := by
    ext e
    have := hdisj e
    simp only [hR, Finset.mem_union, Finset.mem_sdiff]
    tauto
  -- one sign for both operators
  set a := stringExponent p N S + pairExponent p r R S' with ha
  have ha' : a = (stringExponent p N S' + pairExponent p r R S) +
      fun x ↦ parityOn p S' x * parityOn p S x := by
    funext x
    have h1 := pairExponent_add_pairExponent hN h x
    rw [ha, stringExponent_eq (S := S) (Finset.subset_union_left.trans Finset.subset_union_left),
      stringExponent_eq (S := S') (Finset.subset_union_right.trans Finset.subset_union_left), hc,
      hc', Pi.add_apply, Pi.add_apply, Pi.add_apply, pairExponent_union_left p _ hRS' S x,
      pairExponent_union_left p _ hRS S' x, parityOn, parityOn, ← h1]
    linear_combination -(CharTwo.add_self_eq_zero (pairExponent p r S S' x))
  have h1 : signOp a * O * signOp a ∈ (configNet 𝔼 κ).region S := by
    rw [ha, signOp_conj_add, signOp_conj_pairExponent hRS h.symm
      (mem_configNet_region_iff.1 hO.1).1]
    exact hO.1
  have h2 : signOp a * O' * signOp a ∈ (configNet 𝔼 κ).region S' := by
    have h3 := (mem_configNet_region_iff.1 hO'.1).1
    rw [ha', signOp_conj_add, signOp_conj_add, signOp_conj_pairExponent hRS' h h3, signOp_conj_eq]
    · exact hO'.1
    · intro x y hxy
      have h4 : O' (ketL2 y) x ≠ 0 := fun h4 ↦ hxy (by rw [signOp_mul_mul_apply, h4, mul_zero])
      change parityOn p S' x * parityOn p S x = parityOn p S' y * parityOn p S y
      rw [commute_signOp_iff.1 hO'.2 x y h4, parityOn_congr (S := S) fun e he ↦ by_contra fun hne ↦
        h4 (h0' x y ⟨e, hdisj e he, hne⟩)]
  have h3 := (configNet 𝔼 κ).commute_of_disjoint h h1 h2
  refine (conjAlgEquiv ℂ (signUnit a)).injective ?_
  rw [map_mul, map_mul]
  exact h3.eq

/-- **The net of the even operators of fermions** on finitely or infinitely many sites, with
strings through finitely many sites. -/
def stringNet (hN : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p (inString N)) :
    LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) where
  region := stringRegion p N
  mono := stringRegion_mono
  commute_of_disjoint _ _ h _ hO _ hO' := commute_of_mem_stringRegion hN h hO hO'

/-- **On finitely many sites the net is that of `LGT.ProductVacuum.fermionNet`.** -/
theorem stringRegion_eq_fermionRegion [Fintype 𝔼] (S : Finset 𝔼) :
    stringRegion p N S = fermionRegion p (inString N) S := by
  have h1 : stringExponent p N S = cutExponent p (inString N) S := by
    rw [stringExponent_eq (Finset.subset_univ _), cutExponent, Finset.compl_eq_univ_sdiff]
  ext O
  rw [mem_stringRegion, mem_fermionRegion, h1]
  refine and_congr_right fun h ↦ ?_
  have h2 : ∀ x y : 𝔼 → κ, (∃ e ∉ S, x e ≠ y e) → O (ketL2 y) x = 0 := fun x y hxy ↦ by
    have h3 := (mem_configNet_region_iff.1 h).1 x y hxy
    rw [signOp_mul_mul_apply] at h3
    exact (mul_eq_zero.1 h3).resolve_left (sign_ne_zero' _)
  exact (commute_parityOn (Finset.subset_univ S) h2).symm

/-- **An even operator of `S` is an operator on the tensor factors of `S` and of the strings.** -/
theorem stringRegion_le_configNet (S : Finset 𝔼) :
    stringRegion p N S ≤ (configNet 𝔼 κ).region (S.biUnion N ∪ S) := fun O hO ↦ by
  have h1 := signOp_conj_mem_configNet (a := stringExponent p N S) (S := S.biUnion N ∪ S)
    (fun x x' h ↦ pairExponent_congr
      (fun e he ↦ h e (Finset.mem_union_left _ (Finset.sdiff_subset he)))
      fun e he ↦ h e (Finset.mem_union_right _ he))
    ((configNet 𝔼 κ).mono Finset.subset_union_right (mem_stringRegion.1 hO).1)
  rwa [← signOp_conj_add, show stringExponent p N S + stringExponent p N S = 0 from
    funext fun x ↦ CharTwo.add_self_eq_zero _, signOp_zero, one_mul, mul_one] at h1

/-- **The regions are closed under the adjoint.** -/
theorem star_mem_stringRegion {S : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ stringRegion p N S) : star O ∈ stringRegion p N S := by
  have h1 : ∀ a : (𝔼 → κ) → ZMod 2, star (signOp a) = signOp a := fun a ↦
    (isSelfAdjoint_mulOp _ _ _).star_eq
  rw [mem_stringRegion] at hO ⊢
  refine ⟨?_, ?_⟩
  · have h2 := star_mem_configNet_region hO.1
    rwa [star_mul, star_mul, h1, ← mul_assoc] at h2
  · have h2 := hO.2.star_star
    rwa [h1] at h2

theorem mulOp_mem_stringRegion {S : Finset 𝔼} {g : (𝔼 → κ) → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C)
    (h : ∀ x x' : 𝔼 → κ, (∀ e ∈ S, x e = x' e) → g x = g x') :
    mulOp g C hg ∈ stringRegion p N S := by
  have h1 (x y : 𝔼 → κ) (hxy : mulOp g C hg (ketL2 y) x ≠ 0) : x = y := by
    classical
    rw [mulOp_apply, ketL2_apply] at hxy
    exact by_contra fun hne ↦ hxy (by rw [ite_eq_right hne, mul_zero])
  rw [mem_stringRegion]
  refine ⟨?_, commute_signOp_iff.2 fun x y hxy ↦ by rw [h1 x y hxy]⟩
  rw [signOp_conj_eq fun x y hxy ↦ by rw [h1 x y hxy]]
  exact mulOp_mem_configNet hg h

end ProductVacuum

namespace FluxTail

open ProductVacuum

variable {𝔼 κ : Type*} [DecidableEq 𝔼] {p : 𝔼 → κ → ZMod 2} {N : 𝔼 → Finset 𝔼}

theorem isSiteNet_stringNet (hN : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p (inString N)) :
    IsSiteNet (stringNet hN) where
  apply_eq_zero hO := apply_eq_zero_of_mem_stringRegion hO
  mulOp_mem e _ _ hg h := mulOp_mem_stringRegion hg fun x x' hx ↦
    h x x' (hx e (Finset.mem_singleton_self e))

/-- **The regions of the net are commutants**, closed under the adjoint. -/
theorem isCommutantNet_stringNet (hN : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p (inString N)) :
    (stringNet hN).IsCommutantNet where
  star_mem _ _ := star_mem_stringRegion
  mem_of_commute S A hA := by
    set σ := signOp (stringExponent p N S) with hσ
    have hσσ : σ * σ = 1 := signOp_mul_self _
    refine mem_stringRegion.2 ⟨?_, ?_⟩
    · refine (Subalgebra.mem_centralizer_iff ℂ).2 fun T hT ↦ ?_
      have h1 : Commute (σ * T * σ) A := hA _ fun B hB ↦ by
        have h2 : T * (σ * B * σ) = σ * B * σ * T :=
          (Subalgebra.mem_centralizer_iff ℂ).1 (mem_stringRegion.1 hB).1 T hT
        calc σ * T * σ * B = σ * (T * (σ * B * σ)) * σ := by
              simp only [mul_assoc, hσσ, mul_one]
          _ = σ * (σ * B * σ * T) * σ := by rw [h2]
          _ = B * (σ * T * σ) := by
              simp only [← mul_assoc, hσσ, one_mul]
      calc T * (σ * A * σ) = σ * (σ * T * σ * A) * σ := by
            simp only [← mul_assoc, hσσ, one_mul]
        _ = σ * (A * (σ * T * σ)) * σ := by rw [h1.eq]
        _ = σ * A * σ * T := by simp only [mul_assoc, hσσ, mul_one]
    · exact (hA _ fun B hB ↦ (mem_stringRegion.1 hB).2.symm).symm

/-! ### The energies of infinitely many sites -/

/-- Two configurations that differ on finitely many sites. -/
def tailSetoid (𝔼 κ : Type*) : Setoid (𝔼 → κ) where
  r x y := {e | x e ≠ y e}.Finite
  iseqv :=
    { refl := fun x ↦ by simp
      symm := fun h ↦ by simpa only [ne_comm] using h
      trans := fun h h' ↦ (h.union h').subset fun e he ↦ by
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
        exact he (hcon.1.trans hcon.2) }

/-- The chosen configuration of the class of `x`. -/
def tailReference (x : 𝔼 → κ) : 𝔼 → κ := (Quotient.mk (tailSetoid 𝔼 κ) x).out

omit [DecidableEq 𝔼] in
theorem finite_tailReference (x : 𝔼 → κ) : {e | x e ≠ tailReference x e}.Finite :=
  (tailSetoid 𝔼 κ).symm (Quotient.exact (s := tailSetoid 𝔼 κ) (Quotient.out_eq _))

/-- **The formal sum `Σ_e u_e(x_e)` over infinitely many sites**, relative to the chosen
configuration of the class of `x`. Only its differences between configurations that differ on
finitely many sites have a meaning (`LGT.FluxTail.tailEnergy_sub`). -/
def tailEnergy {𝔼 κ : Type*} (u : 𝔼 → κ → ℝ) (x : 𝔼 → κ) : ℝ :=
  ∑ e ∈ (finite_tailReference x).toFinset, (u e (x e) - u e (tailReference x e))

omit [DecidableEq 𝔼] in
theorem tailEnergy_eq_sum (u : 𝔼 → κ → ℝ) {x : 𝔼 → κ} {T : Finset 𝔼}
    (hT : ∀ e ∉ T, x e = tailReference x e) :
    tailEnergy u x = ∑ e ∈ T, (u e (x e) - u e (tailReference x e)) :=
  Finset.sum_subset (fun e he ↦ by_contra fun h ↦ (Set.Finite.mem_toFinset _).1 he (hT e h))
    fun e _ he ↦ by
      have h1 : x e = tailReference x e := by simpa using he
      rw [← h1, sub_self]

omit [DecidableEq 𝔼] in
/-- **The difference of the energies** of two configurations that agree outside `Y`. -/
theorem tailEnergy_sub (u : 𝔼 → κ → ℝ) {x y : 𝔼 → κ} {Y : Finset 𝔼} (h : ∀ e ∉ Y, x e = y e) :
    tailEnergy u x - tailEnergy u y = ∑ e ∈ Y, (u e (x e) - u e (y e)) := by
  classical
  have h1 : tailReference x = tailReference y := by
    have h2 : (tailSetoid 𝔼 κ) x y := Y.finite_toSet.subset fun e he ↦
      by_contra fun h' ↦ he (h e h')
    rw [tailReference, tailReference, Quotient.sound (s := tailSetoid 𝔼 κ) h2]
  set T := (finite_tailReference y).toFinset ∪ Y with hT
  have h2 : ∀ e ∉ T, y e = tailReference y e := fun e he ↦ by
    rw [hT, Finset.mem_union, not_or] at he
    simpa using he.1
  have h3 : ∀ e ∉ T, x e = tailReference x e := fun e he ↦ by
    rw [h1, ← h2 e he]
    exact h e fun h' ↦ he (Finset.mem_union_right _ h')
  rw [tailEnergy_eq_sum u h3, tailEnergy_eq_sum u h2, ← Finset.sum_sub_distrib]
  rw [Finset.sum_subset (Finset.subset_union_right : Y ⊆ T) fun e _ he ↦ by rw [h e he, sub_self]]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [h1]; ring

/-- The bounded functions of the energies of the sites of `Y` are operators on `Y`. -/
theorem mulOp_sum_mem_stringRegion (u : 𝔼 → κ → ℝ) (Y : Finset 𝔼) (θ : ℝ → ℝ)
    (hθ : ∀ a, |θ a| ≤ 1) :
    mulOp (fun x : 𝔼 → κ ↦ θ (∑ e ∈ Y, u e (x e))) 1 (fun _ ↦ hθ _) ∈ stringRegion p N Y :=
  mulOp_mem_stringRegion _ fun x x' h ↦
    congrArg θ (Finset.sum_congr rfl fun e he ↦ by rw [h e he])

/-- The functions of the energies of the other sites commute with the operators on `Y`. -/
theorem commute_mulOp_tailEnergy_sub (u : 𝔼 → κ → ℝ) (Y : Finset 𝔼) (θ : ℝ → ℝ)
    (hθ : ∀ a, |θ a| ≤ 1) {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hA : A ∈ stringRegion p N Y) :
    Commute (mulOp (fun x : 𝔼 → κ ↦ θ (tailEnergy u x - ∑ e ∈ Y, u e (x e))) 1 fun _ ↦ hθ _)
      A := by
  refine ext_ketL2_apply fun x y ↦ ?_
  classical
  have h1 : (A * mulOp (fun k ↦ θ (tailEnergy u k - ∑ e ∈ Y, u e (k e))) 1 fun _ ↦ hθ _)
      (ketL2 y) x = θ (tailEnergy u y - ∑ e ∈ Y, u e (y e)) * A (ketL2 y) x := by
    have h2 : mulOp (fun k ↦ θ (tailEnergy u k - ∑ e ∈ Y, u e (k e))) 1 (fun _ ↦ hθ _)
        (ketL2 y) = (θ (tailEnergy u y - ∑ e ∈ Y, u e (y e)) : ℂ) • ketL2 y := by
      refine lp.ext (funext fun z ↦ ?_)
      rw [mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
      split_ifs with hz
      · rw [hz]
      · rw [mul_zero, mul_zero]
    change A (mulOp _ _ _ (ketL2 y)) x = _
    rw [h2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [h1]
  change mulOp (fun k ↦ θ (tailEnergy u k - ∑ e ∈ Y, u e (k e))) 1 (fun _ ↦ hθ _)
    (A (ketL2 y)) x = _
  rw [mulOp_apply]
  by_cases h3 : ∃ e ∉ Y, x e ≠ y e
  · rw [apply_eq_zero_of_mem_stringRegion hA h3, mul_zero, mul_zero]
  · push Not at h3
    have h4 := tailEnergy_sub u h3
    rw [Finset.sum_sub_distrib] at h4
    rw [show tailEnergy u x - ∑ e ∈ Y, u e (x e) = tailEnergy u y - ∑ e ∈ Y, u e (y e) by
      linarith]

/-- **The energies of the sites are on-site** for the net of the even operators, bounded or not. -/
theorem isOnSite_tailEnergy (hN : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p (inString N))
    (u : 𝔼 → κ → ℝ) : IsOnSite (stringNet hN) (tailEnergy u) :=
  .of_add fun Y ↦ ⟨fun k ↦ ∑ e ∈ Y, u e (k e), fun k ↦ tailEnergy u k - ∑ e ∈ Y, u e (k e),
    fun _ ↦ (add_sub_cancel _ _).symm, mulOp_sum_mem_stringRegion u Y,
      fun θ hθ _ hA ↦ commute_mulOp_tailEnergy_sub u Y θ hθ hA⟩

end FluxTail

end LGT

end
