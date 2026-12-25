/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.SublatticeScars
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exponentially many anomalous zero modes of the `U(1)` quantum link model

Biswas, Banerjee and Sen, arXiv:2202.03451v3, call an eigenvector of both `O_kin`, with the
eigenvalue `0`, and `O_pot` an anomalous zero mode, and conjecture that the `U(1)` quantum link
model has exponentially many of them for `Lx ≫ 1` and `Ly = 4` (lines 1534–1537). This file proves
that on every `Lx × Ly` torus with even dimensions and `Ly ≥ 4` there are at least `2^{Lx/2}`
linearly independent ones for each of the two sublattices
(`LGT.QuantumLink.two_pow_le_finrank_sublatticeScars`,
`LGT.QuantumLink.two_pow_le_finrank_anomalousZeroModes`).

The states are products of short singlets, as in Sau, Stornati, Banerjee and Sen,
arXiv:2311.06773v1, lines 485–524: divide the lattice in `Lx / 2` vertical strips of width two. The
`Ly` active plaquettes of a strip form a ring, neighbours sharing a corner, which has two
coverings by singlets of neighbours; choose one of them in each strip. That source counts these
coverings and reports the rank of the span for small lattices; the lower bound on the rank is the
statement proved here. The states are linearly independent because for each of them there is a
configuration on which only that state does not vanish.

## Main definitions

* `LGT.QuantumLink.strip` — the left column of the strip of a column.
* `LGT.QuantumLink.partner` — the other plaquette of the singlet.
* `LGT.QuantumLink.stripState` — the product of singlets.
* `LGT.QuantumLink.anomalousZeroModes`.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace QuantumLink

variable {M N : ℕ}

/-! ### Strips of width two -/

variable (M) in
/-- **The strips**, labelled by the even columns. -/
abbrev Strip : Type :=
  {x : ZMod M // (ZMod.cast x : ZMod 2) = 0}

section Strips

variable [hM : Fact (2 ∣ M)] [hN : Fact (2 ∣ N)]

/-- The parity of the next residue. -/
theorem cast_add_one (x : ZMod M) : (ZMod.cast (x + 1) : ZMod 2) = ZMod.cast x + 1 := by
  rw [ZMod.cast_add hM.out, ZMod.cast_one hM.out]

/-- The parity of the previous residue. -/
theorem cast_sub_one (x : ZMod M) : (ZMod.cast (x - 1) : ZMod 2) = ZMod.cast x + 1 := by
  have h := cast_add_one (x - 1)
  rw [sub_add_cancel] at h
  rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem ne_zero_iff {a : ZMod 2} : a ≠ 0 ↔ a + 1 = 0 := by
  revert a
  decide

/-- The left column of the strip that contains a column. -/
def strip (x : ZMod M) : Strip M :=
  if h : (ZMod.cast x : ZMod 2) = 0 then ⟨x, h⟩
    else ⟨x - 1, by rw [cast_sub_one]; exact ne_zero_iff.mp h⟩

omit hM in
/-- The other column of the strip that contains a column. -/
def other (x : ZMod M) : ZMod M :=
  if (ZMod.cast x : ZMod 2) = 0 then x + 1 else x - 1

theorem cast_other (x : ZMod M) : (ZMod.cast (other x) : ZMod 2) = ZMod.cast x + 1 := by
  rw [other]
  split_ifs
  · exact cast_add_one x
  · exact cast_sub_one x

theorem other_other (x : ZMod M) : other (other x) = x := by
  have h := cast_other x
  by_cases h0 : (ZMod.cast x : ZMod 2) = 0
  · rw [h0, zero_add] at h
    rw [other, ite_eq_right (by rw [h]; decide), other, ite_eq_left h0, add_sub_cancel_right]
  · rw [ne_zero_iff.mp h0] at h
    rw [other, ite_eq_left h, other, ite_eq_right h0, sub_add_cancel]

theorem strip_other (x : ZMod M) : strip (other x) = strip x := by
  have h := cast_other x
  by_cases h0 : (ZMod.cast x : ZMod 2) = 0
  · rw [h0, zero_add] at h
    rw [strip, dite_eq_right (by rw [h]; decide), strip, dite_eq_left h0]
    simp [other, h0]
  · rw [ne_zero_iff.mp h0] at h
    rw [strip, dite_eq_left h, strip, dite_eq_right h0]
    simp [other, h0]

variable {c : ZMod 2}

/-- **The singlets of a covering.** In the strip `j` the plaquettes in the rows `y` and `y + 1` are
joined for `y` of the parity `e j`; this is the lower one of the two. -/
def IsLower (e : Strip M → ZMod 2) (a : Active M N c) : Prop :=
  (ZMod.cast a.val.2 : ZMod 2) = e (strip a.val.1)

instance (e : Strip M → ZMod 2) (a : Active M N c) : Decidable (IsLower e a) :=
  inferInstanceAs (Decidable (_ = _))

/-- **The other plaquette of the singlet** that contains the plaquette `a`. -/
def partner (e : Strip M → ZMod 2) (a : Active M N c) : Active M N c :=
  ⟨(other a.val.1, if IsLower e a then a.val.2 + 1 else a.val.2 - 1), by
    have h : color a.val = c := a.property
    have h1 : (ZMod.cast (if IsLower e a then a.val.2 + 1 else a.val.2 - 1) : ZMod 2) =
        ZMod.cast a.val.2 + 1 := by
      split_ifs
      · exact cast_add_one _
      · exact cast_sub_one _
    refine Eq.trans ?_ h
    rw [color, cast_other, h1, color]
    linear_combination CharTwo.add_self_eq_zero (1 : ZMod 2)⟩

theorem partner_val_of_isLower {e : Strip M → ZMod 2} {a : Active M N c} (h : IsLower e a) :
    (partner e a).val = (other a.val.1, a.val.2 + 1) :=
  congrArg (Prod.mk _) (ite_eq_left h)

theorem partner_val_of_not_isLower {e : Strip M → ZMod 2} {a : Active M N c}
    (h : ¬IsLower e a) : (partner e a).val = (other a.val.1, a.val.2 - 1) :=
  congrArg (Prod.mk _) (ite_eq_right h)

theorem isLower_partner (e : Strip M → ZMod 2) (a : Active M N c) :
    IsLower e (partner e a) ↔ ¬IsLower e a := by
  by_cases h : IsLower e a
  · have h1 : ¬IsLower e (partner e a) := by
      rw [IsLower, partner_val_of_isLower h]
      dsimp only
      rw [strip_other, cast_add_one, show (ZMod.cast a.val.2 : ZMod 2) = _ from h]
      simp
    exact iff_of_false h1 (not_not.mpr h)
  · refine iff_of_true ?_ h
    rw [IsLower, partner_val_of_not_isLower h]
    dsimp only
    rw [strip_other, cast_sub_one, add_one_eq_iff_ne]
    exact h

theorem partner_partner (e : Strip M → ZMod 2) (a : Active M N c) :
    partner e (partner e a) = a := by
  have h := isLower_partner e a
  refine Subtype.ext ?_
  by_cases h0 : IsLower e a
  · rw [partner_val_of_not_isLower fun h2 ↦ h.mp h2 h0, partner_val_of_isLower h0]
    simp [other_other]
  · rw [partner_val_of_isLower (h.mpr h0), partner_val_of_not_isLower h0]
    simp [other_other]

theorem partner_ne (e : Strip M → ZMod 2) (a : Active M N c) : partner e a ≠ a := fun h ↦ by
  have h1 := isLower_partner e a
  rw [h] at h1
  exact iff_not_self h1

variable [NeZero M] [NeZero N]

/-- **The product of singlets** of a covering: `+1` for every singlet with the lower plaquette
counterclockwise and the other one clockwise, `-1` for the opposite, and `0` if the two agree. -/
def stripState (e : Strip M → ZMod 2) (σ : Finset (Active M N c)) : ℂ :=
  ∏ a with IsLower e a, ((if a ∈ σ then 1 else 0) - if partner e a ∈ σ then 1 else 0)

/-- **The product of singlets is a zero mode of the sum of the spin flips**: the flips of the two
spins of a singlet cancel. -/
theorem flipSum_stripState (e : Strip M → ZMod 2) :
    flipSum (stripState (N := N) (c := c) e) = 0 := by
  have key (σ : Finset (Active M N c)) (a : Active M N c) (ha : IsLower e a) :
      stripState e (symmDiff σ {a}) + stripState e (symmDiff σ {partner e a}) = 0 := by
    have hmem : a ∈ univ.filter fun a : Active M N c ↦ IsLower e a := by simp [ha]
    have h1 (b : Active M N c) (hb : b = a ∨ b = partner e a) (d : Active M N c)
        (hd : d ∈ (univ.filter fun a : Active M N c ↦ IsLower e a).erase a) :
        ((if d ∈ symmDiff σ {b} then (1 : ℂ) else 0) -
          if partner e d ∈ symmDiff σ {b} then 1 else 0) =
          (if d ∈ σ then 1 else 0) - if partner e d ∈ σ then 1 else 0 := by
      simp only [mem_erase, mem_filter, mem_univ, true_and] at hd
      have h2 : d ≠ b := by
        rcases hb with rfl | rfl
        · exact hd.1
        · rintro rfl
          exact (isLower_partner e a).mp hd.2 ha
      have h3 : partner e d ≠ b := by
        rintro rfl
        rcases hb with h | h
        · exact (isLower_partner e d).mp (h ▸ ha) hd.2
        · exact hd.1 (by rw [← partner_partner e d, h, partner_partner])
      simp [mem_symmDiff, h2, h3]
    rw [stripState, stripState, ← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem,
      prod_congr rfl (h1 a (.inl rfl)), prod_congr rfl (h1 _ (.inr rfl)), ← add_mul]
    refine mul_eq_zero_of_left ?_ _
    have h2 := partner_ne e a
    by_cases h3 : a ∈ σ <;> by_cases h4 : partner e a ∈ σ <;>
      simp [mem_symmDiff, h2, h2.symm, h3, h4]
  funext σ
  rw [flipSum_apply]
  refine sum_involution (fun a _ ↦ partner e a) (fun a _ ↦ ?_) (fun a _ _ ↦ partner_ne e a)
    (fun a _ ↦ mem_univ _) fun a _ ↦ partner_partner e a
  by_cases ha : IsLower e a
  · exact key σ a ha
  · have h := key σ (partner e a) ((isLower_partner e a).mpr ha)
    rwa [partner_partner, add_comm] at h

/-- The product of singlets vanishes on the configurations in which the two plaquettes of a singlet
have the same orientation. -/
theorem stripState_eq_zero {e : Strip M → ZMod 2} {σ : Finset (Active M N c)} (a : Active M N c)
    (h : a ∈ σ ↔ partner e a ∈ σ) : stripState e σ = 0 := by
  by_cases ha : IsLower e a
  · exact prod_eq_zero (i := a) (by simp [ha]) (by simp [h])
  · exact prod_eq_zero (i := partner e a) (by simp [isLower_partner, ha])
      (by simp [partner_partner, h])

/-- **Every inactive plaquette is a neighbour of both plaquettes of a singlet**, so that the
product of singlets vanishes where it is flippable. -/
theorem vanishesOnConstant_stripState (e : Strip M → ZMod 2) :
    VanishesOnConstant (cells M N c) (stripState e) := by
  rintro ⟨⟨x, y⟩, hr⟩ σ hσ
  have h1 : color (other x, y) = c := by
    have h2 : color (other x, y) = color (x, y) + 1 := by
      rw [color, cast_other, color]
      ring
    rw [h2, add_one_eq_iff_ne]
    exact hr
  have h2 : (⟨(other x, y), h1⟩ : Active M N c) ∈ cells M N c ⟨(x, y), hr⟩ := by
    simp only [cells, neighbours, mem_filter, mem_univ, true_and, other]
    split_ifs <;> simp
  have h3 : partner e (⟨(other x, y), h1⟩ : Active M N c) ∈ cells M N c ⟨(x, y), hr⟩ := by
    simp only [cells, neighbours, mem_filter, mem_univ, true_and, partner, other_other]
    split_ifs <;> simp
  refine stripState_eq_zero ⟨(other x, y), h1⟩ ?_
  rcases hσ with hσ | hσ
  · exact iff_of_false (disjoint_left.mp hσ h2) (disjoint_left.mp hσ h3)
  · exact iff_of_true (hσ h2) (hσ h3)

/-- The product of singlets is a sublattice scar of the spin model. -/
theorem stripState_mem_spinScars (e : Strip M → ZMod 2) :
    stripState e ∈ spinScars M N c 0 :=
  ⟨by rw [flipSum_stripState, neg_zero, zero_smul], vanishesOnConstant_stripState e⟩

/-- The row of the exceptional singlet of a strip in `LGT.QuantumLink.testConfig`. -/
private def testRow (N : ℕ) (p : ZMod 2) : ZMod N :=
  if p = 0 then 0 else 1

omit [NeZero N] in
private theorem cast_testRow (p : ZMod 2) : (ZMod.cast (testRow N p) : ZMod 2) = p := by
  rw [testRow]
  split_ifs with h
  · rw [h, ZMod.cast_zero]
  · rw [ZMod.cast_one hN.out]
    revert h p
    decide

/-- **The test configuration of a covering**: in every singlet the upper plaquette is
counterclockwise and the lower one clockwise, except in one singlet of every strip, where it is the
other way round. -/
def testConfig (e : Strip M → ZMod 2) : Finset (Active M N c) :=
  univ.filter fun a ↦ if IsLower e a then a.val.2 = testRow N (e (strip a.val.1))
    else a.val.2 ≠ testRow N (e (strip a.val.1)) + 1

omit hN in
private theorem mem_testConfig {e : Strip M → ZMod 2} {a : Active M N c} :
    a ∈ testConfig e ↔ if IsLower e a then a.val.2 = testRow N (e (strip a.val.1))
      else a.val.2 ≠ testRow N (e (strip a.val.1)) + 1 := by
  simp [testConfig]

/-- The product of singlets does not vanish on its test configuration. -/
theorem stripState_testConfig_self (e : Strip M → ZMod 2) :
    stripState (c := c) (N := N) e (testConfig e) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun a ha ↦ ?_
  have ha : IsLower e a := by simpa using ha
  have h1 : a ∈ testConfig e ↔ a.val.2 = testRow N (e (strip a.val.1)) := by
    rw [mem_testConfig, ite_eq_left ha]
  have h2 : partner e a ∈ testConfig e ↔ ¬a.val.2 = testRow N (e (strip a.val.1)) := by
    rw [mem_testConfig, ite_eq_right fun h ↦ (isLower_partner e a).mp h ha,
      partner_val_of_isLower ha]
    dsimp only
    rw [strip_other, ne_eq, add_left_inj]
  by_cases h3 : a.val.2 = testRow N (e (strip a.val.1)) <;> simp [h1, h2, h3]

/-- The product of singlets of a covering vanishes on the test configuration of every other
covering, if there are at least four rows. -/
theorem stripState_testConfig_of_ne (hN4 : 4 ≤ N) {e e' : Strip M → ZMod 2} (h : e ≠ e') :
    stripState (c := c) (N := N) e (testConfig e') = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  -- the plaquette above the exceptional one in the strip `j`
  set y : ZMod N := testRow N (e' j) + 1 with hy
  have hyc : (ZMod.cast y : ZMod 2) = e j := by
    rw [hy, cast_add_one, cast_testRow, add_one_eq_iff_ne]
    exact hj.symm
  obtain ⟨a, ha1, ha2⟩ : ∃ a : Active M N c, a.val.2 = y ∧ strip a.val.1 = j := by
    have hs : strip j.val = j := by rw [strip, dite_eq_left j.property]
    by_cases hc : color (j.val, y) = c
    · exact ⟨⟨(j.val, y), hc⟩, rfl, hs⟩
    · refine ⟨⟨(other j.val, y), ?_⟩, rfl, (strip_other _).trans hs⟩
      have h2 : color (other j.val, y) = color (j.val, y) + 1 := by
        rw [color, cast_other, color]
        ring
      rwa [h2, add_one_eq_iff_ne]
  have h1 : IsLower e a := by rw [IsLower, ha1, ha2, hyc]
  have h2 : ¬IsLower e' a := by
    rw [IsLower, ha1, ha2, hyc]
    exact hj
  have h3 : IsLower e' (partner e a) := by
    rw [IsLower, partner_val_of_isLower h1]
    dsimp only
    rw [strip_other, cast_add_one, ha1, ha2, hyc, add_one_eq_iff_ne]
    exact hj
  have h4 : (2 : ZMod N) ≠ 0 := by
    intro h5
    have h6 := (ZMod.natCast_eq_zero_iff 2 N).mp (by exact_mod_cast h5)
    have := Nat.le_of_dvd two_pos h6
    omega
  refine stripState_eq_zero a (iff_of_false ?_ ?_)
  · rw [mem_testConfig, ite_eq_right h2, ha1, ha2]
    exact fun h ↦ h rfl
  · rw [mem_testConfig, ite_eq_left h3, partner_val_of_isLower h1]
    dsimp only
    rw [strip_other, ha1, ha2, hy]
    intro h5
    exact h4 (by linear_combination h5)

/-- **The products of singlets of the different coverings are linearly independent**, if there are
at least four rows. -/
theorem linearIndependent_stripState (hN4 : 4 ≤ N) :
    LinearIndependent ℂ (stripState (M := M) (N := N) (c := c)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg e
  have h := congrFun hg (testConfig e)
  rw [Finset.sum_apply, sum_eq_single e (fun e' _ he ↦ by
    rw [Pi.smul_apply, stripState_testConfig_of_ne hN4 he, smul_zero]) (by simp)] at h
  exact (mul_eq_zero.mp h).resolve_right (stripState_testConfig_self e)

omit hN [NeZero N] in
/-- There are `M / 2` strips. -/
theorem card_strip : Fintype.card (Strip M) = M / 2 := by
  have h1 : Fintype.card (Strip M) =
      Fintype.card {x : ZMod M // ¬(ZMod.cast x : ZMod 2) = 0} := by
    refine Fintype.card_congr ((Equiv.addRight (1 : ZMod M)).subtypeEquiv fun x ↦ ?_)
    change _ ↔ ¬(ZMod.cast (x + 1) : ZMod 2) = 0
    rw [cast_add_one, add_one_eq_iff_ne, not_not]
  have h2 := Fintype.card_subtype_compl fun x : ZMod M ↦ (ZMod.cast x : ZMod 2) = 0
  have h3 := Fintype.card_subtype_le fun x : ZMod M ↦ (ZMod.cast x : ZMod 2) = 0
  rw [ZMod.card] at h2 h3
  change _ = _ - Fintype.card (Strip M) at h2
  change Fintype.card (Strip M) ≤ _ at h3
  omega

/-- **Exponentially many sublattice scars.** On an `M × N` torus with even dimensions and `N ≥ 4`,
the space of the sublattice scars with `O_kin = 0` and a given active sublattice has dimension at
least `2^{M/2}`. -/
theorem two_pow_le_finrank_sublatticeScars (hN4 : 4 ≤ N) (c : ZMod 2) :
    2 ^ (M / 2) ≤ Module.finrank ℂ (sublatticeScars M N c 0) := by
  rw [(scarEquiv M N c 0).finrank_eq]
  let v (e : Strip M → ZMod 2) : spinScars M N c 0 := ⟨stripState e, stripState_mem_spinScars e⟩
  have h0 : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (spinScars M N c 0).subtype (linearIndependent_stripState hN4)
  have h := h0.fintype_card_le_finrank
  rwa [Fintype.card_fun, ZMod.card, card_strip] at h

end Strips

/-! ### Anomalous zero modes -/

section ZeroModes

variable [NeZero M] [NeZero N]

variable (M N) in
/-- **The anomalous zero modes** with `O_pot = z`: the common eigenvectors of `O_kin`, with the
eigenvalue `0`, and of `O_pot`, with the eigenvalue `z`, that satisfy the Gauss law without charges
and have winding numbers zero. Source: arXiv:2202.03451v3, lines 808–826 (scars of type I). -/
def anomalousZeroModes (z : ℂ) : Submodule ℂ (State M N) :=
  LinearMap.ker (kinetic M N) ⊓ Module.End.eigenspace (potential M N) z ⊓
    (⨅ r, LinearMap.ker (gauss r)) ⊓ ⨅ μ, LinearMap.ker (winding μ)

variable [Fact (2 ∣ M)] [Fact (2 ∣ N)]

/-- **Every sublattice scar with `O_kin = 0` is an anomalous zero mode** with `O_pot = M N / 2`,
half of the number of plaquettes. -/
theorem sublatticeScars_le_anomalousZeroModes (c : ZMod 2) :
    sublatticeScars M N c 0 ≤ anomalousZeroModes M N (M * N / 2 : ℕ) := by
  intro ψ h
  obtain ⟨h1, h2, h3⟩ := mem_sublatticeScars.mp h
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact LinearMap.mem_ker.mpr (by rw [h1, zero_smul])
  · refine Module.End.mem_eigenspace_iff.mpr ?_
    have h4 : potential M N ψ = ∑ r : ZMod M × ZMod N, if color r = c then ψ else 0 := by
      rw [potential, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hr
      · exact h2 r hr
      · exact h3 r hr
    have h5 : #(univ.filter fun r : ZMod M × ZMod N ↦ color r = c) = M * N / 2 := by
      have h6 := two_mul_card_active (M := M) (N := N) c
      rw [Fintype.card_subtype] at h6
      omega
    rw [h4, ← sum_filter, sum_const, h5, Nat.cast_smul_eq_nsmul]
  · exact Submodule.mem_iInf _ |>.mpr fun r ↦ gauss_eq_zero_of_mem_sublatticeScars h r
  · exact Submodule.mem_iInf _ |>.mpr fun μ ↦ winding_eq_zero_of_mem_sublatticeScars h μ

/-- **The `U(1)` quantum link model has exponentially many anomalous zero modes**: on an `M × N`
torus with even dimensions and `N ≥ 4`, in particular for `N = 4` and `M` large, the common
eigenvectors of `O_kin` and `O_pot` with the eigenvalues `0` and `M N / 2`, without charges and with
winding numbers zero, span a space of dimension at least `2^{M/2}`. Source: conjectured in
arXiv:2202.03451v3, lines 1534–1537, for `N = 4`. -/
theorem two_pow_le_finrank_anomalousZeroModes (hN4 : 4 ≤ N) :
    2 ^ (M / 2) ≤ Module.finrank ℂ (anomalousZeroModes M N (M * N / 2 : ℕ)) :=
  (two_pow_le_finrank_sublatticeScars hN4 0).trans
    (Submodule.finrank_mono (sublatticeScars_le_anomalousZeroModes 0))

end ZeroModes

end QuantumLink

end LGT

end
