/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.GaussianSU2
import LGTLean.Examples.PEPS.GaussianU1
import LGTLean.Realization.SU2ElectricValues
import LGTLean.Realization.U1Irreps
import LGTLean.States.PEPS.Fermionic.ElectricExpectation

/-!
# The electric energy of gauged fermionic states of `U(1)` and `SU(2)`

For `U(1)` the electric energy is `Σ_e a_e m_e²` and for `SU(2)` it is `Σ_e a_e j_e (j_e + 1)`, in
the representations `z^m` and `D^j` of the links. On the gauged state of a fermionic projected
entangled pair state it acts as an insertion between the gauging operators and the operators of the
vertices, a polynomial in the numbers of the virtual fermions at the sources of the links:

* for `U(1)`, `Σ_e a_e Q_e²` with the charge `Q_e = Σ_i q_i n_i` of the virtual fermions at the
  source of `e` (`LGT.FermionicPEPS.GaugedU1.gaugedState_mem_graph_electricEnergy`);
* for `SU(2)` and one doublet at the source of each link, `Σ_e (3/4) a_e N_e (2 - N_e)` with the
  number `N_e` of fermions of the doublet
  (`LGT.FermionicPEPS.GaugedSU2.gaugedState_mem_graph_electricEnergy`): the link carries spin `1/2`
  if there is one fermion, and spin zero if there are none or two.

The couplings `a_e` are any real numbers, the lattice, the other modes and the operators at the
vertices are arbitrary.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, appendix `appe`, lines 552–587, for the
electric energies. The insertions are not in the source.
-/

open Matrix MeasureTheory ManyBody.FibreL2

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock
open scoped FermionFock

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}

section Modes

variable {m : Type*} [DecidableEq m]

/-- `n_j c†_i = c†_i n_j + δ_{ij} c†_i`. -/
private theorem number_cdag_apply (i j : m) (x : Fock m) :
    number j (cdag i x) = cdag i (number j x) + if j = i then cdag i x else 0 := by
  split_ifs with h
  · subst h
    have h1 := LinearMap.congr_fun (c_cdag_self j) (cdag j x)
    have h2 := LinearMap.congr_fun (cdag_mul_self j) (c j x)
    have h3 := LinearMap.congr_fun (cdag_mul_self j) x
    simp only [LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self, LinearMap.zero_apply]
      at h1 h2 h3
    rw [h3, map_zero, zero_add] at h1
    change cdag j (c j (cdag j x)) = cdag j (cdag j (c j x)) + _
    rw [h1, h2, zero_add]
  · rw [add_zero]
    exact LinearMap.congr_fun (commute_number_cdag h).eq x

end Modes

namespace GaugedU1

open CircleIrreps

variable {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)]
  {p : ∀ x, n x → ℤ} (q : ∀ e, r e → ℤ) {q' : ∀ e, s e → ℤ}

variable (n s) in
/-- **The charge of the virtual fermions at the source of the link `e`**, `Q_e = Σ_i q_i n_i`. -/
def sourceCharge (e : E) : Module.End ℂ (Fock (Mode n r s)) :=
  ∑ i, (q e i : ℂ) • number (.inr (.inl ⟨e, i⟩))

/-- The charge that the fermion `i` contributes to `Q_e`: `q_i` at the source of `e`, and zero
elsewhere. -/
def sourceCharge.mode (e : E) : Mode n r s → ℤ :=
  modeCharge (fun _ _ ↦ 0) (fun e' i ↦ if e' = e then q e' i else 0) fun _ _ ↦ 0

theorem sourceCharge_cdag (e : E) (i : Mode n r s) (x : Fock (Mode n r s)) :
    sourceCharge n s q e (cdag i x) =
      cdag i (sourceCharge n s q e x) + (sourceCharge.mode q e i : ℂ) • cdag i x := by
  simp only [sourceCharge, LinearMap.sum_apply, LinearMap.smul_apply, number_cdag_apply, smul_add,
    Finset.sum_add_distrib, map_sum, map_smul]
  congr 1
  rcases i with i | ⟨e', i⟩ | i
  · simp [sourceCharge.mode, modeCharge]
  · rcases eq_or_ne e' e with rfl | he
    · simp [sourceCharge.mode, modeCharge]
    · simp [sourceCharge.mode, modeCharge, he, he.symm]
  · simp [sourceCharge.mode, modeCharge]

theorem sourceAct_cdag (e : E) (z : Circle) (i : Mode n r s) (x : Fock (Mode n r s)) :
    sourceAct n s (fun e ↦ chargeRep (q e)) e z (cdag i x) =
      (z : ℂ) ^ sourceCharge.mode q e i •
        cdag i (sourceAct n s (fun e ↦ chargeRep (q e)) e z x) := by
  by_cases h : ∃ a, i = .inr (.inl ⟨e, a⟩)
  · obtain ⟨a, rfl⟩ := h
    rw [sourceAct_cdag_self, Fintype.sum_eq_single a fun b hb ↦ by
      rw [chargeRep, diagonalRep_apply, diagonal_apply_ne _ hb, zero_smul]]
    simp [sourceCharge.mode, modeCharge, chargeRep, diagonalRep_apply]
  · push Not at h
    rw [sourceAct_cdag_of_ne e z h]
    have h1 : sourceCharge.mode q e i = 0 := by
      rcases i with i | ⟨e', i⟩ | i
      · rfl
      · refine ite_eq_right_iff.2 fun he ↦ ?_
        subst he
        exact (h i rfl).elim
      · rfl
    rw [h1, zpow_zero, one_smul]

/-- The states with definite charges at the sources of all links span the Fock space. -/
theorem span_charge_eq_top : Submodule.span ℂ {v : Fock (Mode n r s) | ∃ m : E → ℤ, ∀ e,
    sourceCharge n s q e v = (m e : ℂ) • v ∧
      ∀ z, sourceAct n s (fun e ↦ chargeRep (q e)) e z v = (z : ℂ) ^ m e • v} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x ↦ ?_
  induction x using cdag_induction with
  | h1 =>
    refine Submodule.subset_span ⟨0, fun e ↦ ⟨?_, fun z ↦ ?_⟩⟩
    · simp [sourceCharge, number, LinearMap.sum_apply]
    · rw [Pi.zero_apply, zpow_zero, one_smul]
      exact secondQ_apply_one _
  | hadd x y hx hy => exact add_mem hx hy
  | hsmul c x hx => exact Submodule.smul_mem _ c hx
  | hcdag i x hx =>
    induction hx using Submodule.span_induction with
    | zero => simp
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv
    | mem v hv =>
      obtain ⟨m, hm⟩ := hv
      refine Submodule.subset_span ⟨fun e ↦ m e + sourceCharge.mode q e i, fun e ↦ ⟨?_, fun z ↦ ?_⟩⟩
      · rw [sourceCharge_cdag, (hm e).1, map_smul, ← add_smul, Int.cast_add]
      · rw [sourceAct_cdag, (hm e).2, map_smul, smul_smul, ← zpow_add₀ (Circle.coe_ne_zero z),
          add_comm]

/-- **For `U(1)` the electric energy on the virtual level is `Σ_e a_e Q_e²`.** -/
theorem sourceEnergy_eq (a : E → ℝ) (v : Fock (Mode n r s)) :
    sourceEnergy n s haarCircle (fun e ↦ continuous_chargeRep (q e))
      (fun e ↦ chargeRep_mem_unitaryGroup (q e)) chargeFamily (fun e m ↦ a e * m ^ 2) v =
        ∑ e, (a e : ℂ) • sourceCharge n s q e (sourceCharge n s q e v) := by
  have hv := (span_charge_eq_top (n := n) (s := s) q).ge (Submodule.mem_top (x := v))
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨m, hm⟩ := hv
    rw [sourceEnergy_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sum_sourceProj_apply_of_forall haarCircle _ _ chargeFamily (fun m ↦ a e * m ^ 2) (J := m e)]
    · rw [(hm e).1, map_smul, (hm e).1, smul_smul, smul_smul]
      push_cast
      ring_nf
    · intro J'
      exact sourceProj_apply_of_transform (R := chargeFamily) (w := fun _ : Unit ↦ v) _ _ _
        (fun z _ ↦ by
          rw [(hm e).2, Fintype.sum_unique, chargeFamily_rep, zpowHom_apply]) J' ()
  | zero => simp
  | add v w _ _ hv hw => simp only [map_add, hv, hw, smul_add, Finset.sum_add_distrib]
  | smul c v _ hv =>
    simp only [map_smul, hv, Finset.smul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ smul_comm _ _ _

variable (T : FermionicPEPS Λ (fun x ↦ chargeRep (p x)) (fun e ↦ chargeRep (q e))
  fun e ↦ chargeRep (q' e))

/-- **The gauged state of `U(1)` is in the domain of the electric energy `Σ_e a_e m_e²`**, which
acts on it as the insertion of `Σ_e a_e Q_e²`. -/
theorem gaugedState_mem_graph_electricEnergy (a : E → ℝ) :
    (gaugedState T, T.linkedStateL2 haarCircle (fun e ↦ continuous_chargeRep (q e))
        (∑ e, (a e : ℂ) • sourceCharge n s q e (sourceCharge n s q e (T.vertexProduct 1)))) ∈
      (CompactGroup.electricEnergy haarCircle (Fock (Mode n r s)) chargeFamily
        fun e m ↦ a e * m ^ 2).graph := by
  rw [← sourceEnergy_eq]
  exact T.gaugedStateL2_mem_graph_electricEnergy haarCircle _ _ _ _

end GaugedU1

namespace GaugedSU2

open SU2Irreps

variable {κ : V → Type*} {σ : E → Type*}
  [∀ x, Fintype (κ x)] [∀ x, DecidableEq (κ x)] [∀ e, Fintype (σ e)] [∀ e, DecidableEq (σ e)]

variable (κ σ) in
/-- The modes of doublets, with one doublet at the source of each link. -/
abbrev DoubletMode : Type _ :=
  Mode (fun x ↦ κ x × Fin 2) (fun _ : E ↦ Unit × Fin 2) fun e ↦ σ e × Fin 2

variable (κ σ) in
/-- **The number of virtual fermions at the source of the link `e`.** -/
def sourceNumber (e : E) : Module.End ℂ (Fock (DoubletMode κ σ)) :=
  ∑ a, number (.inr (.inl ⟨e, (), a⟩))

variable (κ σ) in
/-- The mode `a` of the doublet at the source of `e`. -/
private abbrev src (e : E) (a : Fin 2) : DoubletMode κ σ :=
  .inr (.inl ⟨e, (), a⟩)

/-- The action of `SU(2)` on the doublet at the source of `e`. -/
private abbrev act (e : E) (g : SU2) : Module.End ℂ (Fock (DoubletMode κ σ)) :=
  sourceAct (fun x ↦ κ x × Fin 2) (fun e ↦ σ e × Fin 2) (fun _ ↦ multipletRep Unit doublet) e g

private theorem act_src (e : E) (g : SU2) (a : Fin 2) (x : Fock (DoubletMode κ σ)) :
    act e g (cdag (src κ σ e a) x) = ∑ b, g.val b a • cdag (src κ σ e b) (act e g x) := by
  rw [act, sourceAct_cdag_self, Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [multipletRep_apply, kronecker_apply, one_apply_eq, one_mul]
  rfl

/-- The states without a fermion at the source of `e`, on which `SU(2)` acts trivially there. -/
private def IsEmptyAt (e : E) (w : Fock (DoubletMode κ σ)) : Prop :=
  (∀ g, act e g w = w) ∧ ∀ a, c (src κ σ e a) w = 0

/-- `w`, `c†_a w` and `c†_0 c†_1 w` for the states `w` without a fermion at the source of `e`. -/
private def generators (e : E) : Set (Fock (DoubletMode κ σ)) :=
  {v | ∃ w, IsEmptyAt e w ∧ (v = w ∨ (∃ a, v = cdag (src κ σ e a) w) ∨
    v = cdag (src κ σ e 0) (cdag (src κ σ e 1) w))}

private theorem span_generators (e : E) :
    Submodule.span ℂ (generators (κ := κ) (σ := σ) e) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x ↦ ?_
  induction x using cdag_induction with
  | h1 =>
    exact Submodule.subset_span ⟨1, ⟨fun g ↦ secondQ_apply_one _, fun a ↦ c_one _⟩, Or.inl rfl⟩
  | hadd x y hx hy => exact add_mem hx hy
  | hsmul c x hx => exact Submodule.smul_mem _ c hx
  | hcdag i x hx =>
    induction hx using Submodule.span_induction with
    | zero => simp
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv
    | mem v hv =>
      obtain ⟨w, hw, h⟩ := hv
      by_cases hi : ∃ a : Unit × Fin 2, i = .inr (.inl ⟨e, a⟩)
      · obtain ⟨⟨⟨⟩, a⟩, rfl⟩ := hi
        rcases h with rfl | ⟨b, rfl⟩ | rfl
        · exact Submodule.subset_span ⟨_, hw, Or.inr (Or.inl ⟨a, rfl⟩)⟩
        · have h2 := Submodule.subset_span (R := ℂ) (show _ ∈ generators (κ := κ) (σ := σ) e from
            ⟨w, hw, Or.inr (Or.inr rfl)⟩)
          fin_cases a <;> fin_cases b
          · exact (FermionFock.cdag_cdag_self_apply _ w).symm ▸ zero_mem _
          · exact h2
          · exact (FermionFock.cdag_cdag_apply (src κ σ e 1) (src κ σ e 0) w).symm ▸ neg_mem h2
          · exact (FermionFock.cdag_cdag_self_apply _ w).symm ▸ zero_mem _
        · fin_cases a
          · exact (FermionFock.cdag_cdag_self_apply (src κ σ e 0) (cdag (src κ σ e 1) w)).symm ▸
            zero_mem _
          · have h2 : cdag (src κ σ e 1) (cdag (src κ σ e 0) (cdag (src κ σ e 1) w)) = 0 := by
              rw [FermionFock.cdag_cdag_apply, FermionFock.cdag_cdag_self_apply, map_zero, neg_zero]
            exact h2.symm ▸ zero_mem _
      · push Not at hi
        have h3 : IsEmptyAt e (cdag i w) :=
          ⟨fun g ↦ by rw [act, sourceAct_cdag_of_ne e g hi, hw.1], fun a ↦ by
            have h4 := LinearMap.congr_fun (c_cdag_of_ne (hi ((), a)).symm) w
            rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hw.2, map_zero,
              add_zero] at h4
            exact h4⟩
        rcases h with rfl | ⟨b, rfl⟩ | rfl
        · exact Submodule.subset_span ⟨_, h3, Or.inl rfl⟩
        · rw [FermionFock.cdag_cdag_apply]
          exact neg_mem (Submodule.subset_span ⟨_, h3, Or.inr (Or.inl ⟨b, rfl⟩)⟩)
        · rw [FermionFock.cdag_cdag_apply, FermionFock.cdag_cdag_apply i, map_neg, neg_neg]
          exact Submodule.subset_span ⟨_, h3, Or.inr (Or.inr rfl)⟩

-- Use the subtype measurable space in which `SU2Irreps.haarSU2` is defined.
attribute [local instance high] Subtype.instMeasurableSpace

variable (κ σ) in
/-- The projection onto the states of spin `J / 2` at the source of `e`. -/
private abbrev proj (e : E) (J : ℕ) :
    Fock (DoubletMode κ σ) →L[ℂ] Fock (DoubletMode κ σ) :=
  sourceProj (fun x ↦ κ x × Fin 2) (fun e ↦ σ e × Fin 2) haarSU2
    (fun _ ↦ continuous_multipletRep Unit continuous_doublet)
    (fun _ g ↦ multipletRep_mem_unitaryGroup Unit (doublet_mem_unitaryGroup g)) wignerFamily e J

private theorem proj_of_act_eq {e : E} {v : Fock (DoubletMode κ σ)} (h : ∀ g, act e g v = v)
    (J : ℕ) : proj κ σ e J v = if J = 0 then v else 0 :=
  sourceProj_apply_of_transform (R := wignerFamily) (J' := 0) (w := fun _ : Fin 1 ↦ v) _ _ _
    (fun g m ↦ by
      rw [Fin.sum_univ_one, wignerFamily_rep, wigner_zero,
        show m = 0 from Fin.eq_zero m, one_apply_eq, one_smul]
      exact h g) J 0

private theorem proj_cdag {e : E} {w : Fock (DoubletMode κ σ)} (hw : IsEmptyAt e w) (J : ℕ)
    (b : Fin 2) : proj κ σ e J (cdag (src κ σ e b) w) =
      if J = 1 then cdag (src κ σ e b) w else 0 :=
  sourceProj_apply_of_transform (R := wignerFamily) (J' := 1)
    (w := fun a : Fin 2 ↦ cdag (src κ σ e a) w) _ _ _ (fun g m ↦ by
      refine (act_src e g m w).trans ?_
      rw [hw.1, wignerFamily_rep, wigner_spinHalf]) J b

private theorem act_pair {e : E} {w : Fock (DoubletMode κ σ)} (hw : IsEmptyAt e w) (g : SU2) :
    act e g (cdag (src κ σ e 0) (cdag (src κ σ e 1) w)) =
      cdag (src κ σ e 0) (cdag (src κ σ e 1) w) := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    rw [← det_fin_two]
    exact g.property.2
  rw [act_src, act_src, hw.1]
  simp only [Fin.sum_univ_two, map_add, map_smul, FermionFock.cdag_cdag_self_apply,
    FermionFock.cdag_cdag_apply (src κ σ e 1) (src κ σ e 0) w, smul_zero, zero_add, add_zero,
      smul_neg]
  rw [smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul, mul_comm (g.val 1 0), hdet, one_smul]

/-- **For `SU(2)` and one doublet at the source of each link the electric energy on the virtual
level is `Σ_e (3/4) a_e N_e (2 - N_e)`**, `3/4` times the projection onto the states with one
fermion. -/
theorem sourceEnergy_eq (a : E → ℝ) :
    (sourceEnergy (fun x ↦ κ x × Fin 2) (fun e ↦ σ e × Fin 2) haarSU2
      (fun _ ↦ continuous_multipletRep Unit continuous_doublet)
      (fun _ g ↦ multipletRep_mem_unitaryGroup Unit (doublet_mem_unitaryGroup g)) wignerFamily
      (fun e J ↦ a e * (J * (J + 2) / 4))).toLinearMap =
        ∑ e, (3 / 4 * a e : ℂ) • (sourceNumber κ σ e * (2 - sourceNumber κ σ e)) := by
  rw [sourceEnergy, ContinuousLinearMap.toLinearMap_sum]
  refine Finset.sum_congr rfl fun e _ ↦ LinearMap.ext_on (span_generators e) ?_
  rintro v ⟨w, hw, h⟩
  have hN : sourceNumber κ σ e w = 0 := by
    simp [sourceNumber, number, hw.2]
  have hN1 : ∀ a x, sourceNumber κ σ e (cdag (src κ σ e a) x) =
      cdag (src κ σ e a) (sourceNumber κ σ e x) + cdag (src κ σ e a) x := fun a x ↦ by
    simp only [sourceNumber, LinearMap.sum_apply, number_cdag_apply, Finset.sum_add_distrib,
      map_sum]
    simp
  have h2 : ∀ x : Fock (DoubletMode κ σ), (2 : Module.End ℂ (Fock (DoubletMode κ σ))) x = x + x :=
    fun x ↦ (Module.End.ofNat_apply 2 x).trans (two_nsmul x)
  have key : ∀ {J : ℕ}, (∀ J', proj κ σ e J' v = if J' = J then v else 0) →
      (∑ J' ∈ sourceLabels _ _ haarSU2 _ _ wignerFamily e,
        ((a e * (J' * (J' + 2) / 4) : ℝ) : ℂ) • proj κ σ e J') v =
          ((a e * (J * (J + 2) / 4) : ℝ) : ℂ) • v := fun h ↦ by
    simp only [_root_.sum_apply, _root_.smul_apply]
    exact sum_sourceProj_apply_of_forall _ _ _ _ (fun J : ℕ ↦ a e * (J * (J + 2) / 4)) h
  rcases h with rfl | ⟨b, rfl⟩ | rfl
  · refine (key (proj_of_act_eq hw.1)).trans ?_
    simp [hN, h2]
  · refine (key fun J ↦ proj_cdag hw J b).trans ?_
    simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.sub_apply, h2, map_sub, map_add,
      hN1, hN, map_zero, zero_add]
    push_cast
    module
  · refine (key (proj_of_act_eq (act_pair hw))).trans ?_
    simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.sub_apply, h2, map_sub, map_add,
      hN1, hN, map_zero, zero_add]
    push_cast
    module

variable (T : FermionicPEPS Λ (fun x ↦ multipletRep (κ x) doublet)
  (fun _ : E ↦ multipletRep Unit doublet) fun e ↦ multipletRep (σ e) doublet)

/-- **The gauged state of `SU(2)` is in the domain of the electric energy `Σ_e a_e j_e (j_e + 1)`**,
which acts on it as the insertion of `Σ_e (3/4) a_e N_e (2 - N_e)`, for one doublet at the source of
each link. -/
theorem gaugedState_mem_graph_electricEnergy (a : E → ℝ) :
    (gaugedState T, T.linkedStateL2 haarSU2
        (fun _ ↦ continuous_multipletRep Unit continuous_doublet)
        ((∑ e, (3 / 4 * a e : ℂ) • (sourceNumber κ σ e * (2 - sourceNumber κ σ e)))
          (T.vertexProduct 1))) ∈
      (CompactGroup.electricEnergy haarSU2 (Fock (DoubletMode κ σ)) wignerFamily
        fun e J ↦ a e * (J * (J + 2) / 4)).graph := by
  rw [← sourceEnergy_eq]
  exact T.gaugedStateL2_mem_graph_electricEnergy haarSU2 _ _ _ _

end GaugedSU2

end FermionicPEPS

end LGT

end
