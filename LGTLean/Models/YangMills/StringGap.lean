/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusString
import LGTLean.Models.YangMills.CentralCharge
import LGTLean.Models.YangMills.VacuumState
import LGTLean.Realization.FundamentalUniqueness

/-!
# Local changes of a straight string of flux cost energy in every space dimension

`SU(N)`, `N ≥ 2`, on the torus `(ℤ/L)^D`, `D ≥ 1`, without a cutoff of the links, with matter at the
vertices. The unperturbed energy is `H₀ = a Σ_e C(J_e) + M Σ_v δ_v`, with the Casimir number `C` of
the representation `J_e` on the link and the deviation `δ_v ≥ 0` of the matter from a reference
state, which is a singlet of the centre. The *reference* has `δ_v = 0`, the fundamental
representation on the `r` links of a straight segment in the direction `i₀`, `2 r < L`, and no flux
elsewhere.

Let `x` and `x'` be configurations with nonzero amplitudes in two states that have the same static
charges, or are gauge invariant. Let `x` and `x'` agree outside a set `X` of links and a set `Y` of
vertices, where they are **arbitrary**, and let `x` be the reference in `X` and `Y`. There is
`δ₀ > 0`, which depends on `N` only, such that the representations and the deviations of `x'` and
`x` are the same, or

`H₀(x') - H₀(x) ≥ a min(C_F, δ₀)`,

if `a C_F |X ∩ S| + a min(C_F, δ₀) ≤ M`, with the number `|X ∩ S|` of the links of the segment in
`X` (`LGT.YangMills.exists_stringGap`). This is Lemma 1 of `docs/conjectures/string_lifetime.md`, on
the torus.

*Proof.* The Gauss law of the centre (`LGTLean/Models/YangMills/CentralCharge.lean`), the uniqueness
of the fundamental representation (`LGTLean/Realization/FundamentalUniqueness.lean`) and the
argument on the torus in `LGTLean/Gauge/Lattices/TorusString.lean`.
-/

open Matrix ManyBody Module MeasureTheory Finset LGT.CompactGroup

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites

variable {N : ℕ} [NeZero N]

local notation "D₀" => specialUnitaryHom (Fin N)

variable (N) in
/-- **The central element** `e^{2πi/N} 1` of `SU(N)`. -/
theorem exists_centre_rootN : ∃ z₀ : specialUnitaryGroup (Fin N) ℂ, D₀ z₀ = rootN N • 1 := by
  have h1 : star (rootN N) * rootN N = 1 := by
    have h2 : ‖rootN N‖ = 1 := (isPrimitiveRoot_rootN (N := N)).norm'_eq_one (NeZero.ne N)
    rw [Complex.star_def, Complex.conj_mul', h2]
    norm_num
  refine ⟨⟨rootN N • 1, mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩⟩, rfl⟩
  · rw [star_smul, star_one, smul_mul_smul_comm, h1, one_smul, one_mul]
  · rw [det_smul, det_one, mul_one, Fintype.card_fin, (isPrimitiveRoot_rootN (N := N)).pow_eq_one]

variable {z₀ : specialUnitaryGroup (Fin N) ℂ} {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}

/-- The centre acts on every irreducible representation by a number. -/
theorem exists_unit_centre (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d)
    (hz₀ : D₀ z₀ = rootN N • 1) (J : ι) : ∃ u : ℂˣ, R.rep J z₀ = (u : ℂ) • 1 := by
  have := R.irreducible J
  have hcomm : ∀ g, z₀ * g = g * z₀ := fun g ↦ Subtype.val_injective (by
    change D₀ (z₀ * g) = D₀ (g * z₀)
    rw [map_mul, map_mul, hz₀, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])
  obtain ⟨c, hc⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible (R.rep J) (X := R.rep J z₀)
    fun g ↦ by rw [← map_mul, ← map_mul, hcomm]
  have hc' : R.rep J z₀ = c • 1 := by rw [← hc, smul_one_eq_diagonal]; rfl
  obtain ⟨i⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
  have hc0 : c ≠ 0 := fun h ↦ by
    have h1 : R.rep J z₀ * R.rep J z₀⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [hc', h, zero_smul, zero_mul] at h1
    have h2 := congrFun (congrFun h1 i) i
    simp at h2
  exact ⟨Units.mk0 c hc0, hc'⟩

section Torus

variable {D L : ℕ} [NeZero L] {m : Type*}

/-- The product of the central charges at a vertex of the torus. -/
theorem prod_ite_torus (v : Fin D → ZMod L) (u : (Fin D → ZMod L) × Fin D → ℂˣ)
    (hu : ∀ e, star (u e : ℂ) = ((u e)⁻¹ : ℂˣ)) :
    (∏ e : (Fin D → ZMod L) × Fin D, (if (hypercubicTorus L D).src e = v then (u e : ℂ) else 1) *
      (if (hypercubicTorus L D).dst e = v then star (u e : ℂ) else 1)) =
        ((TorusString.div (fun e ↦ Additive.ofMul (u e)) v).toMul : ℂˣ) := by
  have h1 : ∀ e : (Fin D → ZMod L) × Fin D, ((hypercubicTorus L D).dst e = v) =
      (e.1 = v - Pi.single e.2 1) := fun e ↦ by
    change (e.1 + Pi.single e.2 1 = v) = _
    rw [eq_sub_iff_add_eq]
  have h2 : ∀ e : (Fin D → ZMod L) × Fin D, ((hypercubicTorus L D).src e = v) = (e.1 = v) :=
    fun e ↦ rfl
  simp only [h1, h2, hu]
  rw [prod_mul_distrib, Fintype.prod_prod_type_right, Fintype.prod_prod_type_right]
  simp only [prod_ite_eq', mem_univ, ite_true]
  rw [TorusString.div, toMul_sum, Units.coe_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [toMul_sub, toMul_ofMul, toMul_ofMul, div_eq_mul_inv, Units.val_mul]

end Torus

variable [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
variable [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
variable {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ]
variable {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra (specialUnitaryHom (Fin N))}
variable {C : ι → ℝ} {o : Σ J, d J × d J}

omit [DecidableEq κ] in
/-- **The second gap of the electric energy**: there is `δ₀ > 0` such that no Casimir number lies
strictly between `c₁` and `c₁ + δ₀`. -/
theorem exists_second_gap (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {c : ℝ}
    (hlb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
      (fun x ↦ C x.1) o c) (c₁ : ℝ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ J, c₁ < C J → c₁ + δ₀ ≤ C J := by
  have hfin : {y : ℝ | ∃ J, C J = y ∧ c₁ < y ∧ y ≤ c₁ + 1}.Finite := by
    refine ((hlb.finite (c₁ + 1)).image fun k ↦ C k.1).subset ?_
    rintro _ ⟨J, rfl, -, h⟩
    obtain ⟨a⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
    exact ⟨⟨J, a, a⟩, h, rfl⟩
  rcases Set.eq_empty_or_nonempty {y : ℝ | ∃ J, C J = y ∧ c₁ < y ∧ y ≤ c₁ + 1} with h | h
  · refine ⟨1, one_pos, fun J hJ ↦ ?_⟩
    by_contra! h1
    exact Set.eq_empty_iff_forall_notMem.1 h _ ⟨J, rfl, hJ, h1.le⟩
  · obtain ⟨y, ⟨J₀, hy, hy1, hy2⟩, hmin⟩ := hfin.exists_minimal h
    refine ⟨y - c₁, by linarith, fun J hJ ↦ ?_⟩
    rw [add_sub_cancel]
    by_contra! h1
    exact absurd (hmin ⟨J, rfl, hJ, by linarith⟩ h1.le) (not_le.2 h1)

/-- **Local changes of a straight string of flux cost energy.** Let `N ≥ 2`, let `A` be the
fundamental representation in a complete family of irreducible representations of `SU(N)`, and let
`o` be the state of a link without flux. There is `δ₀ > 0` with the following property on every
torus `(ℤ/L)^D`. Let `S` be a straight segment of `r` links, `2 r < L`, and let `ψ`, `ψ'` be states
that the central gauge rotations `e^{2πi/N}` at the vertices `v` multiply by the same numbers `s_v`,
such as gauge-invariant states and states with static charges. Let the configurations `x`, `x'` have
nonzero amplitudes in `ψ` and `ψ'`, and agree outside sets `X` of links and `Y` of vertices. In `X`
let `x` have the representation `A` on the links of `S` and no flux elsewhere, and in `Y` let `x`
have matter without deviation, `δ_v = 0`. If `a C_F |X ∩ S| + a min(C_F, δ₀) ≤ M`, then `x'` has the
same representations and deviations as `x`, or

`a Σ_{e ∈ X} (C(x'_e) - C(x_e)) + M Σ_{v ∈ Y} (δ_v(x') - δ_v(x)) ≥ a min(C_F, δ₀)`.

The states of the matter without deviation are invariant under the centre, and `δ_v ≥ 1` for the
others. -/
theorem exists_stringGap (hN : 2 ≤ N) (hb : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hlb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
      (fun x ↦ C x.1) o (fundamentalCasimir (Fin N))) (hz₀ : D₀ z₀ = rootN N • 1) {A : ι}
    (hA : (mulVecRepresentation D₀).Equiv (mulVecRepresentation (R.rep A)))
    (hCA : C A = fundamentalCasimir (Fin N)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {D L : ℕ} [NeZero L] {m : Type*} {Mm : Type*} [AddCommGroup Mm]
      [Module ℂ Mm] {bm : Module.Basis m ℂ Mm}
      {matter : (Fin D → ZMod L) → Matter D₀ (Module.End ℂ Mm)}
      (_ : ∀ g, IsAdjoint b (leftHom D₀ g) (leftHom D₀ g⁻¹))
      (_ : ∀ g, IsAdjoint b (rightHom D₀ g) (rightHom D₀ g⁻¹))
      (_ : ∀ v, IsUnitaryMatter bm (matter v))
      {χ : (Fin D → ZMod L) → m → ℂ}
      (_ : ∀ v ν, ((matter v).charge z₀).val (bm ν) = χ v ν • bm ν)
      {dev : (Fin D → ZMod L) → m → ℝ} (_ : ∀ v ν, dev v ν = 0 ∧ χ v ν = 1 ∨ 1 ≤ dev v ν)
      {x₀ : Fin D → ZMod L} {i₀ : Fin D} {r : ℕ} (_ : 2 * r < L)
      {ψ ψ' : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) ((Σ J, d J × d J) × m)}
      {s : (Fin D → ZMod L) → ℂ}
      (_ : ∀ v, gaugeL2 b bm (hypercubicTorus L D) matter (Pi.mulSingle v z₀) ψ = s v • ψ)
      (_ : ∀ v, gaugeL2 b bm (hypercubicTorus L D) matter (Pi.mulSingle v z₀) ψ' = s v • ψ')
      {x x' : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) → (Σ J, d J × d J) × m}
      (_ : ψ x ≠ 0) (_ : ψ' x' ≠ 0) {X : Finset ((Fin D → ZMod L) × Fin D)}
      {Y : Finset (Fin D → ZMod L)}
      (_ : ∀ e ∈ X, TorusString.OnString x₀ i₀ r e → (x (.inl e)).1.1 = A)
      (_ : ∀ e ∈ X, ¬ TorusString.OnString x₀ i₀ r e → (x (.inl e)).1.1 = o.1)
      (_ : ∀ e ∉ X, (x' (.inl e)).1.1 = (x (.inl e)).1.1) (_ : ∀ v ∈ Y, dev v (x (.inr v)).2 = 0)
      (_ : ∀ v ∉ Y, (x' (.inr v)).2 = (x (.inr v)).2) {a M : ℝ} (_ : 0 < a)
      (_ : a * fundamentalCasimir (Fin N) * (open scoped Classical in
        #{e ∈ X | TorusString.OnString x₀ i₀ r e}) + a * min (fundamentalCasimir (Fin N)) δ₀ ≤ M),
      ((∀ e, (x' (.inl e)).1.1 = (x (.inl e)).1.1) ∧
          ∀ v, dev v (x' (.inr v)).2 = dev v (x (.inr v)).2) ∨
        a * min (fundamentalCasimir (Fin N)) δ₀ ≤
          a * ∑ e ∈ X, (C (x' (.inl e)).1.1 - C (x (.inl e)).1.1) +
            M * ∑ v ∈ Y, (dev v (x' (.inr v)).2 - dev v (x (.inr v)).2) := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  set cF := fundamentalCasimir (Fin N) with hcF
  have hcF0 : 0 < cF := fundamentalCasimir_pos
  obtain ⟨δ₀, hδ₀, hgap⟩ := exists_second_gap R hlb cF
  choose u hu using exists_unit_centre R hz₀
  -- the labels
  have hne : ∀ J : ι, ∃ a : d J, True := fun J ↦ by
    obtain ⟨a⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
    exact ⟨a, trivial⟩
  have hCo : C o.1 = 0 := hlb.ev_vacuum
  have hCJ : ∀ J ≠ o.1, cF ≤ C J := fun J hJ ↦ by
    obtain ⟨a, -⟩ := hne J
    exact hlb.le_ev ⟨J, a, a⟩ fun h ↦ hJ (congrArg Sigma.fst h)
  have hnn : ∀ J, 0 ≤ C J := fun J ↦ by
    by_cases h : J = o.1
    · rw [h, hCo]
    · exact hcF0.le.trans (hCJ J h)
  have huo : u o.1 = 1 := by
    have h1 := (isTrivialIrrep_of_eq_algebraMap hb (o := o) hlb.vacuum).rep_eq z₀
    rw [hu] at h1
    have h2 := congrFun (congrFun h1 o.2.1) o.2.1
    simpa using h2
  have huA : (u A : ℂ) = rootN N := by
    obtain ⟨a, -⟩ := hne A
    have h1 := LinearMap.congr_fun (hA.toIntertwiningMap.isIntertwining' z₀)
      (hA.toLinearEquiv.symm (Pi.single a 1))
    change hA.toLinearEquiv (D₀ z₀ *ᵥ _) = R.rep A z₀ *ᵥ hA.toLinearEquiv _ at h1
    rw [hz₀, hu, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
      map_smul, LinearEquiv.apply_symm_apply] at h1
    have h2 := congrFun h1 a
    simpa using h2.symm
  have huA1 : u A ≠ 1 := fun h ↦ by
    rw [h, Units.val_one] at huA
    exact (isPrimitiveRoot_rootN (N := N)).ne_one (by omega) huA.symm
  have hstar : ∀ J, star (u J : ℂ) = ((u J)⁻¹ : ℂˣ) := fun J ↦ by
    obtain ⟨a, -⟩ := hne J
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 (R.unitary J z₀)) a) a
    rw [hu, star_smul, star_one, smul_mul_smul_comm, one_mul] at h1
    rw [Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_left (by simpa using h1)
  have huniq : ∀ J, Additive.ofMul (u J) = Additive.ofMul (u A) → J ≠ A → cF + δ₀ ≤ C J :=
    fun J hJ hJA ↦ by
      have h1 : u J = u A := hJ
      refine hgap J ((hCJ J fun h ↦ huA1 (by rw [← h1, h, huo])).lt_of_ne fun h ↦ hJA ?_)
      refine eq_fundamental_of_casimir_eq hN hb hT hlb.casimir_eq hA h.symm hz₀ ?_
      rw [hu, h1, huA]
  refine ⟨δ₀, hδ₀, fun {D L} _ {m Mm} _ _ {bm matter} hl hr hM {χ} hχ {dev} hdev {x₀ i₀ r} hr'
    {ψ ψ' s} hψ hψ' {x x'} hx hx' {X Y} hXA hXo hX hY hYx {a M} ha haM ↦ ?_⟩
  have hmin : 0 < min cF δ₀ := lt_min hcF0 hδ₀
  have hdev0 : ∀ v ν, 0 ≤ dev v ν := fun v ν ↦ by
    rcases hdev v ν with h | h
    · exact h.1.ge
    · linarith
  have hM0 : 0 ≤ M := le_trans (by positivity) haM
  by_cases hd : ∃ v ∈ Y, 1 ≤ dev v (x' (.inr v)).2
  · -- a vertex with matter
    right
    obtain ⟨v, hv, h1⟩ := hd
    have h2 : 1 ≤ ∑ v ∈ Y, (dev v (x' (.inr v)).2 - dev v (x (.inr v)).2) := by
      rw [sum_congr rfl fun v hv ↦ by rw [hY v hv, sub_zero]]
      exact h1.trans (single_le_sum (f := fun v ↦ dev v (x' (.inr v)).2)
        (fun v _ ↦ hdev0 _ _) hv)
    have h3 : -(cF * #{e ∈ X | TorusString.OnString x₀ i₀ r e}) ≤
        ∑ e ∈ X, (C (x' (.inl e)).1.1 - C (x (.inl e)).1.1) := by
      have h4 : ∑ e ∈ X, C (x (.inl e)).1.1 =
          cF * #{e ∈ X | TorusString.OnString x₀ i₀ r e} := by
        rw [sum_congr rfl fun e he ↦ (by
          split_ifs with h
          · rw [hXA e he h, hCA]
          · rw [hXo e he h, hCo] :
            C (x (.inl e)).1.1 = if TorusString.OnString x₀ i₀ r e then cF else 0), ← sum_filter,
          sum_const, nsmul_eq_mul, mul_comm]
      rw [sum_sub_distrib, h4]
      linarith [sum_nonneg fun e (_ : e ∈ X) ↦ hnn (x' (.inl e)).1.1]
    have h5 := mul_le_mul_of_nonneg_left h2 hM0
    have h6 := mul_le_mul_of_nonneg_left h3 ha.le
    linarith
  push Not at hd
  -- the matter has the same central charge
  have hY' : ∀ v ∈ Y, dev v (x' (.inr v)).2 = 0 ∧ χ v (x' (.inr v)).2 = 1 := fun v hv ↦
    (hdev v _).resolve_right (not_le.2 (hd v hv))
  have hYχ : ∀ v ∈ Y, χ v (x (.inr v)).2 = 1 := fun v hv ↦
    ((hdev v _).resolve_right fun h ↦ by linarith [hY v hv]).2
  have hχeq : ∀ v, χ v (x' (.inr v)).2 = χ v (x (.inr v)).2 := fun v ↦ by
    by_cases hv : v ∈ Y
    · rw [(hY' v hv).2, hYχ v hv]
    · rw [hYx v hv]
  have hχ0 : ∀ v ν, χ v ν ≠ 0 := fun v ν h ↦ by
    have h1 := hχ v ν
    rw [h, zero_smul] at h1
    have h2 : ((matter v).charge z₀⁻¹).val (((matter v).charge z₀).val (bm ν)) = bm ν := by
      rw [← mul_apply_eq_comp, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [h1, map_zero] at h2
    exact bm.ne_zero ν h2.symm
  have hu' : ∀ J, R.rep J z₀ = (fun J ↦ (u J : ℂ)) J • 1 := hu
  have hdiv : ∀ v, TorusString.div (fun e ↦ Additive.ofMul (u (x' (.inl e)).1.1) -
      Additive.ofMul (u (x (.inl e)).1.1)) v = 0 := fun v ↦ by
    have h1 := centrePhase_eq_of_ne_zero (Λ := hypercubicTorus L D) hu' hl hr hM hχ hb (hψ v) hx
    have h2 := centrePhase_eq_of_ne_zero (Λ := hypercubicTorus L D) hu' hl hr hM hχ hb (hψ' v) hx'
    rw [← h1, centrePhase, centrePhase, hχeq] at h2
    have h3 := mul_right_cancel₀ (hχ0 v _) h2
    rw [prod_ite_torus v (fun e ↦ u (x' (.inl e)).1.1) fun e ↦ hstar _,
      prod_ite_torus v (fun e ↦ u (x (.inl e)).1.1) fun e ↦ hstar _] at h3
    have h4 : TorusString.div (fun e ↦ Additive.ofMul (u (x' (.inl e)).1.1)) v =
        TorusString.div (fun e ↦ Additive.ofMul (u (x (.inl e)).1.1)) v :=
      Additive.toMul.injective (Units.ext h3)
    rw [← sub_eq_zero, TorusString.div, TorusString.div, ← sum_sub_distrib] at h4
    rw [TorusString.div, ← h4]
    exact sum_congr rfl fun i _ ↦ by abel
  rcases TorusString.eq_or_le_sum (κ := fun J ↦ Additive.ofMul (u J)) (c := C) (O := o.1) (F := A)
    hCo hCA hcF0 hCJ (congrArg Additive.ofMul huo) (fun h ↦ huA1 h) huniq hr'
    (lam := fun e ↦ (x (.inl e)).1.1) (lam' := fun e ↦ (x' (.inl e)).1.1) hXA hXo hX hdiv with h | h
  · left
    refine ⟨fun e ↦ congrFun h e, fun v ↦ ?_⟩
    by_cases hv : v ∈ Y
    · rw [(hY' v hv).1, hY v hv]
    · rw [hYx v hv]
  · right
    have h1 : ∑ v ∈ Y, (dev v (x' (.inr v)).2 - dev v (x (.inr v)).2) = 0 :=
      sum_eq_zero fun v hv ↦ by rw [(hY' v hv).1, hY v hv, sub_zero]
    rw [h1, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left h ha.le

end YangMills

end LGT

end
