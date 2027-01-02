/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeTerms
import LGTLean.Models.YangMills.GaugeProductSymmetry
import LGTLean.Realization.FermionInvariant

/-!
# Staggered quarks on a torus with couplings in a cube only

Quarks at half filling on a torus of even period `L`, with the energies `d` of the electric flux, of
the quarks on one sublattice and of the holes on the other, and with plaquettes and hops of size at
most `θ`. The hypothesis of this file is `LGT.YangMills.MatterSites.HasSectorGap`: for all tori and
all such couplings there is a ground state on the neutral gauge-invariant states with the gap `m`.
Zero couplings are included, so that the couplings can be switched off outside a cube.

* `LGT.YangMills.MatterSites.isSector_neutral`: the projection on the neutral gauge-invariant states
  commutes with the energies, and `LGT.YangMills.MatterSites.IsQuarkSector.commute_latticeTerm` with
  the couplings.
* `LGT.YangMills.MatterSites.IsQuarkSector.exists_cubeState`: **with couplings in a cube only, the
  ground state is the extension of a state of the cube by the state without energy**, if the
  couplings are small compared with the gap.
* `LGT.YangMills.MatterSites.IsQuarkSector.exists_eq_smul_cubeState`: **this state of the cube does
  not depend on the torus**, up to a phase.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

open LocalNet UniformTrotter

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

/-! ### The energies of the sites -/

section Energy

variable {V E V' E' κ n : Type*} [Fintype n] {o : κ} {e : κ → ℝ} {s : V → Bool} {M J : ℝ}

/-- **The energy of a site**: `e(k)` for the flux on a link, `M` for every quark at a vertex with
`s = 0` and every hole at one with `s = 1`, and `J` for an idle factor that is not idle. -/
def siteEnergies (o : κ) (e : κ → ℝ) (s : V → Bool) (M J : ℝ) : E ⊕ V → κ × Finset n → ℝ := by
  classical
  exact Sum.elim (fun _ a ↦ e a.1 + if a.2 = ∅ then 0 else J) fun v a ↦
    (if s v then M * (Fintype.card n - a.2.card) else M * a.2.card) + if a.1 = o then 0 else J

/-- The state without energy. -/
theorem siteEnergies_vacuum (he : e o = 0) (c : E ⊕ V) :
    siteEnergies o e s M J c (staggeredVacuum n E o s c) = 0 := by
  classical
  rcases c with l | v
  · change e o + (if (∅ : Finset n) = ∅ then 0 else J) = 0
    rw [he, ite_eq_left rfl, add_zero]
  · change (if s v then M * (Fintype.card n - ((fill n (s v || false)).card : ℝ))
      else M * (fill n (s v || false)).card) + (if o = o then 0 else J) = 0
    rw [ite_eq_left rfl, add_zero]
    cases h : s v <;> simp [fill]

theorem siteEnergies_nonneg (he : ∀ k, 0 ≤ e k) (hM : 0 ≤ M) (hJ : 0 ≤ J) (c : E ⊕ V)
    (a : κ × Finset n) : 0 ≤ siteEnergies o e s M J c a := by
  classical
  rcases c with l | v
  · change 0 ≤ e a.1 + if a.2 = ∅ then 0 else J
    have := he a.1
    split_ifs <;> linarith
  · change 0 ≤ (if s v then M * (Fintype.card n - (a.2.card : ℝ)) else M * a.2.card) +
      if a.1 = o then 0 else J
    have h1 : (a.2.card : ℝ) ≤ Fintype.card n := by exact_mod_cast a.2.card_le_univ
    have h2 : 0 ≤ M * (Fintype.card n - (a.2.card : ℝ)) := mul_nonneg hM (by linarith)
    have h3 : 0 ≤ M * (a.2.card : ℝ) := by positivity
    split_ifs <;> linarith

theorem siteEnergies_inl_congr {l : E} {a a' : κ × Finset n} (h : e a'.1 = e a.1)
    (h' : a'.2 = a.2) : siteEnergies (V := V) o e s M J (.inl l) a' =
      siteEnergies o e s M J (.inl l) a := by
  obtain ⟨k, S⟩ := a
  obtain ⟨k', S'⟩ := a'
  obtain rfl : S' = S := h'
  simp only [siteEnergies, Sum.elim_inl]
  rw [show e k' = e k from h]

theorem siteEnergies_inr_congr {v : V} {a a' : κ × Finset n} (h : a'.1 = a.1)
    (h' : a'.2.card = a.2.card) : siteEnergies (E := E) o e s M J (.inr v) a' =
      siteEnergies (E := E) o e s M J (.inr v) a := by
  obtain ⟨k, S⟩ := a
  obtain ⟨k', S'⟩ := a'
  obtain rfl : k' = k := h
  simp only [siteEnergies, Sum.elim_inr]
  rw [show S'.card = S.card from h']

/-- The energies of a part of the lattice. -/
theorem siteEnergies_siteEmb {iV : V' ↪ V} {iE : E' ↪ E} {s' : V' → Bool}
    (hs : ∀ v, s (iV v) = s' v) (c : E' ⊕ V') (a : κ × Finset n) :
    siteEnergies o e s M J (siteEmb iV iE c) a = siteEnergies o e s' M J c a := by
  classical
  rcases c with l | v
  · rfl
  · change (if s (iV v) then _ else _) + _ = (if s' v then _ else _) + _
    rw [hs]

/-- **The energy of an extended configuration** is that of the configuration of the part. -/
theorem sum_siteEnergies_extend [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] {iV : V' ↪ V}
    {iE : E' ↪ E} {s' : V' → Bool} (hs : ∀ v, s (iV v) = s' v) (he : e o = 0)
    (z : E' ⊕ V' → κ × Finset n) :
    ∑ c, siteEnergies o e s M J c (extendStaggered n o iV iE s z c) =
      ∑ c, siteEnergies o e s' M J c (z c) := by
  refine (Fintype.sum_of_injective (siteEmb iV iE) (siteEmb iV iE).injective _ _
    (fun c hc ↦ ?_) fun c ↦ ?_).symm
  · rw [extendStaggered, extendEmb_apply_of_notMem _ _ _ hc, siteEnergies_vacuum he]
  · rw [extendStaggered, extendEmb_apply, siteEnergies_siteEmb hs]

end Energy

/-! ### The sector -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ}

section Finite

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {s : V → Bool} {u : E ⊕ V → κ × Finset n → ℝ}

theorem isClosed_neutralSubspace :
    IsClosed (neutralSubspace b Λ o s : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := by
  have hev : ∀ x, Continuous fun ψ : ConfigL2 (E ⊕ V) (κ × Finset n) ↦ ψ x := fun x ↦
    (lp.evalCLM (E := fun _ : E ⊕ V → κ × Finset n ↦ ℂ) (p := 2) ℂ x).continuous
  have h1 : (neutralSubspace b Λ o s : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) =
      ((⋂ g, {ψ | gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g ψ = ψ}) ∩
        ⋂ (x) (c) (_ : idleValue o ∅ c x ≠ 1), {ψ | ψ x = 0}) ∩
          ⋂ (x) (_ : totalNumber Finset.card x ≠ vacuumQuarks n s), {ψ | ψ x = 0} := by
    ext ψ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [h1]
  exact ((isClosed_iInter fun g ↦
    isClosed_eq (ContinuousLinearMap.continuous _) continuous_id).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hev x) continuous_const)).inter
        (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_eq (hev x) continuous_const)

instance : CompleteSpace (neutralSubspace b Λ o s (n := n)) :=
  isClosed_neutralSubspace.completeSpace_coe

/-- **The projection on the neutral gauge-invariant states.** -/
def neutralProj (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) (o : κ) (s : V → Bool) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  (neutralSubspace b Λ o s).starProjection

theorem neutralProj_apply_eq_iff {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)} :
    neutralProj b Λ o s ψ = ψ ↔ ψ ∈ neutralSubspace b Λ o s :=
  Submodule.starProjection_eq_self_iff

/-- The state without energy is gauge invariant and neutral. -/
theorem ketL2_staggeredVacuum_mem (hdet : ∀ g, (D g).det = 1)
    (ho : ∃ r, b o = algebraMap ℂ (Space D) r)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    (ketL2 (staggeredVacuum n E o s) : ConfigL2 (E ⊕ V) (κ × Finset n)) ∈
      neutralSubspace b Λ o s := by
  classical
  refine ⟨⟨fun g ↦ ?_, fun x c hc ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [← siteGauge_univ, siteGauge_def, ← toL2_configBasisL2,
      extendL2_toL2 (isL2Bounded_siteProduct (isAdjoint_gaugeFactor hl hr
        (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary g)
          (gaugeFactor_inv_mul g) _),
      siteProduct_basis_of_fixed fun c ↦ gaugeFactor_apply_staggeredVacuum hdet ho g c]
  · rw [ketL2_apply]
    refine ite_eq_right ?_
    rintro rfl
    refine hc ?_
    rcases c with l | v
    · change @ite ℂ ((∅ : Finset n) = ∅) (Classical.propDecidable _) 1 (-1) = 1
      exact ite_eq_left rfl
    · change @ite ℂ (o = o) (Classical.propDecidable _) 1 (-1) = 1
      exact ite_eq_left rfl
  · rw [ketL2_apply]
    refine ite_eq_right ?_
    rintro rfl
    exact hx (totalNumber_fillingState _)

/-- **An operator that commutes with the gauge transformations and conserves the labels** preserves
the neutral gauge-invariant states. -/
theorem commute_neutralProj {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)}
    (h : ∀ ψ ∈ neutralSubspace b Λ o s, A ψ ∈ neutralSubspace b Λ o s)
    (h' : ∀ ψ ∈ neutralSubspace b Λ o s, star A ψ ∈ neutralSubspace b Λ o s) :
    Commute (neutralProj b Λ o s) A := commute_starProjection_of_mapsTo h h'

/-- **The projection commutes with the evolution of the energies of the sites**, if the gauge
transformations conserve them. -/
theorem isSector_neutral (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hu : ∀ g c a a', (b.tensorProduct (FermionFock.basis n)).repr
      (gaugeFactor Λ (fun _ : V ↦ FermionFock.matter D) g c
        (b.tensorProduct (FermionFock.basis n) a)) a' ≠ 0 → u c a' = u c a) :
    IsSector (neutralProj b Λ o s) fun x ↦ ∑ c, u c (x c) where
  isSelfAdjoint := isSelfAdjoint_starProjection _
  mul_self := (neutralSubspace b Λ o s).isIdempotentElem_starProjection
  commute_phase t := by
    have key : ∀ t, ∀ ψ ∈ neutralSubspace b Λ o s,
        phase (fun x ↦ ∑ c, u c (x c)) t ψ ∈ neutralSubspace b Λ o s := by
      rintro t ψ ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨fun g ↦ ?_, fun x c hc ↦ by rw [phase_apply, h2 x c hc, mul_zero]⟩,
        fun x hx ↦ by rw [phase_apply, h3 x hx, mul_zero]⟩
      have h4 : phase (fun x ↦ ∑ c, u c (x c)) t ∈ Subalgebra.centralizer ℂ
          {gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g} := by
        refine phase_mem (fun θ hθ ↦ (Subalgebra.mem_centralizer_iff ℂ).2 ?_) t
        rintro _ rfl
        refine (commute_mulOp_of_eq (fun x y hxy ↦ ?_) θ hθ).eq.symm
        rw [← siteGauge_univ, siteGauge, extendL2_ketL2_apply (isL2Bounded_siteProduct
          (isAdjoint_gaugeFactor hl hr
            (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary g)
              (gaugeFactor_inv_mul g) _)] at hxy
        exact Finset.sum_congr rfl fun c _ ↦ eq_of_siteProduct_ne_zero (f := u) (hu g) hxy c
      have h5 := DFunLike.congr_fun ((Subalgebra.mem_centralizer_iff ℂ).1 h4 _ rfl) ψ
      rw [mul_apply_eq_comp, mul_apply_eq_comp, h1] at h5
      exact h5
    have h6 : neutralProj b Λ o s * phase (fun x ↦ ∑ c, u c (x c)) t =
        phase (fun x ↦ ∑ c, u c (x c)) t * neutralProj b Λ o s := by
      refine commute_starProjection_of_mapsTo (key t) fun ψ hψ ↦ ?_
      have h7 : star (phase (fun x : E ⊕ V → κ × Finset n ↦ ∑ c, u c (x c)) t) =
          phase (fun x ↦ ∑ c, u c (x c)) (-t) := by
        symm
        refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun φ χ ↦ ?_
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
        refine tsum_congr fun x ↦ ?_
        rw [phase_apply, phase_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul,
          ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        ring_nf
      rw [h7]
      exact key (-t) ψ hψ
    exact h6

/-- The couplings of a finite lattice preserve the neutral gauge-invariant states. -/
theorem quarkTerm_mem_neutralSubspace {P : Type*} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
    {t : E → ℂ} (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (r : V ↪ ℕ) (i : P ⊕ E) {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ neutralSubspace b Λ o s) :
    quarkTerm b Λ plaq β t r i ψ ∈ neutralSubspace b Λ o s := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hψ
  refine ⟨⟨fun g ↦ ?_, fun x c hc ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have h4 := DFunLike.congr_fun ((MatterLattice.isFermionMatter_fock_lattice (V := V)
      hU).commute_gaugeL2 hUl (Λ := Λ) (plaq := plaq) (β := β) (t := t) r hl hr g i).eq ψ
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h1] at h4
    exact h4
  · exact apply_eq_zero_of_label (f := idleValue o ∅ c)
      (fun x z h ↦ idleValue_eq_of_quarkTerm_ne_zero hU hUl r h c) (fun z hz ↦ h2 z c hz) hc
  · exact apply_eq_zero_of_label (fun x z h ↦ fermionCount_of_quarkTerm_ne_zero hU r hUl i h) h3 hx

end Finite

/-! ### Couplings on a torus -/

section Torus

variable {d L k : ℕ} {e : κ → ℝ} {M J θ m : ℝ}

variable (b) in
/-- **The ground state at half filling has a gap `m`** on the neutral gauge-invariant states, for
every torus of even period at least three, every numbering of the vertices and all plaquettes and
hops of size at most `θ`, zero included. -/
def HasSectorGap (d : ℕ) (o : κ) (e : κ → ℝ) (M J θ m : ℝ) : Prop :=
  ∀ {L : ℕ} [NeZero L], 3 ≤ L → ∀ (hL : 2 ∣ L) (c : ZMod 2) (r : (Fin d → ZMod L) ↪ ℕ)
    (β : PlaquetteIndex L d → ℂ) (t : (Fin d → ZMod L) × Fin d → ℂ), (∀ p, ‖β p‖ ≤ θ) →
      (∀ l, ‖t l‖ ≤ θ) → ∃ Ω E, IsSectorGroundState
        (neutralProj b (hypercubicTorus L d) o (staggering hL c))
        (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
        (∑ i, latticeTerm b L d r β t i) Ω E m

/-- A term without coupling vanishes, and a term depends on its own coupling only. -/
theorem latticeTerm_restrict (r : (Fin d → ZMod L) ↪ ℕ) (β : PlaquetteIndex L d → ℂ)
    (t : (Fin d → ZMod L) × Fin d → ℂ) (F : Finset (TorusTerm L d)) (i : TorusTerm L d) :
    latticeTerm b L d r (fun p ↦ if .inl p ∈ F then β p else 0)
      (fun l ↦ if .inr l ∈ F then t l else 0) i =
        if i ∈ F then latticeTerm b L d r β t i else 0 := by
  have h0 : extendL2 (configBasisL2 (TorusSite L d) (κ × Finset n))
      (0 : Module.End ℂ ((TorusSite L d → κ × Finset n) →₀ ℂ)) = 0 := by
    have h1 := extendL2_smul (b := configBasisL2 (TorusSite L d) (κ × Finset n)) (A := 1) .one 0
    rwa [zero_smul, zero_smul] at h1
  rw [latticeTerm, latticeTerm, stringCoupling, stringCoupling]
  have h2 : Sum.elim (fun p ↦ if (.inl p : TorusTerm L d) ∈ F then β p else 0)
      (fun l ↦ if (.inr l : TorusTerm L d) ∈ F then t l else 0) i =
        if i ∈ F then Sum.elim β t i else 0 := by rcases i with p | l <;> rfl
  rw [h2]
  split_ifs with h
  · rfl
  · rw [hermitianTerm, star_zero, zero_smul, zero_smul, add_zero, h0]

section Interaction

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))

/-- **The couplings on a torus or on `ℤ^d`** as an interaction in the net of the even operators. -/
def torusInteraction (r : (Fin d → ZMod L) ↪ ℕ) (β : PlaquetteIndex L d → ℂ)
    (t : (Fin d → ZMod L) × Fin d → ℂ) :
    (stringNet (isOddOrder_vertexStrings (E := (Fin d → ZMod L) × Fin d) (κ := κ)
      (mem_rankStrings_iff_notMem r) (fockSign (Fin d → ZMod L) n) ∅)).Interaction
        (latticeSites L d) :=
  ⟨latticeTerm b L d r β t, latticeTerm_mem_stringRegion hU hUl⟩

theorem torusInteraction_term (r : (Fin d → ZMod L) ↪ ℕ) (β : PlaquetteIndex L d → ℂ)
    (t : (Fin d → ZMod L) × Fin d → ℂ) (i : TorusTerm L d) :
    (torusInteraction (d := d) hU hUl r β t).term i = latticeTerm b L d r β t i := rfl

/-- With the couplings of a set of terms only the sum is the interaction of these terms. -/
theorem sum_latticeTerm_restrict [NeZero L] (r : (Fin d → ZMod L) ↪ ℕ)
    (β : PlaquetteIndex L d → ℂ) (t : (Fin d → ZMod L) × Fin d → ℂ) (F : Finset (TorusTerm L d)) :
    ∑ i, latticeTerm b L d r (fun p ↦ if .inl p ∈ F then β p else 0)
      (fun l ↦ if .inr l ∈ F then t l else 0) i =
        (torusInteraction (d := d) hU hUl r β t).hamiltonianOn F := by
  rw [Interaction.hamiltonianOn, Finset.sum_congr rfl fun i _ ↦ latticeTerm_restrict r β t F i,
    Finset.sum_ite_mem, Finset.univ_inter]
  rfl

/-- The couplings are uniformly bounded, with constants that do not depend on the torus. -/
theorem isUniform_torusInteraction (hθ : 0 ≤ θ) (r : (Fin d → ZMod L) ↪ ℕ)
    {β : PlaquetteIndex L d → ℂ} {t : (Fin d → ZMod L) × Fin d → ℂ} (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ l, ‖t l‖ ≤ θ) : (torusInteraction (d := d) hU hUl r β t).IsUniform (termDegree d) 4
      (2 * θ * Fintype.card n) where
  isSelfAdjoint_term := isSelfAdjoint_latticeTerm hU hUl
  bound_nonneg := by positivity
  norm_term_le := norm_latticeTerm_le hU hUl hβ ht
  finite_setOf_mem := finite_latticeSites
  ncard_le := ncard_latticeSites_le
  card_le := card_latticeSites_le

end Interaction

variable [NeZero L]

variable (b) in
/-- The data of the energies, of the gauge transformations and of the couplings that are used for
quarks at half filling. -/
structure IsQuarkSector (d : ℕ) (f : κ → ℕ) (o : κ) (e : κ → ℝ) (M J θ m : ℝ) : Prop where
  /-- The representation has determinant one. -/
  det : ∀ g, (D g).det = 1
  /-- It is unitary. -/
  unitary : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ
  /-- The state `o` of a link is the constant function. -/
  constant : ∃ r, b o = algebraMap ℂ (Space D) r
  /-- The left translations are unitary. -/
  left : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹)
  /-- The right translations are unitary. -/
  right : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)
  /-- The link operators are bounded. -/
  link : IsUnitaryLink b f (linkU D) (linkUrev D)
  /-- The flux energy is conserved by the translations. -/
  energy_eq : ∀ g h k k', b.repr ((leftHom D g * rightHom D h) (b k)) k' ≠ 0 → e k' = e k
  /-- The flux energy is not negative. -/
  energy_nonneg : ∀ k, 0 ≤ e k
  /-- The state without flux has no energy. -/
  energy_vacuum : e o = 0
  /-- The mass is not negative. -/
  mass_nonneg : 0 ≤ M
  /-- The energy of the idle factors is not negative. -/
  idle_nonneg : 0 ≤ J
  /-- The bound of the couplings is not negative. -/
  coupling_nonneg : 0 ≤ θ
  /-- The gap. -/
  gap_pos : 0 < m
  /-- The couplings are small compared with the gap. -/
  small : 4 * (2 * θ * Fintype.card n) ≤ m
  /-- The gap at all couplings up to `θ`. -/
  gap : HasSectorGap b d o e M J θ m

namespace IsQuarkSector

variable (H : IsQuarkSector b d f o e M J θ m)
include H

/-- The factors of a gauge transformation conserve the energies of the sites. -/
theorem siteEnergies_eq {V E : Type*} {Λ : Lattice V E} {s : V → Bool} (g : V → G) (c : E ⊕ V)
    (a a' : κ × Finset n) (h : (b.tensorProduct (FermionFock.basis n)).repr
      (gaugeFactor Λ (fun _ : V ↦ FermionFock.matter D) g c
        (b.tensorProduct (FermionFock.basis n) a)) a' ≠ 0) :
    siteEnergies o e s M J c a' = siteEnergies o e s M J c a := by
  classical
  rcases c with l | v
  · have h1 := gaugeMatrices_inl (b := b) (bm := FermionFock.basis n) (Λ := Λ)
      (matter := fun _ : V ↦ FermionFock.matter D) g l a' a
    have h2 : gaugeMatrices b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g
        (.inl l) a' a ≠ 0 := h
    rw [h1] at h2
    have h3 := right_ne_zero_of_mul h2
    rw [(FermionFock.basis n).repr_self, Finsupp.single_apply] at h3
    have h4 : a.2 = a'.2 := (ite_ne_right_iff.1 h3).1
    exact siteEnergies_inl_congr (H.energy_eq _ _ _ _ (left_ne_zero_of_mul h2)) h4.symm
  · have h1 := gaugeMatrices_inr (b := b) (bm := FermionFock.basis n) (Λ := Λ)
      (matter := fun _ : V ↦ FermionFock.matter D) g v a' a
    have h2 : gaugeMatrices b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g
        (.inr v) a' a ≠ 0 := h
    rw [h1] at h2
    have h3 := left_ne_zero_of_mul h2
    rw [b.repr_self, Finsupp.single_apply] at h3
    have h4 : a.1 = a'.1 := (ite_ne_right_iff.1 h3).1
    have h5 : a'.2.card = a.2.card := by
      by_contra hne
      exact right_ne_zero_of_mul h2
        (FermionFock.repr_secondQ_basis_of_card_ne (D (g v)) (Ne.symm hne))
    exact siteEnergies_inr_congr h4.symm h5

theorem isSector (hL : 2 ∣ L) (c : ZMod 2) :
    IsSector (neutralProj b (hypercubicTorus L d) o (staggering hL c))
      fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c') :=
  isSector_neutral H.left H.right H.unitary H.siteEnergies_eq

theorem commute_latticeTerm (hL : 2 ∣ L) (c : ZMod 2) (r : (Fin d → ZMod L) ↪ ℕ)
    (β : PlaquetteIndex L d → ℂ) (t : (Fin d → ZMod L) × Fin d → ℂ) (i : TorusTerm L d) :
    Commute (neutralProj b (hypercubicTorus L d) o (staggering hL c))
      (latticeTerm b L d r β t i) := by
  have h1 : ∀ ψ ∈ neutralSubspace b (hypercubicTorus L d) o (staggering hL c),
      latticeTerm b L d r β t i ψ ∈ neutralSubspace b (hypercubicTorus L d) o (staggering hL c) :=
    fun ψ hψ ↦ by
      rw [latticeTerm_eq_quarkTerm]
      exact quarkTerm_mem_neutralSubspace H.left H.right H.unitary H.link r i hψ
  refine commute_neutralProj h1 ?_
  rwa [(isSelfAdjoint_latticeTerm H.unitary H.link i).star_eq]

/-- The ground states for all sets of couplings. -/
theorem exists_groundState (hL3 : 3 ≤ L) (hL : 2 ∣ L) (c : ZMod 2) (r : (Fin d → ZMod L) ↪ ℕ)
    {β : PlaquetteIndex L d → ℂ} {t : (Fin d → ZMod L) × Fin d → ℂ} (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ l, ‖t l‖ ≤ θ) (F : Finset (TorusTerm L d)) :
    ∃ Ω E, IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
      ((torusInteraction (d := d) H.unitary H.link r β t).hamiltonianOn F) Ω E m := by
  have h1 := H.gap hL3 hL c r (fun p ↦ if .inl p ∈ F then β p else 0)
    (fun l ↦ if .inr l ∈ F then t l else 0)
    (fun p ↦ by
      split_ifs
      exacts [hβ p, by rw [norm_zero]; exact H.coupling_nonneg])
    (fun l ↦ by
      split_ifs
      exacts [ht l, by rw [norm_zero]; exact H.coupling_nonneg])
  rwa [sum_latticeTerm_restrict H.unitary H.link] at h1

theorem sum_siteEnergies_nonneg (s : (Fin d → ZMod L) → Bool)
    (x : TorusSite L d → κ × Finset n) : 0 ≤ ∑ c, siteEnergies o e s M J c (x c) :=
  Finset.sum_nonneg fun c _ ↦
    siteEnergies_nonneg H.energy_nonneg H.mass_nonneg H.idle_nonneg c (x c)

/-- **Without couplings the ground state is the state without energy.** -/
theorem eq_zero_of_no_coupling (hL : 2 ∣ L) (c : ZMod 2)
    {Ω : ConfigL2 (TorusSite L d) (κ × Finset n)} {E : ℝ}
    (hΩ : IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c')) 0 Ω E m)
    {x : TorusSite L d → κ × Finset n}
    (hx : x ≠ staggeredVacuum n ((Fin d → ZMod L) × Fin d) o (staggering hL c)) : Ω x = 0 := by
  classical
  set y := staggeredVacuum n ((Fin d → ZMod L) × Fin d) o (staggering hL c) with hy
  have hE : 0 ≤ E := by
    obtain ⟨z, hz⟩ : ∃ z, Ω z ≠ 0 := by
      by_contra! h
      have h1 := hΩ.norm_eq_one
      rw [show Ω = 0 from lp.ext (funext h), norm_zero] at h1
      exact zero_ne_one h1
    have h1 := hΩ.eigen z
    rw [show (0 : ConfigL2 (TorusSite L d) (κ × Finset n) →L[ℂ]
      ConfigL2 (TorusSite L d) (κ × Finset n)) Ω z = 0 from rfl, add_zero] at h1
    have h2 := Complex.ofReal_injective (mul_right_cancel₀ hz h1)
    have h3 := H.sum_siteEnergies_nonneg (staggering hL c) z
    have h4 : ∑ c', siteEnergies o e (staggering hL c) M J c' (z c') = E := h2
    rwa [h4] at h3
  have hmem : ketL2 y ∈ neutralSubspace b (hypercubicTorus L d) o (staggering hL c) :=
    ketL2_staggeredVacuum_mem H.det H.constant H.left H.right H.unitary
  have h1 := hΩ.eq_smul_of_eigen (E' := 0) (neutralProj_apply_eq_iff.2 hmem) (fun z ↦ by
    rw [show (0 : ConfigL2 (TorusSite L d) (κ × Finset n) →L[ℂ]
      ConfigL2 (TorusSite L d) (κ × Finset n)) (ketL2 y) z = 0 from rfl, add_zero, ketL2_apply]
    by_cases hz : z = y
    · rw [hz, Finset.sum_eq_zero fun c' _ ↦ siteEnergies_vacuum H.energy_vacuum c']
    · rw [ite_eq_right hz, mul_zero, mul_zero]) (by linarith [H.gap_pos])
  have h2 := congrArg (fun φ : ConfigL2 (TorusSite L d) (κ × Finset n) ↦ φ x) h1
  have h3 := congrArg (fun φ : ConfigL2 (TorusSite L d) (κ × Finset n) ↦ φ y) h1
  simp only [ketL2_apply, ite_eq_right hx, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h2
  simp only [ketL2_apply, ite_true, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h3
  refine (mul_eq_zero.1 h2.symm).resolve_left fun h0 ↦ ?_
  rw [h0, zero_mul] at h3
  exact one_ne_zero h3

/-- The energies and the couplings of a cube in the torus. -/
theorem containsBox (h : CubeFits k L) (hL : 2 ∣ L) (c : ZMod 2) {r : (Fin d → ZMod L) ↪ ℕ}
    (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) (β : PlaquetteIndex L d → ℂ)
    (t : (Fin d → ZMod L) × Fin d → ℂ) :
    ContainsBox (extendStaggered n o (centredVertex h) (centredLink h) (staggering hL c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
      (fun z ↦ ∑ c', siteEnergies o e
        (fun x ↦ staggering (dvd_zero 2) c (centredVertex cubeFits_zero x)) M J c' (z c'))
      ((torusInteraction (d := d) H.unitary H.link r β t).hamiltonianOn
        (Finset.univ.map (cubeTerm h)))
      (∑ i, boxTerm b k d ((centredVertex h).trans r) (fun p ↦ β (centredPlaquette h p))
        (fun l ↦ t (centredLink h l)) i) where
  energy := sum_siteEnergies_extend (fun x ↦ staggering_centredVertex hL c h x) H.energy_vacuum
  apply φ := by
    rw [Interaction.hamiltonianOn, Finset.sum_map, _root_.sum_apply, _root_.sum_apply,
      map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (latticeTerm_extend H.unitary H.link hr h _ i).apply φ

/-- **With couplings in a cube only, the ground state on the torus is the extension of a state of
the cube.** -/
theorem exists_cubeState (hL3 : 3 ≤ L) (h : CubeFits k L) (hL : 2 ∣ L) (c : ZMod 2)
    {r : (Fin d → ZMod L) ↪ ℕ} (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w)
    {β : PlaquetteIndex L d → ℂ} {t : (Fin d → ZMod L) × Fin d → ℂ} (hβ : ∀ p, ‖β p‖ ≤ θ)
    (ht : ∀ l, ‖t l‖ ≤ θ) {Ω : ConfigL2 (TorusSite L d) (κ × Finset n)} {E : ℝ}
    (hΩ : IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
      ((torusInteraction (d := d) H.unitary H.link r β t).hamiltonianOn
        (Finset.univ.map (cubeTerm h))) Ω E m) :
    ∃ φ, embedL2 (extendStaggered n o (centredVertex h) (centredLink h) (staggering hL c)) φ =
      Ω := by
  classical
  set F : Finset (TorusTerm L d) := Finset.univ.map (cubeTerm h) with hF
  choose ψ E' hψ using H.exists_groundState hL3 hL c r hβ ht
  have hψ' : ∀ F', ∃ E, IsSectorGroundState (neutralProj b (hypercubicTorus L d) o
      (staggering hL c)) (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
        ((torusInteraction (d := d) H.unitary H.link r β t).hamiltonianOn F')
          (Function.update ψ F Ω F') E m := fun F' ↦ by
    by_cases h1 : F' = F
    · subst h1
      rw [Function.update_self]
      exact ⟨E, hΩ⟩
    · rw [Function.update_of_ne h1]
      exact ⟨E' F', hψ F'⟩
  have hU := isUniform_torusInteraction (d := d) H.unitary H.link H.coupling_nonneg r hβ ht
  have hcut : ∀ φ ∈ neutralSubspace b (hypercubicTorus L d) o (staggering hL c),
      cut (Set.range (extendStaggered n o (centredVertex h) (centredLink h) (staggering hL c))) φ ∈
        neutralSubspace b (hypercubicTorus L d) o (staggering hL c) := fun φ hφ ↦
    cut_mem_neutralSubspace H.det H.constant H.left H.right H.unitary (isSublattice_cube h) hφ
  have h1 := eq_zero_of_couplings_in_box
    (j := extendStaggered n o (centredVertex h) (centredLink h) (staggering hL c))
    (Φ := torusInteraction (d := d) H.unitary H.link r β t) (F := F) (H.isSector hL c)
    (H.commute_latticeTerm hL c r β t) (H.sum_siteEnergies_nonneg _) hψ' H.gap_pos
    hU.isSelfAdjoint_term hU.norm_term_le H.small
    (fun φ ↦ DFunLike.congr_fun (commute_starProjection_cut hcut).eq φ) (fun x hx ↦ ?_)
    (w := Function.extend (cubeTerm h) (boxTerm b k d ((centredVertex h).trans r)
      (fun p ↦ β (centredPlaquette h p)) fun l ↦ t (centredLink h l)) 0) fun i hi φ ↦ ?_
  · rw [Function.update_self] at h1
    exact exists_eq_embedL2 h1
  · obtain ⟨E₀, h2⟩ := hψ' ∅
    refine H.eq_zero_of_no_coupling hL c h2 fun h3 ↦ hx ⟨staggeredVacuum n _ o
      fun x ↦ staggering hL c (centredVertex h x), ?_⟩
    rw [h3]
    funext c'
    by_cases hc : ∃ a, cubeSite h a = c'
    · obtain ⟨a, rfl⟩ := hc
      rw [extendStaggered, extendEmb_apply]
      rcases a with l | v <;> rfl
    · exact extendEmb_apply_of_notMem _ _ _ hc
  · obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hi
    rw [(cubeTerm h).injective.extend_apply]
    exact (latticeTerm_extend H.unitary H.link hr h _ i').apply φ

end IsQuarkSector

/-- **The state of the cube does not depend on the torus**, up to a phase: two tori of even period
with the same couplings and the same numbering in the cube. -/
theorem IsQuarkSector.exists_eq_smul_cubeState (H : IsQuarkSector b d f o e M J θ m) {L' : ℕ}
    [NeZero L'] (h : CubeFits k L) (h' : CubeFits k L') (hL : 2 ∣ L) (hL' : 2 ∣ L') (c : ZMod 2)
    {r : (Fin d → ZMod L) ↪ ℕ} (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w)
    {r' : (Fin d → ZMod L') ↪ ℕ} (hr' : ∀ v w, cubeNorm v < cubeNorm w → r' v < r' w)
    (hrr : (centredVertex h).trans r = (centredVertex h').trans r')
    {β : PlaquetteIndex L d → ℂ} {t : (Fin d → ZMod L) × Fin d → ℂ}
    {β' : PlaquetteIndex L' d → ℂ} {t' : (Fin d → ZMod L') × Fin d → ℂ}
    (hβ : ∀ p, β (centredPlaquette h p) = β' (centredPlaquette h' p))
    (ht : ∀ l, t (centredLink h l) = t' (centredLink h' l))
    {φ φ' : ConfigL2 (CubeSite k d) (κ × Finset n)} {E E' : ℝ}
    (hφ : IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
      ((torusInteraction (d := d) H.unitary H.link r β t).hamiltonianOn
        (Finset.univ.map (cubeTerm h)))
      (embedL2 (extendStaggered n o (centredVertex h) (centredLink h) (staggering hL c)) φ) E m)
    (hφ' : IsSectorGroundState (neutralProj b (hypercubicTorus L' d) o (staggering hL' c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL' c) M J c' (x c'))
      ((torusInteraction (d := d) H.unitary H.link r' β' t').hamiltonianOn
        (Finset.univ.map (cubeTerm h')))
      (embedL2 (extendStaggered n o (centredVertex h') (centredLink h') (staggering hL' c)) φ')
        E' m) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ φ' = z • φ := by
  have h1 := H.containsBox h hL c hr β t
  have h2 := H.containsBox h' hL' c hr' β' t'
  rw [← hrr, ← funext hβ, ← funext ht] at h2
  refine exists_eq_smul_of_same_box H.gap_pos H.gap_pos hφ hφ' h1 h2 fun χ ↦ ?_
  rw [neutralProj_apply_eq_iff, neutralProj_apply_eq_iff,
    extend_mem_neutralSubspace_iff H.det H.constant H.left H.right H.unitary (isSublattice_cube h)
      (staggering_centredVertex hL c h),
    extend_mem_neutralSubspace_iff H.det H.constant H.left H.right H.unitary (isSublattice_cube h')
      (staggering_centredVertex hL' c h')]

end Torus

end MatterSites

end YangMills

end LGT

end
