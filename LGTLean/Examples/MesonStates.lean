/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkHoleEnergies
import LGTLean.Models.YangMills.MesonLink

/-!
# Mesons on the links: the unperturbed states

Staggered quarks of the mass `M` on a lattice with two sublattices, on the gauge-invariant states
with as many quarks as holes. Let `σ = a₀ C` be the energy of the flux of one quark on a link, and
let the energies be those of `LGT.YangMills.MatterSites.quarkHoleEnergy`, without plaquettes and
hopping terms.

* `LGT.YangMills.MatterSites.mesonState`: the state of a meson on the link `e`, the normalized
  `ψ†_x U_e ψ_y` on the state without energy. It has the energy `2 M + σ`.
* `LGT.YangMills.MatterSites.IsFreeModel.isUnperturbedBand_mesonState`: the state without energy
  and the mesons are all states with an energy below the least one of `4 σ` (closed flux), `2 N M`
  (a baryon and an antibaryon), `4 M + σ` (more quarks) and `2 M + 2 σ` (more flux).
* `LGT.YangMills.MatterSites.IsFreeModel.isSilent_mesonState`: the plaquettes and the hopping terms
  have no matrix elements between the mesons, since a hop changes the number of the quarks on the
  empty sublattice, and a plaquette leaves flux on another link.
-/

open Matrix ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

/-! ### A hop does not vanish -/

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {M : Type*}
  [AddCommGroup M] [Module ℂ M] [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] (S : GaugeSystem Λ D AL AM (Module.End ℂ M)) {τ : ∀ v, AM v}
  [LinearOrder V] [Fintype V]

/-- **The hop of a fermion from a filled to an empty vertex** does not give zero. -/
theorem fermionHopping_apply_ne_zero [Nonempty n] (hJ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (hL : ∀ e, (S.link e).IsInvertible) {x y : V}
    (p : Λ.Path x y) {Ω : M} (hΩ : Ω ≠ 0) (hx : ∀ a, S.jwAnnihilation τ x a Ω = 0)
    (hy : ∀ a, S.jwCreation τ y a Ω = 0) : S.fermionHopping τ p Ω ≠ 0 := by
  intro h0
  have h1 : S.fermionHopping τ p Ω = ∑ a, ∑ b, S.jwCreation τ x a
      (S.wilsonLine p a b (S.jwAnnihilation τ y b Ω)) := by
    simp only [fermionHopping, dotProduct, Matrix.mulVec, LinearMap.sum_apply, mul_apply_eq_comp,
      map_sum]
  -- the fermion at `x` is annihilated
  have h2 : ∀ a₀, ∑ b, S.wilsonLine p a₀ b (S.jwAnnihilation τ y b Ω) = 0 := fun a₀ ↦ by
    have h3 := congrArg (S.jwAnnihilation τ x a₀) h0
    rw [h1, map_zero, map_sum] at h3
    have h4 : ∀ a b, S.jwAnnihilation τ x a₀ (S.jwCreation τ x a
        (S.wilsonLine p a b (S.jwAnnihilation τ y b Ω))) =
          if a₀ = a then S.wilsonLine p a b (S.jwAnnihilation τ y b Ω) else 0 := fun a b ↦ by
      have h5 := DFunLike.congr_fun (S.jwAnnihilation_jwCreation hJ hc x x a₀ a)
        (S.wilsonLine p a b (S.jwAnnihilation τ y b Ω))
      have h6 : S.jwAnnihilation τ x a₀ (S.wilsonLine p a b (S.jwAnnihilation τ y b Ω)) = 0 := by
        have h7 := DFunLike.congr_fun (S.commute_wilsonLine_jwAnnihilation τ p a b x a₀).eq
          (S.jwAnnihilation τ y b Ω)
        have h8 := DFunLike.congr_fun (S.jwAnnihilation_anticomm hJ hc x y a₀ b) Ω
        simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply, hx, map_zero,
          add_zero] at h7 h8
        rw [← h7, h8, map_zero]
      simp only [LinearMap.add_apply, mul_apply_eq_comp, h6, map_zero, add_zero, true_and] at h5
      rw [h5]
      split_ifs <;> simp
    simp only [map_sum, h4] at h3
    rw [Finset.sum_comm] at h3
    simpa using h3
  -- the hole at `y` is filled
  have h3 : ∀ a b, S.wilsonLine p a b Ω = 0 := fun a₀ b₀ ↦ by
    have h4 := congrArg (S.jwCreation τ y b₀) (h2 a₀)
    rw [map_zero, map_sum] at h4
    have h5 : ∀ b, S.jwCreation τ y b₀ (S.wilsonLine p a₀ b (S.jwAnnihilation τ y b Ω)) =
        if b = b₀ then S.wilsonLine p a₀ b Ω else 0 := fun b ↦ by
      have h6 := DFunLike.congr_fun (S.commute_wilsonLine_jwCreation τ p a₀ b y b₀).eq
        (S.jwAnnihilation τ y b Ω)
      have h7 := DFunLike.congr_fun (S.jwAnnihilation_jwCreation hJ hc y y b b₀) Ω
      simp only [mul_apply_eq_comp, LinearMap.add_apply, hy, map_zero, zero_add, true_and] at h6 h7
      rw [← h6, h7]
      split_ifs <;> simp
    simpa [h5] using h4
  have h4 := S.wilsonLine_reverse_mul hL p
  obtain ⟨a⟩ := ‹Nonempty n›
  have h5 := DFunLike.congr_fun (congrFun (congrFun h4 a) a) Ω
  rw [Matrix.mul_apply, LinearMap.sum_apply, Matrix.one_apply_eq, one_apply_eq_self] at h5
  refine hΩ (h5.symm.trans (Finset.sum_eq_zero fun b _ ↦ ?_))
  rw [mul_apply_eq_comp, h3, map_zero]

end GaugeSystem

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji M : ℝ}
  {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ}

omit [Fintype V] [Fintype E] in
/-- An operator of the matter that annihilates the state of a vertex. -/
theorem matterAlg_basis_eq_zero {v : V} {y : E ⊕ V → κ × Finset n}
    {A : Module.End ℂ (FermionFock.Fock n)}
    (hA : A (FermionFock.basis n (y (.inr v)).2) = 0) :
    matterAlg E b (FermionFock.basis n) v A (configBasisL2 _ _ y) = 0 := by
  have h1 : (Module.End.lTensorAlgHom ℂ (FermionFock.Fock n) (Space D) A)
      (b.tensorProduct (FermionFock.basis n) (y (.inr v))) = 0 := by
    rw [Module.Basis.tensorProduct_apply']
    change _ ⊗ₜ[ℂ] A _ = _
    rw [hA, TensorProduct.tmul_zero]
  rw [matterAlg, AlgHom.comp_apply, siteAction_basis, h1, map_zero]

/-- **A hop from the state without energy does not vanish.** -/
theorem quarkTerm_hop_ne_zero [Nonempty n] (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (r : V ↪ ℕ) {e : E} (ht : t e ≠ 0) :
    quarkTerm b Λ plaq β t r (.inr e) (ketL2 (staggeredVacuum n E o s)) ≠ 0 := by
  let _ := rankOrder r
  have h := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hS := h.isUnitary (b := b) (Λ := Λ) hUl
  set Sy := siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D with hSy
  set Bs := configBasisL2 (E ⊕ V) (κ × Finset n) with hBs
  set y := staggeredVacuum n E (κ := κ) o s with hy
  -- the empty and the full vertices
  have hemp : ∀ v, s v = false → ∀ a, Sy.jwAnnihilation (fun _ ↦ FermionFock.parity) v a (Bs y) =
      0 := fun v hv a ↦ by
    change Sy.jwString _ v (matterAlg E b (FermionFock.basis n) v (FermionFock.c a) (Bs y)) = 0
    rw [matterAlg_basis_eq_zero, map_zero]
    change FermionFock.c a (FermionFock.basis n (fill n (s v || false))) = 0
    rw [hv]
    exact FermionFock.c_basis_of_notMem (Finset.notMem_empty a)
  have hful : ∀ v, s v = true → ∀ a, Sy.jwCreation (fun _ ↦ FermionFock.parity) v a (Bs y) =
      0 := fun v hv a ↦ by
    change Sy.jwString _ v (matterAlg E b (FermionFock.basis n) v (FermionFock.cdag a) (Bs y)) = 0
    rw [matterAlg_basis_eq_zero, map_zero]
    change FermionFock.cdag a (FermionFock.basis n (fill n (s v || false))) = 0
    rw [hv]
    exact FermionFock.cdag_basis_of_mem (Finset.mem_univ a)
  -- a fermion cannot leave an empty vertex
  have hzero : ∀ {v w : V} (p : Λ.Path v w), s w = false →
      Sy.fermionHopping (fun _ ↦ FermionFock.parity) p (Bs y) = 0 := fun {v w} p hw ↦ by
    simp only [fermionHopping, dotProduct, Matrix.mulVec, LinearMap.sum_apply, mul_apply_eq_comp,
      hemp w hw, map_zero, Finset.sum_const_zero]
  have hnz : ∀ {v w : V} (p : Λ.Path v w), s v = false → s w = true →
      Sy.fermionHopping (fun _ ↦ FermionFock.parity) p (Bs y) ≠ 0 := fun {v w} p hv hw ↦
    Sy.fermionHopping_apply_ne_zero h.string h.car (fun _ ↦ gaugeLink_isInvertible D) p
      (Bs.ne_zero y) (hemp v hv) (hful w hw)
  have h1 : quarkTerm b Λ plaq β t r (.inr e) (ketL2 y) = toL2 Bs
      ((t e • Sy.fermionHopping (fun _ ↦ FermionFock.parity) (.forward e (.nil _)) +
        star (t e) • Sy.fermionHopping (fun _ ↦ FermionFock.parity) (.backward e (.nil _)))
          (Bs y)) := by
    rw [← toL2_configBasisL2]
    exact extendL2_toL2 (h.isL2Bounded_smul_add hUl r _ (.inr e)) _
  rw [h1]
  refine fun h0 ↦ ?_
  have h2 := toL2_injective Bs (h0.trans (map_zero _).symm)
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply] at h2
  cases hse : s (Λ.src e)
  · rw [hzero (.backward e (.nil _)) hse, smul_zero, add_zero] at h2
    exact hnz (.forward e (.nil _)) hse (by rw [hs, hse]; rfl)
      ((smul_eq_zero.1 h2).resolve_left ht)
  · have h3 : s (Λ.dst e) = false := by rw [hs, hse]; rfl
    rw [hzero (.forward e (.nil _)) h3, smul_zero, zero_add] at h2
    exact hnz (.backward e (.nil _)) h3 hse
      ((smul_eq_zero.1 h2).resolve_left (star_ne_zero.2 ht))

/-! ### The energy of a configuration -/

omit [LinearOrder n] [DecidableEq V] [DecidableEq E] in
/-- **The energy of a configuration**: the electric energies, `M` for every quark in `A` and every
hole in `B`, and the energy of the idle factors. -/
theorem sum_quarkHoleEnergy (hadd : ∀ e k, u false e k + u true e k = a₀ * ev k)
    (x : E ⊕ V → κ × Finset n) : ∑ i, quarkHoleEnergy o u s M Ji i x =
      ∑ e, a₀ * ev (x (.inl e)).1 +
        (∑ v, (if s v then M * (Fintype.card n - ((x (.inr v)).2.card : ℝ))
          else M * (x (.inr v)).2.card) + ∑ c, if idleValue o ∅ c x = 1 then 0 else Ji) := by
  have h1 : ∑ i, quarkHoleEnergy o u s M Ji i x =
      ∑ i, freeEnergy o u s M Ji i x + ∑ v, addedEnergy s M v x := Fintype.sum_sum_type _
  rw [h1, sum_freeEnergy hadd, add_assoc, add_right_comm, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [addedEnergy]
  split_ifs <;> simp

/-! ### The states of the mesons -/

section States

variable [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : MeasureTheory.Measure G}
  [MeasureTheory.IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji M s a₀ C ev n T Λ J)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hb : IsLinkBasis μ hD hU T b ev o c)

variable (b Λ o s) in
/-- The hop `ψ†_x U_e ψ_y + h.c.` on the state without energy. -/
def hoppedVacuum (r : V ↪ ℕ) (e : E) : ConfigL2 (E ⊕ V) (κ × Finset n) :=
  quarkTerm b Λ (PEmpty.elim : PEmpty.{1} → Σ x : V, Λ.Path x x) PEmpty.elim (fun _ ↦ 1) r (.inr e)
    (ketL2 (staggeredVacuum n E o s))

variable (b Λ o s) in
/-- **The state of a meson on the link `e`**: one quark at the end in `A`, one hole at the end in
`B`, and the flux between them. -/
def mesonState (r : V ↪ ℕ) (e : E) : ConfigL2 (E ⊕ V) (κ × Finset n) :=
  ((‖hoppedVacuum (n := n) b Λ o s r e‖⁻¹ : ℝ) : ℂ) • hoppedVacuum b Λ o s r e

theorem hoppedVacuum_apply_ne_zero {e : E} {x : E ⊕ V → κ × Finset n}
    (hx : mesonState b Λ o s r e x ≠ 0) : hoppedVacuum b Λ o s r e x ≠ 0 :=
  right_ne_zero_of_mul (a := ((‖hoppedVacuum (n := n) b Λ o s r e‖⁻¹ : ℝ) : ℂ)) hx

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
include hm hU hUl in
theorem IsFreeModel.norm_mesonState (e : E) : ‖mesonState (n := n) b Λ o s r e‖ = 1 := by
  have h1 : hoppedVacuum (n := n) b Λ o s r e ≠ 0 :=
    quarkTerm_hop_ne_zero hm.bipartite hU hUl r one_ne_zero
  rw [mesonState, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h1)]

/-- **The configurations of a meson**: the link `e` has flux of the energy `C`, there is one quark
at its end in `A` and one hole at its end in `B`, and the rest is as in the state without energy.
-/
structure IsMesonConfig (Λ : Lattice V E) (o : κ) (s : V → Bool) (ev : κ → ℝ) (C : ℝ) (e : E)
    (x : E ⊕ V → κ × Finset n) : Prop where
  energy : ev (x (.inl e)).1 = C
  link : ∀ e' ≠ e, x (.inl e') = (o, ∅)
  idle_link : (x (.inl e)).2 = ∅
  quark : (x (.inr (freeEnd Λ s e))).2.card = 1
  hole : (x (.inr (fullEnd Λ s e))).2.card + 1 = Fintype.card n
  vertex : ∀ v, v ≠ freeEnd Λ s e → v ≠ fullEnd Λ s e →
    x (.inr v) = staggeredVacuum n E o s (.inr v)
  idle_vertex : ∀ v, (x (.inr v)).1 = o

include hm hU hUl hb in
theorem IsFreeModel.isMesonConfig {e : E} {x : E ⊕ V → κ × Finset n}
    (hx : mesonState b Λ o s r e x ≠ 0) : IsMesonConfig Λ o s ev C e x := by
  have hy : IsFreeVacuum o s (staggeredVacuum n E (κ := κ) o s) := isFreeVacuum_fillingState _
  have hsp : HasSimplePlaquettes (PEmpty.elim : PEmpty.{1} → Σ x : V, Λ.Path x x) :=
    ⟨fun p ↦ p.elim, fun p ↦ p.elim, fun p ↦ p.elim⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.of_hop hU hUl r hb hsp hy (hoppedVacuum_apply_ne_zero r hx)
  have h7 : (staggeredVacuum n E (κ := κ) o s (.inr (freeEnd Λ s e))).2 = ∅ := by
    change fill n (s _ || false) = ∅
    rw [s_freeEnd hm.bipartite]
    rfl
  refine ⟨h1, fun e' he' ↦ Prod.ext (h2 e' he') (idleValue_inl_eq_one.1 (h3 _)),
    idleValue_inl_eq_one.1 (h3 _), ?_, h4, fun v hv hv' ↦ ?_,
      fun v ↦ idleValue_inr_eq_one.1 (h3 _)⟩
  · rw [h5, h7, Finset.card_empty]
  · refine Prod.ext (idleValue_inr_eq_one.1 (h3 _)) ?_
    have h8 := h6 v hv hv'
    change (x (.inr v)).2.card = (fill n (s v || false)).card at h8
    change (x (.inr v)).2 = fill n (s v || false)
    cases hsv : s v
    · rw [hsv] at h8
      exact Finset.card_eq_zero.1 h8
    · rw [hsv] at h8
      exact Finset.eq_univ_of_card _ h8

include hm hb in
omit [Nonempty n] in
/-- A meson differs from the state without energy on its link and at the ends of the link. -/
theorem IsFreeModel.excitedSites_eq {e : E} {x : E ⊕ V → κ × Finset n}
    (hx : IsMesonConfig Λ o s ev C e x) :
    excitedSites (staggeredVacuum n E o s) x = hopSites Λ e := by
  ext c
  rw [mem_excitedSites]
  rcases c with e' | v
  · rw [inl_mem_hopSites]
    constructor
    · intro h
      by_contra h1
      exact h (hx.link e' h1)
    · rintro rfl h
      exact hm.ev_ne hU hb hx.energy (congrArg Prod.fst h)
  · rw [inr_mem_hopSites_iff (s := s)]
    constructor
    · intro h
      by_contra h1
      rw [not_or] at h1
      exact h (hx.vertex v h1.2 h1.1)
    · rintro (rfl | rfl) h
      · have h2 : (x (.inr (fullEnd Λ s e))).2.card = Fintype.card n := by
          rw [h]
          change (fill n (s _ || false)).card = _
          rw [s_fullEnd hm.bipartite, card_fill]
          rfl
        have := hx.hole
        omega
      · have h2 : (x (.inr (freeEnd Λ s e))).2.card = 0 := by
          rw [h]
          change (fill n (s _ || false)).card = _
          rw [s_freeEnd hm.bipartite, card_fill]
          rfl
        have := hx.quark
        omega

include hm hb in
omit [Nonempty n] in
/-- **The energy of a meson** is `2 M + a₀ C`. -/
theorem IsFreeModel.sum_quarkHoleEnergy_meson {e : E} {x : E ⊕ V → κ × Finset n}
    (hx : IsMesonConfig Λ o s ev C e x) :
    ∑ i, quarkHoleEnergy o u s M Ji i x = 2 * M + a₀ * C := by
  have hidle : ∀ c, idleValue o ∅ c x = 1 := fun c ↦ by
    rcases c with e' | v
    · refine idleValue_inl_eq_one.2 ?_
      by_cases h : e' = e
      · rw [h]; exact hx.idle_link
      · rw [hx.link e' h]
    · exact idleValue_inr_eq_one.2 (hx.idle_vertex v)
  rw [sum_quarkHoleEnergy hm.add_eq, Fintype.sum_eq_single e fun e' he' ↦ by
      rw [hx.link e' he', hb.ev_vacuum, mul_zero], hx.energy,
    Finset.sum_eq_zero (fun c _ ↦ ite_eq_left (hidle c)),
    Fintype.sum_eq_add (freeEnd Λ s e) (fullEnd Λ s e) (fullEnd_ne_freeEnd hm.bipartite e e).symm
      fun v hv ↦ ?_]
  · rw [s_freeEnd hm.bipartite, s_fullEnd hm.bipartite, hx.quark]
    have h1 : (Fintype.card n : ℝ) = (x (.inr (fullEnd Λ s e))).2.card + 1 := by
      exact_mod_cast hx.hole.symm
    rw [h1]
    simp
    ring
  · rw [hx.vertex v hv.1 hv.2]
    change (if s v then M * (Fintype.card n - ((fill n (s v || false)).card : ℝ))
      else M * (fill n (s v || false)).card) = 0
    cases hsv : s v <;> simp [card_fill]

include hU hUl hb in
/-- The meson states are gauge invariant, with as many quarks as holes. -/
theorem mesonState_mem (hdet : ∀ g, (D g).det = 1) (e : E) :
    mesonState (n := n) b Λ o s r e ∈ neutralSubspace b Λ o s := by
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have h1 := ketL2_fillingState_mem (Λ := Λ) (s := s) hU hb hdet fun _ ↦ false
  have h2 := quarkTerm_mem_freeSpace (b := b) (Λ := Λ) (o := o) (u := fun _ _ _ ↦ 0) (s := s)
    (m₀ := 0) (Ji := 0) (plaq := (PEmpty.elim : PEmpty.{1} → Σ x : V, Λ.Path x x))
    (β := PEmpty.elim) (t := fun _ ↦ 1) hl hr hU r hUl (.inr e)
  exact Submodule.smul_mem _ _ ⟨freeSpace_apply_mem_physicalSubspace hl hr hU r h2 h1.1,
    freeSpace_apply_mem_numberSubspace hl r h2 h1.2⟩

include hm hU hUl hb in
theorem IsFreeModel.orthonormal_mesonState :
    Orthonormal ℂ (mesonState (n := n) b Λ o s r) := by
  refine ⟨hm.norm_mesonState r hU hUl, fun e e' hee ↦ ?_⟩
  change ⟪_, _⟫_ℂ = 0
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hx : mesonState b Λ o s r e x = 0
  · rw [hx, inner_zero_left]
  · have hx' : mesonState b Λ o s r e' x = 0 := by
      by_contra h
      have h1 := (hm.isMesonConfig r hU hUl hb hx).link e' (Ne.symm hee)
      exact hm.ev_ne hU hb (hm.isMesonConfig r hU hUl hb h).energy (congrArg Prod.fst h1)
    rw [hx', inner_zero_right]

/-! ### No flux ends at a neutral vertex -/

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty n] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
/-- An empty or a full vertex has no charge. -/
theorem chargeMatrix_neutral (hdet : ∀ g, (D g).det = 1) {S : Finset n}
    (hS : S.card = 0 ∨ S.card = Fintype.card n) (h : G) (S₁ : Finset n) :
    chargeMatrix (FermionFock.basis n) (FermionFock.matter D) h S S₁ =
      (1 : Matrix (Finset n) (Finset n) ℂ) S S₁ := by
  refine (FermionFock.secondQMatrix_apply (D h) S S₁).symm.trans ?_
  by_cases hSS : S = S₁
  · subst hSS
    rw [Matrix.one_apply_eq, FermionFock.secondQMatrix_apply]
    rcases hS with hS | hS
    · rw [Finset.card_eq_zero.1 hS]
      have h1 : FermionFock.basis n ∅ = 1 := FermionFock.basis_empty
      rw [h1, FermionFock.secondQ_apply_one, ← h1, Module.Basis.repr_self, Finsupp.single_eq_same]
    · rw [Finset.eq_univ_of_card S hS, FermionFock.secondQ_basis_univ, hdet, one_smul,
        Module.Basis.repr_self, Finsupp.single_eq_same]
  · rw [Matrix.one_apply_ne hSS]
    refine FermionFock.secondQMatrix_of_card_ne _ fun h1 ↦ hSS ?_
    rcases hS with hS | hS
    · rw [Finset.card_eq_zero.1 hS, Finset.card_eq_zero.1 (h1.symm.trans hS)]
    · rw [Finset.eq_univ_of_card S hS, Finset.eq_univ_of_card S₁ (h1.symm.trans hS)]

variable (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))

include hU hb htr in
omit [Nonempty n] in
/-- **The part of a gauge-invariant state with given numbers of fermions** and a bounded energy of
one link is gauge invariant. -/
theorem cut_mem_physicalSubspace (hadd : ∀ e k, u false e k + u true e k = a₀ * ev k) (e : E)
    {B : ℝ → (V → ℕ) → Prop} {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) :
    cut {x | B (a₀ * ev (x (.inl e)).1) fun v ↦ (x (.inr v)).2.card} ψ ∈
      physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ := by
  classical
  refine mul_mem_physicalSubspace (f := fun x ↦
    if B (a₀ * ev (x (.inl e)).1) fun v ↦ (x (.inr v)).2.card then 1 else 0) (fun ψ x ↦ ?_)
      (fun g x y hxy ↦ ?_) hψ
  · by_cases hx : B (a₀ * ev (x (.inl e)).1) fun v ↦ (x (.inr v)).2.card
    · rw [ite_eq_left hx, one_mul]; exact cut_apply_of_mem hx ψ
    · rw [ite_eq_right hx, zero_mul]; exact cut_apply_of_notMem hx ψ
  · have h1 := isNumberSymmetry_of_mem_freeSymmetries (Λ := Λ) (o := o) (u := u) hU hb htr
      (.inl (.inr (.inl ⟨g, rfl⟩))) (U := gaugeL2 b (FermionFock.basis n) Λ
        (fun _ : V ↦ FermionFock.matter D) g)
    have h2 : a₀ * ev (x (.inl e)).1 = a₀ * ev (y (.inl e)).1 := by
      rw [← hadd e, ← hadd e, h1.electric x y hxy false e, h1.electric x y hxy true e]
    have h3 : (fun v ↦ (x (.inr v)).2.card) = fun v ↦ (y (.inr v)).2.card :=
      funext fun v ↦ h1.card_eq x y hxy v
    simp only [h2, h3]

include hm hU hb htr in
omit [Nonempty n] in
/-- **No flux ends at a neutral vertex.** If a vertex is empty or full in a configuration of a
gauge-invariant state, there is not exactly one link with flux at the vertex. -/
theorem IsFreeModel.exists_second_link (hdet : ∀ g, (D g).det = 1)
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    {x : E ⊕ V → κ × Finset n} (hx : ψ x ≠ 0) {v : V}
    (hv : (x (.inr v)).2.card = 0 ∨ (x (.inr v)).2.card = Fintype.card n) {e : E}
    (hev : Λ.src e = v ∨ Λ.dst e = v) (he : (x (.inl e)).1 ≠ o) :
    ∃ e' ≠ e, (Λ.src e' = v ∨ Λ.dst e' = v) ∧ (x (.inl e')).1 ≠ o := by
  classical
  by_contra! hno
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  have hne : Λ.src e ≠ Λ.dst e := fun h ↦ by
    have := hm.bipartite e
    rw [← h] at this
    simp at this
  -- a finite number of states of the link
  set B : Set (E ⊕ V → κ × Finset n) :=
    {y | a₀ * ev (y (.inl e)).1 ≤ a₀ * ev (x (.inl e)).1} with hB
  have hφ := cut_mem_physicalSubspace hU hb htr hm.add_eq e
    (B := fun z _ ↦ z ≤ a₀ * ev (x (.inl e)).1) hψ
  have hfin := hb.finite (ev (x (.inl e)).1)
  have hK : ∀ k ∉ hfin.toFinset, ∀ S S',
      cut B ψ (sliceConfig Λ x e (k, S, S')) = 0 := fun k hk S S' ↦ by
    refine cut_apply_of_notMem (fun h ↦ hk (hfin.mem_toFinset.2 ?_)) ψ
    have h1 : a₀ * ev k ≤ a₀ * ev (x (.inl e)).1 := by
      simpa only [hB, Set.mem_ofPred_eq, sliceConfig, ite_true] using h
    exact le_of_mul_le_mul_left h1 hm.coupling_pos
  have hxs := exists_eq_sliceConfig hne (x := x) (ζ := x) (fun _ _ ↦ rfl) rfl (fun _ _ _ ↦ rfl)
    fun _ ↦ rfl
  have h0 : cut B ψ x = ψ x := cut_apply_of_mem
    (show a₀ * ev (x (.inl e)).1 ≤ a₀ * ev (x (.inl e)).1 from le_rfl) ψ
  refine hx (h0.symm.trans ?_)
  rw [hxs]
  rcases hev with rfl | rfl
  · exact apply_eq_zero_of_neutral_src hl hr hM hb.vacuum hφ.1 hne (fun e' h1 h2 ↦ hno e' h1 h2)
      hK (fun h S₁ ↦ chargeMatrix_neutral hdet hv h S₁) _ he
  · exact apply_eq_zero_of_neutral_dst hl hr hM hb.vacuum hφ.1 hne (fun e' h1 h2 ↦ hno e' h1 h2)
      hK (fun h S₁ ↦ chargeMatrix_neutral hdet hv h S₁) _ he

/-! ### One quark, one hole and the flux on one link -/

include hm hU hUl hb htr in
/-- **A state orthogonal to the meson on a link** vanishes on the configurations with flux on this
link only, one quark at its end in `A` and one hole at its end in `B`. -/
theorem IsFreeModel.apply_eq_zero_of_inner_mesonState (hdet : ∀ g, (D g).det = 1)
    (hirr : ∀ Y : Matrix n n ℂ, (∀ g, D g * Y = Y * D g) → Y ∈ Set.range (Matrix.scalar n))
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    {e : E} (hψe : ⟪mesonState b Λ o s r e, ψ⟫_ℂ = 0) {x : E ⊕ V → κ × Finset n}
    (h1 : ∀ e' ≠ e, x (.inl e') = (o, ∅)) (h2 : (x (.inl e)).2 = ∅)
    (h3 : (x (.inr (freeEnd Λ s e))).2.card = 1)
    (h4 : (x (.inr (fullEnd Λ s e))).2.card + 1 = Fintype.card n)
    (h5 : ∀ v, v ≠ freeEnd Λ s e → v ≠ fullEnd Λ s e →
      x (.inr v) = staggeredVacuum n E o s (.inr v))
    (h6 : ∀ v, (x (.inr v)).1 = o) : ψ x = 0 := by
  classical
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  have hne : Λ.src e ≠ Λ.dst e := fun h ↦ by
    have := hm.bipartite e
    rw [← h] at this
    simp at this
  set φ := mesonState (n := n) b Λ o s r e with hφ
  have hφm : ∀ y, φ y ≠ 0 → IsMesonConfig Λ o s ev C e y := fun y hy ↦
    hm.isMesonConfig r hU hUl hb hy
  -- the part of the state with these numbers and a bounded energy
  set R := max (a₀ * ev (x (.inl e)).1) (a₀ * C) with hR
  set B : Set (E ⊕ V → κ × Finset n) := {y | a₀ * ev (y (.inl e)).1 ≤ R ∧
    (y (.inr (freeEnd Λ s e))).2.card = 1 ∧
      (y (.inr (fullEnd Λ s e))).2.card + 1 = Fintype.card n} with hB
  have hχ := cut_mem_physicalSubspace hU hb htr hm.add_eq e
    (B := fun z k ↦ z ≤ R ∧ k (freeEnd Λ s e) = 1 ∧ k (fullEnd Λ s e) + 1 = Fintype.card n) hψ
  have hφB : ∀ y, φ y ≠ 0 → y ∈ B := fun y hy ↦ by
    have h := hφm y hy
    exact ⟨by rw [h.energy]; exact le_max_right _ _, h.quark, h.hole⟩
  have hfin := hb.finite (R / a₀)
  have hBK : ∀ k S S', sliceConfig Λ (staggeredVacuum n E o s) e (k, S, S') ∈ B →
      k ∈ hfin.toFinset ∧ IsPairFilling (!s (Λ.src e)) S S' := fun k S S' h ↦ by
    obtain ⟨g1, g2, g3⟩ := h
    refine ⟨hfin.mem_toFinset.2 ?_, ?_⟩
    · have g4 : a₀ * ev k ≤ R := by simpa only [sliceConfig, ite_true] using g1
      exact (le_div_iff₀ hm.coupling_pos).2 (by rwa [mul_comm])
    · cases h8 : s (Λ.src e)
      · have g4 : freeEnd Λ s e = Λ.src e := by rw [freeEnd, h8]; rfl
        have g5 : fullEnd Λ s e = Λ.dst e := by rw [fullEnd, h8]; rfl
        rw [g4] at g2
        rw [g5] at g3
        simp only [sliceConfig, ite_true, ite_eq_right hne.symm] at g2 g3
        exact ⟨g2, g3⟩
      · have g4 : freeEnd Λ s e = Λ.dst e := by rw [freeEnd, h8]; rfl
        have g5 : fullEnd Λ s e = Λ.src e := by rw [fullEnd, h8]; rfl
        rw [g4] at g2
        rw [g5] at g3
        simp only [sliceConfig, ite_true, ite_eq_right hne.symm] at g2 g3
        exact ⟨g2, g3⟩
  have hslice : ∀ {y : E ⊕ V → κ × Finset n}, (∀ e' ≠ e, y (.inl e') = (o, ∅)) →
      (y (.inl e)).2 = ∅ → (∀ v, v ≠ freeEnd Λ s e → v ≠ fullEnd Λ s e →
        y (.inr v) = staggeredVacuum n E o s (.inr v)) → (∀ v, (y (.inr v)).1 = o) →
      ∃ q, y = sliceConfig Λ (staggeredVacuum n E o s) e q := fun {y} g1 g2 g3 g4 ↦
    ⟨_, exists_eq_sliceConfig hne (fun e' he' ↦ g1 e' he') g2 (fun v hv hv' ↦ g3 v
      (by rcases ends_cases (Λ := Λ) (s := s) e with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h'] <;> assumption)
      (by rcases ends_cases (Λ := Λ) (s := s) e with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> assumption))
      fun v ↦ g4 v⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y, φ y ≠ 0 := by
    by_contra! h
    have h7 := hm.norm_mesonState (n := n) (b := b) (Λ := Λ) r hU hUl e
    rw [← hφ, show φ = 0 from lp.ext (funext h), norm_zero] at h7
    exact zero_ne_one h7
  have g₀ := hφm y₀ hy₀
  obtain ⟨q₀, hq₀⟩ := hslice g₀.link g₀.idle_link g₀.vertex g₀.idle_vertex
  obtain ⟨z, hz⟩ := exists_smul_eq_of_meson hl hr (hM (Λ.src e)) hb.vacuum hdet hirr hχ.1
    (mesonState_mem (Λ := Λ) (s := s) r hU hUl hb hdet e).1.1 hne
    (ζ := staggeredVacuum n E o s) (fun _ _ _ ↦ rfl) (K := hfin.toFinset)
    (fun k hk S S' ↦ cut_apply_of_notMem (fun h ↦ hk (hBK k S S' h).1) ψ)
    (fun k hk S S' ↦ by
      by_contra h
      exact hk (hBK k S S' (hφB _ h)).1) (f := !s (Λ.src e))
    (fun k S S' h ↦ (hBK k S S' (by
      by_contra h'
      exact h (cut_apply_of_notMem h' ψ))).2)
    (fun k S S' h ↦ (hBK k S S' (hφB _ h)).2) (q₀ := q₀) (by rw [← hq₀]; exact hy₀)
  -- the factor is the scalar product
  have hz0 : z = 0 := by
    have h7 : ⟪φ, ψ⟫_ℂ = ⟪φ, z • φ⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : φ y = 0
      · rw [hy, inner_zero_left, inner_zero_left]
      · have g := hφm y hy
        obtain ⟨q, hq⟩ := hslice g.link g.idle_link g.vertex g.idle_vertex
        have h8 := hz q
        rw [← hq] at h8
        rw [← cut_apply_of_mem (hφB y hy) ψ]
        exact congrArg _ h8
    rw [hψe, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ,
      hm.norm_mesonState r hU hUl] at h7
    simpa using h7.symm
  obtain ⟨q, hq⟩ := hslice h1 h2 h5 h6
  have h8 := hz q
  rw [← hq, hz0, zero_mul] at h8
  rwa [cut_apply_of_mem (show x ∈ B from ⟨le_max_left _ _, h3, h4⟩)] at h8

/-! ### The energies of the other states -/

omit [DecidableEq V] [Fintype V] [Fintype E] [LinearOrder n] [Nonempty n] in
/-- **Closed flux needs four links**: a nonempty set of links of a lattice with two sublattices and
no double links, in which no vertex is the end of exactly one link. -/
theorem four_le_card_of_closed
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    {L : Finset E} (hL : L.Nonempty) (hfull : ∀ e ∈ L, ∃ e' ∈ L, e' ≠ e ∧
      fullEnd Λ s e' = fullEnd Λ s e)
    (hfree : ∀ e ∈ L, ∃ e' ∈ L, e' ≠ e ∧ freeEnd Λ s e' = freeEnd Λ s e) : 4 ≤ L.card := by
  obtain ⟨e, he⟩ := hL
  obtain ⟨e₁, h1, h1e, h1f⟩ := hfull e he
  obtain ⟨e₂, h2, h2e, h2f⟩ := hfree e he
  obtain ⟨e₃, h3, h3e, h3f⟩ := hfree e₁ h1
  have h12 : e₁ ≠ e₂ := fun h ↦ h1e (hΛ _ _ h1f (by rw [h, h2f]))
  have h30 : e₃ ≠ e := fun h ↦ h1e (hΛ _ _ h1f (by rw [← h3f, h]))
  have h32 : e₃ ≠ e₂ := fun h ↦ h1e (hΛ _ _ h1f (by rw [← h3f, h, h2f]))
  have h4 : ({e, e₁, e₂, e₃} : Finset E).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h1e.symm, h2e.symm, h30.symm]),
      Finset.card_insert_of_notMem (by simp [h12, h3e.symm]),
      Finset.card_insert_of_notMem (by simp [h32.symm]), Finset.card_singleton]
  rw [← h4]
  refine Finset.card_le_card ?_
  simp [Finset.insert_subset_iff, he, h1, h2, h3]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [LinearOrder n] [Nonempty n] in
/-- A sum of natural numbers that is one. -/
theorem exists_of_sum_eq_one {W : Type*} [Fintype W] {k : W → ℕ} (h : ∑ v, k v = 1) :
    ∃ v, k v = 1 ∧ ∀ w ≠ v, k w = 0 := by
  classical
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h]; exact one_ne_zero)
  have h1 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ v)
  refine ⟨v, by omega, fun w hw ↦ ?_⟩
  have h2 := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩)
  omega

include hm hU hUl hb htr in
/-- **The energies of the other states.** Let a gauge-invariant state with as many quarks as holes
be orthogonal to the state without energy and to all mesons. Then all its configurations have at
least the energy `2 M + a₀ C + g`, if the energies of closed flux on four links, of `N` quarks and
`N` holes without flux, of two quarks and two holes with one flux quantum, and of one quark and one hole
with two flux quanta are that large. The lattice has no double links. -/
theorem IsFreeModel.le_sum_of_orthogonal (hdet : ∀ g, (D g).det = 1)
    (hirr : ∀ Y : Matrix n n ℂ, (∀ g, D g * Y = Y * D g) → Y ∈ Set.range (Matrix.scalar n))
    {z : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz : D z = ζ • 1) (hC : C ≤ c)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    {g : ℝ} (g1 : 2 * M + a₀ * C + g ≤ 4 * (a₀ * C))
    (g2 : 2 * M + a₀ * C + g ≤ 2 * (Fintype.card n * M)) (g3 : g ≤ 2 * M) (g4 : g ≤ a₀ * C)
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)} (hψ : ψ ∈ neutralSubspace b Λ o s)
    (h0 : ψ (staggeredVacuum n E o s) = 0) (hψe : ∀ e, ⟪mesonState b Λ o s r e, ψ⟫_ℂ = 0)
    {x : E ⊕ V → κ × Finset n} (hx : ψ x ≠ 0) :
    2 * M + a₀ * C + g ≤ ∑ i, quarkHoleEnergy o u s M Ji i x := by
  classical
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hM0 : 0 < M := hm.pos.trans_le hm.le_mass
  have hσ : 0 < a₀ * C := mul_pos hm.coupling_pos hm.flux_pos
  have hidle : ∀ c, idleValue o ∅ c x = 1 := fun c ↦ by_contra fun h ↦ hx (hψ.1.2 x c h)
  have hle : ∀ v, (x (.inr v)).2.card ≤ Fintype.card n := fun v ↦ (x (.inr v)).2.card_le_univ
  -- the numbers of the quarks and of the holes
  set k : V → ℕ := fun v ↦ if s v then 0 else (x (.inr v)).2.card with hk
  set k' : V → ℕ := fun v ↦ if s v then Fintype.card n - (x (.inr v)).2.card else 0 with hk'
  set q := ∑ v, k v with hq
  have hqq : ∑ v, k' v = q := by
    have h1 : totalNumber Finset.card x = vacuumQuarks n s := by_contra fun h ↦ hx (hψ.2 x h)
    have h2 : ∑ v, (x (.inr v)).2.card + ∑ v, k' v =
        q + ∑ v, if s v then Fintype.card n else 0 := by
      rw [hq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have := hle v
      simp only [hk, hk']
      split_ifs <;> omega
    have h3 : vacuumQuarks n s = ∑ v, if s v then Fintype.card n else 0 := by
      rw [vacuumQuarks, fullNumber, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      cases s v <;> simp
    have h4 : totalNumber Finset.card x = ∑ v, (x (.inr v)).2.card := rfl
    omega
  -- the links with flux
  set L : Finset E := Finset.univ.filter fun e ↦ (x (.inl e)).1 ≠ o with hL
  have hmemL : ∀ {e}, e ∈ L ↔ (x (.inl e)).1 ≠ o := fun {e} ↦ by simp [hL]
  have henergy : L.card * (a₀ * C) + 2 * (q * M) ≤ ∑ i, quarkHoleEnergy o u s M Ji i x := by
    rw [sum_quarkHoleEnergy hm.add_eq, Finset.sum_eq_zero fun c _ ↦ ite_eq_left (hidle c),
      add_zero]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun e he ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ L) fun e _ he ↦ ?_)
      · exact mul_le_mul_of_nonneg_left (hC.trans (hb.le_ev _ (hmemL.1 he))) hm.coupling_pos.le
      · rw [not_not.1 (fun h ↦ he (hmemL.2 h)), hb.ev_vacuum, mul_zero]
    · have h1 : (2 : ℝ) * (q * M) = (∑ v, k v : ℕ) * M + (∑ v, k' v : ℕ) * M := by
        rw [hqq, ← hq]; ring
      rw [h1, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [hk, hk']
      split_ifs
      · rw [Nat.cast_sub (hle v)]; push_cast; ring
      · push_cast; ring
  -- vertices without charge
  have hneutral : ∀ v, k v = 0 → k' v = 0 → (x (.inr v)).2.card = 0 ∨
      (x (.inr v)).2.card = Fintype.card n := fun v h1 h2 ↦ by
    have := hle v
    simp only [hk, hk'] at h1 h2
    cases hsv : s v <;> simp only [hsv, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    · exact .inl h1
    · exact .inr (by omega)
  have hsecond : ∀ {v e}, k v = 0 → k' v = 0 → (Λ.src e = v ∨ Λ.dst e = v) → e ∈ L →
      ∃ e' ∈ L, e' ≠ e ∧ (Λ.src e' = v ∨ Λ.dst e' = v) := fun {v e} h1 h2 h3 h4 ↦ by
    obtain ⟨e', h5, h6, h7⟩ := hm.exists_second_link hU hb htr hdet hψ.1 hx (hneutral v h1 h2) h3
      (hmemL.1 h4)
    exact ⟨e', hmemL.2 h7, h5, h6⟩
  have hkfull : ∀ e, k (fullEnd Λ s e) = 0 := fun e ↦ by
    simp only [hk, s_fullEnd hm.bipartite, ite_true]
  have hkfree : ∀ e, k' (freeEnd Λ s e) = 0 := fun e ↦ by
    simp only [hk', s_freeEnd hm.bipartite]; rfl
  have hends : ∀ e, (Λ.src e = freeEnd Λ s e ∨ Λ.dst e = freeEnd Λ s e) ∧
      (Λ.src e = fullEnd Λ s e ∨ Λ.dst e = fullEnd Λ s e) := fun e ↦ by
    rcases ends_cases (Λ := Λ) (s := s) e with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> simp
  have hfull_of : ∀ {e e'}, (Λ.src e' = fullEnd Λ s e ∨ Λ.dst e' = fullEnd Λ s e) →
      fullEnd Λ s e' = fullEnd Λ s e := fun {e e'} h ↦ by
    by_contra h1
    have h2 : fullEnd Λ s e = freeEnd Λ s e' := by
      rcases ends_cases (Λ := Λ) (s := s) e' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at h1 <;>
        rw [h4] <;> rcases h with h | h
      exacts [(h1 h).elim, h.symm, h.symm, (h1 h).elim]
    exact fullEnd_ne_freeEnd hm.bipartite e e' h2
  have hfree_of : ∀ {e e'}, (Λ.src e' = freeEnd Λ s e ∨ Λ.dst e' = freeEnd Λ s e) →
      freeEnd Λ s e' = freeEnd Λ s e := fun {e e'} h ↦ by
    by_contra h1
    have h2 : fullEnd Λ s e' = freeEnd Λ s e := by
      rcases ends_cases (Λ := Λ) (s := s) e' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4] at h1 <;>
        rw [h3] <;> rcases h with h | h
      exacts [h, (h1 h).elim, (h1 h).elim, h]
    exact fullEnd_ne_freeEnd hm.bipartite e' e h2
  refine le_trans ?_ henergy
  rcases Nat.eq_zero_or_pos q with hq0 | hq0
  · -- no quarks
    have h1 : ∀ v, k v = 0 := fun v ↦ (Finset.sum_eq_zero_iff.1 hq0) v (Finset.mem_univ v)
    have h2 : ∀ v, k' v = 0 := fun v ↦
      (Finset.sum_eq_zero_iff.1 (hqq.trans hq0)) v (Finset.mem_univ v)
    rcases L.eq_empty_or_nonempty with h3 | h3
    · -- the state without energy
      refine (hx ?_).elim
      rw [show x = staggeredVacuum n E o s from funext fun c ↦ ?_]
      · exact h0
      rcases c with e | v
      · refine Prod.ext ?_ (idleValue_inl_eq_one.1 (hidle _))
        by_contra h
        have : e ∈ L := hmemL.2 h
        rw [h3] at this
        exact Finset.notMem_empty e this
      · refine Prod.ext (idleValue_inr_eq_one.1 (hidle _)) ?_
        change (x (.inr v)).2 = fill n (s v || false)
        have h4 := h1 v
        have h5 := h2 v
        have := hle v
        simp only [hk, hk'] at h4 h5
        cases hsv : s v <;> simp only [hsv, ite_true, Bool.false_eq_true, ite_false] at h4 h5
        · exact Finset.card_eq_zero.1 h4
        · exact Finset.eq_univ_of_card _ (by omega)
    · have h4 := four_le_card_of_closed (s := s) hΛ h3
        (fun e he ↦ by
          obtain ⟨e', h5, h6, h7⟩ := hsecond (h1 _) (h2 _) (hends e).2 he
          exact ⟨e', h5, h6, hfull_of h7⟩)
        fun e he ↦ by
          obtain ⟨e', h5, h6, h7⟩ := hsecond (h1 _) (h2 _) (hends e).1 he
          exact ⟨e', h5, h6, hfree_of h7⟩
      have h5 : (4 : ℝ) ≤ L.card := by exact_mod_cast h4
      have h6 := mul_le_mul_of_nonneg_right h5 hσ.le
      have h7 : 0 ≤ 2 * ((q : ℝ) * M) := by positivity
      linarith
  · rcases L.eq_empty_or_nonempty with h3 | h3
    · -- only baryons and antibaryons
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq0.ne'
      have h4 : (x (.inr v)).2.card = 0 ∨ (x (.inr v)).2.card = Fintype.card n :=
        card_eq_of_mem_physicalSubspace hl hr hU hb.vacuum hζ hz hψ.1 hx (fun e ↦ by
          by_contra h
          have : e ∈ L := hmemL.2 h
          rw [h3] at this
          exact Finset.notMem_empty e this) v
      have h5 : k v = Fintype.card n := by
        simp only [hk] at hv ⊢
        split_ifs at hv ⊢ with h
        · exact absurd rfl hv
        · exact h4.resolve_left hv
      have h6 : Fintype.card n ≤ q := by
        rw [← h5, hq]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      have h7 : (Fintype.card n : ℝ) ≤ q := by exact_mod_cast h6
      have h8 := mul_le_mul_of_nonneg_right h7 hM0.le
      have h9 : 0 ≤ (L.card : ℝ) * (a₀ * C) := by positivity
      linarith
    · have h4 : (1 : ℝ) ≤ L.card := by exact_mod_cast h3.card_pos
      have h5 := mul_le_mul_of_nonneg_right h4 hσ.le
      have h6 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
      have h7 := mul_le_mul_of_nonneg_right h6 hM0.le
      by_cases hq2 : 2 ≤ q
      · have h8 : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        have h9 := mul_le_mul_of_nonneg_right h8 hM0.le
        linarith
      by_cases hL2 : 2 ≤ L.card
      · have h8 : (2 : ℝ) ≤ L.card := by exact_mod_cast hL2
        have h9 := mul_le_mul_of_nonneg_right h8 hσ.le
        linarith
      -- one quark, one hole and flux on one link
      have hq1 : q = 1 := by omega
      obtain ⟨e, he⟩ := Finset.card_eq_one.1 (show L.card = 1 by have := h3.card_pos; omega)
      have heL : e ∈ L := by rw [he]; exact Finset.mem_singleton_self e
      have honly : ∀ e' ∈ L, e' = e := fun e' h ↦ by rw [he] at h; exact Finset.mem_singleton.1 h
      obtain ⟨v, hv, hv'⟩ := exists_of_sum_eq_one hq1
      obtain ⟨w, hw, hw'⟩ := exists_of_sum_eq_one (hqq.trans hq1)
      have hfree : freeEnd Λ s e = v := by
        by_contra h
        obtain ⟨e', h8, h9, -⟩ := hsecond (hv' _ h) (hkfree e) (hends e).1 heL
        exact h9 (honly e' h8)
      have hfull : fullEnd Λ s e = w := by
        by_contra h
        obtain ⟨e', h8, h9, -⟩ := hsecond (hkfull e) (hw' _ h) (hends e).2 heL
        exact h9 (honly e' h8)
      refine (hx ?_).elim
      refine hm.apply_eq_zero_of_inner_mesonState r hU hUl hb htr hdet hirr hψ.1 (hψe e)
        (fun e' he' ↦ Prod.ext ?_ (idleValue_inl_eq_one.1 (hidle _)))
          (idleValue_inl_eq_one.1 (hidle _)) ?_ ?_ (fun v₁ h8 h9 ↦
            Prod.ext (idleValue_inr_eq_one.1 (hidle _)) ?_)
              fun v₁ ↦ idleValue_inr_eq_one.1 (hidle _)
      · by_contra h
        exact he' (honly e' (hmemL.2 h))
      · have h8 : s v = false := by rw [← hfree]; exact s_freeEnd hm.bipartite e
        rw [hfree]
        simpa only [hk, h8, Bool.false_eq_true, ite_false] using hv
      · have h8 : s w = true := by rw [← hfull]; exact s_fullEnd hm.bipartite e
        have := hle w
        rw [hfull]
        simp only [hk', h8, ite_true] at hw
        omega
      · change (x (.inr v₁)).2 = fill n (s v₁ || false)
        have h10 := hv' v₁ (by rw [← hfree]; exact h8)
        have h11 := hw' v₁ (by rw [← hfull]; exact h9)
        have := hle v₁
        simp only [hk, hk'] at h10 h11
        cases hsv : s v₁ <;> simp only [hsv, ite_true, Bool.false_eq_true, ite_false] at h10 h11
        · exact Finset.card_eq_zero.1 h10
        · exact Finset.eq_univ_of_card _ (by omega)

include hm hU hUl hb htr in
/-- **The mesons are a band of the unperturbed energies.** The hypotheses are those of
`LGT.YangMills.MatterSites.IsFreeModel.le_sum_of_orthogonal`. -/
theorem IsFreeModel.isUnperturbedBand_mesonState (hdet : ∀ g, (D g).det = 1)
    (hirr : ∀ Y : Matrix n n ℂ, (∀ g, D g * Y = Y * D g) → Y ∈ Set.range (Matrix.scalar n))
    {z : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz : D z = ζ • 1) (hC : C ≤ c)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    {g : ℝ} (g1 : 2 * M + a₀ * C + g ≤ 4 * (a₀ * C))
    (g2 : 2 * M + a₀ * C + g ≤ 2 * (Fintype.card n * M)) (g3 : g ≤ 2 * M) (g4 : g ≤ a₀ * C) :
    IsUnperturbedBand (neutralSubspace b Λ o s) (fun x ↦ ∑ i, quarkHoleEnergy o u s M Ji i x)
      (staggeredVacuum n E o s) (mesonState (n := n) b Λ o s r) (2 * M + a₀ * C)
        (2 * M + a₀ * C + g) where
  vacuum_mem := ketL2_fillingState_mem hU hb hdet fun _ ↦ false
  energy_vacuum := Finset.sum_eq_zero fun i _ ↦ hm.quarkHoleEnergy_vacuum i
  mem := mesonState_mem r hU hUl hb hdet
  orthonormal := hm.orthonormal_mesonState r hU hUl hb
  energy _ _ hx := hm.sum_quarkHoleEnergy_meson hU hb (hm.isMesonConfig r hU hUl hb hx)
  le_energy _ hw hwp hwu _ hx :=
    hm.le_sum_of_orthogonal r hU hUl hb htr hdet hirr hζ hz hC hΛ g1 g2 g3 g4 hw hwp hwu hx

/-! ### The interaction does not act inside the band -/

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [LinearOrder n] [Nonempty n] in
/-- A matrix element vanishes if the operator does not connect the configurations. -/
theorem inner_apply_eq_zero {X : Type*} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {φ ψ : ℓ²(X, ℂ)}
    (h : ∀ x y, φ x ≠ 0 → ψ y ≠ 0 → A (ketL2 y) x = 0) : ⟪φ, A ψ⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hx : φ x = 0
  · rw [hx, inner_zero_left]
  · have h1 : A ψ x = 0 := by
      refine (hasSum_apply_ketL2 A ψ x).unique ?_
      refine (hasSum_zero (α := ℂ) (β := X)).congr_fun fun y ↦ ?_
      by_cases hy : ψ y = 0
      · rw [hy, zero_mul]
      · rw [h x y hx hy, mul_zero]
    rw [h1, inner_zero_right]

/-- The number of the quarks on the empty sublattice. -/
def addedQuarks (s : V → Bool) (x : E ⊕ V → κ × Finset n) : ℕ :=
  ∑ v, if s v then 0 else (x (.inr v)).2.card

include hm in
omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
theorem IsFreeModel.addedQuarks_eq_one {e : E} {x : E ⊕ V → κ × Finset n}
    (hx : IsMesonConfig Λ o s ev C e x) : addedQuarks s x = 1 := by
  rw [addedQuarks, Fintype.sum_eq_single (freeEnd Λ s e) fun v hv ↦ ?_]
  · rw [s_freeEnd hm.bipartite, hx.quark]; rfl
  · by_cases h : v = fullEnd Λ s e
    · rw [h, s_fullEnd hm.bipartite]; rfl
    · rw [hx.vertex v hv h]
      change (if s v then 0 else (fill n (s v || false)).card) = 0
      cases s v <;> simp [card_fill]

include hm hU hUl hb in
/-- **The plaquettes and the hopping terms do not act inside the band**: their matrix elements
between two mesons vanish, and so does their mean value in the state without energy. -/
theorem IsFreeModel.isSilent_mesonState [Fintype P] (hsp : HasSimplePlaquettes plaq) :
    IsSilent (∑ i, quarkTerm b Λ plaq β t r i) (staggeredVacuum n E o s) (mesonState b Λ o s r)
      (hopSites Λ) where
  excited _ _ hx := hm.excitedSites_eq hU hb (hm.isMesonConfig r hU hUl hb hx)
  vacuum := by
    have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
    rw [_root_.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ inner_apply_eq_zero fun x y hx hy ↦ ?_
    have hx' : x = staggeredVacuum n E o s := by_contra fun h ↦ hx (by
      rw [ketL2_apply, ite_eq_right h])
    have hy' : y = staggeredVacuum n E o s := by_contra fun h ↦ hy (by
      rw [ketL2_apply, ite_eq_right h])
    obtain ⟨e, he⟩ : ∃ e, (.inl e : E ⊕ V) ∈ fermionSites plaq i := by
      rcases i with p | e
      · obtain ⟨e, he⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (hsp.four_le p))
        exact ⟨e, Finset.mem_map_of_mem _ he⟩
      · exact ⟨e, inl_mem_hopSites.2 rfl⟩
    by_contra h0
    exact hm.ev_ne hU hb (hF.energy_eq_of_ne_zero hUl r hb hsp.nodup hm.casimir he
      (by rw [hy']; rfl) h0) (by rw [hx']; rfl)
  inner e e' := by
    have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
    rw [_root_.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ inner_apply_eq_zero fun x y hx hy ↦ ?_
    have hx' := hm.isMesonConfig r hU hUl hb hx
    have hy' := hm.isMesonConfig r hU hUl hb hy
    by_contra h0
    rcases i with p | e₁
    · -- a plaquette leaves flux on a link other than `e` and `e'`
      obtain ⟨e₁, h1, h2⟩ : ∃ e₁ ∈ (plaq p).2.links, e₁ ∉ ({e, e'} : Finset E) := by
        by_contra! h
        have h3 := Finset.card_le_card (show (plaq p).2.links ⊆ {e, e'} from h)
        have h4 := Finset.card_le_two (a := e) (b := e')
        have h5 := hsp.four_le p
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
      exact hm.ev_ne hU hb (hF.energy_eq_of_ne_zero hUl r hb hsp.nodup hm.casimir
        (Finset.mem_map_of_mem _ h1) (by rw [hy'.link e₁ h2.2]) h0) (by rw [hx'.link e₁ h2.1])
    · -- a hop changes the number of the quarks on the empty sublattice
      obtain ⟨h1, h2⟩ := card_of_hop hm.bipartite hU hUl r h0
      have h3 : ∀ z : E ⊕ V → κ × Finset n, addedQuarks s z =
          (z (.inr (freeEnd Λ s e₁))).2.card + ∑ v ∈ Finset.univ.erase (freeEnd Λ s e₁),
            if s v then 0 else (z (.inr v)).2.card := fun z ↦ by
        rw [addedQuarks, ← Finset.add_sum_erase _ _ (Finset.mem_univ (freeEnd Λ s e₁)),
          s_freeEnd hm.bipartite]
        rfl
      have h4 : (∑ v ∈ Finset.univ.erase (freeEnd Λ s e₁),
          if s v then 0 else (x (.inr v)).2.card) = ∑ v ∈ Finset.univ.erase (freeEnd Λ s e₁),
            if s v then 0 else (y (.inr v)).2.card := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        by_cases h : v = fullEnd Λ s e₁
        · rw [h, s_fullEnd hm.bipartite]; rfl
        · rw [h2 v (Finset.ne_of_mem_erase hv) h]
      have h5 := h3 x
      have h6 := h3 y
      rw [hm.addedQuarks_eq_one hx', h4] at h5
      rw [hm.addedQuarks_eq_one hy'] at h6
      omega

end States

end MatterSites

end YangMills

end LGT

end
