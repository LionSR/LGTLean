/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VacuumCreation
import LGTLean.Reduction.ProductVacuum.SecondOrderEnergy

/-!
# The ground state energy of massive fermions at strong coupling to second order

Consider fermions with masses `m_v` of either sign on a finite lattice, on the untruncated link
spaces of a compact group, with electric terms `a₀ E²`, plaquettes `β_p Tr U_p + h.c.` and hopping
terms `t_e ψ†_x U_e ψ_y + h.c.`. Let `σ = a₀ C` be the energy of one flux quantum, and `N |β_p|` and
`N |t_e|` at most `v`. The lowest energy is

`E₀ = Σ_{m_v < 0} N m_v - Σ_p ‖V_p Ω‖² / (σ |p|) - Σ_e N |t_e|² / (|m_x| + |m_y| + σ)`,

the last sum over the links that join a vertex with a negative mass and one with a mass that is not
negative, up to an error of at most `1024 (z v / Δ)² v (|P| + |E|)`
(`LGT.YangMills.abs_minMaxValueOn_add_le`). Here `Δ` is a lower bound of `σ` and of all `|m_v|`, and
`z` bounds the number of links at a vertex. The error is of third order for each plaquette and link,
and the conditions do not depend on the size of the lattice. The first two moments of the link
variable are those of `SU(N)`, `N ≥ 3`.

*Proof.* The plaquettes and hopping terms, each with its adjoint
(`LGT.YangMills.hermitianCoupling`), are a perturbation of the product vacuum in the sense of
`LGT.ProductVacuum.IsSecondOrderPerturbation`
(`LGT.YangMills.isSecondOrderPerturbation`); see
`LGTLean/Reduction/ProductVacuum/SecondOrderEnergy.lean`. What a term creates from the vacuum is in
`LGTLean/Models/YangMills/VacuumCreation.lean`.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

universe u

namespace LGT

namespace GaugeSystem

section Generic

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [DecidableEq E] {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  {M : Type*} [AddCommGroup M] [Module ℂ M] [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {S : GaugeSystem Λ D AL AM (Module.End ℂ M)}
  {τ : ∀ v, AM v} [LinearOrder V] [Fintype V] {t : E → ℂ}

/-- Hopping terms of links without a common vertex commute. -/
theorem commute_hopTerm_hopTerm (hτ : ∀ v, (S.matter v).IsJWString (τ v)) {e f : E}
    (hV : Disjoint ({Λ.src e, Λ.dst e} : Finset V) {Λ.src f, Λ.dst f})
    (hE : Disjoint ({e} : Finset E) {f}) : Commute (S.hopTerm τ t e) (S.hopTerm τ t f) := by
  have hV1 : Disjoint ({Λ.dst e, Λ.src e} : Finset V) {Λ.src f, Λ.dst f} := by
    rwa [Finset.pair_comm]
  have hV2 : Disjoint ({Λ.src e, Λ.dst e} : Finset V) {Λ.dst f, Λ.src f} := by
    rwa [Finset.pair_comm (Λ.dst f)]
  have hV3 : Disjoint ({Λ.dst e, Λ.src e} : Finset V) {Λ.dst f, Λ.src f} := by
    rwa [Finset.pair_comm (Λ.dst f)]
  refine .add_left (.add_right ?_ ?_) (.add_right ?_ ?_) <;>
    refine .smul_left (.smul_right ?_ _) _
  exacts [S.commute_fermionHopping_fermionHopping τ hτ _ _ hV hE,
    S.commute_fermionHopping_fermionHopping τ hτ _ _ hV2 hE,
    S.commute_fermionHopping_fermionHopping τ hτ _ _ hV1 hE,
    S.commute_fermionHopping_fermionHopping τ hτ _ _ hV3 hE]

/-- A loop and its reverse commute with the hopping term of another link. -/
theorem commute_wilsonLoop_hopTerm {x : V} {p : Λ.Path x x} {e : E} (h : Disjoint p.links {e})
    (z z' : ℂ) : Commute (z • S.wilsonLoop p + z' • S.wilsonLoop p.reverse) (S.hopTerm τ t e) := by
  have h' : Disjoint p.reverse.links {e} := by rwa [Lattice.Path.links_reverse]
  refine .add_left (.add_right ?_ ?_) (.add_right ?_ ?_) <;>
    refine .smul_left (.smul_right ?_ _) _
  exacts [S.commute_wilsonLoop_fermionHopping τ _ _ h, S.commute_wilsonLoop_fermionHopping τ _ _ h,
    S.commute_wilsonLoop_fermionHopping τ _ _ h', S.commute_wilsonLoop_fermionHopping τ _ _ h']

end Generic

end GaugeSystem

namespace YangMills

open RepFunctions GaugeSystem GaugeSystem.KogutSusskind ProductVacuum FermionFock

section Terms

variable {G : Type*} [Group G] {n : Type u} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {P : Type*} {m : V → ℝ} {κ : Type u} {b : Module.Basis κ ℂ (Space D)}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

variable (D Λ m plaq β t) in
/-- The plaquettes and the hopping terms of the links, each with its adjoint. -/
def hermitianCoupling : P ⊕ E → Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  Sum.elim (GaugeSystem.loopTerm Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m v)) plaq β)
    ((system Λ fun v ↦ massiveMatter D (m v)).hopTerm (fun _ ↦ parity) t)

variable (Λ plaq) in
/-- The vertices and links of a plaquette or of a hopping term. -/
def couplingSupport : P ⊕ E → Finset (V ⊕ E) :=
  Sum.elim (fun p ↦ (∅ : Finset V).disjSum (plaq p).2.links) fun e ↦
    ({Λ.src e, Λ.dst e} : Finset V).disjSum {e}

variable (n β t) in
/-- The bounds of the norms. -/
def couplingBound : P ⊕ E → ℝ :=
  Sum.elim (fun p ↦ 2 * Fintype.card n * ‖β p‖) fun e ↦ 2 * Fintype.card n * ‖t e‖

variable (Λ m plaq) in
/-- The energies of the states that the terms create from the vacuum: `σ` for every link and the
masses at the ends of a hop. -/
def creationEnergy (σ : ℝ) : P ⊕ E → ℝ :=
  Sum.elim (fun p ↦ σ * (plaq p).2.length) fun e ↦ |m (Λ.src e)| + |m (Λ.dst e)| + σ

theorem sum_hermitianCoupling [Fintype P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) (a : E → ℝ) :
    ∑ i, (massiveCouplings Λ hT a β plaq m t).couplingTerm (fun _ ↦ parity) i =
      ∑ i, hermitianCoupling D Λ m plaq β t i := by
  simp only [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

/-- The terms are local. -/
theorem hermitianCoupling_mem_localAlgebra (o : κ) (i : P ⊕ E) :
    hermitianCoupling D Λ m plaq β t i ∈
      localAlgebra (vertexLinkBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (siteExchange (fun _ s ↦ (-1) ^ s.card) (fun v ↦ massiveVacuum n (m v)) fun _ ↦ o)
        (couplingSupport Λ plaq i) := by
  rcases i with p | e
  · exact add_mem (Subalgebra.smul_mem _ (wilsonLoop_mem_localAlgebra _ fun e he ↦
      mem_disjSum.2 (.inr ⟨e, he, rfl⟩)) _) (Subalgebra.smul_mem _
        (wilsonLoop_mem_localAlgebra _ fun e he ↦
          mem_disjSum.2 (.inr ⟨e, by rwa [Lattice.Path.links_reverse] at he, rfl⟩)) _)
  · have hx : (.inl (Λ.src e) : V ⊕ E) ∈ couplingSupport Λ plaq (.inr e) :=
      mem_disjSum.2 (.inl ⟨_, mem_insert_self _ _, rfl⟩)
    have hy : (.inl (Λ.dst e) : V ⊕ E) ∈ couplingSupport Λ plaq (.inr e) :=
      mem_disjSum.2 (.inl ⟨_, mem_insert_of_mem (mem_singleton_self _), rfl⟩)
    have he : ∀ e' ∈ ({e} : Finset E), (.inr e' : V ⊕ E) ∈ couplingSupport Λ plaq (.inr e) :=
      fun e' he' ↦ mem_disjSum.2 (.inr ⟨e', he', rfl⟩)
    have hs : ∀ (_ : V) (s : Finset n), (parity : Module.End ℂ (Fock n)) (basis n s) =
        ((-1) ^ s.card : ℂ) • basis n s := fun _ s ↦
      (isGappedSite_massiveMatter D (m := 1) one_pos abs_one.ge).string_apply s
    have hsq : ∀ _ : V, (parity : Module.End ℂ (Fock n)) * parity = 1 := fun v ↦
      (isJWString_massiveMatter (D := D) m v).mul_self
    exact add_mem (Subalgebra.smul_mem _ (fermionHopping_mem_localAlgebra hs hsq
      (isJWString_massiveMatter m) (.forward e (.nil _)) hx hy he) _) (Subalgebra.smul_mem _
        (fermionHopping_mem_localAlgebra hs hsq (isJWString_massiveMatter m)
          (.backward e (.nil _)) hy hx he) _)

/-- Terms on disjoint supports commute. -/
theorem commute_hermitianCoupling (i j : P ⊕ E)
    (h : Disjoint (couplingSupport Λ plaq i) (couplingSupport Λ plaq j)) :
    Commute (hermitianCoupling D Λ m plaq β t i) (hermitianCoupling D Λ m plaq β t j) := by
  have hl : Disjoint (couplingSupport Λ plaq i).toRight (couplingSupport Λ plaq j).toRight :=
    Finset.disjoint_left.2 fun e h1 h2 ↦ Finset.disjoint_left.1 h (mem_toRight.1 h1)
      (mem_toRight.1 h2)
  have hv : Disjoint (couplingSupport Λ plaq i).toLeft (couplingSupport Λ plaq j).toLeft :=
    Finset.disjoint_left.2 fun e h1 h2 ↦ Finset.disjoint_left.1 h (mem_toLeft.1 h1)
      (mem_toLeft.1 h2)
  have hlh : ∀ p e, Disjoint (plaq p).2.links {e} →
      Commute (hermitianCoupling D Λ m plaq β t (.inl p))
        (hermitianCoupling D Λ m plaq β t (.inr e)) :=
    fun p e h ↦ GaugeSystem.commute_wilsonLoop_hopTerm h _ _
  rcases i with p | e <;> rcases j with q | f
  · exact commute_loopTerm Λ _ _ plaq β (by simpa only [couplingSupport, Sum.elim_inl, Sum.elim_inr,
      toRight_disjSum] using hl)
  · exact hlh p f (by simpa only [couplingSupport, Sum.elim_inl, Sum.elim_inr,
      toRight_disjSum] using hl)
  · exact (hlh q e (by simpa only [couplingSupport, Sum.elim_inl, Sum.elim_inr,
      toRight_disjSum] using hl.symm)).symm
  · have h1 : Disjoint ({e} : Finset E) {f} := by simpa only [couplingSupport, Sum.elim_inr,
      toRight_disjSum] using hl
    have h2 : Disjoint ({Λ.src e, Λ.dst e} : Finset V) {Λ.src f, Λ.dst f} := by
      simpa only [couplingSupport, Sum.elim_inr, toLeft_disjSum] using hv
    exact GaugeSystem.commute_hopTerm_hopTerm (isJWString_massiveMatter m) h2 h1

/-- Different terms have different links. -/
theorem link_ne_of_ne
    (hlen : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (hlen2 : ∀ p, 2 ≤ (plaq p).2.length)
    (hinj : Function.Injective fun p ↦ (plaq p).2.links) {i j : P ⊕ E} (hij : i ≠ j) :
    ¬∀ e, ((.inr e : V ⊕ E) ∈ couplingSupport Λ plaq i ↔
      (.inr e : V ⊕ E) ∈ couplingSupport Λ plaq j) := by
  have h1 : ∀ p e, ¬∀ e', (e' ∈ (plaq p).2.links ↔ e' = e) := fun p e h ↦ by
    have h2 : (plaq p).2.links = {e} := Finset.ext fun e' ↦ by rw [h, mem_singleton]
    have h3 := hlen p
    rw [h2, card_singleton] at h3
    have := hlen2 p
    omega
  intro h
  rcases i with p | e <;> rcases j with q | f <;>
    simp only [couplingSupport, Sum.elim_inl, Sum.elim_inr, Finset.inr_mem_disjSum,
      mem_singleton] at h
  · exact hij (congrArg _ (hinj (Finset.ext h)))
  · exact h1 p f h
  · exact h1 q e fun e' ↦ (h e').symm
  · exact hij (congrArg _ ((h e).1 rfl))

/-- A term acts on at most four links and vertices. -/
theorem card_couplingSupport_le (hlen : ∀ p, (plaq p).2.links.card = (plaq p).2.length)
    (hlen4 : ∀ p, (plaq p).2.length ≤ 4) : ∀ i, (couplingSupport Λ plaq i).card ≤ 4 := by
  rintro (p | e)
  · refine (Finset.card_disjSum _ _).trans_le ((zero_add _).trans_le ?_)
    rw [hlen]
    exact hlen4 p
  · refine (Finset.card_disjSum _ _).trans_le ?_
    have := Finset.card_le_two (a := Λ.src e) (b := Λ.dst e)
    rw [card_singleton]
    omega

/-- The strength of the terms at a link or vertex. -/
theorem sum_couplingBound_le [Fintype P] {v : ℝ} (hβ : ∀ p, Fintype.card n * ‖β p‖ ≤ v)
    (ht : ∀ e, Fintype.card n * ‖t e‖ ≤ v) (hv : 0 ≤ v) {q z : ℕ}
    (hq : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ q)
    (hz : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} ≤ z) (hqz : q + 1 ≤ z) :
    ∀ s, ∑ i with s ∈ couplingSupport Λ plaq i, couplingBound n β t i ≤ 2 * z * v := by
  intro s
  have h1 : ∀ i, couplingBound n β t i ≤ 2 * v := by
    rintro (p | e) <;> simp only [couplingBound, Sum.elim_inl, Sum.elim_inr]
    · linarith [hβ p]
    · linarith [ht e]
  have h2 : #{i | s ∈ couplingSupport Λ plaq i} ≤ z := by
    rw [card_filter_sumType]
    rcases s with x | e
    · simp only [couplingSupport, Sum.elim_inl, Sum.elim_inr, Finset.inl_mem_disjSum,
        Finset.notMem_empty, mem_insert, mem_singleton, Finset.filter_false, card_empty, zero_add]
      exact hz x
    · simp only [couplingSupport, Sum.elim_inl, Sum.elim_inr, Finset.inr_mem_disjSum,
        mem_singleton]
      have h3 : #{f | e = f} = 1 := by
        rw [Finset.filter_eq, ite_eq_left (Finset.mem_univ e), card_singleton]
      rw [h3]
      exact (Nat.add_le_add_right (hq e) 1).trans hqz
  calc _ ≤ ∑ i with s ∈ couplingSupport Λ plaq i, 2 * v := Finset.sum_le_sum fun i _ ↦ h1 i
    _ = #{i | s ∈ couplingSupport Λ plaq i} * (2 * v) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ z * (2 * v) := by gcongr
    _ = 2 * z * v := by ring

end Terms

section Energy

variable {G : Type*} [Group G] {n : Type u} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {P : Type*} {m : V → ℝ} {κ : Type u} {b : Module.Basis κ ℂ (Space D)}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c C a₀ : ℝ}

/-- **What a term creates from the vacuum**: the links of the term are excited and the others are
not, and the energy is that of `LGT.YangMills.creationEnergy`. -/
theorem link_iff_and_energy_of_repr_hermitianCoupling (hb : IsLinkBasis μ hD hU T b ev o c)
    (hC0 : C ≠ 0) (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1)
    (hlen : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (hne : ∀ e, Λ.src e ≠ Λ.dst e)
    {i : P ⊕ E} {j : (V → Finset n) × (E → κ)}
    (hj : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      (hermitianCoupling D Λ m plaq β t i (bareVacuum (E := E) m b o)) j ≠ 0) :
    (∀ e, j.2 e ≠ o ↔ .inr e ∈ couplingSupport Λ plaq i) ∧
      ∑ v, (m v * (j.1 v).card - m v * (massiveVacuum n (m v)).card) + ∑ e, a₀ * ev (j.2 e) =
        creationEnergy Λ m plaq (a₀ * C) i := by
  rcases i with p | e
  · obtain ⟨h1, h2, h3⟩ := link_of_repr_loopTerm hb hC0 hC plaq β (hlen p) hj
    refine ⟨fun e ↦ (h2 e).trans (by simp [couplingSupport]), ?_⟩
    rw [h1, ← Finset.mul_sum, h3]
    simp [creationEnergy, mul_assoc]
  · obtain ⟨h1, h2⟩ := link_of_repr_hopTerm hb hC t e hj
    refine ⟨fun e' ↦ ?_, ?_⟩
    · have h3 : (.inr e' : V ⊕ E) ∈ couplingSupport Λ plaq (.inr e) ↔ e' = e := by
        simp [couplingSupport]
      rw [h3]
      refine ⟨fun h ↦ by_contra fun h4 ↦ h (h2 e' h4), fun h h4 ↦ hC0 ?_⟩
      rw [← h1, ← h, h4, hb.ev_vacuum]
    · have h3 : ∑ e', a₀ * ev (j.2 e') = a₀ * C := by
        rw [Finset.sum_eq_single e (fun e' _ he' ↦ by rw [h2 e' he', hb.ev_vacuum, mul_zero])
          fun h ↦ absurd (Finset.mem_univ e) h, h1]
      have h4 : ∑ v, m v * (j.1 v).card = ∑ v, m v * (massiveVacuum n (m v)).card +
          (|m (Λ.src e)| + |m (Λ.dst e)|) := by
        change (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
          ((system Λ fun v ↦ massiveMatter D (m v)).hopTerm (fun _ ↦ parity) t e _) j ≠ 0 at hj
        rw [hopTerm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add,
          map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply] at hj
        by_cases h5 : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
          ((system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity)
            (.forward e (.nil (Λ.dst e))) (bareVacuum (E := E) m b o)) j = 0
        · rw [h5, smul_zero, zero_add] at hj
          rw [sum_mul_card_of_repr_fermionHopping (hne e).symm _ (right_ne_zero_of_smul hj),
            add_comm |m (Λ.dst e)|]
        · exact sum_mul_card_of_repr_fermionHopping (hne e) _ h5
      rw [Finset.sum_sub_distrib, h3, h4]
      simp only [creationEnergy, Sum.elim_inr]
      ring

/-- The coefficients in the basis labelled by the vertices and links together. -/
theorem repr_vertexLinkBasis (x : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
    (q : Config (SiteLabel (fun _ : V ↦ Finset n) fun _ : E ↦ κ)) :
    (vertexLinkBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr x q =
      (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr x
        (fun v ↦ q (.inl v), fun e ↦ q (.inr e)) :=
  Module.Basis.repr_reindex_apply ..

theorem vertexLinkBasis_siteConfig :
    vertexLinkBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b)
      (siteConfig (fun v ↦ massiveVacuum n (m v)) fun _ ↦ o) = bareVacuum (E := E) m b o :=
  vertexLinkBasis_apply _ _ _

omit [μ.IsMulLeftInvariant] in
/-- The norms of the terms. -/
theorem isL2Bounded_hermitianCoupling (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (i : P ⊕ E) : IsL2Bounded (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (hermitianCoupling D Λ m plaq β t i) (couplingBound n β t i) := by
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb fun v ↦ isFermionSite_massiveMatter D (m v)
  rcases i with p | e
  · refine (((hS.isL2Bounded_wilsonLoop (plaq p).2).smul (β p)).add
      ((hS.isL2Bounded_wilsonLoop (plaq p).2.reverse).smul (star (β p)))).mono ?_
    rw [norm_star]
    exact le_of_eq (by simp only [couplingBound, Sum.elim_inl]; ring)
  · refine (((hS.isL2Bounded_fermionHopping (.forward e (.nil _))).smul (t e)).add
      ((hS.isL2Bounded_fermionHopping (.backward e (.nil _))).smul (star (t e)))).mono ?_
    rw [norm_star]
    exact le_of_eq (by simp only [couplingBound, Sum.elim_inr]; ring)

omit [μ.IsMulLeftInvariant] in
/-- The terms are symmetric. -/
theorem isAdjoint_hermitianCoupling (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (i : P ⊕ E) : IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (hermitianCoupling D Λ m plaq β t i) (hermitianCoupling D Λ m plaq β t i) := by
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb fun v ↦ isFermionSite_massiveMatter D (m v)
  rcases i with p | e
  · exact ((hS.isAdjoint_wilsonLoop (plaq p).2).smul (β p)).add_self
  · exact ((hS.isAdjoint_fermionHopping (.forward e (.nil _))).smul (t e)).add_self

/-- **The plaquettes and hopping terms as a perturbation of the vacuum to second order.** Every
plaquette has between two and four links and follows none twice, different plaquettes have different
links, a link lies in at most `z - 1` of them, at most `z` links meet at a vertex, and
`32 z v ≤ Δ`. -/
theorem isSecondOrderPerturbation [Fintype P] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) (ha : 0 ≤ a₀) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hac : Δ ≤ a₀ * c) (haC : Δ ≤ a₀ * C) (hm : ∀ x, Δ ≤ |m x|)
    (hlen : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (hlen2 : ∀ p, 2 ≤ (plaq p).2.length)
    (hlen4 : ∀ p, (plaq p).2.length ≤ 4) (hinj : Function.Injective fun p ↦ (plaq p).2.links)
    (hne : ∀ e, Λ.src e ≠ Λ.dst e) (hv : 0 ≤ v) (hβ : ∀ p, Fintype.card n * ‖β p‖ ≤ v)
    (ht : ∀ e, Fintype.card n * ‖t e‖ ≤ v) {q z : ℕ}
    (hq : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ q)
    (hz : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} ≤ z) (hqz : q + 1 ≤ z) (hweak : 32 * z * v ≤ Δ) :
    IsSecondOrderPerturbation (vertexLinkBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (siteExchange (fun _ s ↦ (-1) ^ s.card) (fun v ↦ massiveVacuum n (m v)) fun _ ↦ o)
      (siteEnergy (fun v ↦ massiveVacuum n (m v)) (fun _ : E ↦ o) (fun v s ↦ m v * s.card)
        fun _ k ↦ a₀ * ev k)
      (couplingSupport Λ plaq) (hermitianCoupling D Λ m plaq β t) (couplingBound n β t)
      (creationEnergy Λ m plaq (a₀ * C)) Δ (2 * z * v) 4 := by
  have hC0 : C ≠ 0 := fun h ↦ by rw [h, mul_zero] at haC; linarith
  have hkey : ∀ i x, (vertexLinkBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      (hermitianCoupling D Λ m plaq β t i (vertexLinkBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b)
        (siteConfig (fun v ↦ massiveVacuum n (m v)) fun _ ↦ o))) x ≠ 0 →
      (∀ e, x (.inr e) ≠ o ↔ .inr e ∈ couplingSupport Λ plaq i) ∧
        energy (siteEnergy (fun v ↦ massiveVacuum n (m v)) (fun _ : E ↦ o)
          (fun v s ↦ m v * s.card) fun _ k ↦ a₀ * ev k) x =
            creationEnergy Λ m plaq (a₀ * C) i := fun i x hx ↦ by
    rw [vertexLinkBasis_siteConfig, repr_vertexLinkBasis] at hx
    obtain ⟨h1, h2⟩ :=
      link_iff_and_energy_of_repr_hermitianCoupling (a₀ := a₀) hb hC0 hC hlen hne hx
    refine ⟨h1, Eq.trans ?_ h2⟩
    rw [energy, Fintype.sum_sum_type]
    simp only [siteEnergy, hb.ev_vacuum, mul_zero, sub_zero]
  have hnonempty : ∀ i, ∃ e, (.inr e : V ⊕ E) ∈ couplingSupport Λ plaq i := by
    rintro (p | e)
    · have h1 : 0 < (plaq p).2.links.card := by rw [hlen]; exact two_pos.trans_le (hlen2 p)
      obtain ⟨e, he⟩ := Finset.card_pos.1 h1
      exact ⟨e, by simpa [couplingSupport] using he⟩
    · exact ⟨e, by simp [couplingSupport]⟩
  have hsupp := fun i j ↦ link_ne_of_ne (Λ := Λ) (i := i) (j := j) hlen hlen2 hinj
  refine
    { energy_vacuum := ?_, le_energy := ?_, gap_pos := hΔ,
      mem_localAlgebra := hermitianCoupling_mem_localAlgebra o
      nonneg := ?_, bounded := ?_, isAdjoint := ?_, commute := commute_hermitianCoupling
      repr_vacuum := ?_, energy_eq := fun i x hx ↦ (hkey i x hx).2, gap_le := ?_
      orthogonal := ?_, card_support_le := ?_, strength_nonneg := by positivity
      strength_le := ?_, weak := ?_, weak' := ?_ }
  · rintro (v | e) <;> exact sub_self _
  · rintro (x | e) s hs
    · have h1 := (isGappedSite_massiveMatter D hΔ (hm x)).le_energy s hs
      change Δ ≤ m x * s.card - m x * (massiveVacuum n (m x)).card
      linarith
    · change Δ ≤ a₀ * ev s - a₀ * ev o
      rw [hb.ev_vacuum, mul_zero, sub_zero]
      exact hac.trans (mul_le_mul_of_nonneg_left (hb.le_ev s hs) ha)
  · rintro (p | e) <;> simp only [couplingBound, Sum.elim_inl, Sum.elim_inr] <;> positivity
  · exact fun i ↦ (isL2Bounded_hermitianCoupling hb.haarInner_eq i).of_basisInner_eq
      basisInner_vertexLinkBasis
  · intro i x y
    rw [basisInner_vertexLinkBasis]
    exact isAdjoint_hermitianCoupling hb.haarInner_eq i x y
  · intro i
    by_contra h
    obtain ⟨e, he⟩ := hnonempty i
    exact ((hkey i _ h).1 e).2 he rfl
  · rintro (p | e)
    · have h1 : (1 : ℝ) ≤ (plaq p).2.length := by exact_mod_cast one_le_two.trans (hlen2 p)
      simp only [creationEnergy, Sum.elim_inl]
      nlinarith
    · simp only [creationEnergy, Sum.elim_inr]
      have h1 := abs_nonneg (m (Λ.src e))
      have h2 := abs_nonneg (m (Λ.dst e))
      linarith
  · intro i j hij
    rw [basisInner_eq_sum _ subset_rfl]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_contra h
    refine hsupp i j hij fun e ↦ ?_
    rw [← (hkey i x (Finsupp.mem_support_iff.1 hx)).1 e, (hkey j x (right_ne_zero_of_mul h)).1 e]
  · exact card_couplingSupport_le hlen hlen4
  · exact sum_couplingBound_le hβ ht hv hq hz hqz
  · have : 0 ≤ z * v := by positivity
    linarith
  · push_cast
    linarith

variable (D Λ plaq β b o) in
/-- The norm squared of a plaquette term on the vacuum. It does not depend on the masses, so it is
defined with the masses zero. -/
def loopNormSq (p : P) : ℝ :=
  (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
    (hermitianCoupling D Λ (fun _ ↦ 0) plaq β 0 (.inl p) (bareVacuum (E := E) (fun _ ↦ 0) b o))
    (hermitianCoupling D Λ (fun _ ↦ 0) plaq β 0 (.inl p)
      (bareVacuum (E := E) (fun _ ↦ 0) b o))).re

variable (n Λ m t) in
/-- **The energy that the hopping term of a link gains to second order**, for the electric energy
`σ` of one flux quantum: `N |t_e|² / (|m_x| + |m_y| + σ)` if one of the masses at the ends is
negative and the other not, and zero otherwise. -/
def hopGain (σ : ℝ) (e : E) : ℝ :=
  if m (Λ.src e) < 0 ↔ m (Λ.dst e) < 0 then 0 else
    Fintype.card n * ‖t e‖ ^ 2 / (|m (Λ.src e)| + |m (Λ.dst e)| + σ)

/-- **The ground state energy to second order, with an error proportional to the volume**: the mass
energy of the filled vertices, minus the energies that the plaquettes and the hopping terms gain. -/
theorem abs_minMaxValueOn_add_le [Nonempty n] [Fintype P] [DecidableEq ι] {hT : IsColourBasis T}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hP : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) (ha : 0 ≤ a₀) {Δ v : ℝ} {k d : ℕ}
    (hK : IsWeaklyCoupled (massiveCouplings Λ hT (fun _ ↦ a₀) β plaq m t) T
      (fun _ ↦ basis n) (fun _ ↦ parity) (fun x ↦ massiveVacuum n (m x)) (fun _ s ↦ (-1) ^ s.card)
      (fun x s ↦ m x * s.card) (fun _ ↦ a₀) c Δ v k d)
    (hac : Δ ≤ a₀ * c) (haC : Δ ≤ a₀ * C) (hm : ∀ x, Δ ≤ |m x|)
    (hlen : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (hlen2 : ∀ p, 2 ≤ (plaq p).2.length)
    (hlen4 : ∀ p, (plaq p).2.length ≤ 4) (hinj : Function.Injective fun p ↦ (plaq p).2.links)
    (hne : ∀ e, Λ.src e ≠ Λ.dst e) (hβ : ∀ p, Fintype.card n * ‖β p‖ ≤ v)
    (ht : ∀ e, Fintype.card n * ‖t e‖ ≤ v) {q z : ℕ}
    (hq : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ q)
    (hz : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} ≤ z) (hqz : q + 1 ≤ z) (hweak : 32 * z * v ≤ Δ) :
    |minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m) ⊤ 0 -
        (∑ x, m x * (massiveVacuum n (m x)).card -
          ∑ p, loopNormSq D Λ b plaq β o p / (a₀ * C * (plaq p).2.length) -
            ∑ e, hopGain n Λ m t (a₀ * C) e)| ≤
      1024 * (z * v / Δ) ^ 2 * v * (Fintype.card P + Fintype.card E) := by
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb.haarInner_eq
    fun v ↦ (hK.site v).toIsFermionSite
  have hg := isGappedSites_of_isGappedSite (o := o) hb.casimir_eq hb.ev_vacuum hb.le_ev
    hK.isWeak.gap_pos.le hK.link_gap.pos hK.electric_eq hK.le_link hK.site
  have hH := hS.isAdjoint_sum_couplings hK.isHermitian
  have htop : (⊤ : Submodule ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) ≠ ⊥ := fun h0 ↦
    (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).ne_zero
      (fun x ↦ massiveVacuum n (m x), fun _ ↦ o)
      ((Submodule.mem_bot ℂ).1 (h0 ▸ Submodule.mem_top))
  have h1 := hK.isWeak.minMaxValueOn_zero_eq hS hg hH htop
  have h2 := (isSecondOrderPerturbation (m := m) (t := t) (β := β) hb hC ha hK.isWeak.gap_pos hac
    haC hm hlen hlen2 hlen4 hinj hne hK.isWeak.nonneg hβ ht hq hz hqz
      hweak).abs_minMaxValueOn_add_le
  rw [sum_hermitianCoupling] at h1
  have h3 : bareVacuumEnergy (fun x ↦ massiveVacuum n (m x)) (fun _ : E ↦ o)
      (fun x s ↦ m x * s.card) (fun _ k ↦ a₀ * ev k) =
        ∑ x, m x * (massiveVacuum n (m x)).card := by
    simp [bareVacuumEnergy, hb.ev_vacuum]
  have h4 : ∀ p, (basisInner (vertexLinkBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (hermitianCoupling D Λ m plaq β t (.inl p) (vertexLinkBasis (fun _ : V ↦ basis n)
        (fun _ : E ↦ b) (siteConfig (fun v ↦ massiveVacuum n (m v)) fun _ ↦ o)))
      (hermitianCoupling D Λ m plaq β t (.inl p) (vertexLinkBasis (fun _ : V ↦ basis n)
        (fun _ : E ↦ b) (siteConfig (fun v ↦ massiveVacuum n (m v)) fun _ ↦ o)))).re =
      loopNormSq D Λ b plaq β o p := fun p ↦ by
    rw [vertexLinkBasis_siteConfig, basisInner_vertexLinkBasis]
    exact congrArg _ (basisInner_loopTerm_bareVacuum m (fun _ ↦ 0) plaq β p o)
  have h5 : ∀ e, (basisInner (vertexLinkBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (hermitianCoupling D Λ m plaq β t (.inr e) (vertexLinkBasis (fun _ : V ↦ basis n)
        (fun _ : E ↦ b) (siteConfig (fun v ↦ massiveVacuum n (m v)) fun _ ↦ o)))
      (hermitianCoupling D Λ m plaq β t (.inr e) (vertexLinkBasis (fun _ : V ↦ basis n)
        (fun _ : E ↦ b) (siteConfig (fun v ↦ massiveVacuum n (m v)) fun _ ↦ o)))).re /
          creationEnergy Λ m plaq (a₀ * C) (.inr e) = hopGain n Λ m t (a₀ * C) e := fun e ↦ by
    have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h6 := basisInner_hopTerm_bareVacuum (Λ := Λ) (m := m) hb hP t (hne e)
    rw [vertexLinkBasis_siteConfig, basisInner_vertexLinkBasis]
    refine (congrArg (·.re / _) h6).trans ?_
    rw [Complex.ofReal_re, hopGain]
    simp only [creationEnergy, Sum.elim_inr, massiveVacuum, wallEnergy]
    by_cases h7 : m (Λ.src e) < 0 <;> by_cases h8 : m (Λ.dst e) < 0 <;> simp [h7, h8]
    all_goals field_simp
  have h9 : ∑ i, couplingBound n β t i ≤ 2 * v * (Fintype.card P + Fintype.card E) := by
    rw [Fintype.sum_sum_type]
    have h10 : ∑ p, couplingBound n β t (.inl p) ≤ ∑ _ : P, 2 * v := Finset.sum_le_sum fun p _ ↦ by
      simp only [couplingBound, Sum.elim_inl]
      linarith [hβ p]
    have h11 : ∑ e, couplingBound n β t (.inr e) ≤ ∑ _ : E, 2 * v :=
        Finset.sum_le_sum fun e _ ↦ by
      simp only [couplingBound, Sum.elim_inr]
      linarith [ht e]
    simp only [sum_const, card_univ, nsmul_eq_mul] at h10 h11
    linarith
  rw [Fintype.sum_sum_type (f := fun i ↦ _ / creationEnergy Λ m plaq (a₀ * C) i)] at h2
  simp only [h4, h5] at h2
  change minMaxValueOn _ (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m) ⊤ 0 = _ at h1
  rw [h1, h3]
  have h12 : 8 * ((4 : ℕ) * (2 * z * v) / Δ) ^ 2 * ∑ i, couplingBound n β t i ≤
      1024 * (z * v / Δ) ^ 2 * v * (Fintype.card P + Fintype.card E) := by
    refine (mul_le_mul_of_nonneg_left h9 (by positivity)).trans (le_of_eq ?_)
    push_cast
    ring
  refine le_trans (le_of_eq (congrArg abs ?_)) (h2.trans h12)
  simp only [creationEnergy, Sum.elim_inl]
  ring

end Energy

end YangMills

end LGT

end
