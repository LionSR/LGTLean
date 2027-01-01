/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SecondOrderVacuum
import LGTLean.Net.SchriefferWolff.DegenerateVacuum

/-!
# Massive fermions with a free sublattice at strong coupling to second order

Fermions on a lattice in which each link has one end with the mass zero and one with the mass
`-m₀ < 0` (`LGT.YangMills.IsFreeSublattice`), on the untruncated link spaces of a compact group.
This is the case of the staggered masses `± M` at the chemical potential `M`, with `m₀ = 2 M`.
Without the hopping terms and plaquettes the states of least energy have no flux, the vertices with
the mass `-m₀` filled, and anything at the vertices with the mass zero.

A hop from a filled vertex to a free one with `n` fermions and back gains `|t|² (N - n) / δ`, with
`δ = σ + m₀` and the energy `σ` of one flux quantum (`LGT.YangMills.square_hop`). This is linear in
`n`. So on a regular lattice with `|t_e| = θ` the energy to second order is a number plus a multiple
of the number of all fermions, which is conserved, and on the states with `N₀` fermions

`⟨x, H x⟩ ≥ (E₂ + (θ² / δ) (z₀ N₀ - N |E|) - 8192 (z v / Δ)² v (|P| + |E|)) ‖x‖²`

(`LGT.YangMills.mul_le_re_massiveHamiltonian`). Here `E₂` is the energy to second order of the state
with an empty free sublattice, `z₀` the number of links at a vertex, and the other constants are
those of `LGTLean/Models/YangMills/SecondOrderVacuum.lean`. The error is of third order for each
plaquette and link, and nothing depends on the size of the lattice.

*Proof.* The terms form a perturbation of a degenerate vacuum with a conserved number
(`LGT.YangMills.isDegenerateVacuum`), see `LGTLean/Net/SchriefferWolff/DegenerateVacuum.lean`. Two
different terms do not return to the vacuum, because they have different links
(`LGT.YangMills.cross_hermitianCoupling`). The link moments are those of `SU(N)`, `N ≥ 3`.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

universe u

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem GaugeSystem.KogutSusskind ProductVacuum FermionFock

/-- An operator reaches a basis state from a vector only through the basis states in the vector. -/
theorem exists_repr_ne_zero_of_apply {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {A : Module.End ℂ M} {y : M} {j : κ} (h : b.repr (A y) j ≠ 0) :
    ∃ q, b.repr y q ≠ 0 ∧ b.repr (A (b q)) j ≠ 0 := by
  rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
    Finsupp.finsetSum_apply] at h
  obtain ⟨q, hq, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, map_smul, Finsupp.smul_apply] at h1
  exact ⟨q, Finsupp.mem_support_iff.1 hq, right_ne_zero_of_smul h1⟩

section Free

variable {G : Type*} [Group G] {n : Type u} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {P : Type*} {m : V → ℝ} {κ : Type u} {b : Module.Basis κ ℂ (Space D)}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c C a₀ m₀ : ℝ}

variable (m o) in
/-- The excitations if the vertices of mass zero are free: a link with flux, or a vertex with a
negative mass that is not filled. -/
def freeExc : V ⊕ E → (V → Finset n) × (E → κ) → Prop :=
  Sum.elim (fun v q ↦ m v < 0 ∧ q.1 v ≠ univ) fun e q ↦ q.2 e ≠ o

variable (Λ m m₀) in
/-- **One end of every link has the mass zero and the other one the mass `-m₀`.** -/
structure IsFreeSublattice : Prop where
  /-- The mass of the filled vertices is not zero. -/
  pos : 0 < m₀
  /-- The masses. -/
  eq_or v : m v = 0 ∨ m v = -m₀
  /-- The ends of a link. -/
  ends e : (m (Λ.src e) = 0 ∧ m (Λ.dst e) = -m₀) ∨ (m (Λ.src e) = -m₀ ∧ m (Λ.dst e) = 0)

/-- The coefficients in the product basis and in the basis labelled by vertices and links. -/
theorem vertexLinkBasis_pair (q : (V → Finset n) × (E → κ)) :
    vertexLinkBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) (siteConfig q.1 q.2) =
      productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q :=
  vertexLinkBasis_apply _ _ _

theorem repr_vertexLinkBasis_pair (x : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
    (j : (V → Finset n) × (E → κ)) :
    (vertexLinkBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr x (siteConfig j.1 j.2) =
      (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr x j :=
  repr_vertexLinkBasis _ _

/-- A term changes the excitations in its region only. -/
theorem freeExc_iff (o : κ) (i : P ⊕ E) {l : V ⊕ E} (hl : l ∉ couplingSupport Λ plaq i)
    {k j : (V → Finset n) × (E → κ)}
    (hj : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      (hermitianCoupling D Λ m plaq β t i (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k))
        j ≠ 0) : freeExc m o l j ↔ freeExc m o l k := by
  rw [← vertexLinkBasis_pair, ← repr_vertexLinkBasis_pair] at hj
  have h := exc_iff_of_mem_localAlgebra
    (hermitianCoupling_mem_localAlgebra (b := b) (m := m) (β := β) (t := t) o i) hl hj
  rcases l with v | e
  · refine and_congr_right fun hv ↦ ?_
    have h1 : siteConfig (fun v ↦ massiveVacuum n (m v)) (fun _ : E ↦ o) (.inl v) = univ :=
      ite_eq_left hv
    rwa [h1] at h
  · exact h

/-- **A plaquette without flux on its links** creates flux on all its links and nothing else. -/
theorem creation_loop (hb : IsLinkBasis μ hD hU T b ev o c) (hC0 : C ≠ 0)
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1)
    {p : P} (hlen : (plaq p).2.links.card = (plaq p).2.length)
    {k j : (V → Finset n) × (E → κ)} (hk : ∀ e ∈ (plaq p).2.links, k.2 e = o)
    (hj : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      (hermitianCoupling D Λ m plaq β t (.inl p)
        (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k)) j ≠ 0) :
    j.1 = k.1 ∧ (∀ e ∈ (plaq p).2.links, j.2 e ≠ o) ∧
      ∑ e, ev (j.2 e) = ∑ e, ev (k.2 e) + C * (plaq p).2.length := by
  obtain ⟨p', hl, hlp, hj'⟩ := exists_path_of_repr_loopTerm Λ (fun _ ↦ gaugeLink D)
    (fun v ↦ massiveMatter D (m v)) (fun _ ↦ basis n) (fun _ ↦ b) plaq β hj
  refine ⟨(eq_of_repr_wilsonLoop Λ _ _ _ _ hj').1, fun e he ↦ ?_, ?_⟩
  · have h1 := hj
    rw [← vertexLinkBasis_pair, ← repr_vertexLinkBasis_pair] at h1
    obtain ⟨z, hz, h2, h3⟩ := exists_join_of_mem_localAlgebra
      (hermitianCoupling_mem_localAlgebra (b := b) (m := m) (β := β) (t := t) o (.inl p))
      (y := siteConfig k.1 k.2) (by
        rintro (v | e) he
        · simp [couplingSupport] at he
        · exact hk e (by simpa [couplingSupport] using he)) h1
    rw [vertexLinkBasis_siteConfig, repr_vertexLinkBasis] at hz
    have h4 := (link_of_repr_loopTerm hb hC0 hC plaq β hlen hz).2.1 e
    have h5 := congrFun h3 (.inr e)
    have h6 : j.2 e = z (.inr e) := h5.trans (ite_eq_left (hk e he))
    rw [h6]
    exact h4.2 he
  · have h1 := fun (_ : E) i j ↦ (casimir_linkU_vacuum hb hC i j).1
    have h2 := fun (_ : E) i j ↦ (casimir_linkU_vacuum hb hC i j).2
    rw [← hlp]
    exact sum_energy_of_repr_wilsonLoop Λ _ _ _ _ (fun _ ↦ o) (C := fun _ ↦ casimir T)
      (a := fun _ ↦ ev) (c := C) (fun _ ↦ hb.casimir_eq) (fun _ ↦ hb.ev_vacuum) h1 h2
      (by rw [hl, hlp, hlen]) (fun e he ↦ hk e (hl ▸ he)) hj'

/-- **A hop into the free sublattice.** If the link has no flux and its end with a negative mass is
filled, a fermion goes from there to the other end. -/
theorem creation_hop (hb : IsLinkBasis μ hD hU T b ev o c) (hf : IsFreeSublattice Λ m m₀)
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) {e : E}
    {k j : (V → Finset n) × (E → κ)} (hk : k.2 e = o)
    (hv : ∀ v, v = Λ.src e ∨ v = Λ.dst e → m v < 0 → k.1 v = univ)
    (hj : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      (hermitianCoupling D Λ m plaq β t (.inr e)
        (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k)) j ≠ 0) :
    ev (j.2 e) = C ∧ (∀ e' ≠ e, j.2 e' = k.2 e') ∧
      ∑ v, m v * (j.1 v).card = ∑ v, m v * (k.1 v).card + m₀ ∧
        ∑ v, (j.1 v).card = ∑ v, (k.1 v).card := by
  have h1 : (gaugeLink D).IsFluxEnergy (constProj μ hD) (casimir T) (C : ℂ) := by
    have h := isFluxEnergy_constProj μ hD hC 1
    rw [one_smul, one_mul] at h
    exact h
  have hne : Λ.src e ≠ Λ.dst e := fun h ↦ by
    have h2 := hf.pos
    rcases hf.ends e with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h, h4] at h3 <;> linarith
  refine ⟨Complex.ofReal_injective (eigenvalue_of_repr_hopTerm (bL := fun _ : E ↦ b) (oL := k.2)
    (a := fun k ↦ (ev k : ℂ)) h1 (by rw [hk]; exact constProj_vacuum hb) hb.casimir_eq t hj),
    fun e' he' ↦ link_eq_of_repr_hopTerm (oL := k.2) he' t hj, ?_⟩
  -- one of the two directions
  have key : ∀ {x y : V} (_ : x ≠ y) (p : Λ.Path x y), (m x = 0 ∧ m y = -m₀ ∨ m x = -m₀ ∧ m y = 0) →
      (∀ v, v = x ∨ v = y → m v < 0 → k.1 v = univ) →
      (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
        ((system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity) p
          (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k)) j ≠ 0 →
      ∑ v, m v * (j.1 v).card = ∑ v, m v * (k.1 v).card + m₀ ∧
        ∑ v, (j.1 v).card = ∑ v, (k.1 v).card := fun {x y} hxy p hm hfill hp ↦ by
    have h2 := sum_card_of_repr_fermionHopping m p hp
    have h3 := sum_card_of_repr_fermionHopping (fun _ ↦ 1) p hp
    simp only [one_mul, sub_self, add_zero] at h3
    refine ⟨?_, by exact_mod_cast h3⟩
    rcases hm with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h2, h4, h5, zero_sub, neg_neg]
    · exfalso
      have h6 := card_of_repr_fermionHopping p hp x
      rw [hfill x (.inl rfl) (by rw [h4]; linarith [hf.pos]), ite_eq_left rfl,
        ite_eq_right hxy.symm, sub_zero, card_univ] at h6
      have h7 : ((j.1 x).card : ℝ) ≤ Fintype.card n := by exact_mod_cast Finset.card_le_univ _
      linarith
  change (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
    ((system Λ fun v ↦ massiveMatter D (m v)).hopTerm (fun _ ↦ parity) t e _) j ≠ 0 at hj
  rw [hopTerm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add,
    map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply] at hj
  by_cases h5 : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
    ((system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity)
      (.forward e (.nil (Λ.dst e))) (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k)) j = 0
  · rw [h5, smul_zero, zero_add] at hj
    exact key hne.symm _ ((hf.ends e).symm.imp And.symm And.symm) (fun v h ↦ hv v h.symm)
      (right_ne_zero_of_smul hj)
  · exact key hne _ (hf.ends e) hv h5

/-! ### The second order of the terms -/

/-- The square of a plaquette term on the configurations without flux on its links is a number. -/
theorem square_loop (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (o : κ) {p : P}
    {k j : (V → Finset n) × (E → κ)} (hk : ∀ e ∈ (plaq p).2.links, k.2 e = o)
    (hj : ∀ e ∈ (plaq p).2.links, j.2 e = o) :
    (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
        (hermitianCoupling D Λ m plaq β t (.inl p) (hermitianCoupling D Λ m plaq β t (.inl p)
          (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k))) j =
      (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
        (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k) j *
          (loopNormSq D Λ b plaq β o p : ℂ) := by
  have h1 := hermitianCoupling_mem_localAlgebra (D := D) (Λ := Λ) (b := b) (m := m) (plaq := plaq)
    (β := β) (t := t) o (.inl p)
  have hvac : ∀ q : (V → Finset n) × (E → κ), (∀ e ∈ (plaq p).2.links, q.2 e = o) →
      ∀ s ∈ couplingSupport Λ plaq (.inl p), siteConfig q.1 q.2 s =
        siteConfig (fun v ↦ massiveVacuum n (m v)) (fun _ : E ↦ o) s := fun q hq ↦ by
    rintro (v | e) he
    · simp [couplingSupport] at he
    · exact hq e (by simpa [couplingSupport] using he)
  have h2 := repr_of_mem_localAlgebra_of_vacuum (mul_mem h1 h1) (hvac j hj) (hvac k hk)
  rw [vertexLinkBasis_pair, repr_vertexLinkBasis_pair, repr_vertexLinkBasis_pair,
    vertexLinkBasis_siteConfig, mul_apply_eq_comp, mul_apply_eq_comp] at h2
  rw [h2]
  congr 1
  have h3 : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      (hermitianCoupling D Λ m plaq β t (.inl p) (hermitianCoupling D Λ m plaq β t (.inl p)
        (bareVacuum (E := E) m b o))) (fun v ↦ massiveVacuum n (m v), fun _ ↦ o) =
      basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (hermitianCoupling D Λ m plaq β t (.inl p) (bareVacuum (E := E) m b o))
        (hermitianCoupling D Λ m plaq β t (.inl p) (bareVacuum (E := E) m b o)) := by
    rw [isAdjoint_hermitianCoupling hb, bareVacuum, basisInner_basis_left]
  have h4 := basisInner_loopTerm_bareVacuum (b := b) (Λ := Λ) (D := D) m (fun _ ↦ 0) plaq β p o
  refine (repr_vertexLinkBasis _ _).trans (h3.trans (h4.trans ?_))
  exact (Complex.conj_eq_iff_re.1 (star_basisInner _ _)).symm

omit [μ.IsMulLeftInvariant] in
/-- **The square of a hopping term** between configurations without flux on its link, if its end
with a negative mass is filled: `|t|² (N - n_A)`, `n_A` the number of fermions at the other end. -/
theorem square_hop [Nonempty n] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hf : IsFreeSublattice Λ m m₀) (hP : (gaugeLink D).IsFluxFree (constProj μ hD)) {e : E}
    {k j : (V → Finset n) × (E → κ)} (hk : k.2 e = o) (hj : j.2 e = o)
    (hv : ∀ v, v = Λ.src e ∨ v = Λ.dst e → m v < 0 → k.1 v = univ) :
    (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
        (hermitianCoupling D Λ m plaq β t (.inr e) (hermitianCoupling D Λ m plaq β t (.inr e)
          (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k))) j =
      (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
        (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k) j *
          ((‖t e‖ ^ 2 * (2 * Fintype.card n - (k.1 (Λ.src e)).card - (k.1 (Λ.dst e)).card) : ℝ) :
            ℂ) := by
  classical
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb.haarInner_eq
    fun v ↦ isFermionSite_massiveMatter D (m v)
  have hne : Λ.src e ≠ Λ.dst e := fun h ↦ by
    have h2 := hf.pos
    rcases hf.ends e with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h, h4] at h3 <;> linarith
  have hfac := isFactorAction_linkEmb Λ (fun _ : E ↦ gaugeLink D)
    (fun v ↦ massiveMatter D (m v)) (fun _ ↦ basis n) (fun _ ↦ b) e
  have h1 : (system Λ fun v ↦ massiveMatter D (m v)).linkEmb e (constProj μ hD)
      (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k) =
        productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k := by
    refine (hfac.apply_basis _ k).trans ?_
    simp only [hk, constProj_vacuum hb, b.repr_self]
    rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul, ← hk]
    exact congrArg _ (Prod.ext rfl (Function.update_eq_self e _))
  have h2 : IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      ((system Λ fun v ↦ massiveMatter D (m v)).linkEmb e (constProj μ hD))
      ((system Λ fun v ↦ massiveMatter D (m v)).linkEmb e (constProj μ hD)) := by
    refine isAdjoint_linkEmb (bL := fun _ : E ↦ b) fun f f' ↦ ?_
    rw [← hb.haarInner_eq, ← hb.haarInner_eq, haarInner_constProj]
  have h1j : (system Λ fun v ↦ massiveMatter D (m v)).linkEmb e (constProj μ hD)
      (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) j) =
        productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) j := by
    refine (hfac.apply_basis _ j).trans ?_
    simp only [hj, constProj_vacuum hb, b.repr_self]
    rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul, ← hj]
    exact congrArg _ (Prod.ext rfl (Function.update_eq_self e _))
  have h3 : ∀ v, (system Λ fun v ↦ massiveMatter D (m v)).matterEmb v
      ((system Λ fun v ↦ massiveMatter D (m v)).matter v).number
        (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k) =
        ((k.1 v).card : ℂ) • productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k := fun v ↦ by
    have h4 := matterEmb_productBasis Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m v))
      (fun _ ↦ basis n) (fun _ ↦ b) v (A := totalNumber n) (w := fun s : Finset n ↦ s.card)
      (fun s ↦ by rw [totalNumber_basis, Complex.ofReal_natCast]) k
    rwa [Complex.ofReal_natCast] at h4
  have h5 := (system Λ fun v ↦ massiveMatter D (m v)).corner_hopTerm_mul_hopTerm_apply
    (τ := fun _ ↦ parity) hS.string hS.car hP hne t h1 (h3 _) (h3 _) Fintype.card_ne_zero
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h6 : ‖t e‖ ^ 2 * Fintype.card n * (1 - wallEnergy (Fintype.card n) (k.1 (Λ.src e)).card
      (k.1 (Λ.dst e)).card) =
        ‖t e‖ ^ 2 * (2 * Fintype.card n - (k.1 (Λ.src e)).card - (k.1 (Λ.dst e)).card) := by
    rw [wallEnergy]
    rcases hf.ends e with ⟨-, h7⟩ | ⟨h7, -⟩
    · rw [hv _ (.inr rfl) (by rw [h7]; linarith [hf.pos]), card_univ]
      field_simp
      ring
    · rw [hv _ (.inl rfl) (by rw [h7]; linarith [hf.pos]), card_univ]
      field_simp
      ring
  rw [h6] at h5
  rw [← basisInner_basis_left]
  conv_lhs => rw [← h1j]
  rw [h2]
  refine (congrArg _ h5).trans ?_
  rw [map_smul, basisInner_basis_left, smul_eq_mul, mul_comm]

/-! ### The perturbation of the degenerate vacuum -/

variable (n Λ t) in
/-- The part of the number of fermions that belongs to a link, for the energy `δ` of a hop. -/
def linkPart (δ : ℝ) : P ⊕ E → (V → Finset n) × (E → κ) → ℝ :=
  Sum.elim (fun _ _ ↦ 0) fun e q ↦
    ‖t e‖ ^ 2 / δ * ((q.1 (Λ.src e)).card + (q.1 (Λ.dst e)).card - Fintype.card n)

variable (plaq) in
/-- The energies of the states created by the terms. -/
def freeCreationEnergy (σ m₀ : ℝ) : P ⊕ E → ℝ :=
  Sum.elim (fun p ↦ σ * (plaq p).2.length) fun _ ↦ σ + m₀

variable (D Λ plaq β t b o) in
/-- The norms squared of the states created by the terms from the empty free sublattice. -/
def creationNormSq : P ⊕ E → ℝ :=
  Sum.elim (loopNormSq D Λ b plaq β o) fun e ↦ ‖t e‖ ^ 2 * Fintype.card n

/-- On a regular lattice with hopping amplitudes of one absolute value the parts of the links add up
to the number of all fermions, up to constants. -/
theorem sum_linkPart [Fintype P] {δ θ : ℝ} (hθ : ∀ e, ‖t e‖ = θ) {z₀ : ℕ}
    (hz₀ : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} = z₀) (hne : ∀ e, Λ.src e ≠ Λ.dst e)
    (q : (V → Finset n) × (E → κ)) :
    ∑ i : P ⊕ E, linkPart n Λ t δ i q =
      θ ^ 2 / δ * (z₀ * ∑ v, ((q.1 v).card : ℝ) - Fintype.card n * Fintype.card E) := by
  rw [Fintype.sum_sum_type]
  simp only [linkPart, Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add, hθ, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm (Fintype.card E : ℝ)]
  congr 1
  have h1 : ∀ e, ((q.1 (Λ.src e)).card + (q.1 (Λ.dst e)).card : ℝ) =
      ∑ v, if v = Λ.src e ∨ v = Λ.dst e then ((q.1 v).card : ℝ) else 0 := fun e ↦ by
    rw [← Finset.sum_filter, show (Finset.univ.filter fun v ↦ v = Λ.src e ∨ v = Λ.dst e) =
      {Λ.src e, Λ.dst e} by ext v; simp, Finset.sum_pair (hne e)]
  rw [Finset.sum_congr rfl fun e _ ↦ h1 e, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_filter, sum_const, hz₀, nsmul_eq_mul]

/-- **The terms do not return to the vacuum in pairs of different terms.** -/
theorem cross_hermitianCoupling (hb : IsLinkBasis μ hD hU T b ev o c) (hC0 : C ≠ 0)
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) (hf : IsFreeSublattice Λ m m₀)
    (hlen : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (hlen2 : ∀ p, 2 ≤ (plaq p).2.length)
    (hinj : Function.Injective fun p ↦ (plaq p).2.links) {i i' : P ⊕ E} (hii : i ≠ i')
    {k j : (V → Finset n) × (E → κ)}
    (hk : ∀ l ∈ couplingSupport Λ plaq i ∪ couplingSupport Λ plaq i', ¬freeExc m o l k)
    (hj : ∀ l ∈ couplingSupport Λ plaq i ∪ couplingSupport Λ plaq i', ¬freeExc m o l j) :
    (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      (hermitianCoupling D Λ m plaq β t i (hermitianCoupling D Λ m plaq β t i'
        (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k))) j = 0 := by
  classical
  set B := productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b with hB
  -- a term excites all its links
  have hall : ∀ (i : P ⊕ E) (k q : (V → Finset n) × (E → κ)),
      (∀ l ∈ couplingSupport Λ plaq i, ¬freeExc m o l k) →
      B.repr (hermitianCoupling D Λ m plaq β t i (B k)) q ≠ 0 →
        ∀ e, .inr e ∈ couplingSupport Λ plaq i → q.2 e ≠ o := by
    rintro (p | e) k q hk hq e' he'
    · exact (creation_loop hb hC0 hC (hlen p) (fun e he ↦ not_not.1 (hk (.inr e)
        (by simpa [couplingSupport] using he))) hq).2.1 e' (by simpa [couplingSupport] using he')
    · have h1 : e' = e := by simpa [couplingSupport] using he'
      subst h1
      have h2 := (creation_hop hb hf hC (not_not.1 (hk (.inr e') (by simp [couplingSupport])))
        (fun v hv hm ↦ by_contra fun h3 ↦ hk (.inl v) (by
          simpa [couplingSupport] using hv) ⟨hm, h3⟩) hq).1
      exact fun h3 ↦ hC0 (by rw [← h2, h3, hb.ev_vacuum])
  -- a link of one term that is not a link of the other one stays excited
  have hstay : ∀ (i i' : P ⊕ E) (k j : (V → Finset n) × (E → κ)) (e : E),
      (∀ l ∈ couplingSupport Λ plaq i', ¬freeExc m o l k) → j.2 e = o →
      .inr e ∈ couplingSupport Λ plaq i' → .inr e ∉ couplingSupport Λ plaq i →
      B.repr (hermitianCoupling D Λ m plaq β t i
        (hermitianCoupling D Λ m plaq β t i' (B k))) j = 0 := by
    intro i i' k j e hk hj he' he
    by_contra h1
    obtain ⟨q, hq, h2⟩ := exists_repr_ne_zero_of_apply h1
    exact (freeExc_iff o i he h2).2 (hall i' k q hk hq e he') hj
  have hsep : ∃ e, (.inr e ∈ couplingSupport Λ plaq i' ∧ .inr e ∉ couplingSupport Λ plaq i) ∨
      (.inr e ∈ couplingSupport Λ plaq i ∧ .inr e ∉ couplingSupport Λ plaq i') := by
    by_contra! h
    exact link_ne_of_ne hlen hlen2 hinj hii fun e ↦ ⟨fun h1 ↦ (h e).2 h1, fun h1 ↦ (h e).1 h1⟩
  obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hsep
  · exact hstay i i' k j e (fun l hl ↦ hk l (mem_union_right _ hl))
      (not_not.1 (hj (.inr e) (mem_union_right _ h1))) h1 h2
  · have h3 := hstay i' i j k e (fun l hl ↦ hj l (mem_union_left _ hl))
      (not_not.1 (hk (.inr e) (mem_union_left _ h1))) h1 h2
    have h4 := isAdjoint_hermitianCoupling (D := D) (Λ := Λ) (m := m) (plaq := plaq) (β := β)
      (t := t) hb.haarInner_eq
    rw [← hB] at h4
    rw [← basisInner_basis_left, ← h4 i, ← h4 i', ← star_basisInner, basisInner_basis_left, h3,
      star_zero]

/-- The energy of the links and vertices of a product state. -/
theorem electric_add_mass_apply [Fintype P] [DecidableEq ι] {hT : IsColourBasis T}
    (hb : IsLinkBasis μ hD hU T b ev o c) (q : (V → Finset n) × (E → κ)) :
    massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m
        (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q) =
      ((∑ e, a₀ * ev (q.2 e) + ∑ v, m v * (q.1 v).card : ℝ) : ℂ) •
          productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q +
        ∑ i, hermitianCoupling D Λ m plaq β t i
          (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q) := by
  have h1 := sum_linkEmb_add_sum_matterEmb_apply Λ (fun _ : E ↦ gaugeLink D)
    (fun v ↦ massiveMatter D (m v)) (fun _ ↦ basis n) (fun _ ↦ b)
    (A := fun _ ↦ (a₀ : ℂ) • casimir T) (a := fun _ k ↦ a₀ * ev k)
    (fun _ k ↦ by rw [LinearMap.smul_apply, hb.casimir_eq, smul_smul, Complex.ofReal_mul])
    (B := fun v ↦ (m v : ℂ) • oneBody 1) (c := fun v r ↦ m v * r.card)
    (fun v r ↦ by rw [oneBody_one_eq_totalNumber, LinearMap.smul_apply, totalNumber_basis,
      smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast]) q
  rw [← h1, ← LinearMap.sum_apply, ← sum_hermitianCoupling hT (fun _ ↦ a₀), ← LinearMap.add_apply]
  congr 1
  rw [massiveHamiltonian, fermionicHamiltonian, Fintype.sum_sum_type, Fintype.sum_sum_type,
    add_assoc]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] in
/-- Every link with flux and every hole in the filled sublattice costs the energy `Δ`. -/
theorem add_le_of_freeExc (hf : IsFreeSublattice Λ m m₀) {Δ : ℝ} (hΔ : 0 ≤ Δ) (hm₀ : Δ ≤ m₀)
    (hev : ev o = 0) (hle : ∀ k ≠ o, Δ ≤ a₀ * ev k) (q : (V → Finset n) × (E → κ))
    (s : Finset (V ⊕ E)) (hs : ∀ l ∈ s, freeExc m o l q) :
    ∑ _ : E, a₀ * ev o + ∑ v, m v * (massiveVacuum n (m v)).card + Δ * #s ≤
      ∑ e, a₀ * ev (q.2 e) + ∑ v, m v * (q.1 v).card := by
  classical
  let r : V ⊕ E → ℝ := Sum.elim
    (fun v ↦ m v * (q.1 v).card - m v * (massiveVacuum n (m v)).card) fun e ↦ a₀ * ev (q.2 e)
  have h0 : ∀ l, 0 ≤ r l := by
    rintro (v | e)
    · simp only [r, Sum.elim_inl, massiveVacuum]
      have h1 : ((q.1 v).card : ℝ) ≤ Fintype.card n := by exact_mod_cast Finset.card_le_univ _
      rcases hf.eq_or v with h2 | h2
      · rw [h2]
        simp
      · rw [ite_eq_left (by rw [h2]; linarith [hf.pos]), card_univ, h2]
        nlinarith [hf.pos]
    · by_cases h1 : q.2 e = o
      · simp only [r, Sum.elim_inr, h1, hev, mul_zero, le_refl]
      · exact hΔ.trans (hle _ h1)
  have h1 : ∀ l ∈ s, Δ ≤ r l := by
    rintro (v | e) hl
    · obtain ⟨h2, h3⟩ := hs _ hl
      simp only [r, Sum.elim_inl, massiveVacuum, ite_eq_left h2, card_univ]
      have h4 : (q.1 v).card < Fintype.card n := by
        rw [← card_univ]
        exact Finset.card_lt_card ((Finset.subset_univ _).ssubset_of_ne h3)
      have h5 : ((q.1 v).card : ℝ) + 1 ≤ Fintype.card n := by exact_mod_cast h4
      rcases hf.eq_or v with h6 | h6
      · rw [h6] at h2
        exact absurd h2 (lt_irrefl _)
      · rw [h6]
        nlinarith [hf.pos]
    · exact hle _ (hs _ hl)
  have h2 : Δ * #s ≤ ∑ l, r l := calc
    Δ * #s = ∑ _ ∈ s, Δ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ l ∈ s, r l := Finset.sum_le_sum h1
    _ ≤ ∑ l, r l := Finset.sum_le_univ_sum_of_nonneg h0
  rw [Fintype.sum_sum_type] at h2
  simp only [r, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib] at h2
  simp only [hev, mul_zero, sum_const_zero, zero_add]
  linarith

/-- **The plaquettes and hopping terms as a perturbation of the vacuum with a free sublattice.** The
lattice is regular of degree `z₀`, the hopping amplitudes have one absolute value `θ`, the
plaquettes are as in `LGT.YangMills.isSecondOrderPerturbation`, and `64 z v ≤ Δ`. -/
theorem isDegenerateVacuum [Nonempty n] [Fintype P] [DecidableEq P] [DecidableEq ι]
    {hT : IsColourBasis T} (hb : IsLinkBasis μ hD hU T b ev o c)
    (hP : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) (hf : IsFreeSublattice Λ m m₀) (ha : 0 ≤ a₀)
    {Δ v θ : ℝ} (hΔ : 0 < Δ) (hac : Δ ≤ a₀ * c) (haC : Δ ≤ a₀ * C) (hm₀ : Δ ≤ m₀)
    (hlen : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (hlen2 : ∀ p, 2 ≤ (plaq p).2.length)
    (hlen4 : ∀ p, (plaq p).2.length ≤ 4) (hinj : Function.Injective fun p ↦ (plaq p).2.links)
    (hne : ∀ e, Λ.src e ≠ Λ.dst e) (hv : 0 ≤ v) (hβ : ∀ p, Fintype.card n * ‖β p‖ ≤ v)
    (hθ : ∀ e, ‖t e‖ = θ) (ht : ∀ e, Fintype.card n * ‖t e‖ ≤ v) {q z z₀ : ℕ}
    (hq : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ q)
    (hz : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} ≤ z)
    (hz₀ : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} = z₀) (hqz : q + 1 ≤ z)
    (hweak : 64 * z * v ≤ Δ) :
    IsDegenerateVacuum (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
      (fun q ↦ ∑ e, a₀ * ev (q.2 e) + ∑ v, m v * (q.1 v).card) (freeExc m o)
      (fun v ↦ massiveVacuum n (m v), fun _ ↦ o) (hermitianCoupling D Λ m plaq β t)
      (couplingBound n β t) (couplingSupport Λ plaq) (freeCreationEnergy plaq (a₀ * C) m₀)
      (creationNormSq D Λ b plaq β t o) (linkPart n Λ t (a₀ * C + m₀)) Δ (4 * z * v) 4 := by
  have hC0 : C ≠ 0 := fun h ↦ by rw [h, mul_zero] at haC; linarith
  have hδ : 0 < a₀ * C + m₀ := by linarith
  have hN : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hbound : ∀ i, 0 ≤ couplingBound n β t i := by
    rintro (p | e) <;> simp only [couplingBound, Sum.elim_inl, Sum.elim_inr] <;> positivity
  have hloopvac : ∀ {p} {k : (V → Finset n) × (E → κ)},
      (∀ l ∈ couplingSupport Λ plaq (.inl p), ¬freeExc m o l k) →
        ∀ e ∈ (plaq p).2.links, k.2 e = o := fun {p k} hk e he ↦
    not_not.1 (hk (.inr e) (by simpa [couplingSupport] using he))
  have hhopvac : ∀ {e} {k : (V → Finset n) × (E → κ)},
      (∀ l ∈ couplingSupport Λ plaq (.inr e), ¬freeExc m o l k) →
        k.2 e = o ∧ ∀ v, v = Λ.src e ∨ v = Λ.dst e → m v < 0 → k.1 v = univ := fun {e k} hk ↦
    ⟨not_not.1 (hk (.inr e) (by simp [couplingSupport])), fun v hv hm ↦ by_contra fun h3 ↦
      hk (.inl v) (by simpa [couplingSupport] using hv) ⟨hm, h3⟩⟩
  refine
    { apply_basis := electric_add_mass_apply hb, nonneg := hbound
      bounded := isL2Bounded_hermitianCoupling hb.haarInner_eq
      symm := isAdjoint_hermitianCoupling hb.haarInner_eq
      add_le := fun q s hs ↦ add_le_of_freeExc hf hΔ.le hm₀ hb.ev_vacuum (fun k hk ↦
        hac.trans (mul_le_mul_of_nonneg_left (hb.le_ev k hk) ha)) q s hs
      vacuum := ?_, gap_pos := hΔ, exc_iff := fun i l hl k j hj ↦ freeExc_iff o i hl hj
      commute := commute_hermitianCoupling, creation := ?_, gap_le := ?_
      cross := fun i i' k j hii hk hj ↦
        cross_hermitianCoupling hb hC0 hC hf hlen hlen2 hinj hii hk hj
      square := ?_, abs_le := ?_, conserved := ?_, nonempty := ?_, card_le := ?_
      strength_nonneg := by positivity, strength_le := ?_, weak := ?_, weak' := ?_ }
  · rintro (v | e) h
    · exact h.2 (ite_eq_left h.1)
    · exact h rfl
  · rintro (p | e) k j hk hj
    · obtain ⟨h1, h2, h3⟩ := creation_loop hb hC0 hC (hlen p) (hloopvac hk) hj
      have h4 : 0 < (plaq p).2.links.card := by rw [hlen]; exact two_pos.trans_le (hlen2 p)
      obtain ⟨e, he⟩ := Finset.card_pos.1 h4
      refine ⟨⟨.inr e, by simpa [couplingSupport] using he, h2 e he⟩, ?_⟩
      simp only [freeCreationEnergy, Sum.elim_inl, ← Finset.mul_sum, h1, h3]
      ring
    · obtain ⟨hk1, hk2⟩ := hhopvac hk
      obtain ⟨h1, h2, h3, -⟩ := creation_hop hb hf hC hk1 hk2 hj
      refine ⟨⟨.inr e, by simp [couplingSupport], fun h4 ↦ hC0 (by
        rw [← h1, h4, hb.ev_vacuum])⟩, ?_⟩
      have h4 : ∑ e', a₀ * ev (j.2 e') = ∑ e', a₀ * ev (k.2 e') + a₀ * C := by
        rw [← Finset.add_sum_erase _ _ (mem_univ e),
          ← Finset.add_sum_erase (a := e) _ (fun e' ↦ a₀ * ev (k.2 e')) (mem_univ e), h1, hk1,
          hb.ev_vacuum, Finset.sum_congr rfl fun e' he' ↦ by
            rw [h2 e' (Finset.ne_of_mem_erase he')]]
        ring
      simp only [freeCreationEnergy, Sum.elim_inr, h3, h4]
      ring
  · rintro (p | e)
    · have h1 : (1 : ℝ) ≤ (plaq p).2.length := by exact_mod_cast one_le_two.trans (hlen2 p)
      simp only [freeCreationEnergy, Sum.elim_inl]
      nlinarith
    · simp only [freeCreationEnergy, Sum.elim_inr]
      linarith
  · rintro (p | e) k j hk hj
    · rw [square_loop hb.haarInner_eq o (hloopvac hk) (hloopvac hj)]
      simp [creationNormSq, linkPart]
    · rw [square_hop hb hf hP (hhopvac hk).1 (hhopvac hj).1 (hhopvac hk).2]
      refine congrArg (fun r : ℝ ↦ _ * (r : ℂ)) ?_
      simp only [creationNormSq, freeCreationEnergy, linkPart, Sum.elim_inr]
      field_simp
      ring
  · rintro (p | e) k
    · simp only [linkPart, Sum.elim_inl, abs_zero]
      positivity
    · simp only [linkPart, couplingBound, Sum.elim_inr]
      have h1 : ((k.1 (Λ.src e)).card : ℝ) ≤ Fintype.card n := by
        exact_mod_cast Finset.card_le_univ _
      have h2 : ((k.1 (Λ.dst e)).card : ℝ) ≤ Fintype.card n := by
        exact_mod_cast Finset.card_le_univ _
      have h3 : |((k.1 (Λ.src e)).card : ℝ) + (k.1 (Λ.dst e)).card - Fintype.card n| ≤
          Fintype.card n := abs_le.2 ⟨by
            linarith [Nat.cast_nonneg (α := ℝ) (k.1 (Λ.src e)).card,
              Nat.cast_nonneg (α := ℝ) (k.1 (Λ.dst e)).card], by linarith⟩
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ ‖t e‖ ^ 2 / Δ * Fintype.card n := by
            gcongr
            linarith
        _ ≤ ‖t e‖ ^ 2 / Δ * (24 * Fintype.card n ^ 2) := by
            gcongr
            nlinarith
        _ = _ := by ring
  · rintro i k j hj
    rw [sum_linkPart hθ hz₀ hne, sum_linkPart hθ hz₀ hne]
    have h1 : ∑ v, ((j.1 v).card : ℝ) = ∑ v, ((k.1 v).card : ℝ) := by
      rcases i with p | e
      · obtain ⟨p', -, -, hj'⟩ := exists_path_of_repr_loopTerm Λ (fun _ ↦ gaugeLink D)
          (fun v ↦ massiveMatter D (m v)) (fun _ ↦ basis n) (fun _ ↦ b) plaq β hj
        rw [(eq_of_repr_wilsonLoop Λ _ _ _ _ hj').1]
      · change (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
          ((system Λ fun v ↦ massiveMatter D (m v)).hopTerm (fun _ ↦ parity) t e _) j ≠ 0 at hj
        rw [hopTerm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add,
          map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply] at hj
        by_cases h5 : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
          ((system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity)
            (.forward e (.nil (Λ.dst e)))
              (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k)) j = 0
        · rw [h5, smul_zero, zero_add] at hj
          simpa using sum_card_of_repr_fermionHopping (fun _ ↦ 1) _ (right_ne_zero_of_smul hj)
        · simpa using sum_card_of_repr_fermionHopping (fun _ ↦ 1) _ h5
    rw [h1]
  · rintro (p | e)
    · have h4 : 0 < (plaq p).2.links.card := by rw [hlen]; exact two_pos.trans_le (hlen2 p)
      obtain ⟨e, he⟩ := Finset.card_pos.1 h4
      exact ⟨.inr e, by simpa [couplingSupport] using he⟩
    · exact ⟨.inr e, by simp [couplingSupport]⟩
  · exact card_couplingSupport_le hlen hlen4
  · intro l
    rw [← Finset.mul_sum]
    linarith [sum_couplingBound_le hβ ht hv hq hz hqz l]
  · linarith
  · push_cast
    linarith

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] in
/-- The product states in a state with `N₀` fermions have `N₀` fermions. -/
theorem sum_card_of_mem_numberSector {N₀ : ℕ}
    {x : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hx : x ∈ numberSector D Λ m N₀)
    {q : (V → Finset n) × (E → κ)}
    (hq : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr x q ≠ 0) :
    ∑ v, (q.1 v).card = N₀ := by
  have h1 : fermionNumber D Λ m x = (N₀ : ℂ) • x := by
    have h2 := (Submodule.mem_inf.1 hx).2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
    exact h2
  have h2 : ∀ q : (V → Finset n) × (E → κ), fermionNumber D Λ m
      (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q) = ((∑ v, (q.1 v).card : ℕ) : ℂ) •
        productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q := fermionNumber_productBasis
  exact Nat.cast_injective (eq_of_eigenvector_of_repr_ne_zero h2 h1 hq)

/-- **The energy of the states with `N₀` fermions above the vacuum with a free sublattice, to second
order**, with an error proportional to the volume. -/
theorem mul_le_re_massiveHamiltonian [Nonempty n] [Fintype P] [DecidableEq ι]
    {hT : IsColourBasis T} (hb : IsLinkBasis μ hD hU T b ev o c)
    (hP : (gaugeLink D).IsFluxFree (constProj μ hD))
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) (hf : IsFreeSublattice Λ m m₀) (ha : 0 ≤ a₀)
    {Δ v θ : ℝ} (hΔ : 0 < Δ) (hac : Δ ≤ a₀ * c) (haC : Δ ≤ a₀ * C) (hm₀ : Δ ≤ m₀)
    (hlen : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (hlen2 : ∀ p, 2 ≤ (plaq p).2.length)
    (hlen4 : ∀ p, (plaq p).2.length ≤ 4) (hinj : Function.Injective fun p ↦ (plaq p).2.links)
    (hne : ∀ e, Λ.src e ≠ Λ.dst e) (hv : 0 ≤ v) (hβ : ∀ p, Fintype.card n * ‖β p‖ ≤ v)
    (hθ : ∀ e, ‖t e‖ = θ) (ht : ∀ e, Fintype.card n * ‖t e‖ ≤ v) {q z z₀ : ℕ}
    (hq : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ q)
    (hz : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} ≤ z)
    (hz₀ : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} = z₀) (hqz : q + 1 ≤ z)
    (hweak : 64 * z * v ≤ Δ) {N₀ : ℕ} {x : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hx : x ∈ numberSector D Λ m N₀) :
    (∑ x, m x * (massiveVacuum n (m x)).card -
        ∑ p, loopNormSq D Λ b plaq β o p / (a₀ * C * (plaq p).2.length) -
          Fintype.card E * (θ ^ 2 * Fintype.card n / (a₀ * C + m₀)) +
            θ ^ 2 / (a₀ * C + m₀) * (z₀ * N₀ - Fintype.card n * Fintype.card E) -
              8192 * (z * v / Δ) ^ 2 * v * (Fintype.card P + Fintype.card E)) *
        (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) x x).re ≤
      (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) x
        (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m x)).re := by
  classical
  have h := isDegenerateVacuum (β := β) (hT := hT) hb hP hC hf ha hΔ hac haC hm₀ hlen hlen2 hlen4
    hinj hne hv hβ hθ ht hq hz hz₀ hqz hweak
  have h1 := h.mul_le_re_basisInner (x := x)
    (ν := θ ^ 2 / (a₀ * C + m₀) * (z₀ * N₀ - Fintype.card n * Fintype.card E)) fun k hk ↦ by
      rw [sum_linkPart hθ hz₀ hne, ← sum_card_of_mem_numberSector hx hk]
      push_cast
      rfl
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (re_basisInner_self_nonneg _)) h1
  have h2 : ∑ i, couplingBound n β t i ≤ 2 * v * (Fintype.card P + Fintype.card E) := by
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
  have h3 : 16 * ((4 : ℕ) * (4 * z * v) / Δ) ^ 2 * ∑ i, couplingBound n β t i ≤
      8192 * (z * v / Δ) ^ 2 * v * (Fintype.card P + Fintype.card E) := by
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    push_cast
    ring
  rw [Fintype.sum_sum_type]
  simp only [creationNormSq, freeCreationEnergy, Sum.elim_inl, Sum.elim_inr, hθ, hb.ev_vacuum,
    mul_zero, sum_const_zero, zero_add, sum_const, card_univ, nsmul_eq_mul] at h3 ⊢
  linarith

end Free

end YangMills

end LGT

end
