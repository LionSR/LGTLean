/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupExpansionPEPS
import LGTLean.Examples.CompactGroupFermionExpansion
import LGTLean.Models.YangMills.FermionNetworkSites
import LGTLean.Models.YangMills.GaugeProductSymmetry
import LGTLean.States.PEPS.Fermionic.GroundVectorNetwork

/-!
# Fermionic tensor networks at strong coupling with heavy fermions

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact group of `N × N` matrices with canonical fermions at the vertices, without
a cutoff, on a finite lattice (`LGTLean/Examples/CompactGroupFermionExpansion.lean`). Let at most
`d` terms involve a given link or vertex, where a plaquette involves its four links **and their
ends**, let `Δ` be a lower bound of the energies of a link and of a vertex above the lowest one, let
`|β_p|, |t_e| ≤ B` and `lam > 1`. If

`23040 e d² N² B lam ≤ Δ`, `e = exp 1`,

then `H` has a normalized gauge-invariant ground vector `Ω` with the gap `(4/5) Δ` on all states,
and for every `0 < ε ≤ 1` a gauge-invariant vector within `ε` of `Ω` is a multiple of the state of a
**fermionic** projected entangled pair state with a bond space of dimension at most

`4 (1 + 2 (K/ε)^w)`, `w = log (8 e d Z^8 / z^4) / log lam`,

`K` the number of links and vertices
(`LGT.YangMills.IsLinkBasis.exists_groundVector_fermionicNetwork`). The numbers `z` and `Z` depend
on the group and the matter only.

* The network lives on the graph of the links and vertices, with the bonds from every link to its
  two ends (`LGT.YangMills.MatterSites.halfLinks`). The tensors of the vertices have the fermion
  modes as physical indices, those of the links have no modes and depend on the state of the link as
  a parameter (`LGT.FermionicPEPS.HasFermionicNetwork`).
* **No element of the gauge group has to act as the parity of the fermions.** `SU(N)` is covered for
  every `N ≥ 2`, in particular `SU(3)`
  (`LGT.YangMills.exists_groundVector_fermionicNetwork_specialUnitary`). The networks of
  `LGTLean/Examples/CompactGroupFermionPEPS.lean` need such an element.

**What is not proved.** The state of the network is gauge invariant; the individual tensors are not
shown to transform covariantly. The condition is one of strong coupling and heavy fermions at a
fixed lattice spacing, sufficient and not sharp. Nothing is said about light fermions, smaller `g` or a continuum limit.
-/

open Finset ManyBody Matrix MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum
  LGT.FermionicPEPS
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites

section Modes

variable {V E : Type*}

variable (E) in
/-- The fermion modes of the links and vertices: a link has none. -/
def siteModes (n : V → Type*) : E ⊕ V → Type _
  | .inl _ => PEmpty
  | .inr v => n v

instance (n : V → Type*) [∀ v, Fintype (n v)] : ∀ s, Fintype (siteModes E n s)
  | .inl _ => inferInstanceAs (Fintype PEmpty)
  | .inr v => inferInstanceAs (Fintype (n v))

instance (n : V → Type*) [∀ v, LinearOrder (n v)] : ∀ s, LinearOrder (siteModes E n s)
  | .inl _ => inferInstanceAs (LinearOrder PEmpty)
  | .inr v => inferInstanceAs (LinearOrder (n v))

/-- A rank of a finite set. -/
def finiteRank (α : Type*) [Fintype α] : α ↪ ℕ :=
  (Fintype.equivFin α).toEmbedding.trans Fin.valEmbedding

end Modes

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]

/-- **The vector `φ` is a multiple of the state of a fermionic network** on the links and vertices
of the lattice `Λ`, with a bond space of dimension at most `χ`: for the order `r` of the vertices,
the modes `n' v` at the vertex `v`, and the parities `q` of the states of the matter relative to
`μ₀`. -/
def HasFermionicLinkNetwork (Λ : Lattice V E) (q : V → m → ℂ) (μ₀ : m) (r : V ↪ ℕ)
    (n' : V → Type*) [∀ v, Fintype (n' v)] [∀ v, LinearOrder (n' v)] (χ : ℝ)
    (φ : ConfigL2 (E ⊕ V) (κ × m)) : Prop :=
  letI := rankOrder (siteRank V E r)
  letI := rankOrder (finiteRank (E × Bool))
  HasFermionicNetwork (halfLinks Λ) (vertexParity q μ₀) (siteModes E n') χ φ

/-- **The conclusions of the theorem on fermionic networks**, for the Hamiltonian
`H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` with the
Jordan–Wigner strings of the order `r` of the vertices, a vector `Ω`, a number `E₀`, an energy `Δ`
and a bound `χ ε` of the dimension of the bond space for the accuracy `ε`. The idle factors of the
sites have the energies `a₀ E²` and `Δ`. -/
structure IsFermionicNetworkGroundVector (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
    (ev : κ → ℝ) (μ₀ : m) (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm))
    (τ : V → Module.End ℂ Mm) (q : V → m → ℂ) (r : V ↪ ℕ) (plaq : P → Σ x : V, Λ.Path x x)
    (a : E → ℝ) (M : V → m → ℝ) (β : P → ℂ) (t : E → ℂ) (a₀ Δ : ℝ) (n' : V → Type*)
    [∀ v, Fintype (n' v)] [∀ v, LinearOrder (n' v)] (χ : ℝ → ℝ)
    (Ω : ConfigL2 (E ⊕ V) (κ × m)) (E₀ : ℝ) : Prop where
  /-- `Ω` is normalized, `H Ω = E₀ Ω`, and `H ≥ E₀ + (4/5) Δ` on the states orthogonal to `Ω`, with
  or without static charges. -/
  isGapped : FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ μ₀ M s (k s))
    (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) Ω E₀ (4 / 5 * Δ)
  /-- `Ω` is gauge invariant. -/
  gauge_invariant : ∀ g, MatterSites.gaugeL2 b bm Λ matter g Ω = Ω
  /-- For every accuracy there is a gauge-invariant fermionic network near `Ω`. -/
  network : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ φ : ConfigL2 (E ⊕ V) (κ × m), ‖φ - Ω‖ ≤ ε ∧
    (∀ g, MatterSites.gaugeL2 b bm Λ matter g φ = φ) ∧
    HasFermionicLinkNetwork Λ q μ₀ r n' (χ ε) φ

/-- A larger bound of the dimension of the bond space. -/
theorem IsFermionicNetworkGroundVector.mono {b : Module.Basis κ ℂ (Space D)}
    {bm : Module.Basis m ℂ Mm} {ev : κ → ℝ} {μ₀ : m} {Λ : Lattice V E}
    {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {r : V ↪ ℕ}
    {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {M : V → m → ℝ} {β : P → ℂ} {t : E → ℂ} {a₀ Δ : ℝ}
    {n' : V → Type*} [∀ v, Fintype (n' v)] [∀ v, LinearOrder (n' v)] {χ χ' : ℝ → ℝ}
    {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ}
    (h : IsFermionicNetworkGroundVector b bm ev μ₀ Λ matter τ q r plaq a M β t a₀ Δ n' χ Ω E₀)
    (hχ : ∀ ε, 0 < ε → ε ≤ 1 → χ ε ≤ χ' ε) :
    IsFermionicNetworkGroundVector b bm ev μ₀ Λ matter τ q r plaq a M β t a₀ Δ n' χ' Ω E₀ where
  isGapped := h.isGapped
  gauge_invariant := h.gauge_invariant
  network ε hε hε1 := by
    obtain ⟨φ, h1, h2, h3⟩ := h.network ε hε hε1
    let _ := rankOrder (siteRank V E r)
    let _ := rankOrder (finiteRank (E × Bool))
    exact ⟨φ, h1, h2, HasFermionicNetwork.mono h3 (hχ ε hε hε1)⟩

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {bm : Module.Basis m ℂ Mm}
  {μ₀ : m} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}
  {M : V → m → ℝ} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ}

/-- **The energy of a site above the vacuum**: at least `Δ`. -/
theorem IsLinkBasis.siteWeight_vacuum_and_le
    (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c)
    {Δ a₀ : ℝ} (hΔ : 0 < Δ) (ha : ∀ e, Δ ≤ a e * c) (ha₀ : Δ ≤ a₀ * c) (hMv : ∀ v, M v μ₀ = 0)
    (hM : ∀ v, ∀ ν ≠ μ₀, Δ ≤ M v ν) (s : E ⊕ V) :
    siteWeight ev a a₀ Δ μ₀ M s (o, μ₀) = 0 ∧
      ∀ x ≠ (o, μ₀), Δ ≤ siteWeight ev a a₀ Δ μ₀ M s x := by
  have hev0 : ev o = 0 := hb.ev_vacuum
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hev0]
    · exact hc.le.trans (hb.le_ev k hk)
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rcases s with e | v
    · simp [siteWeight, electricWeight, matterWeight, hev0]
    · simp [siteWeight, electricWeight, matterWeight, hev0, hMv]
  have hw0 : Δ ≤ electricWeight (V := V) a a₀ s * c := by
    rcases s with e | v
    exacts [ha e, ha₀]
  have hw1 : 0 ≤ electricWeight (V := V) a a₀ s :=
    (pos_of_mul_pos_left (hΔ.trans_le hw0) hc.le).le
  have hm0 : x.2 ≠ μ₀ → Δ ≤ matterWeight Δ μ₀ M s x.2 := fun h ↦ by
    rcases s with e | v
    · exact (ite_eq_right h).ge
    · exact hM v _ h
  have hm1 : 0 ≤ matterWeight Δ μ₀ M s x.2 := by
    by_cases h : x.2 = μ₀
    · rw [h]
      rcases s with e | v
      · exact (ite_eq_left rfl).ge
      · exact (hMv v).ge
    · exact hΔ.le.trans (hm0 h)
  by_cases h5 : x.1 = o
  · exact (hm0 fun h6 ↦ hx (Prod.ext h5 h6)).trans
      (le_add_of_nonneg_left (mul_nonneg hw1 (hev _)))
  · exact (hw0.trans (mul_le_mul_of_nonneg_left (hb.le_ev _ h5) hw1)).trans
      (le_add_of_nonneg_right hm1)

open Classical in
/-- **Fermionic tensor networks at strong coupling with heavy fermions, for a compact gauge group on
any finite lattice, to any accuracy and without a cutoff.** Let every plaquette have four different
links, let a link or vertex be in at most `d ≥ 1` of the sets `networkSites`, let `0 < Δ ≤ a_e c`,
let the energy `M_v` vanish on the gauge-invariant state `μ₀` and be at least `Δ` on the others, and
let `|β_p| ≤ B`, `|t_e| ≤ B`. Let `f` be a height of the states of a link that a link variable
raises by at most one, `f o = 0`, with `Σ z^{f k} ≤ Z` over the states of a site, `0 < z ≤ 1`. If
`23040 e d² N² B lam ≤ Δ`, `lam > 1`, `N ≥ 1` the size of the matrices, there is a ground vector
with the properties of `LGT.YangMills.IsFermionicNetworkGroundVector`: normalized, gauge invariant,
with the gap `(4/5) Δ` on all states, and for every `0 < ε ≤ 1` within `ε` of a gauge-invariant
fermionic projected entangled pair state with a bond space of dimension at most `4 (1 + 2 (K/ε)^w)`,
`w = log (8 e d Z^8 / z^4) / log lam`, `K` the number of links and vertices. -/
theorem IsLinkBasis.exists_groundVector_fermionicNetwork [Nonempty n] [Nonempty V]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hc : 0 < c)
    (hF : IsFermionMatter bm matter τ q) (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hfo : f o = 0) (hp : ∀ p, (plaq p).2.linkList.Nodup) (h4 : ∀ p, (plaq p).2.links.card = 4)
    {d : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ s, (univ.filter fun p ↦ s ∈ networkSites plaq p).card ≤ d)
    {Δ B a₀ : ℝ} (hΔ : 0 < Δ) (ha : ∀ e, Δ ≤ a e * c) (ha₀ : Δ ≤ a₀ * c)
    (hMv : ∀ v, M v μ₀ = 0) (hM : ∀ v, ∀ ν ≠ μ₀, Δ ≤ M v ν)
    (hMg : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun ν ↦ (M v ν : ℂ)))
    (hμ : ∀ v g, ((matter v).charge g).val (bm μ₀) = bm μ₀)
    (hB : 0 ≤ B) (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B) {z Z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hZ : ∀ w : Finset (κ × m), ∑ k ∈ w, z ^ f k.1 ≤ Z) {lam : ℝ} (hlam : 1 < lam)
    (hstrong : 23040 * Real.exp 1 * d ^ 2 * (Fintype.card n : ℝ) ^ 2 * B * lam ≤ Δ) (r : V ↪ ℕ)
    (n' : V → Type*) [∀ v, Fintype (n' v)] [∀ v, LinearOrder (n' v)] :
    ∃ (Ω : ConfigL2 (E ⊕ V) (κ × m)) (E₀ : ℝ),
      IsFermionicNetworkGroundVector b bm ev μ₀ Λ matter τ q r plaq a M β t a₀ Δ n'
        (fun ε ↦ 4 * (1 + 2 * (Fintype.card (E ⊕ V) / ε) ^
          (Real.log (Real.exp 1 * 8 * d * (Z ^ 8 / z ^ 4)) / Real.log lam))) Ω E₀ := by
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  set ρ : ℝ := 1 / (40 * lam * d) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ : ρ < 1 := by
    rw [hρdef, div_lt_one (by positivity)]
    nlinarith
  have h40 : ∀ p, (plaq p).2.steps.length = 4 := fun p ↦ by
    rw [← h4 p, Lattice.Path.length_steps, ← Lattice.Path.length_linkList]
    rw [Lattice.Path.links_eq_toFinset_linkList, List.toFinset_card_of_nodup (hp p)]
  have hlinks : ∀ p, (plaq p).2.links.Nonempty := fun p ↦ card_pos.1 (by rw [h4 p]; norm_num)
  have hsites := hb.siteWeight_vacuum_and_le (V := V) hc hΔ ha ha₀ hMv hM
  have hw : IsWeakCoupling (fun _ : E ⊕ V ↦ (o, μ₀)) (siteWeight ev a a₀ Δ μ₀ M)
      (networkSites plaq) Δ (√2 ^ 8 * (2 * N ^ 2 * (B / ρ))) 8 d :=
    { energy_vacuum := fun s ↦ (hsites s).1
      le_energy := fun s x hx ↦ (hsites s).2 x hx
      gap_pos := hΔ
      card_support_le := card_networkSites_le h40 h4
      one_le := by norm_num
      card_terms_le := fun s ↦ by convert hd s
      nonneg := by positivity
      weak := by
        have h1 : √2 ^ 8 = (16 : ℝ) := by
          rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt zero_le_two]
          norm_num
        rw [h1]
        refine le_trans (le_of_eq ?_) hstrong
        rw [hρdef]
        push_cast
        field_simp
        ring }
  have hcard : ∀ s, (univ.filter fun s' ↦
      ∃ p, s ∈ networkSites plaq p ∧ s' ∈ networkSites plaq p).card ≤ 8 * d := fun s ↦ by
    calc _ ≤ ((univ.filter fun p ↦ s ∈ networkSites plaq p).biUnion (networkSites plaq)).card :=
          card_le_card fun s' hs' ↦ by
            obtain ⟨p, h1, h2⟩ := (mem_filter.1 hs').2
            exact mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_univ p, h1⟩, h2⟩
      _ ≤ (univ.filter fun p ↦ s ∈ networkSites plaq p).card * 8 :=
          card_biUnion_le_card_mul _ _ _ fun p _ ↦ card_networkSites_le h40 h4 p
      _ ≤ d * 8 := Nat.mul_le_mul_right 8 (hd s)
      _ = 8 * d := mul_comm _ _
  have hexp : Real.exp (1 / 2) ≤ 5 / 3 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    refine abs_le_of_sq_le_sq' (?_ : Real.exp (1 / 2) ^ 2 ≤ (5 / 3) ^ 2) (by norm_num) |>.2
    rw [h1]
    norm_num
    linarith
  have hq : lam * ρ * (8 * d : ℕ) * Real.exp (1 / 2) ≤ 1 / 3 := by
    have h1 : lam * ρ * (8 * d : ℕ) = 1 / 5 := by
      rw [hρdef]
      push_cast
      field_simp
      norm_num
    rw [h1]
    linarith
  have hgap : 4 / 5 * Δ ≤ Δ - 2 * Real.exp 1 * (√2 ^ 8 * (2 * N ^ 2 * (B / ρ))) * d := by
    have h1 := hw.weak
    push_cast at h1
    linarith
  have hρB : ρ * (2 * N ^ 2 * (B / ρ)) = 2 * N ^ 2 * B := by field_simp
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hsa := hF.isSelfAdjoint (Λ := Λ) (plaq := plaq) (β := β) (t := t) hf r
  have hnorm := fun p ↦ (hF.norm_fermionCoupling_le (Λ := Λ) (plaq := plaq) hf r hβ ht
    p).trans_eq hρB.symm
  let _ := rankOrder (siteRank V E r)
  let _ := rankOrder (finiteRank (E × Bool))
  -- the states of the matter are finitely many
  have hm : Finite m := by
    refine not_infinite_iff_finite.1 fun hinf ↦ ?_
    obtain ⟨w, hw⟩ := Infinite.exists_subset_card_eq m (⌊Z⌋₊ + 1)
    have h1 := hZ (w.map ⟨fun ν ↦ (o, ν), fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩)
    rw [sum_map] at h1
    have h2 : ∑ _ν ∈ w, z ^ f o ≤ Z := h1
    rw [hfo, pow_zero, sum_const, hw, nsmul_eq_mul, mul_one] at h2
    exact absurd h2 (not_le.2 (by exact_mod_cast Nat.lt_floor_add_one Z))
  have hloc := hF.isLocalFor_networkSites (Λ := Λ) (plaq := plaq) (β := β) (t := t) hf r o μ₀
  obtain ⟨Ω, E₀, hΩ, hnet⟩ := FermionicPEPS.exists_groundVector_fermionicNetwork
    (vertexParity_vacuum q o μ₀) (siteModes E n') (halfLinks Λ) hloc hρ0 hρ hw hsa hnorm
    (isSiteConnected_networkSites hlinks) hd1 (by omega) (fun s ↦ by convert hcard s) hlam.le hq
    (f := fun k ↦ f k.1) hfo (r := 4) (by norm_num) (hF.sum_height_le hf r h40) hz hz1 hZ
    (hF.isProductSymmetry_gaugeL2 (Λ := Λ) hl hr hT hb.casimir_eq (electricWeight a a₀)
      (matterWeight Δ μ₀ M) hMg hb.vacuum hμ r)
    (fun g p ↦ hF.commute_gaugeL2 hf r hl hr g p)
    (exists_finset_blocks hT hb.casimir_eq hb.finite)
  refine ⟨Ω, E₀,
    { isGapped := ⟨hΩ.norm_eq_one, hΩ.eigen, fun y hy hy0 ↦ (mul_le_mul_of_nonneg_right
        (by linarith) (sq_nonneg _)).trans (hΩ.gap y hy hy0)⟩
      gauge_invariant := fun g ↦ hloc.map_eq hρ0 hρ hw hsa hnorm hΩ
        (MatterSites.gaugeL2_isometry hl hr hF.unitary g)
        (MatterSites.cut_gaugeL2 hl hr hF.unitary hT hb.casimir_eq (electricWeight a a₀)
          (matterWeight Δ μ₀ M) hMg g)
        (.sum_right _ _ _ fun p _ ↦ hF.commute_gaugeL2 hf r hl hr g p)
        (MatterSites.gaugeL2_vacuum hl hr hF.unitary hb.vacuum hμ g)
      network := fun ε hε hε1 ↦ ?_ }⟩
  -- the order of the truncation
  set K : ℝ := (Fintype.card (E ⊕ V) : ℝ) with hKdef
  have hK : 1 ≤ K := by
    have h1 : 0 < Fintype.card (E ⊕ V) :=
      Fintype.card_pos_iff.2 ((inferInstance : Nonempty V).map Sum.inr)
    rw [hKdef]
    exact_mod_cast h1
  have hKε : 1 ≤ K / ε := (one_le_div hε).2 (hε1.trans hK)
  set M' : ℕ := ⌈Real.log (K / ε) / Real.log lam⌉₊ - 1 with hM'
  obtain ⟨φ, h1, -, hinv, h2⟩ := hnet M' (ε / 2) (by linarith)
  have hZ1 : 1 ≤ Z := by
    have h3 := hZ {(o, μ₀)}
    rwa [sum_singleton, hfo, pow_zero] at h3
  have hbase : 1 ≤ Real.exp 1 * (8 : ℕ) * d * (Z ^ 8 / z ^ 4) := by
    have h3 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h4 : 1 ≤ Z ^ 8 / z ^ 4 := (one_le_div (by positivity)).2
      ((pow_le_one₀ hz.le hz1).trans (one_le_pow₀ hZ1))
    have h5 : (1 : ℝ) ≤ Real.exp 1 * (8 : ℕ) := by push_cast; linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h5 hd0) h4
  refine ⟨φ, h1.trans ?_, hinv, h2.mono ?_⟩
  · have h3 := exp_error_le hε hε1 (by positivity) (le_pow_order (zero_lt_one.trans_le hKε) hlam)
    have h4 : Real.exp (K * ((Real.exp (1 / (2 * (8 : ℕ))) - 1) / lam ^ (M' + 1))) ≤
        Real.exp (K * ((Real.exp (1 / 8) - 1) / lam ^ (M' + 1))) := by
      gcongr
      norm_num
    linarith
  · have h3 := pow_order_le hKε hlam hbase
    push_cast at h3 ⊢
    gcongr

/-! ### `SU(N)` -/

section SpecialUnitary

variable {n : Type*} [Fintype n] [LinearOrder n] [Nontrivial n]
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

omit [Nontrivial n] in
/-- **The parity of a state of a vertex** with a mass of either sign is that of the number of the
modes that label it, particles or holes. So the function `B ↦ (o, B)` from the occupied modes to the
states of the vertex is one of the functions `st` in `LGT.FermionicPEPS.HasFermionicNetwork`. -/
theorem vertexParity_hole {κ V E : Type*} (m : V → ℝ) (v : V) (k : κ) (B : Finset n) :
    vertexParity (E := E) (fun v s ↦ (-1 : ℂ) ^ ((holePerm (n := n) (m v)).symm s).card) ∅ (.inr v)
      (k, B) = (B.card : ZMod 2) := by
  have h1 : ((-1 : ℂ) ^ ((holePerm (n := n) (m v)).symm B).card =
      (-1) ^ ((holePerm (n := n) (m v)).symm ∅).card) ↔ Even B.card := by
    unfold holePerm
    split_ifs
    · change (-1 : ℂ) ^ Bᶜ.card = (-1) ^ (∅ᶜ : Finset n).card ↔ _
      rw [compl_empty, card_univ, ← card_add_card_compl B, pow_add]
      constructor
      · intro h
        by_contra h2
        rw [Nat.not_even_iff_odd] at h2
        rw [h2.neg_one_pow] at h
        have h3 : ((-1 : ℂ) ^ Bᶜ.card) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h4 : (2 : ℂ) * (-1) ^ Bᶜ.card = 0 := by linear_combination h
        exact (mul_ne_zero two_ne_zero h3) h4
      · intro h
        rw [h.neg_one_pow, one_mul]
    · change (-1 : ℂ) ^ B.card = (-1) ^ (∅ : Finset n).card ↔ _
      rw [card_empty, pow_zero]
      exact neg_one_pow_eq_one_iff_even (by norm_num)
  change (if _ then (0 : ZMod 2) else 1) = _
  split_ifs with h
  · exact ((ZMod.natCast_eq_zero_iff_even).2 (h1.1 h)).symm
  · exact ((ZMod.natCast_eq_one_iff_odd).2 (Nat.not_even_iff_odd.1 fun h2 ↦ h (h1.2 h2))).symm

/-- **The exponent of the bond dimension** for `SU(N)` with fermions, `N` the size of the matrices,
`d` the number of terms at a site and `lam` the ratio of the couplings:
`log (128 e⁹ d 256^N (N² + 1)⁴) / log lam`. -/
def fermionNetworkExponent (n : Type*) [Fintype n] (d : ℕ) (lam : ℝ) : ℝ :=
  Real.log (128 * Real.exp 9 * d * 256 ^ Fintype.card n * ((Fintype.card n : ℝ) ^ 2 + 1) ^ 4) /
    Real.log lam

/-- **Fermionic tensor networks for `SU(N)` with heavy fermions at strong coupling on any finite
lattice**, for every `N ≥ 2`, in particular for `SU(3)`, to any accuracy and without a cutoff. Let
every plaquette have four different links, let a link or vertex be in at most `d ≥ 1` of the sets
of a plaquette with its vertices and of a link with its ends, let `m_v` be the masses, of either
sign, with `|m_v| ≥ M₀ > 0`, let `|t_e| ≤ t₀` and `lam > 1`, and let

`23040 e d² N² max (1/(2 g²), t₀) lam ≤ min (M₀, (g²/2) C_F)`, `C_F = (N² - 1)/(2 N)`.

Then the Hamiltonian `H = (g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.) +
Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`, up to a constant, has a normalized gauge-invariant ground vector `Ω`
with a gap of at least `(4/5) min (M₀, (g²/2) C_F)` on all states, and for every `0 < ε ≤ 1` a
gauge-invariant vector within `ε` of `Ω` is a multiple of the state of a fermionic projected
entangled pair state on the links and vertices, with the `N` colours as the modes of a vertex and a
bond space of dimension at most `4 (1 + 2 (K/ε)^w)`, `K` the number of links and vertices and `w`
the exponent `LGT.YangMills.fermionNetworkExponent`. At a vertex with a negative mass the modes are
the holes.

The condition is sufficient and not sharp. -/
theorem exists_groundVector_fermionicNetwork_specialUnitary (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)),
      ∀ {V E P : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
        [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {d : ℕ} {g t₀ M₀ lam : ℝ}
        {t : E → ℂ} {m : V → ℝ}, (∀ p, (plaq p).2.linkList.Nodup) →
        (∀ p, (plaq p).2.links.card = 4) → 1 ≤ d →
        (∀ s, (univ.filter fun p ↦ s ∈ networkSites plaq p).card ≤ d) →
        g ≠ 0 → 0 < M₀ → (∀ v, M₀ ≤ |m v|) → (∀ e, ‖t e‖ ≤ t₀) → 1 < lam →
        23040 * Real.exp 1 * d ^ 2 * (Fintype.card n : ℝ) ^ 2 * max (1 / (2 * g ^ 2)) t₀ * lam ≤
          min M₀ (g ^ 2 / 2 * fundamentalCasimir n) →
        ∀ r : V ↪ ℕ, ∃ (Ω : ConfigL2 (E ⊕ V) (κ × Finset n)) (E₀ : ℝ),
          IsFermionicNetworkGroundVector b (FermionFock.basis n) ev ∅ Λ
            (fun v ↦ holeMatter (specialUnitaryHom n) (m v)) (fun v ↦ holeParity n (m v))
            (fun v s ↦ (-1) ^ ((holePerm (m v)).symm s).card) r plaq (fun _ ↦ g ^ 2 / 2)
            (fun v s ↦ |m v| * s.card) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t (g ^ 2 / 2)
            (min M₀ (g ^ 2 / 2 * fundamentalCasimir n)) (fun _ ↦ n)
            (fun ε ↦ 4 * (1 + 2 * (Fintype.card (E ⊕ V) / ε) ^ fermionNetworkExponent n d lam))
            Ω E₀ := by
  classical
  have hF : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  obtain ⟨κ, b, ev, o, f, hb, hf⟩ := exists_isLinkBasis_degree μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT
    (hasLinkGap_specialUnitary hT)
  have hz : (0 : ℝ) < 1 / ((2 * Fintype.card n ^ 2 : ℕ) + 2) := by positivity
  have hz1 : (1 : ℝ) / ((2 * Fintype.card n ^ 2 : ℕ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ ((2 * Fintype.card n ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  -- the states of a site
  have hZ : ∀ w : Finset (κ × Finset n), ∑ k ∈ w,
      (1 / ((2 * Fintype.card n ^ 2 : ℕ) + 2) : ℝ) ^ f k.1 ≤ Real.exp 1 * 2 ^ Fintype.card n :=
    fun w ↦ by
    calc _ ≤ ∑ k ∈ w.image Prod.fst ×ˢ (univ : Finset (Finset n)),
          (1 / ((2 * Fintype.card n ^ 2 : ℕ) + 2) : ℝ) ^ f k.1 :=
          sum_le_sum_of_subset_of_nonneg (fun k hk ↦ mem_product.2
            ⟨mem_image_of_mem _ hk, mem_univ _⟩) fun _ _ _ ↦ by positivity
      _ = (∑ k ∈ w.image Prod.fst, (1 / ((2 * Fintype.card n ^ 2 : ℕ) + 2) : ℝ) ^ f k) *
          2 ^ Fintype.card n := by
          rw [sum_product, sum_mul]
          refine sum_congr rfl fun k _ ↦ ?_
          change ∑ _y : Finset n, (1 / ((2 * Fintype.card n ^ 2 : ℕ) + 2) : ℝ) ^ f k = _
          rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, mul_comm]
          push_cast
          rfl
      _ ≤ _ := by
          gcongr
          exact hf.sum_pow_le _
  refine ⟨κ, b, ev, o, hb, fun {V E P} _ _ _ _ _ _ {Λ plaq d g t₀ M₀ lam t m} hp h4 hd1 hd hg hM₀
    hm ht hlam hstrong r ↦ ?_⟩
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  have hmass := fun v ↦ commute_mass_hole (D := specialUnitaryHom n) (m v)
  have hbase : 128 * Real.exp 9 * d * 256 ^ Fintype.card n *
      ((Fintype.card n : ℝ) ^ 2 + 1) ^ 4 = Real.exp 1 * 8 * d *
        ((Real.exp 1 * 2 ^ Fintype.card n) ^ 8 /
          (1 / ((2 * Fintype.card n ^ 2 : ℕ) + 2)) ^ 4) := by
    have h5 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_natCast_mul]; norm_num
    have h6 : (256 : ℝ) ^ Fintype.card n = (2 ^ Fintype.card n) ^ 8 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h5, h6, div_pow, one_pow, div_div_eq_mul_div, div_one]
    push_cast
    ring
  simp only [fermionNetworkExponent, hbase]
  refine hb.exists_groundVector_fermionicNetwork (μ₀ := ∅) hT hF
    (isFermionMatter_hole specialUnitaryHom_mem_unitaryGroup m) hf.unitary hf.vacuum
    hp h4 hd1 hd (lt_min hM₀ (mul_pos hg2 hF)) (fun _ ↦ min_le_right _ _) (min_le_right _ _)
    (fun v ↦ by rw [Finset.card_empty, Nat.cast_zero, mul_zero]) (fun v s hs ↦ ?_)
    (fun v g ↦ hmass v g) (fun v g ↦ ?_)
    (le_max_of_le_left (by positivity)) (fun _ ↦ (norm_magnetic_coupling g).trans_le
      (le_max_left _ _)) (fun e ↦ (ht e).trans (le_max_right _ _)) hz hz1 hZ hlam hstrong r _
  · have h1 : (1 : ℝ) ≤ s.card := by
      exact_mod_cast Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hs)
    refine (min_le_left _ _).trans ((hm v).trans ?_)
    exact le_mul_of_one_le_right (abs_nonneg _) h1
  · rw [charge_vacuum_hole]

open Classical in
/-- At most `2 D²` plaquettes, with their vertices, and hopping terms involve a given link or vertex
of the open hypercubic lattice. -/
theorem card_filter_networkSites_hypercubicOpen_le {L D : ℕ} (hD : 1 ≤ D)
    (s : HypercubicOpenLink L D ⊕ (Fin D → Fin L)) :
    (univ.filter fun p ↦ s ∈ networkSites (hypercubicOpenSquares L D) p).card ≤ 2 * D ^ 2 := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hD
  refine card_filter_networkSites_le (a := 2 * D) (c := 2 * (D + 1)) hypercubicOpen_src_ne_dst
    (fun p ↦ Lattice.Path.nodup_linkList_of_card ((card_links_hypercubicOpenPlaquette p.val).trans
      (by simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length])))
    (fun e ↦ ?_) (fun v ↦ ?_) (by nlinarith) (by nlinarith) s
  · convert card_filter_mem_links_hypercubicOpenSquares_le (L := L) (d := D + 1) e
    exact (Nat.add_sub_cancel D 1).symm
  · have h1 := card_filter_ends_le (Λ := hypercubicOpen L (D + 1)) (fun e ↦ e.val.2)
      (fun e e' h h' ↦ ?_) (fun e e' h h' ↦ ?_) v
    · convert h1
    · exact Subtype.ext (Prod.ext h' h)
    · obtain ⟨⟨x, ν⟩, hx⟩ := e
      obtain ⟨⟨x', ν'⟩, hx'⟩ := e'
      dsimp only at h h'
      subst h
      exact Subtype.ext (Prod.ext (hypercubicOpenStep_injective h') rfl)

open Classical in
/-- At most `2 D²` plaquettes, with their vertices, and hopping terms involve a given link or vertex
of the periodic hypercubic lattice. -/
theorem card_filter_networkSites_hypercubicTorus_le {L D : ℕ} [NeZero L] [Fact (1 < L)]
    (hD : 1 ≤ D) (s : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) :
    (univ.filter fun p ↦ s ∈ networkSites (hypercubicSquares L D) p).card ≤ 2 * D ^ 2 := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hD
  refine card_filter_networkSites_le (a := 2 * D) (c := 2 * (D + 1)) hypercubic_src_ne_dst
    (fun p ↦ Lattice.Path.nodup_linkList_of_card ((card_links_hypercubicSquares p).trans
      (by simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length])))
    (fun e ↦ ?_) (fun v ↦ ?_) (by nlinarith) (by nlinarith) s
  · convert card_filter_mem_links_hypercubicSquares_le (L := L) (d := D + 1) e
    exact (Nat.add_sub_cancel D 1).symm
  · convert (card_filter_hypercubic_ends v).le

/-- **Fermionic tensor networks for `SU(N)` with heavy fermions at strong coupling on the hypercubic
lattices of dimension `D ≥ 2`**, for every `N ≥ 2`, in particular for `SU(3)` in three dimensions,
to any accuracy and without a cutoff. Let `|m_v| ≥ M₀ > 0`, with masses of either sign, for example
staggered ones, let `|t_e| ≤ t₀` and `lam > 1`, and let

`92160 e D⁴ N² max (1/(2 g²), t₀) lam ≤ min (M₀, (g²/2) C_F)`, `C_F = (N² - 1)/(2 N)`.

On the open lattice `{0, …, L - 1}^D`, `L ≥ 1`, and on the periodic lattice `(ℤ/L)^D`, `L ≥ 2`, the
Hamiltonian of `LGT.YangMills.exists_groundVector_fermionicNetwork_specialUnitary` has a normalized
gauge-invariant ground vector `Ω` with a gap of at least `(4/5) min (M₀, (g²/2) C_F)` on all states,
and for every `0 < ε ≤ 1` a gauge-invariant vector within `ε` of `Ω` is a multiple of the state of a
fermionic projected entangled pair state on the links and vertices with a bond space of dimension at
most `4 (1 + 2 ((D + 1) L^D / ε)^w)`, `w = log (256 e⁹ D² 256^N (N² + 1)⁴) / log lam`: a power of
the volume over the accuracy, with an exponent that does not depend on `L`. -/
theorem exists_groundVector_fermionicNetwork_hypercubic (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)),
      ∀ {D : ℕ} {g t₀ M₀ lam : ℝ}, 2 ≤ D → g ≠ 0 → 0 < M₀ → 1 < lam →
        92160 * Real.exp 1 * (D : ℝ) ^ 4 * (Fintype.card n : ℝ) ^ 2 * max (1 / (2 * g ^ 2)) t₀ *
          lam ≤ min M₀ (g ^ 2 / 2 * fundamentalCasimir n) →
        (∀ (L : ℕ) [NeZero L] {t : HypercubicOpenLink L D → ℂ} {m : (Fin D → Fin L) → ℝ},
          (∀ v, M₀ ≤ |m v|) → (∀ e, ‖t e‖ ≤ t₀) → ∀ r : (Fin D → Fin L) ↪ ℕ,
          ∃ (Ω : ConfigL2 (HypercubicOpenLink L D ⊕ (Fin D → Fin L)) (κ × Finset n)) (E₀ : ℝ),
            IsFermionicNetworkGroundVector b (FermionFock.basis n) ev ∅ (hypercubicOpen L D)
              (fun v ↦ holeMatter (specialUnitaryHom n) (m v)) (fun v ↦ holeParity n (m v))
              (fun v s ↦ (-1) ^ ((holePerm (m v)).symm s).card) r (hypercubicOpenSquares L D)
              (fun _ ↦ g ^ 2 / 2)
              (fun v s ↦ |m v| * s.card) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t (g ^ 2 / 2)
              (min M₀ (g ^ 2 / 2 * fundamentalCasimir n)) (fun _ ↦ n)
              (fun ε ↦ 4 * (1 + 2 * (((D + 1) * L ^ D : ℕ) / ε) ^
                fermionNetworkExponent n (2 * D ^ 2) lam)) Ω E₀) ∧
        ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ {t : (Fin D → ZMod L) × Fin D → ℂ}
          {m : (Fin D → ZMod L) → ℝ}, (∀ v, M₀ ≤ |m v|) → (∀ e, ‖t e‖ ≤ t₀) →
          ∀ r : (Fin D → ZMod L) ↪ ℕ,
          ∃ (Ω : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset n)) (E₀ : ℝ),
            IsFermionicNetworkGroundVector b (FermionFock.basis n) ev ∅ (hypercubicTorus L D)
              (fun v ↦ holeMatter (specialUnitaryHom n) (m v)) (fun v ↦ holeParity n (m v))
              (fun v s ↦ (-1) ^ ((holePerm (m v)).symm s).card) r (hypercubicSquares L D)
              (fun _ ↦ g ^ 2 / 2)
              (fun v s ↦ |m v| * s.card) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t (g ^ 2 / 2)
              (min M₀ (g ^ 2 / 2 * fundamentalCasimir n)) (fun _ ↦ n)
              (fun ε ↦ 4 * (1 + 2 * (((D + 1) * L ^ D : ℕ) / ε) ^
                fermionNetworkExponent n (2 * D ^ 2) lam)) Ω E₀ := by
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_groundVector_fermionicNetwork_specialUnitary μ hT
  refine ⟨κ, b, ev, o, hb, fun {D g t₀ M₀ lam} hD hg hM₀ hlam hstrong ↦ ?_⟩
  have hs : 23040 * Real.exp 1 * ((2 * D ^ 2 : ℕ) : ℝ) ^ 2 * (Fintype.card n : ℝ) ^ 2 *
      max (1 / (2 * g ^ 2)) t₀ * lam ≤ min M₀ (g ^ 2 / 2 * fundamentalCasimir n) := by
    refine le_trans (le_of_eq ?_) hstrong
    push_cast
    ring
  have hd1 : 1 ≤ 2 * D ^ 2 := by nlinarith
  have hw : 0 ≤ fermionNetworkExponent n (2 * D ^ 2) lam := by
    refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos hlam).le
    have h1 : (1 : ℝ) ≤ ((2 * D ^ 2 : ℕ) : ℝ) := by exact_mod_cast hd1
    have h2 : (1 : ℝ) ≤ 128 * Real.exp 9 := by
      have := Real.one_le_exp (show (0 : ℝ) ≤ 9 by norm_num)
      linarith
    have h3 : (1 : ℝ) ≤ 256 ^ Fintype.card n := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ ((Fintype.card n : ℝ) ^ 2 + 1) ^ 4 :=
      one_le_pow₀ (by have := sq_nonneg (Fintype.card n : ℝ); linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h2 h1) h3) h4
  have hmono : ∀ {K K' : ℕ}, K ≤ K' → ∀ ε : ℝ, 0 < ε →
      4 * (1 + 2 * ((K : ℝ) / ε) ^ fermionNetworkExponent n (2 * D ^ 2) lam) ≤
        4 * (1 + 2 * ((K' : ℝ) / ε) ^ fermionNetworkExponent n (2 * D ^ 2) lam) :=
    fun {K K'} h ε hε ↦ by
      have h1 : (K : ℝ) / ε ≤ K' / ε := by gcongr
      have h2 := Real.rpow_le_rpow (by positivity) h1 hw
      linarith
  refine ⟨fun L _ t m hm ht r ↦ ?_, fun L _ hL t m hm ht r ↦ ?_⟩
  · obtain ⟨Ω, E₀, h⟩ := H (Λ := hypercubicOpen L D) (plaq := hypercubicOpenSquares L D)
      (fun p ↦ Lattice.Path.nodup_linkList_of_card ((card_links_hypercubicOpenPlaquette p.val).trans
        (by simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length])))
      (fun p ↦ card_links_hypercubicOpenPlaquette p.val) hd1
      (card_filter_networkSites_hypercubicOpen_le (by omega)) hg hM₀ hm ht hlam hs r
    refine ⟨Ω, E₀, h.mono fun ε hε _ ↦ hmono ?_ ε hε⟩
    have h1 : Fintype.card (HypercubicOpenLink L D) ≤ D * L ^ D :=
      (Fintype.card_subtype_le _).trans_eq (by simp [mul_comm])
    rw [Fintype.card_sum]
    calc _ ≤ D * L ^ D + L ^ D := Nat.add_le_add h1 (by simp)
      _ = (D + 1) * L ^ D := by ring
  · have _ : Fact (1 < L) := ⟨hL⟩
    obtain ⟨Ω, E₀, h⟩ := H (Λ := hypercubicTorus L D) (plaq := hypercubicSquares L D)
      (fun p ↦ Lattice.Path.nodup_linkList_of_card ((card_links_hypercubicSquares p).trans
        (by simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length])))
      card_links_hypercubicSquares hd1
      (card_filter_networkSites_hypercubicTorus_le (by omega)) hg hM₀ hm ht hlam hs r
    refine ⟨Ω, E₀, h.mono fun ε hε _ ↦ hmono (le_of_eq ?_) ε hε⟩
    simp [ZMod.card]
    ring

end SpecialUnitary

end YangMills

end LGT

end
