/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexWallTerms
import LGTLean.Reduction.LocalPatterns
import LGTLean.Reduction.SectorBounds

/-!
# The energies of the walls on a ring, for even and odd numbers of free vertices

The setting is that of `LGTLean/Examples/FreeVertexWallTerms.lean`: fermions with a free sublattice
`A` on a ring, without plaquettes, with the energies `w(n_z)` of the walls, `w(0) = h / 2`,
`w(1) = 0`, `w(2) = W - h / 2`. The number of the vertices of `A` may be odd; then an alternating
filling of `A` does not close.

`LGT.YangMills.MatterSites.exists_wall_bounds`: **the energies in every sector with a given number
of fermions are those of the walls, up to a factor `1 ± ε`, a common constant and an error that is
exponentially small in the length of the ring.** For a filling `ν` of `A` with the energy
`w(ν) = ∑_z w(n_z)` there is a gauge-invariant state with the number of fermions of `ν` and an
energy of at most `E + (1 + ε) w(ν) + η`. If all fillings with `M` fermions have `w(ν) ≥ m`, where
`0 ≤ m ≤ J`, `J` the energy of the first scale, all gauge-invariant states with `M` fermions have
energies of at least `E + (1 - ε) m - η`.

*Reason.* On every set that is smaller than the ring there are two alternating fillings: a vertex
`v₀` of `A` is not in the set, and one cuts the ring there
(`LGT.YangMills.MatterSites.IsWallRing.exists_alternating`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- **The alternating filling of a ring that is cut at a vertex** `v₀ ∈ A`: it alternates at every
step except the one that ends at `v₀`. -/
theorem IsWallRing.exists_alternating {V E : Type*} [Fintype V] [DecidableEq V] {Λ : Lattice V E}
    {s : V → Bool} {σ : Equiv.Perm V} {e₁ e₂ : V → E} (hR : IsWallRing Λ s σ e₁ e₂) {v₀ : V}
    (hv₀ : s v₀ = false) :
    ∃ ν : V → Bool, ν v₀ = false ∧ ∀ v, s v = false → σ v ≠ v₀ → ν (σ v) = !ν v := by
  classical
  -- the least number of steps from `v₀`
  let k : V → ℕ := fun v ↦ if h : s v = false then Nat.find (hR.transitive v₀ v hv₀ h) else 0
  refine ⟨fun v ↦ decide (k v % 2 = 1), ?_, fun v hv hne ↦ ?_⟩
  · have h1 : k v₀ = 0 := by
      rw [show k v₀ = Nat.find (hR.transitive v₀ v₀ hv₀ hv₀) from dite_eq_left hv₀]
      exact (Nat.find_eq_zero _).2 rfl
    change decide (k v₀ % 2 = 1) = false
    rw [h1]; rfl
  have hσv : s (σ v) = false := (hR.sublattice v).trans hv
  have h1 : k v = Nat.find (hR.transitive v₀ v hv₀ hv) := dite_eq_left hv
  have h2 : k (σ v) = Nat.find (hR.transitive v₀ (σ v) hv₀ hσv) := dite_eq_left hσv
  have h3 : σ^[k v] v₀ = v := h1 ▸ Nat.find_spec (hR.transitive v₀ v hv₀ hv)
  have h4 : σ^[k (σ v)] v₀ = σ v := h2 ▸ Nat.find_spec (hR.transitive v₀ (σ v) hv₀ hσv)
  have h5 : k (σ v) ≤ k v + 1 := by
    rw [h2]
    exact Nat.find_min' _ (by rw [Function.iterate_succ_apply', h3])
  have h6 : k (σ v) ≠ 0 := fun h ↦ by
    rw [h] at h4
    exact hne h4.symm
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h6
  have h7 : k v ≤ j := by
    rw [h1]
    refine Nat.find_min' _ (σ.injective ?_)
    rw [hj, Function.iterate_succ_apply'] at h4
    exact h4
  have h8 : k (σ v) = k v + 1 := by omega
  change decide (k (σ v) % 2 = 1) = !decide (k v % 2 = 1)
  rw [h8]
  rcases Nat.mod_two_eq_zero_or_one (k v) with h | h
  · have : (k v + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (k v + 1) % 2 = 0 := by omega
    simp [h, this]

/-- The energy of the walls of a filling. -/
def wallSum {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (Λ : Lattice V E) (s : V → Bool)
    (h W : ℝ) (ν : V → Bool) : ℝ :=
  ∑ z, if s z = true then wallValue h W (fullNeighbours Λ s ν z) else 0

section Count

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {s : V → Bool} {σ : Equiv.Perm V} {e₁ e₂ : V → E} (hR : IsWallRing Λ s σ e₁ e₂)
  (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))
  (hq : ∀ x, s x = false → (Finset.univ.filter fun e ↦ freeEnd Λ s e = x).card = 2) {h W : ℝ}

include hs hq in
omit [DecidableEq E] in
/-- The sum of `n_z - 1`. -/
theorem sum_fullNeighbours_sub_one (ν : V → Bool) :
    ∑ z, (if s z = true then ((fullNeighbours Λ s ν z : ℝ) - 1) else 0) =
      2 * freeNumber s ν - (Finset.univ.filter fun v ↦ s v = true).card := by
  have h1 : (((2 * freeNumber s ν : ℕ)) : ℝ) = ∑ z, (fullNeighbours Λ s ν z : ℝ) := by
    rw [← sum_fullNeighbours hs hq ν]; push_cast; rfl
  have h2 : (((Finset.univ.filter fun v ↦ s v = true).card : ℕ) : ℝ) =
      ∑ v, if s v = true then (1 : ℝ) else 0 := by simp
  have h3 : ∀ z, (if s z = true then ((fullNeighbours Λ s ν z : ℝ) - 1) else 0) =
      (fullNeighbours Λ s ν z : ℝ) - if s z = true then 1 else 0 := fun z ↦ by
    by_cases hz : s z = true
    · rw [ite_eq_left hz, ite_eq_left hz]
    · have h4 : fullNeighbours Λ s ν z = 0 := by
        rw [fullNeighbours, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro e - ⟨h5, -⟩
        exact hz (h5 ▸ s_fullEnd hs e)
      rw [ite_eq_right hz, ite_eq_right hz, h4]; simp
  rw [Finset.sum_congr rfl fun z _ ↦ h3 z, Finset.sum_sub_distrib, ← h1, ← h2]
  push_cast; ring

include hR hs hq in
/-- **The least energy of the walls for a given number of full vertices**: with `K` full vertices
of `A` and `ℓ` vertices of the other sublattice at least `(ℓ - 2 K) h / 2` and
`(2 K - ℓ) (W - h / 2)`. -/
theorem le_wallSum (hh : 0 ≤ h / 2) (hW : 0 ≤ W - h / 2) (ν : V → Bool) :
    ((Finset.univ.filter fun v ↦ s v = true).card - 2 * freeNumber s ν : ℝ) * (h / 2) ≤
        wallSum Λ s h W ν ∧
      (2 * freeNumber s ν - (Finset.univ.filter fun v ↦ s v = true).card : ℝ) * (W - h / 2) ≤
        wallSum Λ s h W ν := by
  have h1 := sum_fullNeighbours_sub_one hs hq ν
  have key : ∀ a : ℝ, (∀ k : ℕ, k ≤ 2 → ((k : ℝ) - 1) * a ≤ wallValue h W k) →
      (2 * freeNumber s ν - (Finset.univ.filter fun v ↦ s v = true).card : ℝ) * a ≤
        wallSum Λ s h W ν := fun a ha ↦ by
    rw [← h1, Finset.sum_mul, wallSum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hz : s z = true
    · rw [ite_eq_left hz, ite_eq_left hz]
      exact ha _ (hR.fullNeighbours_le ν hz)
    · rw [ite_eq_right hz, ite_eq_right hz, zero_mul]
  constructor
  · refine le_trans (le_of_eq (by ring)) (key (-(h / 2)) fun k hk ↦ ?_)
    interval_cases k <;> simp [wallValue] <;> linarith
  · refine key _ fun k hk ↦ ?_
    interval_cases k <;> simp [wallValue] <;> linarith

include hR hs hq in
/-- **One wall on an odd ring**: if the number `ℓ` of the vertices of each sublattice is odd, there
are a filling with `(ℓ - 1) / 2` full vertices and one wall of the energy `h / 2`, and one with
`(ℓ + 1) / 2` full vertices and one wall of the energy `W - h / 2`. -/
theorem exists_wallSum_eq (hA : ∃ v, s v = false)
    (hodd : (Finset.univ.filter fun v ↦ s v = true).card % 2 = 1) :
    (∃ ν : V → Bool, 2 * freeNumber s ν + 1 = (Finset.univ.filter fun v ↦ s v = true).card ∧
        wallSum Λ s h W ν = h / 2) ∧
      ∃ ν : V → Bool, 2 * freeNumber s ν = (Finset.univ.filter fun v ↦ s v = true).card + 1 ∧
        wallSum Λ s h W ν = W - h / 2 := by
  set ℓ := (Finset.univ.filter fun v ↦ s v = true).card with hℓ
  obtain ⟨v₀, hv₀⟩ := hA
  obtain ⟨ν, hν₀, hν⟩ := hR.exists_alternating hv₀
  obtain ⟨v₁, rfl⟩ := σ.surjective v₀
  have hv₁ : s v₁ = false := by rw [← hR.sublattice]; exact hv₀
  set z₁ := fullEnd Λ s (e₁ v₁) with hz₁
  have hz₁s : s z₁ = true := s_fullEnd hs _
  -- the other vertices have one full neighbour
  have hone : ∀ (μ : V → Bool), (∀ v, s v = false → σ v ≠ σ v₁ → μ (σ v) = !μ v) →
      ∀ z, s z = true → z ≠ z₁ → fullNeighbours Λ s μ z = 1 := fun μ hμ z hz hne ↦ by
    obtain ⟨v, hv, rfl⟩ := hR.exists_eq z hz
    rw [hR.fullNeighbours_eq μ hv, hμ v hv fun h1 ↦ hne (by rw [σ.injective h1])]
    cases μ v <;> simp
  have hsum : ∀ (μ : V → Bool), (∀ v, s v = false → σ v ≠ σ v₁ → μ (σ v) = !μ v) →
      wallSum Λ s h W μ = wallValue h W (fullNeighbours Λ s μ z₁) ∧
        ((fullNeighbours Λ s μ z₁ : ℝ) - 1) = 2 * freeNumber s μ - ℓ := fun μ hμ ↦ by
    constructor
    · rw [wallSum, Finset.sum_eq_single z₁ (fun z _ hne ↦ ?_)
        (fun h1 ↦ absurd (Finset.mem_univ _) h1), ite_eq_left hz₁s]
      by_cases hz : s z = true
      · rw [ite_eq_left hz, hone μ hμ z hz hne]; rfl
      · rw [ite_eq_right hz]
    · rw [← sum_fullNeighbours_sub_one hs hq μ, Finset.sum_eq_single z₁ (fun z _ hne ↦ ?_)
        (fun h1 ↦ absurd (Finset.mem_univ _) h1), ite_eq_left hz₁s]
      by_cases hz : s z = true
      · rw [ite_eq_left hz, hone μ hμ z hz hne]; simp
      · rw [ite_eq_right hz]
  have hfull := fun μ : V → Bool ↦ hR.fullNeighbours_eq μ hv₁
  constructor
  · obtain ⟨h1, h2⟩ := hsum ν hν
    have h3 : fullNeighbours Λ s ν z₁ + ℓ = 2 * freeNumber s ν + 1 := by
      have : (fullNeighbours Λ s ν z₁ : ℝ) + ℓ = 2 * freeNumber s ν + 1 := by linarith
      exact_mod_cast this
    have h4 : fullNeighbours Λ s ν z₁ ≤ 1 := by
      rw [hz₁, hfull, hν₀]
      cases ν v₁ <;> simp
    have h5 : fullNeighbours Λ s ν z₁ = 0 := by omega
    exact ⟨ν, by omega, by rw [h1, h5]; rfl⟩
  · have hν' : ∀ v, s v = false → σ v ≠ σ v₁ → (!ν (σ v)) = !!ν v := fun v hv hne ↦ by
      rw [hν v hv hne]
    obtain ⟨h1, h2⟩ := hsum (fun v ↦ !ν v) hν'
    have h3 : fullNeighbours Λ s (fun v ↦ !ν v) z₁ + ℓ = 2 * freeNumber s (fun v ↦ !ν v) + 1 := by
      have : (fullNeighbours Λ s (fun v ↦ !ν v) z₁ : ℝ) + ℓ =
          2 * freeNumber s (fun v ↦ !ν v) + 1 := by linarith
      exact_mod_cast this
    have h4 : fullNeighbours Λ s (fun v ↦ !ν v) z₁ = 1 ∨
        fullNeighbours Λ s (fun v ↦ !ν v) z₁ = 2 := by
      rw [hz₁, hfull]
      simp only [hν₀]
      cases ν v₁ <;> simp
    have h5 : fullNeighbours Λ s (fun v ↦ !ν v) z₁ = 2 := by omega
    exact ⟨fun v ↦ !ν v, by omega, by rw [h1, h5]; rfl⟩

/-- **The alternating filling has no walls.** -/
theorem IsRing.wallSum_eq_zero {ν₀ : V → Bool} (hR : IsRing Λ s σ e₁ e₂ ν₀) :
    wallSum Λ s h W ν₀ = 0 :=
  Finset.sum_eq_zero fun z _ ↦ by
    split_ifs with hz
    · obtain ⟨v, hv, rfl⟩ := hR.exists_eq z hz
      have h1 : fullNeighbours Λ s ν₀ (fullEnd Λ s (e₁ v)) = 1 := by
        rw [hR.fullNeighbours_eq ν₀ hv, hR.alternating v hv]
        cases ν₀ v <;> simp
      rw [h1]; rfl
    · rfl

end Count

section Configurations

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n]
  {D : G →* Matrix n n ℂ} {κ V E ι : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [Fintype ι] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ}
  {u : Bool → E → κ → ℝ} {Ji m₀ a₀ C J D₀ h W : ℝ} {s : V → Bool} {ev : κ → ℝ}
  {T : ι → lieAlgebra D} {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {c : ℝ}

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The energies of the state of a filling are those of its walls. -/
theorem sum_energy_fillingState [TopologicalSpace G] (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)
    (ν : V → Bool) :
    ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i (fillingState n E o s ν) =
      wallSum Λ s h W ν := by
  have hoff : ∀ v, isOff false (fillingState (κ := κ) n E o s ν) v = (s v || ν v) := fun v ↦ by
    change decide ((fill n (s v || ν v)).card ≠ 0) = _
    cases (s v || ν v) <;> simp [fill]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun i ↦ Sum.elim (freeEnergy o u s m₀ Ji)
    (wallEnergy Λ s D₀ h W) (.inr i) (fillingState n E o s ν))]
  rw [show ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) (.inl i)
      (fillingState n E o s ν) = 0 from Finset.sum_eq_zero fun i _ ↦
        (isFreeVacuum_fillingState ν).freeEnergy_eq_zero hm.vacuum i,
    Finset.sum_eq_zero fun v _ ↦ ?_, zero_add, zero_add]
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    change (if s z = true then wallValue h W (fullNeighbours Λ s
      (isOff false (fillingState n E o s ν)) z) else 0) = _
    have h1 : fullNeighbours Λ s (isOff false (fillingState (κ := κ) n E o s ν)) z =
        fullNeighbours Λ s ν z := by
      refine congrArg Finset.card (Finset.filter_congr fun e _ ↦ and_congr_right fun _ ↦ ?_)
      rw [hoff, s_freeEnd hm.bipartite, Bool.false_or]
    rw [h1]
  · change (if s v = false ∧ (fill n (s v || ν v)).card ≠ 0 ∧
      (fill n (s v || ν v)).card ≠ Fintype.card n then D₀ else 0) = 0
    rw [ite_eq_right]
    rintro ⟨-, h1, h2⟩
    revert h1 h2
    cases (s v || ν v) <;> simp [fill]

/-- **The energies of the configurations that occur in a sector**: at least the least energy `m ≤ J`
of the walls of the fillings with the same number of fermions. -/
theorem le_sum_energy_of_mem (hb : IsLinkBasis μ hD hU T b ev o c) {z₀ : G} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz₀ : D z₀ = ζ • 1)
    (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J) (hD₀ : 0 ≤ D₀) (hh : 0 ≤ h / 2)
    (hW : 0 ≤ W - h / 2) {M : ℕ} {m : ℝ} (hmJ : m ≤ J)
    (hν : ∀ ν : V → Bool, Fintype.card n * fullNumber s ν = M → m ≤ wallSum Λ s h W ν)
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
      numberSubspace κ V E Finset.card M)
    {x : E ⊕ V → κ × Finset n} (hx : ψ x ≠ 0) :
    m ≤ ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x := by
  classical
  have hwv : ∀ k, 0 ≤ wallValue h W k := fun k ↦ by
    match k with
    | 0 => exact hh
    | 1 => exact le_rfl
    | k + 2 => exact hW
  have hpos : ∀ i, 0 ≤ Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x := fun i ↦ by
    rcases i with i | v | z
    · exact hm.nonneg i x
    · change 0 ≤ if _ then D₀ else 0
      split_ifs
      exacts [hD₀, le_rfl]
    · change 0 ≤ if s z = true then wallValue h W _ else 0
      split_ifs
      exacts [hwv _, le_rfl]
  by_cases h0 : ∀ i, freeEnergy o u s m₀ Ji i x = 0
  swap
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    refine (hmJ.trans ((hm.eq_zero_or_le i x).resolve_left hi)).trans ?_
    exact Finset.single_le_sum (f := fun i ↦ Sum.elim (freeEnergy o u s m₀ Ji)
      (wallEnergy Λ s D₀ h W) i x) (fun j _ ↦ hpos j) (Finset.mem_univ (.inl i))
  have h1 : x = fillingState n E o s (fillingOf x) := funext fun c ↦
    eq_fillingState_of_mem hm hU hb hζ hz₀ hψ.1 hx (X := Finset.univ)
      (energyLabel_eq_zero_iff.2 fun i _ ↦ h0 i) (Finset.mem_univ c)
  have h2 : Fintype.card n * fullNumber s (fillingOf x) = M := by
    have h3 : totalNumber Finset.card x = M := by
      by_contra h
      exact hx (hψ.2 x h)
    rw [← h3]
    conv_rhs => rw [h1]
    exact (totalNumber_fillingState _).symm
  have h3 := hν _ h2
  rw [← sum_energy_fillingState (D₀ := D₀) hm, ← h1] at h3
  exact h3

end Configurations

/-- **The Hamiltonian on a ring as the energies of the walls**: two unitary operators `U` and `U₂`
bring the Hamiltonian to the form `E₀ + e₀ + ∑ (energies of the walls)`, up to a relative error
`r' ≤ ε` and the error `η`. The constants depend on the number `N`, the largest number `q` of links
at a vertex, and `ε`; the hypotheses are those of `LGT.YangMills.MatterSites.exists_wall_terms`. -/
theorem exists_wall_transform {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (hN : 3 ≤ Fintype.card n) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₁ c₀ : ℝ, 0 < a₁ ∧ 0 ≤ c₀ ∧ a₁ ≤ 1 / 10 ^ 4 ∧ ∀ {V E P : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [IsEmpty P] {Λ : Lattice V E}
      {u : Bool → E → κ → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
      {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ)
      (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J),
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) →
      ∀ {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P} {e₁ e₂ : V → E},
      MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP → IsWallRing Λ s σV e₁ e₂ →
      (∃ v, s v = false) →
      (∀ g e k, u g (σE e) k = u g e k) → (∀ e, t (σE e) = t e) →
      ∀ {τ : Finset (E ⊕ V) → ℝ} {a : ℝ},
      IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
        (∑ i, couplingFamily b Λ plaq β t r i) τ → HasWeight c₀ τ a → 0 ≤ a → a ≤ a₁ →
      ∀ {ξ J₂ h W e₀ : ℝ}, Fintype.card n * |ξ| ≤ a₁ * J → 0 < J₂ → J₂ ≤ a₁ * J →
      J₂ ≤ h / 2 → J₂ ≤ W - h / 2 → a ^ 5 * J ≤ a₁ * J₂ →
      (∀ ν : V → Bool, fillingEnergy b plaq β t r hm ν - ξ * (Fintype.card n * fullNumber s ν) =
        e₀ + ∑ z, if s z = true then wallValue h W (fullNeighbours Λ s ν z) else 0) →
      ∀ {η : ℝ}, η = 3 * J₂ * Fintype.card (E ⊕ V) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false})) →
      ∃ (E₀ r' : ℝ) (U T₁ Q U₂ A' : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
          ConfigL2 (E ⊕ V) (κ × Finset n)) (Vt : OpFamily (E ⊕ V) (κ × Finset n)),
        0 ≤ r' ∧ r' ≤ ε ∧ (∀ Y, Vt Y ∈ wallSpace b Λ o u Ji m₀ s J₂ h W r Y) ∧
        (∀ Y, IsSelfAdjoint (Vt Y)) ∧
        IsEquivalent (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x) U
          (∑ i, quarkTerm b Λ plaq β t r i + Q) T₁ ∧
        (∀ F : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n)),
          IsClosed (F : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) →
          (∀ X, ∀ A ∈ freeSpace b Λ o u Ji m₀ s r X, ∀ ψ ∈ F, A ψ ∈ F) →
          (∀ ψ ∈ F, U ψ ∈ F) ∧ ∀ ψ ∈ F, star U ψ ∈ F) ∧
        (∀ (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) (x : E ⊕ V → κ × Finset n),
          ((∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ) : ℝ) : ℂ) * ψ x +
            (∑ i, quarkTerm b Λ plaq β t r i) ψ x =
          ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x +
            (∑ i, quarkTerm b Λ plaq β t r i + Q) ψ x + ((0 : ℝ) : ℂ) * ψ x) ∧
        (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
          ∀ x, ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x + T₁ ψ x =
            ((∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x : ℝ) : ℂ) * ψ x +
              (∑ Y, Vt Y) ψ x + e₀ * ψ x) ∧
        IsTransform (Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W))
          (Sum.elim freeSupport (scaleSupport Λ s)) J₂ (wallSpace b Λ o u Ji m₀ s J₂ h W r) Vt 1 η
          r' U₂ E₀ ∧
        IsEquivalent (fun x ↦ ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x)
          U₂ (∑ Y, Vt Y) A' := by
  obtain ⟨a₂, C₂, ha₂, hC₂, -, H⟩ := exists_equivalent_of_splitting (κ₀ := 1) one_pos
    (Cs := 3 + (1 + q : ℕ) * Real.exp (1 * (1 + 2 * q : ℕ))) (by
      have h1 : 0 ≤ ((1 + q : ℕ) : ℝ) * Real.exp (1 * (1 + 2 * q : ℕ)) := by positivity
      linarith)
  set a₃ := min a₂ (ε / (C₂ + 1)) with ha₃
  have ha₃0 : 0 < a₃ := lt_min ha₂ (by positivity)
  have hCa₃ : C₂ * a₃ ≤ ε := by
    calc C₂ * a₃ ≤ (C₂ + 1) * (ε / (C₂ + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) ha₃0.le (by linarith)
      _ = ε := by field_simp
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁', H₁⟩ := exists_wall_terms hb hUl hζ hz₀ hN q ha₃0
  refine ⟨a₁, c₀, ha₁, hc₀, ha₁', ?_⟩
  intro V E P _ _ _ _ _ _ Λ u plaq β t Ji m₀ a₀ C J s r hmod htr hq σV σE σP e₁ e₂ hσ hR hA hu ht
    τ a hTb hτ ha0 ha ξ J₂ h W e₀ hξ hJ₂0 hJ₂J hJh hJW haJ₂ hΦ η hη
  classical
  have hJ := hmod.pos
  have hs := hmod.bipartite
  have hJ₂J' : J₂ ≤ J := hJ₂J.trans (mul_le_of_le_one_left hJ.le (ha₁'.trans (by norm_num)))
  have hh0 : 0 < h / 2 := hJ₂0.trans_le hJh
  have hW0 : 0 < W - h / 2 := hJ₂0.trans_le hJW
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  obtain ⟨U, T₁, Q, Vt, v, hV, hVs, hVi, hvw, hUeq, -, hUF, hback, hagree⟩ :=
    H₁ r hmod htr hq hσ hR.sublattice hu ht hTb hτ ha0 ha hξ hJ₂0 hJ₂J hJh hJW haJ₂ hΦ
  -- the alternating fillings of the sets that are smaller than the ring
  have hex : ∀ X : Finset (E ⊕ V), ∃ ν : V → Bool, X.card < Fintype.card {v // s v = false} →
      ∀ v, s v = false → (.inr v : E ⊕ V) ∈ X → (.inr (σV v) : E ⊕ V) ∈ X → ν (σV v) = !ν v := by
    intro X
    by_cases hX : X.card < Fintype.card {v // s v = false}
    · obtain ⟨v₀, hv₀, hv₀X⟩ : ∃ v, s v = false ∧ (.inr v : E ⊕ V) ∉ X := by
        by_contra h1
        push Not at h1
        refine absurd hX (not_lt.2 ?_)
        rw [← Finset.card_univ]
        exact Finset.card_le_card_of_injOn (fun v ↦ .inr v.val) (fun v _ ↦ h1 _ v.property)
          fun v _ w _ hvw ↦ Subtype.ext (Sum.inr.inj hvw)
      obtain ⟨ν, -, hν⟩ := hR.exists_alternating hv₀
      exact ⟨ν, fun _ v hv _ hσX ↦ hν v hv fun h1 ↦ hv₀X (h1 ▸ hσX)⟩
    · exact ⟨fun _ ↦ false, fun h1 ↦ absurd h1 hX⟩
  choose ν hν using hex
  set h₂ := Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s J₂ h W) with hh₂
  have hle : ∀ i x, h₂ i x = 0 ∨ J₂ ≤ h₂ i x := fun i x ↦ by
    rcases i with i | i
    · exact (hmod.eq_zero_or_le i x).imp id fun h ↦ hJ₂J'.trans h
    · exact wallEnergy_eq_zero_or_le le_rfl hJh hJW i x
  have hWs := isEnergySymmetry_wall (b := b) (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) (D₀ := J₂)
    (h := h) (W := W) r hU hσ hR.sublattice hu
  have hWp := isPatternSpace_wall (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) (s := s) (D₀ := J₂)
    (h := h) (W := W) r hU hb htr
  have hn₀ : 0 < Fintype.card {v // s v = false} :=
    Fintype.card_pos_iff.2 (hA.elim fun v hv ↦ ⟨⟨v, hv⟩⟩)
  obtain ⟨U₂, E₀, hT₂, A', hU₂⟩ := H hJ₂0 hn₀ hle
    (fun i ↦ by
      rcases i with i | i
      exacts [freeSupport_nonempty i, scaleSupport_nonempty i])
    hWp hWs
    ((hR.isLocallyBalanced r hU hb htr hmod hσ hq hJ₂0.ne' hh0 hW0 (fun _ ↦ false) hν).hasSplitting
      hWs hWp hJ₂0 hn₀ 1)
    hV hVs hVi hvw ha₃0.le (min_le_left _ _)
  rw [← hη] at hT₂
  exact ⟨E₀, C₂ * a₃, U, T₁, Q, U₂, A', Vt, mul_nonneg hC₂ ha₃0.le, hCa₃, hV.mem, hVs, hUeq, hUF,
    hback, hagree, hT₂, hU₂⟩

/-- **The energies in the sectors with a given number of fermions, on a ring.** See the module
docstring. The constants depend on the number `N`, the largest number `q` of links at a vertex, and
`ε`; the hypotheses are those of `LGT.YangMills.MatterSites.exists_wall_terms`. -/
theorem exists_wall_bounds {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hdet : ∀ g, (D g).det = 1) {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (hN : 3 ≤ Fintype.card n) (q : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ a₁ c₀ : ℝ, 0 < a₁ ∧ 0 ≤ c₀ ∧ a₁ ≤ 1 / 10 ^ 4 ∧ ∀ {V E P : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [IsEmpty P] {Λ : Lattice V E}
      {u : Bool → E → κ → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
      {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ)
      (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J),
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) →
      ∀ {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P} {e₁ e₂ : V → E},
      MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP → IsWallRing Λ s σV e₁ e₂ →
      (∃ v, s v = false) →
      (∀ g e k, u g (σE e) k = u g e k) → (∀ e, t (σE e) = t e) →
      ∀ {τ : Finset (E ⊕ V) → ℝ} {a : ℝ},
      IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
        (∑ i, couplingFamily b Λ plaq β t r i) τ → HasWeight c₀ τ a → 0 ≤ a → a ≤ a₁ →
      ∀ {ξ J₂ h W e₀ : ℝ}, Fintype.card n * |ξ| ≤ a₁ * J → 0 < J₂ → J₂ ≤ a₁ * J →
      J₂ ≤ h / 2 → J₂ ≤ W - h / 2 → a ^ 5 * J ≤ a₁ * J₂ →
      (∀ ν : V → Bool, fillingEnergy b plaq β t r hm ν - ξ * (Fintype.card n * fullNumber s ν) =
        e₀ + ∑ z, if s z = true then wallValue h W (fullNeighbours Λ s ν z) else 0) →
      ∀ {η : ℝ}, η = 3 * J₂ * Fintype.card (E ⊕ V) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false})) →
      ∃ E₀ : ℝ, (∀ ν : V → Bool, HasTrialState
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
            numberSubspace κ V E Finset.card (Fintype.card n * fullNumber s ν))
          (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ))
          (∑ i, quarkTerm b Λ plaq β t r i) (E₀ + (1 + ε) * wallSum Λ s h W ν + η)) ∧
        ∀ (M : ℕ) (m : ℝ), 0 ≤ m → m ≤ J →
          (∀ ν : V → Bool, Fintype.card n * fullNumber s ν = M → m ≤ wallSum Λ s h W ν) →
          HasEnergyBound
            (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
              numberSubspace κ V E Finset.card M)
            (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ))
            (∑ i, quarkTerm b Λ plaq β t r i) (E₀ + (1 - ε) * m - η) := by
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁', H⟩ := exists_wall_transform hb hUl hζ hz₀ hN q hε
  refine ⟨a₁, c₀, ha₁, hc₀, ha₁', ?_⟩
  intro V E P _ _ _ _ _ _ Λ u plaq β t Ji m₀ a₀ C J s r hmod htr hq σV σE σP e₁ e₂ hσ hR hA hu ht
    τ a hTb hτ ha0 ha ξ J₂ h W e₀ hξ hJ₂0 hJ₂J hJh hJW haJ₂ hΦ η hη
  classical
  have hJ := hmod.pos
  have hh0 : 0 < h / 2 := hJ₂0.trans_le hJh
  have hW0 : 0 < W - h / 2 := hJ₂0.trans_le hJW
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hWp := isPatternSpace_wall (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) (s := s) (D₀ := J₂)
    (h := h) (W := W) r hU hb htr
  obtain ⟨E₀, r', U, T₁, Q, U₂, A', Vt, -, hr', -, -, hUeq, hUF, hback, hagree, hT₂, hU₂⟩ :=
    H r hmod htr hq hσ hR hA hu ht hTb hτ ha0 ha hξ hJ₂0 hJ₂J hJh hJW haJ₂ hΦ hη
  -- the sectors
  set K := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ with hK
  have hKc : ∀ M : ℕ, IsClosed ((K ⊓ numberSubspace κ V E Finset.card M : Submodule ℂ _) :
      Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := fun M ↦
    isClosed_physicalSubspace.inter (isClosed_numberSubspace M)
  have hKf : ∀ M X, ∀ A ∈ freeSpace b Λ o u Ji m₀ s r X,
      ∀ ψ ∈ K ⊓ numberSubspace κ V E (Finset.card : Finset n → ℕ) M,
        A ψ ∈ K ⊓ numberSubspace κ V E (Finset.card : Finset n → ℕ) M := fun M X A hA ψ hψ ↦
    ⟨freeSpace_apply_mem_physicalSubspace hl hr hU r hA hψ.1,
      freeSpace_apply_mem_numberSubspace hl r hA hψ.2⟩
  have hKw : ∀ M X, ∀ A ∈ wallSpace b Λ o u Ji m₀ s J₂ h W r X,
      ∀ ψ ∈ K ⊓ numberSubspace κ V E (Finset.card : Finset n → ℕ) M,
        A ψ ∈ K ⊓ numberSubspace κ V E (Finset.card : Finset n → ℕ) M := fun M X A hA ↦
    hKf M X A (mem_freeSpace_of_wallSpace r hA)
  have hwpos : ∀ ν : V → Bool, 0 ≤ wallSum Λ s h W ν := fun ν ↦ Finset.sum_nonneg fun z _ ↦ by
    split_ifs
    · match fullNeighbours Λ s ν z with
      | 0 => exact hh0.le
      | 1 => exact le_rfl
      | k + 2 => exact hW0.le
    · exact le_rfl
  refine ⟨E₀ + e₀ + 0, fun ν' ↦ ?_, fun M m hm0 hmJ hmν ↦ ?_⟩
  · have h1 := hT₂.hasTrialState hWp.star_mem (hKc _) (hKw _)
      (ketL2_fillingState_mem (Λ := Λ) (s := s) hU hb hdet ν') hU₂
    rw [sum_energy_fillingState hmod] at h1
    have h2 := (((h1.congr_on fun ψ hψ ↦ hagree ψ hψ.1).of_isEquivalent hUeq
      (hUF _ (hKc _) (hKf _)).2).congr_on fun ψ _ ↦ hback ψ)
    refine h2.mono ?_
    linarith [mul_le_mul_of_nonneg_right hr' (hwpos ν')]
  · have h1 := hT₂.hasEnergyBound (F := K ⊓ numberSubspace κ V E Finset.card M)
      (hr'.trans hε1) (hKc M) (hKw M) (m := m) fun χ hχ x hx ↦
        le_sum_energy_of_mem hb hζ hz₀ hmod hJ₂0.le hh0.le hW0.le hmJ hmν hχ hx
    have h2 := (((h1.congr_on fun ψ hψ ↦ hagree ψ hψ.1).of_isEquivalent hUeq
      (hUF _ (hKc _) (hKf _)).1).congr_on fun ψ _ ↦ hback ψ)
    refine h2.mono ?_
    linarith [mul_le_mul_of_nonneg_right hr' hm0]

end MatterSites

end YangMills

end LGT

end
