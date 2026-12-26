/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MesonStrings
import LGTLean.Models.YangMills.PhysicalProjection

/-!
# The energy of a broken string: two heavy-light mesons

A compact gauge theory with fermions of the masses `m_v` of either sign, on any finite lattice and
without a cutoff, at strong coupling. Let `x'` be a vertex with `m_{x'} < 0`, filled in the lowest
state, and `y'` one with `m_{y'} > 0`, which is empty. A static quark at `x` is screened by a hole
at `x'`, joined to it by a string along a path `p₁`, and a static antiquark at `y` by a fermion at
`y'` with a string `p₂`. The energy of this state gives

`E(x, y) ≤ E₀ + |m_{x'}| + |m_{y'}| + a C (|p₁| + |p₂|) + 4 N Σ_e |ε_e|`,

the last sum over the links with an end in `{x', y'}` (`LGT.YangMills.pairEnergy_le_broken`). With
staggered fermions a vertex or one of its neighbours has the sign that is needed, so that the bound
is `2 M + 2 a C` up to the hopping terms, whatever the distance of `x` and `y`.

*Proof.* Without the hopping terms at `x'` and `y'` the Hamiltonian changes by at most
`2 N Σ_e |ε_e|`. Its lowest state has the vertices `x'` and `y'` in their lowest states
(`LGT.GaugeSystem.KogutSusskind.IsWeak.minMaxValueOn_range_eq`). In such a state `Ψ` the family

`Φ_{ij} = Σ_{ab} W(p₁)_{ia} ψ_{x',a} ψ†_{y',b} W(p₂)_{bj} Ψ`

has the norm squared `N² ‖Ψ‖²`, and the energy per norm squared increases by the masses and by the
electric energy of the strings, exactly.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

universe u

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem StaticColour FermionFock

/-! ### The projection onto the lowest state of a vertex -/

section Projection

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {m : V → ℝ}

variable (D Λ m) in
/-- The projection onto the lowest state of the vertex `x`. -/
def vertexProj (x : V) : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  (system Λ fun v ↦ massiveMatter D (m v)).matterEmb x (extremeProj (m x < 0))

theorem vertexProj_mul_self (x : V) :
    vertexProj D Λ m x * vertexProj D Λ m x = vertexProj D Λ m x := by
  rw [vertexProj, ← map_mul, extremeProj_mul_self]

theorem commute_vertexProj (x y : V) : Commute (vertexProj D Λ m x) (vertexProj D Λ m y) := by
  by_cases h : x = y
  · subst h
    exact Commute.refl _
  · exact (system Λ fun v ↦ massiveMatter D (m v)).matter_commute h _ _

/-- In the range of the projection a filled vertex cannot take a further fermion. -/
theorem jwCreation_mul_vertexProj {x : V} (hx : m x < 0) (i : n) :
    (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) x i *
      vertexProj D Λ m x = 0 := by
  change _ * (system Λ fun v ↦ massiveMatter D (m v)).matterEmb x (cdag i) * _ = _
  rw [vertexProj, mul_assoc, ← map_mul, cdag_mul_extremeProj _ hx, map_zero, mul_zero]

/-- In the range of the projection an empty vertex has no fermion. -/
theorem jwAnnihilation_mul_vertexProj {x : V} (hx : ¬m x < 0) (i : n) :
    (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) x i *
      vertexProj D Λ m x = 0 := by
  change _ * (system Λ fun v ↦ massiveMatter D (m v)).matterEmb x (c i) * _ = _
  rw [vertexProj, mul_assoc, ← map_mul, c_mul_extremeProj _ hx, map_zero, mul_zero]

theorem commute_vertexProj_jwStringOn (x : V) (s : Finset V) :
    Commute (vertexProj D Λ m x)
      ((system Λ fun v ↦ massiveMatter D (m v)).jwStringOn (fun _ ↦ parity) s) :=
  (system Λ fun v ↦ massiveMatter D (m v)).commute_matterEmb_jwStringOn (fun _ ↦ parity)
    (fun v ↦ extremeProj (m v < 0)) (fun _ ↦ (commute_parity_extremeProj _).symm) x s

/-- The projection commutes with the hopping terms between other vertices. -/
theorem commute_vertexProj_fermionHopping {x u v : V} (hu : u ≠ x) (hv : v ≠ x)
    (p : Λ.Path u v) : Commute (vertexProj D Λ m x)
      ((system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity) p) := by
  have h1 : ∀ i, Commute (vertexProj D Λ m x)
      ((system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) u i) := fun i ↦
    (commute_vertexProj_jwStringOn x _).mul_right
      ((system Λ fun v ↦ massiveMatter D (m v)).matter_commute hu.symm _ _)
  have h2 : ∀ i, Commute (vertexProj D Λ m x)
      ((system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) v i) := fun i ↦
    (commute_vertexProj_jwStringOn x _).mul_right
      ((system Λ fun v ↦ massiveMatter D (m v)).matter_commute hv.symm _ _)
  exact Commute.sum_right _ _ _ fun i _ ↦ (h1 i).mul_right (Commute.sum_right _ _ _ fun j _ ↦
    ((system Λ fun v ↦ massiveMatter D (m v)).commute_matterEmb_wilsonLine x _ p i j).mul_right
      (h2 j))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {P : Type*} [Fintype P]
  {hT : IsColourBasis T} {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {ε : E → ℂ}

/-- The projection commutes with every term of a Hamiltonian without hopping terms at the
vertex. -/
theorem commute_vertexProj_fermionicTerm {x : V}
    (hε : ∀ e, Λ.src e = x ∨ Λ.dst e = x → ε e = 0) (t : E ⊕ V ⊕ (P ⊕ P) ⊕ (E ⊕ E)) :
    Commute (vertexProj D Λ m x)
      ((massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity) t) := by
  have hhop : ∀ (z : ℂ) {u v : V} (p : Λ.Path u v), (z ≠ 0 → u ≠ x ∧ v ≠ x) →
      Commute (vertexProj D Λ m x)
        (z • (system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity) p) :=
    fun z u v p h ↦ by
      by_cases hz : z = 0
      · rw [hz, zero_smul]
        exact Commute.zero_right _
      · exact (commute_vertexProj_fermionHopping (h hz).1 (h hz).2 p).smul_right _
  rcases t with e | v | p | (e | e)
  · exact ((system Λ fun v ↦ massiveMatter D (m v)).link_matter_commute e x _ _).symm
  · by_cases hv : x = v
    · subst hv
      refine Commute.map ?_ ((system Λ fun v ↦ massiveMatter D (m v)).matterEmb x)
      change Commute _ ((m x : ℂ) • oneBody 1)
      rw [oneBody_one_eq_totalNumber]
      exact (commute_diagonalOp_of_commute_totalNumber (Commute.refl _)
        fun k ↦ if k = if m x < 0 then Fintype.card n else 0 then 1 else 0).smul_right _
    · exact (system Λ fun v ↦ massiveMatter D (m v)).matter_commute hv _ _
  · exact Commute.smul_right (Commute.sum_right _ _ _ fun j _ ↦
      (system Λ fun v ↦ massiveMatter D (m v)).commute_matterEmb_wilsonLine x _ _ _ _) _
  · exact hhop _ _ fun h ↦ ⟨fun h1 ↦ h (hε e (.inl h1)), fun h1 ↦ h (hε e (.inr h1))⟩
  · have h3 : ε e = 0 → star (ε e) = 0 := fun h ↦ by rw [h, star_zero]
    exact hhop _ _ fun h ↦ ⟨fun h1 ↦ h (h3 (hε e (.inr h1))), fun h1 ↦ h (h3 (hε e (.inl h1)))⟩

/-- The projection is gauge invariant. -/
theorem commute_gauge_vertexProj (x : V) (g : V → G) :
    Commute ((system Λ fun v ↦ massiveMatter D (m v)).gauge g).val (vertexProj D Λ m x) :=
  commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
    ((system Λ fun v ↦ massiveMatter D (m v)).conj_gauge_matterEmb_of_mem_invariants g x
      (extremeProj_mem_invariants _ D (m x)))

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D)}

/-- The projection is diagonal in the occupation basis. -/
theorem vertexProj_productBasis (x : V) (q : (V → Finset n) × (E → κ)) :
    vertexProj D Λ m x (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q) =
      (((if (q.1 x).card = if m x < 0 then Fintype.card n else 0 then 1 else 0 : ℝ)) : ℂ) •
        productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q :=
  matterEmb_productBasis Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m v))
    (fun _ ↦ basis n) (fun _ ↦ b) x
    (w := fun s : Finset n ↦ if s.card = if m x < 0 then Fintype.card n else 0 then 1 else 0)
    (fun s ↦ by
      rw [extremeProj, diagonalOp_basis]
      split_ifs <;> simp) q

theorem isAdjoint_vertexProj (x : V) :
    IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) (vertexProj D Λ m x)
      (vertexProj D Λ m x) :=
  isAdjoint_of_eigenbasis _ fun q ↦ vertexProj_productBasis x q

theorem vertexProj_vacuum (x : V) (o : E → κ) :
    vertexProj D Λ m x (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b)
      (fun v ↦ massiveVacuum n (m v), o)) =
        productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) (fun v ↦ massiveVacuum n (m v), o) := by
  rw [vertexProj_productBasis, ite_eq_left, Complex.ofReal_one, one_smul]
  dsimp only
  rw [massiveVacuum]
  split_ifs
  · exact Finset.card_univ
  · exact Finset.card_empty

end Projection

/-! ### The upper bound -/

section Bound

variable {G : Type*} [Group G] {n : Type u} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {m : V → ℝ} [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] {μ : Measure G} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {P : Type*} [Fintype P]
  {hT : IsColourBasis T} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {ε : E → ℂ}

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] in
/-- The couplings of fermions with masses are weak on a lattice of bounded degree. -/
theorem isWeaklyCoupled_massive {a : E → ℝ} {c Δ v : ℝ} (hc : HasLinkGap T c) (hΔ : 0 < Δ)
    (ha : ∀ e, Δ ≤ a e * c) (hm : ∀ x, Δ ≤ |m x|) (hv : 0 ≤ v)
    (hβ : ∀ p, Fintype.card n * ‖β p‖ ≤ v) (hε : ∀ e, Fintype.card n * ‖ε e‖ ≤ v) {q z : ℕ}
    (hlen : ∀ p, (plaq p).2.length ≤ 4) (hq : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ q)
    (hz : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} ≤ z) (hqz : q + 1 ≤ z)
    (hweak : 80 * Real.exp 1 * z * v ≤ Δ) :
    IsWeaklyCoupled (massiveCouplings Λ hT a β plaq m ε) T (fun _ ↦ basis n)
      (fun _ ↦ parity) (fun x ↦ massiveVacuum n (m x)) (fun _ s ↦ (-1) ^ s.card)
      (fun x s ↦ m x * s.card) a c Δ v 4 (2 * z) :=
  { link_gap := hc
    electric_eq := fun _ ↦ rfl
    le_link := ha
    site := fun x ↦ isGappedSite_massiveMatter D hΔ (hm x)
    isHermitian := isHermitian_massiveCouplings
    isWeak := isWeak_massiveCouplings hΔ hv hβ hε hlen hq hz hqz hweak }

variable (Λ ε) in
/-- The hopping terms at two vertices switched off. -/
def cutHopping (x y : V) (e : E) : ℂ :=
  if Λ.src e = x ∨ Λ.dst e = x ∨ Λ.src e = y ∨ Λ.dst e = y then 0 else ε e

variable (n Λ ε) in
/-- The bound of the energy of the hopping terms at two vertices. -/
def hoppingCost (x y : V) : ℝ :=
  2 * Fintype.card n *
    ∑ e with Λ.src e = x ∨ Λ.dst e = x ∨ Λ.src e = y ∨ Λ.dst e = y, ‖ε e‖

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D)}

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- Switching off the hopping terms at two vertices changes the energy by at most their cost. -/
theorem abs_re_basisInner_sub_cut_le {a : E → ℝ}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (x y : V)
    (Ψ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    |(basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ
        (massiveHamiltonian hT β plaq ε a m Ψ)).re -
      (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ
        (massiveHamiltonian hT β plaq (cutHopping Λ ε x y) a m Ψ)).re| ≤
      hoppingCost n Λ ε x y *
        (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ Ψ).re := by
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb fun v ↦ isFermionSite_massiveMatter D (m v)
  set S := system Λ fun v ↦ massiveMatter D (m v) with hSdef
  have h1 : massiveHamiltonian hT β plaq ε a m -
      massiveHamiltonian hT β plaq (cutHopping Λ ε x y) a m =
        ∑ e, ((ε e - cutHopping Λ ε x y e) • S.fermionHopping (fun _ ↦ parity) (Λ.linkPath e).2.2 +
          star (ε e - cutHopping Λ ε x y e) •
            S.fermionHopping (fun _ ↦ parity) (Λ.linkPath e).2.2.reverse) := by
    rw [massiveHamiltonian, massiveHamiltonian, KogutSusskind.fermionicHamiltonian,
      KogutSusskind.fermionicHamiltonian, ← Finset.sum_sub_distrib]
    simp only [Fintype.sum_sum_type]
    have h2 : ∀ t : E ⊕ V ⊕ (P ⊕ P) ⊕ (E ⊕ E), (∀ h, t ≠ .inr (.inr (.inr h))) →
        (massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity) t -
          (massiveCouplings Λ hT a β plaq m (cutHopping Λ ε x y)).fermionicTerm
            (fun _ ↦ parity) t = 0 := by
      rintro (e | v | p | h) ht
      · exact sub_self _
      · exact sub_self _
      · exact sub_self _
      · exact absurd rfl (ht h)
    rw [Finset.sum_eq_zero fun e _ ↦ h2 _ (by simp), Finset.sum_eq_zero fun e _ ↦ h2 _ (by simp),
      Finset.sum_eq_zero fun e _ ↦ h2 _ (by simp), Finset.sum_eq_zero fun e _ ↦ h2 _ (by simp),
      Finset.sum_add_distrib]
    simp only [zero_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ ↦ (sub_smul _ _ _).symm)
      (Finset.sum_congr rfl fun e _ ↦ ?_)
    rw [star_sub, sub_smul]
    rfl
  have h3 : IsL2Bounded (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (massiveHamiltonian hT β plaq ε a m -
        massiveHamiltonian hT β plaq (cutHopping Λ ε x y) a m)
      (∑ e, (‖ε e - cutHopping Λ ε x y e‖ * Fintype.card n +
        ‖star (ε e - cutHopping Λ ε x y e)‖ * Fintype.card n)) := by
    rw [h1]
    exact IsL2Bounded.sum _ fun e _ ↦ ((hS.isL2Bounded_fermionHopping _).smul _).add
      ((hS.isL2Bounded_fermionHopping _).smul _)
  have h4 : ∑ e, (‖ε e - cutHopping Λ ε x y e‖ * Fintype.card n +
      ‖star (ε e - cutHopping Λ ε x y e)‖ * Fintype.card n) = hoppingCost n Λ ε x y := by
    rw [hoppingCost, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [norm_star, cutHopping]
    split_ifs
    · rw [sub_zero]
      ring
    · simp
  have h5 := h3.abs_re_basisInner_le Ψ
  rwa [h4, LinearMap.sub_apply, map_sub, Complex.sub_re] at h5

end Bound

end YangMills

end LGT

end
