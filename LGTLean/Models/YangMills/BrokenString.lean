/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MesonStrings
import LGTLean.Models.YangMills.PhysicalProjection
import LGTLean.Models.YangMills.VacuumState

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

/-- The product of three commuting orthogonal projections. -/
theorem projection_mul_mul {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
    {R A B : Module.End ℂ M} (hR : IsAdjoint b R R) (hA : IsAdjoint b A A) (hB : IsAdjoint b B B)
    (hR2 : R * R = R) (hA2 : A * A = A) (hB2 : B * B = B) (hRA : Commute R A) (hRB : Commute R B)
    (hAB : Commute A B) : IsAdjoint b (R * (A * B)) (R * (A * B)) ∧
      R * (A * B) * (R * (A * B)) = R * (A * B) ∧
      ∀ Ψ, Ψ ∈ LinearMap.range (R * (A * B)) ↔ R Ψ = Ψ ∧ A Ψ = Ψ ∧ B Ψ = Ψ := by
  have h1 : IsAdjoint b (A * B) (A * B) := by
    have h1 := hA.mul hB
    rwa [hAB.symm.eq] at h1
  have h2 : Commute R (A * B) := hRA.mul_right hRB
  have h3 : A * B * (A * B) = A * B := by
    rw [mul_assoc, ← mul_assoc B, hAB.symm.eq, mul_assoc A B B, hB2, ← mul_assoc, hA2]
  refine ⟨?_, ?_, fun Ψ ↦ ⟨?_, fun ⟨h4, h5, h6⟩ ↦ ⟨Ψ, ?_⟩⟩⟩
  · have h4 := hR.mul h1
    rwa [← h2.eq] at h4
  · rw [mul_assoc, ← mul_assoc (A * B), ← h2.eq, mul_assoc R (A * B), h3, ← mul_assoc, hR2]
  · rintro ⟨Φ, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_apply_eq_comp, ← mul_assoc, hR2]
    · rw [← mul_apply_eq_comp, ← mul_assoc, ← hRA.eq, mul_assoc, ← mul_assoc A, hA2]
    · rw [← mul_apply_eq_comp, ← mul_assoc, ← hRB.eq, mul_assoc, ← mul_assoc B, hAB.symm.eq,
        mul_assoc A, hB2]
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, h6, h5, h4]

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

theorem commute_vertexProj_electric_add_mass {x : V}
    (hε : ∀ e, Λ.src e = x ∨ Λ.dst e = x → ε e = 0) :
    Commute (vertexProj D Λ m x)
      (∑ e, (system Λ fun v ↦ massiveMatter D (m v)).linkEmb e
          ((massiveCouplings Λ hT a β plaq m ε).electric e) +
        ∑ v, (system Λ fun v ↦ massiveMatter D (m v)).matterEmb v
          ((massiveCouplings Λ hT a β plaq m ε).mass v)) :=
  (Commute.sum_right _ _ _ fun e _ ↦ commute_vertexProj_fermionicTerm hε (.inl e)).add_right
    (Commute.sum_right _ _ _ fun v _ ↦ commute_vertexProj_fermionicTerm hε (.inr (.inl v)))

theorem commute_vertexProj_couplings {x : V}
    (hε : ∀ e, Λ.src e = x ∨ Λ.dst e = x → ε e = 0) :
    Commute (vertexProj D Λ m x) (∑ i, (massiveCouplings Λ hT a β plaq m ε).fermionicTerm
      (fun _ ↦ parity) (.inr (.inr i))) :=
  Commute.sum_right _ _ _ fun i _ ↦ commute_vertexProj_fermionicTerm hε (.inr (.inr i))

/-- The projection is gauge invariant. -/
theorem commute_gauge_vertexProj (x : V) (g : V → G) :
    Commute ((system Λ fun v ↦ massiveMatter D (m v)).gauge g).val (vertexProj D Λ m x) :=
  commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
    ((system Λ fun v ↦ massiveMatter D (m v)).conj_gauge_matterEmb_of_mem_invariants g x
      (extremeProj_mem_invariants _ D (m x)))

theorem vertexProj_mem_physical (x : V)
    {Ψ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΨ : Ψ ∈ (system Λ fun v ↦ massiveMatter D (m v)).physical) :
    vertexProj D Λ m x Ψ ∈ (system Λ fun v ↦ massiveMatter D (m v)).physical := by
  rw [GaugeSystem.mem_physical_iff] at hΨ ⊢
  intro g
  have h1 := LinearMap.congr_fun (commute_gauge_vertexProj (D := D) (Λ := Λ) (m := m) x g).eq Ψ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hΨ] at h1
  exact h1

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

variable {κ : Type u} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ}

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

/-- The projection onto the gauge-invariant states in which two vertices are in their lowest
states. -/
theorem exists_projection_vertices
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (m : V → ℝ) (x y : V) :
    ∃ Q : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
      IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Q Q ∧ Q * Q = Q ∧
      (∀ Ψ ∈ LinearMap.range Q, Ψ ∈ (system Λ fun v ↦ massiveMatter D (m v)).physical ∧
        vertexProj D Λ m x Ψ = Ψ ∧ vertexProj D Λ m y Ψ = Ψ) ∧
      (∀ Ψ ∈ (system Λ fun v ↦ massiveMatter D (m v)).physical, vertexProj D Λ m x Ψ = Ψ →
        vertexProj D Λ m y Ψ = Ψ → Q Ψ = Ψ) ∧
      ∀ B, IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) B B →
        (∀ g, Commute ((system Λ fun v ↦ massiveMatter D (m v)).gauge g).val B) →
        Commute (vertexProj D Λ m x) B → Commute (vertexProj D Λ m y) B → Commute Q B := by
  obtain ⟨R, hR, hR2, hRr, hRx, hRc⟩ := exists_projection_physical (Λ := Λ) (fun _ ↦ basis n) μ
    (fun v ↦ massiveMatter D (m v)) hD hU hb
  have hP : ∀ z, IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (vertexProj D Λ m z) (vertexProj D Λ m z) :=
    isAdjoint_vertexProj (D := D) (Λ := Λ) (m := m) (b := b)
  have hRP : ∀ z, Commute R (vertexProj D Λ m z) := fun z ↦
    hRc _ (hP z) fun _ ↦ vertexProj_mem_physical z
  obtain ⟨h1, h2, h3⟩ := projection_mul_mul hR (hP x) (hP y)
    hR2 (vertexProj_mul_self x) (vertexProj_mul_self y) (hRP x) (hRP y) (commute_vertexProj x y)
  have h4 : ∀ Ψ, R Ψ = Ψ → Ψ ∈ (system Λ fun v ↦ massiveMatter D (m v)).physical := fun Ψ h ↦
    (SetLike.ext_iff.1 hRr Ψ).1 ⟨Ψ, h⟩
  have h5 : ∀ B, IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) B B →
      (∀ g, Commute ((system Λ fun v ↦ massiveMatter D (m v)).gauge g).val B) → Commute R B :=
    fun B hB hBg ↦ hRc B hB fun Ψ hΨ ↦ mem_physical_of_commute_gauge hBg hΨ
  exact ⟨R * (vertexProj D Λ m x * vertexProj D Λ m y), h1, h2,
    fun Ψ hΨ ↦ ⟨h4 Ψ ((h3 Ψ).1 hΨ).1, ((h3 Ψ).1 hΨ).2⟩,
    fun Ψ hΨ hx hy ↦ LinearMap.IsIdempotentElem.mem_range_iff h2 |>.1
      ((h3 Ψ).2 ⟨hRx Ψ hΨ, hx, hy⟩),
    fun B hB hBg hBx hBy ↦ (h5 B hB hBg).mul_left (hBx.mul_left hBy)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] in
/-- The electric energies and the masses are symmetric. -/
theorem isAdjoint_electric_add_mass {P H : Type*} {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM : V → Type u}
    {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {K : (system Λ matter).KogutSusskind P H}
    {τ : ∀ v, Module.End ℂ (MM v)} {oM : ∀ v, κM v} {oL : E → κ} {t : ∀ v, κM v → ℂ}
    {w : ∀ v, κM v → ℝ} {a : E → κ → ℝ} {Δ : ℝ}
    (hg : KogutSusskind.IsGappedSites (link := fun _ : E ↦ gaugeLink D) K bM (fun _ ↦ b) τ oM oL
      t w a Δ) :
    IsAdjoint (productBasis bM fun _ : E ↦ b)
      (∑ e, (system Λ matter).linkEmb e (K.electric e) +
        ∑ v, (system Λ matter).matterEmb v (K.mass v))
      (∑ e, (system Λ matter).linkEmb e (K.electric e) +
        ∑ v, (system Λ matter).matterEmb v (K.mass v)) :=
  isAdjoint_of_eigenbasis _ fun p ↦ sum_linkEmb_add_sum_matterEmb_apply Λ
    (fun _ ↦ gaugeLink D) matter bM (fun _ ↦ b) hg.electric_apply hg.mass_apply p

/-- **Trial states of the cut Hamiltonian**: its lowest energy on the gauge-invariant states in
which the vertices `x` and `y` are in their lowest states is that on all states. -/
theorem exists_projection_cut {a : E → ℝ} {c Δ v : ℝ} {k d : ℕ} {x y : V}
    (hb : IsLinkBasis μ hD hU T b ev o c)
    (hK : IsWeaklyCoupled (massiveCouplings Λ hT a β plaq m (cutHopping Λ ε x y)) T
      (fun _ ↦ basis n) (fun _ ↦ parity) (fun x ↦ massiveVacuum n (m x)) (fun _ s ↦ (-1) ^ s.card)
      (fun x s ↦ m x * s.card) a c Δ v k d) :
    ∃ Q : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
      LinearMap.range Q ≠ ⊥ ∧
      (∀ Ψ ∈ LinearMap.range Q, Ψ ∈ (system Λ fun v ↦ massiveMatter D (m v)).physical ∧
        vertexProj D Λ m x Ψ = Ψ ∧ vertexProj D Λ m y Ψ = Ψ) ∧
      minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
          (massiveHamiltonian hT β plaq (cutHopping Λ ε x y) a m) (LinearMap.range Q) 0 =
        minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
          (massiveHamiltonian hT β plaq (cutHopping Λ ε x y) a m) ⊤ 0 := by
  have hεx : ∀ e, Λ.src e = x ∨ Λ.dst e = x → cutHopping Λ ε x y e = 0 := fun e he ↦
    ite_eq_left (by tauto)
  have hεy : ∀ e, Λ.src e = y ∨ Λ.dst e = y → cutHopping Λ ε x y e = 0 := fun e he ↦
    ite_eq_left (by tauto)
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb.haarInner_eq
    fun v ↦ (hK.site v).toIsFermionSite
  have hg := isGappedSites_of_isGappedSite (o := o) hb.casimir_eq hb.ev_vacuum hb.le_ev
    hK.isWeak.gap_pos.le hK.link_gap.pos hK.electric_eq hK.le_link hK.site
  have hH := hS.isAdjoint_sum_couplings hK.isHermitian
  have hτ : ∀ v, parity ∈ (massiveMatter D (m v)).invariants := fun v ↦
    (isJWString_massiveMatter m v).mem_invariants
  obtain ⟨Q, hQ, hQ2, hQr, hQx, hQc⟩ := exists_projection_vertices (Λ := Λ) hb.haarInner_eq m x y
  have hvac := hQx _ (productBasis_vacuum_mem_physical (Λ := Λ) (b := b) hb.vacuum hK.site)
    (vertexProj_vacuum x fun _ ↦ o) (vertexProj_vacuum y fun _ ↦ o)
  have hbot : LinearMap.range Q ≠ ⊥ := fun h0 ↦
    (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).ne_zero
      (fun v ↦ massiveVacuum n (m v), fun _ ↦ o) ((Submodule.mem_bot ℂ).1 (h0 ▸ ⟨_, hvac⟩))
  have hadj := isAdjoint_electric_add_mass hg
  have h1 := hQc _ hadj (fun g ↦ commute_gauge_electric_add_mass _ hτ g)
    (commute_vertexProj_electric_add_mass hεx) (commute_vertexProj_electric_add_mass hεy)
  have h2 := hQc _ hH (fun g ↦ commute_gauge_couplings _ hτ g)
    (commute_vertexProj_couplings hεx) (commute_vertexProj_couplings hεy)
  exact ⟨Q, hbot, hQr, hK.isWeak.minMaxValueOn_range_eq hS hg hH hQ hQ2 h1 h2 hvac⟩

/-- **The energy of a broken string**: see the module docstring. -/
theorem pairEnergy_le_broken [Nonempty n] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    {a₀ C c Δ v : ℝ} (hc : HasLinkGap T c) (hΔ : 0 < Δ)
    (ha : Δ ≤ a₀ * c) (hm : ∀ x, Δ ≤ |m x|) (hv : 0 ≤ v)
    (hβ : ∀ p, Fintype.card n * ‖β p‖ ≤ v) (hε : ∀ e, Fintype.card n * ‖ε e‖ ≤ v) {q z : ℕ}
    (hlen : ∀ p, (plaq p).2.length ≤ 4) (hq : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ q)
    (hz : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} ≤ z) (hqz : q + 1 ≤ z)
    (hweak : 80 * Real.exp 1 * z * v ≤ Δ)
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1) (htr : ∀ i, (T i).val.trace = 0)
    {x y x' y' : V} (hxy : x ≠ y) (hx' : m x' < 0) (hy' : 0 < m y')
    (p₁ : Λ.Path x x') (hp₁ : p₁.links.card = p₁.length)
    (p₂ : Λ.Path y' y) (hp₂ : p₂.links.card = p₂.length) :
    pairEnergy (fun _ ↦ basis n) μ (massiveCouplings Λ hT (fun _ ↦ a₀) β plaq m ε)
        (fun _ ↦ parity) x y ≤
      minMaxValue (fun _ ↦ basis n) μ (massiveHamiltonian hT β plaq ε (fun _ ↦ a₀) m)
          (system Λ fun v ↦ massiveMatter D (m v)).physical 0 +
        (|m x'| + |m y'| + a₀ * C * (p₁.length + p₂.length) + 2 * hoppingCost n Λ ε x' y') := by
  have hK := isWeaklyCoupled_massive (hT := hT) (a := fun _ : E ↦ a₀) hc hΔ (fun _ ↦ ha) hm hv hβ hε
    hlen hq hz hqz hweak
  have hcut : ∀ e, Fintype.card n * ‖cutHopping Λ ε x' y' e‖ ≤ v := fun e ↦ by
    rw [cutHopping]
    split_ifs
    · rwa [norm_zero, mul_zero]
    · exact hε e
  have hK₀ := isWeaklyCoupled_massive (hT := hT) (a := fun _ : E ↦ a₀) hc hΔ (fun _ ↦ ha) hm hv hβ
    hcut hlen hq hz hqz hweak
  have ha₀ : 0 ≤ a₀ := (pos_of_mul_pos_left (hΔ.trans_le ha) hc.pos.le).le
  obtain ⟨κ, b, ev, o, h1, h2, h3, h4, h5⟩ := exists_vacuum_eigenbasis.{u} μ hD hU hc hT
  have hb : IsLinkBasis μ hD hU T b ev o c :=
    ⟨h1, h2, h4, h3, h5, finite_setOf_casimir_le hD hU hT h2⟩
  have hev0 : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, h3]
    · exact hc.pos.le.trans (h5 k hk)
  obtain ⟨Q, hQ0, hQ, hQE⟩ := exists_projection_cut hb hK₀
  set H := massiveHamiltonian hT β plaq ε (fun _ ↦ a₀) m with hH
  set H₀ := massiveHamiltonian hT β plaq (cutHopping Λ ε x' y') (fun _ ↦ a₀) m with hH₀
  set cost := hoppingCost n Λ ε x' y' with hcost
  have hdiff := fun Ψ ↦ abs_le.1 (abs_re_basisInner_sub_cut_le (hT := hT) (β := β) (plaq := plaq)
    (m := m) (ε := ε) (a := fun _ ↦ a₀) h1 x' y' Ψ)
  -- the cut Hamiltonian has a lowest energy of at most the original one plus the cost
  have hlow : minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) H₀ ⊤ 0 ≤
      minMaxValue (fun _ ↦ basis n) μ H (system Λ fun v ↦ massiveMatter D (m v)).physical 0 +
        cost := by
    have h6 := hK.minMaxValue_gap μ hD hU hT
    rw [h6.1, minMaxValue, rayleighBounds_eq _ μ hD hU h1, ← sub_le_iff_le_add]
    have h7 : (minMaxBoundsOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) H ⊤ 0
        ).Nonempty := by
      have h8 := h6.2.1.mono (rayleighBounds_mono le_top)
      rwa [rayleighBounds_eq _ μ hD hU h1] at h8
    refine le_csInf h7 fun e he ↦ le_of_mem_minMaxBoundsOn (fun Ψ _ ↦ ?_) he
    obtain ⟨c₀, hc₀⟩ := exists_mul_le_fermionicHamiltonian (Λ := Λ)
      (K := massiveCouplings Λ hT (fun _ ↦ a₀) β plaq m (cutHopping Λ ε x' y')) μ h1 h2 hev0
      (fun _ ↦ rfl) (fun _ ↦ ha₀) fun v ↦ isFermionSite_massiveMatter D (m v)
    have h8 := minMaxValueOn_zero_mul_le (fun Ψ _ ↦ hc₀ Ψ) (Submodule.mem_top (x := Ψ))
    have h9 := (hdiff Ψ).1
    rw [sub_mul]
    linarith
  -- the trial states
  have hN : (0 : ℝ) < Fintype.card n ^ 2 := by
    have : 0 < Fintype.card n := Fintype.card_pos
    positivity
  have key : pairEnergy (fun _ ↦ basis n) μ (massiveCouplings Λ hT (fun _ ↦ a₀) β plaq m ε)
      (fun _ ↦ parity) x y - (|m x'| + |m y'| + a₀ * C * (p₁.length + p₂.length) + cost) ≤
      minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) H₀ (LinearMap.range Q)
        0 := by
    obtain ⟨Ψ₀, hΨ₀, hΨ₀0⟩ := (Submodule.ne_bot_iff _).1 hQ0
    refine le_csInf (minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).2 hΨ₀)
      (finrank_span_singleton hΨ₀0)) fun e he ↦ le_of_mem_minMaxBoundsOn (fun Ψ hΨ ↦ ?_) he
    obtain ⟨hΨp, hΨx, hΨy⟩ := hQ Ψ hΨ
    have h6 : ∀ i, (system Λ fun v ↦ massiveMatter D (m v)).jwCreation (fun _ ↦ parity) x' i Ψ
        = 0 := fun i ↦ by
      rw [← hΨx, ← mul_apply_eq_comp, jwCreation_mul_vertexProj hx', LinearMap.zero_apply]
    have h7 : ∀ i, (system Λ fun v ↦ massiveMatter D (m v)).jwAnnihilation (fun _ ↦ parity) y' i Ψ
        = 0 := fun i ↦ by
      rw [← hΨy, ← mul_apply_eq_comp, jwAnnihilation_mul_vertexProj hy'.not_gt,
        LinearMap.zero_apply]
    have h8 := pairEnergy_mul_le μ hD hU hT (K := massiveCouplings Λ hT (fun _ ↦ a₀) β plaq m ε)
      (fun _ ↦ rfl) (fun _ ↦ ha₀) (fun v ↦ isFermionSite_massiveMatter D (m v)) hxy h1
      (isCovariant_mesons p₁ p₂ hΨp)
    have h9 := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (n × n))) ↦
      (hdiff (holeString m p₁ k.1 (fermionString m p₂ k.2 Ψ))).2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h9
    rw [sum_norm_mesons h1 h6 h7] at h8 h9
    have hεx : ∀ e, Λ.src e = x' ∨ Λ.dst e = x' → cutHopping Λ ε x' y' e = 0 := fun e he ↦
      ite_eq_left (by tauto)
    have hεy : ∀ e, Λ.src e = y' ∨ Λ.dst e = y' → cutHopping Λ ε x' y' e = 0 := fun e he ↦
      ite_eq_left (by tauto)
    rw [sum_energy_mesons h1 hC htr h6 h7 p₁ p₂ hεx hεy hp₁ hp₂] at h9
    rw [abs_of_neg hx', abs_of_pos hy']
    refine le_of_mul_le_mul_left ?_ hN
    have h10 := h8.trans (sub_le_iff_le_add.1 h9)
    linarith
  rw [hQE] at key
  linarith

end Bound

end YangMills

end LGT

end
