/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualRoundTransport
import TNLean.PEPS.AreaLaw.Scanner.Rounds.SupportCompatibility
import TNLean.PEPS.AreaLaw.Scanner.Rounds.TransportDimension

/-!
# The transport bound of the scan for sites of different dimensions

TNLean applies its transport bound to all rounds of the scan for sites with `q` states each and
for the constraints of a Hamiltonian. Here the sites have different dimensions and the energy is an
arbitrary finite family of positive contractions. Two remarks make this possible without a change
of TNLean.

* The scan and the energy may have **different labels**. The scan runs with the labels of the terms
  near the truncation set `S₀`. A term whose support avoids `S₀` never splits, however large it is,
  because every site outside `S₀` has the same status at all times
  (`state_eq_true`). Hence the number of terms at a site has to be bounded for the near terms only.
* A dimension enters only through the sites that move and through the supports of the terms that
  split. They lie within the distance `2 r₀` of `S₀`, and there an upper bound `q` of the dimensions
  is enough.

These statements mention no gauge theory and belong in TNLean, next to
`TNLean/PEPS/AreaLaw/Scanner/Rounds/ActualRoundTransport.lean`, whose proof they follow.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Set Filter Topology MeasureTheory PermutationRepresentation Entropy
open ManyBody (ambientDilation planeDomainGraph ambientDepth supDist designatedSupport)

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open TensorPower TensorPower.ReplicaTransport

-- The scan with variable site dimensions allows the five constants to be supplied
-- separately. This formulation is adapted from TNLean's ActualRoundTransport
-- (copyright 2026 TNLean contributors, Apache 2.0).
/-- The conclusion of the finite-family transport theorem
`TensorPower.ReplicaTransport.transport_finite_family` at the constants `c₀, C_ent, e_ent, C_en,
e_en`, with every type in the lowest universe: transport errors `C_ent k a K a^{1/4} ℓ^{e_ent}`
and `C_en a² ℓ^{e_en}` whenever `a ℓ ≤ c₀`. `exists_finiteFamilyTransportBound` supplies such
constants with `0 < c₀`, chosen before any physical data. Source: Proposition 7.4,
`06-transport.tex`, lines 377–434, applied in `08-scanner.tex`, lines 83–154. -/
def FiniteFamilyTransportBound (c₀ Cent eent Cen een : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (n : V → ℕ) [∀ v, NeZero (n v)]
    {K : ℕ} {J : Type} [Fintype J] {H : J → Type}
    [∀ j, Fintype (H j)] [∀ j, DecidableEq (H j)] {C : (j : J) → H j → Type}
    [∀ j h, Fintype (C j h)] [∀ j h, DecidableEq (C j h)]
    (D : ∀ j, TransportData V K (H j) (C j))
    {ι : Type} [Fintype ι] (E : EnergyTerms V n ι),
    (∀ j, (D j).IsAdmissible) → (∀ i, 0 ≤ E.term i) → (∀ i, E.term i ≤ 1) →
    (∀ i, ManyBody.IsSupportedOn (E.term i) (E.support i)) →
    (∀ j, (D j).SupportCompatible E) →
    ∀ {a ℓ : ℝ}, 0 < a → 1 ≤ ℓ → a * ℓ ≤ c₀ →
    (∀ j k, (D j).CrossBandCommute n (a / 2) k) →
    (∀ j h c g, logDim n ((D j).move h c g).subsystem ≤ ℓ) →
    (∀ j i, ((D j).splitLeaves E i).Nonempty → logDim n (E.support i) ≤ ℓ) →
    ∃ (β r : ℕ → ℝ) (Cβ : ℝ), 0 ≤ Cβ ∧
      (∀ k, 0 ≤ β k) ∧ (∀ k, 0 ≤ r k) ∧
      (∀ k, β k ≤ Cβ * Real.log (k + 2)) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ (j : J) (k : ℕ) (pre : Config k (fun v => Fin (n v)) → ℂ),
        pre ∈ symmetricSubspace k (fun v => Fin (n v)) → pre ≠ 0 →
        (∀ p ∈ Ioo (0 : ℝ) 1,
          HasDerivAt
            (fun q => -Real.log
              (Transport.filteredNormSq ((D j).rootPath n (a / 2) k q) pre))
            ((D j).exactDerivative n (a / 2) k pre p) p ∧
          (k : ℝ) * a * (D j).entropyGain n (a / 2) k pre p -
              Cent * k * a * K * a ^ (1 / 4 : ℝ) * ℓ ^ eent - β k ≤
            (D j).exactDerivative n (a / 2) k pre p ∧
          ∀ E₀ : ℝ, E.replicaEnergy k *ᵥ pre = (E₀ : ℂ) • pre →
            let v := Transport.filteredVector ((D j).rootPath n (a / 2) k p) pre
            (star v ⬝ᵥ (E.replicaEnergy k *ᵥ v)).re ≤
              2 * E₀ + Cen * a ^ 2 * ℓ ^ een *
                (D j).energyError E (a / 2) k pre p + r k) ∧
        ∀ p₀ p₁ : ℝ, 0 ≤ p₀ → p₀ ≤ p₁ → p₁ ≤ 1 →
          ∫ p in p₀..p₁, ((k : ℝ) * a * (D j).entropyGain n (a / 2) k pre p -
              Cent * k * a * K * a ^ (1 / 4 : ℝ) * ℓ ^ eent - β k) ≤
            Real.log (Transport.filteredNormSq ((D j).rootPath n (a / 2) k p₀) pre) -
              Real.log (Transport.filteredNormSq ((D j).rootPath n (a / 2) k p₁) pre)

/-- The finite-family transport bound holds at the explicit transport constants: threshold
`1/8`, entropy constant `200000` with exponent `2`, and energy constant
`3 (18 π² + 6144 e^{π² + 1})` with exponent `4`.
Source: Proposition 7.4, `06-transport.tex`, lines 377–434, applied in `08-scanner.tex`,
lines 83–154. -/
theorem finiteFamilyTransportBound_explicit :
    FiniteFamilyTransportBound TensorPower.ReplicaTransport.transportThreshold
      TensorPower.ReplicaTransport.transportEntropyConst
      TensorPower.ReplicaTransport.transportEntropyExponent
      TensorPower.ReplicaTransport.transportEnergyConst
      TensorPower.ReplicaTransport.transportEnergyExponent :=
  @TensorPower.ReplicaTransport.transport_finite_family_explicit

/-- There are constants with `0 < c₀` satisfying `FiniteFamilyTransportBound`, namely the
explicit ones of `finiteFamilyTransportBound_explicit`. Source: Proposition 7.4,
`06-transport.tex`, lines 377–434, applied in `08-scanner.tex`, lines 83–154. -/
theorem exists_finiteFamilyTransportBound :
    ∃ c₀ Cent eent Cen een : ℝ, 0 < c₀ ∧ FiniteFamilyTransportBound c₀ Cent eent Cen een :=
  ⟨_, _, _, _, _, TensorPower.ReplicaTransport.transportThreshold_pos,
    finiteFamilyTransportBound_explicit⟩

section Status
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
  (S : CollarScan V I)

/-- A fill does not change an assigned status. -/
theorem fill_eq_some (g r k : ℕ) (σ : PhysicalPartition V) {x : V} {b : Bool}
    (h : σ x = some b) :
    fill S.A S.depth S.n (S.lower g r) (S.upper g r) k σ x = some b := by
  cases he : fillSlot S.A S.depth S.n (S.lower g r) (S.upper g r) (fillSide k)
    (fillCount k (fillSide k)) with
  | none => simpa [fill, he] using h
  | some y => simp [fill, he, assign, h]

/-- A charge does not change an assigned status. -/
theorem chargeStep_eq_some (g r k : ℕ) (c : Bool × Fin S.M) (σ : PhysicalPartition V) {x : V}
    {b : Bool} (h : σ x = some b) : S.chargeStep g r k c σ x = some b := by
  cases he : S.selected g r k c with
  | none => simpa [chargeStep, he] using h
  | some i =>
    simp only [chargeStep, he, charge]
    split_ifs
    · simp [assign, h]
    · exact h

/-- Outside the truncation set the initial status is the far one. -/
theorem initial_eq_true {L : ℕ} (hL : 8 * S.K * S.m ≤ L) (g : Fin S.K) (r : Fin S.m) {x : V}
    (hx : x ∉ S.truncationSet L) :
    initialPartition S.A S.depth (S.lower g r) (S.upper g r) x = some true := by
  have hup : S.upper g r ≤ L := by
    have h1 : 8 * g.val * S.m + 5 * S.m + r.val ≤ L := by
      have := r.isLt
      calc _ ≤ 8 * g.val * S.m + 8 * S.m := by omega
        _ = 8 * (g.val + 1) * S.m := by ring
        _ ≤ 8 * S.K * S.m := Nat.mul_le_mul_right S.m (Nat.mul_le_mul_left 8 g.isLt)
        _ ≤ L := hL
    simp only [upper]; exact_mod_cast h1
  have hlo : S.lower g r ≤ S.upper g r := by
    simp only [upper, lower]; push_cast; nlinarith [Int.natCast_nonneg S.m]
  by_cases hA : x ∈ S.A
  · have hd : (L : ℤ) < S.depth x := by
      by_contra h
      exact hx (Finset.mem_filter.2 ⟨hA, not_lt.1 h⟩)
    simp only [initialPartition, hA, not_true_eq_false, ite_false]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · simp [initialPartition, hA]

/-- Outside the truncation set every status is the far one, at all times. -/
theorem state_eq_true {L k : ℕ} (hL : 8 * S.K * S.m ≤ L) (h : History S.K S.m S.M k)
    (g : Fin S.K) {x : V} (hx : x ∉ S.truncationSet L) : S.state h g x = some true := by
  have key : ∀ (k : ℕ) (c : Fin k → Bool × Fin S.M), S.bandState g (h.1 g) k c x = some true := by
    intro k
    induction k with
    | zero => intro c; exact S.initial_eq_true hL g (h.1 g) hx
    | succ k ih =>
      intro c
      simp only [bandState, pairStep]
      exact S.chargeStep_eq_some _ _ _ _ _ (S.fill_eq_some _ _ _ _ (ih _))
  exact key k _

/-- Outside the truncation set every status before a charge is the far one. -/
theorem oldChargeState_eq_true {L k : ℕ} (hL : 8 * S.K * S.m ≤ L) (h : History S.K S.m S.M k)
    (g : Fin S.K) {x : V} (hx : x ∉ S.truncationSet L) : S.oldChargeState h g x = some true :=
  S.fill_eq_some _ _ _ _ (S.state_eq_true hL h g hx)

end Status

set_option linter.unusedDecidableInType false in
/-- The dimension of a set of sites with at most `q` states each. -/
theorem logDim_map_le {V : Type*} [DecidableEq V] (n : V ⊕ Bool → ℕ) [∀ v, NeZero (n v)]
    (B : Finset V) {q : ℕ} (h : ∀ x ∈ B, n (Sum.inl x) ≤ q) :
    logDim n (B.map ⟨Sum.inl, Sum.inl_injective⟩) ≤ Real.log (Real.exp 1 * (q : ℝ) ^ B.card) := by
  have h0 (x : V) : (0 : ℝ) < n (Sum.inl x) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [logDim, Finset.prod_map]
  refine Real.log_le_log (mul_pos (Real.exp_pos _) (Finset.prod_pos fun x _ ↦ h0 x)) ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Finset.prod_const]
  gcongr with x hx
  exact h x hx

/-- **Transport for all rounds of the scan: sites of different dimensions and far terms without
restriction.** The labels `I` of the scan are separate from the labels `ι` of the energy. -/
theorem actualRounds_transport_sites {c₀ Cent eent Cen een : ℝ}
    (htransport : FiniteFamilyTransportBound c₀ Cent eent Cen een)
    {Λ T : Finset (ℤ × ℤ)} {I ι : Type} [Fintype I] [LinearOrder I] [Fintype ι]
    (S : CollarScan ↥Λ I) (hT : T.Nonempty) (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (n : ↥Λ ⊕ Bool → ℕ) [∀ v, NeZero (n v)] (E : EnergyTerms (↥Λ ⊕ Bool) n ι)
    (h0 : ∀ i, 0 ≤ E.term i) (h1 : ∀ i, E.term i ≤ 1)
    (hsupp : ∀ i, ManyBody.IsSupportedOn (E.term i) (E.support i))
    {L q : ℕ} (hq : 1 ≤ q)
    -- a term is near, with the designated support of a label of the scan, or avoids the set `S₀`
    (hE : ∀ i, (∃ j, E.support i = (designatedSupport S.graph (S.truncationSet L) S.r₀
        (S.anchor j)).map ⟨Sum.inl, Sum.inl_injective⟩) ∨
      ∃ B : Finset ↥Λ, E.support i = B.map ⟨Sum.inl, Sum.inl_injective⟩ ∧
        Disjoint B (S.truncationSet L))
    -- dimensions are bounded within the distance `2 r₀` of `S₀` only
    (hdim : ∀ y ∈ S.truncationSet L, ∀ x, S.graph.edist y x ≤ (2 * S.r₀ : ℕ) → n (Sum.inl x) ≤ q)
    (hn : 0 < S.n) (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m)
    (hL : 8 * S.K * S.m ≤ L) (hm : 0 < S.m) (hM : 0 < S.M)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    {a : ℝ} (ha : 0 < a) (haℓ : a * transportLogDimBound q S.r₀ ≤ c₀) :
    let D := S.actualRoundData hm hM
    let ℓ := transportLogDimBound q S.r₀
    ∃ (β r : ℕ → ℝ) (Cβ : ℝ), 0 ≤ Cβ ∧ (∀ k, 0 ≤ β k) ∧ (∀ k, 0 ≤ r k) ∧
      (∀ k, β k ≤ Cβ * Real.log (k + 2)) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ (j : Fin (2 * S.n * S.m)) (k : ℕ) (pre : Config k (fun v => Fin (n v)) → ℂ),
        pre ∈ symmetricSubspace k (fun v => Fin (n v)) → pre ≠ 0 →
        (∀ p ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun q => -Real.log
              (Transport.filteredNormSq ((D j).rootPath n (a / 2) k q) pre))
            ((D j).exactDerivative n (a / 2) k pre p) p ∧
          (k : ℝ) * a * (D j).entropyGain n (a / 2) k pre p -
              Cent * k * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent - β k ≤
            (D j).exactDerivative n (a / 2) k pre p ∧
          ∀ E₀ : ℝ, E.replicaEnergy k *ᵥ pre = (E₀ : ℂ) • pre →
            let v := Transport.filteredVector ((D j).rootPath n (a / 2) k p) pre
            (star v ⬝ᵥ (E.replicaEnergy k *ᵥ v)).re ≤
              2 * E₀ + Cen * a ^ 2 * ℓ ^ een * (D j).energyError E (a / 2) k pre p + r k) ∧
        ∀ p₀ p₁ : ℝ, 0 ≤ p₀ → p₀ ≤ p₁ → p₁ ≤ 1 →
          ∫ p in p₀..p₁, ((k : ℝ) * a * (D j).entropyGain n (a / 2) k pre p -
              Cent * k * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent - β k) ≤
            Real.log (Transport.filteredNormSq ((D j).rootPath n (a / 2) k p₀) pre) -
              Real.log (Transport.filteredNormSq ((D j).rootPath n (a / 2) k p₁) pre) := by
  classical
  intro D ℓ
  -- a set that avoids `S₀` has a constant status
  have hfar {k : ℕ} (h : History S.K S.m S.M k) (g : Fin S.K) {B : Finset ↥Λ}
      (hB : Disjoint B (S.truncationSet L)) :
      (∃ part : Option Bool, ∀ x ∈ B, S.state h g x = part) ∧
        ∃ part : Option Bool, ∀ x ∈ B, S.oldChargeState h g x = part :=
    ⟨⟨some true, fun _ hx ↦ S.state_eq_true hL h g (Finset.disjoint_left.1 hB hx)⟩,
      ⟨some true, fun _ hx ↦ S.oldChargeState_eq_true hL h g (Finset.disjoint_left.1 hB hx)⟩⟩
  have hself (y) (hy : y ∈ S.truncationSet L) : n (Sum.inl y) ≤ q := hdim y hy y (by simp)
  have hmid {k : ℕ} (h : History S.K S.m S.M k) (g : Fin S.K) (y)
      (hy : y ∈ middle (S.state h g) ∨ y ∈ middle (S.oldChargeState h g)) :
      n (Sum.inl y) ≤ q := by
    refine hself y ?_
    by_contra hc
    rcases hy with hy | hy
    · have := (Finset.mem_filter.1 hy).2
      rw [S.state_eq_true hL h g hc] at this; cases this
    · have := (Finset.mem_filter.1 hy).2
      rw [S.oldChargeState_eq_true hL h g hc] at this; cases this
  -- a designated support that is not constant is a ball that meets `S₀`
  have hball (j : I) (B : Finset ↥Λ) (hB : B = S.ball j)
      (hmeet : ¬ Disjoint B (S.truncationSet L)) : ∀ x ∈ B, n (Sum.inl x) ≤ q := by
    intro x hx
    obtain ⟨y, hyB, hy⟩ := Finset.not_disjoint_iff.1 hmeet
    subst hB
    refine hdim y hy x ?_
    have h1 := (Finset.mem_filter.1 hx).2
    have h2 := (Finset.mem_filter.1 hyB).2
    calc S.graph.edist y x ≤ S.graph.edist y (S.anchor j) + S.graph.edist (S.anchor j) x :=
          S.graph.edist_triangle
      _ ≤ (S.r₀ : ℕ∞) + S.r₀ := add_le_add (by rwa [SimpleGraph.edist_comm]) h1
      _ = _ := by push_cast; ring
  have hst {k : ℕ} (h : History S.K S.m S.M k) (g : Fin S.K) (j : I)
      (hnc : ¬ ∃ part : Option Bool, ∀ x ∈ designatedSupport S.graph (S.truncationSet L) S.r₀
        (S.anchor j), S.state h g x = part) :
      logDim n ((designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor j)).map
        ⟨Sum.inl, Sum.inl_injective⟩) ≤ transportLogDimBound q S.r₀ :=
    (logDim_map_le n _ (hball j _
      ((S.isBandStatus_state h g).designatedSupport_eq_ball_of_not_constant hL hnc)
      fun hd ↦ hnc (hfar h g hd).1)).trans
      ((S.isBandStatus_state h g).log_designatedSupport_dimension_le hgraph hq hL hnc)
  have hold {k : ℕ} (h : History S.K S.m S.M k) (g : Fin S.K) (j : I)
      (hnc : ¬ ∃ part : Option Bool, ∀ x ∈ designatedSupport S.graph (S.truncationSet L) S.r₀
        (S.anchor j), S.oldChargeState h g x = part) :
      logDim n ((designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor j)).map
        ⟨Sum.inl, Sum.inl_injective⟩) ≤ transportLogDimBound q S.r₀ :=
    (logDim_map_le n _ (hball j _
      ((S.isBandStatus_oldChargeState h g).designatedSupport_eq_ball_of_not_constant hL hnc)
      fun hd ↦ hnc (hfar h g hd).2)).trans
      ((S.isBandStatus_oldChargeState h g).log_designatedSupport_dimension_le hgraph hq hL hnc)
  have hgeo : S.PrefixGeometry hT L := ⟨hgraph, hdepth, hn, hr, hDpos, hD, hL, hrows⟩
  refine htransport n D E (S.actualRoundData_isAdmissible hm hM) h0 h1 hsupp ?_ ha
    (one_le_transportLogDimBound hq S.r₀) haℓ ?_ ?_ ?_
  · intro j
    have hs := S.actualRoundHistory_length_add_one_le j
    refine S.actualRoundData_induction hm hM j (fun _ _ _ D => D.SupportCompatible E) ?_ ?_
    · rintro - ⟨h, c⟩ i g
      rcases hE i with ⟨j', hj'⟩ | ⟨B, hB, hdis⟩
      · have := S.chargeTransportData_supportCompatible_planeDomainGraph hgeo
          (historyMeanTree S.K S.m S.M hm hM (j.val / 2)) (fun _ => chargeChoiceTree S.K S.M hM)
          hs hclear n ⟨fun _ ↦ 0, fun j ↦ (designatedSupport S.graph
            (S.truncationSet L) S.r₀ (S.anchor j)).map ⟨Sum.inl, Sum.inl_injective⟩⟩
          (fun _ => rfl) ⟨h, c⟩ j' g
        rw [hj']; exact this
      · left
        rw [hB]
        cases c with
        | none => exact augmentedPartition_contains_of_constant _ _ (hfar h g hdis).2
        | some c =>
          change ((S.chargeTransportData _ _).new h c g).Contains _
          rw [chargeTransportData_new]
          exact augmentedPartition_contains_of_constant _ _ (hfar _ g hdis).1
    · rintro - ⟨h, c⟩ i g
      rcases hE i with ⟨j', hj'⟩ | ⟨B, hB, hdis⟩
      · have := S.fillTransportData_supportCompatible_planeDomainGraph hgeo
          (historyMeanTree S.K S.m S.M hm hM (j.val / 2))
          hs hclear n ⟨fun _ ↦ 0, fun j ↦ (designatedSupport S.graph
            (S.truncationSet L) S.r₀ (S.anchor j)).map ⟨Sum.inl, Sum.inl_injective⟩⟩
          (fun _ => rfl) ⟨h, c⟩ j' g
        rw [hj']; exact this
      · left
        rw [hB]
        cases c with
        | none => exact augmentedPartition_contains_of_constant _ _ (hfar h g hdis).1
        | some c =>
          change ((S.fillTransportData _).new h c g).Contains _
          rw [fillTransportData_new]
          exact augmentedPartition_contains_of_constant _ _ (hfar h g hdis).2
  · intro j k
    refine S.actualRoundData_induction hm hM j
      (fun _ _ _ D => D.CrossBandCommute n (a / 2) k) ?_ ?_
    · intro _
      exact S.chargeTransportData_crossBandCommute
        (historyMeanTree S.K S.m S.M hm hM (j.val / 2))
        (fun _ => chargeChoiceTree S.K S.M hM) n (half_pos ha).le k
    · intro _
      exact S.fillTransportData_crossBandCommute
        (historyMeanTree S.K S.m S.M hm hM (j.val / 2)) n (half_pos ha).le k
  · intro j
    refine S.actualRoundData_induction hm hM j
      (fun _ _ _ D => ∀ hist c g, logDim n (D.move hist c g).subsystem ≤
        transportLogDimBound q S.r₀) ?_ ?_
    · intro _ h c g
      change logDim n (S.quantumChargeMove g (h.1 g) _ (c g) (S.oldChargeState h g)).subsystem ≤ _
      rw [quantumChargeMove_subsystem]
      exact (logDim_map_le n _ fun x hx ↦ hmid h g x (Or.inr (Finset.mem_sdiff.1 hx).1)).trans
        (S.log_chargeStep_moved_dimension_le_planeDomainGraph hgraph _ _ _ _ _ hq)
    · intro _ h c g
      change logDim n (S.quantumFillMove g (h.1 g) _ (S.state h g)).subsystem ≤ _
      rw [quantumFillMove_subsystem]
      refine (logDim_map_le n _ fun x hx ↦ hmid h g x (Or.inl (Finset.mem_sdiff.1 hx).1)).trans ?_
      refine log_physicalDimension_le_of_card_le _ hq
        ((card_fill_moved_le_one S.A S.depth S.n _ _ _ _).trans ?_)
      exact Nat.one_le_pow _ _ (by omega)
  · intro j
    refine S.actualRoundData_induction hm hM j
      (fun _ _ _ D => ∀ i, (D.splitLeaves E i).Nonempty →
        logDim n (E.support i) ≤ transportLogDimBound q S.r₀) ?_ ?_
    · rintro - i ⟨⟨h, c⟩, hj⟩
      obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hj).2
      rcases hE i with ⟨j', hj'⟩ | ⟨B, hB, hdis⟩
      · rw [hj'] at hg ⊢
        cases c with
        | none => exact hold h g j' fun hc ↦ hg (augmentedPartition_contains_of_constant _ _ hc)
        | some c =>
          change ¬ ((S.chargeTransportData _ _).new h c g).Contains _ at hg
          rw [chargeTransportData_new] at hg
          exact hst _ g j' fun hc ↦ hg (augmentedPartition_contains_of_constant _ _ hc)
      · rw [hB] at hg
        cases c with
        | none => exact (hg (augmentedPartition_contains_of_constant _ _ (hfar h g hdis).2)).elim
        | some c =>
          change ¬ ((S.chargeTransportData _ _).new h c g).Contains _ at hg
          rw [chargeTransportData_new] at hg
          exact (hg (augmentedPartition_contains_of_constant _ _ (hfar _ g hdis).1)).elim
    · rintro - i ⟨⟨h, c⟩, hj⟩
      obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hj).2
      rcases hE i with ⟨j', hj'⟩ | ⟨B, hB, hdis⟩
      · rw [hj'] at hg ⊢
        cases c with
        | none => exact hst h g j' fun hc ↦ hg (augmentedPartition_contains_of_constant _ _ hc)
        | some c =>
          change ¬ ((S.fillTransportData _).new h c g).Contains _ at hg
          rw [fillTransportData_new] at hg
          exact hold _ g j' fun hc ↦ hg (augmentedPartition_contains_of_constant _ _ hc)
      · rw [hB] at hg
        cases c with
        | none => exact (hg (augmentedPartition_contains_of_constant _ _ (hfar h g hdis).1)).elim
        | some c =>
          change ¬ ((S.fillTransportData _).new h c g).Contains _ at hg
          rw [fillTransportData_new] at hg
          exact (hg (augmentedPartition_contains_of_constant _ _ (hfar h g hdis).2)).elim

/-- Terms that never split do not enter the error of the energy. -/
theorem energyError_sum_eq {V : Type} [Fintype V] [DecidableEq V] {n : V → ℕ}
    [∀ v, NeZero (n v)] {K : ℕ} {H : Type} [Fintype H] [DecidableEq H] {C : H → Type}
    [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)] (D : TransportData V K H C)
    {I J : Type} [Fintype I] [Fintype J] (E : EnergyTerms V n I) (F : EnergyTerms V n J)
    (hF : ∀ i, D.splitLeaves F i = ∅) (t : ℝ) (k : ℕ)
    (pre : Config k (fun v => Fin (n v)) → ℂ) (p : ℝ) :
    D.energyError (⟨Sum.elim E.term F.term, Sum.elim E.support F.support⟩ :
      EnergyTerms V n (I ⊕ J)) t k pre p = D.energyError E t k pre p := by
  classical
  have h0 (i : J) : D.splitLeaves (⟨Sum.elim E.term F.term, Sum.elim E.support F.support⟩ :
      EnergyTerms V n (I ⊕ J)) (Sum.inr i) = ∅ := hF i
  unfold TransportData.energyError
  rw [Fintype.sum_sum_type]
  simp only [h0, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

end TNLean.PEPS.AreaLaw.Scan.CollarScan
