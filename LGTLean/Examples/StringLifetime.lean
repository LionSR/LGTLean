/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GaugeOrderParameter
import LGTLean.Examples.StringDressing
import LGTLean.Models.YangMills.FundamentalLabel
import LGTLean.Models.YangMills.PhysicalHamiltonian
import LGTLean.Net.GeneratedNet
import LGTLean.Reduction.DiagonalPenalty
import LGTLean.Reduction.MetastableDynamics
import LGTLean.Reduction.PropagatorScale
import LGTLean.Reduction.ThermalExchange

/-!
# The lifetime of the string of flux between two static charges

An open chain with the gauge group `SU(N)` and staggered quarks of mass `M` has at strong coupling a
state with a string of flux between two static charges in which the string does not break before a
time that is exponentially long in `M / (a C_F)`, uniformly in the length of the string and of the
chain and without a cutoff of the electric field:
`LGT.YangMills.exists_isLongLivedString_specialUnitary`. The general form for a compact group and
static charges in any irreducible representation that is not trivial is
`LGT.YangMills.MatterSites.exists_isLongLivedString`.

The initial state is the dressed string of `LGT.YangMills.MatterSites.exists_dressed_string`. The
projection on the sector of the static charges is not a local operator, so the statement on the
dynamics is restricted to gauge-invariant even observables (`LGT.YangMills.MatterSites.gaugeNet`),
which commute with it. A quench from the bare string is not covered.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.PatternGap LGT.ProductVacuum LGT.FluxTail
  LGT.UniformTrotter
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

/-- A term that is on-site for a net and that the elements of `𝒢` preserve is on-site for the net
of the operators that commute with `𝒢`. -/
theorem IsOnSite.commutant {X V : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))}
    {d : X → ℝ} (h : IsOnSite 𝔄 d) {𝒢 : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))}
    (h𝒢 : ∀ g ∈ 𝒢, ∀ s, Commute g (phase d s)) : IsOnSite (𝔄.commutant 𝒢) d := by
  intro Y A hA t
  rw [LocalNet.mem_commutant_region] at hA ⊢
  refine ⟨h hA.1 t, fun g hg ↦ ?_⟩
  exact (((h𝒢 g hg (-t)).mul_right (hA.2 g hg)).mul_right (h𝒢 g hg t)).eq

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

/-! ### The balls on the chain -/

section Balls

variable {L : ℕ}

/-- The position of a link or a vertex on the chain. -/
def chainPosition : Fin L ⊕ Fin (L + 1) → ℕ := Sum.elim (fun e ↦ e) fun v ↦ v

theorem chainPosition_of_mem_hopSites {e : Fin L} {s : Fin L ⊕ Fin (L + 1)}
    (h : s ∈ hopSites (chain L) e) : (e : ℕ) ≤ chainPosition s ∧ chainPosition s ≤ e + 1 := by
  rcases s with e' | v
  · obtain rfl := inl_mem_hopSites.1 h
    exact ⟨le_rfl, Nat.le_succ _⟩
  · rcases inr_mem_hopSites.1 h with h | h <;> subst h
    · exact ⟨le_rfl, Nat.le_succ _⟩
    · exact ⟨Nat.le_succ _, le_rfl⟩

/-- A site is on at most two hopping terms. -/
theorem card_filter_mem_hopSites_chain_le (s : Fin L ⊕ Fin (L + 1)) :
    (Finset.univ.filter fun e ↦ s ∈ hopSites (chain L) e).card ≤ 2 := by
  calc _ ≤ (Finset.Icc (chainPosition s - 1) (chainPosition s)).card :=
        Finset.card_le_card_of_injOn Fin.val (fun e he ↦ by
          have := chainPosition_of_mem_hopSites (Finset.mem_filter.1 he).2
          exact Finset.mem_Icc.2 (by omega)) Fin.val_injective.injOn
    _ ≤ 2 := by rw [Nat.card_Icc]; omega

/-- **The growth of the balls** on the chain is linear. -/
theorem card_union_ball_chain_le (Y : Finset (Fin L ⊕ Fin (L + 1))) (R : ℕ) :
    ((Y ∪ (ball (hopSites (chain L)) Y R).biUnion (hopSites (chain L))).card : ℝ) ≤
      4 * Y.card * ((R : ℝ) + 1) ^ 1 := by
  classical
  set U := Y ∪ (ball (hopSites (chain L)) Y R).biUnion (hopSites (chain L)) with hU
  have h1 : ∀ s ∈ U, ∃ y ∈ Y, chainPosition s ≤ chainPosition y + R ∧
      chainPosition y ≤ chainPosition s + R := fun s hs ↦ by
    rcases Finset.mem_union.1 hs with h | h
    · exact ⟨s, h, by omega, by omega⟩
    · obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.1 h
      obtain ⟨y, hy, h2⟩ := exists_le_of_mem_ball
        (δ := fun s s' ↦ Nat.dist (chainPosition s) (chainPosition s'))
        (fun _ _ _ ↦ Nat.dist.triangle_inequality _ _ _) (c := 1) (fun k v hv w hw ↦ by
          have := chainPosition_of_mem_hopSites hv
          have := chainPosition_of_mem_hopSites hw
          simp only [Nat.dist]
          omega) hi hsi
      simp only [Nat.dist] at h2
      exact ⟨y, hy, by omega, by omega⟩
  have h2 : U.card ≤ (Y ×ˢ (Finset.range (2 * R + 1) ×ˢ (Finset.univ : Finset Bool))).card := by
    choose! f hf using h1
    refine Finset.card_le_card_of_injOn
      (fun s ↦ (f s, (chainPosition s + R - chainPosition (f s), s.isLeft))) (fun s hs ↦ ?_)
      fun s hs s' hs' h ↦ ?_
    · obtain ⟨h3, h4, h5⟩ := hf s hs
      exact Finset.mem_product.2 ⟨h3, Finset.mem_product.2
        ⟨Finset.mem_range.2 (by simp only; omega), Finset.mem_univ _⟩⟩
    · obtain ⟨h3, h4⟩ := Prod.mk.inj h
      obtain ⟨h4, h5⟩ := Prod.mk.inj h4
      obtain ⟨-, h6, h7⟩ := hf s hs
      obtain ⟨-, h8, h9⟩ := hf s' hs'
      rw [h3] at h4 h6 h7
      have h10 : chainPosition s = chainPosition s' := by omega
      rcases s with e | v <;> rcases s' with e' | v'
      · exact congrArg _ (Fin.ext h10)
      · simp at h5
      · simp at h5
      · exact congrArg _ (Fin.ext h10)
  rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_univ,
    Fintype.card_bool] at h2
  calc (U.card : ℝ) ≤ ((Y.card * ((2 * R + 1) * 2) : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ _ := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) Y.card]

end Balls

/-- The sizes in the bound of the dynamics. -/
private theorem chain_sizes {C₁ θ X X₀ y v s S w B : ℝ} (hC₁ : 0 ≤ C₁) (hθ : 0 ≤ θ) (hX : 0 ≤ X)
    (hX₀ : X₀ ≤ Real.exp 1 * X) (hy : 0 ≤ y) (hv : 0 ≤ v) (hs : 0 ≤ s) (hS : 0 ≤ S)
    (hw : w ≤ θ * X) (hB : 0 ≤ B) :
    (C₁ * θ * X₀ * (4 * y * (v * s + 2) ^ 1 * (1 + 4 * (y * (2 : ℕ)) * S)) + 2 * w) * s * B ≤
      (8 * Real.exp 1 * C₁ * (1 + 8 * S) + 2) * (y + 1) ^ 2 * (θ * s) * (1 + v * s) * X * B := by
  have hvs : 0 ≤ v * s := mul_nonneg hv hs
  have hE := (Real.exp_pos 1).le
  have h1 : C₁ * θ * X₀ ≤ C₁ * θ * (Real.exp 1 * X) :=
    mul_le_mul_of_nonneg_left hX₀ (mul_nonneg hC₁ hθ)
  have h2 : y * (1 + 4 * (y * (2 : ℕ)) * S) ≤ (y + 1) ^ 2 * (1 + 8 * S) := by
    push_cast
    nlinarith [mul_nonneg hy hS]
  have h3 : (v * s + 2) ^ 1 ≤ 2 * (1 + v * s) := by linarith
  have h4 : 0 ≤ y * (1 + 4 * (y * (2 : ℕ)) * S) := by positivity
  have h5 : C₁ * θ * X₀ * (4 * y * (v * s + 2) ^ 1 * (1 + 4 * (y * (2 : ℕ)) * S)) ≤
      8 * Real.exp 1 * C₁ * (1 + 8 * S) * ((y + 1) ^ 2 * (1 + v * s) * (θ * X)) := by
    calc _ = C₁ * θ * X₀ * (4 * (v * s + 2) ^ 1 * (y * (1 + 4 * (y * (2 : ℕ)) * S))) := by ring
      _ ≤ C₁ * θ * (Real.exp 1 * X) *
          (4 * (v * s + 2) ^ 1 * (y * (1 + 4 * (y * (2 : ℕ)) * S))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ C₁ * θ * (Real.exp 1 * X) * (4 * (2 * (1 + v * s)) * ((y + 1) ^ 2 * (1 + 8 * S))) := by
        gcongr
      _ = _ := by ring
  have h6 : 2 * w ≤ 2 * ((y + 1) ^ 2 * (1 + v * s) * (θ * X)) := by
    have h7 : 1 ≤ (y + 1) ^ 2 * (1 + v * s) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h7 (mul_nonneg hθ hX)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add h5 h6) hs) hB).trans
    (le_of_eq (by ring))

/-- The mean of a diagonal observable in the evolved state. -/
theorem tsum_propagator_eq {X : Type*} {V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {e : X → ℝ}
    (hV : IsSelfAdjoint V) {g : X → ℝ} (hg : ∀ x, |g x| ≤ 1) (s : ℝ) (φ : ℓ²(X, ℂ)) :
    ((∑' z, g z * ‖propagator e hV s φ z‖ ^ 2 : ℝ) : ℂ) =
      ⟪φ, heisenberg e hV s (mulOp g 1 hg) φ⟫_ℂ := by
  rw [← IsThermalFamily.inner_mulOp hg, heisenberg_apply_apply, ← propagator_symm,
    ← LinearIsometryEquiv.inner_map_map (propagator e hV s) φ, LinearIsometryEquiv.apply_symm_apply]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}
  {f : (Σ J, d J × d J) → ℕ} {o : Σ J, d J × d J} {C ℓ : ι → ℝ} {A : ι}
  {L x y : ℕ} {a M θ c : ℝ} {t : Fin L → ℂ} {σ : Fin (L + 1) → Bool} {r : Fin (L + 1) ↪ ℕ}
  {u u' : d A → ℂ}

/-! ### The gauge-invariant observables -/

variable (b) in
/-- **The net of the gauge-invariant even operators** on the chain. -/
def gaugeNet (r : Fin (L + 1) ↪ ℕ) : LocalNet ℂ (Fin L ⊕ Fin (L + 1))
    (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)) :=
  (evenNet (E := Fin L) (Σ J, d J × d J) (fockSign (Fin (L + 1)) n) ∅ r).commutant
    (Set.range (gaugeL2 b (FermionFock.basis n) (chain L) fun _ ↦ FermionFock.matter D))

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))

include hU hl hr

/-- The Hamiltonian without the hopping is on-site for the gauge-invariant operators. -/
theorem isOnSite_gaugeNet (hb : IsIrrepBasis R b) :
    IsOnSite (gaugeNet (n := n) b r) (MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
      fun v ν ↦ M * quarkDefect σ v ν) := by
  classical
  refine (isOnSite_latticeEnergy _ ∅ r _ _ _).commutant ?_
  rintro _ ⟨g, rfl⟩ s
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  refine commute_phase_of_apply_ne_zero (fun z w hzw ↦ ?_) s
  have h := sameSector_of_gaugeL2_ne_zero (δ := quarkDefect σ) hl hr hM hb
    (fun v g ν ν' hν ↦ quarkDefect_eq_of_charge σ v g ν ν' hν) g hzw
  simp only [MatterLattice.latticeEnergy, h.link, h.matter]

/-- The local operators of the sector commute with the gauge-invariant operators far away. -/
theorem commute_of_mem_dressingSpace
    {X Z : Finset (Fin L ⊕ Fin (L + 1))} (hXZ : ¬(X ∩ Z).Nonempty)
    {T B : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
    (hT : T ∈ dressingSpace R b C ℓ σ o A x y a M c u u' r X)
    (hB : B ∈ (gaugeNet b r).region Z) : Commute T B := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  rw [gaugeNet, LocalNet.mem_commutant_region] at hB
  have hS : IsClosed {T : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) | T * B = B * T} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  refine sectorSpace_induction hS (fun T hT ↦ ?_) hT
  have h1 : Commute (sectorProjection R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D)
      x y u u') B := commute_sectorProjection hl hr hM fun v g ↦ hB.2 _ ⟨_, rfl⟩
  refine Commute.mul_left ?_ h1
  by_cases hX : X ∈ stringSupports L x y
  · let _ := rankOrder r
    refine (evenNet (E := Fin L) (Σ J, d J × d J) (fockSign (Fin (L + 1)) n) ∅
      r).commute_of_disjoint ?_ ((mem_symmetricSpace hX).1 hT).1 hB.1
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.1 hXZ
  · rw [eq_zero_of_mem_symmetricSpace hX hT]
    exact Commute.zero_left _

/-- **The dynamics in a state that is almost an eigenvector locally**, on the chain. -/
theorem norm_inner_heisenberg_chain_le (hb : IsIrrepBasis R b)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (hθ : 0 ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ)
    (hHs : IsSelfAdjoint (∑ e, stringHop (n := n) b t r e))
    {Φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)} (hΦ : ‖Φ‖ = 1)
    {D' W B : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)} {E₀ γ : ℝ}
    (hD : IsSelfAdjoint D') (hγ : 0 ≤ γ)
    (hE : ∀ z, MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
      (fun v ν ↦ M * quarkDefect σ v ν) z * Φ z + (∑ e, stringHop b t r e) Φ z =
        E₀ * Φ z + (D' + W) Φ z)
    (hcomm : ∀ Z B, (∀ X, ¬(X ∩ Z).Nonempty →
      ∀ T ∈ dressingSpace R b C ℓ σ o A x y a M c u u' r X, Commute T B) →
        ‖D' * B - B * D'‖ ≤ γ * Z.card * ‖B‖)
    {Y : Finset (Fin L ⊕ Fin (L + 1))} (hB : B ∈ (gaugeNet b r).region Y) {s : ℝ} (hs : 0 ≤ s) :
    ‖⟪Φ, heisenberg (MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
        (fun v ν ↦ M * quarkDefect σ v ν)) hHs s B Φ⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤
      (γ * (4 * Y.card * (filterSpeed 2 3 (2 * Fintype.card n * θ) * s + 2) ^ 1 *
        (1 + 4 * (Y.card * (2 : ℕ)) * shellSum 1)) + 2 * ‖W‖) * s * ‖B‖ := by
  classical
  have : Nonempty (Σ J, d J × d J) := ⟨o⟩
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU
  let Ψ : (gaugeNet (n := n) b r).Interaction (hopSites (chain L)) :=
    ⟨stringHop b t r, fun e ↦ by
      rw [gaugeNet, LocalNet.mem_commutant_region]
      refine ⟨stringHop_mem_fermionRegion hU hUl r e, ?_⟩
      rintro _ ⟨g, rfl⟩
      exact (commute_quarkTerm hU hUl hl hr r (.inr e)).1 g⟩
  have hUn : Ψ.IsUniform 2 3 (2 * Fintype.card n * θ) :=
    { isSelfAdjoint_term := fun i ↦ hF.isSelfAdjoint hUl r _
      bound_nonneg := by positivity
      norm_term_le := fun i ↦ hF.norm_fermionCoupling_le' hUl r (fun p ↦ p.elim) ht _
      finite_setOf_mem := fun _ ↦ Set.toFinite _
      ncard_le := fun v ↦ by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf]
        exact card_filter_mem_hopSites_chain_le v
      card_le := fun i ↦ Finset.card_le_three }
  exact norm_inner_localDynamics_sub_le (Ψ := Ψ) (𝒞 := fun X ↦
    dressingSpace R b C ℓ σ o A x y a M c u u' r X) hUn (isOnSite_gaugeNet hU hl hr hb)
    (fun X Z hXZ T hT B hB ↦ commute_of_mem_dressingSpace hU hl hr hXZ hT hB) hγ hcomm hD hB
    (b := 4 * Y.card) (by positivity) (card_union_ball_chain_le Y) hΦ (E := E₀) (W := W) hE hs

/-! ### Observables that vanish in the bare string -/

/-- **The mean of a gauge-invariant function of the sites of one hopping term** that vanishes in the
configurations of the bare string. -/
theorem norm_inner_mulOp_le (hb : IsIrrepBasis R b) (h : IsStringCoupling L x y a M θ c t)
    (e : Fin L) {g : (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n) → ℝ}
    (hg : ∀ z, |g z| ≤ 1) (hgS : ∀ z w, SameSector (quarkDefect σ) z w → g z = g w)
    (hge : ∀ z w : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n,
      (∀ s ∈ hopSites (chain L) e, z s = w s) → g z = g w)
    (hg0 : ∀ z, IsStringReference (quarkDefect σ) o ∅ A x y z → g z = 0)
    {Φ Ω : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
    (hΦ : IsStringState R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) A x y u u' Φ)
    (hΩ : IsStringState R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) A x y u u' Ω)
    (hΩq : ∀ z, Ω z ≠ 0 → IsStringReference (quarkDefect σ) o ∅ A x y z) {K : ℝ} (hK : 0 ≤ K)
    (hclose : ∀ Y ∈ stringSupports L x y, ∀ B ∈ dressingSpace R b C ℓ σ o A x y a M c u u' r Y,
      IsSelfAdjoint B → ∀ β, 0 ≤ β →
      HasColumn (energyLabel (dressingEnergy C ℓ σ o A x y a M c) stringSupport Y) 1 B
        (fun _ ↦ β) →
      ‖⟪Φ, B Φ⟫_ℂ - ⟪Ω, B Ω⟫_ℂ‖ ≤ K * Real.exp (8 * Y.card) * β) :
    ‖⟪Φ, mulOp g 1 hg Φ⟫_ℂ‖ ≤ K * Real.exp 88 := by
  classical
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  set Q := sectorProjection R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) x y u u'
    with hQ
  have hdiag : ∀ ψ z, mulOp g 1 hg ψ z = (g z : ℂ) * ψ z := fun ψ z ↦ mulOp_apply _ _ _ _ _
  have hmem : mulOp g 1 hg ∈ symmetricSpace (dressingEnergy C ℓ σ o A x y a M c) stringSupport
      (vertexParity (E := Fin L) (κ := Σ J, d J × d J) (fockSign (Fin (L + 1)) n) ∅)
      (rankRel (Fin L) r) (stringSupports L x y) (stringSymmetries b L o) (hopSupport L x y e) := by
    refine diagonal_mem_symmetricSpace (hopSupport_mem_stringSupports x y e) hdiag
      (fun z w hzw ↦ ?_) ?_
    · rw [hge z w fun s hs ↦ hzw s (hopSites_subset_hopSupport x y e hs)]
    · rintro _ (⟨k, rfl⟩ | ⟨s, rfl⟩) z w hzw
      · rw [hgS z w (sameSector_of_gaugeL2_ne_zero hl hr hM hb
          (fun v g ν ν' hν ↦ quarkDefect_eq_of_charge σ v g ν ν' hν) k hzw)]
      · by_cases h0 : z = w
        · rw [h0]
        · refine (hzw ?_).elim
          rw [idleOp_apply, ketL2_apply, ite_eq_right h0, mul_zero]
  have hcomm : Commute Q (mulOp g 1 hg) := commute_sectorProjection hl hr hM fun v k ↦
    ((mem_symmetricSpace (hopSupport_mem_stringSupports x y e)).1 hmem).2.2 _ (.inl ⟨_, rfl⟩)
  have hQs : IsSelfAdjoint Q := isSelfAdjoint_starProjection _
  have hB : IsSelfAdjoint (mulOp g 1 hg * Q) := by
    rw [IsSelfAdjoint, star_mul, hQs.star_eq, (isSelfAdjoint_mulOp g 1 hg).star_eq, hcomm.eq]
  have hcol := hasColumn_mul_sector (Q := Q) (Submodule.starProjection_norm_le _)
    (fun s z w ↦ stringEnergy_eq_of_sectorProjection_ne_zero hl hr hM hb
      (fun v g ν ν' hν ↦ quarkDefect_eq_of_charge σ v g ν ν' hν) s)
    (hasColumn_of_diagonal (h₁ := dressingEnergy C ℓ σ o A x y a M c) (I := stringSupport)
      (X := hopSupport L x y e) hdiag (norm_mulOp_le g 1 hg zero_le_one))
  have h1 := hclose _ (hopSupport_mem_stringSupports x y e) _ (mul_mem_sectorSpace hmem) hB 1
    zero_le_one hcol
  have hQΦ : Q Φ = Φ := Submodule.starProjection_eq_self_iff.2 hΦ
  have hQΩ : Q Ω = Ω := Submodule.starProjection_eq_self_iff.2 hΩ
  have h2 : (mulOp g 1 hg * Q) Ω = 0 := by
    change mulOp g 1 hg (Q Ω) = 0
    rw [hQΩ, mulOp_apply_eq_zero_iff]
    exact fun z hz ↦ by_contra fun h0 ↦ hz (hg0 z (hΩq z h0))
  have h3 : (mulOp g 1 hg * Q) Φ = mulOp g 1 hg Φ := congrArg (mulOp g 1 hg) hQΦ
  rw [h2, h3, inner_zero_right, sub_zero, mul_one] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)
  have h4 : ((hopSupport L x y e).card : ℝ) ≤ 11 := by exact_mod_cast card_hopSupport_le x y e
  linarith

omit hU hl hr in
/-- The energy without hopping: the electric energy of the links and the mass of the quarks. -/
abbrev bareEnergy (C : ι → ℝ) (σ : Fin (L + 1) → Bool) (a M : ℝ) :
    (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n) → ℝ :=
  MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a) fun v ν ↦ M * quarkDefect σ v ν

omit hU hl hr in
/-- **A long-lived string of flux** in the representation `A` between static charges at `x` and `y`.
Let `T = 3 a C(A) / 2`. The state `Φ` is normalized,
the idle factors are in their idle states, `Φ` is in the domain of the energy, and for all times
`s ≥ 0`

* the mean of a gauge-invariant even operator `B` on a set `Y` of links and vertices changes by at
  most `K (|Y| + 1)² θ s (1 + θ s) e^{-M/T} ‖B‖`;
* the mean number of quarks at every vertex is at most `K (θ / (a c) + θ s (1 + θ s) e^{-M/T})`;
* so is the probability that a link is not in the representation of the bare string, which is `A`
  between the charges and the trivial one outside. -/
structure IsLongLivedString (b : Module.Basis (Σ J, d J × d J) ℂ (Space D)) (C : ι → ℝ)
    (σ : Fin (L + 1) → Bool) (o : Σ J, d J × d J) (A : ι) (x y : ℕ) (a M θ c K : ℝ)
    (t : Fin L → ℂ) (r : Fin (L + 1) ↪ ℕ)
    (hHs : IsSelfAdjoint (∑ e, stringHop (n := n) b t r e))
    (Φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)) : Prop where
  norm_eq_one : ‖Φ‖ = 1
  mem_idleSpace : Φ ∈ idleSpace b L o
  domain : ∃ φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n),
    ∀ z, φ z = bareEnergy C σ a M z * Φ z
  dynamics : ∀ Y, ∀ B ∈ (gaugeNet b r).region Y, ∀ s : ℝ, 0 ≤ s →
    ‖⟪Φ, heisenberg (bareEnergy C σ a M) hHs s B Φ⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤
      K * (Y.card + 1) ^ 2 * (θ * s) * (1 + θ * s) *
        Real.exp (-(2 * M / (3 * (a * C A)))) * ‖B‖
  quarks : ∀ s : ℝ, 0 ≤ s → ∀ v, ∑' z, quarkDefect σ v (z (.inr v)).2 *
    ‖propagator (bareEnergy C σ a M) hHs s Φ z‖ ^ 2 ≤
      K * (θ / (a * c) + θ * s * (1 + θ * s) *
        Real.exp (-(2 * M / (3 * (a * C A)))))
  flux : ∀ s : ℝ, 0 ≤ s → ∀ e : Fin L,
    ∑' z, {z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n |
      (z (.inl e)).1.1 ≠ refLabel A o.1 x y e}.indicator 1 z *
        ‖propagator (bareEnergy C σ a M) hHs s Φ z‖ ^ 2 ≤
      K * (θ / (a * c) + θ * s * (1 + θ * s) *
        Real.exp (-(2 * M / (3 * (a * C A)))))

/-- The lifetime of the string, in the units in which the bound of the hopping is one. -/
private theorem exists_isLongLivedString_one [Nonempty n] (hb : IsIrrepBasis R b)
    (hO : IsTrivialIrrep R o.1)
    (hdet : ∀ g, (D g).det = 1) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hℓ : IsIrrepLabel b C ℓ o.1 c (2 * Fintype.card n ^ 2)) (hAO : A ≠ o.1) :
    ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 ≤ K ∧ ∀ {L x y : ℕ} {a M : ℝ} {t : Fin L → ℂ},
      IsStringCoupling L x y a M 1 c t → 1 ≤ x₀ * (a * c) → ∀ (σ : Fin (L + 1) → Bool)
      (r : Fin (L + 1) ↪ ℕ) (α γ : d A) (hHs : IsSelfAdjoint (∑ e, stringHop (n := n) b t r e)),
      ∃ Φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n),
        IsStringState R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) A x y
          (Pi.single α 1) (Pi.single γ 1) Φ ∧
        IsLongLivedString b C σ o A x y a M 1 c K t r hHs Φ := by
  classical
  obtain ⟨x₀, C₁, hx₀, hC₁, H⟩ := exists_dressed_string hU hl hr hb hO hdet hUl hℓ hAO
  have hS := shellSum_nonneg 1
  set v := filterSpeed 2 3 (2 * Fintype.card n * 1) with hv
  have hv0 : 0 ≤ v := (filterSpeed_pos (by positivity) _ _).le
  set K₀ : ℝ := (8 * Real.exp 1 * C₁ * (1 + 8 * shellSum 1) + 2) * (1 + v) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  set K₂ : ℝ := C₁ * Real.exp 88 + 16 * K₀ with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨x₀, Fintype.card n * K₂, hx₀, by positivity, ?_⟩
  intro L x y a M t h hθ σ r α γ hHs
  obtain ⟨θ, hθe⟩ : ∃ θ : ℝ, θ = 1 := ⟨1, rfl⟩
  rw [← hθe] at h hθ ⊢
  have hθ0 : 0 < θ := by rw [hθe]; exact one_pos
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  have ha := h.coupling_pos
  have hc := h.gap_pos
  have hu : (Pi.single α 1 : d A → ℂ) ≠ 0 := by simp
  have hu' : (Pi.single γ 1 : d A → ℂ) ≠ 0 := by simp
  obtain ⟨Ω, hΩ, hΩs, hΩq⟩ := exists_unit_stringState (μ₀ := (∅ : Finset n)) hl hr hM hb hO
    (fun v g ↦ charge_quarkVacuum hdet σ v g) h.lt h.le (δ := quarkDefect σ)
    (fun v ↦ quarkDefect_quarkVacuum v)
    (isStringReference_stringConfig (a := α) (c := γ) (fun v ↦ quarkDefect_quarkVacuum v)
      fun _ ↦ α) α γ
  set X := Real.exp (-(2 * M / (3 * (a * C A)))) with hX
  have hX0 : 0 < X := Real.exp_pos _
  obtain ⟨Φ, D', W, E₀, hΦ, hΦs, hΦi, hD, hW, hE, hcomm, hclose⟩ :=
    H h hθ σ r hu hu' hΩ hΩs hΩq (θ * X) (by positivity)
  have hX₀ : Real.exp (-(stringSize a M (C A) : ℝ)) ≤ Real.exp 1 * X := by
    rw [hX, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := (Nat.lt_floor_add_one (2 * M / (3 * (a * C A)))).le
    rw [stringSize]
    linarith
  have hdyn : ∀ Y, ∀ B ∈ (gaugeNet b r).region Y, ∀ s : ℝ, 0 ≤ s →
      ‖⟪Φ, heisenberg (MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
          (fun v ν ↦ M * quarkDefect σ v ν)) hHs s B Φ⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤
        K₀ * (Y.card + 1) ^ 2 * (θ * s) * (1 + θ * s) * X * ‖B‖ := fun Y B hB s hs ↦
    (norm_inner_heisenberg_chain_le hU hl hr hb hUl hθ0.le h.hop hHs hΦ hD (by positivity) hE
      hcomm hB hs).trans (by
        rw [hθe, ← hv]
        rw [hθe] at hW
        refine (chain_sizes hC₁ zero_le_one hX0.le hX₀ (Nat.cast_nonneg _) hv0 hs hS hW
          (norm_nonneg _)).trans ?_
        have h1 : 1 + v * s ≤ (1 + v) * (1 + 1 * s) := by linarith
        have h2 : 0 ≤ 8 * Real.exp 1 * C₁ * (1 + 8 * shellSum 1) + 2 := by positivity
        calc _ ≤ (8 * Real.exp 1 * C₁ * (1 + 8 * shellSum 1) + 2) * (Y.card + 1) ^ 2 * (1 * s) *
              ((1 + v) * (1 + 1 * s)) * X * ‖B‖ := by gcongr
          _ = _ := by rw [hK₀]; ring)
  have hK₀K : K₀ ≤ Fintype.card n * K₂ := by
    have h1 : K₀ ≤ K₂ := by
      have : 0 ≤ C₁ * Real.exp 88 := by positivity
      linarith
    exact h1.trans (le_mul_of_one_le_left hK₂0 hN1)
  -- the observables
  have hobs : ∀ (e : Fin L) {g : (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n) → ℝ},
      (∀ z, |g z| ≤ 1) → (∀ z w, SameSector (quarkDefect σ) z w → g z = g w) →
      (∀ z w : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n,
        (∀ s ∈ hopSites (chain L) e, z s = w s) → g z = g w) →
      (∀ z, IsStringReference (quarkDefect σ) o ∅ A x y z → g z = 0) → ∀ s : ℝ, 0 ≤ s →
      ∑' z, g z * ‖propagator (MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
        (fun v ν ↦ M * quarkDefect σ v ν)) hHs s Φ z‖ ^ 2 ≤
          K₂ * (θ / (a * c) + θ * s * (1 + θ * s) * X) := by
    intro e g hg hgS hge hg0 s hs
    have h1 := norm_inner_mulOp_le (r := r) hU hl hr hb h e hg hgS hge hg0 hΦs hΩs hΩq
      (K := C₁ * (θ / (a * c))) (by positivity) hclose
    have hmem : mulOp g 1 hg ∈ (gaugeNet b r).region (hopSites (chain L) e) := by
      rw [gaugeNet, LocalNet.mem_commutant_region]
      let _ := rankOrder r
      refine ⟨mulOp_mem_fermionRegion _ hge, ?_⟩
      rintro _ ⟨k, rfl⟩
      refine (ext_ketL2_apply fun z w ↦ ?_ : Commute _ _)
      change gaugeL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) k
        (mulOp g 1 hg (ketL2 w)) z = mulOp g 1 hg (gaugeL2 b (FermionFock.basis n) (chain L)
          (fun _ ↦ FermionFock.matter D) k (ketL2 w)) z
      have h2 : mulOp g 1 hg (ketL2 w) = (g w : ℂ) • ketL2 w := lp.ext (funext fun z' ↦ by
        rw [mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
        by_cases h0 : z' = w
        · rw [h0]
        · rw [ite_eq_right h0, mul_zero, mul_zero])
      rw [h2, map_smul, mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases h0 : gaugeL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) k
          (ketL2 w) z = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [hgS z w (sameSector_of_gaugeL2_ne_zero hl hr hM hb
          (fun v g ν ν' hν ↦ quarkDefect_eq_of_charge σ v g ν ν' hν) k h0)]
    have h2 := hdyn _ _ hmem s hs
    have h3 := norm_mulOp_le g 1 hg zero_le_one
    have h4 : ((hopSites (chain L) e).card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
    have hvs : 0 ≤ θ * s := mul_nonneg hθ0.le hs
    have h5 : K₀ * ((hopSites (chain L) e).card + 1) ^ 2 * (θ * s) * (1 + θ * s) * X *
        ‖mulOp g 1 hg‖ ≤ K₀ * (3 + 1) ^ 2 * (θ * s) * (1 + θ * s) * X * 1 := by gcongr
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, tsum_propagator_eq hHs hg]
    refine ((norm_le_norm_sub_add _ _).trans (add_le_add (h2.trans h5) h1)).trans ?_
    have h6 : 0 ≤ θ / (a * c) := by positivity
    have h7 : 0 ≤ θ * s * (1 + θ * s) * X := by positivity
    have h8 : 0 ≤ C₁ * Real.exp 88 := by positivity
    rw [hK₂]
    nlinarith [mul_nonneg hK₀0 h6, mul_nonneg h8 h7]
  refine ⟨Φ, hΦs, hΦ, hΦi, ⟨(E₀ : ℂ) • Φ + (D' + W) Φ - (∑ e, stringHop b t r e) Φ, fun z ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ← hE z, add_sub_cancel_right]⟩,
    fun Y B hB s hs ↦ (hdyn Y B hB s hs).trans ?_, fun s hs w ↦ ?_, fun s hs e ↦ ?_⟩
  · have hvs : 0 ≤ θ * s := mul_nonneg hθ0.le hs
    gcongr
  · -- the quarks
    have hL : 0 < L := by have := h.lt; have := h.le; omega
    obtain ⟨e, he⟩ : ∃ e : Fin L, (.inr w : Fin L ⊕ Fin (L + 1)) ∈ hopSites (chain L) e := by
      by_cases hw : (w : ℕ) < L
      · exact ⟨⟨w, hw⟩, inr_mem_hopSites.2 (.inl rfl)⟩
      · refine ⟨⟨w - 1, by omega⟩, inr_mem_hopSites.2 (.inr (Fin.ext ?_))⟩
        change (w : ℕ) = (Fin.succ _ : Fin (L + 1)).val
        rw [Fin.val_succ]
        simp only
        omega
    have hN0 : (0 : ℝ) < Fintype.card n := by linarith
    have h1 := hobs e (g := fun z ↦ (Fintype.card n : ℝ)⁻¹ * quarkDefect σ w (z (.inr w)).2)
      (fun z ↦ ?_) (fun z z' hz ↦ by simp only [hz.matter w]) (fun z z' hz ↦ by rw [hz _ he])
      (fun z hz ↦ by rw [hz.matter w, mul_zero]) s hs
    · simp only [mul_assoc _ (quarkDefect _ _ _)] at h1
      rw [tsum_mul_left, inv_mul_le_iff₀ hN0, ← mul_assoc] at h1
      exact h1
    · have h2 : quarkDefect σ w (z (.inr w)).2 ≤ Fintype.card n := by
        have h3 : ((z (.inr w)).2.card : ℝ) ≤ Fintype.card n := by
          exact_mod_cast Finset.card_le_univ _
        rw [quarkDefect]
        split_ifs
        · linarith [Nat.cast_nonneg (α := ℝ) (z (.inr w)).2.card]
        · exact h3
      rw [abs_of_nonneg (mul_nonneg (by positivity) (quarkDefect_nonneg _ _)),
        inv_mul_le_iff₀ hN0, mul_one]
      exact h2
  · -- the representations
    refine (hobs e (fun z ↦ ?_) (fun z z' hz ↦ ?_) (fun z z' hz ↦ ?_) (fun z hz ↦ ?_) s hs).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK₂0 hN1) ?_)
    · by_cases h0 : z ∈ {z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n |
          (z (.inl e)).1.1 ≠ refLabel A o.1 x y e}
      · rw [Set.indicator_of_mem h0]; simp
      · rw [Set.indicator_of_notMem h0]; simp
    · simp only [Set.indicator, Set.mem_ofPred_eq, hz.link e, Pi.one_apply]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hz _ (inl_mem_hopSites.2 rfl), Pi.one_apply]
    · exact Set.indicator_of_notMem (s := {z :
        Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n | (z (.inl e)).1.1 ≠
          refLabel A o.1 x y e})
        (fun h0 ↦ h0 (hz.link e)) _
    · have hvs : 0 ≤ θ * s := mul_nonneg hθ0.le hs
      positivity

omit hl hr in
/-- The hopping term is linear in the amplitude. -/
theorem stringHop_const_mul (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (z : ℝ) (e : Fin L) :
    stringHop (n := n) b (fun e ↦ (z : ℂ) * t e) r e = (z : ℂ) • stringHop b t r e := by
  have h := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).isL2Bounded_smul_add
    (Λ := chain L) (plaq := fun p : Empty ↦ p.elim) hUl r (t e) (.inr e)
  rw [stringHop, stringHop, quarkTerm, quarkTerm, fermionCoupling, fermionCoupling,
    LocalCutoff.hermitianTerm, LocalCutoff.hermitianTerm, Sum.elim_inr, Sum.elim_inr,
    ← extendL2_smul h, smul_add, smul_smul, smul_smul, star_mul', Complex.star_def,
    Complex.conj_ofReal]

/-- **The lifetime of the string**, for a compact gauge group with matrices of determinant one and
static charges in any irreducible representation `A` that is not trivial. -/
theorem exists_isLongLivedString [Nonempty n] (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hdet : ∀ g, (D g).det = 1) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hℓ : IsIrrepLabel b C ℓ o.1 c (2 * Fintype.card n ^ 2)) (hAO : A ≠ o.1) :
    ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 ≤ K ∧ ∀ {L x y : ℕ} {a M θ : ℝ} {t : Fin L → ℂ},
      IsStringCoupling L x y a M θ c t → 0 < θ → θ ≤ x₀ * (a * c) → ∀ (σ : Fin (L + 1) → Bool)
      (r : Fin (L + 1) ↪ ℕ) (α γ : d A) (hHs : IsSelfAdjoint (∑ e, stringHop (n := n) b t r e)),
      ∃ Φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n),
        IsStringState R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) A x y
          (Pi.single α 1) (Pi.single γ 1) Φ ∧
        IsLongLivedString b C σ o A x y a M θ c K t r hHs Φ := by
  classical
  obtain ⟨x₀, K, hx₀, hK, H⟩ := exists_isLongLivedString_one hU hl hr hb hO hdet hUl hℓ hAO
  refine ⟨x₀, K, hx₀, hK, ?_⟩
  intro L x y a M θ t h hθ0 hθ σ r α γ hHs
  have hθn := hθ0.ne'
  -- the parameters in units of `θ`
  have h1 : IsStringCoupling L x y (a / θ) (M / θ) 1 c fun e ↦ ((θ⁻¹ : ℝ) : ℂ) * t e :=
    { lt := h.lt
      le := h.le
      coupling_pos := div_pos h.coupling_pos hθ0
      gap_pos := h.gap_pos
      le_mass := by
        rw [show a / θ * c / 4 = a * c / 4 / θ by ring]
        exact div_le_div_of_nonneg_right h.le_mass hθ0.le
      hop := fun e ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hθ0,
          mul_one]
        exact h.hop e }
  have h2 : 1 ≤ x₀ * (a / θ * c) := by
    rw [show x₀ * (a / θ * c) = x₀ * (a * c) / θ by ring, le_div_iff₀ hθ0, one_mul]
    exact hθ
  have hsum : ∑ e, stringHop (n := n) b t r e =
      (θ : ℂ) • ∑ e, stringHop b (fun e ↦ ((θ⁻¹ : ℝ) : ℂ) * t e) r e := by
    simp only [stringHop_const_mul hU hUl]
    rw [← Finset.smul_sum, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hθn, Complex.ofReal_one,
      one_smul]
  have hHs' : IsSelfAdjoint (∑ e, stringHop (n := n) b (fun e ↦ ((θ⁻¹ : ℝ) : ℂ) * t e) r e) :=
    isSelfAdjoint_sum _ fun e _ ↦
      (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).isSelfAdjoint hUl r _
  have hd : ∀ z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n, bareEnergy (n := n) C σ a M z =
      θ * bareEnergy C σ (a / θ) (M / θ) z := fun z ↦ by
    simp only [MatterLattice.latticeEnergy, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by field_simp)
      (Finset.sum_congr rfl fun _ _ ↦ by field_simp)
  obtain ⟨Φ, hΦ, H1⟩ := H h1 h2 σ r α γ hHs'
  have hX : 2 * (M / θ) / (3 * (a / θ * C A)) = 2 * M / (3 * (a * C A)) := by
    rw [show 3 * (a / θ * C A) = 3 * (a * C A) / θ by ring, ← mul_div_assoc,
      div_div_div_cancel_right₀ hθn]
  have hac : 1 / (a / θ * c) = θ / (a * c) := by
    rw [show a / θ * c = a * c / θ by ring, one_div_div]
  refine ⟨Φ, hΦ, H1.norm_eq_one, H1.mem_idleSpace, ?_, fun Y B hB s hs ↦ ?_, fun s hs v ↦ ?_,
    fun s hs e ↦ ?_⟩
  · obtain ⟨φ, hφ⟩ := H1.domain
    refine ⟨(θ : ℂ) • φ, fun z ↦ ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hφ, hd]
    push_cast
    ring
  · have h3 := H1.dynamics Y B hB (θ * s) (by positivity)
    rw [hX, one_mul] at h3
    rwa [heisenberg_smul hd hsum hHs' hHs]
  · have h3 := H1.quarks (θ * s) (by positivity) v
    rw [hX, hac, one_mul] at h3
    simpa only [propagator_smul hd hsum hHs' hHs] using h3
  · have h3 := H1.flux (θ * s) (by positivity) e
    rw [hX, hac, one_mul] at h3
    simpa only [propagator_smul hd hsum hHs' hHs] using h3

end MatterSites

open MatterSites MeasureTheory RepFunctions GaugeSystem

/-- **The string of `SU(N)` lives for an exponentially long time.** Let `N ≥ 2`, and let `R` be a
complete family of irreducible unitary representations of `SU(N)`. There are the representation
basis `b` of the states of a link, which diagonalizes the electric energy, a label `A` of the
fundamental representation, and constants `x₀ > 0` and `K ≥ 0`, with the following property.

Consider the open chain with `L` links and one species of staggered fermions, with the Hamiltonian

`H = a ∑_e E_e² + M ∑_v n_v + ∑_e (t_e ψ†_e U_e ψ_{e+1} + h.c.)`,   `|t_e| ≤ θ`,

where `n_v` is the number of quarks at `v`, and with static charges at `x < y ≤ L` in the
fundamental representation and its conjugate. Let `0 < θ ≤ x₀ a C_F` and `M ≥ a C_F / 4`. Then there
is a unit vector `Φ` in the sector of the static charges such that for all times `s ≥ 0`

* the mean number of quarks at every vertex, and the probability that a link has another
  representation than in the bare string (`A` between the charges, trivial outside), are at most
  `K (θ / (a C_F) + θ s (1 + θ s) e^{-2 M / (3 a C_F)})`;
* the mean of a gauge-invariant even operator `B` on a set `Y` of links and vertices changes by at
  most `K (|Y| + 1)² θ s (1 + θ s) e^{-2 M / (3 a C_F)} ‖B‖`.

So the string does not break before a time that is exponentially long in `M / (a C_F)`.
The constants do not depend on the length `y - x` of the string or on `L`, and there is no cutoff of
the electric field. In particular the length may be much larger than `2 M / (a C_F)`, where two
quarks that screen the charges cost less energy than the string, without the hopping. The comparison
of the energies with the hopping is not part of the theorem.

The initial state is `Φ`, which is close to the bare string for local observables and an eigenvector
of `H` up to local terms that are exponentially small
(`LGT.YangMills.MatterSites.exists_dressed_string`).
**A quench from the bare string is not covered.** The theorem is a lower bound of the lifetime; it
does not say that the string breaks later. The observables are gauge invariant, the mean of the
electric energy itself, which is not bounded, is not treated, and the constants are not computed. -/
theorem exists_isLongLivedString_specialUnitary {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (A : ι), IsIrrepBasis R b ∧
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
        (fun k ↦ C k.1) o (fundamentalCasimir (Fin N)) ∧
      Nonempty ((mulVecRepresentation (specialUnitaryHom (Fin N))).Equiv
        (mulVecRepresentation (R.rep A))) ∧ C A = fundamentalCasimir (Fin N) ∧
      ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 ≤ K ∧ ∀ {L x y : ℕ} {a M θ : ℝ} {t : Fin L → ℂ},
        IsStringCoupling L x y a M θ (fundamentalCasimir (Fin N)) t → 0 < θ →
        θ ≤ x₀ * (a * fundamentalCasimir (Fin N)) → ∀ (σ : Fin (L + 1) → Bool)
        (r : Fin (L + 1) ↪ ℕ) (α γ : d A)
        (hHs : IsSelfAdjoint (∑ e, stringHop (n := Fin N) b t r e)),
        ∃ Φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset (Fin N)),
          IsStringState R b (FermionFock.basis (Fin N))
            (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) A x y
            (Pi.single α 1) (Pi.single γ 1) Φ ∧
          IsLongLivedString b C σ o A x y a M θ (fundamentalCasimir (Fin N)) K t r hHs Φ := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  classical
  have hgap := hasLinkGap_specialUnitary hT
  have hC := hT.sum_mul_self_eq_fundamentalCasimir
  obtain ⟨b, C, ℓ, o, hb, hlb, hℓ⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT hgap
  obtain ⟨A, hA, hCA⟩ := exists_fundamental_irrep R hb hT hlb.casimir_eq
  have hAO : A ≠ o.1 := fun h ↦ by
    have h1 := hℓ.energy_vacuum
    rw [← h, hCA] at h1
    exact hgap.pos.ne' h1
  exact ⟨b, C, o, A, hb, hlb, hA, hCA, exists_isLongLivedString specialUnitaryHom_mem_unitaryGroup
    (fun g ↦ (hlb.isAdjoint_translations g).1) (fun g ↦ (hlb.isAdjoint_translations g).2) hb
    (isTrivialIrrep_of_eq_algebraMap hb hlb.vacuum) (fun g ↦ g.2.2)
    (isUnitaryLink_linkU continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup μ hT
      hlb.haarInner_eq hgap.pos hlb.casimir_eq
      fun i j ↦ ⟨coeff_mem_casimirCutoff hC i j, coeffInv_mem_casimirCutoff hC i j⟩) hℓ hAO⟩

end YangMills

end LGT

end
