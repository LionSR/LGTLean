/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpenSquareCount
import LGTLean.Models.FluxMatter.HypercubicOpen
import LGTLean.Models.FluxMatter.RegisterGap
import LGTLean.Reduction.RegisterBoxMatrix
import LGTLean.States.ThermalState.BoundedDegree

/-!
# Thermal states of `U(1)` gauge theory with fermions are gauge-invariant tensor networks

Let `H` be the Hamiltonian of `U(1)` gauge theory with fermions at the vertices of a finite lattice,
with the fluxes of the links in a finite set `R` that contains zero and one, and let `P` be the
projection to the states that obey Gauss' law `n_v = (div l)_v + s_v` with static charges `s_v`. The
thermal state is `P e^{-βH} / Tr (P e^{-βH})` (`LGT.FluxMatter.thermalState`).

**Theorem** (`LGT.FluxMatter.exists_isMatterNetworkOperator_hypercubicOpen`). For every coupling and
all bounds of the masses and the hopping amplitudes there is a constant `C` such that on every
lattice `{0, …, L - 1}^d`, for every `β ≥ 0` and `0 < ε ≤ 1`, a density matrix that is supported on
the states that obey Gauss' law is within `ε` of the thermal state in trace norm and is, up to
signs, a tensor network on the lattice of bond dimension at most
`(C (1 + β) L^d / ε) ^ (C (1 + β))`. **At a fixed temperature this is a power of `L^d / ε`.** No gap
is assumed.

The version for an arbitrary lattice is `LGT.FluxMatter.exists_isMatterNetworkOperator_fluxSign`.

**What is not claimed.** The matrix elements of the network are those of the density matrix
multiplied by the signs `LGT.FluxMatter.fluxSign` that eliminate the fermions; these signs are not
local, and a fermionic tensor network is not constructed. The fluxes are bounded, and `C` depends on
`R`. Without a bound of the fluxes and for every compact group see
`LGTLean/Examples/FermionThermalNetwork.lean` and `LGTLean/Examples/GraphFermionNetwork.lean`, where
the logarithm of the bond dimension is of the order `log²` in the volume. The bound grows with `β`,
and nothing is said about ground states.

The proof combines the cluster expansion of `e^{-βH}` and its tensor network, as in
arXiv:cond-mat/0508554 and arXiv:1406.2973 for spin systems, with Gauss' law as a network; see
`LGTLean/States/ThermalState/BoundedDegree.lean`. The statements are the library's own.
-/

open Finset Matrix ManyBody TNLean.Network
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

namespace LGT

/-! ### Distances on the graph of the links -/

section Distance

variable {V E : Type*} {Λ : Lattice V E}

theorem edist_src_dst_le (e : E) : (linkGraph Λ.src Λ.dst).edist (Λ.src e) (Λ.dst e) ≤ 1 := by
  by_cases h : Λ.src e = Λ.dst e
  · rw [h, SimpleGraph.edist_self]
    exact zero_le
  · exact (SimpleGraph.edist_eq_one_iff_adj.2
      (linkGraph_adj.2 ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩)).le

/-- The ends of the links of a path have a distance from its first vertex of at most its length. -/
theorem edist_le_length_of_mem_links [DecidableEq E] : ∀ {x y : V} (p : Λ.Path x y) {e : E},
    e ∈ p.links → (linkGraph Λ.src Λ.dst).edist x (Λ.src e) ≤ p.length ∧
      (linkGraph Λ.src Λ.dst).edist x (Λ.dst e) ≤ p.length
  | _, _, .nil _, e, he => by simp [Lattice.Path.links] at he
  | _, _, .forward e' p, e, he => by
    have h1 : (linkGraph Λ.src Λ.dst).edist (Λ.src e') (Λ.dst e') ≤ 1 := edist_src_dst_le e'
    rw [Lattice.Path.links, mem_insert] at he
    rw [Lattice.Path.length, Nat.cast_add, Nat.cast_one, add_comm]
    rcases he with rfl | he
    · rw [SimpleGraph.edist_self]
      exact ⟨zero_le, h1.trans le_self_add⟩
    · obtain ⟨h2, h3⟩ := edist_le_length_of_mem_links p he
      exact ⟨SimpleGraph.edist_triangle.trans (add_le_add h1 h2),
        SimpleGraph.edist_triangle.trans (add_le_add h1 h3)⟩
  | _, _, .backward e' p, e, he => by
    have h1 : (linkGraph Λ.src Λ.dst).edist (Λ.dst e') (Λ.src e') ≤ 1 := by
      rw [SimpleGraph.edist_comm]
      exact edist_src_dst_le e'
    rw [Lattice.Path.links, mem_insert] at he
    rw [Lattice.Path.length, Nat.cast_add, Nat.cast_one, add_comm]
    rcases he with rfl | he
    · rw [SimpleGraph.edist_self]
      exact ⟨h1.trans le_self_add, zero_le⟩
    · obtain ⟨h2, h3⟩ := edist_le_length_of_mem_links p he
      exact ⟨SimpleGraph.edist_triangle.trans (add_le_add h1 h2),
        SimpleGraph.edist_triangle.trans (add_le_add h1 h3)⟩

/-- A link that has an end in common with a link near `x` starts near `x`. -/
theorem edist_src_le_of_touch {x : V} {e f : E} {n : ℕ}
    (h : (linkGraph Λ.src Λ.dst).edist x (Λ.src e) ≤ n)
    (h' : (linkGraph Λ.src Λ.dst).edist x (Λ.dst e) ≤ n) (hf : Λ.Touch e f) :
    (linkGraph Λ.src Λ.dst).edist x (Λ.src f) ≤ (n + 1 : ℕ) := by
  have h1 : (linkGraph Λ.src Λ.dst).edist (Λ.dst f) (Λ.src f) ≤ 1 := by
    rw [SimpleGraph.edist_comm]
    exact edist_src_dst_le f
  rw [Nat.cast_add, Nat.cast_one]
  rcases hf with hf | hf | hf | hf
  · exact (hf ▸ h).trans le_self_add
  · exact SimpleGraph.edist_triangle.trans (add_le_add (hf ▸ h) h1)
  · exact (hf ▸ h').trans le_self_add
  · exact SimpleGraph.edist_triangle.trans (add_le_add (hf ▸ h') h1)

end Distance

namespace FluxMatter

open FluxTail

universe u

variable {V E : Type*} [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {m : V → ℝ}
  {t : E → ℂ} {s : V → Bool} {R : Finset ℤ}

/-! ### The thermal state -/

open Classical in
/-- **The projection to the states of the truncated theory that obey Gauss' law**
`n_v = (div l)_v + s_v`. -/
def gaussProjection (Λ : Lattice V E) (s : V → Bool) (R : Finset ℤ) :
    Matrix ((V → Bool) × (E → R)) ((V → Bool) × (E → R)) ℂ :=
  diagonal fun c ↦ if c ∈ truncatedSector Λ s R then 1 else 0

/-- **The thermal state of the gauge theory** at the inverse temperature `β`: the operator
`P e^{-βH} / Tr (P e^{-βH})`, with the truncated Hamiltonian `H` and the projection `P` to the
states that obey Gauss' law. -/
def thermalState (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ) (m : V → ℝ) (t : E → ℂ)
    (s : V → Bool) (R : Finset ℤ) (β : ℝ) :
    Matrix ((V → Bool) × (E → R)) ((V → Bool) × (E → R)) ℂ :=
  projectedGibbsState (gaussProjection Λ s R) (truncatedHamiltonian Λ plaq g m t R) β

/-- **An operator on the matter at the vertices and on the links that is given by a tensor network**
on the lattice, with bond dimension at most `D`: the matter sits at its vertex and a link at the
vertex where it starts, and the bonds of the network are the links. -/
def IsMatterNetworkOperator {M B : Type u} (Λ : Lattice V E) (D : ℝ)
    (ρ : Matrix ((V → M) × (E → B)) ((V → M) × (E → B)) ℂ) : Prop :=
  IsNetworkOperator (X := Sum.elim (fun _ : V ↦ M) fun _ : E ↦ B) Λ.src Λ.dst (Sum.elim id Λ.src) D
    (ρ.submatrix (Equiv.sumPiEquivProdPi _) (Equiv.sumPiEquivProdPi _))

/-! ### Gauss' law as a network -/

/-- **The projection to the variables that obey Gauss' law is a network**, with the values of the
flux as the labels of the links. -/
theorem isNetworkOperator_isExcitation (s : V → Bool) (R : Finset ℤ)
    [DecidablePred fun l : V ⊕ E → R ↦ IsExcitation Λ s 0 (lift l)] :
    IsNetworkOperator (X := fun _ : V ⊕ E ↦ R) Λ.src Λ.dst (Sum.elim id Λ.src) (Fintype.card R)
      (diagonal fun l ↦ if IsExcitation Λ s 0 (lift l) then (1 : ℂ) else 0) := by
  classical
  refine isNetworkOperator_diagonal_of_forall (F := R) (fun e y ↦ y ⟨.inr e, rfl⟩) (fun v y w ↦
    ((y ⟨.inl v, rfl⟩ : ℤ) = 0 ∨ (y ⟨.inl v, rfl⟩ : ℤ) = 1) ∧
      (if s v then -(y ⟨.inl v, rfl⟩ : ℤ) else y ⟨.inl v, rfl⟩) =
        (∑ e, if h : Λ.src e = v then (y ⟨.inr e, h⟩ : ℤ) else 0) -
          ∑ e, if h : Λ.dst e = v then (w ⟨e, h⟩ : ℤ) else 0) _ fun l ↦ ?_
  rw [isExcitation_iff_forall]
  refine forall_congr' fun v ↦ and_congr Iff.rfl ?_
  rw [add_zero, Lattice.divergence]
  refine iff_of_eq (congrArg₂ _ rfl (congrArg₂ _ (sum_congr rfl fun e _ ↦ ?_)
    (sum_congr rfl fun e _ ↦ ?_)))
  · split_ifs <;> rfl
  · split_ifs <;> rfl

omit [Fintype P] in
/-- The terms of the Hamiltonian conserve Gauss' law. -/
theorem commute_isExcitation_shiftInteraction (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    {σ : P ⊕ E → (E → ℤ) → ℂ} {N : P ⊕ E → Finset E} [Fact ((0 : ℤ) ∈ R)]
    [DecidablePred fun l : V ⊕ E → R ↦ IsExcitation Λ s 0 (lift l)]
    (ha : ∀ k x y, (∀ i ∈ excitationSupport Λ plaq N k, x i = y i) →
      excitationCoeff Λ g t s σ k x = excitationCoeff Λ g t s σ k y)
    (hw : ∀ k i, excitationShift Λ plaq s k i ≠ 0 → i ∈ excitationSupport Λ plaq N k) (k) :
    Commute (diagonal fun l : V ⊕ E → R ↦ if IsExcitation Λ s 0 (lift l) then (1 : ℂ) else 0)
      ((shiftInteraction R (excitationEnergy s g m) ha hw).term k) := by
  refine commute_diagonal_of_forall fun l l' h ↦ ?_
  rcases k with i | k
  · have h1 : l = l' := by
      by_contra h2
      exact h (diagonal_apply_ne _ h2)
    rw [h1]
  · have h1 : hopMatrix (R := R) (excitationCoeff Λ g t s σ k) (excitationShift Λ plaq s k) l l' ≠
        0 := h
    rw [hopMatrix_apply] at h1
    rw [isExcitation_iff_violation, isExcitation_iff_violation]
    by_cases h2 : lift l' = lift l + excitationShift Λ plaq s k ∧
        excitationCoeff Λ g t s σ k (lift l) ≠ 0
    · rw [h2.1, violation_add_excitationShift hΛ s k _ h2.2]
    · have h3 : (if lift l' = lift l + excitationShift Λ plaq s k then
          excitationCoeff Λ g t s σ k (lift l) else 0) = 0 := by
        by_contra h4
        obtain ⟨h5, h6⟩ := ite_ne_right_iff.1 h4
        exact h2 ⟨h5, h6⟩
      rw [h3, zero_add] at h1
      obtain ⟨h5, h6⟩ := ite_ne_right_iff.1 h1
      rw [h5, violation_add_excitationShift hΛ s k _ fun h7 ↦ h6 (by rw [h7, map_zero])]

/-! ### The theorem in the variables of the excitations -/

omit [Fintype V] [Fintype P] in
/-- The sites on which a term acts are near the first vertex of its loop or of its link. -/
theorem edist_le_of_mem_excitationSupport {N : P ⊕ E → Finset E}
    (hN : ∀ k, N k ⊆ touching Λ plaq k) {b : ℕ} (hb : ∀ p, (plaq p).2.length ≤ b) (k : P ⊕ E)
    {i : V ⊕ E} (hi : i ∈ excitationSupport Λ plaq N k) :
    (linkGraph Λ.src Λ.dst).edist (Sum.elim (fun p ↦ (plaq p).1) Λ.src k)
      (Sum.elim id Λ.src i) ≤ (b + 2 : ℕ) := by
  have hi' : i ∈ excitationSupport Λ plaq (touching Λ plaq) k :=
    disjSum_mono_right _ (union_subset_union_right (hN k)) hi
  cases i with
  | inl v =>
    obtain ⟨e, rfl, rfl | rfl⟩ := inl_mem_excitationSupport_touching.1 hi'
    · simp
    · exact (edist_src_dst_le e).trans (by norm_cast; omega)
  | inr f =>
    obtain ⟨e, he, hf⟩ := inr_mem_excitationSupport_touching.1 hi'
    cases k with
    | inl p =>
      have h1 : e ∈ (plaq p).2.links := by
        by_contra h
        exact he ((plaq p).2.flow_eq_zero_of_notMem_links h)
      obtain ⟨h2, h3⟩ := edist_le_length_of_mem_links (plaq p).2 h1
      have h4 : (((plaq p).2.length : ℕ) : ℕ∞) ≤ (b : ℕ∞) := by exact_mod_cast hb p
      exact (edist_src_le_of_touch (h2.trans h4) (h3.trans h4) hf).trans (by norm_cast; omega)
    | inr e' =>
      obtain rfl : e = e' := by
        by_contra h
        exact he (Pi.single_eq_of_ne h _)
      refine (edist_src_le_of_touch (n := 1) (x := Λ.src e) ?_ ?_ hf).trans (by norm_cast; omega)
      · simp
      · simpa using edist_src_dst_le e

/-- The constant of the theorems of this file: it depends on the set `R` of the fluxes, on the
coupling `g`, on the bounds `μ` of the masses and `v` of the coefficients, on the number `z` of the
links at a vertex, on the number `q` of the plaquettes that start at a vertex and on the length `b`
of a plaquette. -/
def thermalFluxConst (R : Finset ℤ) (g μ v : ℝ) (z q b : ℕ) : ℝ :=
  boundedDegreeConst z (1 + z) (1 + 2 * z + q) (b + 2) #R
    (μ + ∑ b ∈ R, g ^ 2 / 2 * (b : ℝ) ^ 2 + 2 * v) #R

theorem thermalFluxConst_pos (R : Finset ℤ) (g : ℝ) {μ v : ℝ} (hμ : 0 ≤ μ) (hv : 0 ≤ v)
    (z q b : ℕ) : 0 < thermalFluxConst R g μ v z q b :=
  boundedDegreeConst_pos _ _ _ _ _ (by positivity) _

/-- **The thermal state in the variables of the excitations is a tensor network.** -/
theorem exists_isNetworkOperator_excitation [Nonempty V] [Fact ((0 : ℤ) ∈ R)]
    [DecidablePred fun l : V ⊕ E → R ↦ IsExcitation Λ s 0 (lift l)]
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) {θ : (V → Bool) × (E → ℤ) → ℂ} {σ : P ⊕ E → (E → ℤ) → ℂ}
    {N : P ⊕ E → Finset E} {v : ℝ}
    (h : IsLocalShiftSystem (hopData Λ plaq g m t) (vacuumSector Λ s) (excitation s) θ
      (excitationEnergy s g m) (∑ x, m x * if s x then 1 else 0) (IsExcitation Λ s 0)
      (excitationCoeff Λ g t s σ) (excitationShift Λ plaq s) (excitationSupport Λ plaq N) v)
    (hN : ∀ k, N k ⊆ touching Λ plaq k) (hv : 0 ≤ v) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ x, |m x| ≤ μ)
    {z q b : ℕ} (hz : ∀ x, #(star Λ x) ≤ z) (hq : ∀ x, #{p | (plaq p).1 = x} ≤ q)
    (hb : ∀ p, (plaq p).2.length ≤ b) {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ ρ : Matrix (V ⊕ E → R) (V ⊕ E → R) ℂ,
      IsNetworkOperator (X := fun _ : V ⊕ E ↦ R) Λ.src Λ.dst (Sum.elim id Λ.src)
        ((thermalFluxConst R g μ v z q b * (1 + β) * Fintype.card V / ε) ^
          (thermalFluxConst R g μ v z q b * (1 + β))) ρ ∧
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (diagonal fun l ↦ if IsExcitation Λ s 0 (lift l) then (1 : ℂ) else 0) * ρ = ρ ∧
      rectangularTraceNorm (ρ - projectedGibbsState
        (diagonal fun l ↦ if IsExcitation Λ s 0 (lift l) then (1 : ℂ) else 0)
        (shiftInteraction R (excitationEnergy s g m) h.isLocal h.support).hamiltonian β) ≤ ε := by
  have hA (b : ℤ) (hb : b ∈ R) : g ^ 2 / 2 * (b : ℝ) ^ 2 ≤ ∑ b ∈ R, g ^ 2 / 2 * (b : ℝ) ^ 2 :=
    single_le_sum (f := fun b : ℤ ↦ g ^ 2 / 2 * (b : ℝ) ^ 2) (fun _ _ ↦ by positivity) hb
  have hA0 : 0 ≤ ∑ b ∈ R, g ^ 2 / 2 * (b : ℝ) ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have hR : 1 ≤ #R := card_pos.2 ⟨0, Fact.out⟩
  have hsrc (x : V) : #{e | Λ.src e = x} ≤ z :=
    (card_le_card fun e he ↦ mem_filter.2 ⟨mem_univ e, Or.inl (mem_filter.1 he).2⟩).trans (hz x)
  have hsites (x : V) : #{i | Sum.elim id Λ.src i = x} ≤ 1 + z := by
    rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
    exact add_le_add (card_le_one_iff.2 fun {a b} ha hb ↦
      (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) (hsrc x)
  have henergy (i : V ⊕ E) (b : ℤ) (hb : b ∈ R) : |excitationEnergy s g m i b| ≤
      μ + ∑ b ∈ R, g ^ 2 / 2 * (b : ℝ) ^ 2 + 2 * v := by
    cases i with
    | inl x =>
      rw [excitationEnergy, Sum.elim_inl]
      split_ifs
      · rw [abs_zero]
        positivity
      · have h1 : |excitationMass s m x| ≤ μ := by
          rw [excitationMass]
          split_ifs
          · rw [abs_neg]
            exact hμ x
          · exact hμ x
        linarith
    | inr e =>
      rw [excitationEnergy, Sum.elim_inr, abs_of_nonneg (by positivity)]
      linarith [hA b hb]
  have hterms (x : V) : #{k | Sum.elim (Sum.elim id Λ.src) (Sum.elim (fun p ↦ (plaq p).1) Λ.src) k =
      x} ≤ 1 + 2 * z + q := by
    rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
    have h6 : #{k | Sum.elim (fun p ↦ (plaq p).1) Λ.src k = x} ≤ q + z := by
      rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
      exact add_le_add (hq x) (hsrc x)
    exact (add_le_add (hsites x) h6).trans (by omega)
  have hP0 : (diagonal fun l : V ⊕ E → R ↦
      if IsExcitation Λ s 0 (lift l) then (1 : ℂ) else 0) ≠ 0 := by
    intro h6
    have h7 := congrFun (congrFun h6 0) 0
    rw [diagonal_apply_eq, ite_eq_left] at h7
    · exact one_ne_zero h7
    · rw [lift_zero]
      exact h.zero_mem
  have hnet := isNetworkOperator_isExcitation (Λ := Λ) s R
  rw [Fintype.card_coe] at hnet
  obtain ⟨ρ, h1, h2, h3, h4, -, -, h5⟩ := exists_isNetworkOperator_projected_gibbs_of_edist_le
    (shiftInteraction R (excitationEnergy s g m) h.isLocal h.support)
    (isHermitian_shiftInteraction h.isLocal h.support)
    (J := μ + ∑ b ∈ R, g ^ 2 / 2 * (b : ℝ) ^ 2 + 2 * v) (by positivity)
    (norm_shiftInteraction_le h.isLocal h.support (by positivity) henergy hv
      (fun k x ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (h.norm_le k x)) (by linarith))
    hz hsites _ hterms (r := b + 2) (by
      rintro (i | k) i' hi
      · rw [mem_singleton.1 hi]
        simp
      · exact edist_le_of_mem_excitationSupport hN hb k hi) hR (fun i ↦ (Fintype.card_coe R).le)
    (isOrthogonalProjection_diagonal (X := fun _ : V ⊕ E ↦ R)
      fun l ↦ IsExcitation Λ s 0 (lift l)) hP0
    (commute_isExcitation_shiftInteraction hΛ h.isLocal h.support) hnet hβ hε hε1
  exact ⟨ρ, h1, h2, h3, h4, h5⟩

/-! ### The thermal state of the gauge theory -/

omit [Fintype P] in
/-- **The matrix elements of an operator of the excitations are, up to the phases, those of the
operator of the gauge theory.** -/
private theorem mul_fromRegisterMatrix_apply [Fact ((0 : ℤ) ∈ R)] (h1R : (1 : ℤ) ∈ R)
    [DecidablePred fun l : V ⊕ E → R ↦ IsExcitation Λ s 0 (lift l)]
    {θ : (V → Bool) × (E → ℤ) → ℂ} {σ : P ⊕ E → (E → ℤ) → ℂ} {N : P ⊕ E → Finset E} {v : ℝ}
    (h : IsLocalShiftSystem (hopData Λ plaq g m t) (vacuumSector Λ s) (excitation s) θ
      (excitationEnergy s g m) (∑ x, m x * if s x then 1 else 0) (IsExcitation Λ s 0)
      (excitationCoeff Λ g t s σ) (excitationShift Λ plaq s) (excitationSupport Λ plaq N) v)
    {ι : Type*} {M : Matrix (V ⊕ E → R) ι ℂ}
    (hM : (diagonal fun l ↦ if IsExcitation Λ s 0 (lift l) then (1 : ℂ) else 0) * M = M)
    (c : (V → Bool) × (E → R)) (i : ι) :
    θ (boxEmbedding V E R c) * (IsLocalShiftSystem.fromRegisterMatrix R (vacuumSector Λ s)
      (excitation s) θ (boxEmbedding V E R) * M) c i =
        M (Sum.elim (fun x ↦ if c.1 x = s x then 0 else ⟨1, h1R⟩) c.2) i := by
  have h1 := mul_fromRegister_boxEmbedding h1R h (Φ := WithLp.toLp 2 fun l ↦ M l i) (fun l hl ↦ by
    by_contra h2
    refine hl ?_
    change M l i = 0
    rw [← hM, diagonal_mul, ite_eq_right h2, zero_mul]) c
  rw [← IsLocalShiftSystem.toLp_fromRegisterMatrix_mulVec] at h1
  exact h1

/-- **The thermal state of `U(1)` gauge theory with fermions is a gauge-invariant tensor network at
every coupling and temperature**, for phases `θ` of the basis states that make the signs of the
fermions local (`LGT.FluxMatter.IsFluxSign`). Let the link spaces have the fluxes `R`, a finite set
that contains zero and one, on a lattice with at most `z` links at every vertex, at most `q`
plaquettes that start at a vertex, each of length at most `b`, and without links from a vertex to
itself; let `|m_x| ≤ μ`, `|t_e| ≤ v`, and `1/g² ≤ v` if there are plaquettes. For every inverse
temperature `β ≥ 0` and `0 < ε ≤ 1` there is a density matrix `ρ`, supported on the states that obey
Gauss' law, within `ε` of the thermal state in trace norm, such that `θ(c) ρ(c, c') θ(c')^*` is a
tensor network on the lattice of bond dimension at most `(C (1 + β) |V| / ε) ^ (C (1 + β))`, with
the constant `C = LGT.FluxMatter.thermalFluxConst R g μ v z q b`, which does not depend on the size
of the lattice, on `β` or on `ε`. -/
theorem exists_isMatterNetworkOperator_of_isFluxSign [inst : DecidableEq V] [Nonempty V]
    [Fact ((0 : ℤ) ∈ R)]
    (h1R : (1 : ℤ) ∈ R) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) {θ : (V → Bool) × (E → ℤ) → ℂ}
    {σ : P ⊕ E → (E → ℤ) → ℂ} {N : P ⊕ E → Finset E} (hσ : IsFluxSign Λ plaq (occNum s) θ σ N)
    (hN : ∀ k, N k ⊆ touching Λ plaq k) {v : ℝ} (hv : 0 ≤ v) (hgv : P → (g ^ 2)⁻¹ ≤ v)
    (ht : ∀ e, ‖t e‖ ≤ v) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ x, |m x| ≤ μ) {z q b : ℕ}
    (hz : ∀ x, #(star Λ x) ≤ z) (hq : ∀ x, #{p | (plaq p).1 = x} ≤ q)
    (hb : ∀ p, (plaq p).2.length ≤ b) {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ ρ : Matrix ((V → Bool) × (E → R)) ((V → Bool) × (E → R)) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
      gaussProjection Λ s R * ρ = ρ ∧ ρ * gaussProjection Λ s R = ρ ∧
      rectangularTraceNorm (ρ - thermalState Λ plaq g m t s R β) ≤ ε ∧
      IsMatterNetworkOperator Λ
        ((thermalFluxConst R g μ v z q b * (1 + β) * Fintype.card V / ε) ^
          (thermalFluxConst R g μ v z q b * (1 + β)))
        (Matrix.of fun c c' ↦
          θ (boxEmbedding V E R c) * ρ c c' * conj (θ (boxEmbedding V E R c'))) := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  classical
  have h := isLocalShiftSystem (g := g) (m := m) (t := t) hΛ hσ hgv ht
  obtain ⟨M, h1, h2, h3, h4, h5⟩ := exists_isNetworkOperator_excitation (R := R) hΛ h hN hv hμ0 hμ
    hz hq hb hβ hε hε1
  have he (x) (hx : x ∈ IsLocalShiftSystem.sectorIn (vacuumSector Λ s) (excitation s) R) :
      x ∈ Set.range (boxEmbedding V E R) := mem_range_boxEmbedding hx
  have he' (c) (_ : boxEmbedding V E R c ∈ vacuumSector Λ s) (i) :
      excitation s (boxEmbedding V E R c) i ∈ R := excitation_mem Fact.out h1R s c i
  set W := IsLocalShiftSystem.fromRegisterMatrix R (vacuumSector Λ s) (excitation s) θ
    (boxEmbedding V E R) with hW
  set Q : Matrix (V ⊕ E → R) (V ⊕ E → R) ℂ :=
    diagonal fun l ↦ if IsExcitation Λ s 0 (lift l) then (1 : ℂ) else 0 with hQ
  have hWQ : W * Q = W := h.fromRegisterMatrix_mul_diagonal he'
  have hW1 : Wᴴ * W = Q := h.conjTranspose_fromRegisterMatrix_mul_self he he'
  have hW2 : W * Wᴴ = gaussProjection Λ s R := h.fromRegisterMatrix_mul_conjTranspose_self he'
  have hQP : IsOrthogonalProjection Q := isOrthogonalProjection_diagonal
    (X := fun _ : V ⊕ E ↦ R) fun l ↦ IsExcitation Λ s 0 (lift l)
  -- the thermal state in the variables of the excitations
  have hth : thermalState Λ plaq g m t s R β = W * projectedGibbsState Q
      (shiftInteraction R (excitationEnergy s g m) h.isLocal h.support).hamiltonian β * Wᴴ :=
    projectedGibbsState_eq_mul_mul_conjTranspose hW1 hW2 hWQ
      (isSelfAdjoint_sum _ fun i _ ↦ isHermitian_shiftInteraction _ _ i)
      (isHermitian_boxMatrix (isSelfAdjoint_hoppingPart _))
      (h.boxMatrix_mul_fromRegisterMatrix he he' (Commute.sum_right _ _ _ fun k _ ↦
        commute_isExcitation_shiftInteraction hΛ h.isLocal h.support k)) β
  have hWP : gaussProjection Λ s R * W = W := by rw [← hW2, Matrix.mul_assoc, hW1, hWQ]
  have hPP : (gaussProjection Λ s R)ᴴ = gaussProjection Λ s R := by
    rw [← hW2, conjTranspose_mul, conjTranspose_conjTranspose]
  have hWn : ‖W‖ ≤ 1 := by
    have h6 : ‖Q‖ ≤ 1 := by
      rw [hQ, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l ↦ ?_
      split_ifs <;> simp
    rw [← hW1, l2_opNorm_conjTranspose_mul_self] at h6
    nlinarith [norm_nonneg W]
  refine ⟨W * M * Wᴴ, h2.mul_mul_conjTranspose_same W, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trace_mul_cycle, hW1, h4, h3]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWP]
  · have h6 := congrArg conjTranspose hWP
    rw [conjTranspose_mul, hPP] at h6
    rw [Matrix.mul_assoc, h6]
  · rw [hth, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (rectangularTraceNorm_mul_conjTranspose_le _ W W hWn hWn).trans h5
  · have h6 (c c') : θ (boxEmbedding V E R c) * (W * M * Wᴴ) c c' *
        conj (θ (boxEmbedding V E R c')) =
          M (Sum.elim (fun x ↦ if c.1 x = s x then 0 else ⟨1, h1R⟩) c.2)
            (Sum.elim (fun x ↦ if c'.1 x = s x then 0 else ⟨1, h1R⟩) c'.2) := by
      have h7 : Q * (M * Wᴴ) = M * Wᴴ := by rw [← Matrix.mul_assoc, h4]
      rw [Matrix.mul_assoc, mul_fromRegisterMatrix_apply h1R h h7]
      have h8 := congrArg conj (mul_fromRegisterMatrix_apply h1R h (M := M) h4 c'
        (Sum.elim (fun x ↦ if c.1 x = s x then 0 else ⟨1, h1R⟩) c.2))
      have h9 (l l') : conj (M l l') = M l' l := congrFun (congrFun h2.isHermitian.eq l') l
      rw [h9, map_mul, mul_comm] at h8
      rw [← h8]
      congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, h9, mul_comm, conjTranspose_apply]
      rfl
    have h7 := h1.submatrix (Y := Sum.elim (fun _ : V ↦ Bool) fun _ : E ↦ R) fun i ↦ match i with
      | .inl x => fun b : Bool ↦ if b = s x then 0 else ⟨1, h1R⟩
      | .inr e => id
    rw [IsMatterNetworkOperator]
    convert h7 using 1
    ext y y'
    refine (h6 _ _).trans (congrArg₂ M ?_ ?_)
    · funext i
      cases i <;> rfl
    · funext i
      cases i <;> rfl

/-- **The thermal state of `U(1)` gauge theory with fermions is a gauge-invariant tensor network at
every coupling and temperature**, with the signs `LGT.FluxMatter.fluxSign` that eliminate the
fermions on an arbitrary lattice. The hypotheses are those of
`LGT.FluxMatter.exists_isMatterNetworkOperator_of_isFluxSign`, with `|t_e| ≤ v`; the constant is
`C = LGT.FluxMatter.thermalFluxConst R g μ (max v (1/g²)) z q b`. -/
theorem exists_isMatterNetworkOperator_fluxSign [inst : DecidableEq V] [Nonempty V]
    [Fact ((0 : ℤ) ∈ R)]
    (h1R : (1 : ℤ) ∈ R) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) {r : E → ℕ} (hr : Function.Injective r)
    {v : ℝ} (ht : ∀ e, ‖t e‖ ≤ v) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ x, |m x| ≤ μ) {z q b : ℕ}
    (hz : ∀ x, #(star Λ x) ≤ z) (hq : ∀ x, #{p | (plaq p).1 = x} ≤ q)
    (hb : ∀ p, (plaq p).2.length ≤ b) {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ ρ : Matrix ((V → Bool) × (E → R)) ((V → Bool) × (E → R)) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
      gaussProjection Λ s R * ρ = ρ ∧ ρ * gaussProjection Λ s R = ρ ∧
      rectangularTraceNorm (ρ - thermalState Λ plaq g m t s R β) ≤ ε ∧
      IsMatterNetworkOperator Λ
        ((thermalFluxConst R g μ (max v (g ^ 2)⁻¹) z q b * (1 + β) * Fintype.card V / ε) ^
          (thermalFluxConst R g μ (max v (g ^ 2)⁻¹) z q b * (1 + β)))
        (Matrix.of fun c c' ↦ fluxSign Λ r (lift c.2) * ρ c c' * fluxSign Λ r (lift c'.2)) := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have hsign : IsFluxSign Λ plaq (occNum s) (fun c ↦ fluxSign Λ r c.2)
      (localSign Λ plaq (occNum s) r) (touching Λ plaq) := by
    have h1 := isFluxSign (plaq := plaq) hΛ (occNum s) 0 hr
    have h2 (occ : V → Bool) : chargeSign 0 occ = 1 := by simp [chargeSign]
    simpa only [add_zero, h2, mul_one] using h1
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6⟩ := exists_isMatterNetworkOperator_of_isFluxSign (g := g)
    (m := m) (t := t) h1R hΛ hsign (fun _ ↦ Subset.rfl)
    (le_max_of_le_right (by positivity : 0 ≤ (g ^ 2)⁻¹)) (fun _ ↦ le_max_right v _)
    (fun e ↦ (ht e).trans (le_max_left v _)) hμ0 hμ hz hq hb hβ hε hε1
  have h7 (x : E → ℤ) : conj (fluxSign Λ r x) = fluxSign Λ r x := by
    rw [fluxSign, map_zpow₀, map_neg, map_one]
  simp only [h7] at h6
  exact ⟨ρ, h1, h2, h3, h4, h5, h6⟩

/-! ### The open hypercubic lattice -/

/-- At most `d²` squares of the open hypercubic lattice start at a vertex. -/
theorem card_filter_fst_hypercubicOpenSquare_le {L d : ℕ} [inst : DecidableEq (Fin d → Fin L)]
    (x : Fin d → Fin L) :
    #{p : HypercubicOpenSquare L d | (hypercubicOpenSquare p).1 = x} ≤ d ^ 2 := by
  refine (card_le_card_of_injOn (fun p ↦ p.1.1.2.1) (t := univ) (fun _ _ ↦ mem_coe.2 (mem_univ _))
    fun p hp p' hp' h ↦ ?_).trans_eq (by simp [sq])
  have h1 : p.1.1.1 = x := (mem_filter.1 (mem_coe.1 hp)).2
  have h2 : p'.1.1.1 = x := (mem_filter.1 (mem_coe.1 hp')).2
  exact Subtype.ext (HypercubicOpenPlaquetteIndex.ext (h1.trans h2.symm) (Prod.ext_iff.1 h).1
    (Prod.ext_iff.1 h).2)

/-- **Thermal states of truncated lattice QED with fermions in `d` dimensions are gauge-invariant
tensor networks of polynomial bond dimension, at every coupling and temperature.** Let the fluxes
have the values `R`, a finite set that contains zero and one, and let `μ ≥ 0` and `v` be bounds of
the masses and of the hopping amplitudes. There is a constant `C` such that for every open
hypercubic lattice `{0, …, L - 1}^d`, for all such masses and hopping amplitudes, for all static
charges `s_x ∈ {0, 1}`, for every inverse temperature `β ≥ 0` and every `0 < ε ≤ 1` there is a
density matrix `ρ` that is supported on the states that obey Gauss' law, is within `ε` in trace norm
of the thermal state of the gauge theory, and is given, up to the signs that eliminate the fermions,
by a tensor network on the lattice of bond dimension at most
`(C (1 + β) L^d / ε) ^ (C (1 + β))`. -/
theorem exists_isMatterNetworkOperator_hypercubicOpen (d : ℕ) (R : Finset ℤ) [Fact ((0 : ℤ) ∈ R)]
    (h1R : (1 : ℤ) ∈ R) (g : ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ) (v : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∀ [LinearOrder (Fin d → Fin L)] {m : (Fin d → Fin L) → ℝ}
      {t : HypercubicOpenLink L d → ℂ} {s : (Fin d → Fin L) → Bool}
      {r : HypercubicOpenLink L d → ℕ}, (∀ x, |m x| ≤ μ) → (∀ e, ‖t e‖ ≤ v) →
      Function.Injective r → ∀ β : ℝ, 0 ≤ β → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ ρ : Matrix (((Fin d → Fin L) → Bool) × (HypercubicOpenLink L d → R))
          (((Fin d → Fin L) → Bool) × (HypercubicOpenLink L d → R)) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧ gaussProjection (hypercubicOpen L d) s R * ρ = ρ ∧
        ρ * gaussProjection (hypercubicOpen L d) s R = ρ ∧
        rectangularTraceNorm
          (ρ - thermalState (hypercubicOpen L d) hypercubicOpenSquare g m t s R β) ≤ ε ∧
        IsMatterNetworkOperator (hypercubicOpen L d)
          ((C * (1 + β) * (L : ℝ) ^ d / ε) ^ (C * (1 + β)))
          (Matrix.of fun c c' ↦ fluxSign (hypercubicOpen L d) r (lift c.2) * ρ c c' *
            fluxSign (hypercubicOpen L d) r (lift c'.2)) := by
  refine ⟨thermalFluxConst R g μ (max v (g ^ 2)⁻¹) (2 * d) (d ^ 2) 4, thermalFluxConst_pos _ _ hμ0
    (le_max_of_le_right (by positivity : 0 ≤ (g ^ 2)⁻¹)) _ _ _, fun L hL _ m t s r hμ ht hr β hβ ε
      hε hε1 ↦ ?_⟩
  have : Nonempty (Fin d → Fin L) := ⟨fun _ ↦ ⟨0, hL⟩⟩
  have h1 : ((Fintype.card (Fin d → Fin L) : ℕ) : ℝ) = (L : ℝ) ^ d := by simp
  rw [← h1]
  exact exists_isMatterNetworkOperator_fluxSign h1R hypercubicOpen_src_ne_dst hr ht hμ0 hμ
    card_star_hypercubicOpen_le card_filter_fst_hypercubicOpenSquare_le
    (fun p ↦ (length_hypercubicOpenSquare p).le) hβ hε hε1

end FluxMatter

end LGT
