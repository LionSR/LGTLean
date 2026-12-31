/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GraphFermionNetwork
import LGTLean.States.PEPS.Fermionic.DensityNetwork
import LGTLean.States.PEPS.Fermionic.GraphNetwork
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Thermal states with fermions as contractions of fermionic operators

`LGTLean/Examples/GraphFermionNetwork.lean` gives density matrices of a lattice gauge theory with
fermions near its thermal state of the form

`ρ(k, l) = Σ_{ε, ε'} W(ε) W(ε') N((k, ε), (l, ε'))`

(`LGT.YangMills.HasFermionicNetwork`), with a tensor network `N` of numbers and the signs `W` of the
pairs of links that interlace in the order of the vertices. Here **such a matrix is the contraction
of even fermionic operators on the lattice**
(`LGT.YangMills.HasFermionicNetwork.exists_projectedState`): there are tensors `C` of a fermionic
projected entangled pair state (`LGT.FermionicPEPS.ofTensors`) with doubled physical modes, for the
ket and for the bra, such that for all states `g`, `g'` of the gauge field of the ket and of the bra
the contracted state is

`Σ_{A, B} ρ((g, A), (g', B)) (c†)^A (d†)^B |0⟩`,

summed over the occupied modes `A`, `B` with the same parity of the number of fermions, which gives
the even part of `ρ`. If the bond dimensions of `N` are at most `χ ≥ 1`, the bond space of a link
has dimension at most `16 χ⁴`. The states of the links are physical indices: the tensor of a vertex
depends on the states of the links that begin there only. No order of the vertices enters the
contraction; it enters the vector on the right-hand side.

`LGT.YangMills.HasFermionicApproximation.exists_projectedState` is the consequence for thermal
states.
-/

open Finset ManyBody LGT.FermionicPEPS LGT.LocalCutoff LGT.PositionParity LGT.Lattice

open scoped ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The parity of a bit. -/
def bitParity (b : Bool) : ZMod 2 := if b then 1 else 0

theorem paritySign_bitParity (b : Bool) : paritySign (bitParity b) = bitSign b := by
  cases b <;> simp [bitParity, bitSign]

theorem paritySign_injective : Function.Injective paritySign := fun a b h ↦ by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;> rcases
    Hypercube.zmod_two_eq_zero_or_one b with rfl | rfl <;>
    first | rfl | norm_num at h

section Signs

variable {V E : Type*} [Fintype E] {Λ : Lattice V E}

theorem vertexSign_eq [LinearOrder V] (ε : E → Bool) (v : V) :
    vertexSign Λ ε v = paritySign (Λ.endParity (fun e ↦ bitParity (ε e)) v) := by
  rw [Lattice.endParity, paritySign_sum, Fintype.prod_prod_type, vertexSign]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Fintype.prod_bool, mul_comm]
  simp only [Lattice.endVertex, ite_true, Bool.false_eq_true, ite_false]
  congr 1 <;> split_ifs <;> simp [paritySign_bitParity]

theorem edgeSign_eq [LinearOrder V] [Fintype V] [DecidableEq E] (ε : E → Bool) :
    edgeSign Λ ε = pairSignValue Λ.interlacedPairs fun e ↦ paritySign (bitParity (ε e)) := by
  simp only [edgeSign, paritySign_bitParity]

end Signs

/-! ### The states of a bond as sets of modes -/

/-- An embedding of the states of a bond in the sets of `m + 1` modes with prescribed parities. -/
theorem exists_parity_embedding {β : Type*} [Fintype β] {m : ℕ} (h : Fintype.card β ≤ 2 ^ m)
    (p : β → ZMod 2) : ∃ enc : β ↪ Finset (Fin (m + 1)), ∀ α, ((enc α).card : ZMod 2) = p α := by
  have h1 : Fintype.card β ≤ Fintype.card (Finset (Fin m)) := by
    rwa [Fintype.card_finset, Fintype.card_fin]
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le h1
  have h2 : ∀ (q : ZMod 2) (A : Finset (Fin m)) i, Fin.castSucc i ∈ withParity q A ↔ i ∈ A :=
    fun q A i ↦ by
      unfold withParity
      split_ifs <;> simp [Fin.castSucc_ne_last]
  refine ⟨⟨fun α ↦ withParity (p α) (c α), fun α α' h3 ↦ c.injective (Finset.ext fun i ↦ ?_)⟩,
    fun α ↦ card_withParity _ _⟩
  dsimp only at h3
  rw [← h2 (p α), h3, h2]

/-! ### The theorem -/

section Main

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [LinearOrder E] {κ m : Type*}
  {s : E ⊕ V → Finset (κ × m)} {n : V → Type*}

/-- The matrix element of `ρ` between the states `g`, `g'` of the gauge field and the occupied modes
`A`, `B`. The state of a vertex is the function `st` of its occupied modes; the matrix element is
zero if one of them is not among the states that are kept. -/
def modeEntry (ρ : Matrix (∀ e, s e) (∀ e, s e) ℂ) (st : ∀ v, Finset (n v) → Option (s (.inr v)))
    (g g' : ∀ e : E, s (.inl e)) (A B : ∀ v, Finset (n v)) : ℂ :=
  open scoped Classical in
  if h : (∀ v, (st v (A v)).isSome) ∧ ∀ v, (st v (B v)).isSome then
    ρ (Sum.rec g fun v ↦ (st v (A v)).get (h.1 v)) (Sum.rec g' fun v ↦ (st v (B v)).get (h.2 v))
  else 0

/-- **A density matrix with the signs `W` of the ket and of the bra is a contraction of even
fermionic operators.** Let `ρ` be a fermionic tensor network in the sense of
`LGT.YangMills.HasFermionicNetwork` with bond dimensions of at most `χ`, and let `x₀` be the last
vertex. Let the states of a vertex be a function `st` of the occupied modes there, whose parity is
`q`. Then there are tensors `C` with a bond space of dimension at most `16 χ⁴` such that the state
of the fermionic network is `Σ_{A, B} ρ((g, A), (g', B)) (c†)^A (d†)^B |0⟩`, summed over the pairs
with the same parity of the number of the fermions. The tensor of a vertex depends on the states of
the gauge field on the links that begin there only. -/
theorem HasFermionicNetwork.exists_projectedState [∀ v, LinearOrder (n v)] [∀ v, Fintype (n v)]
    {Λ : Lattice V E} {q : V → m → ℂ} {x₀ : V} (hx₀ : ∀ v, v ≤ x₀) {d : (E × Bool) × Bool → ℕ}
    {ρ : Matrix (∀ e, s e) (∀ e, s e) ℂ} (h : HasFermionicNetwork Λ q x₀ d ρ) {χ : ℕ}
    (hχ : 1 ≤ χ) (hd : ∀ b, d b ≤ χ) (st : ∀ v, Finset (n v) → Option (s (.inr v)))
    (hst : ∀ v A x, st v A = some x → q v x.val.2 = paritySign (A.card : ZMod 2)) :
    ∃ (K : ℕ) (C : (∀ e : E, s (.inl e)) → (∀ e : E, s (.inl e)) → ∀ v, Finset (Doubled (n v)) →
        (E × Bool → Finset (Fin K)) → ℂ), 2 ^ K ≤ 16 * χ ^ 4 ∧
      (∀ g g' h h' v, (∀ e, Λ.src e = v → g e = h e ∧ g' e = h' e) → C g g' v = C h h' v) ∧
      ∀ g g', ∃ hC : IsEvenTensor Λ (C g g'), (ofTensors (C g g') hC).projectedState 1 =
        ∑ A : ∀ v, Finset (n v), ∑ B : ∀ v, Finset (n v),
          (if ∑ v, ((A v).card : ZMod 2) = ∑ v, ((B v).card : ZMod 2) then
            modeEntry ρ st g g' A B else 0) • doubledState E (Fin K) A B := by
  classical
  obtain ⟨N, ⟨T, hT, hN⟩, heven, hρ⟩ := h
  -- the states of the bond of a link: the two bits and the labels of the four bonds
  let β : E → Type := fun e ↦ (Bool × Bool) × ∀ b : Bool × Bool, Fin (d ((e, b.1), b.2))
  let lab : (∀ e, β e) → ∀ b, Fin (d b) := fun α b ↦ (α b.1.1).2 (b.1.2, b.2)
  let p : ∀ e, β e → ZMod 2 := fun e α ↦ bitParity α.1.1
  let p' : ∀ e, β e → ZMod 2 := fun e α ↦ bitParity α.1.2
  -- the dimension
  have hcard : ∀ e, Fintype.card (β e) ≤ 4 * χ ^ 4 := fun e ↦ by
    have h1 : Fintype.card (∀ b : Bool × Bool, Fin (d ((e, b.1), b.2))) ≤ χ ^ 4 := by
      rw [Fintype.card_pi]
      refine (Finset.prod_le_prod fun b _ ↦ (Fintype.card_fin _).trans_le (hd _)).trans ?_
      simp
    calc Fintype.card (β e) = 4 * Fintype.card (∀ b : Bool × Bool, Fin (d ((e, b.1), b.2))) := by
          rw [Fintype.card_prod]
          simp
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  set k := Nat.clog 2 (4 * χ ^ 4) with hk
  have hk1 : 4 * χ ^ 4 ≤ 2 ^ k := Nat.le_pow_clog one_lt_two _
  have h4 : 1 < 4 * χ ^ 4 := by have := Nat.one_le_pow 4 χ hχ; omega
  have hk2 : 2 ^ (k + 1) ≤ 16 * χ ^ 4 := by
    have h1 := Nat.pow_pred_clog_lt_self 2 h4
    have h2 : 0 < k := Nat.clog_pos one_lt_two h4
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
    rw [← hk, hj, Nat.pred_succ] at h1
    rw [hj, pow_succ, pow_succ]
    omega
  choose enc henc using fun e ↦ exists_parity_embedding ((hcard e).trans hk1)
    fun α : β e ↦ p e α + p' e α
  -- the numbers at a vertex
  let F (g g' : ∀ e : E, s (.inl e)) (α : ∀ e, β e) (e : E) : ℂ :=
    T (.inl (.inl e)) (lab α) (g e) (g' e) *
      T (.inr e) (lab α) ⟨(α e).1.1⟩ ⟨(α e).1.2⟩
  let ev (v : V) (A B : Finset (n v)) (α : ∀ e, β e) : Prop :=
    v ≠ x₀ → (A.card : ZMod 2) = Λ.endParity (fun e ↦ p e (α e)) v ∧
      (B.card : ZMod 2) = Λ.endParity (fun e ↦ p' e (α e)) v
  let t (g g' : ∀ e : E, s (.inl e)) (v : V) (A B : Finset (n v)) (α : ∀ e, β e) : ℂ :=
    (if ev v A B α then 1 else 0) * ((if h : (st v A).isSome ∧ (st v B).isSome then
      T (.inl (.inr v)) (lab α) ((st v A).get h.1) ((st v B).get h.2) else 0) *
        ∏ e, if Λ.src e = v then F g g' α e else 1)
  have ht : ∀ g g' v A B α α', (∀ e, Λ.src e = v ∨ Λ.dst e = v → α e = α' e) →
      t g g' v A B α = t g g' v A B α' := by
    intro g g' v A B α α' hα
    have h1 : T (.inl (.inr v)) (lab α) = T (.inl (.inr v)) (lab α') := hT _ _ _ fun b hb ↦ by
      have h2 : Λ.src b.1.1 = v ∨ Λ.dst b.1.1 = v := by
        rcases hb with hb | hb
        · have h3 := Sum.inr_injective (Sum.inl_injective hb)
          split_ifs at h3
          exacts [.inl h3.symm, .inr h3.symm]
        · split_ifs at hb; simp at hb
      change (α b.1.1).2 _ = (α' b.1.1).2 _
      rw [hα _ h2]
    have h2 : ∀ e, Λ.src e = v → F g g' α e = F g g' α' e := fun e he ↦ by
      have h3 := hα e (.inl he)
      have h4 : ∀ b : (E × Bool) × Bool, b.1.1 = e → lab α b = lab α' b := by
        rintro ⟨⟨e', b⟩, b'⟩ rfl
        change (α e').2 _ = (α' e').2 _
        rw [h3]
      have h5 : T (.inl (.inl e)) (lab α) = T (.inl (.inl e)) (lab α') := hT _ _ _ fun b hb ↦
        h4 b (by
          rcases hb with hb | hb
          · simp at hb
          · split_ifs at hb
            exact (Sum.inl_injective (Sum.inl_injective hb)).symm)
      have h6 : T (.inr e) (lab α) = T (.inr e) (lab α') := hT _ _ _ fun b hb ↦
        h4 b (by
          rcases hb with hb | hb
          · simp at hb
          · split_ifs at hb
            exact (Sum.inr_injective hb).symm)
      simp only [F, h5, h6, h3]
    have h7 : ev v A B α = ev v A B α' := by
      have h3 : ∀ e, Λ.src e = v ∨ Λ.dst e = v → p e (α e) = p e (α' e) := fun e he ↦ by
        rw [hα e he]
      have h4 : ∀ e, Λ.src e = v ∨ Λ.dst e = v → p' e (α e) = p' e (α' e) := fun e he ↦ by
        rw [hα e he]
      simp only [ev, endParity_congr h3, endParity_congr h4]
    simp only [t, h1, h7]
    congr 2
    exact Finset.prod_congr rfl fun e _ ↦ by
      split_ifs with he
      · exact h2 e he
      · rfl
  -- the product over the vertices
  have hprod : ∀ g g' (A B : ∀ v, Finset (n v)) (α : ∀ e, β e)
      (hA : ∀ v, (st v (A v)).isSome) (hB : ∀ v, (st v (B v)).isSome)
      (_ : ∀ v, ev v (A v) (B v) α), ∏ v, t g g' v (A v) (B v) α =
        ∏ y, T y (lab α)
          (joinField (Sum.rec g fun v ↦ (st v (A v)).get (hA v)) (fun e ↦ (α e).1.1) y)
          (joinField (Sum.rec g' fun v ↦ (st v (B v)).get (hB v)) (fun e ↦ (α e).1.2) y) := by
    intro g g' A B α hA hB hE
    simp only [t, hE, ite_true, one_mul, Finset.prod_mul_distrib]
    rw [Finset.prod_comm, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Finset.prod_ite_eq, Finset.mem_univ, ite_true, F, Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl fun v _ ↦ dite_eq_left (⟨hA v, hB v⟩ :
      (st v (A v)).isSome ∧ (st v (B v)).isSome)]
    simp only [joinField]
    ring
  -- the sum over the labels
  let eqv : (∀ e, β e) ≃ ((E → Bool) × (E → Bool)) × ∀ b, Fin (d b) :=
    { toFun := fun α ↦ ((fun e ↦ (α e).1.1, fun e ↦ (α e).1.2), lab α)
      invFun := fun x e ↦ ((x.1.1 e, x.1.2 e), fun b ↦ x.2 ((e, b.1), b.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hentry : ∀ g g' (A B : ∀ v, Finset (n v)), ∑ α : ∀ e, β e,
      pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (p e (α e))) *
        pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (p' e (α e))) *
          ∏ v, t g g' v (A v) (B v) α = modeEntry ρ st g g' A B := by
    intro g g' A B
    unfold modeEntry
    split_ifs with hAB
    · rw [hρ, ← Fintype.sum_prod_type', ← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      have hcongr : ∀ i v, ev v (A v) (B v) (eqv.symm (ε, i)) ↔ (v ≠ x₀ →
          ((A v).card : ZMod 2) = Λ.endParity (fun e ↦ bitParity (ε.1 e)) v ∧
            ((B v).card : ZMod 2) = Λ.endParity (fun e ↦ bitParity (ε.2 e)) v) := fun _ _ ↦ Iff.rfl
      by_cases hE : ∀ v, v ≠ x₀ →
          ((A v).card : ZMod 2) = Λ.endParity (fun e ↦ bitParity (ε.1 e)) v ∧
            ((B v).card : ZMod 2) = Λ.endParity (fun e ↦ bitParity (ε.2 e)) v
      · rw [hN, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hprod g g' A B _ hAB.1 hAB.2 fun v ↦ (hcongr i v).2 (hE v), edgeSign_eq, edgeSign_eq]
        rfl
      · -- the tensors of `N` are even
        have h0 : N (joinField (Sum.rec g fun v ↦ (st v (A v)).get (hAB.1 v)) ε.1)
            (joinField (Sum.rec g' fun v ↦ (st v (B v)).get (hAB.2 v)) ε.2) = 0 := by
          by_contra h0
          refine hE fun v hv ↦ ?_
          obtain ⟨h1, h2⟩ := heven _ _ _ _ h0 v hv
          rw [vertexSign_eq] at h1 h2
          exact ⟨(paritySign_injective (h1.trans (hst v _ _ (Option.some_get _).symm))).symm,
            (paritySign_injective (h2.trans (hst v _ _ (Option.some_get _).symm))).symm⟩
        rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        push Not at hE
        obtain ⟨v, hv, hE⟩ := hE
        rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
        simp only [t]
        rw [ite_eq_right, zero_mul]
        exact fun h1 ↦ hE ((hcongr i v).1 h1 hv).1 ((hcongr i v).1 h1 hv).2
    · refine Finset.sum_eq_zero fun α _ ↦ ?_
      obtain ⟨v, hv⟩ : ∃ v, ¬((st v (A v)).isSome ∧ (st v (B v)).isSome) := by
        by_contra h0
        push Not at h0
        exact hAB ⟨fun v ↦ (h0 v).1, fun v ↦ (h0 v).2⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
      simp only [t]
      rw [dite_eq_right hv, zero_mul, mul_zero]
  -- the parities at the vertices
  have hev : ∀ g g' (A B : ∀ v, Finset (n v)) (α : ∀ e, β e),
      (∀ v, t g g' v (A v) (B v) α ≠ 0) → ∀ v ≠ x₀,
        ((A v).card : ZMod 2) = Λ.endParity (fun e ↦ p e (α e)) v ∧
          ((B v).card : ZMod 2) = Λ.endParity (fun e ↦ p' e (α e)) v := by
    intro g g' A B α h0 v hv
    have h1 := h0 v
    simp only [t] at h1
    exact (ite_ne_right_iff.1 (left_ne_zero_of_mul h1)).1 hv
  refine ⟨k + 1, fun g g' ↦ bondFermionTensor Λ enc (densityTensor Λ x₀ p p' (t g g')), hk2,
    fun g g' h h' v hg ↦ ?_, fun g g' ↦ ⟨isEvenTensor_bondFermionTensor _, ?_⟩⟩
  · refine bondFermionTensor_congr (densityTensor_congr ?_)
    funext A B α
    simp only [t, F]
    congr 2
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    split_ifs with he
    · rw [(hg e he).1, (hg e he).2]
    · rfl
  · rw [projectedState_densityTensor hx₀ henc (ht g g') (hev g g')]
    simp only [hentry]

/-- **Thermal states as contractions of fermionic operators.** If a state has fermionic tensor
networks nearby in the sense of `LGT.YangMills.HasFermionicApproximation`, for example by
`LGT.YangMills.IsLinkBasis.exists_fermionic_thermal_network`, then there is a density matrix `σ`,
invariant under the same symmetries and within `ε` in trace norm, whose vector is the contraction of
even fermionic operators with a bond space of dimension at most `16 χ⁴`. -/
theorem HasFermionicApproximation.exists_projectedState [∀ v, LinearOrder (n v)]
    [∀ v, Fintype (n v)] {Λ : Lattice V E} {q : V → m → ℂ} {x₀ : V} (hx₀ : ∀ v, v ≤ x₀)
    {𝒰 : Set (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))} {η : Type*}
    {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {w : η → ℝ} {ε χ : ℝ}
    (h : HasFermionicApproximation Λ q x₀ 𝒰 ψ w ε χ) (hχ : 1 ≤ χ) :
    ∃ (s : E ⊕ V → Finset (κ × m)) (σ : Matrix (∀ e, s e) (∀ e, s e) ℂ), σ.PosSemidef ∧
      σ.trace = 1 ∧ (∀ U ∈ 𝒰, compressMatrix (boxConfig s) U * σ = σ) ∧
      (∀ (O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) {x : ℂ},
        HasSum (fun k ↦ (w k : ℂ) * inner ℂ (ψ k) (O (ψ k))) x →
        ‖x - (σ * compressMatrix (boxConfig s) O).trace‖ ≤ ε * ‖O‖) ∧
      ∀ st : ∀ v, Finset (n v) → Option (s (.inr v)),
        (∀ v A x, st v A = some x → q v x.val.2 = paritySign (A.card : ZMod 2)) →
        ∃ (K : ℕ) (C : (∀ e : E, s (.inl e)) → (∀ e : E, s (.inl e)) → ∀ v,
            Finset (Doubled (n v)) → (E × Bool → Finset (Fin K)) → ℂ),
          (2 : ℝ) ^ K ≤ 16 * χ ^ 4 ∧
          (∀ g g' h h' v, (∀ e, Λ.src e = v → g e = h e ∧ g' e = h' e) → C g g' v = C h h' v) ∧
          ∀ g g', ∃ hC : IsEvenTensor Λ (C g g'), (ofTensors (C g g') hC).projectedState 1 =
            ∑ A : ∀ v, Finset (n v), ∑ B : ∀ v, Finset (n v),
              (if ∑ v, ((A v).card : ZMod 2) = ∑ v, ((B v).card : ZMod 2) then
                modeEntry σ st g g' A B else 0) • doubledState E (Fin K) A B := by
  obtain ⟨s, σ, d, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨s, σ, h1, h2, h3, h6, fun st hst ↦ ?_⟩
  obtain ⟨K, C, hK, hC, hC'⟩ := h4.exists_projectedState hx₀ (χ := ⌊χ⌋₊)
    (Nat.le_floor (by simpa using hχ)) (fun b ↦ Nat.le_floor (h5 b)) st hst
  refine ⟨K, C, ?_, hC, hC'⟩
  calc (2 : ℝ) ^ K ≤ 16 * (⌊χ⌋₊ : ℝ) ^ 4 := by exact_mod_cast hK
    _ ≤ 16 * χ ^ 4 := by
        have := Nat.floor_le (zero_le_one.trans hχ)
        gcongr

end Main

end YangMills

end LGT

end
