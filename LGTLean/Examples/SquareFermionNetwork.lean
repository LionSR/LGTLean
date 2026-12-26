/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupMatterPEPS
import LGTLean.Gauge.Reordering
import LGTLean.States.PEPS.Fermionic.GraphNetwork

/-!
# Fermionic networks for the links and the vertices of a square

The sites are the links and the vertices of the `(L + 1) × (L + 1)` square of vertices, a link has a
parity `p ∈ ℤ₂` that is a function of its state, and the states of a vertex are the sets of occupied
modes. Let a vector `χ` of the sites be a multiple of a projected entangled pair state on the
vertices, with the site of a vertex and its outgoing links as the physical space, and let the
number of occupied modes at each vertex be the sum of the parities of the links there, mod 2.

* `LGT.YangMills.MatterSites.exists_fermionicNetwork`: then `W χ`, read with the creation operators
  in the order of the vertices, is a multiple of a **fermionic** projected entangled pair state for
  every configuration `l` of the gauge field. The tensor of a vertex depends on the states of
  its outgoing links only, and the pairing of the virtual modes does not depend on `l`.

The bonds are the edges of the square, among them those on the upper and the right side that carry
no link of the gauge field.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks LGT.PEPS
open LGT.FermionicPEPS TNLean.PEPS TNLean.PEPS.Approximation
open scoped lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {L : ℕ}

/-- The edges of the square of vertices. -/
abbrev SquareBond (L : ℕ) : Type := Edge (squareLatticeGraph (L + 1) (L + 1))

/-- The edges of the square as a lattice of links. -/
def squareBonds (L : ℕ) : Lattice (Vertex L) (SquareBond L) :=
  graphLattice (squareLatticeGraph (L + 1) (L + 1))

/-- An order of the edges. The choice is immaterial. -/
@[instance_reducible]
def squareBondOrder (L : ℕ) : LinearOrder (SquareBond L) :=
  rankOrder ((Fintype.equivFin (SquareBond L)).toEmbedding.trans Fin.valEmbedding)

/-- The edge of a link of the gauge field. -/
def linkBond (L : ℕ) : Link L ↪ SquareBond L where
  toFun e := ⟨((squareLinks L).src e, (squareLinks L).dst e), by
    obtain ⟨⟨i, k⟩, d⟩ := e
    change toLex ((squareLinks L).src ((i, k), d)) < toLex ((squareLinks L).dst ((i, k), d)) ∧ _
    rw [Prod.Lex.toLex_lt_toLex, squareLatticeGraph_adj]
    unfold squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor
    fin_cases d <;> simp [squareLinks, Fin.lt_def]⟩
  inj' e e' h := by
    obtain ⟨⟨i, k⟩, d⟩ := e
    obtain ⟨⟨i', k'⟩, d'⟩ := e'
    have h1 : (i.castSucc, k.castSucc) = (i'.castSucc, k'.castSucc) := congrArg (fun x ↦ x.val.1) h
    obtain rfl := Fin.castSucc_injective _ (congrArg Prod.fst h1)
    obtain rfl := Fin.castSucc_injective _ (congrArg Prod.snd h1)
    have h2 : (if d = 0 then (i.succ, k.castSucc) else (i.castSucc, k.succ)) =
        if d' = 0 then (i.succ, k.castSucc) else (i.castSucc, k.succ) :=
      congrArg (fun x ↦ x.val.2) h
    have h3 : (i.succ, k.castSucc) ≠ (i.castSucc, k.succ) := fun h3 ↦ by
      simp [Fin.ext_iff] at h3
    have h4 : d = d' := by
      split_ifs at h2 with h5 h6 h6
      · rw [h5, h6]
      · exact (h3 h2).elim
      · exact (h3 h2.symm).elim
      · omega
    rw [h4]

variable {κ m : Type*}

/-- The configuration of the sites with the states `l` of the links and `S` of the vertices, and
with the idle factors in their idle states. -/
def joinConfig (o : κ) (μ₀ : m) (l : Link L → κ) (S : Vertex L → m) :
    Link L ⊕ Vertex L → κ × m :=
  Sum.elim (fun e ↦ (l e, μ₀)) fun v ↦ (o, S v)

/-- **The numbers of a network with other labels of the states of the vertices.** Let the injective
maps `x_v` label the occupied modes `S` of the vertex `v` by the modes `x_v(S)`. The tensors that
vanish on the modes that are not labels give the same numbers. -/
theorem mul_bondSum_extend {V E n n₁ : Type*} [Fintype V] [LinearOrder V] [Fintype E]
    [LinearOrder E] {Λ : Lattice V E} {β : E → Type*} [∀ e, Fintype (β e)]
    {x : V → Finset n → Finset n₁} (hx : ∀ v, Function.Injective (x v))
    (t : BondTensor Λ (fun _ ↦ n) β) {y : ℂ} {φ : (V → Finset n) → ℂ}
    (hφ : ∀ S, y * bondSum t S = φ S) (S' : V → Finset n₁) :
    y * bondSum (Λ := Λ) (n := fun _ ↦ n₁) (β := β) (fun v ↦ Function.extend (x v) (t v) 0) S' =
      Function.extend (fun (S : V → Finset n) v ↦ x v (S v)) φ 0 S' := by
  have hX : Function.Injective fun (S : V → Finset n) v ↦ x v (S v) := fun S S' h ↦
    funext fun v ↦ hx v (congrFun h v)
  by_cases h : ∃ S : V → Finset n, (fun v ↦ x v (S v)) = S'
  · obtain ⟨S, rfl⟩ := h
    rw [hX.extend_apply, ← hφ]
    simp only [bondSum, (hx _).extend_apply]
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, mul_eq_zero]
    obtain ⟨v, hv⟩ : ∃ v, ¬∃ s, x v s = S' v := by
      by_contra h0
      push Not at h0
      choose S hS using h0
      exact h ⟨S, funext hS⟩
    refine .inr (Finset.sum_eq_zero fun α _ ↦ Finset.prod_eq_zero (Finset.mem_univ v) ?_)
    change Function.extend (x v) (t v) 0 (S' v) _ = 0
    rw [Function.extend_apply' _ _ _ hv]
    rfl

section Network

variable {n : Type*} (o : κ) (μ₀ : Finset n) {st : Finset (κ × Finset n)} {d : ℕ}
  (j : ∀ v, ({x : Link L ⊕ Vertex L // siteVertex x = v} → ↥st) ↪ Fin d)

open scoped Classical in
/-- The label of a vertex with the occupied modes `s` for the states `l` of the links, if the states
of the sites there are among the states `st`. -/
def vertexLabel (l : Link L → κ) (v : Vertex L) (s : Finset n) : Option (Fin d) :=
  if h : ∀ x : {x : Link L ⊕ Vertex L // siteVertex x = v},
      joinConfig o μ₀ l (fun _ ↦ s) x.val ∈ st then some (j v fun x ↦ ⟨_, h x⟩) else none

variable {o μ₀ j}

theorem joinConfig_apply_of_siteVertex {l : Link L → κ} {S : Vertex L → Finset n} {v : Vertex L}
    (x : {x : Link L ⊕ Vertex L // siteVertex x = v}) :
    joinConfig o μ₀ l (fun _ ↦ S v) x.val = joinConfig o μ₀ l S x.val := by
  obtain ⟨x | w, rfl⟩ := x <;> rfl

/-- The label of a vertex depends on the states of its outgoing links only. -/
theorem vertexLabel_congr {l l' : Link L → κ} {v : Vertex L}
    (h : ∀ e, (squareLinks L).src e = v → l e = l' e) :
    vertexLabel o μ₀ j l v = vertexLabel o μ₀ j l' v := by
  funext s
  have h1 : (fun x : {x : Link L ⊕ Vertex L // siteVertex x = v} ↦
      joinConfig o μ₀ l (fun _ ↦ s) x.val) = fun x ↦ joinConfig o μ₀ l' (fun _ ↦ s) x.val := by
    funext ⟨x, hx⟩
    rcases x with e | w
    · change (l e, μ₀) = (l' e, μ₀)
      rw [h e hx]
    · rfl
  have h2 := fun x ↦ congrFun h1 x
  unfold vertexLabel
  by_cases h3 : ∀ x : {x : Link L ⊕ Vertex L // siteVertex x = v},
      joinConfig o μ₀ l (fun _ ↦ s) x.val ∈ st
  · rw [dite_eq_left h3, dite_eq_left fun x ↦ h2 x ▸ h3 x]
    exact congrArg some (congrArg _ (funext fun x ↦ Subtype.ext (h2 x)))
  · rw [dite_eq_right h3, dite_eq_right fun h4 ↦ h3 fun x ↦ h2 x ▸ h4 x]

/-- The contraction of the network is the value of the vector. -/
theorem smul_bondSum_vertexLabel {χ : EuclideanSpace ℂ (Config fun _ : Link L ⊕ Vertex L ↦ ↥st)}
    [LinearOrder (SquareBond L)]
    {P : Tensor (squareLatticeGraph (L + 1) (L + 1)) d} {y : ℂ}
    (hχ : embedVector j χ = y • pepsVector P) (l : Link L → κ) (S : Vertex L → Finset n) :
    y * bondSum (graphTensor P (n := fun _ ↦ n) (vertexLabel o μ₀ j l)) S =
      boxIncl (boxConfig fun _ : Link L ⊕ Vertex L ↦ st) χ (joinConfig o μ₀ l S) := by
  by_cases h : ∀ x, joinConfig o μ₀ l S x ∈ st
  · have h1 : ∀ v, vertexLabel o μ₀ j l v (S v) =
        some (embedConfig j (fun x ↦ (⟨joinConfig o μ₀ l S x, h x⟩ : ↥st)) v) := fun v ↦ by
      unfold vertexLabel
      have h4 : ∀ x : {x : Link L ⊕ Vertex L // siteVertex x = v},
          joinConfig o μ₀ l (fun _ ↦ S v) x.val ∈ st := fun x ↦ by
        rw [joinConfig_apply_of_siteVertex]
        exact h x.val
      rw [dite_eq_left h4]
      exact congrArg some (congrArg (j v) (funext fun x ↦
        Subtype.ext (joinConfig_apply_of_siteVertex x)))
    rw [bondSum_graphTensor P h1]
    have h2 := congrArg (fun φ ↦ φ (embedConfig j fun x ↦ (⟨joinConfig o μ₀ l S x, h x⟩ : ↥st))) hχ
    simp only [embedVector_apply] at h2
    have h3 := boxIncl_apply_self (boxConfig fun _ : Link L ⊕ Vertex L ↦ st) χ
      fun x ↦ ⟨joinConfig o μ₀ l S x, h x⟩
    exact (h3.trans h2).symm
  · rw [boxIncl_apply_of_notMem _ _ (mt mem_range_boxConfig.1 h)]
    push Not at h
    obtain ⟨x, hx⟩ := h
    have h1 : vertexLabel o μ₀ j l (siteVertex x) (S (siteVertex x)) = none := by
      unfold vertexLabel
      refine dite_eq_right fun h ↦ hx ?_
      have h2 := h ⟨x, rfl⟩
      rwa [joinConfig_apply_of_siteVertex] at h2
    rw [bondSum_graphTensor_eq_zero P h1, mul_zero]

/-- **The fermionic network of a network on the edges of the square** with parities on the links of
the gauge field. -/
theorem exists_fermionicNetwork_of_bondSum [Fintype n] [LinearOrder n] {Dm : SquareBond L → ℕ}
    {N : ℕ} (hN : ∀ e, Dm e ≤ 2 ^ N) (p : κ → ZMod 2) (r : Vertex L ↪ ℕ)
    (t : (Link L → κ) → BondTensor (squareBonds L) (fun _ ↦ n) fun e ↦ Fin (Dm e))
    (ht : ∀ l l' v, (∀ e, (squareLinks L).src e = v → l e = l' e) → t l v = t l' v)
    {y : ℂ} {φ : (Link L → κ) → (Vertex L → Finset n) → ℂ}
    (hφ : letI := squareBondOrder L; ∀ l S, y * bondSum (t l) S = φ l S)
    (hG : ∀ l S, φ l S ≠ 0 →
      ∀ v, ((S v).card : ZMod 2) = ∑ e ∈ (squareLinks L).crossing {v}, p (l e)) :
    letI := rankOrder r
    letI := squareBondOrder L
    ∃ T : (Link L → κ) → FermionicNetwork (squareBonds L) (fun _ ↦ n) (Fin (N + 1)),
      (∀ l l' v, (∀ e, (squareLinks L).src e = v → l e = l' e) → (T l).A v = (T l').A v) ∧
      (∀ l l', (T l).ω = (T l').ω) ∧
      ∀ l, y • (T l).projectedState 1 = ∑ S : Vertex L → Finset n,
        (pairSignValue (squareLinks L).interlacedPairs (fun e ↦ paritySign (p (l e))) * φ l S) •
          occupiedState (SquareBond L) (Fin (N + 1)) S := by
  let _ := rankOrder r
  let _ := squareBondOrder L
  have hsrc : ∀ e, (squareBonds L).src (linkBond L e) = (squareLinks L).src e := fun _ ↦ rfl
  have hdst : ∀ e, (squareBonds L).dst (linkBond L e) = (squareLinks L).dst e := fun _ ↦ rfl
  let q : (Link L → κ) → SquareBond L → ZMod 2 := fun l ↦
    Function.extend (linkBond L) (fun e ↦ p (l e)) 0
  let enc : ∀ e, ZMod 2 → Fin (Dm e) ↪ Finset (Fin (N + 1)) := fun e ↦ parityEncoding (hN e)
  refine ⟨fun l ↦ ofTensors (fermionTensor (squareBonds L) enc (q l) (t l))
    (isEvenTensor_fermionTensor (q l) (t l)), fun l l' v h ↦ ?_, fun _ _ ↦ rfl, fun l ↦ ?_⟩
  · have h1 : fermionTensor (squareBonds L) enc (q l) (t l) v =
        fermionTensor (squareBonds L) enc (q l') (t l') v := by
      refine fermionTensor_congr (fun e he ↦ ?_) (ht l l' v h)
      by_cases h2 : ∃ e₀, linkBond L e₀ = e
      · obtain ⟨e₀, rfl⟩ := h2
        simp only [q, (linkBond L).injective.extend_apply]
        rw [h e₀ he]
      · simp only [q, Function.extend_apply' _ _ _ h2]
    change tensorOp _ _ v = tensorOp _ _ v
    unfold tensorOp
    rw [h1]
  · rw [projectedState_fermionize (q l) (t l) fun e ↦ card_parityEncoding (hN e), Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [smul_smul]
    congr 1
    have h1 : ∀ v, (∑ a, if (squareBonds L).endVertex a = v then q l a.1 else 0) =
        ∑ e ∈ (squareLinks L).crossing {v}, p (l e) := fun v ↦
      sum_endVertex_extend (linkBond L) hsrc hdst (fun e ↦ p (l e)) v
    have h2 : pairSignValue (squareBonds L).interlacedPairs (fun e ↦ paritySign (q l e)) =
        pairSignValue (squareLinks L).interlacedPairs fun e ↦ paritySign (p (l e)) :=
      pairSignValue_extend (linkBond L) hsrc hdst fun e ↦ p (l e)
    simp_rw [h1]
    rw [h2]
    split_ifs with h3
    · rw [← hφ l S]
      ring
    · rw [mul_zero, eq_comm, mul_eq_zero]
      exact .inr (by_contra fun h4 ↦ h3 (hG l S h4))

/-- **The fermionic network of a network on the edges of the square** with parities on the links of
the gauge field (`LGT.YangMills.MatterSites.exists_fermionicNetwork_of_bondSum`), if the parities of
the links are those of the labels `x_v(S)` of the states of the vertices. The labels are the
occupied modes of the fermionic network. -/
theorem exists_labelledNetwork_of_bondSum {n₁ : Type*} [Fintype n] [Fintype n₁] [LinearOrder n₁]
    {x : Vertex L → Finset n → Finset n₁} (hx : ∀ v, Function.Injective (x v))
    {Dm : SquareBond L → ℕ} {N : ℕ} (hN : ∀ e, Dm e ≤ 2 ^ N) (p : κ → ZMod 2) (r : Vertex L ↪ ℕ)
    (t : (Link L → κ) → BondTensor (squareBonds L) (fun _ ↦ n) fun e ↦ Fin (Dm e))
    (ht : ∀ l l' v, (∀ e, (squareLinks L).src e = v → l e = l' e) → t l v = t l' v)
    {y : ℂ} {φ : (Link L → κ) → (Vertex L → Finset n) → ℂ}
    (hφ : letI := squareBondOrder L; ∀ l S, y * bondSum (t l) S = φ l S)
    (hG : ∀ l S, φ l S ≠ 0 →
      ∀ v, ((x v (S v)).card : ZMod 2) = ∑ e ∈ (squareLinks L).crossing {v}, p (l e)) :
    letI := rankOrder r
    letI := squareBondOrder L
    ∃ T : (Link L → κ) → FermionicNetwork (squareBonds L) (fun _ ↦ n₁) (Fin (N + 1)),
      (∀ l l' v, (∀ e, (squareLinks L).src e = v → l e = l' e) → (T l).A v = (T l').A v) ∧
      (∀ l l', (T l).ω = (T l').ω) ∧
      ∀ l, y • (T l).projectedState 1 = ∑ S : Vertex L → Finset n,
        (pairSignValue (squareLinks L).interlacedPairs (fun e ↦ paritySign (p (l e))) * φ l S) •
          occupiedState (SquareBond L) (Fin (N + 1)) fun v ↦ x v (S v) := by
  classical
  let X : (Vertex L → Finset n) → Vertex L → Finset n₁ := fun S v ↦ x v (S v)
  have hX : Function.Injective X := fun S S' h ↦ funext fun v ↦ hx v (congrFun h v)
  have hφ' : letI := squareBondOrder L; ∀ l S',
      y * bondSum (n := fun _ ↦ n₁) (Λ := squareBonds L) (β := fun e ↦ Fin (Dm e))
        (fun v ↦ Function.extend (x v) (t l v) 0) S' = Function.extend X (φ l) 0 S' :=
    let _ := squareBondOrder L
    fun l S' ↦ mul_bondSum_extend hx (t l) (hφ l) S'
  have hG' : ∀ l S', Function.extend X (φ l) 0 S' ≠ 0 →
      ∀ v, ((S' v).card : ZMod 2) = ∑ e ∈ (squareLinks L).crossing {v}, p (l e) := by
    intro l S' h
    by_cases h4 : ∃ S, X S = S'
    · obtain ⟨S, rfl⟩ := h4
      rw [hX.extend_apply] at h
      exact hG l S h
    · exact absurd (Function.extend_apply' _ _ _ h4) h
  obtain ⟨T, h1, h2, h3⟩ := exists_fermionicNetwork_of_bondSum (n := n₁) hN p r
    (fun l v ↦ Function.extend (x v) (t l v) 0) (fun l l' v h ↦ by rw [ht l l' v h]) hφ' hG'
  refine ⟨T, h1, h2, fun l ↦ (h3 l).trans (Fintype.sum_of_injective X hX _ _ (fun S' h ↦ ?_)
    fun S ↦ ?_).symm⟩
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, mul_zero, zero_smul]
  · rw [hX.extend_apply]

/-- **The fermionic network of a projected entangled pair state with parities on the links.** The
tensor of a vertex depends on the states of its outgoing links only, and the pairing of the
virtual modes does not depend on the states of the links. The states of a vertex are labelled by
the occupied modes `x_v(S)` of the network, whose number has the parity of the links at `v`. -/
theorem exists_fermionicNetwork {n₁ : Type*} [Fintype n] [Fintype n₁] [LinearOrder n₁]
    {x : Vertex L → Finset n → Finset n₁} (hx : ∀ v, Function.Injective (x v))
    {χ : EuclideanSpace ℂ (Config fun _ : Link L ⊕ Vertex L ↦ ↥st)}
    {P : Tensor (squareLatticeGraph (L + 1) (L + 1)) d} {y : ℂ}
    (hχ : embedVector j χ = y • pepsVector P) {N : ℕ} (hN : ∀ e, P.bondDim e ≤ 2 ^ N)
    (p : κ → ZMod 2)
    (hG : ∀ l S, boxIncl (boxConfig fun _ : Link L ⊕ Vertex L ↦ st) χ (joinConfig o μ₀ l S) ≠ 0 →
      ∀ v, ((x v (S v)).card : ZMod 2) = ∑ e ∈ (squareLinks L).crossing {v}, p (l e))
    (r : Vertex L ↪ ℕ) :
    letI := rankOrder r
    letI := squareBondOrder L
    ∃ T : (Link L → κ) → FermionicNetwork (squareBonds L) (fun _ ↦ n₁) (Fin (N + 1)),
      (∀ l l' v, (∀ e, (squareLinks L).src e = v → l e = l' e) → (T l).A v = (T l').A v) ∧
      (∀ l l', (T l).ω = (T l').ω) ∧
      ∀ l, y • (T l).projectedState 1 = ∑ S : Vertex L → Finset n,
        (pairSignValue (squareLinks L).interlacedPairs (fun e ↦ paritySign (p (l e))) *
          boxIncl (boxConfig fun _ : Link L ⊕ Vertex L ↦ st) χ (joinConfig o μ₀ l S)) •
            occupiedState (SquareBond L) (Fin (N + 1)) fun v ↦ x v (S v) := by
  refine exists_labelledNetwork_of_bondSum hx hN p r
    (fun l ↦ graphTensor P (n := fun _ ↦ n) (vertexLabel o μ₀ j l)) (fun l l' v h ↦ ?_)
    (let _ := squareBondOrder L; fun l S ↦ smul_bondSum_vertexLabel hχ l S) hG
  funext s η
  rw [graphTensor, graphTensor, vertexLabel_congr h]

end Network

end MatterSites

end YangMills

end LGT

end
