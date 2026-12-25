/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.Support
import TNLean.PEPS.Tensor.Network.Defs

/-!
# An operator on a site and its neighbors, applied to a projected entangled pair state

Let `M` be an operator on a site `h` of a graph and on a set `N` of neighbors of `h`. The image
under `M` of the vector of a projected entangled pair state with `d` states at a site is again the
vector of one, and **the bond dimensions change on the edges between `h` and `N` only, where they
are multiplied by `d²`** (`LGT.PEPS.exists_tensor_mulVec`).

*Proof.* The operator is expanded in the matrix units of the sites in `N`. The label of a matrix
unit, a pair of states, is carried by the edge to `h`.

The statement mentions no gauge theory and belongs in TNLean.
-/

open Matrix ManyBody TNLean.PEPS

noncomputable section

namespace LGT

namespace PEPS

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} {d : ℕ}

/-- An edge between `h` and a site of `N`. -/
def IsSpoke (h : V) (N : Finset V) (e : Edge G) : Prop :=
  (e.val.1 = h ∧ e.val.2 ∈ N) ∨ (e.val.2 = h ∧ e.val.1 ∈ N)

instance (h : V) (N : Finset V) : DecidablePred (IsSpoke (G := G) h N) := fun e ↦ by
  unfold IsSpoke
  infer_instance

/-- The factor of the bond dimension. -/
def spokeDim (d : ℕ) (h : V) (N : Finset V) (e : Edge G) : ℕ := if IsSpoke h N e then d * d else 1

theorem spokeDim_of_isSpoke {h : V} {N : Finset V} {e : Edge G} (he : IsSpoke h N e) :
    spokeDim d h N e = d * d := ite_eq_left he

theorem spokeDim_of_not_isSpoke {h : V} {N : Finset V} {e : Edge G} (he : ¬IsSpoke h N e) :
    spokeDim d h N e = 1 := ite_eq_right he

theorem spokeDim_pos [NeZero d] (h : V) (N : Finset V) (e : Edge G) : 0 < spokeDim d h N e := by
  unfold spokeDim
  split_ifs
  · exact Nat.mul_pos (NeZero.pos d) (NeZero.pos d)
  · exact one_pos

/-- The pair of states that a label stands for. -/
def spokeLabel [NeZero d] {h : V} {N : Finset V} {e : Edge G} (i : Fin (spokeDim d h N e)) :
    Fin d × Fin d :=
  if he : IsSpoke h N e then finProdFinEquiv.symm (i.cast (ite_eq_left he)) else (0, 0)

/-- The label of a pair of states. -/
def spokeCode [NeZero d] {h : V} {N : Finset V} {e : Edge G} (x : Fin d × Fin d) :
    Fin (spokeDim d h N e) :=
  if he : IsSpoke h N e then (finProdFinEquiv x).cast (ite_eq_left he).symm
    else ⟨0, spokeDim_pos h N e⟩

theorem spokeLabel_spokeCode [NeZero d] {h : V} {N : Finset V} {e : Edge G} (he : IsSpoke h N e)
    (x : Fin d × Fin d) : spokeLabel (spokeCode x : Fin (spokeDim d h N e)) = x := by
  unfold spokeLabel spokeCode
  rw [dite_eq_left he, dite_eq_left he]
  exact finProdFinEquiv.symm_apply_apply x

theorem spokeCode_spokeLabel [NeZero d] {h : V} {N : Finset V} {e : Edge G}
    (i : Fin (spokeDim d h N e)) : spokeCode (spokeLabel i) = i := by
  by_cases he : IsSpoke h N e
  · unfold spokeLabel spokeCode
    rw [dite_eq_left he, dite_eq_left he]
    have h1 := finProdFinEquiv.apply_symm_apply (i.cast (ite_eq_left he))
    rw [h1]
    rfl
  · have h1 : spokeDim d h N e = 1 := ite_eq_right he
    exact Fin.ext (by
      have := i.isLt
      have := (spokeCode (spokeLabel i) : Fin (spokeDim d h N e)).isLt
      omega)

/-- The edge between two neighbors, at one of them. -/
def spokeLeft {h w : V} (hw : G.Adj h w) : IncidentEdge G h :=
  ⟨Edge.ofAdj hw, by rcases Edge.ofAdj_endpoints hw with ⟨h1, -⟩ | ⟨-, h1⟩ <;> simp [h1]⟩

/-- The edge between two neighbors, at the other one. -/
def spokeRight {h w : V} (hw : G.Adj h w) : IncidentEdge G w :=
  ⟨Edge.ofAdj hw, by rcases Edge.ofAdj_endpoints hw with ⟨-, h1⟩ | ⟨h1, -⟩ <;> simp [h1]⟩

theorem isSpoke_ofAdj {h w : V} {N : Finset V} (hw : G.Adj h w) (hN : w ∈ N) :
    IsSpoke h N (Edge.ofAdj hw) := by
  rcases Edge.ofAdj_endpoints hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by rw [h2]; exact hN⟩
  · exact Or.inr ⟨h2, by rw [h1]; exact hN⟩

/-- The end of an edge that is not `h`. -/
def farEnd (h : V) (e : Edge G) : V := if e.val.1 = h then e.val.2 else e.val.1

theorem farEnd_ofAdj {h w : V} (hw : G.Adj h w) : farEnd h (Edge.ofAdj hw) = w := by
  unfold farEnd
  rcases Edge.ofAdj_endpoints hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, h2]
  · rw [ite_eq_right (by rw [h1]; exact hw.ne'), h1]

theorem exists_ofAdj_eq_of_isSpoke {h : V} {N : Finset V} {e : Edge G} (he : IsSpoke h N e) :
    ∃ (w : V) (_ : w ∈ N) (hw : G.Adj h w), Edge.ofAdj hw = e := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨e.val.2, h2, h1 ▸ e.property.2, Edge.ofAdj_eq_of_endpoints _ e (Or.inl ⟨h1.symm, rfl⟩)⟩
  · exact ⟨e.val.1, h2, h1 ▸ e.property.2.symm,
      Edge.ofAdj_eq_of_endpoints _ e (Or.inr ⟨h1.symm, rfl⟩)⟩

section Apply

variable [Fintype V] [DecidableRel G.Adj] [NeZero d] (h : V) (N : Finset V)
  (hN : ∀ w ∈ N, G.Adj h w) (M : Matrix (V → Fin d) (V → Fin d) ℂ)

/-- The part of the operator at a site, for given labels of the edges at this site, acting on a
vector `a` of the site. -/
def localPart (w : V) (l : ∀ ie : IncidentEdge G w, Fin (spokeDim d h N ie.val)) (a : Fin d → ℂ)
    (s : Fin d) : ℂ :=
  if hw : w = h then
    ∑ t, M (fun u ↦ if u = h then s else if hu : u ∈ N then
        (spokeLabel (l (hw ▸ spokeLeft (hN u hu)))).1 else 0)
      (fun u ↦ if u = h then t else if hu : u ∈ N then
        (spokeLabel (l (hw ▸ spokeLeft (hN u hu)))).2 else 0) * a t
  else if hw : w ∈ N then
    if (spokeLabel (l (spokeRight (hN w hw)))).1 = s then
      a (spokeLabel (l (spokeRight (hN w hw)))).2 else 0
  else a s

/-- The configuration that the labels of the edges stand for. -/
def labelConfig (s : V → Fin d) (l : ∀ e : Edge G, Fin (spokeDim d h N e)) (t : Fin d) (w : V) :
    Fin d :=
  if w = h then t else if hw : w ∈ N then (spokeLabel (l (Edge.ofAdj (hN w hw)))).2 else s w

variable {M}

omit [DecidableRel G.Adj] in
theorem prod_localPart (hM : M ∈ supportedOperators (fun _ : V ↦ Fin d) (insert h N))
    (a : V → Fin d → ℂ) (s : V → Fin d) (l : ∀ e : Edge G, Fin (spokeDim d h N e)) :
    ∏ w, localPart h N hN M w (fun ie ↦ l ie.val) (a w) (s w) =
      ∑ t, if ∀ w, ∀ hw : w ∈ N, (spokeLabel (l (Edge.ofAdj (hN w hw)))).1 = s w then
        M s (labelConfig h N hN s l t) * ∏ w, a w (labelConfig h N hN s l t w) else 0 := by
  classical
  have hhN : h ∉ N := fun hh ↦ (hN h hh).ne rfl
  have hne (w : V) (hw : w ∈ N) : w ≠ h := fun hh ↦ hhN (hh ▸ hw)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ h)]
  by_cases hc : ∀ w, ∀ hw : w ∈ N, (spokeLabel (l (Edge.ofAdj (hN w hw)))).1 = s w
  · rw [Finset.sum_congr rfl fun t _ ↦ ite_eq_left hc]
    have h1 (t : Fin d) : ∏ w ∈ Finset.univ.erase h,
        localPart h N hN M w (fun ie ↦ l ie.val) (a w) (s w) =
          ∏ w ∈ Finset.univ.erase h, a w (labelConfig h N hN s l t w) := by
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hwh := Finset.ne_of_mem_erase hw
      unfold localPart labelConfig
      rw [dite_eq_right hwh, ite_eq_right hwh]
      by_cases hwN : w ∈ N
      · rw [dite_eq_left hwN, dite_eq_left hwN]
        exact ite_eq_left (hc w hwN)
      · rw [dite_eq_right hwN, dite_eq_right hwN]
    unfold localPart
    rw [dite_eq_left rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change _ * ∏ w ∈ Finset.univ.erase h, localPart h N hN M w (fun ie ↦ l ie.val) (a w) (s w) = _
    rw [h1 t, ← Finset.mul_prod_erase _ _ (Finset.mem_univ h), ← mul_assoc]
    congr 1
    have h2 : labelConfig h N hN s l t h = t := by simp [labelConfig]
    rw [h2]
    congr 1
    refine hM.2 _ _ _ _ (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun u hu ↦ ?_) fun u hu ↦ ?_
    · by_cases huh : u = h
      · subst huh; simp
      · have huN := (Finset.mem_insert.1 hu).resolve_left huh
        simp only [huh, huN, ite_false, dite_true]
        exact hc u huN
    · by_cases huh : u = h
      · subst huh; simp [labelConfig]
      · have huN := (Finset.mem_insert.1 hu).resolve_left huh
        simp only [labelConfig, huh, huN, ite_false, dite_true]
        rfl
    · have := not_or.1 (mt Finset.mem_insert.2 hu)
      simp [this.1, this.2]
    · have := not_or.1 (mt Finset.mem_insert.2 hu)
      simp [labelConfig, this.1, this.2]
  · rw [Finset.sum_congr rfl fun t _ ↦ ite_eq_right hc, Finset.sum_const_zero]
    push Not at hc
    obtain ⟨w, hw, hne'⟩ := hc
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
      (Finset.mem_erase.2 ⟨hne w hw, Finset.mem_univ w⟩) ?_)
    unfold localPart
    rw [dite_eq_right (hne w hw), dite_eq_left hw]
    exact ite_eq_right hne'

/-- **The operator is the sum over the labels of the products of its parts.** -/
theorem sum_prod_localPart (hM : M ∈ supportedOperators (fun _ : V ↦ Fin d) (insert h N))
    (a : V → Fin d → ℂ) (s : V → Fin d) :
    ∑ l : ∀ e : Edge G, Fin (spokeDim d h N e),
        ∏ w, localPart h N hN M w (fun ie ↦ l ie.val) (a w) (s w) =
      ∑ s', M s s' * ∏ w, a w (s' w) := by
  classical
  have hhN : h ∉ N := fun hh ↦ (hN h hh).ne rfl
  have hne (w : V) (hw : w ∈ N) : w ≠ h := fun hh ↦ hhN (hh ▸ hw)
  simp only [prod_localPart h N hN hM]
  rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
  have h1 : ∑ s', M s s' * ∏ w, a w (s' w) =
      ∑ s' with ∀ w ∉ insert h N, s w = s' w, M s s' * ∏ w, a w (s' w) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    split_ifs with hs
    · rfl
    · push Not at hs
      rw [hM.1 s s' hs, zero_mul]
  rw [h1]
  refine Finset.sum_nbij' (fun p ↦ labelConfig h N hN s p.1 p.2)
    (fun s' ↦ (fun e ↦ spokeCode (s (farEnd h e), s' (farEnd h e)), s' h)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨l, t⟩ -
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩
    have := not_or.1 (mt Finset.mem_insert.2 hw)
    simp [labelConfig, this.1, this.2]
  · intro s' _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩
    dsimp only
    rw [spokeLabel_spokeCode (isSpoke_ofAdj (hN w hw) hw), farEnd_ofAdj]
  · rintro ⟨l, t⟩ hl
    have hc := (Finset.mem_filter.1 hl).2
    dsimp only at hc ⊢
    refine Prod.ext (funext fun e ↦ ?_) (by simp [labelConfig])
    dsimp only
    by_cases he : IsSpoke h N e
    · obtain ⟨w, hw, hhw, rfl⟩ := exists_ofAdj_eq_of_isSpoke he
      rw [farEnd_ofAdj, ← hc w hw]
      have h2 : labelConfig h N hN s l t w = (spokeLabel (l (Edge.ofAdj (hN w hw)))).2 := by
        simp [labelConfig, hne w hw, hw]
      rw [h2]
      exact spokeCode_spokeLabel _
    · have h2 : spokeDim d h N e = 1 := ite_eq_right he
      refine Fin.ext ?_
      have := (l e).isLt
      have := (spokeCode (s (farEnd h e), labelConfig h N hN s l t (farEnd h e)) :
        Fin (spokeDim d h N e)).isLt
      omega
  · intro s' hs'
    have hc := (Finset.mem_filter.1 hs').2
    funext w
    dsimp only
    unfold labelConfig
    by_cases hwh : w = h
    · rw [ite_eq_left hwh, hwh]
    · rw [ite_eq_right hwh]
      by_cases hwN : w ∈ N
      · rw [dite_eq_left hwN, spokeLabel_spokeCode (isSpoke_ofAdj (hN w hwN) hwN), farEnd_ofAdj]
      · rw [dite_eq_right hwN]
        exact hc w fun h2 ↦ (Finset.mem_insert.1 h2).elim hwh hwN
  · exact fun _ _ ↦ rfl

include hN in
/-- **An operator on a site and some of its neighbors, applied to a projected entangled pair
state.** Let `M` act on `h` and on a set `N` of neighbors of `h`. For every tensor `A` there is a
tensor `B` whose bond dimensions are those of `A`, times `d²` on the edges between `h` and `N`, and
whose vector is the image under `M` of the vector of `A`. -/
theorem exists_tensor_mulVec (hM : M ∈ supportedOperators (fun _ : V ↦ Fin d) (insert h N))
    (A : Tensor G d) :
    ∃ B : Tensor G d, (∀ e, B.bondDim e = A.bondDim e * spokeDim d h N e) ∧
      stateCoeff B = M *ᵥ stateCoeff A := by
  classical
  refine ⟨{ bondDim := fun e ↦ A.bondDim e * spokeDim d h N e
            component := fun w η s ↦ localPart h N hN M w
              (fun ie ↦ (finProdFinEquiv.symm (η ie)).2)
              (A.component w fun ie ↦ (finProdFinEquiv.symm (η ie)).1) s }, fun e ↦ rfl, ?_⟩
  funext s
  let E : (∀ e : Edge G, Fin (A.bondDim e * spokeDim d h N e)) ≃
      (∀ e : Edge G, Fin (A.bondDim e)) × (∀ e : Edge G, Fin (spokeDim d h N e)) :=
    (Equiv.piCongrRight fun _ ↦ finProdFinEquiv.symm).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have h1 : (M *ᵥ stateCoeff A) s = ∑ η : VirtualConfig A, ∑ s', M s s' *
      ∏ w, A.component w (fun ie ↦ η ie.val) (s' w) := by
    rw [Finset.sum_comm, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [stateCoeff, Finset.mul_sum]
  let F : (∀ e : Edge G, Fin (A.bondDim e)) × (∀ e : Edge G, Fin (spokeDim d h N e)) → ℂ :=
    fun p ↦ ∏ w, localPart h N hN M w (fun ie ↦ p.2 ie.val)
      (A.component w fun ie ↦ p.1 ie.val) (s w)
  have h2 : ∑ η, F (E η) = ∑ p, F p := E.sum_comp F
  have h3 : ∑ p, F p = ∑ η : VirtualConfig A, ∑ s', M s s' *
      ∏ w, A.component w (fun ie ↦ η ie.val) (s' w) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun η _ ↦
      sum_prod_localPart h N hN hM (fun w ↦ A.component w fun ie ↦ η ie.val) s
  rw [h1, ← h3, ← h2]
  rfl

end Apply

end PEPS

end LGT

end
