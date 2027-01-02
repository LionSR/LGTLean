/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeTwoKinds
import LGTLean.Examples.MatterRegimes
import LGTLean.Gauge.Lattices.HypercubicNeighbourCount
import LGTLean.Gauge.PathNodup

/-!
# Cells that are not good have a cube near them that is off, in every dimension

Histories of events of the theory in two fields on the torus `(ℤ/2ℓ)^d`, `d ≥ 2`, with slabs of
`2 r` steps. Each slab has two halves, and a cube in a half slab is confined, in the Higgs phase, or
off (`LGT.Hypercubic.IsOff`), for the path of the links and matter variables.

* `LGT.Hypercubic.hasRegime_of_inPhase`: a plaquette or link in a cube that is confined or in the
  Higgs phase is in the same regime.
* `LGT.Hypercubic.exists_off`: **if a cell is not good for some copies of valid histories, then in
  one of them there is a cube that is off**, which has a vertex in common with the cube of the cell
  and is at most three half slabs away.
-/

open Finset Function

noncomputable section

namespace LGT.Hypercubic

open GroupElement EventHistory Surface MatterVariables

variable {G : Type*} [Group G] {d ℓ r : ℕ} [NeZero ℓ] {hd : 2 ≤ d}

/-! ### The cube of a cell -/

/-- A cube with a given plaquette or link. -/
def cubeOf : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d → Fin d → ZMod (2 * ℓ) := Sum.elim Prod.fst Prod.fst

/-- The links around a plaquette. -/
theorem linkIn_of_mem_linkList {p : Square (2 * ℓ) d} {e : Link (2 * ℓ) d}
    (he : e ∈ (hypercubicSquares (2 * ℓ) d p).2.linkList) : LinkIn p.1 e := by
  have h1 : ∃ i, (squares (2 * ℓ) d).link p i = e := by
    have h2 : e ∈ (hypercubicSquares (2 * ℓ) d p).2.links := by
      rw [Lattice.Path.links_eq_toFinset_linkList, List.mem_toFinset]
      exact he
    obtain ⟨w, κ⟩ := e
    rcases mem_links_hypercubicSquares_iff.1 h2 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨1, rfl⟩]
  obtain ⟨i, rfl⟩ := h1
  exact linkIn_link ⟨rfl, rfl, fun _ _ _ ↦ near_self _⟩ i

theorem linkIn_cubeOf {c : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d} {e : Link (2 * ℓ) d}
    (he : e ∈ twoFieldSupp (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) c) :
    LinkIn (cubeOf c) e := by
  rcases c with p | e'
  · exact linkIn_of_mem_linkList he
  · obtain rfl : e = e' := he
    exact ⟨rfl, fun _ _ ↦ near_self _⟩

theorem vertexIn_cubeOf {c : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d} {v : Fin d → ZMod (2 * ℓ)}
    (hv : c ∈ cellsAt (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) v) :
    VertexIn (cubeOf c) v := by
  obtain ⟨e, he, rfl | rfl⟩ := hv
  exacts [vertexIn_src (linkIn_cubeOf he), vertexIn_dst (linkIn_cubeOf he)]

omit [NeZero ℓ] in
theorem linkList_ne_nil (p : Square (2 * ℓ) d) :
    (hypercubicSquares (2 * ℓ) d p).2.linkList ≠ [] := by
  simp [hypercubicSquares, hypercubicPlaquette]

/-! ### The phases of the cubes and the regimes of the cells -/

/-- The phase of a regime. -/
def phaseOf (κ : Bool) : Phase := bif κ then .higgs else .confined

theorem exists_phaseOf {b : Fin d → ZMod (2 * ℓ)}
    {s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G} (h : ¬ IsOff hd r b s) :
    ∃ κ, InPhase hd r (phaseOf κ) b s := by
  by_cases h1 : InPhase hd r .confined b s
  · exact ⟨false, h1⟩
  · exact ⟨true, by_contra fun h2 ↦ h ⟨h1, h2⟩⟩

theorem phaseOf_injective : Injective phaseOf := fun κ κ' h ↦ by
  cases κ <;> cases κ' <;> first | rfl | cases h

/-- **Cubes with a common vertex are in the same phase**, if both are confined or in the Higgs
phase. -/
theorem phaseOf_eq_space {κ κ' : Bool} {b b' : Fin d → ZMod (2 * ℓ)}
    {s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G} (h : InPhase hd r (phaseOf κ) b s)
    (h' : InPhase hd r (phaseOf κ') b' s) {v : Fin d → ZMod (2 * ℓ)} (hv : VertexIn b v)
    (hv' : VertexIn b' v) : κ = κ' := by
  have m := inr_mem_var (hd := hd).2 hv
  have m' := inr_mem_var (hd := hd).2 hv'
  have k := (eq_iff_phase h m).symm.trans (eq_iff_phase h' m')
  cases κ <;> cases κ' <;> first | rfl | simp [phaseOf, fixedVars, m, m'] at k

/-- **A plaquette or link of a cube is in the regime of the phase of the cube.** -/
theorem hasRegime_of_inPhase {κ : Bool} {U : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G}
    {c : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d} {n : ℕ}
    (h : InPhase hd r (phaseOf κ) (cubeOf c) fun j ↦ U (r * n + j)) :
    HasRegime (hypercubicSquares (2 * ℓ) d) r U c n κ := by
  have halign : ∀ e, LinkIn (cubeOf c) e → ∀ j ≤ r,
      (Holds (hypercubicSquares (2 * ℓ) d) (.inr e) (U (r * n + j)) ↔ phaseOf κ = .higgs) :=
    fun e he j hj ↦ (MatterVariables.aligned_iff e _).symm.trans (aligned_iff_phase h he hj)
  cases κ with
  | false =>
    refine ⟨fun e he h1 ↦ ?_, fun j hj ↦ ⟨?_, fun e he h1 ↦ ?_⟩⟩
    · have h2 := (eq_iff_phase h (inl_mem_var.2 (linkIn_cubeOf he))).1 h1
      exact notMem_empty _ h2
    · rcases c with p | e
      · intro h1
        have h2 := (flat_iff_phase h (p := p) ⟨rfl, rfl, fun _ _ _ ↦ near_self _⟩ hj).1
          ((flat_iff p _).2 ((MatterVariables.flatAt_iff _ p _).2 h1))
        exact h2 rfl
      · intro h1
        have h2 := (halign e ⟨rfl, fun _ _ ↦ near_self _⟩ j hj).1 h1
        cases h2
    · have h2 := (halign e (linkIn_cubeOf he) j hj).1 h1
      cases h2
  | true =>
    exact fun j hj ↦ ⟨fun e he ↦ (halign e (linkIn_cubeOf he) j hj).2 rfl, fun v hv ↦
      (h.1 j (Nat.zero_le j) hj).1 _ (inr_mem_var.2 (vertexIn_cubeOf hv))⟩

/-! ### Cells that are not good -/

/-- **A cell that is not good has a cube near it that is off**, in one of the copies. -/
theorem exists_off {ι : Type*} {N : ℕ} (hr : 0 < r)
    {x : ι → History (Link (2 * ℓ) d) (Fin d → ZMod (2 * ℓ))
      (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) G G (steps N r)}
    (hv : ∀ a, Valid (gaugeLines G (hypercubicTorus (2 * ℓ) d))
      (twoFieldSat (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d)) (x a))
    {c : (Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) × Fin (N + 1)}
    (hc : ¬ EventHistory.IsGoodCell (twoFieldGeometry G (hypercubicTorus (2 * ℓ) d)
      (hypercubicSquares (2 * ℓ) d) linkList_ne_nil) 1 IsNeutral x c) :
    ∃ (a : ι) (b : Fin d → ZMod (2 * ℓ)) (n : ℕ), (∃ v, VertexIn b v ∧ VertexIn (cubeOf c.1) v) ∧
      2 * (c.2 : ℕ) ≤ n + 2 ∧ n ≤ 2 * c.2 + 3 ∧ n < 2 * (N + 1) ∧
        IsOff hd r b fun j ↦ eventPath (hypercubicTorus (2 * ℓ) d) (x a) (r * n + j) := by
  by_contra! hno
  refine hc fun a ↦ ?_
  obtain ⟨c, t⟩ := c
  set U := eventPath (hypercubicTorus (2 * ℓ) d) (x a) with hU
  have hcorner : ∀ b : Fin d → ZMod (2 * ℓ), VertexIn b b := fun b _ ↦ near_self _
  have hph : ∀ (b : Fin d → ZMod (2 * ℓ)) (n : ℕ), (∃ v, VertexIn b v ∧ VertexIn (cubeOf c) v) →
      2 * (t : ℕ) ≤ n + 2 → n ≤ 2 * t + 3 → n < 2 * (N + 1) →
        ∃ κ, InPhase hd r (phaseOf κ) b fun j ↦ U (r * n + j) := fun b n h1 h2 h3 h4 ↦
    exists_phaseOf (hno a b n h1 h2 h3 h4)
  have hself : ∃ v, VertexIn (cubeOf c) v ∧ VertexIn (cubeOf c) v := ⟨_, hcorner _, hcorner _⟩
  have hsucc : ∀ {b : Fin d → ZMod (2 * ℓ)} {n : ℕ} {κ κ' : Bool},
      (InPhase hd r (phaseOf κ) b fun j ↦ U (r * n + j)) →
        (InPhase hd r (phaseOf κ') b fun j ↦ U (r * (n + 1) + j)) → κ = κ' := fun h h' ↦
    phaseOf_injective (phase_eq_time h h' (by simp only [mul_add, mul_one, add_zero]))
  -- the phase in the slab of the cell
  have ht := t.isLt
  obtain ⟨κ, h0⟩ := hph (cubeOf c) (2 * t) hself (by omega) (by omega) (by omega)
  obtain ⟨κ₁, h1⟩ := hph (cubeOf c) (2 * t + 1) hself (by omega) (by omega) (by omega)
  obtain rfl := hsucc h0 h1
  have hk := isKind_of_hasRegime linkList_ne_nil hr (hv a) (Nat.le_of_lt_succ ht) (c := c) (κ := κ)
    fun b ↦ by
      cases b
      exacts [hasRegime_of_inPhase h0, hasRegime_of_inPhase h1]
  refine ⟨⟨κ, hk⟩, ?_⟩
  rintro ⟨c', t'⟩ ⟨⟨v, hcv, hcv'⟩, hu1, hu2⟩ κ₂ κ₃ hk2 hk3
  have hcom : ∃ v, VertexIn (cubeOf c') v ∧ VertexIn (cubeOf c) v :=
    ⟨v, vertexIn_cubeOf hcv', vertexIn_cubeOf hcv⟩
  have ht' := t'.isLt
  dsimp only at hu1 hu2 hk2 hk3
  obtain ⟨κ', h2⟩ := hph (cubeOf c') (2 * t') hcom (by omega) (by omega) (by omega)
  obtain ⟨κ₄, h3⟩ := hph (cubeOf c') (2 * t' + 1) hcom (by omega) (by omega) (by omega)
  obtain rfl := hsucc h2 h3
  have hk' := isKind_of_hasRegime linkList_ne_nil hr (hv a) (Nat.le_of_lt_succ ht') (c := c')
    (κ := κ') fun b ↦ by
      cases b
      exacts [hasRegime_of_inPhase h2, hasRegime_of_inPhase h3]
  -- the cube of the first cell in the slab of the second one
  have key : ∀ κ₅, (InPhase hd r (phaseOf κ₅) (cubeOf c) fun j ↦ U (r * (2 * t') + j)) → κ₅ = κ :=
    fun κ₅ h5 ↦ by
      rcases (by omega : (t' : ℕ) = t ∨ (t' : ℕ) = t + 1 ∨ (t : ℕ) = t' + 1) with h6 | h6 | h6
      · rw [h6] at h5
        exact phaseOf_eq_space h5 h0 (hcorner _) (hcorner _)
      · rw [h6] at h5
        exact (hsucc h1 h5).symm
      · obtain ⟨κ₆, h7⟩ := hph (cubeOf c) (2 * t' + 1) hself (by omega) (by omega) (by omega)
        rw [h6] at h0
        exact (hsucc h5 h7).trans (hsucc h7 h0)
  obtain ⟨κ₅, h5⟩ := hph (cubeOf c) (2 * t') hself (by omega) (by omega) (by omega)
  have h6 := key κ₅ h5
  have h7 := phaseOf_eq_space h2 h5 (vertexIn_cubeOf hcv') (vertexIn_cubeOf hcv)
  calc κ₂ = κ := IsKind.unique _ _ _ hk2 hk
    _ = κ' := (h7.trans h6).symm
    _ = κ₃ := IsKind.unique _ _ _ hk' hk3

end LGT.Hypercubic

end
