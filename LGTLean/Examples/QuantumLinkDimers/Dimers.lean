/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuantumLinkDimers.Defs

/-!
# The sector `(d, -d)` as a monomer-dimer model

In the sector `(d, -d)` of the quantum link model with matter, a link with flux `1/2` is called a
dimer. The Gauss law says that the dimers form a matching, that an even site is occupied if and
only if it has a dimer, and an odd site if and only if it has none (`gaussSector_eq_span`). A hop
of the matter creates or removes one dimer; the plaquette term turns two parallel dimers.

`Matter` lists what is needed of the matter: a state `ket b` for every matching `b`, on which the
hops act without signs, and which is multiplied by `s = ±1` when two dimers are turned. The action
of the Hamiltonian on these states then depends on the matter only through `s J`
(`hamiltonian_ket`).
-/

open Finset

noncomputable section

namespace LGT.QuantumLinkDimers

variable {V E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] (G : Graph V E P)

/-- No two dimers meet. -/
def Matching (b : E → Bool) : Prop :=
  ∀ l l', b l → b l' → G.ev l = G.ev l' ∨ G.od l = G.od l' → l = l'

/-- The site has a dimer. -/
def Covered (b : E → Bool) (x : V) : Prop := ∃ l, b l ∧ (G.ev l = x ∨ G.od l = x)

open Classical in
/-- The occupation of a site in the sector `(d, -d)`. -/
def occ (b : E → Bool) (x : V) : Prop := if G.even x then Covered G b x else ¬ Covered G b x

/-- The plaquette can be turned: the first and the third side have no dimer, the second and the
fourth have one. -/
def Turnable (b : E → Bool) (p : P) : Prop :=
  b (G.side p 0) = false ∧ b (G.side p 1) ∧ b (G.side p 2) = false ∧ b (G.side p 3)

/-- The plaquette can be turned back. -/
def Returnable (b : E → Bool) (p : P) : Prop :=
  b (G.side p 0) ∧ b (G.side p 1) = false ∧ b (G.side p 2) ∧ b (G.side p 3) = false

/-- The plaquette turned. -/
def turn (b : E → Bool) (p : P) : E → Bool :=
  Function.update (Function.update (Function.update (Function.update b (G.side p 3) false)
    (G.side p 2) true) (G.side p 1) false) (G.side p 0) true

/-- The plaquette turned back. -/
def turnBack (b : E → Bool) (p : P) : E → Bool :=
  Function.update (Function.update (Function.update (Function.update b (G.side p 0) false)
    (G.side p 1) true) (G.side p 2) false) (G.side p 3) true

open Classical in
/-- What is needed of the matter. -/
structure Matter {M : Type*} [AddCommGroup M] [Module ℂ M] (cr an : V → Module.End ℂ M)
    (s : ℂ) where
  /-- The state of the matter for given dimers. -/
  ket : (E → Bool) → M
  sq : s * s = 1
  number_sq : ∀ x v, cr x (an x (cr x (an x v))) = cr x (an x v)
  number_ket : ∀ b x, Matching G b → cr x (an x (ket b)) = if occ G b x then ket b else 0
  create : ∀ b l, Matching G b → b l = false → cr (G.ev l) (an (G.od l) (ket b)) =
    if Covered G b (G.ev l) ∨ Covered G b (G.od l) then 0 else ket (Function.update b l true)
  remove : ∀ b l, Matching G b → b l → cr (G.od l) (an (G.ev l) (ket b)) =
    ket (Function.update b l false)
  ket_turn : ∀ b p, Matching G b → Turnable G b p → ket (turn G b p) = s • ket b
  ket_turnBack : ∀ b p, Matching G b → Returnable G b p → ket (turnBack G b p) = s • ket b
  /-- The only states with the occupations of a matching are the multiples of its state. -/
  eq_smul_ket : ∀ b, Matching G b → ∀ v, (∀ x, cr x (an x v) = if occ G b x then v else 0) →
    ∃ z : ℂ, v = z • ket b
  ket_ne_zero : ∀ b, Matching G b → ket b ≠ 0

variable {G} {M : Type*} [AddCommGroup M] [Module ℂ M] {cr an : V → Module.End ℂ M} {s : ℂ}

/-- The state of fluxes and matter for given dimers. -/
def Matter.state (A : Matter G cr an s) (b : E → Bool) : Space E M := Finsupp.single b (A.ket b)

open Classical in
variable (G) in
/-- The occupation number. -/
def occN (b : E → Bool) (x : V) : ℂ := if occ G b x then 1 else 0

variable (G) in
/-- The diagonal part of the Hamiltonian. -/
def diagonal (t W : ℂ) (b : E → Bool) : ℂ :=
  t * ∑ l, flux l b * (occN G b (G.od l) - occN G b (G.ev l)) +
    (W - t) * ∑ l, (occN G b (G.ev l) - 1 / 2) * (occN G b (G.od l) - 1 / 2)

omit [Fintype E] [Fintype P] in
lemma Matter.number (A : Matter G cr an s) {b : E → Bool} (hb : Matching G b) (x : V) :
    cr x (an x (A.ket b)) = occN G b x • A.ket b := by
  rw [A.number_ket b x hb, occN]; split_ifs <;> simp

omit [Fintype E] [Fintype P] [DecidableEq E] in
lemma side_ne (p : P) : G.side p 0 ≠ G.side p 1 ∧ G.side p 0 ≠ G.side p 2 ∧
    G.side p 0 ≠ G.side p 3 ∧ G.side p 1 ≠ G.side p 2 ∧ G.side p 1 ≠ G.side p 3 ∧
    G.side p 2 ≠ G.side p 3 := by
  have h01 := G.side₀₁ p
  have h12 := G.side₁₂ p
  have h23 := G.side₂₃ p
  have h30 := G.side₃₀ p
  have he := G.ev_ne p
  have ho := G.od_ne p
  refine ⟨fun h ↦ he ?_, fun h ↦ he ?_, fun h ↦ ho ?_, fun h ↦ ho ?_, fun h ↦ he ?_, fun h ↦ he ?_⟩
  · rw [h, h12]
  · rw [h]
  · rw [h, h23]
  · rw [h01, h]
  · rw [← h12, h, h30]
  · rw [h, h30]

open Classical in
omit [Fintype E] [Fintype P] in
lemma Matter.hop_state (A : Matter G cr an s) {b : E → Bool} (hb : Matching G b) (l : E) :
    (onMatter (cr (G.ev l) * an (G.od l)) * raise l +
      onMatter (cr (G.od l) * an (G.ev l)) * lower l -
      onFlux (flux l) * onMatter (cr (G.od l) * an (G.od l) - cr (G.ev l) * an (G.ev l)) :
        Module.End ℂ (Space E M)) (A.state b) =
      (if b l then A.state (Function.update b l false) else
        if Covered G b (G.ev l) ∨ Covered G b (G.od l) then 0 else
          A.state (Function.update b l true)) -
        (flux l b * (occN G b (G.od l) - occN G b (G.ev l))) • A.state b := by
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, Matter.state,
    raise_single, lower_single, onMatter_single, onFlux_single, A.number hb, ← sub_smul]
  congr 1
  · by_cases h : b l
    · simp [h, A.remove b l hb h]
    · have h' : b l = false := by simpa using h
      simp only [h', Bool.false_eq_true, ite_false, onMatter_single, map_zero, add_zero,
        Module.End.mul_apply, A.create b l hb h']
      split_ifs <;> simp
  · rw [← Finsupp.smul_single, smul_smul]

omit [Fintype E] [Fintype P] in
lemma Matter.interaction_state (A : Matter G cr an s) {b : E → Bool} (hb : Matching G b) (l : E) :
    (onMatter ((cr (G.ev l) * an (G.ev l) - (1 / 2 : ℂ) • 1) *
      (cr (G.od l) * an (G.od l) - (1 / 2 : ℂ) • 1)) : Module.End ℂ (Space E M)) (A.state b) =
      ((occN G b (G.ev l) - 1 / 2) * (occN G b (G.od l) - 1 / 2)) • A.state b := by
  simp only [Matter.state, onMatter_single, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, map_smul, A.number hb, ← sub_smul,
    smul_smul]
  rw [← Finsupp.smul_single, mul_comm (occN G b (G.od l) - 1 / 2)]

open Classical in
omit [Fintype E] [Fintype P] in
lemma Matter.plaquette_state (A : Matter G cr an s) {b : E → Bool} (hb : Matching G b) (p : P) :
    (raise (G.side p 0) * lower (G.side p 1) * raise (G.side p 2) * lower (G.side p 3) +
      raise (G.side p 3) * lower (G.side p 2) * raise (G.side p 1) * lower (G.side p 0) :
        Module.End ℂ (Space E M)) (A.state b) =
      s • ((if Turnable G b p then A.state (turn G b p) else 0) +
        if Returnable G b p then A.state (turnBack G b p) else 0) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := side_ne (G := G) p
  have h1 : (raise (G.side p 0) * lower (G.side p 1) * raise (G.side p 2) * lower (G.side p 3) :
      Module.End ℂ (Space E M)) (A.state b) =
      if Turnable G b p then s • A.state (turn G b p) else 0 := by
    cases e0 : b (G.side p 0) <;> cases e1 : b (G.side p 1) <;> cases e2 : b (G.side p 2) <;>
      cases e3 : b (G.side p 3) <;>
      simp [Matter.state, Turnable, raise_single, lower_single, e0, e1, e2, e3, h01, h02, h03,
        h12, h13, h23, Function.update_of_ne]
    rw [A.ket_turn b p hb ⟨e0, e1, e2, e3⟩]; simp [turn, smul_smul, A.sq]
  have h2 : (raise (G.side p 3) * lower (G.side p 2) * raise (G.side p 1) * lower (G.side p 0) :
      Module.End ℂ (Space E M)) (A.state b) =
      if Returnable G b p then s • A.state (turnBack G b p) else 0 := by
    cases e0 : b (G.side p 0) <;> cases e1 : b (G.side p 1) <;> cases e2 : b (G.side p 2) <;>
      cases e3 : b (G.side p 3) <;>
      simp [Matter.state, Returnable, raise_single, lower_single, e0, e1, e2, e3, h01.symm,
        h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, Function.update_of_ne]
    rw [A.ket_turnBack b p hb ⟨e0, e1, e2, e3⟩]; simp [turnBack, smul_smul, A.sq]
  rw [LinearMap.add_apply, h1, h2, smul_add]
  split_ifs <;> simp

open Classical in
/-- **The Hamiltonian on the matchings**: it depends on the matter only through `s J`. -/
theorem Matter.hamiltonian_state (A : Matter G cr an s) (t W J : ℂ) {b : E → Bool}
    (hb : Matching G b) : hamiltonian G cr an t W J (A.state b) =
      -t • ∑ l, (if b l then A.state (Function.update b l false) else
        if Covered G b (G.ev l) ∨ Covered G b (G.od l) then 0 else
          A.state (Function.update b l true)) + diagonal G t W b • A.state b -
      (J * s) • ∑ p, ((if Turnable G b p then A.state (turn G b p) else 0) +
        if Returnable G b p then A.state (turnBack G b p) else 0) := by
  simp only [hamiltonian, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, A.hop_state hb, A.interaction_state hb, A.plaquette_state hb]
  rw [sum_sub_distrib, ← sum_smul, ← sum_smul, ← smul_sum, smul_smul, smul_smul, smul_sub,
    smul_smul, diagonal, add_smul]
  simp only [neg_mul, neg_smul]
  abel

end LGT.QuantumLinkDimers
