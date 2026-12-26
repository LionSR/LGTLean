/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PauliCircuit

/-!
# The variance of the gradient for the circuit GI at fixed depth: the ladder

arXiv:2507.19203v4 studies the `ℤ₂` gauge theory with staggered matter on a ladder with two legs and
`P` plaquettes. For its gauge-invariant circuit GI with `L` layers the variance of the derivative of
the energy with respect to the angle of a plaquette gate is at least `μ² 8 ^ (-L)`, for every number
`P` of plaquettes (`LGT.Z2Ladder.variance_ladder_ge`). The bound does not depend on the size.

**The setting.** The gates are `exp (-i θ P / 2)`, one for each of the strings `X Z Y`, `Y Z X`
(with the Jordan–Wigner string `Z` on the site between the ends of a horizontal bond), `Z Z Z Z`,
`Z` and `X` (`article.tex`, lines 347–348 and the figure of the circuits); a layer contains each
of them once and is repeated `L` times (line 325); the links start in the state `|+⟩` (line 334);
the cost is the energy (line 386). The theorem holds for every order of the gates in a layer,
every occupation of the sites in the initial state and all values of the parameters of the
Hamiltonian. The source does not
state the distribution of the angles; here they are independent and uniform on `[0, 2 π]`, which is
consistent with its data. The penalty terms of the source are constant on a sector of the Gauss law,
which GI preserves, and are left out.

On a horizontal bond the source prints the gates `X Z Z Y` and `Y Z Z X`, while its Jordan–Wigner
transformation gives `X Z Z X` and `Y Z Z Y` for the hopping term of the Hamiltonian. The gates are
taken as printed. The bound does not depend on this, since only the `Z` on the link enters.

The title of the source claims that the circuit is free of barren plateaus, and the evidence is
numerical. The bound proves this at every fixed depth for the plaquette angles. It does not hold for
deep circuits: see `docs/conjectures/z2_circuit_variance.md`.
-/

open Matrix ManyBody ManyBody.PauliVector ManyBody.FormTwo ProbabilityTheory

noncomputable section

namespace LGT.Z2Ladder

variable {P : ℕ}

/-- The sites `(x, y)` of the ladder, with `y = 0, 1` for the lower and the upper leg. -/
abbrev Site (P : ℕ) : Type := Fin (P + 1) × Fin 2

/-- The links: the rung at `x`, and the horizontal link from `(x, y)` to `(x + 1, y)`. -/
abbrev Link (P : ℕ) : Type := Fin (P + 1) ⊕ (Fin P × Fin 2)

/-- The qubits. -/
abbrev LadderQubit (P : ℕ) : Type := Site P ⊕ Link P

/-- The first end of a link. -/
def Link.fst : Link P → Site P
  | .inl x => (x, 0)
  | .inr (x, y) => (x.castSucc, y)

/-- The second end of a link. -/
def Link.snd : Link P → Site P
  | .inl x => (x, 1)
  | .inr (x, y) => (x.succ, y)

/-- The Jordan–Wigner string: `Z` on the site between the two ends, in the order
`(0,0), (0,1), (1,0), (1,1), …` of the sites (`article.tex`, caption of the figure of the ladder and
line 215). -/
def Link.string : Link P → PauliVector (LadderQubit P)
  | .inl _ => 0
  | .inr (x, y) => Pi.single (Sum.inl (if y = 0 then (x.castSucc, 1) else (x.succ, 0))) pZ

/-- The Pauli matrix `Z` on a site. -/
def siteZ (s : Site P) : PauliVector (LadderQubit P) := Pi.single (Sum.inl s) pZ

/-- The Pauli matrix `X` on a link. -/
def linkX (e : Link P) : PauliVector (LadderQubit P) := Pi.single (Sum.inr e) pX

/-- The hopping string with the Pauli matrices `p` and `q` on the ends of a link. -/
def hop (p q : ZMod 2 × ZMod 2) (e : Link P) : PauliVector (LadderQubit P) :=
  Pi.single (Sum.inl e.fst) p + e.string + Pi.single (Sum.inr e) pZ + Pi.single (Sum.inl e.snd) q

/-- The links of a plaquette. -/
def plaquetteLinks (x : Fin P) : Finset (Link P) :=
  {.inl x.castSucc, .inl x.succ, .inr (x, 0), .inr (x, 1)}

/-- The plaquette string `Z Z Z Z`. -/
def plaquette (x : Fin P) : PauliVector (LadderQubit P) :=
  Sum.elim (fun _ ↦ 0) fun e ↦ if e ∈ plaquetteLinks x then pZ else 0

/-- The gates in a layer of the circuit GI: two hopping gates for each link, and a gate for each
plaquette, each site and each link. -/
abbrev Gate (P : ℕ) : Type := (Link P ⊕ Link P) ⊕ (Fin P ⊕ (Site P ⊕ Link P))

/-- The Pauli strings of the gates. -/
def gateString : Gate P → PauliVector (LadderQubit P)
  | .inl (.inl e) => hop pX pY e
  | .inl (.inr e) => hop pY pX e
  | .inr (.inl x) => plaquette x
  | .inr (.inr (.inl s)) => siteZ s
  | .inr (.inr (.inr e)) => linkX e

/-- The terms of the Hamiltonian. -/
abbrev Term (P : ℕ) : Type := Link P ⊕ (Fin P ⊕ ((Link P ⊕ Link P) ⊕ (Site P ⊕ Site P)))

/-- The two strings of the hopping term: `Y Z X` and `X Z Y` on a rung, `X Z Z X` and `Y Z Z Y` on a
horizontal link. -/
def hopString (a : Bool) : Link P → PauliVector (LadderQubit P)
  | .inl x => if a then hop pY pX (.inl x) else hop pX pY (.inl x)
  | .inr e => if a then hop pX pX (.inr e) else hop pY pY (.inr e)

/-- The strings of the terms. -/
def termString : Term P → PauliVector (LadderQubit P)
  | .inl e => linkX e
  | .inr (.inl x) => plaquette x
  | .inr (.inr (.inl (.inl e))) => hopString true e
  | .inr (.inr (.inl (.inr e))) => hopString false e
  | .inr (.inr (.inr (.inl s))) => siteZ s
  | .inr (.inr (.inr (.inr _))) => 0

/-- The coefficients of the terms. -/
def termCoef (t M μ : ℝ) : Term P → ℝ
  | .inl _ => -μ
  | .inr (.inl _) => -1
  | .inr (.inr (.inl (.inl _))) => t / 2
  | .inr (.inr (.inl (.inr (.inl _)))) => -(t / 2)
  | .inr (.inr (.inl (.inr (.inr _)))) => t / 2
  | .inr (.inr (.inr (.inl s))) => (-1) ^ (s.1.val + s.2.val) * (M / 2)
  | .inr (.inr (.inr (.inr s))) => (-1) ^ (s.1.val + s.2.val) * (M / 2)

/-- **The Hamiltonian on the ladder** (arXiv:2507.19203v4, `article.tex`, equations at lines 156 and
171), after the Jordan–Wigner transformation of line 215:
`-μ ∑ X - ∑ Z Z Z Z + t ∑ (φ† Z φ + h.c.) + M ∑ (-1)^(x+y) φ† φ`. The hopping term is
`(Y Z X - X Z Y) / 2` on a rung and `(X Z Z X + Y Z Z Y) / 2` on a horizontal link, and
`φ† φ = (1 + Z) / 2`. The parameters `t` and `M` are `J` and `m` in the source. -/
def hamiltonian (P : ℕ) (t M μ : ℝ) :
    Matrix (LadderQubit P → ZMod 2) (LadderQubit P → ZMod 2) ℂ :=
  ∑ i : Term P, (termCoef t M μ i : ℂ) • pauliString (termString i)

theorem string_link (e e' : Link P) : e.string (Sum.inr e') = 0 := by
  rcases e with x | ⟨x, y⟩ <;> simp [Link.string]

theorem hop_link (p q : ZMod 2 × ZMod 2) (e e' : Link P) :
    hop p q e (Sum.inr e') = if e' = e then pZ else 0 := by
  rw [hop, Pi.add_apply, Pi.add_apply, Pi.add_apply, string_link]
  simp [Pi.single_apply]

/-- The form with `X` on a link detects `Z` on this link. -/
theorem B_linkX (v : PauliVector (LadderQubit P)) (e : Link P) :
    (form (LadderQubit P)).B v (linkX e) = (v (Sum.inr e)).2 := by
  rw [linkX, B_single, form₁]; simp

theorem B_linkX_gate (e : Link P) (g : Gate P) :
    (form (LadderQubit P)).B (linkX e) (gateString g) =
      match g with
      | .inl (.inl e') => if e = e' then 1 else 0
      | .inl (.inr e') => if e = e' then 1 else 0
      | .inr (.inl x) => if e ∈ plaquetteLinks x then 1 else 0
      | .inr (.inr _) => 0 := by
  rw [FormTwo.B_comm, B_linkX]
  rcases g with (e' | e') | (x | (s | e'))
  · simp only [gateString, hop_link]; split_ifs <;> rfl
  · simp only [gateString, hop_link]; split_ifs <;> rfl
  · simp only [gateString, plaquette, Sum.elim_inr]; split_ifs <;> rfl
  · simp [gateString, siteZ]
  · simp only [gateString, linkX, Pi.single_apply]; split_ifs <;> rfl

/-- The electric term on a link of a plaquette is distinguished from the other terms by the gates
with which it commutes. -/
theorem exists_gate {e : Link P} {x : Fin P} (he : e ∈ plaquetteLinks x) (i : Term P)
    (hi : i ≠ .inl e) : ∃ g : Gate P, (form (LadderQubit P)).B (termString i) (gateString g) ≠
      (form (LadderQubit P)).B (linkX e) (gateString g) := by
  have hX : ∀ e', (form (LadderQubit P)).B (linkX e) (gateString (.inr (.inr (.inr e')))) = 0 :=
    fun e' ↦ B_linkX_gate e _
  have hx : (form (LadderQubit P)).B (linkX e) (gateString (.inr (.inl x))) = 1 :=
    (B_linkX_gate e _).trans (ite_eq_left he)
  have hhop : ∀ p q e', (form (LadderQubit P)).B (hop p q e')
      (gateString (.inr (.inr (.inr e')))) = 1 := by
    intro p q e'
    rw [gateString, B_linkX, hop_link, ite_eq_left rfl]
  have hS : ∀ a e', (form (LadderQubit P)).B (hopString a e')
      (gateString (.inr (.inr (.inr e')))) = 1 := by
    intro a e'
    rcases e' with y | y <;> cases a <;> exact hhop _ _ _
  rcases i with e' | y | (e' | e') | (s | s)
  · have hne : e' ≠ e := by rintro rfl; exact hi rfl
    refine ⟨.inl (.inl e), ?_⟩
    rw [termString, B_linkX_gate, B_linkX_gate]
    simp [hne]
  · refine ⟨.inr (.inr (.inr (.inl y.succ))), ?_⟩
    rw [hX, termString, gateString, B_linkX, plaquette, Sum.elim_inr,
      ite_eq_left (by simp [plaquetteLinks])]
    decide
  · exact ⟨.inr (.inr (.inr e')), by rw [hX, termString, hS]; decide⟩
  · exact ⟨.inr (.inr (.inr e')), by rw [hX, termString, hS]; decide⟩
  · refine ⟨.inr (.inl x), ?_⟩
    rw [hx, termString, FormTwo.B_comm, siteZ, B_single, gateString, plaquette, Sum.elim_inl]
    decide
  · refine ⟨.inr (.inl x), ?_⟩
    rw [hx, termString, FormTwo.zero_B]
    decide

/-- The electric term on a horizontal link anticommutes with three gates of a layer. -/
theorem card_gates (x : Fin P) (y : Fin 2) :
    (Finset.univ.filter fun g : Gate P ↦
      (form (LadderQubit P)).B (linkX (.inr (x, y))) (gateString g) = 1).card = 3 := by
  classical
  have h : (Finset.univ.filter fun g : Gate P ↦
      (form (LadderQubit P)).B (linkX (.inr (x, y))) (gateString g) = 1) =
        {(Sum.inl (Sum.inl (Sum.inr (x, y))) : Gate P), Sum.inl (Sum.inr (Sum.inr (x, y))),
          Sum.inr (Sum.inl x)} := by
    ext g
    rw [Finset.mem_filter, B_linkX_gate]
    rcases g with (e' | e') | (x' | (s | e'))
    · simp [eq_comm]
    · simp [eq_comm]
    · have hy : y = 0 ∨ y = 1 := by fin_cases y <;> simp
      rcases hy with rfl | rfl <;> simp [plaquetteLinks, eq_comm]
    · simp
    · simp
  rw [h, Finset.card_eq_three]
  exact ⟨_, _, _, by simp, by simp, by simp, rfl⟩

/-- **No barren plateau at fixed depth for the plaquette angles of the ladder.** For the circuit
GI of arXiv:2507.19203v4 with any number of layers, each of which contains every gate once in any
order, for independent uniform angles, and for a plaquette gate `k`, the variance of the
derivative of the energy with respect to the angle of `k` is at least `μ² 8 ^ (-L)`, with `L` the
number of layers. The bound does not depend on the number `P` of plaquettes. -/
theorem variance_ladder_ge (t M μ : ℝ) (σ : Site P → ZMod 2) (layers : List (List (Gate P)))
    (hl : ∀ l ∈ layers, l.Nodup ∧ ∀ x, x ∈ l) {x : Fin P} (k : Fin layers.flatten.length)
    (hk : layers.flatten.get k = .inr (.inl x)) :
    μ ^ 2 * (1 / 8 : ℝ) ^ layers.length ≤
      Var[fun θ ↦ deriv (fun a ↦ cost (plusState (Link P) σ) (hamiltonian P t M μ)
        (fun j ↦ gateString (layers.flatten.get j)) (Function.update θ k a)) (θ k);
        anglesMeasure layers.flatten.length] := by
  have he : (.inr (x, 0) : Link P) ∈ plaquetteLinks x := by simp [plaquetteLinks]
  have h := variance_layers_ge (plusState (Link P) σ) (termCoef t M μ) (termString (P := P))
    gateString layers hl k (.inl (.inr (x, 0))) (n := 3)
    (by rw [hk]; exact (B_linkX_gate _ _).trans (ite_eq_left he)) (exists_gate he)
    (card_gates x 0)
  refine le_trans (le_of_eq ?_) h
  have h3 : expect (plusState (Link P) σ) (pauliString (termString (.inl (.inr (x, 0))))) = 1 :=
    expect_plusState σ _
  rw [h3, termCoef, pow_mul]
  norm_num
  ring

end LGT.Z2Ladder
