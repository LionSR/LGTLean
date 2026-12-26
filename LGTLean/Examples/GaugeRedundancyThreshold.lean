/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Gauge-redundant digitizations: the distance and the local Knill–Laflamme count

Carena, Lamm, Li and Liu, arXiv:2402.16780v1 (`main.tex`), compare gauge-fixed and
gauge-redundant digitizations of a lattice gauge theory with a finite group `G`. A `Γ_σ`-type
error on a link creates a pair of charges at its two ends (line 304); the Gauss law at every
site is the syndrome.

* Line 308: "to make a logical error with `Γ_σ`-type operators, one needs at least four links of a
  plaquette to form a Wilson loop, thus the code distance is 4"; line 414: "the gauge redundancy
  increases the code distance of `Γ_σ`-type errors from 1 to 4". On the periodic lattice of side
  `L` a winding Wilson line has `L` links, so the distance is `min(4, L)`. The thresholds of
  the source include the periodic lattice with `L = 3` (line 419). There the distance is three
  and one error is still correctable, so the slip does not change that conclusion
  (`exists_cycle_card_three`).
* Line 320 keeps "only the smallest loops, i.e. plaquettes": the local Knill–Laflamme (KL)
  condition admits at most one `Γ_σ` error per plaquette. Line 401 calls
  `Σ_n Q_n ε_c^n (1-ε)^{N_L-n}` "the lower bound for the fidelity after gauge-symmetry
  restoration", with `Q_n` "the number of ways to arrange `n` links with correctable errors"
  (line 405), computed from the local condition (line 419, Appendix `app: graph`,
  lines 769–787). The set of all locally admissible patterns is not correctable: it contains two
  patterns with the same syndrome, whose product is a Wilson loop, and no decoder corrects both.
  This happens on the periodic `3 × 3` lattice at orders one and two (`torus_collision`) and on
  the open `3 × 3` lattice at order four (`open_collision`). So the sum of line 401 is not a lower
  bound, and the KL threshold curves (Figs. `fig:2dthresholds`, `fig:3dthresholds`) are not
  justified as stated. `Q_0 = 1`, `Q_1 = N_L` and the small-`ε` slope `ε_c/ε > N_T/N_L`
  (lines 421–429) are unaffected for `L ≥ 3`.

The minimal-effort decoding (MED) condition (line 320: errors separated by at least two
error-less links) does give a correctable set: a computer check of all MED patterns on the
periodic and open lattices with `L = 3, 4, 5` found no two with the same syndrome. That check is
recorded in `docs/paper-gaps/clll24_local_kl_count.tex` and is not formalized.

**Scope restriction (`G = ℤ₂`):** the source works with any finite group. The errors here are
`Z` errors on `ℤ₂` links, whose syndrome is the boundary of the set of erroneous links modulo
two. A counterexample for `ℤ₂` suffices against the group-agnostic statements of the source.

The two findings were made by another session of the project.

## Main results

* `LGT.GaugeRedundancyThreshold.exists_cycle_card_three` — a winding line of three links on the
  `3 × 3` torus has zero syndrome: the distance there is at most three.
* `LGT.GaugeRedundancyThreshold.torus_collision`, `open_collision` — two locally admissible
  patterns with equal syndromes.
* `LGT.GaugeRedundancyThreshold.not_exists_decoder` — no decoder corrects two distinct patterns
  with the same syndrome.
-/

open Finset

namespace LGT

namespace GaugeRedundancyThreshold

/-- The syndrome of a set of erroneous links: at every site, the parity of the number of
erroneous links ending there (a link with both ends at the site counts twice). For `ℤ₂` this is
the pattern of violated Gauss laws, arXiv:2402.16780v1, `main.tex`, line 304. -/
def syndrome {V E : Type*} [DecidableEq V] (src dst : E → V) (S : Finset E) (v : V) : ZMod 2 :=
  ∑ e ∈ S, ((if src e = v then 1 else 0) + (if dst e = v then 1 else 0))

/-- **No decoder corrects two distinct patterns with the same syndrome.** A decoder sees only the
syndrome. For `Z` errors and `X`-type Gauss stabilizers, recovery succeeds only if it applies the
error itself, since every other `Z` string with the same syndrome differs from it by a Wilson
loop. -/
theorem not_exists_decoder {V E : Type*} [DecidableEq V] (src dst : E → V) {A B : Finset E}
    (hAB : A ≠ B) (h : syndrome src dst A = syndrome src dst B) :
    ¬ ∃ dec : (V → ZMod 2) → Finset E,
      dec (syndrome src dst A) = A ∧ dec (syndrome src dst B) = B := by
  rintro ⟨dec, hA, hB⟩
  exact hAB (hA.symm.trans (h ▸ hB))

/-! ### The periodic `3 × 3` lattice -/

/-- Sites of the periodic `3 × 3` lattice. -/
abbrev TSite := ZMod 3 × ZMod 3

/-- Links: a site and a direction, `0` for `x` and `1` for `y`. -/
abbrev TLink := TSite × Fin 2

/-- The tail of a link. -/
def tsrc (e : TLink) : TSite := e.1

/-- The head of a link. -/
def tdst (e : TLink) : TSite := if e.2 = 0 then (e.1.1 + 1, e.1.2) else (e.1.1, e.1.2 + 1)

/-- The four links of the plaquette with lower left corner `v`. -/
def tplaq (v : TSite) : Finset TLink :=
  {(v, 0), (v, 1), ((v.1 + 1, v.2), 1), ((v.1, v.2 + 1), 0)}

/-- The local KL condition of arXiv:2402.16780v1, line 320: at most one error per plaquette. -/
def TLocalKL (S : Finset TLink) : Prop := ∀ v, (S ∩ tplaq v).card ≤ 1

instance (S : Finset TLink) : Decidable (TLocalKL S) :=
  inferInstanceAs (Decidable (∀ v : TSite, (S ∩ tplaq v).card ≤ 1))

/-- **The distance on the `3 × 3` torus is at most three**: the winding line along `x` is a
nonempty set of three links with zero syndrome, a Wilson loop of weight three. Against
arXiv:2402.16780v1, `main.tex`, lines 308 and 414 ("the code distance is 4"). -/
theorem exists_cycle_card_three :
    ∃ C : Finset TLink, C.card = 3 ∧ syndrome tsrc tdst C = 0 := by
  refine ⟨{((0, 0), 0), ((1, 0), 0), ((2, 0), 0)}, by decide, ?_⟩
  funext v
  revert v
  decide

/-- **The distance on the `3 × 3` torus is exactly three**: no nonempty set of at most two links
has zero syndrome (`{e, e} = {e}` covers one link). -/
theorem syndrome_pair_ne_zero : ∀ e f : TLink, syndrome tsrc tdst {e, f} ≠ 0 := by
  decide

/-- **A collision on the `3 × 3` torus at orders one and two.** The link `((2,0),x)` and the pair
`((0,0),x), ((1,0),x)` both satisfy the local KL condition and have the same syndrome. -/
theorem torus_collision :
    TLocalKL {((2, 0), 0)} ∧ TLocalKL {((0, 0), 0), ((1, 0), 0)} ∧
      ({((2, 0), 0)} : Finset TLink) ≠ {((0, 0), 0), ((1, 0), 0)} ∧
      syndrome tsrc tdst {((2, 0), 0)} = syndrome tsrc tdst {((0, 0), 0), ((1, 0), 0)} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  funext v
  revert v
  decide

/-! ### The open `3 × 3` lattice -/

/-- Sites of the open `3 × 3` lattice. -/
abbrev OSite := Fin 3 × Fin 3

/-- Links: horizontal `(i, j) – (i+1, j)` with `i < 2`, and vertical `(i, j) – (i, j+1)` with
`j < 2`. -/
abbrev OLink := (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2)

/-- The tail of a link. -/
def osrc : OLink → OSite
  | Sum.inl (i, j) => (i.castSucc, j)
  | Sum.inr (i, j) => (i, j.castSucc)

/-- The head of a link. -/
def odst : OLink → OSite
  | Sum.inl (i, j) => (i.succ, j)
  | Sum.inr (i, j) => (i, j.succ)

/-- The four links of the plaquette `(i, j)`, `i, j < 2`. -/
def oplaq (p : Fin 2 × Fin 2) : Finset OLink :=
  {Sum.inl (p.1, p.2.castSucc), Sum.inl (p.1, p.2.succ), Sum.inr (p.1.castSucc, p.2),
    Sum.inr (p.1.succ, p.2)}

/-- The local KL condition on the open lattice. -/
def OLocalKL (S : Finset OLink) : Prop := ∀ p, (S ∩ oplaq p).card ≤ 1

instance (S : Finset OLink) : Decidable (OLocalKL S) :=
  inferInstanceAs (Decidable (∀ p : Fin 2 × Fin 2, (S ∩ oplaq p).card ≤ 1))

/-- The first half of the boundary of the `2 × 2` block, one link in each plaquette. -/
def openA : Finset OLink := {Sum.inl (0, 0), Sum.inl (0, 2), Sum.inr (2, 0), Sum.inr (2, 1)}

/-- The second half of the boundary of the `2 × 2` block, one link in each plaquette. -/
def openB : Finset OLink := {Sum.inr (0, 0), Sum.inr (0, 1), Sum.inl (1, 0), Sum.inl (1, 2)}

/-- **A collision on the open `3 × 3` lattice at order four.** The two halves of the boundary
of the `2 × 2` block both satisfy the local KL condition and have the same syndrome; their union
is the Wilson loop of perimeter eight. -/
theorem open_collision :
    OLocalKL openA ∧ OLocalKL openB ∧ openA ≠ openB ∧ openA.card = 4 ∧ openB.card = 4 ∧
      syndrome osrc odst openA = syndrome osrc odst openB := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  funext v
  revert v
  decide

/-- The local KL set on the `3 × 3` torus admits no decoder. -/
theorem torus_not_correctable :
    ¬ ∃ dec : (TSite → ZMod 2) → Finset TLink,
      (∀ S, TLocalKL S → dec (syndrome tsrc tdst S) = S) := by
  rintro ⟨dec, h⟩
  obtain ⟨h₁, h₂, hne, hs⟩ := torus_collision
  exact not_exists_decoder tsrc tdst hne hs ⟨dec, h _ h₁, h _ h₂⟩

/-- The local KL set on the open `3 × 3` lattice admits no decoder. -/
theorem open_not_correctable :
    ¬ ∃ dec : (OSite → ZMod 2) → Finset OLink,
      (∀ S, OLocalKL S → dec (syndrome osrc odst S) = S) := by
  rintro ⟨dec, h⟩
  obtain ⟨h₁, h₂, hne, -, -, hs⟩ := open_collision
  exact not_exists_decoder osrc odst hne hs ⟨dec, h _ h₁, h _ h₂⟩

end GaugeRedundancyThreshold

end LGT
