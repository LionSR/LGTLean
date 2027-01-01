/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockBasis

/-!
# The `U(1)` quantum link model with matter on a bipartite graph

arXiv:2512.14833, eq. (H_U1), considers matter on the sites and `U(1)` quantum links of spin `1/2`
on the links of a hypercubic lattice,

`H = -t ∑ [ψ†_x U ψ_y + h.c. - E (n_y - n_x)] + (V - t) ∑ (n_x - 1/2)(n_y - 1/2) + const`,

the sums over the links from `x` to `y = x + i`, and also the plaquette term `-J ∑ (U_□ + U_□†)`.
The matter is fermionic or consists of hard-core bosons.

Here the lattice is any finite bipartite graph, possibly with multiple links. Every link is
oriented from its even end `ev l` to its odd end `od l`. This is no restriction: reversing a link
exchanges `U` and `U†` and changes the sign of `E`, and leaves the Hamiltonian as it is. The flux
`E = 1/2` is `true`, `E = -1/2` is `false`.

The Gauss law of the source is `G_x = n_x + ((-1)^x - 1)/2 - ∑_i (E_{x,i} - E_{x-i,i})`. The sector
`(G_e, G_o) = (d, -d)` is `n_x - div E = d` on even and `1 - d` on odd sites. On a graph `d` is
half the degree of the site, which is `d` on the lattice (`gaussSector`). The partner sector
`(-d + 1, d - 1)` is the same with the names of the even and the odd sites exchanged.
-/

open Finset

noncomputable section

namespace LGT.QuantumLinkDimers

/-- A finite bipartite graph, with sites `V`, links `E` and plaquettes `P`. A plaquette is a closed
path of four links through four different sites, starting at an even site. -/
structure Graph (V E P : Type*) where
  /-- The even sites. -/
  even : V → Prop
  /-- The even end of a link. -/
  ev : E → V
  /-- The odd end of a link. -/
  od : E → V
  even_ev : ∀ l, even (ev l)
  odd_od : ∀ l, ¬ even (od l)
  /-- The links of a plaquette, in the order of the path. -/
  side : P → Fin 4 → E
  side₀₁ : ∀ p, od (side p 0) = od (side p 1)
  side₁₂ : ∀ p, ev (side p 1) = ev (side p 2)
  side₂₃ : ∀ p, od (side p 2) = od (side p 3)
  side₃₀ : ∀ p, ev (side p 3) = ev (side p 0)
  ev_ne : ∀ p, ev (side p 0) ≠ ev (side p 2)
  od_ne : ∀ p, od (side p 0) ≠ od (side p 2)

variable {V E P : Type*} [Fintype E]

/-- The states: a flux configuration with a state of the matter in `M`. -/
abbrev Space (E M : Type*) [AddCommGroup M] : Type _ := (E → Bool) →₀ M

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- An operator on the matter. -/
def onMatter (A : Module.End ℂ M) : Module.End ℂ (Space E M) := Finsupp.mapRange.linearMap A

/-- A diagonal operator on the fluxes. -/
def onFlux (f : (E → Bool) → ℂ) : Module.End ℂ (Space E M) :=
  Finsupp.lsum ℂ fun b ↦ f b • Finsupp.lsingle b

/-- The operator `U` of a link, which raises the flux. -/
def raise [DecidableEq E] (l : E) : Module.End ℂ (Space E M) :=
  Finsupp.lsum ℂ fun b ↦ if b l then 0 else Finsupp.lsingle (Function.update b l true)

/-- The operator `U†` of a link, which lowers the flux. -/
def lower [DecidableEq E] (l : E) : Module.End ℂ (Space E M) :=
  Finsupp.lsum ℂ fun b ↦ if b l then Finsupp.lsingle (Function.update b l false) else 0

/-- The value `±1/2` of the flux of a link. -/
def flux (l : E) (b : E → Bool) : ℂ := if b l then 1 / 2 else -1 / 2

/-- **The Hamiltonian** of arXiv:2512.14833, eq. (H_U1), without its additive constant and with the
plaquette term, for matter with the creation and annihilation operators `cr`, `an`. -/
def hamiltonian [DecidableEq E] [Fintype P] (G : Graph V E P) (cr an : V → Module.End ℂ M)
    (t W J : ℂ) : Module.End ℂ (Space E M) :=
  -t • ∑ l, (onMatter (cr (G.ev l) * an (G.od l)) * raise l +
      onMatter (cr (G.od l) * an (G.ev l)) * lower l -
      onFlux (flux l) * onMatter (cr (G.od l) * an (G.od l) - cr (G.ev l) * an (G.ev l))) +
    (W - t) • ∑ l, onMatter ((cr (G.ev l) * an (G.ev l) - (1 / 2 : ℂ) • 1) *
      (cr (G.od l) * an (G.od l) - (1 / 2 : ℂ) • 1)) -
    J • ∑ p, (raise (G.side p 0) * lower (G.side p 1) * raise (G.side p 2) * lower (G.side p 3) +
      raise (G.side p 3) * lower (G.side p 2) * raise (G.side p 1) * lower (G.side p 0))

open Classical in
/-- The Gauss law operator without the staggered background: `n_x - div E`. -/
def gauss (G : Graph V E P) (cr an : V → Module.End ℂ M) (x : V) : Module.End ℂ (Space E M) :=
  onMatter (cr x * an x) - onFlux fun b ↦
    ∑ l, ((if G.ev l = x then flux l b else 0) - if G.od l = x then flux l b else 0)

open Classical in
/-- Half the number of links at a site; `d` on the hypercubic lattice. -/
def halfDegree (G : Graph V E P) (x : V) : ℂ :=
  ∑ l, ((if G.ev l = x then 1 / 2 else 0) + if G.od l = x then 1 / 2 else 0)

open Classical in
/-- **The sector `(d, -d)`**: `n_x - div E` is `d` on even and `1 - d` on odd sites. -/
def gaussSector (G : Graph V E P) (cr an : V → Module.End ℂ M) : Submodule ℂ (Space E M) :=
  ⨅ x, LinearMap.ker (gauss G cr an x -
    (if G.even x then halfDegree G x else 1 - halfDegree G x) • 1)

/-! ### Hard-core bosons -/

/-- The creation operator of a hard-core boson. -/
def bosonCr [DecidableEq V] (a : V) : Module.End ℂ (Finset V →₀ ℂ) :=
  Finsupp.lsum ℂ fun S ↦ if a ∈ S then 0 else Finsupp.lsingle (insert a S)

/-- The annihilation operator of a hard-core boson. -/
def bosonAn [DecidableEq V] (a : V) : Module.End ℂ (Finset V →₀ ℂ) :=
  Finsupp.lsum ℂ fun S ↦ if a ∈ S then Finsupp.lsingle (S.erase a) else 0

/-! ### The operators on configurations -/

omit [Fintype E] in
@[simp] lemma onMatter_single (A : Module.End ℂ M) (b : E → Bool) (v : M) :
    onMatter A (Finsupp.single b v) = Finsupp.single b (A v) := by simp [onMatter]

omit [Fintype E] in
@[simp] lemma onFlux_single (f : (E → Bool) → ℂ) (b : E → Bool) (v : M) :
    onFlux f (Finsupp.single b v) = f b • Finsupp.single b v := by simp [onFlux]

omit [Fintype E] in
lemma raise_single [DecidableEq E] (l : E) (b : E → Bool) (v : M) :
    raise l (Finsupp.single b v) =
    if b l then 0 else Finsupp.single (Function.update b l true) v := by
  simp only [raise, Finsupp.lsum_single]; split_ifs <;> simp

omit [Fintype E] in
lemma lower_single [DecidableEq E] (l : E) (b : E → Bool) (v : M) :
    lower l (Finsupp.single b v) =
    if b l then Finsupp.single (Function.update b l false) v else 0 := by
  simp only [lower, Finsupp.lsum_single]; split_ifs <;> simp

lemma bosonCr_single [DecidableEq V] (a : V) (S : Finset V) (z : ℂ) :
    bosonCr a (Finsupp.single S z) =
    if a ∈ S then 0 else Finsupp.single (insert a S) z := by
  simp only [bosonCr, Finsupp.lsum_single]; split_ifs <;> simp

lemma bosonAn_single [DecidableEq V] (a : V) (S : Finset V) (z : ℂ) :
    bosonAn a (Finsupp.single S z) =
    if a ∈ S then Finsupp.single (S.erase a) z else 0 := by
  simp only [bosonAn, Finsupp.lsum_single]; split_ifs <;> simp

end LGT.QuantumLinkDimers
