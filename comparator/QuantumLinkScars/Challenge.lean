/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Scars of the spin-1/2 `U(1)` quantum link model on the square lattice

Every link of an `M × N` lattice with periodic boundary conditions carries a spin `1/2`. The
electric field is `E = S³` and the link variable is `U = S⁺`. The Hamiltonian is `O_kin + λ O_pot`
with
```
U_□ = U_{r,x} U_{r+x,y} U†_{r+y,x} U†_{r,y},
O_kin = -Σ_□ (U_□ + U_□†),   O_pot = Σ_□ (U_□ + U_□†)².
```
A sublattice scar is an eigenvector of `O_kin` that has the eigenvalue `1` of `(U_□ + U_□†)²` on the
plaquettes of one of the two checkerboard sublattices and the eigenvalue `0` on the other one.

Three statements of the literature are given.

* Sau, Stornati, Banerjee and Sen, arXiv:2311.06773v1, on the charge conjugation of the sublattice
  scars with `O_kin = 0` that are not products of short singlets: "the eigenvalues of the operator
  `ℂ` for these states are `(-1)^{L_x L_y / 4}`, just like the short singlet scars, though we do not
  have an analytic proof in this case". The values for `O_kin = ±2` are reported there for small
  lattices.
* The same paper, equation `eq:trianglerelation`: "We conjecture that such a 'triangle relation'
  exists for all `(L_x, L_y)` lattices with `L_y ≥ 4`."
* Biswas, Banerjee and Sen, arXiv:2202.03451v3: "We conjecture that the `U(1)` quantum link model
  also hosts an exponential number of anomalous zero modes when `L_x ≫ 1` and `L_y = 4`".
-/

namespace LGTComparator.QuantumLinkScars

/-! ### The model -/

/-- The sites `r = (x, y)` of the lattice, which also label the plaquettes by their lower left
corner. -/
abbrev Site (M N : ℕ) : Type := ZMod M × ZMod N

/-- The links: `(r, false)` from `r` to `r + x̂`, and `(r, true)` from `r` to `r + ŷ`. -/
abbrev Link (M N : ℕ) : Type := Site M N × Bool

/-- The configurations: spin up (`true`) or spin down (`false`) on every link. -/
abbrev Config (M N : ℕ) : Type := Link M N → Bool

/-- The states: the linear combinations of the basis states `|s⟩ = Finsupp.single s 1`. -/
abbrev State (M N : ℕ) : Type := Config M N →₀ ℂ

variable {M N : ℕ}

/-- The neighbour `r + x̂`. -/
def right (r : Site M N) : Site M N := (r.1 + 1, r.2)

/-- The neighbour `r + ŷ`. -/
def up (r : Site M N) : Site M N := (r.1, r.2 + 1)

/-- The neighbour `r - x̂`. -/
def left (r : Site M N) : Site M N := (r.1 - 1, r.2)

/-- The neighbour `r - ŷ`. -/
def down (r : Site M N) : Site M N := (r.1, r.2 - 1)

/-- The operator `U = S⁺` of a link: `|↓⟩ ↦ |↑⟩`, `|↑⟩ ↦ 0`. -/
noncomputable def raise (e : Link M N) : Module.End ℂ (State M N) :=
  Finsupp.linearCombination ℂ fun s ↦
    if s e = true then 0 else Finsupp.single (Function.update s e true) 1

/-- The operator `U† = S⁻` of a link: `|↑⟩ ↦ |↓⟩`, `|↓⟩ ↦ 0`. -/
noncomputable def lower (e : Link M N) : Module.End ℂ (State M N) :=
  Finsupp.linearCombination ℂ fun s ↦
    if s e = true then Finsupp.single (Function.update s e false) 1 else 0

/-- The diagonal operator with the values `f`. -/
noncomputable def diagonal (f : Config M N → ℂ) : Module.End ℂ (State M N) :=
  Finsupp.linearCombination ℂ fun s ↦ Finsupp.single s (f s)

/-- The electric field `E = S³` of a link. -/
noncomputable def electricField (e : Link M N) : Module.End ℂ (State M N) :=
  diagonal fun s ↦ if s e = true then 1 / 2 else -1 / 2

/-- The operator `U_□ + U_□†` of the plaquette with the lower left corner `r`.
Source: arXiv:2311.06773v1, line 176. -/
noncomputable def plaquette (r : Site M N) : Module.End ℂ (State M N) :=
  raise (r, false) * raise (right r, true) * lower (up r, false) * lower (r, true) +
    raise (r, true) * raise (up r, false) * lower (right r, true) * lower (r, false)

variable (M N) in
/-- The kinetic operator `O_kin`. Source: arXiv:2311.06773v1, `eq:H1`. -/
noncomputable def kinetic [NeZero M] [NeZero N] : Module.End ℂ (State M N) :=
  -∑ r, plaquette r

variable (M N) in
/-- The potential operator `O_pot`. Source: arXiv:2311.06773v1, `eq:H1`. -/
noncomputable def potential [NeZero M] [NeZero N] : Module.End ℂ (State M N) :=
  ∑ r, plaquette r ^ 2

/-- The Gauss law operator `G_r`: outgoing minus incoming electric field.
Source: arXiv:2311.06773v1, `eq:GL`. -/
noncomputable def gauss (r : Site M N) : Module.End ℂ (State M N) :=
  electricField (r, false) + electricField (r, true) - electricField (left r, false) -
    electricField (down r, true)

/-- The winding number `L_x⁻¹ Σ_r E_{r,x}`. -/
noncomputable def windingX [NeZero M] [NeZero N] : Module.End ℂ (State M N) :=
  (M : ℂ)⁻¹ • ∑ r, electricField (r, false)

/-- The winding number `L_y⁻¹ Σ_r E_{r,y}`. -/
noncomputable def windingY [NeZero M] [NeZero N] : Module.End ℂ (State M N) :=
  (N : ℂ)⁻¹ • ∑ r, electricField (r, true)

/-- The charge conjugation, which reverses the spin of every link. -/
noncomputable def chargeConj : Module.End ℂ (State M N) :=
  Finsupp.lmapDomain ℂ ℂ fun s e ↦ !s e

/-! ### The scars -/

/-- The checkerboard colour of a plaquette, the parity of `x + y`. -/
def color (r : Site M N) : ZMod 2 := ((r.1.val + r.2.val : ℕ) : ZMod 2)

variable (M N) in
/-- **The sublattice scars** with `O_kin = z` and the active sublattice `c`.
Source: arXiv:2311.06773v1, lines 411–416. -/
noncomputable def sublatticeScars [NeZero M] [NeZero N] (c : ZMod 2) (z : ℂ) :
    Submodule ℂ (State M N) :=
  Module.End.eigenspace (kinetic M N) z ⊓
    (⨅ (r : Site M N) (_ : color r = c), Module.End.eigenspace (plaquette r ^ 2) 1) ⊓
    ⨅ (r : Site M N) (_ : color r ≠ c), LinearMap.ker (plaquette r ^ 2)

/-- The electric field circulates clockwise around the plaquette `r`. -/
def IsClockwise (r : Site M N) (s : Config M N) : Prop :=
  s (r, true) = true ∧ s (up r, false) = true ∧ s (right r, true) = false ∧ s (r, false) = false

open Classical in
/-- The number of clockwise plaquettes of the colour `c`. -/
noncomputable def numClockwise [NeZero M] [NeZero N] (c : ZMod 2) (s : Config M N) : ℕ :=
  (Finset.univ.filter fun r : Site M N ↦ color r = c ∧ IsClockwise r s).card

variable (M N) in
/-- **The sublattice scars with `O_kin = 0` and unequal numbers of clockwise and anticlockwise
active plaquettes**: of the `L_x L_y / 2` active plaquettes, `L_x L_y / 4 ± 1` are clockwise.
Source: arXiv:2311.06773v1, lines 588–592. -/
noncomputable def unequalScars [NeZero M] [NeZero N] (c : ZMod 2) : Submodule ℂ (State M N) :=
  sublatticeScars M N c 0 ⊓ Finsupp.supported ℂ ℂ
    {s | numClockwise c s + 1 = M * N / 4 ∨ numClockwise c s = M * N / 4 + 1}

/-- **The chirality operator** `𝒞_x`: the product of `2 E_{r,x}` over the sites `r` in every other
row; `p` is the parity of these rows. Source: arXiv:2311.06773v1, `eq:chirality`. -/
noncomputable def chiralityX [NeZero M] [NeZero N] (p : ZMod 2) : Module.End ℂ (State M N) :=
  diagonal fun s ↦ ∏ r : Site M N,
    if ((r.2.val : ℕ) : ZMod 2) = p then (if s (r, false) = true then 1 else -1) else 1

/-- **The chirality operator** `𝒞_y`: the product of `2 E_{r,y}` over the sites `r` in every other
column; `p` is the parity of these columns. Source: arXiv:2311.06773v1, `eq:chirality`. -/
noncomputable def chiralityY [NeZero M] [NeZero N] (p : ZMod 2) : Module.End ℂ (State M N) :=
  diagonal fun s ↦ ∏ r : Site M N,
    if ((r.1.val : ℕ) : ZMod 2) = p then (if s (r, true) = true then 1 else -1) else 1

/-- **The operator `𝒪`**: the sign `-1` on the configurations with `L_x L_y / 4 + 1` clockwise
active plaquettes. Source: arXiv:2311.06773v1, lines 733–737. -/
noncomputable def signChange [NeZero M] [NeZero N] (c : ZMod 2) : Module.End ℂ (State M N) :=
  diagonal fun s ↦ if numClockwise c s = M * N / 4 + 1 then -1 else 1

variable (M N) in
/-- **The anomalous zero modes** with `O_pot = z`: the simultaneous eigenvectors of `O_kin`, with
the eigenvalue `0`, and of `O_pot`, with the eigenvalue `z`, without charges and with winding
numbers zero. Source: arXiv:2202.03451v3, lines 808–826. -/
noncomputable def anomalousZeroModes [NeZero M] [NeZero N] (z : ℂ) : Submodule ℂ (State M N) :=
  LinearMap.ker (kinetic M N) ⊓ Module.End.eigenspace (potential M N) z ⊓
    (⨅ r, LinearMap.ker (gauss r)) ⊓ LinearMap.ker windingX ⊓ LinearMap.ker windingY

/-! ### The statements -/

variable [NeZero M] [NeZero N]

/-- **Charge conjugation of the sublattice scars with `O_kin = 0`**, on every torus with even
dimensions. -/
theorem chargeConj_of_mem_sublatticeScars_zero (hM : 2 ∣ M) (hN : 2 ∣ N) (c : ZMod 2)
    {ψ : State M N} (hψ : ψ ∈ sublatticeScars M N c 0) :
    chargeConj ψ = (-1 : ℂ) ^ (M * N / 4) • ψ := by
  sorry

/-- **Charge conjugation of the sublattice scars with `O_kin = ±2`**: the opposite sign. -/
theorem chargeConj_of_mem_sublatticeScars_two (hM : 2 ∣ M) (hN : 2 ∣ N) (c : ZMod 2) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) {ψ : State M N} (hψ : ψ ∈ sublatticeScars M N c (2 * ε)) :
    chargeConj ψ = (-(-1 : ℂ) ^ (M * N / 4)) • ψ := by
  sorry

/-- **The triangle relation with `𝒞_x`**: `ψ ↦ 𝒪 (ψ - 𝒞_x ψ)` is one to one from the sublattice
scars with `O_kin = 2`, and from those with `O_kin = -2`, onto the scars with `O_kin = 0` and
unequal numbers of clockwise and anticlockwise active plaquettes. -/
theorem triangle_relation_x (hM : 2 ∣ M) (hN : 2 ∣ N) (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) (c p : ZMod 2)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Set.BijOn (fun ψ : State M N ↦ signChange c (ψ - chiralityX p ψ))
      (sublatticeScars M N c (2 * ε)) (unequalScars M N c) := by
  sorry

/-- **The triangle relation with `𝒞_y`.** -/
theorem triangle_relation_y (hM : 2 ∣ M) (hN : 2 ∣ N) (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) (c p : ZMod 2)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Set.BijOn (fun ψ : State M N ↦ signChange c (ψ - chiralityY p ψ))
      (sublatticeScars M N c (2 * ε)) (unequalScars M N c) := by
  sorry

/-- The triangle relation is nowhere empty. -/
theorem unequalScars_ne_bot (hM : 2 ∣ M) (hN : 2 ∣ N) (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) (c : ZMod 2) :
    unequalScars M N c ≠ ⊥ := by
  sorry

/-- **Exponentially many anomalous zero modes**: at least `2^{L_x / 2}` of them have
`O_pot = L_x L_y / 2`, for even `L_x` and even `L_y ≥ 4`, in particular for `L_y = 4`. -/
theorem two_pow_le_finrank_anomalousZeroModes (hM : 2 ∣ M) (hN : 2 ∣ N) (hN4 : 4 ≤ N) :
    2 ^ (M / 2) ≤ Module.finrank ℂ (anomalousZeroModes M N (M * N / 2 : ℕ)) := by
  sorry

end LGTComparator.QuantumLinkScars
