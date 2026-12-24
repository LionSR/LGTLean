/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.Plaquette

/-!
# The digital magnetic step over the whole lattice

The magnetic Hamiltonian `H_B = Σ_x H_B(x)` is a sum of plaquette terms, all diagonal in the
group-element basis of the links, so that they commute and `e^{-i H_B τ} = ∏_x e^{-i H_B(x) τ}`
in any order. Each factor is produced exactly by the single-plaquette step
`U_p(x) = U_□† e^{-i H̃_B τ} U_□` of `LGT.Digital.squarePlaquette_magnetic_evolution`, which
returns its control to `|e⟩`. Hence, without Trotter error:

* **one reused control**: the steps `U_p(x)`, one after another in any order with the same
  control, act on `|ψ⟩ ⊗ |e⟩` as `e^{-i H_B τ}` (`list_prod_magneticStep_mul_attachKet`); on the
  links and the control together they are diagonal and commute
  (`LGT.Digital.commute_magneticStep`), so their product does not depend on the order even
  away from `|e⟩`;
* **one control for each plaquette**: the same holds with a register of controls `P → G`, the
  plaquette `x` coupled to the control `x` (`list_prod_magneticStepAt_mul_attachKet`);
* **the parallel scheme**: controls indexed by `C`, the control `j` placed in the plaquette
  `pos j`. The simultaneous interaction of every control with one link is the product of the
  single interactions in any order (`U1edef`–`U4edef`), the four of them compose to the
  translation of every control by the holonomy of its plaquette (`Upedef`), and conjugating
  `e^{-i H̃_{B,e} τ}`, `H̃_{B,e} = Σ_j H̃_B(j)`, acts on the links as `e^{-i Σ_j H_B(pos j) τ}`
  (`WBedef`);
* **the even–odd scheme**: the controls sit in the even plaquettes, then move onto the odd ones;
  the two parallel steps compose to `W_B = W_{Be} W_{Bo} = e^{-i H_B τ}` in either order
  (`LGT.Digital.EvenOddSplitting.evenOdd_magnetic_evolution`). The scheme needs a parity of the
  plaquettes and a move of the controls that reaches every odd plaquette exactly once, a control
  being allowed to rest during the second step (`LGT.Digital.EvenOddSplitting`). The open `L × L`
  lattice for every `L` and the `L × L` torus for even `L` have such splittings
  (`LGTLean.Reduction.Digital.SquareSplittings`).

The algebra does not need the parity split: with a register of controls,
`LGT.Digital.parallelMagneticStep_mul_attachKet` holds for every placement, including all
plaquettes at once, since the interactions of a link with several controls commute. The split
is needed by the implementation, where a link interacts with one control at a time.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the magnetic
Hamiltonian (lines 389–398), the even and odd parts `H_{Be}`, `H_{Bo}` (lines 435–447), the
product over plaquettes and the even–odd split (lines 554–556), the parallel sequence
`U1edef`–`WBedef` (lines 559–611), and `W_B = W_{Be} W_{Bo}`, `[W_{Be}, W_{Bo}] = 0` in `EqSeq`
(lines 704–709).

**Scope restriction (finite groups):** `G` is finite, as in `LGTLean.Reduction.Digital.Plaquette`.
**Local fix (operator order):** `𝒰_□e` is `𝒰_{1e} 𝒰_{2e} 𝒰†_{3e} 𝒰†_{4e}`, the order of
`S_□` at line 525, not the reversed order of `Upedef` (lines 583–585), whose second equality is a
product of the `𝒰_□(x)`, not of the `𝒰_p(x)`. Both are documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.Digital.magneticTerm`, `LGT.Digital.magneticHamiltonian` — `H_B(x)` and `H_B = Σ_x H_B(x)`.
* `LGT.Digital.magneticStep` — the single-plaquette step `U_p(x)` with one control.
* `LGT.Digital.magneticStepAt` — the single-plaquette step with a control for each plaquette.
* `LGT.Digital.multiLinkCtrl` — `𝒰_{ke}`, every placed control interacting with one link.
* `LGT.Digital.parallelCtrl`, `LGT.Digital.parallelPlaquetteCtrl` — `𝒰_□e`.
* `LGT.Digital.parallelMagneticControl`, `LGT.Digital.parallelMagneticStep` — `H̃_{B,e}` and
  `𝒰_□e† e^{-i H̃_{B,e} τ} 𝒰_□e`.
* `LGT.Digital.EvenOddSplitting` — a parity of the plaquettes and the move of the controls;
  `LGT.Digital.EvenOddSplitting.evenPos`, `LGT.Digital.EvenOddSplitting.oddPos` — the two
  placements.

## Main results

* `LGT.Digital.exp_smul_magneticHamiltonian` — `e^{c H_B} = ∏_x e^{c H_B(x)}`, in any order.
* `LGT.Digital.list_prod_magneticStep_mul_attachKet` — `∏_x U_p(x) = e^{-i H_B τ}` on `|e⟩`.
* `LGT.Digital.list_prod_magneticStepAt_mul_attachKet` — the same with a control per plaquette.
* `LGT.Digital.commute_magneticStep`, `LGT.Digital.list_prod_magneticStep_perm` — the steps
  commute.
* `LGT.Digital.multiLinkCtrl_eq_list_prod`, `LGT.Digital.parallelCtrl_eq_list_prod`,
  `LGT.Digital.parallelPlaquetteCtrl_eq` — `U1edef`–`Upedef`.
* `LGT.Digital.parallelMagneticStep_mul_attachKet` — `W_{Be}` (`WBedef`).
* `LGT.Digital.EvenOddSplitting.evenOdd_magnetic_evolution`,
  `LGT.Digital.EvenOddSplitting.oddEven_magnetic_evolution` —
  `W_{Be} W_{Bo} = W_{Bo} W_{Be} = e^{-i H_B τ}`, exactly.
-/

open Matrix NormedSpace
open scoped Kronecker

noncomputable section

namespace LGT

namespace Digital

variable {𝕜 G X : Type*} [Group G] [DecidableEq G] [DecidableEq X]

/-! ### Several controls -/

section CommRing

variable [CommRing 𝕜] [Fintype G] [Fintype X]

/-- A product of controlled translations is the controlled translation by the product. -/
theorem list_prod_ctrlMul {ι : Type*} (c : ι → X → G) (l : List ι) :
    (l.map fun i ↦ ctrlMul 𝕜 (c i)).prod = ctrlMul 𝕜 (l.map c).prod := by
  induction l with
  | nil => exact ctrlMul_one.symm
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, ctrlMul_mul, List.map_cons, List.prod_cons]

variable {C : Type*} [Fintype C] [DecidableEq C]

omit [DecidableEq G] [DecidableEq X] [Fintype G] [Fintype X] [Fintype C] in
/-- Translating each control `j` separately by `c j`, in any order, translates the controls
together by `fun j ↦ c j`. -/
theorem list_prod_mulSingle {l : List C} (hl : l.Nodup) (hmem : ∀ j, j ∈ l) (c : C → X → G) :
    (l.map fun j x ↦ Pi.mulSingle j (c j x)).prod = fun x j ↦ c j x := by
  funext x j
  rw [Pi.list_prod_apply, List.map_map, Pi.list_prod_apply, List.map_map,
    List.prod_map_eq_pow_single j _ fun j' hj' _ ↦ Pi.mulSingle_eq_of_ne (Ne.symm hj') _,
    List.count_eq_one_of_mem hl (hmem j), pow_one]
  simp

/-- **Interactions of different controls combine**: the interactions of the controls `j`, each
translated by `c j` and taken in any order, form the controlled translation of all controls at
once. With `c j` the link variable of the `k`-th link of the plaquette of the control `j`, this
is `U1edef`–`U4edef` (arXiv:1607.08121, lines 559–581). -/
theorem list_prod_ctrlMul_mulSingle {l : List C} (hl : l.Nodup) (hmem : ∀ j, j ∈ l)
    (c : C → X → G) :
    (l.map fun j ↦ ctrlMul 𝕜 fun x ↦ Pi.mulSingle j (c j x)).prod =
      ctrlMul 𝕜 fun x j ↦ c j x := by
  rw [list_prod_ctrlMul (fun j x ↦ Pi.mulSingle j (c j x)), list_prod_mulSingle hl hmem]

/-- **Conjugating a diagonal operator of the control by a controlled translation** gives a
diagonal operator of the system and the control: `|x⟩|h⟩ ↦ f(c(x) h) |x⟩|h⟩`. -/
theorem conjTranspose_ctrlMul_mul_kronecker_diagonal_mul_ctrlMul [StarRing 𝕜] (c : X → G)
    (f : G → 𝕜) :
    (ctrlMul 𝕜 c)ᴴ * ((1 : Matrix X X 𝕜) ⊗ₖ diagonal f) * ctrlMul 𝕜 c =
      diagonal fun q ↦ f (c q.1 * q.2) := by
  have hcomm : ((1 : Matrix X X 𝕜) ⊗ₖ diagonal f) * ctrlMul 𝕜 c =
      ctrlMul 𝕜 c * diagonal fun q ↦ f (c q.1 * q.2) := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    ext p q
    rw [diagonal_mul, mul_diagonal, ctrlMul_apply]
    split_ifs with h
    · simp [h.2]
    · simp
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, conjTranspose_ctrlMul_mul_ctrlMul,
    Matrix.one_mul]

/-- The sum of diagonal matrices is the diagonal matrix of the sum. -/
theorem diagonal_finsetSum {ι Y R : Type*} [DecidableEq Y] [AddCommMonoid R] (s : Finset ι)
    (F : ι → Y → R) : diagonal (fun y ↦ ∑ i ∈ s, F i y) = ∑ i ∈ s, diagonal (F i) := by
  rw [← Finset.sum_fn]
  exact map_sum (diagonalAddMonoidHom Y R) F s

end CommRing

/-! ### Exactness of controlled digital steps -/

variable [Fintype G] [Fintype X]

/-- **A controlled digital step is exact**: conjugating `e^{s f}` on the control, `f` diagonal,
by the controlled translation `c` acts on `|ψ⟩ ⊗ |e⟩` as `e^{s f(c)}` on the system and returns
the control to `|e⟩`. Source: arXiv:1607.08121, lines 494–512. -/
theorem ctrlMul_digital_evolution (c : X → G) (f : G → ℂ) (s : ℂ) :
    (ctrlMul ℂ c)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ exp (s • diagonal f)) * ctrlMul ℂ c *
        attachKet (Pi.single (1 : G) (1 : ℂ)) =
      attachKet (Pi.single (1 : G) (1 : ℂ)) * exp (s • diagonal fun x ↦ f (c x)) :=
  (isStatorEigenpair_ctrlMul c f).digital_evolution (conjTranspose_ctrlMul_mul_ctrlMul c) s

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **A digital step with one of several controls**: the control `j` alone is translated by
`c`, and `e^{s f}` acts on the control `j` alone; the step acts on `|ψ⟩ ⊗ |e, …, e⟩` as
`e^{s f(c)}` and returns every control to `|e⟩`. -/
theorem ctrlMul_mulSingle_digital_evolution (j : C) (c : X → G) (f : G → ℂ) (s : ℂ) :
    (ctrlMul ℂ fun x ↦ Pi.mulSingle j (c x))ᴴ *
        ((1 : Matrix X X ℂ) ⊗ₖ exp (s • diagonal fun h : C → G ↦ f (h j))) *
        (ctrlMul ℂ fun x ↦ Pi.mulSingle j (c x)) *
        attachKet (Pi.single (1 : C → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : C → G) (1 : ℂ)) * exp (s • diagonal fun x ↦ f (c x)) := by
  rw [ctrlMul_digital_evolution]
  simp

/-- **Exponentials of commuting diagonal matrices multiply**: in any order,
`∏ e^{s F_i} = e^{s Σ F_i}`. -/
theorem list_prod_exp_smul_diagonal {ι Y : Type*} [Fintype Y] [DecidableEq Y] (F : ι → Y → ℂ)
    (s : ℂ) (l : List ι) :
    (l.map fun i ↦ exp (s • diagonal (F i))).prod =
      exp (s • diagonal fun y ↦ (l.map fun i ↦ F i y).sum) := by
  induction l with
  | nil =>
    rw [exp_smul_diagonal]
    simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, exp_smul_diagonal, exp_smul_diagonal,
      exp_smul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext y
    rw [← Complex.exp_add, List.map_cons, List.sum_cons, mul_add]

/-- `e^{s (F + F')} = e^{s F} e^{s F'}` for diagonal `F` and `F'`. -/
theorem exp_smul_diagonal_add {Y : Type*} [Fintype Y] [DecidableEq Y] (F F' : Y → ℂ) (s : ℂ) :
    exp (s • diagonal fun y ↦ F y + F' y) = exp (s • diagonal F) * exp (s • diagonal F') := by
  rw [exp_smul_diagonal, exp_smul_diagonal, exp_smul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext y
  rw [mul_add, Complex.exp_add]

/-! ### The magnetic Hamiltonian -/

section Magnetic

variable {V E P n : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E} [Fintype n]
  [DecidableEq n] {s t : P → V}

omit [Fintype G] [DecidableEq E] in
/-- **The magnetic term of a path**, `H_B(x) = λ (Tr D(hol) + Tr D(hol⁻¹))`, diagonal in the
group-element basis; for the plaquette at `x` and a unitary `D` this is
`λ Tr(U₁ U₂ U₃† U₄†) + h.c.`. Source: arXiv:1607.08121, lines 389–398. -/
def magneticTerm [CommRing 𝕜] (D : G →* Matrix n n 𝕜) (lam : 𝕜) {x y : V} (p : Λ.Path x y) :
    Matrix (E → G) (E → G) 𝕜 :=
  diagonal fun g ↦ lam * ((D (p.holonomy g)).trace + (D (p.holonomy g)⁻¹).trace)

omit [Fintype G] [DecidableEq E] in
/-- **The magnetic Hamiltonian** `H_B = Σ_x H_B(x)` of a family of paths, the plaquettes.
Source: arXiv:1607.08121, lines 389–398. -/
def magneticHamiltonian [CommRing 𝕜] [Fintype P] (D : G →* Matrix n n 𝕜) (lam : 𝕜)
    (p : ∀ i, Λ.Path (s i) (t i)) : Matrix (E → G) (E → G) 𝕜 :=
  ∑ i, magneticTerm D lam (p i)

/-- **The magnetic terms commute**, `[H_B(x), H_B(y)] = 0`: they are diagonal in the
group-element basis. Source: arXiv:1607.08121, line 554. -/
theorem commute_magneticTerm [CommRing 𝕜] (D : G →* Matrix n n 𝕜) (lam : 𝕜) {x y x' y' : V}
    (p : Λ.Path x y) (p' : Λ.Path x' y') :
    Commute (magneticTerm D lam p) (magneticTerm D lam p') :=
  commute_diagonal _ _

omit [Fintype G] [DecidableEq E] in
theorem sum_magneticTerm_eq_diagonal [CommRing 𝕜] {ι : Type*} [Fintype ι]
    (D : G →* Matrix n n 𝕜) (lam : 𝕜) (p : ∀ i, Λ.Path (s i) (t i)) (q : ι → P) :
    ∑ j, magneticTerm D lam (p (q j)) = diagonal fun g ↦
      ∑ j, lam * ((D ((p (q j)).holonomy g)).trace + (D ((p (q j)).holonomy g)⁻¹).trace) := by
  rw [diagonal_finsetSum]
  rfl

omit [Fintype G] [DecidableEq E] in
theorem magneticHamiltonian_eq_diagonal [CommRing 𝕜] [Fintype P] (D : G →* Matrix n n 𝕜)
    (lam : 𝕜) (p : ∀ i, Λ.Path (s i) (t i)) :
    magneticHamiltonian D lam p = diagonal fun g ↦
      ∑ i, lam * ((D ((p i).holonomy g)).trace + (D ((p i).holonomy g)⁻¹).trace) :=
  sum_magneticTerm_eq_diagonal D lam p id

/-- **The magnetic evolution is the product of the plaquette evolutions**, in any order:
`e^{s H_B} = ∏_x e^{s H_B(x)}` for every enumeration of the plaquettes without repetition.
Source: arXiv:1607.08121, lines 554–556. -/
theorem exp_smul_magneticHamiltonian [Fintype P] (D : G →* Matrix n n ℂ)
    (lam : ℂ) (p : ∀ i, Λ.Path (s i) (t i)) {l : List P} (hl : l.Nodup) (hmem : ∀ i, i ∈ l)
    (c : ℂ) :
    exp (c • magneticHamiltonian D lam p) =
      (l.map fun i ↦ exp (c • magneticTerm D lam (p i))).prod := by
  classical
  have hu : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i ↦ List.mem_toFinset.mpr (hmem i)
  rw [magneticHamiltonian_eq_diagonal]
  refine Eq.trans ?_ (list_prod_exp_smul_diagonal
    (fun i g ↦ lam * ((D ((p i).holonomy g)).trace + (D ((p i).holonomy g)⁻¹).trace)) c l).symm
  congr 3
  funext g
  rw [← List.sum_toFinset _ hl, hu]

/-- **The single-plaquette digital step** `U_p(x) = U_□† e^{-i H̃_B τ} U_□` along a path, with
`H̃_B = λ Tr(Ũ + Ũ†)` on the control. Source: arXiv:1607.08121, lines 538–546. -/
def magneticStep (D : G →* Matrix n n ℂ) (lam τ : ℂ) {x y : V} (p : Λ.Path x y) :
    Matrix ((E → G) × G) ((E → G) × G) ℂ :=
  (pathCtrl ℂ p)ᴴ * ((1 : Matrix (E → G) (E → G) ℂ) ⊗ₖ
    exp ((-Complex.I * τ) • (lam • magneticControl ℂ D))) * pathCtrl ℂ p

/-- **The single-plaquette step is exact**: `U_p(x) |ψ⟩|e⟩ = |e⟩ e^{-i H_B(x) τ} |ψ⟩`.
Source: arXiv:1607.08121, lines 544–551. -/
theorem magneticStep_mul_attachKet (D : G →* Matrix n n ℂ) (lam τ : ℂ) {x y : V}
    (p : Λ.Path x y) :
    magneticStep D lam τ p * attachKet (Pi.single (1 : G) (1 : ℂ)) =
      attachKet (Pi.single (1 : G) (1 : ℂ)) * exp ((-Complex.I * τ) • magneticTerm D lam p) := by
  have hc : lam • magneticControl ℂ D =
      diagonal fun h ↦ lam * ((D h).trace + (D h⁻¹).trace) := by
    rw [magneticControl, ← diagonal_smul]
    rfl
  rw [magneticStep, hc]
  exact pathCtrl_digital_evolution p _ _

/-- **The single-plaquette steps are diagonal** on the links and the control together:
`U_p(x) |g⟩|h⟩ = e^{-i τ λ (Tr D(hol h) + Tr D((hol h)⁻¹))} |g⟩|h⟩` with `hol = hol_x(g)`. -/
theorem magneticStep_eq_diagonal (D : G →* Matrix n n ℂ) (lam τ : ℂ) {x y : V}
    (p : Λ.Path x y) :
    magneticStep D lam τ p = diagonal fun q : (E → G) × G ↦ Complex.exp (-Complex.I * τ *
      (lam * ((D (p.holonomy q.1 * q.2)).trace + (D (p.holonomy q.1 * q.2)⁻¹).trace))) := by
  have hc : lam • magneticControl ℂ D =
      diagonal fun h ↦ lam * ((D h).trace + (D h⁻¹).trace) := by
    rw [magneticControl, ← diagonal_smul]
    rfl
  rw [magneticStep, hc, exp_smul_diagonal, pathCtrl_eq,
    conjTranspose_ctrlMul_mul_kronecker_diagonal_mul_ctrlMul]

/-- **The single-plaquette steps commute** on the links and the control together, for any
state of the control. Source: arXiv:1607.08121, lines 554–556. -/
theorem commute_magneticStep (D : G →* Matrix n n ℂ) (lam τ : ℂ) {x y x' y' : V}
    (p : Λ.Path x y) (p' : Λ.Path x' y') :
    Commute (magneticStep D lam τ p) (magneticStep D lam τ p') := by
  rw [magneticStep_eq_diagonal, magneticStep_eq_diagonal]
  exact commute_diagonal _ _

/-- **The product of the single-plaquette steps does not depend on their order.**
Source: arXiv:1607.08121, lines 554–556. -/
theorem list_prod_magneticStep_perm (D : G →* Matrix n n ℂ) (lam τ : ℂ)
    (p : ∀ i, Λ.Path (s i) (t i)) {l l' : List P} (h : l.Perm l') :
    (l.map fun i ↦ magneticStep D lam τ (p i)).prod =
      (l'.map fun i ↦ magneticStep D lam τ (p i)).prod :=
  (h.map _).prod_eq' <|
    List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ ↦ commute_magneticStep _ _ _ _ _)

/-- **The magnetic step with one reused control is exact**: the single-plaquette steps
`U_p(x)`, one after another in any order with the same control, act on `|ψ⟩|e⟩` as
`e^{-i H_B τ} = ∏_x U_p(x)` on the links and return the control to `|e⟩`.
Source: arXiv:1607.08121, lines 554–556. -/
theorem list_prod_magneticStep_mul_attachKet [Fintype P]
    (D : G →* Matrix n n ℂ) (lam τ : ℂ) (p : ∀ i, Λ.Path (s i) (t i)) {l : List P}
    (hl : l.Nodup) (hmem : ∀ i, i ∈ l) :
    (l.map fun i ↦ magneticStep D lam τ (p i)).prod * attachKet (Pi.single (1 : G) (1 : ℂ)) =
      attachKet (Pi.single (1 : G) (1 : ℂ)) *
        exp ((-Complex.I * τ) • magneticHamiltonian D lam p) := by
  rw [list_prod_mul_attachKet fun i ↦ magneticStep_mul_attachKet D lam τ (p i),
    exp_smul_magneticHamiltonian D lam p hl hmem]

/-- **The single-plaquette step with its own control**: a register of controls, one for each
plaquette, and the plaquette `i` coupled to the control `i` alone. -/
def magneticStepAt [Fintype P] [DecidableEq P] (D : G →* Matrix n n ℂ) (lam τ : ℂ)
    (p : ∀ i, Λ.Path (s i) (t i)) (i : P) : Matrix ((E → G) × (P → G)) ((E → G) × (P → G)) ℂ :=
  (ctrlMul ℂ fun g ↦ (Pi.mulSingle i ((p i).holonomy g) : P → G))ᴴ *
    ((1 : Matrix (E → G) (E → G) ℂ) ⊗ₖ exp ((-Complex.I * τ) •
      (lam • diagonal fun h : P → G ↦ (D (h i)).trace + (D (h i)⁻¹).trace))) *
    ctrlMul ℂ fun g ↦ (Pi.mulSingle i ((p i).holonomy g) : P → G)

/-- The single-plaquette step with its own control acts on `|ψ⟩ ⊗ |e, …, e⟩` as
`e^{-i H_B(i) τ}` and returns every control to `|e⟩`. Source: arXiv:1607.08121, lines
544–551. -/
theorem magneticStepAt_mul_attachKet [Fintype P] [DecidableEq P] (D : G →* Matrix n n ℂ)
    (lam τ : ℂ) (p : ∀ i, Λ.Path (s i) (t i)) (i : P) :
    magneticStepAt D lam τ p i * attachKet (Pi.single (1 : P → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : P → G) (1 : ℂ)) *
        exp ((-Complex.I * τ) • magneticTerm D lam (p i)) := by
  rw [magneticStepAt, ← diagonal_smul]
  exact ctrlMul_mulSingle_digital_evolution i (fun g ↦ (p i).holonomy g)
    (fun h ↦ lam * ((D h).trace + (D h⁻¹).trace)) _

/-- **The magnetic step with one control for each plaquette is exact**: the single-plaquette
steps, each with its own control and in any order, act on `|ψ⟩ ⊗ |e, …, e⟩` as
`e^{-i H_B τ}` and return every control to `|e⟩`. Source: arXiv:1607.08121, lines 554–556. -/
theorem list_prod_magneticStepAt_mul_attachKet [Fintype P] [DecidableEq P]
    (D : G →* Matrix n n ℂ) (lam τ : ℂ) (p : ∀ i, Λ.Path (s i) (t i)) {l : List P}
    (hl : l.Nodup) (hmem : ∀ i, i ∈ l) :
    (l.map fun i ↦ magneticStepAt D lam τ p i).prod *
        attachKet (Pi.single (1 : P → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : P → G) (1 : ℂ)) *
        exp ((-Complex.I * τ) • magneticHamiltonian D lam p) := by
  rw [list_prod_mul_attachKet fun i ↦ magneticStepAt_mul_attachKet D lam τ p i,
    exp_smul_magneticHamiltonian D lam p hl hmem]

/-! ### The parallel scheme -/

variable {C : Type*} [Fintype C] [DecidableEq C]

variable (𝕜) in
/-- **The simultaneous interaction of several controls with one link each**: the control `j`
interacts with the link `ε j`, `|g⟩|h⟩ ↦ |g⟩|(g(ε j) h j)_j⟩`; a control with `ε j = none` rests.
For the links below the even plaquettes this is `𝒰_{1e}` of `U1edef` (arXiv:1607.08121,
lines 560–564). -/
def multiLinkCtrl [CommRing 𝕜] (ε : C → Option E) :
    Matrix ((E → G) × (C → G)) ((E → G) × (C → G)) 𝕜 :=
  ctrlMul 𝕜 fun g j ↦ (ε j).elim 1 g

/-- **The simultaneous interaction is the product of the single ones**, in any order:
`𝒰_{1e} = ∏_{x even} 𝒰_1(x)`, where `𝒰_1(x)` couples the control of `x` alone to its link.
Source: arXiv:1607.08121, `U1edef`–`U4edef`, lines 559–581. -/
theorem multiLinkCtrl_eq_list_prod [CommRing 𝕜] (ε : C → Option E) {l : List C} (hl : l.Nodup)
    (hmem : ∀ j, j ∈ l) :
    multiLinkCtrl 𝕜 (G := G) ε =
      (l.map fun j ↦ ctrlMul 𝕜 fun g : E → G ↦ Pi.mulSingle j ((ε j).elim 1 g)).prod :=
  (list_prod_ctrlMul_mulSingle (𝕜 := 𝕜) hl hmem fun j (g : E → G) ↦ (ε j).elim 1 g).symm

variable (𝕜) in
/-- **The parallel plaquette sequence**: every control `j` is translated by the holonomy of the
path `p i` of the plaquette `pos j = some i` in which it is placed; a control with `pos j = none`
rests. On the square lattice it is the product of the four simultaneous link interactions
(`LGT.Digital.parallelPlaquetteCtrl_eq`). -/
def parallelCtrl [CommRing 𝕜] (p : ∀ i, Λ.Path (s i) (t i)) (pos : C → Option P) :
    Matrix ((E → G) × (C → G)) ((E → G) × (C → G)) 𝕜 :=
  ctrlMul 𝕜 fun g j ↦ (pos j).elim 1 fun i ↦ (p i).holonomy g

/-- **The parallel plaquette sequence is the product of the single-plaquette sequences**, each
acting on its own control, in any order: the corrected second equality of `Upedef`,
`𝒰_□e = ∏_{x even} 𝒰_□(x)` (arXiv:1607.08121, lines 583–585). -/
theorem parallelCtrl_eq_list_prod [CommRing 𝕜] (p : ∀ i, Λ.Path (s i) (t i)) (pos : C → Option P)
    {l : List C} (hl : l.Nodup) (hmem : ∀ j, j ∈ l) :
    parallelCtrl 𝕜 (G := G) p pos =
      (l.map fun j ↦ ctrlMul 𝕜 fun g : E → G ↦
        Pi.mulSingle j ((pos j).elim 1 fun i ↦ (p i).holonomy g)).prod :=
  (list_prod_ctrlMul_mulSingle (𝕜 := 𝕜) hl hmem
    fun j (g : E → G) ↦ (pos j).elim 1 fun i ↦ (p i).holonomy g).symm

variable (𝕜) in
/-- **The parallel plaquette sequence of square plaquettes**, with links `ℓ₁ i`, `ℓ₂ i`, `ℓ₃ i`,
`ℓ₄ i`, and the controls placed in the plaquettes `pos j`: the four simultaneous link
interactions `𝒰_{1e}`, `𝒰_{2e}`, `𝒰†_{3e}`, `𝒰†_{4e}`, multiplied as
`𝒰_{1e} 𝒰_{2e} 𝒰†_{3e} 𝒰†_{4e}`, the order of `S_□` at line 525. Source: arXiv:1607.08121,
`U1edef`–`Upedef`, lines 559–585. -/
def parallelPlaquetteCtrl [CommRing 𝕜] [StarRing 𝕜] (ℓ₁ ℓ₂ ℓ₃ ℓ₄ : P → E) (pos : C → Option P) :
    Matrix ((E → G) × (C → G)) ((E → G) × (C → G)) 𝕜 :=
  multiLinkCtrl 𝕜 (fun j ↦ (pos j).map ℓ₁) * multiLinkCtrl 𝕜 (fun j ↦ (pos j).map ℓ₂) *
    (multiLinkCtrl 𝕜 fun j ↦ (pos j).map ℓ₃)ᴴ * (multiLinkCtrl 𝕜 fun j ↦ (pos j).map ℓ₄)ᴴ

/-- **The four simultaneous link interactions translate every control by the holonomy of its
plaquette**: when the plaquettes have the holonomy `g₁ g₂ g₃⁻¹ g₄⁻¹`,
`𝒰_{1e} 𝒰_{2e} 𝒰†_{3e} 𝒰†_{4e}` is the parallel plaquette sequence. Source: arXiv:1607.08121,
`Upedef`, lines 583–586, with the order of line 525. -/
theorem parallelPlaquetteCtrl_eq [CommRing 𝕜] [StarRing 𝕜] {p : ∀ i, Λ.Path (s i) (t i)}
    {ℓ₁ ℓ₂ ℓ₃ ℓ₄ : P → E} (h : ∀ (g : E → G) i,
      (p i).holonomy g = g (ℓ₁ i) * g (ℓ₂ i) * (g (ℓ₃ i))⁻¹ * (g (ℓ₄ i))⁻¹) (pos : C → Option P) :
    parallelPlaquetteCtrl 𝕜 (G := G) ℓ₁ ℓ₂ ℓ₃ ℓ₄ pos = parallelCtrl 𝕜 p pos := by
  simp only [parallelPlaquetteCtrl, multiLinkCtrl, conjTranspose_ctrlMul, ctrlMul_mul,
    parallelCtrl]
  congr 1
  funext g j
  cases hj : pos j <;> simp [hj, h, mul_assoc]

variable (𝕜) in
/-- **The magnetic operator of several controls**, `H̃_{B,e} = Σ_j Tr(Ũ_j + Ũ_j†)`, the sum over
the controls placed in a plaquette, with the term of the control `j` acting on that control
alone. Source: arXiv:1607.08121, line 589. -/
def parallelMagneticControl [CommRing 𝕜] (D : G →* Matrix n n 𝕜) (pos : C → Option P) :
    Matrix (C → G) (C → G) 𝕜 :=
  ∑ j, diagonal fun h : C → G ↦ (pos j).elim 0 fun _ ↦ (D (h j)).trace + (D (h j)⁻¹).trace

/-- **The parallel magnetic step** `𝒰_□e† e^{-i λ H̃_{B,e} τ} 𝒰_□e` with the controls placed in
the plaquettes `pos j`. Source: arXiv:1607.08121, lines 559–604. -/
def parallelMagneticStep (D : G →* Matrix n n ℂ) (lam τ : ℂ) (p : ∀ i, Λ.Path (s i) (t i))
    (pos : C → Option P) : Matrix ((E → G) × (C → G)) ((E → G) × (C → G)) ℂ :=
  (parallelCtrl ℂ p pos)ᴴ * ((1 : Matrix (E → G) (E → G) ℂ) ⊗ₖ
    exp ((-Complex.I * τ) • (lam • parallelMagneticControl ℂ D pos))) * parallelCtrl ℂ p pos

/-- **The parallel magnetic step is exact**: with every control in `|e⟩`, it acts on the links
as `e^{-i τ Σ_j H_B(pos j)}`, the sum over the controls placed in a plaquette, and returns every
control to `|e⟩`; for the even plaquettes this is `W_{Be}` (arXiv:1607.08121, `WBedef`,
lines 597–609). -/
theorem parallelMagneticStep_mul_attachKet (D : G →* Matrix n n ℂ) (lam τ : ℂ)
    (p : ∀ i, Λ.Path (s i) (t i)) (pos : C → Option P) :
    parallelMagneticStep D lam τ p pos * attachKet (Pi.single (1 : C → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : C → G) (1 : ℂ)) *
        exp ((-Complex.I * τ) • ∑ j, (pos j).elim 0 fun i ↦ magneticTerm D lam (p i)) := by
  have hc : lam • parallelMagneticControl ℂ D pos = diagonal fun h : C → G ↦
      ∑ j, (pos j).elim 0 fun _ ↦ lam * ((D (h j)).trace + (D (h j)⁻¹).trace) := by
    rw [parallelMagneticControl, ← diagonal_finsetSum, ← diagonal_smul]
    congr 1
    funext h
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by cases pos j <;> simp
  have hs : ∑ j, ((pos j).elim 0 fun i ↦ magneticTerm D lam (p i)) =
      diagonal fun g : E → G ↦ ∑ j, (pos j).elim 0 fun _ ↦
        lam * ((D ((pos j).elim 1 fun i ↦ (p i).holonomy g)).trace +
          (D ((pos j).elim 1 fun i ↦ (p i).holonomy g)⁻¹).trace) := by
    rw [diagonal_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases pos j with
    | none => exact diagonal_zero.symm
    | some i => rfl
  rw [parallelMagneticStep, hc, hs, parallelCtrl]
  exact ctrlMul_digital_evolution _
    (fun h : C → G ↦ ∑ j, (pos j).elim 0 fun _ ↦ lam * ((D (h j)).trace + (D (h j)⁻¹).trace)) _

omit [Fintype G] [DecidableEq E] [DecidableEq C] in
/-- The magnetic terms of placed controls add up to a diagonal matrix. -/
theorem exists_sum_magneticTerm_eq_diagonal (D : G →* Matrix n n ℂ) (lam : ℂ)
    (p : ∀ i, Λ.Path (s i) (t i)) (pos : C → Option P) :
    ∃ F, ∑ j, ((pos j).elim 0 fun i ↦ magneticTerm D lam (p i)) = diagonal F := by
  refine ⟨fun g ↦ ∑ j, (pos j).elim 0 fun i ↦
    lam * ((D ((p i).holonomy g)).trace + (D ((p i).holonomy g)⁻¹).trace), ?_⟩
  rw [diagonal_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases pos j with
  | none => exact diagonal_zero.symm
  | some i => rfl

omit [DecidableEq C] in
/-- **`W_{Be}` and `W_{Bo}` commute**: the evolutions of the links by the magnetic terms of two
placements of the controls commute. Source: arXiv:1607.08121, line 709. -/
theorem commute_exp_smul_sum_magneticTerm {C' : Type*} [Fintype C'] (D : G →* Matrix n n ℂ)
    (lam c : ℂ) (p : ∀ i, Λ.Path (s i) (t i)) (pos : C → Option P) (pos' : C' → Option P) :
    Commute (exp (c • ∑ j, (pos j).elim 0 fun i ↦ magneticTerm D lam (p i)))
      (exp (c • ∑ j, (pos' j).elim 0 fun i ↦ magneticTerm D lam (p i))) := by
  obtain ⟨F, hF⟩ := exists_sum_magneticTerm_eq_diagonal D lam p pos
  obtain ⟨F', hF'⟩ := exists_sum_magneticTerm_eq_diagonal D lam p pos'
  rw [hF, hF', exp_smul_diagonal, exp_smul_diagonal]
  exact commute_diagonal _ _

/-- **Two parallel steps with the same controls compose**: the controls, back in `|e⟩` after the
first step, are moved to the plaquettes `pos'` for the second, and the two steps act on the
links as `e^{-i τ (Σ_j H_B(pos j) + Σ_j H_B(pos' j))}`. Source: arXiv:1607.08121, lines
554–556 and 611. -/
theorem parallelMagneticStep_mul_parallelMagneticStep_mul_attachKet (D : G →* Matrix n n ℂ)
    (lam τ : ℂ) (p : ∀ i, Λ.Path (s i) (t i)) (pos pos' : C → Option P) :
    parallelMagneticStep D lam τ p pos * parallelMagneticStep D lam τ p pos' *
        attachKet (Pi.single (1 : C → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : C → G) (1 : ℂ)) * exp ((-Complex.I * τ) •
        (∑ j, ((pos j).elim 0 fun i ↦ magneticTerm D lam (p i)) +
          ∑ j, (pos' j).elim 0 fun i ↦ magneticTerm D lam (p i))) := by
  obtain ⟨F, hF⟩ := exists_sum_magneticTerm_eq_diagonal D lam p pos
  obtain ⟨F', hF'⟩ := exists_sum_magneticTerm_eq_diagonal D lam p pos'
  rw [Matrix.mul_assoc, parallelMagneticStep_mul_attachKet, ← Matrix.mul_assoc,
    parallelMagneticStep_mul_attachKet, Matrix.mul_assoc, hF, hF', diagonal_add,
    exp_smul_diagonal_add]

end Magnetic

/-! ### The even–odd scheme -/

/-- **An even–odd splitting of the plaquettes** for the parallel scheme with one control in each
even plaquette: a parity of the plaquettes, and a way of moving the controls from the even
plaquettes such that every odd plaquette is reached by exactly one control. A control `j` with
`move j = none` rests during the odd step: an open lattice can have more even than odd plaquettes.
Source: arXiv:1607.08121, lines 437–442, 554–556 and 611. -/
structure EvenOddSplitting (P : Type*) where
  /-- The parity of a plaquette. -/
  parity : P → ZMod 2
  /-- The odd plaquette to which the control of an even plaquette is moved. -/
  move : {i // parity i = 0} → Option {i // ¬parity i = 0}
  /-- Every odd plaquette is reached by exactly one control. -/
  existsUnique_move : ∀ i, ∃! j, move j = some i

namespace EvenOddSplitting

variable {P : Type*} (Ω : EvenOddSplitting P)

/-- **The even plaquettes**; they index the controls of the parallel scheme. Source:
arXiv:1607.08121, lines 437–442 and 556. -/
abbrev Even : Type _ :=
  {i // Ω.parity i = 0}

/-- The placement of the controls in the even plaquettes. -/
def evenPos (j : Ω.Even) : Option P :=
  some j.val

/-- The placement of the controls in the odd plaquettes. -/
def oddPos (j : Ω.Even) : Option P :=
  (Ω.move j).map Subtype.val

/-- **The controls in the odd plaquettes visit each of them once**: a sum over the controls of a
function of the odd plaquette they are placed in is the sum over the odd plaquettes. -/
theorem sum_elim_oddPos [Fintype P] {M : Type*} [AddCommMonoid M] (f : P → M) :
    ∑ j, (Ω.oddPos j).elim 0 f = ∑ i : {i // ¬Ω.parity i = 0}, f i.val := by
  classical
  have h1 : ∀ j, (Ω.oddPos j).elim 0 f =
      ∑ i : {i // ¬Ω.parity i = 0}, if Ω.move j = some i then f i.val else 0 := fun j ↦ by
    rw [oddPos]
    cases Ω.move j with
    | none => simp
    | some i => simp [Finset.sum_ite_eq]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨j, hj, hu⟩ := Ω.existsUnique_move i
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ ite_eq_right fun h ↦ hj' (hu j' h))
    (fun h ↦ absurd (Finset.mem_univ j) h), ite_eq_left hj]

/-- **The even and the odd plaquettes are all plaquettes**: `Σ_{even} f + Σ_{odd} f = Σ f`, both
sums taken over the controls. Source: arXiv:1607.08121, lines 437–442. -/
theorem sum_evenPos_add_sum_oddPos [Fintype P] {M : Type*} [AddCommMonoid M] (f : P → M) :
    ∑ j, (Ω.evenPos j).elim 0 f + ∑ j, (Ω.oddPos j).elim 0 f = ∑ i, f i := by
  rw [sum_elim_oddPos, ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ Ω.parity i = 0)]
  rfl

variable [Fintype P] [DecidableEq P] {V E n : Type*} [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} [Fintype n] [DecidableEq n] {s t : P → V} (p : ∀ i, Λ.Path (s i) (t i))

/-- **The even–odd magnetic step is exact** on every lattice, for every even–odd splitting of the
plaquettes: the parallel step on the even plaquettes and the parallel step on the odd ones, with
the same controls moved in between, act on `|ψ⟩ ⊗ |e, …, e⟩` as
`W_B = W_{Be} W_{Bo} = e^{-i H_B τ}` and return every control to `|e⟩`. Here the odd step is
applied first, as in `W_B = W_{Be} W_{Bo}` of `EqSeq`. Source: arXiv:1607.08121, lines 554–611
and 704–709. -/
theorem evenOdd_magnetic_evolution (D : G →* Matrix n n ℂ) (lam τ : ℂ) :
    parallelMagneticStep D lam τ p Ω.evenPos * parallelMagneticStep D lam τ p Ω.oddPos *
        attachKet (Pi.single (1 : Ω.Even → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : Ω.Even → G) (1 : ℂ)) *
        exp ((-Complex.I * τ) • magneticHamiltonian D lam p) := by
  rw [parallelMagneticStep_mul_parallelMagneticStep_mul_attachKet,
    Ω.sum_evenPos_add_sum_oddPos, magneticHamiltonian]

/-- **The even–odd magnetic step in the other order**: the even step first, then the odd
one, as in the description of the scheme. Source: arXiv:1607.08121, lines 554–611. -/
theorem oddEven_magnetic_evolution (D : G →* Matrix n n ℂ) (lam τ : ℂ) :
    parallelMagneticStep D lam τ p Ω.oddPos * parallelMagneticStep D lam τ p Ω.evenPos *
        attachKet (Pi.single (1 : Ω.Even → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : Ω.Even → G) (1 : ℂ)) *
        exp ((-Complex.I * τ) • magneticHamiltonian D lam p) := by
  rw [parallelMagneticStep_mul_parallelMagneticStep_mul_attachKet, add_comm,
    Ω.sum_evenPos_add_sum_oddPos, magneticHamiltonian]

end EvenOddSplitting

end Digital

end LGT
