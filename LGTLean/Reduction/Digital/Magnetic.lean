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
* **the even–odd scheme**: on the `L × L` torus with `L` even, the controls sit in the even
  plaquettes, then move one plaquette to the right, onto the odd ones; the two parallel steps
  compose to `W_B = W_{Be} W_{Bo} = e^{-i H_B τ}` in either order
  (`LGT.Digital.evenOdd_magnetic_evolution`).

The claims of the source on links are checked on the torus: a plaquette term depends on the
four links of its plaquette only; every horizontal link `(w, 1)` is a link of the plaquettes at
`w` and `w - 2̂` and every vertical link `(w, 2)` of those at `w` and `w - 1̂`; for `L` even,
distinct plaquettes of the same parity share no link, and every link lies in exactly one even
and one odd plaquette. The algebra does not need the parity split: with a register of controls,
`LGT.Digital.parallelMagneticStep_mul_attachKet` holds for every placement, including all
plaquettes at once, since the interactions of a link with several controls commute. The split
is needed by the implementation, where a link interacts with one control at a time.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the magnetic
Hamiltonian (lines 389–398), the even and odd parts `H_{Be}`, `H_{Bo}` (lines 435–447), the
product over plaquettes and the even–odd split (lines 554–556), the parallel sequence
`U1edef`–`WBedef` (lines 559–611), and `W_B = W_{Be} W_{Bo}`, `[W_{Be}, W_{Bo}] = 0` in `EqSeq`
(lines 704–709).

**Scope restriction (finite groups, even torus):** `G` is finite, as in
`LGTLean.Reduction.Digital.Plaquette`; the even–odd split is stated on the `L × L` torus with
`L` even, where the parity of a plaquette is defined; the source takes the vertices in `ℤ²`
(lines 149–152) and counts the plaquettes and links of an open `L × L` lattice (line 1490).
**Local fix (operator order):** `𝒰_□e` is `𝒰_{1e} 𝒰_{2e} 𝒰†_{3e} 𝒰†_{4e}`, the order of
`S_□` at line 525, not the reversed order of `Upedef` (lines 583–585), whose second equality is a
product of the `𝒰_□(x)`, not of the `𝒰_p(x)`. Both are documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.Digital.magneticTerm`, `LGT.Digital.magneticHamiltonian` — `H_B(x)` and `H_B = Σ_x H_B(x)`.
* `LGT.Digital.magneticStep` — the single-plaquette step `U_p(x)` with one control.
* `LGT.Digital.magneticStepAt` — the single-plaquette step with a control for each plaquette.
* `LGT.Digital.multiLinkCtrl` — `𝒰_{ke}`, every control interacting with one link.
* `LGT.Digital.parallelCtrl`, `LGT.Digital.parallelPlaquetteCtrl` — `𝒰_□e`.
* `LGT.Digital.parallelMagneticControl`, `LGT.Digital.parallelMagneticStep` — `H̃_{B,e}` and
  `𝒰_□e† e^{-i H̃_{B,e} τ} 𝒰_□e`.
* `LGT.Digital.plaquetteLinks`, `LGT.Digital.plaquetteParity`, `LGT.Digital.EvenPlaquette`.

## Main results

* `LGT.Digital.exp_smul_magneticHamiltonian` — `e^{c H_B} = ∏_x e^{c H_B(x)}`, in any order.
* `LGT.Digital.list_prod_magneticStep_mul_attachKet` — `∏_x U_p(x) = e^{-i H_B τ}` on `|e⟩`.
* `LGT.Digital.list_prod_magneticStepAt_mul_attachKet` — the same with a control per plaquette.
* `LGT.Digital.commute_magneticStep`, `LGT.Digital.list_prod_magneticStep_perm` — the steps
  commute.
* `LGT.Digital.multiLinkCtrl_eq_list_prod`, `LGT.Digital.parallelCtrl_eq_list_prod`,
  `LGT.Digital.parallelPlaquetteCtrl_eq` — `U1edef`–`Upedef`.
* `LGT.Digital.parallelMagneticStep_mul_attachKet` — `W_{Be}` (`WBedef`).
* `LGT.Digital.disjoint_plaquetteLinks`,
  `LGT.Digital.existsUnique_plaquetteParity_mem_plaquetteLinks` — the links of the even and odd
  plaquettes.
* `LGT.Digital.evenOdd_magnetic_evolution`, `LGT.Digital.oddEven_magnetic_evolution` —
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

/-- **A parallel digital step**: the controls `j` are translated together by `c j`, and
`e^{s Σ_j f_j}` acts on the controls, `f_j` acting on the control `j`; the step acts on
`|ψ⟩ ⊗ |e, …, e⟩` as `e^{s Σ_j f(c j)}` and returns every control to `|e⟩`. -/
theorem ctrlMul_pi_digital_evolution (c : C → X → G) (f : G → ℂ) (s : ℂ) :
    (ctrlMul ℂ fun x j ↦ c j x)ᴴ *
        ((1 : Matrix X X ℂ) ⊗ₖ exp (s • diagonal fun h : C → G ↦ ∑ j, f (h j))) *
        (ctrlMul ℂ fun x j ↦ c j x) * attachKet (Pi.single (1 : C → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : C → G) (1 : ℂ)) * exp (s • diagonal fun x ↦ ∑ j, f (c j x)) :=
  ctrlMul_digital_evolution (fun x j ↦ c j x) (fun h ↦ ∑ j, f (h j)) s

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
interacts with the link `ε j`, `|g⟩|h⟩ ↦ |g⟩|(g(ε j) h j)_j⟩`. For the links below the even
plaquettes this is `𝒰_{1e}` of `U1edef` (arXiv:1607.08121, lines 560–564). -/
def multiLinkCtrl [CommRing 𝕜] (ε : C → E) :
    Matrix ((E → G) × (C → G)) ((E → G) × (C → G)) 𝕜 :=
  ctrlMul 𝕜 fun g j ↦ g (ε j)

/-- **The simultaneous interaction is the product of the single ones**, in any order:
`𝒰_{1e} = ∏_{x even} 𝒰_1(x)`, where `𝒰_1(x)` couples the control of `x` alone to its link.
Source: arXiv:1607.08121, `U1edef`–`U4edef`, lines 559–581. -/
theorem multiLinkCtrl_eq_list_prod [CommRing 𝕜] (ε : C → E) {l : List C} (hl : l.Nodup)
    (hmem : ∀ j, j ∈ l) :
    multiLinkCtrl 𝕜 (G := G) ε =
      (l.map fun j ↦ ctrlMul 𝕜 fun g : E → G ↦ Pi.mulSingle j (g (ε j))).prod :=
  (list_prod_ctrlMul_mulSingle (𝕜 := 𝕜) hl hmem fun j (g : E → G) ↦ g (ε j)).symm

variable (𝕜) in
/-- **The parallel plaquette sequence**: every control `j` is translated by the holonomy of the
path `p (pos j)` of the plaquette in which it is placed. On the square lattice it is the
product of the four simultaneous link interactions
(`LGT.Digital.parallelPlaquetteCtrl_eq`). -/
def parallelCtrl [CommRing 𝕜] (p : ∀ i, Λ.Path (s i) (t i)) (pos : C → P) :
    Matrix ((E → G) × (C → G)) ((E → G) × (C → G)) 𝕜 :=
  ctrlMul 𝕜 fun g j ↦ (p (pos j)).holonomy g

/-- **The parallel plaquette sequence is the product of the single-plaquette sequences**, each
acting on its own control, in any order: the corrected second equality of `Upedef`,
`𝒰_□e = ∏_{x even} 𝒰_□(x)` (arXiv:1607.08121, lines 583–585). -/
theorem parallelCtrl_eq_list_prod [CommRing 𝕜] (p : ∀ i, Λ.Path (s i) (t i)) (pos : C → P)
    {l : List C} (hl : l.Nodup) (hmem : ∀ j, j ∈ l) :
    parallelCtrl 𝕜 (G := G) p pos =
      (l.map fun j ↦ ctrlMul 𝕜 fun g : E → G ↦ Pi.mulSingle j ((p (pos j)).holonomy g)).prod :=
  (list_prod_ctrlMul_mulSingle (𝕜 := 𝕜) hl hmem fun j (g : E → G) ↦ (p (pos j)).holonomy g).symm

variable (𝕜) in
/-- **The magnetic operator of several controls**, `H̃_{B,e} = Σ_j Tr(Ũ_j + Ũ_j†)`, with the
term of the control `j` acting on that control alone. Source: arXiv:1607.08121, lines
589. -/
def parallelMagneticControl [CommRing 𝕜] (D : G →* Matrix n n 𝕜) :
    Matrix (C → G) (C → G) 𝕜 :=
  ∑ j, diagonal fun h : C → G ↦ (D (h j)).trace + (D (h j)⁻¹).trace

/-- **The parallel magnetic step** `𝒰_□e† e^{-i λ H̃_{B,e} τ} 𝒰_□e` with the controls placed in
the plaquettes `pos j`. Source: arXiv:1607.08121, lines 559–604. -/
def parallelMagneticStep (D : G →* Matrix n n ℂ) (lam τ : ℂ) (p : ∀ i, Λ.Path (s i) (t i))
    (pos : C → P) : Matrix ((E → G) × (C → G)) ((E → G) × (C → G)) ℂ :=
  (parallelCtrl ℂ p pos)ᴴ * ((1 : Matrix (E → G) (E → G) ℂ) ⊗ₖ
    exp ((-Complex.I * τ) • (lam • parallelMagneticControl ℂ D))) * parallelCtrl ℂ p pos

/-- **The parallel magnetic step is exact**: with every control in `|e⟩`, it acts on the links
as `e^{-i τ Σ_j H_B(pos j)}` and returns every control to `|e⟩`; for the even plaquettes this
is `W_{Be}` (arXiv:1607.08121, `WBedef`, lines 597–609). -/
theorem parallelMagneticStep_mul_attachKet (D : G →* Matrix n n ℂ) (lam τ : ℂ)
    (p : ∀ i, Λ.Path (s i) (t i)) (pos : C → P) :
    parallelMagneticStep D lam τ p pos * attachKet (Pi.single (1 : C → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : C → G) (1 : ℂ)) *
        exp ((-Complex.I * τ) • ∑ j, magneticTerm D lam (p (pos j))) := by
  have hc : lam • parallelMagneticControl ℂ D =
      diagonal fun h : C → G ↦ ∑ j, lam * ((D (h j)).trace + (D (h j)⁻¹).trace) := by
    rw [parallelMagneticControl, ← diagonal_finsetSum, ← diagonal_smul]
    congr 1
    funext h
    simp [Finset.mul_sum]
  rw [parallelMagneticStep, hc, sum_magneticTerm_eq_diagonal, parallelCtrl]
  exact ctrlMul_pi_digital_evolution (fun j (g : E → G) ↦ (p (pos j)).holonomy g)
    (fun h ↦ lam * ((D h).trace + (D h⁻¹).trace)) (-Complex.I * τ)

/-- **Two parallel steps with the same controls compose**: the controls, back in `|e⟩` after the
first step, are moved to the plaquettes `pos'` for the second, and the two steps act on the
links as `e^{-i τ (Σ_j H_B(pos j) + Σ_j H_B(pos' j))}`. Source: arXiv:1607.08121, lines
554–556 and 611. -/
theorem parallelMagneticStep_mul_parallelMagneticStep_mul_attachKet (D : G →* Matrix n n ℂ)
    (lam τ : ℂ) (p : ∀ i, Λ.Path (s i) (t i)) (pos pos' : C → P) :
    parallelMagneticStep D lam τ p pos * parallelMagneticStep D lam τ p pos' *
        attachKet (Pi.single (1 : C → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : C → G) (1 : ℂ)) * exp ((-Complex.I * τ) •
        (∑ j, magneticTerm D lam (p (pos j)) + ∑ j, magneticTerm D lam (p (pos' j)))) := by
  rw [Matrix.mul_assoc, parallelMagneticStep_mul_attachKet, ← Matrix.mul_assoc,
    parallelMagneticStep_mul_attachKet, Matrix.mul_assoc, sum_magneticTerm_eq_diagonal,
    sum_magneticTerm_eq_diagonal, diagonal_add,
    exp_smul_diagonal_add]

end Magnetic

/-! ### The square lattice: links of the plaquettes and their parity -/

section Torus

variable {L : ℕ}

/-- The links of the plaquette at `v`: `(v, 1)`, `(v + 1̂, 2)`, `(v + 2̂, 1)` and `(v, 2)`. -/
def plaquetteLinks (v : ZMod L × ZMod L) : Finset ((ZMod L × ZMod L) × Bool) :=
  {(v, false), ((v.1 + 1, v.2), true), ((v.1, v.2 + 1), false), (v, true)}

omit [DecidableEq G] [Fintype G] in
/-- **A plaquette acts on its own links only**: its holonomy depends on the configuration of its
four links alone. -/
theorem holonomy_squarePlaquette_congr {v : ZMod L × ZMod L}
    {g g' : (ZMod L × ZMod L) × Bool → G} (h : ∀ e ∈ plaquetteLinks v, g e = g' e) :
    (squarePlaquette v).holonomy g = (squarePlaquette v).holonomy g' := by
  simp only [holonomy_squarePlaquette]
  rw [h _ (by simp [plaquetteLinks]), h ((v.1 + 1, v.2), true) (by simp [plaquetteLinks]),
    h ((v.1, v.2 + 1), false) (by simp [plaquetteLinks]), h (v, true) (by simp [plaquetteLinks])]

/-- **A horizontal link lies in two plaquettes**: `(w, 1)` is a link of the plaquettes at `w`
and at `w - 2̂`. Source: arXiv:1607.08121, line 554. -/
theorem mem_plaquetteLinks_false {v w : ZMod L × ZMod L} :
    (w, false) ∈ plaquetteLinks v ↔ v = w ∨ v = (w.1, w.2 - 1) := by
  simp only [plaquetteLinks, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    eq_sub_iff_add_eq]
  grind

/-- **A vertical link lies in two plaquettes**: `(w, 2)` is a link of the plaquettes at `w`
and at `w - 1̂`. Source: arXiv:1607.08121, line 554. -/
theorem mem_plaquetteLinks_true {v w : ZMod L × ZMod L} :
    (w, true) ∈ plaquetteLinks v ↔ v = w ∨ v = (w.1 - 1, w.2) := by
  simp only [plaquetteLinks, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    eq_sub_iff_add_eq]
  grind

/-- **The parity of a plaquette**, `x₁ + x₂ mod 2`, defined on the torus when `L` is even.
Source: arXiv:1607.08121, lines 437–442 and 554. -/
def plaquetteParity (hL : 2 ∣ L) (v : ZMod L × ZMod L) : ZMod 2 :=
  ZMod.castHom hL (ZMod 2) (v.1 + v.2)

/-- Every plaquette is even or odd. -/
theorem plaquetteParity_eq_zero_or_eq_one (hL : 2 ∣ L) (v : ZMod L × ZMod L) :
    plaquetteParity hL v = 0 ∨ plaquetteParity hL v = 1 := by
  generalize plaquetteParity hL v = p
  revert p
  decide

theorem plaquetteParity_add (hL : 2 ∣ L) (v w : ZMod L × ZMod L) :
    plaquetteParity hL (v + w) = plaquetteParity hL v + plaquetteParity hL w := by
  simp only [plaquetteParity, Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem plaquetteParity_mk_sub_one (hL : 2 ∣ L) (a b : ZMod L) :
    plaquetteParity hL (a - 1, b) = plaquetteParity hL (a, b) + 1 := by
  simp only [plaquetteParity, map_add, map_sub, map_one]
  generalize ZMod.castHom hL (ZMod 2) a = x
  generalize ZMod.castHom hL (ZMod 2) b = y
  revert x y
  decide

theorem plaquetteParity_mk_mk_sub_one (hL : 2 ∣ L) (a b : ZMod L) :
    plaquetteParity hL (a, b - 1) = plaquetteParity hL (a, b) + 1 := by
  simp only [plaquetteParity, map_add, map_sub, map_one]
  generalize ZMod.castHom hL (ZMod 2) a = x
  generalize ZMod.castHom hL (ZMod 2) b = y
  revert x y
  decide

private theorem ne_add_one_zmod_two (x : ZMod 2) : x ≠ x + 1 := by
  revert x
  decide

/-- **Plaquettes of the same parity share no link**: the stators of all even plaquettes, or of
all odd ones, can be created at once, each link belonging to one stator. Source:
arXiv:1607.08121, line 554. -/
theorem disjoint_plaquetteLinks (hL : 2 ∣ L) {v w : ZMod L × ZMod L} (hvw : v ≠ w)
    (hp : plaquetteParity hL v = plaquetteParity hL w) :
    Disjoint (plaquetteLinks v) (plaquetteLinks w) := by
  rw [Finset.disjoint_left]
  rintro ⟨u, (_ | _)⟩ hv hw
  · rw [mem_plaquetteLinks_false] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact hvw rfl
    · exact ne_add_one_zmod_two _ (hp.trans (plaquetteParity_mk_mk_sub_one hL _ _))
    · exact ne_add_one_zmod_two _ (hp.symm.trans (plaquetteParity_mk_mk_sub_one hL _ _))
    · exact hvw rfl
  · rw [mem_plaquetteLinks_true] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact hvw rfl
    · exact ne_add_one_zmod_two _ (hp.trans (plaquetteParity_mk_sub_one hL _ _))
    · exact ne_add_one_zmod_two _ (hp.symm.trans (plaquetteParity_mk_sub_one hL _ _))
    · exact hvw rfl

/-- **Every link lies in exactly one plaquette of each parity**, so that every link takes part
in one stator of the even step and one of the odd step. Source: arXiv:1607.08121, line 554. -/
theorem existsUnique_plaquetteParity_mem_plaquetteLinks (hL : 2 ∣ L)
    (e : (ZMod L × ZMod L) × Bool) (a : ZMod 2) :
    ∃! v, plaquetteParity hL v = a ∧ e ∈ plaquetteLinks v := by
  obtain ⟨u, b⟩ := e
  have key : ∀ x y : ZMod 2, y = x + 1 → (x = a ∨ y = a) ∧ ¬(x = a ∧ y = a) := by
    revert a
    decide
  cases b
  · obtain ⟨hex, huniq⟩ := key _ _ (plaquetteParity_mk_mk_sub_one hL u.1 u.2)
    simp only [mem_plaquetteLinks_false]
    rcases hex with h | h
    · refine ⟨u, ⟨h, Or.inl rfl⟩, ?_⟩
      rintro v ⟨hv, rfl | rfl⟩
      · rfl
      · exact absurd ⟨h, hv⟩ huniq
    · refine ⟨(u.1, u.2 - 1), ⟨h, Or.inr rfl⟩, ?_⟩
      rintro v ⟨hv, rfl | rfl⟩
      · exact absurd ⟨hv, h⟩ huniq
      · rfl
  · obtain ⟨hex, huniq⟩ := key _ _ (plaquetteParity_mk_sub_one hL u.1 u.2)
    simp only [mem_plaquetteLinks_true]
    rcases hex with h | h
    · refine ⟨u, ⟨h, Or.inl rfl⟩, ?_⟩
      rintro v ⟨hv, rfl | rfl⟩
      · rfl
      · exact absurd ⟨h, hv⟩ huniq
    · refine ⟨(u.1 - 1, u.2), ⟨h, Or.inr rfl⟩, ?_⟩
      rintro v ⟨hv, rfl | rfl⟩
      · exact absurd ⟨hv, h⟩ huniq
      · rfl

/-! ### The even–odd scheme on the square lattice -/

variable [NeZero L] {n : Type*} [Fintype n] [DecidableEq n]

variable (𝕜) in
/-- **The parallel plaquette sequence on the square lattice**, the controls placed in the
plaquettes `pos j`: the four simultaneous link interactions `𝒰_{1e}`, `𝒰_{2e}`, `𝒰†_{3e}`,
`𝒰†_{4e}`, multiplied as `𝒰_{1e} 𝒰_{2e} 𝒰†_{3e} 𝒰†_{4e}`, the order of `S_□` at line 525.
Source: arXiv:1607.08121, `U1edef`–`Upedef`, lines 559–585. -/
def parallelPlaquetteCtrl [CommRing 𝕜] [StarRing 𝕜] (pos : C → ZMod L × ZMod L) :
    Matrix (((ZMod L × ZMod L) × Bool → G) × (C → G))
      (((ZMod L × ZMod L) × Bool → G) × (C → G)) 𝕜 :=
  multiLinkCtrl 𝕜 (fun j ↦ (pos j, false)) *
    multiLinkCtrl 𝕜 (fun j ↦ (((pos j).1 + 1, (pos j).2), true)) *
    (multiLinkCtrl 𝕜 fun j ↦ (((pos j).1, (pos j).2 + 1), false))ᴴ *
    (multiLinkCtrl 𝕜 fun j ↦ (pos j, true))ᴴ

/-- **The four simultaneous link interactions translate every control by the holonomy of its
plaquette**: `𝒰_{1e} 𝒰_{2e} 𝒰†_{3e} 𝒰†_{4e}` is the parallel plaquette sequence.
Source: arXiv:1607.08121, `Upedef`, lines 583–586, with the order of line 525. -/
theorem parallelPlaquetteCtrl_eq [CommRing 𝕜] [StarRing 𝕜] (pos : C → ZMod L × ZMod L) :
    parallelPlaquetteCtrl 𝕜 (G := G) pos = parallelCtrl 𝕜 squarePlaquette pos := by
  simp only [parallelPlaquetteCtrl, multiLinkCtrl, conjTranspose_ctrlMul, ctrlMul_mul,
    parallelCtrl]
  congr 1
  funext g j
  simp [holonomy_squarePlaquette, mul_assoc]

/-- **The even plaquettes**, those with `x₁ + x₂` even, on the `L × L` torus with `L` even;
they index the controls of the parallel scheme. Source: arXiv:1607.08121, lines 437–442
and 556. -/
abbrev EvenPlaquette (hL : 2 ∣ L) : Type :=
  {v : ZMod L × ZMod L // plaquetteParity hL v = 0}

/-- Moving the controls one plaquette to the right takes the even plaquettes to the odd ones.
Source: arXiv:1607.08121, lines 554–556 and 611. -/
def evenToOdd (hL : 2 ∣ L) :
    EvenPlaquette hL ≃ {v : ZMod L × ZMod L // ¬plaquetteParity hL v = 0} :=
  (Equiv.addRight ((1, 0) : ZMod L × ZMod L)).subtypeEquiv fun v ↦ by
    have h10 : plaquetteParity hL ((1, 0) : ZMod L × ZMod L) = 1 := by
      change ZMod.castHom hL (ZMod 2) (1 + 0) = 1
      rw [add_zero, map_one]
    rw [Equiv.coe_addRight, plaquetteParity_add, h10]
    generalize plaquetteParity hL v = x
    revert x
    decide

omit [Fintype G] in
/-- **The even and the odd plaquettes make up the magnetic Hamiltonian**:
`H_{Be} + H_{Bo} = H_B`, the odd plaquettes reached by moving the controls one plaquette to the
right. Source: arXiv:1607.08121, lines 437–442. -/
theorem sum_magneticTerm_even_add_odd (hL : 2 ∣ L) [CommRing 𝕜] (D : G →* Matrix n n 𝕜)
    (lam : 𝕜) :
    ∑ j : EvenPlaquette hL, magneticTerm D lam (squarePlaquette j.val) +
        ∑ j : EvenPlaquette hL, magneticTerm D lam (squarePlaquette (j.val + (1, 0))) =
      magneticHamiltonian D lam squarePlaquette := by
  rw [magneticHamiltonian, ← Fintype.sum_subtype_add_sum_subtype
    (fun v ↦ plaquetteParity hL v = 0)]
  congr 1
  exact Fintype.sum_equiv (evenToOdd hL) _ _ fun j ↦ rfl

/-- **`W_{Be}` and `W_{Bo}` commute**: the evolutions of the links by two sums of magnetic terms
commute. Source: arXiv:1607.08121, line 709. -/
theorem commute_exp_smul_sum_magneticTerm {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (D : G →* Matrix n n ℂ) (lam c : ℂ) (q : ι → ZMod L × ZMod L)
    (q' : ι' → ZMod L × ZMod L) :
    Commute (exp (c • ∑ j, magneticTerm D lam (squarePlaquette (q j))))
      (exp (c • ∑ j, magneticTerm D lam (squarePlaquette (q' j)))) := by
  rw [sum_magneticTerm_eq_diagonal, sum_magneticTerm_eq_diagonal, exp_smul_diagonal,
    exp_smul_diagonal]
  exact commute_diagonal _ _

/-- **The even–odd magnetic step is exact**: the parallel step on the even plaquettes and the
parallel step on the odd ones, with the same controls moved one plaquette to the right in
between, act on `|ψ⟩ ⊗ |e, …, e⟩` as `W_B = W_{Be} W_{Bo} = e^{-i H_B τ}` and return every
control to `|e⟩`. Here the odd step is applied first, as in `W_B = W_{Be} W_{Bo}` of `EqSeq`.
Source: arXiv:1607.08121, lines 554–611 and 704–709. -/
theorem evenOdd_magnetic_evolution (hL : 2 ∣ L) (D : G →* Matrix n n ℂ) (lam τ : ℂ) :
    parallelMagneticStep D lam τ squarePlaquette (Subtype.val : EvenPlaquette hL → _) *
        parallelMagneticStep D lam τ squarePlaquette
          (fun j : EvenPlaquette hL ↦ j.val + (1, 0)) *
        attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) *
        exp ((-Complex.I * τ) • magneticHamiltonian D lam squarePlaquette) := by
  rw [parallelMagneticStep_mul_parallelMagneticStep_mul_attachKet,
    sum_magneticTerm_even_add_odd]

/-- **The even–odd magnetic step in the other order**: the even step first, then the odd
one, as in the description of the scheme. Source: arXiv:1607.08121, lines 554–611. -/
theorem oddEven_magnetic_evolution (hL : 2 ∣ L) (D : G →* Matrix n n ℂ) (lam τ : ℂ) :
    parallelMagneticStep D lam τ squarePlaquette
          (fun j : EvenPlaquette hL ↦ j.val + (1, 0)) *
        parallelMagneticStep D lam τ squarePlaquette (Subtype.val : EvenPlaquette hL → _) *
        attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) *
        exp ((-Complex.I * τ) • magneticHamiltonian D lam squarePlaquette) := by
  rw [parallelMagneticStep_mul_parallelMagneticStep_mul_attachKet, add_comm,
    sum_magneticTerm_even_add_odd]

end Torus

end Digital

end LGT
