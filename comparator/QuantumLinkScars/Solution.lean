/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.ShortSinglets
import LGTLean.Models.QuantumLink.SublatticeTriangle

/-!
# Scars of the spin-1/2 `U(1)` quantum link model on the square lattice: proofs

The definitions and the statements repeat those of `Challenge.lean`. The library obtains the
plaquette operators as Wilson lines of its gauge system; the lemmas below identify them with the
products of spin operators, and with them the other operators and the spaces of states.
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

/-! ### Comparison with the library -/

section Bridge

theorem linearCombination_eq {X : Type*} {f : X → X →₀ ℂ} {T : Module.End ℂ (X →₀ ℂ)}
    (h : ∀ x, T (Finsupp.single x 1) = f x) : Finsupp.linearCombination ℂ f = T := by
  refine Finsupp.lhom_ext fun x a ↦ ?_
  rw [Finsupp.linearCombination_single, ← h, ← map_smul, Finsupp.smul_single_one]

theorem diagonal_eq (f : Config M N → ℂ) : diagonal f = LGT.diagEnd f :=
  linearCombination_eq fun s ↦ by rw [LGT.diagEnd_single, mul_one]

variable [NeZero M] [NeZero N]

theorem raise_eq (e : Link M N) :
    raise e = (LGT.QuantumLink.torusSystem M N).U e () () :=
  linearCombination_eq fun s ↦ by
    rw [LGT.QuantumLink.U_single]
    split_ifs <;> simp

theorem lower_eq (e : Link M N) :
    lower e = (LGT.QuantumLink.torusSystem M N).Urev e () () :=
  linearCombination_eq fun s ↦ by
    rw [LGT.QuantumLink.Urev_single]
    split_ifs <;> simp

theorem plaquette_eq (r : Site M N) : plaquette r = LGT.QuantumLink.kinPlaquette r := by
  have h1 : LGT.QuantumLink.plaquetteOp r =
      raise (r, false) * (raise (right r, true) * (lower (up r, false) * lower (r, true))) := by
    simp only [raise_eq, lower_eq, LGT.QuantumLink.plaquetteOp, LGT.rectangularPlaquette,
      LGT.GaugeSystem.wilsonLine_forward, LGT.GaugeSystem.wilsonLine_backward,
      LGT.GaugeSystem.wilsonLine_nil, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, mul_one]
    rfl
  have h2 : LGT.QuantumLink.plaquetteOpRev r =
      raise (r, true) * (raise (up r, false) * (lower (right r, true) * lower (r, false))) := by
    simp only [raise_eq, lower_eq, LGT.QuantumLink.plaquetteOpRev, LGT.rectangularPlaquette,
      LGT.Lattice.Path.reverse, LGT.Lattice.Path.append,
      LGT.GaugeSystem.wilsonLine_forward, LGT.GaugeSystem.wilsonLine_backward,
      LGT.GaugeSystem.wilsonLine_nil, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, mul_one]
    rfl
  rw [plaquette, LGT.QuantumLink.kinPlaquette, h1, h2, mul_assoc, mul_assoc, mul_assoc, mul_assoc]

theorem plaquette_sq_eq (r : Site M N) : plaquette r ^ 2 = LGT.QuantumLink.potPlaquette r := by
  rw [plaquette_eq, LGT.QuantumLink.potPlaquette]

theorem kinetic_eq : kinetic M N = LGT.QuantumLink.kinetic M N := by
  simp only [kinetic, plaquette_eq]
  rfl

theorem potential_eq : potential M N = LGT.QuantumLink.potential M N := by
  simp only [potential, plaquette_sq_eq]
  rfl

omit [NeZero M] [NeZero N] in
theorem electricField_eq (e : Link M N) : electricField e = LGT.QuantumLink.electricField e :=
  diagonal_eq _

omit [NeZero M] [NeZero N] in
theorem gauss_eq (r : Site M N) : gauss r = LGT.QuantumLink.gauss r := by
  simp only [gauss, electricField_eq, LGT.QuantumLink.gauss, Fintype.sum_bool, left, down,
    LGT.rectDown, LGT.rectLeft, ite_true, Bool.false_eq_true, ite_false]
  abel

theorem windingX_eq : (windingX : Module.End ℂ (State M N)) = LGT.QuantumLink.winding false := by
  simp only [windingX, electricField_eq]
  rfl

theorem windingY_eq : (windingY : Module.End ℂ (State M N)) = LGT.QuantumLink.winding true := by
  simp only [windingY, electricField_eq]
  rfl

omit [NeZero M] [NeZero N] in
theorem chargeConj_eq : (chargeConj : Module.End ℂ (State M N)) = LGT.QuantumLink.chargeConj := by
  refine Finsupp.lhom_ext fun s a ↦ ?_
  simp only [chargeConj, LGT.QuantumLink.chargeConj, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_single]
  rfl

theorem color_eq (r : Site M N) : color r = LGT.QuantumLink.color r := by
  rw [color, LGT.QuantumLink.color, Nat.cast_add, ZMod.natCast_val, ZMod.natCast_val]

theorem sublatticeScars_eq (c : ZMod 2) (z : ℂ) :
    sublatticeScars M N c z = LGT.QuantumLink.sublatticeScars M N c z := by
  ext ψ
  rw [LGT.QuantumLink.mem_sublatticeScars]
  rw [sublatticeScars, Submodule.mem_inf, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    kinetic_eq, and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, one_smul, plaquette_sq_eq,
      color_eq, LGT.QuantumLink.sublattice, Set.mem_ofPred_eq]
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, plaquette_sq_eq, color_eq, ne_eq,
      LGT.QuantumLink.sublattice, Set.mem_ofPred_eq]

theorem numClockwise_eq (c : ZMod 2) (s : Config M N) :
    numClockwise c s = LGT.QuantumLink.numClockwise c s := by
  classical
  rw [numClockwise, LGT.QuantumLink.numClockwise,
    ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext r
  rw [Finset.mem_filter, color_eq]
  constructor
  · rintro ⟨-, h, h1, h2, h3, h4⟩
    exact Finset.mem_map.2 ⟨⟨r, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h4, h3, h2, h1⟩, rfl⟩
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h
    obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.1 ha
    exact ⟨Finset.mem_univ _, a.property, h4, h3, h2, h1⟩

theorem unequalScars_eq (c : ZMod 2) :
    unequalScars M N c = LGT.QuantumLink.unequalScars M N c := by
  simp only [unequalScars, sublatticeScars_eq, numClockwise_eq]
  rfl

theorem signChange_eq (c : ZMod 2) :
    (signChange c : Module.End ℂ (State M N)) = LGT.QuantumLink.triangleSign c := by
  simp only [signChange, diagonal_eq, numClockwise_eq]
  rfl

theorem chiralityX_eq (p : ZMod 2) :
    (chiralityX p : Module.End ℂ (State M N)) = LGT.QuantumLink.chiralityX p := by
  simp only [chiralityX, diagonal_eq, LGT.QuantumLink.chiralityX, Finset.prod_filter,
    ZMod.natCast_val]
  rfl

theorem chiralityY_eq (p : ZMod 2) :
    (chiralityY p : Module.End ℂ (State M N)) = LGT.QuantumLink.chiralityY p := by
  simp only [chiralityY, diagonal_eq, LGT.QuantumLink.chiralityY, Finset.prod_filter,
    ZMod.natCast_val]
  rfl

theorem anomalousZeroModes_eq (z : ℂ) :
    anomalousZeroModes M N z = LGT.QuantumLink.anomalousZeroModes M N z := by
  rw [anomalousZeroModes, LGT.QuantumLink.anomalousZeroModes, iInf_bool_eq, kinetic_eq,
    potential_eq, windingX_eq, windingY_eq, inf_assoc, inf_comm (LinearMap.ker _)
    (LinearMap.ker (LGT.QuantumLink.winding true))]
  simp only [gauss_eq]

end Bridge

/-! ### The theorems -/

variable [NeZero M] [NeZero N]

/-- **Charge conjugation of the sublattice scars with `O_kin = 0`**, on every torus with even
dimensions. -/
theorem chargeConj_of_mem_sublatticeScars_zero (hM : 2 ∣ M) (hN : 2 ∣ N) (c : ZMod 2)
    {ψ : State M N} (hψ : ψ ∈ sublatticeScars M N c 0) :
    chargeConj ψ = (-1 : ℂ) ^ (M * N / 4) • ψ := by
  have : Fact (2 ∣ M) := ⟨hM⟩
  have : Fact (2 ∣ N) := ⟨hN⟩
  rw [sublatticeScars_eq] at hψ
  rw [chargeConj_eq]
  exact LGT.QuantumLink.chargeConj_eq_of_mem_sublatticeScars hψ

/-- **Charge conjugation of the sublattice scars with `O_kin = ±2`**: the opposite sign. -/
theorem chargeConj_of_mem_sublatticeScars_two (hM : 2 ∣ M) (hN : 2 ∣ N) (c : ZMod 2) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) {ψ : State M N} (hψ : ψ ∈ sublatticeScars M N c (2 * ε)) :
    chargeConj ψ = (-(-1 : ℂ) ^ (M * N / 4)) • ψ := by
  have : Fact (2 ∣ M) := ⟨hM⟩
  have : Fact (2 ∣ N) := ⟨hN⟩
  rw [sublatticeScars_eq] at hψ
  rw [chargeConj_eq]
  exact LGT.QuantumLink.chargeConj_eq_of_mem_sublatticeScars_two hε hψ

/-- **The triangle relation with `𝒞_x`**: `ψ ↦ 𝒪 (ψ - 𝒞_x ψ)` is one to one from the sublattice
scars with `O_kin = 2`, and from those with `O_kin = -2`, onto the scars with `O_kin = 0` and
unequal numbers of clockwise and anticlockwise active plaquettes. -/
theorem triangle_relation_x (hM : 2 ∣ M) (hN : 2 ∣ N) (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) (c p : ZMod 2)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Set.BijOn (fun ψ : State M N ↦ signChange c (ψ - chiralityX p ψ))
      (sublatticeScars M N c (2 * ε)) (unequalScars M N c) := by
  have : Fact (2 ∣ M) := ⟨hM⟩
  have : Fact (2 ∣ N) := ⟨hN⟩
  rw [sublatticeScars_eq, unequalScars_eq, signChange_eq, chiralityX_eq]
  let e := LGT.QuantumLink.sublatticeTriangleEquiv hM4 hN4 c hε p
  refine ⟨fun ψ hψ ↦ (e ⟨ψ, hψ⟩).property, fun ψ hψ φ hφ h ↦ ?_, fun φ hφ ↦ ?_⟩
  · exact congrArg Subtype.val (e.injective (a₁ := ⟨ψ, hψ⟩) (a₂ := ⟨φ, hφ⟩) (Subtype.ext h))
  · exact ⟨(e.symm ⟨φ, hφ⟩).val, (e.symm ⟨φ, hφ⟩).property,
      congrArg Subtype.val (e.apply_symm_apply ⟨φ, hφ⟩)⟩

/-- **The triangle relation with `𝒞_y`.** -/
theorem triangle_relation_y (hM : 2 ∣ M) (hN : 2 ∣ N) (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) (c p : ZMod 2)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Set.BijOn (fun ψ : State M N ↦ signChange c (ψ - chiralityY p ψ))
      (sublatticeScars M N c (2 * ε)) (unequalScars M N c) := by
  have : Fact (2 ∣ M) := ⟨hM⟩
  have : Fact (2 ∣ N) := ⟨hN⟩
  refine (triangle_relation_x hM hN hM4 hN4 c p hε).congr fun ψ hψ ↦ ?_
  change signChange c (ψ - chiralityX p ψ) = signChange c (ψ - chiralityY p ψ)
  rw [sublatticeScars_eq] at hψ
  rw [chiralityX_eq, chiralityY_eq, LGT.QuantumLink.chiralityY_eq_chiralityX p p hψ]

/-- The triangle relation is nowhere empty. -/
theorem unequalScars_ne_bot (hM : 2 ∣ M) (hN : 2 ∣ N) (hM4 : 4 ≤ M) (hN4 : 4 ≤ N) (c : ZMod 2) :
    unequalScars M N c ≠ ⊥ := by
  have : Fact (2 ∣ M) := ⟨hM⟩
  have : Fact (2 ∣ N) := ⟨hN⟩
  rw [unequalScars_eq]
  exact LGT.QuantumLink.unequalScars_ne_bot hM4 hN4

/-- **Exponentially many anomalous zero modes**: at least `2^{L_x / 2}` of them have
`O_pot = L_x L_y / 2`, for even `L_x` and even `L_y ≥ 4`, in particular for `L_y = 4`. -/
theorem two_pow_le_finrank_anomalousZeroModes (hM : 2 ∣ M) (hN : 2 ∣ N) (hN4 : 4 ≤ N) :
    2 ^ (M / 2) ≤ Module.finrank ℂ (anomalousZeroModes M N (M * N / 2 : ℕ)) := by
  have : Fact (2 ∣ M) := ⟨hM⟩
  have : Fact (2 ∣ N) := ⟨hN⟩
  rw [anomalousZeroModes_eq]
  exact LGT.QuantumLink.two_pow_le_finrank_anomalousZeroModes hN4

end LGTComparator.QuantumLinkScars
