/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.TorusDuality

/-!
# Wilson and 't Hooft loops of the `ℤ₂` gauge theory on the torus

On the `L × L` square torus the pure `ℤ₂` gauge theory has four loop operators along the two
non-contractible cycles. The Wilson loops `rowWilsonLoop L y` and `columnWilsonLoop L x` are the
Wilson loops `W_q` of the paths once around the row at height `y` and the column `x`; they act on
`|g⟩` by the holonomy of `g` along the cycle. The 't Hooft loops are the products of the flips
`X_e` along the links crossed by a non-contractible dual cycle: `tHooftLoop L (-1, 1)` flips the
horizontal links of the column `x = 0`, `tHooftLoop L (1, -1)` the vertical links of the row
`y = 0`. In general `tHooftLoop L w` is the flip operator `|g⟩ ↦ |g c⟩` of the configuration
`c = windingConfig w`.

All four loops are gauge invariant. A flip operator `F_c` commutes with the Kogut–Susskind
Hamiltonian `κ Σ_e (1 - X_e) - β Σ_p W_p` when `c` is flat, so the 't Hooft loops commute with it
for every `κ` and `β`. The Wilson loops commute with the magnetic term, hence with the toric code
Hamiltonian `κ = 0`, but not with the electric term: for `κ ≠ 0` they do not commute with the
Hamiltonian. The Wilson loop of a row anticommutes with the 't Hooft loop of the column `x = 0`
and commutes with that of the row `y = 0`, and symmetrically for the columns. On the
four-dimensional gauge-invariant ground space of the toric code the 't Hooft loops shift the
windings of the basis states and the Wilson loops act diagonally with the windings as
eigenvalues, so the four loops act as the Pauli operators `X₁, X₂, Z₁, Z₂` of two qubits and the
ground space is an irreducible representation of the algebra they generate. The sector `s` of
the Wegner duality of `LGTLean/Examples/Z2Square/TorusDuality.lean` is the joint eigenspace of
the two 't Hooft loops in the gauge-invariant subspace, with eigenvalues `s.1` and `s.2`.

The plaquette operator and the Wilson loops are those of arXiv:1409.3085v2, `mag` (lines
387–390) and `discmag` (lines 588–601), and of arXiv:1407.1025, `gauge_manualbib.tex` lines
249–283, which identifies the `ℤ₂` gauge theory with the toric code. Neither source defines the
't Hooft loops, the loop algebra on the ground space or the sectors of the duality; the classical
reference, A. Yu. Kitaev, Ann. Phys. 303 (2003) 2, is not among the sources of this library.
Here these statements are proved, not cited.

The flip operators `LGT.Z2.flipOp` and the transported paths `LGT.Z2.pathCast` mention no
torus; they are stated here, next to their only use, until a second model needs them.

**Scope restriction (`ℤ₂`, square torus):** the loop operators are defined and studied for the
group `ℤ₂` on the `L × L` square torus. See `docs/paper-gaps/z2_square_scope.tex`.

## Main definitions

* `LGT.Z2.flipOp` — the flip operator `|g⟩ ↦ |g c⟩` of a configuration `c`.
* `LGT.Z2.rowLoop`, `LGT.Z2.columnLoop` — the non-contractible cycles of the torus.
* `LGT.Z2.rowWilsonLoop`, `LGT.Z2.columnWilsonLoop` — the Wilson loops along them.
* `LGT.Z2.tHooftLoop` — the 't Hooft loops.

## Main results

* `LGT.Z2.winding_eq_holonomy` — the windings are the holonomies of the two cycles.
* `LGT.Z2.tHooftLoop_neg_one_one`, `LGT.Z2.tHooftLoop_one_neg_one` — the 't Hooft loops as
  products of the link flips `X_e`.
* `LGT.Z2.commute_gauge_tHooftLoop`, `LGT.Z2.commute_gauge_rowWilsonLoop`,
  `LGT.Z2.commute_gauge_columnWilsonLoop` — gauge invariance.
* `LGT.Z2.commute_tHooftLoop_hamiltonian` — the 't Hooft loops commute with the Hamiltonian.
* `LGT.Z2.commute_wilsonLoop_toricCodeHamiltonian`,
  `LGT.Z2.not_commute_rowWilsonLoop_hamiltonian`,
  `LGT.Z2.not_commute_columnWilsonLoop_hamiltonian` — the Wilson loops commute with the toric
  code Hamiltonian, and not with the Hamiltonian when `κ ≠ 0`.
* `LGT.Z2.rowWilsonLoop_mul_tHooftLoop`, `LGT.Z2.columnWilsonLoop_mul_tHooftLoop` — the
  commutation signs of the loops.
* `LGT.Z2.tHooftLoop_toricCodeGroundBasis`, `LGT.Z2.rowWilsonLoop_toricCodeGroundBasis`,
  `LGT.Z2.columnWilsonLoop_toricCodeGroundBasis` — the loops on the ground basis.
* `LGT.Z2.eq_bot_or_eq_toricCodeGroundSpace` — the ground space is irreducible under the loops.
* `LGT.Z2.range_torusDualityMap`, `LGT.Z2.range_dualityMap_torus` — the sectors of the duality
  are the joint eigenspaces of the 't Hooft loops.
-/

open scoped TensorProduct
open ManyBody Finset

noncomputable section

namespace LGT

namespace Z2

section FlipOperator

variable {V E : Type*} [Fintype V] [Fintype E]

variable (V E) in
/-- **The flip operators of a configuration**: `|g⟩ ↦ |g c⟩`, the product of the flips `X_e`
over the links with `c e = -1`. -/
def flipOp : (E → ℤˣ) →* Module.End ℂ (StateSpace V E) where
  toFun c := (configBasis V E).constr ℂ fun p ↦ configBasis V E (p.1, p.2 * c)
  map_one' := (configBasis V E).ext fun p ↦ by
    simp only [Module.Basis.constr_basis, mul_one, Prod.mk.eta, Module.End.one_apply]
  map_mul' c c' := (configBasis V E).ext fun p ↦ by
    simp only [Module.Basis.constr_basis, Module.End.mul_apply, mul_comm c c', mul_assoc]

theorem flipOp_configBasis (c : E → ℤˣ) (p : (V → Unit) × (E → ℤˣ)) :
    flipOp V E c (configBasis V E p) = configBasis V E (p.1, p.2 * c) :=
  (configBasis V E).constr_basis ℂ _ p

theorem flipOp_tensorBasis (c : E → ℤˣ) (g : E → ℤˣ) :
    flipOp V E c (tensorBasis ℂ (fun _ : V ↦ ()) g) = tensorBasis ℂ (fun _ : V ↦ ()) (g * c) := by
  have := flipOp_configBasis (V := V) c (fun _ ↦ (), g)
  rwa [tensorBasisBasis_apply, tensorBasisBasis_apply] at this

omit [Fintype E] in
theorem mul_self_config (c : E → ℤˣ) : c * c = 1 :=
  funext fun _ ↦ Int.units_mul_self _

/-- The coefficients of `flipOp c ψ`: the configuration is multiplied by `c`. -/
theorem configBasis_repr_flipOp (c : E → ℤˣ) (ψ : StateSpace V E) (p : (V → Unit) × (E → ℤˣ)) :
    (configBasis V E).repr (flipOp V E c ψ) p = (configBasis V E).repr ψ (p.1, p.2 * c) := by
  have := (configBasis V E).repr_apply_eq_of_apply_eq_basis (flipOp V E c)
    ((Equiv.refl _).prodCongr (Equiv.mulRight c)) (flipOp_configBasis c) ψ (p.1, p.2 * c)
  simpa [mul_assoc, mul_self_config] using this

theorem flipOp_mul_self (c : E → ℤˣ) : flipOp V E c * flipOp V E c = 1 := by
  rw [← map_mul, mul_self_config, map_one]

variable [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- The flip operator of the configuration with the single link `e` flipped is `X_e`. -/
theorem flipOp_mulSingle (e : E) :
    flipOp V E (Pi.mulSingle e (-1)) = (latticeSystem Λ).linkEmb e flip :=
  (configBasis V E).ext fun p ↦ by
    obtain ⟨m, g⟩ := p
    obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
    rw [tensorBasisBasis_apply, flipOp_tensorBasis, linkEmb_flip_tensorBasis]

/-- **Flip operators are gauge invariant.** -/
theorem commute_gauge_flipOp (k : V → ℤˣ) (c : E → ℤˣ) :
    Commute ((latticeSystem Λ).gauge k : Module.End ℂ (StateSpace V E)) (flipOp V E c) :=
  (configBasis V E).ext fun p ↦ by
    obtain ⟨m, g⟩ := p
    obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
    simp only [Module.End.mul_apply, tensorBasisBasis_apply, flipOp_tensorBasis,
      GroupElement.gauge_tensorBasis]
    rw [gaugeAct_eq_mul, gaugeAct_eq_mul Λ k g, mul_assoc]

theorem flipOp_mem_physical (c : E → ℤˣ) {ψ : StateSpace V E}
    (hψ : ψ ∈ (latticeSystem Λ).physical) : flipOp V E c ψ ∈ (latticeSystem Λ).physical := by
  rw [GaugeSystem.mem_physical_iff] at hψ ⊢
  intro k
  rw [← Module.End.mul_apply, (commute_gauge_flipOp Λ k c).eq, Module.End.mul_apply, hψ]

/-- **A Wilson loop and a flip operator commute up to the holonomy of the flipped links**:
`W_q F_c = q(c) F_c W_q`. -/
theorem wilsonLoop_mul_flipOp {x : V} (q : Λ.Path x x) (c : E → ℤˣ) :
    (latticeSystem Λ).wilsonLoop q * flipOp V E c =
      (((q.holonomy c : ℤˣ) : ℤ) : ℂ) • (flipOp V E c * (latticeSystem Λ).wilsonLoop q) :=
  (configBasis V E).ext fun p ↦ by
    obtain ⟨m, g⟩ := p
    obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
    simp only [Module.End.mul_apply, LinearMap.smul_apply, tensorBasisBasis_apply,
      flipOp_tensorBasis, wilsonLoop_tensorBasis', map_smul, holonomy_mul, smul_smul,
      Units.val_mul, Int.cast_mul, mul_comm]

theorem commute_wilsonLoop_flipOp {x : V} (q : Λ.Path x x) {c : E → ℤˣ}
    (hc : q.holonomy c = 1) : Commute ((latticeSystem Λ).wilsonLoop q) (flipOp V E c) := by
  rw [Commute, SemiconjBy, wilsonLoop_mul_flipOp, hc]
  simp

/-- **Wilson loops are gauge invariant.** -/
theorem commute_gauge_wilsonLoop (k : V → ℤˣ) {x : V} (q : Λ.Path x x) :
    Commute ((latticeSystem Λ).gauge k : Module.End ℂ (StateSpace V E))
      ((latticeSystem Λ).wilsonLoop q) :=
  (configBasis V E).ext fun p ↦ by
    obtain ⟨m, g⟩ := p
    obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
    simp only [Module.End.mul_apply, tensorBasisBasis_apply, wilsonLoop_tensorBasis', map_smul,
      GroupElement.gauge_tensorBasis, holonomy_gaugeAct_loop]

omit [Fintype V] [Fintype E] in
theorem wilsonLoop_mul_self [Finite V] [Finite E] {x : V} (q : Λ.Path x x) :
    (latticeSystem Λ).wilsonLoop q * (latticeSystem Λ).wilsonLoop q = 1 := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  exact (configBasis V E).ext fun p ↦ by
    obtain ⟨m, g⟩ := p
    obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
    simp only [Module.End.mul_apply, tensorBasisBasis_apply, wilsonLoop_tensorBasis', map_smul,
      smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one,
      one_smul, Module.End.one_apply]

omit [Fintype V] [Fintype E] in
theorem commute_wilsonLoop_wilsonLoop [Finite V] [Finite E] {x y : V} (q : Λ.Path x x)
    (q' : Λ.Path y y) :
    Commute ((latticeSystem Λ).wilsonLoop q) ((latticeSystem Λ).wilsonLoop q') := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  exact (configBasis V E).ext fun p ↦ by
    obtain ⟨m, g⟩ := p
    obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
    simp only [Module.End.mul_apply, tensorBasisBasis_apply, wilsonLoop_tensorBasis', map_smul,
      smul_smul, mul_comm]

end FlipOperator

/-- A path transported along an equality of its endpoints. -/
def pathCast {V E : Type*} {Λ : Lattice V E} {x y y' : V} (h : y = y') (p : Λ.Path x y) :
    Λ.Path x y' :=
  h ▸ p

theorem holonomy_pathCast {V E G : Type*} [Group G] {Λ : Lattice V E} {x y y' : V} (h : y = y')
    (p : Λ.Path x y) (g : E → G) : (pathCast h p).holonomy g = p.holonomy g := by
  subst h
  rfl

section Torus

variable {L : ℕ}

/-- The path along the row at height `y` that starts at `x` and follows `n` horizontal links. -/
def rowWalk (y : ZMod L) : (n : ℕ) → (x : ZMod L) → (squareTorus L).Path (x, y) ((· + 1)^[n] x, y)
  | 0, x => .nil (x, y)
  | n + 1, x => .forward ((x, y), false) (rowWalk y n (x + 1))

/-- The path along the column `x` that starts at height `y` and follows `n` vertical links. -/
def columnWalk (x : ZMod L) : (n : ℕ) → (y : ZMod L) →
    (squareTorus L).Path (x, y) (x, (· + 1)^[n] y)
  | 0, y => .nil (x, y)
  | n + 1, y => .forward ((x, y), true) (columnWalk x n (y + 1))

theorem holonomy_rowWalk (g : (ZMod L × ZMod L) × Bool → ℤˣ) (y : ZMod L) :
    ∀ (n : ℕ) (x : ZMod L), (rowWalk y n x).holonomy g = ∏ i ∈ range n, g ((x + i, y), false)
  | 0, x => by simp [rowWalk, Lattice.Path.holonomy]
  | n + 1, x => by
    change g _ * (rowWalk _ n _).holonomy g = _
    rw [holonomy_rowWalk g y n (x + 1), prod_range_succ', mul_comm]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc,
      add_comm (1 : ZMod L)]

theorem holonomy_columnWalk (g : (ZMod L × ZMod L) × Bool → ℤˣ) (x : ZMod L) :
    ∀ (n : ℕ) (y : ZMod L), (columnWalk x n y).holonomy g = ∏ i ∈ range n, g ((x, y + i), true)
  | 0, y => by simp [columnWalk, Lattice.Path.holonomy]
  | n + 1, y => by
    change g _ * (columnWalk _ n _).holonomy g = _
    rw [holonomy_columnWalk g x n (y + 1), prod_range_succ', mul_comm]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc,
      add_comm (1 : ZMod L)]

theorem iterate_add_one_self (x : ZMod L) : (· + 1)^[L] x = x := by
  rw [add_right_iterate_apply, nsmul_one, ZMod.natCast_self, add_zero]

/-- **The non-contractible loop along the row at height `y`**, from `(0, y)` once around the
torus. -/
def rowLoop (y : ZMod L) : (squareTorus L).Path (0, y) (0, y) :=
  pathCast (congrArg (·, y) (iterate_add_one_self 0)) (rowWalk y L 0)

/-- **The non-contractible loop along the column `x`**, from `(x, 0)` once around the torus. -/
def columnLoop (x : ZMod L) : (squareTorus L).Path (x, 0) (x, 0) :=
  pathCast (congrArg (x, ·) (iterate_add_one_self 0)) (columnWalk x L 0)

variable [NeZero L]

/-- The holonomy of the row loop at height `y` is the product of the horizontal links of the
row. -/
theorem holonomy_rowLoop (g : (ZMod L × ZMod L) × Bool → ℤˣ) (y : ZMod L) :
    (rowLoop y).holonomy g = ∏ x, g ((x, y), false) := by
  rw [rowLoop, holonomy_pathCast, holonomy_rowWalk]
  simpa using prod_range_natCast_add (fun x ↦ g ((x, y), false)) 0

/-- The holonomy of the column loop `x` is the product of the vertical links of the column. -/
theorem holonomy_columnLoop (g : (ZMod L × ZMod L) × Bool → ℤˣ) (x : ZMod L) :
    (columnLoop x).holonomy g = ∏ y, g ((x, y), true) := by
  rw [columnLoop, holonomy_pathCast, holonomy_columnWalk]
  simpa using prod_range_natCast_add (fun y ↦ g ((x, y), true)) 0

/-- The windings are the holonomies of the row loop at height `0` and of the column loop `0`. -/
theorem winding_eq_holonomy (g : (ZMod L × ZMod L) × Bool → ℤˣ) :
    winding g = ((rowLoop 0).holonomy g, (columnLoop 0).holonomy g) := by
  rw [holonomy_rowLoop, holonomy_columnLoop, winding]

/-! ### The loop operators -/

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

variable (L) in
/-- **The Wilson loop along the row at height `y`**, a non-contractible cycle of the torus:
the trace of the product of the link variables along the row. -/
def rowWilsonLoop (y : ZMod L) : Module.End ℂ 𝓗 :=
  (latticeSystem (squareTorus L)).wilsonLoop (rowLoop y)

variable (L) in
/-- **The Wilson loop along the column `x`**, the other non-contractible cycle of the torus. -/
def columnWilsonLoop (x : ZMod L) : Module.End ℂ 𝓗 :=
  (latticeSystem (squareTorus L)).wilsonLoop (columnLoop x)

variable (L) in
/-- **The 't Hooft loops**: the flip operator of `windingConfig w`. The loop `tHooftLoop L (-1, 1)`
flips the horizontal links of the column `x = 0`, the links crossed by the vertical dual cycle
between the columns `x = -1` and `x = 0`; the loop `tHooftLoop L (1, -1)` flips the vertical
links of the row `y = 0`, crossed by the horizontal dual cycle. These are the links counted by the
windings. -/
def tHooftLoop (w : ℤˣ × ℤˣ) : Module.End ℂ 𝓗 :=
  flipOp _ _ (windingConfig w)

theorem commute_linkEmb_flip (e e' : (ZMod L × ZMod L) × Bool) :
    Commute ((latticeSystem (squareTorus L)).linkEmb e flip)
      ((latticeSystem (squareTorus L)).linkEmb e' flip) := by
  rw [← flipOp_mulSingle, ← flipOp_mulSingle]
  exact (Commute.all _ _).map _

theorem windingConfig_neg_one_one :
    windingConfig (L := L) (-1, 1) = ∏ y : ZMod L, Pi.mulSingle ((0, y), false) (-1) := by
  funext e
  obtain ⟨⟨a, b⟩, d⟩ := e
  rw [Finset.prod_apply]
  cases d
  · by_cases ha : a = 0
    · subst ha
      rw [Finset.prod_eq_single b (fun y _ hy ↦ by simp [Ne.symm hy])
        (by simp)]
      simp [windingConfig]
    · simp [windingConfig, ha]
  · simp [windingConfig]

theorem windingConfig_one_neg_one :
    windingConfig (L := L) (1, -1) = ∏ x : ZMod L, Pi.mulSingle ((x, 0), true) (-1) := by
  funext e
  obtain ⟨⟨a, b⟩, d⟩ := e
  rw [Finset.prod_apply]
  cases d
  · simp [windingConfig]
  · by_cases hb : b = 0
    · subst hb
      rw [Finset.prod_eq_single a (fun x _ hx ↦ by simp [Ne.symm hx])
        (by simp)]
      simp [windingConfig]
    · simp [windingConfig, hb]

/-- **The 't Hooft loop of the column `x = 0`** is the product `Π_y X_{((0, y), horizontal)}` of
the flips of the horizontal links of the column. -/
theorem tHooftLoop_neg_one_one :
    tHooftLoop L (-1, 1) = (univ : Finset (ZMod L)).noncommProd
      (fun y ↦ (latticeSystem (squareTorus L)).linkEmb ((0, y), false) flip)
      (fun _ _ _ _ _ ↦ commute_linkEmb_flip _ _) := by
  have h := map_noncommProd (univ : Finset (ZMod L))
    (fun y ↦ Pi.mulSingle ((0, y), false) (-1) : ZMod L → (ZMod L × ZMod L) × Bool → ℤˣ)
    (fun _ _ _ _ _ ↦ Commute.all _ _) (flipOp (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool))
  rw [noncommProd_eq_prod] at h
  rw [tHooftLoop, windingConfig_neg_one_one, h]
  exact noncommProd_congr rfl (fun _ _ ↦ flipOp_mulSingle _ _) _

/-- **The 't Hooft loop of the row `y = 0`** is the product `Π_x X_{((x, 0), vertical)}` of the
flips of the vertical links of the row. -/
theorem tHooftLoop_one_neg_one :
    tHooftLoop L (1, -1) = (univ : Finset (ZMod L)).noncommProd
      (fun x ↦ (latticeSystem (squareTorus L)).linkEmb ((x, 0), true) flip)
      (fun _ _ _ _ _ ↦ commute_linkEmb_flip _ _) := by
  have h := map_noncommProd (univ : Finset (ZMod L))
    (fun x ↦ Pi.mulSingle ((x, 0), true) (-1) : ZMod L → (ZMod L × ZMod L) × Bool → ℤˣ)
    (fun _ _ _ _ _ ↦ Commute.all _ _) (flipOp (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool))
  rw [noncommProd_eq_prod] at h
  rw [tHooftLoop, windingConfig_one_neg_one, h]
  exact noncommProd_congr rfl (fun _ _ ↦ flipOp_mulSingle _ _) _

/-! ### Gauge invariance and the Hamiltonian -/

omit [NeZero L] in
theorem holonomy_squarePlaquette_eq_plaquetteSign (g : (ZMod L × ZMod L) × Bool → ℤˣ)
    (v : ZMod L × ZMod L) : (squarePlaquette v).holonomy g = plaquetteSign g v := by
  simp only [holonomy_squarePlaquette, Int.units_inv_eq_self, plaquetteSign]

/-- **A flip operator of a flat configuration commutes with the Hamiltonian**
`κ Σ_e (1 - X_e) - β Σ_p W_p`: it commutes with every flip, and with every plaquette operator
because it leaves the plaquette holonomies unchanged. -/
theorem commute_flipOp_hamiltonian {c : (ZMod L × ZMod L) × Bool → ℤˣ}
    (hc : ∀ v, plaquetteSign c v = 1) (κ β : ℂ) :
    Commute (flipOp _ _ c) (couplings (L := L) κ β).interaction.hamiltonian := by
  have hE : Commute (flipOp _ _ c) (electricHamiltonian (squareTorus L)) := by
    refine Commute.sum_right _ _ _ fun e _ ↦ ?_
    rw [electric_eq, map_sub, map_one, ← flipOp_mulSingle]
    have h : Commute (flipOp (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) c)
        (flipOp (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) (Pi.mulSingle e (-1))) :=
      (Commute.all _ _).map _
    exact Commute.sub_right (R := Module.End ℂ 𝓗) (Commute.one_right _) h
  have hM : Commute (flipOp _ _ c)
      (magneticHamiltonian (squareTorus L) fun v ↦ ⟨v, squarePlaquette v⟩) :=
    Commute.sum_right _ _ _ fun v _ ↦ (commute_wilsonLoop_flipOp _ _ (by
      rw [holonomy_squarePlaquette_eq_plaquetteSign, hc])).symm
  rw [hamiltonian_eq]
  exact Commute.sub_right (R := Module.End ℂ 𝓗) (hE.smul_right κ) (hM.smul_right β)

/-- **The 't Hooft loops are gauge invariant.** -/
theorem commute_gauge_tHooftLoop (k : ZMod L × ZMod L → ℤˣ) (w : ℤˣ × ℤˣ) :
    Commute ((system (L := L)).gauge k : Module.End ℂ 𝓗) (tHooftLoop L w) :=
  commute_gauge_flipOp _ k _

/-- **The 't Hooft loops commute with the Hamiltonian** `κ Σ_e (1 - X_e) - β Σ_p W_p` for all
couplings: they are products of flips, and they flip two links of every plaquette they meet. -/
theorem commute_tHooftLoop_hamiltonian (w : ℤˣ × ℤˣ) (κ β : ℂ) :
    Commute (tHooftLoop L w) (couplings (L := L) κ β).interaction.hamiltonian :=
  commute_flipOp_hamiltonian (plaquetteSign_windingConfig w) κ β

/-- **The Wilson loops along the rows are gauge invariant.** -/
theorem commute_gauge_rowWilsonLoop (k : ZMod L × ZMod L → ℤˣ) (y : ZMod L) :
    Commute ((system (L := L)).gauge k : Module.End ℂ 𝓗) (rowWilsonLoop L y) :=
  commute_gauge_wilsonLoop _ k _

/-- **The Wilson loops along the columns are gauge invariant.** -/
theorem commute_gauge_columnWilsonLoop (k : ZMod L × ZMod L → ℤˣ) (x : ZMod L) :
    Commute ((system (L := L)).gauge k : Module.End ℂ 𝓗) (columnWilsonLoop L x) :=
  commute_gauge_wilsonLoop _ k _

/-- **A Wilson loop commutes with the magnetic Hamiltonian** `Σ_p W_p`: both are diagonal in the
group-element basis. -/
theorem commute_wilsonLoop_magneticHamiltonian {x : ZMod L × ZMod L}
    (q : (squareTorus L).Path x x) :
    Commute ((latticeSystem (squareTorus L)).wilsonLoop q)
      (magneticHamiltonian (squareTorus L) fun v ↦ ⟨v, squarePlaquette v⟩) :=
  Commute.sum_right _ _ _ fun _ _ ↦ commute_wilsonLoop_wilsonLoop _ _ _

/-- **A Wilson loop commutes with the Hamiltonian of the toric-code limit** `-β Σ_p W_p`. -/
theorem commute_wilsonLoop_toricCodeHamiltonian {x : ZMod L × ZMod L}
    (q : (squareTorus L).Path x x) (β : ℂ) :
    Commute ((latticeSystem (squareTorus L)).wilsonLoop q)
      (couplings (L := L) 0 β).interaction.hamiltonian := by
  rw [hamiltonian_eq, zero_smul]
  exact (Commute.zero_right _).sub_right ((commute_wilsonLoop_magneticHamiltonian q).smul_right β)

theorem prod_mulSingle_row (e : (ZMod L × ZMod L) × Bool) (y : ZMod L) :
    ∏ x : ZMod L, (Pi.mulSingle e (-1) : (ZMod L × ZMod L) × Bool → ℤˣ) ((x, y), false) =
      if e.1.2 = y ∧ e.2 = false then -1 else 1 := by
  obtain ⟨⟨a, b⟩, d⟩ := e
  by_cases h : b = y ∧ d = false
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.prod_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp
  · simp only [h, ite_false]
    refine Finset.prod_eq_one fun x _ ↦ ?_
    rw [Pi.mulSingle_apply, ite_eq_right_iff]
    rintro ⟨⟨rfl, rfl⟩, rfl⟩
    exact (h ⟨rfl, rfl⟩).elim

theorem prod_mulSingle_column (e : (ZMod L × ZMod L) × Bool) (x : ZMod L) :
    ∏ y : ZMod L, (Pi.mulSingle e (-1) : (ZMod L × ZMod L) × Bool → ℤˣ) ((x, y), true) =
      if e.1.1 = x ∧ e.2 = true then -1 else 1 := by
  obtain ⟨⟨a, b⟩, d⟩ := e
  by_cases h : a = x ∧ d = true
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.prod_eq_single b (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp
  · simp only [h, ite_false]
    refine Finset.prod_eq_one fun y _ ↦ ?_
    rw [Pi.mulSingle_apply, ite_eq_right_iff]
    rintro ⟨⟨rfl, rfl⟩, rfl⟩
    exact (h ⟨rfl, rfl⟩).elim

/-- **A row Wilson loop anticommutes with the flips of the links of its row** and commutes with
all other flips. So it does not commute with the electric Hamiltonian. -/
theorem rowWilsonLoop_mul_linkEmb_flip (y : ZMod L) (e : (ZMod L × ZMod L) × Bool) :
    rowWilsonLoop L y * (latticeSystem (squareTorus L)).linkEmb e flip =
      (if e.1.2 = y ∧ e.2 = false then -1 else 1 : ℂ) •
        ((latticeSystem (squareTorus L)).linkEmb e flip * rowWilsonLoop L y) := by
  rw [rowWilsonLoop, ← flipOp_mulSingle, wilsonLoop_mul_flipOp, holonomy_rowLoop,
    prod_mulSingle_row]
  split_ifs <;> simp

/-- **A column Wilson loop anticommutes with the flips of the links of its column** and
commutes with all other flips. -/
theorem columnWilsonLoop_mul_linkEmb_flip (x : ZMod L) (e : (ZMod L × ZMod L) × Bool) :
    columnWilsonLoop L x * (latticeSystem (squareTorus L)).linkEmb e flip =
      (if e.1.1 = x ∧ e.2 = true then -1 else 1 : ℂ) •
        ((latticeSystem (squareTorus L)).linkEmb e flip * columnWilsonLoop L x) := by
  rw [columnWilsonLoop, ← flipOp_mulSingle, wilsonLoop_mul_flipOp, holonomy_columnLoop,
    prod_mulSingle_column]
  split_ifs <;> simp

/-! ### Wilson loops and the electric term -/

omit [NeZero L] in
theorem holonomy_one {x y : ZMod L × ZMod L} :
    ∀ q : (squareTorus L).Path x y, q.holonomy (1 : (ZMod L × ZMod L) × Bool → ℤˣ) = 1
  | .nil _ => rfl
  | .forward _ q => by simp [Lattice.Path.holonomy, holonomy_one q]
  | .backward _ q => by simp [Lattice.Path.holonomy, holonomy_one q]

omit [NeZero L] in
theorem mulSingle_mul_mulSingle_eq_one_iff (e e' : (ZMod L × ZMod L) × Bool) :
    (Pi.mulSingle e (-1) : (ZMod L × ZMod L) × Bool → ℤˣ) * Pi.mulSingle e' (-1) = 1 ↔
      e = e' := by
  constructor
  · intro h
    by_contra hne
    have := congrFun h e
    simp [hne] at this
  · rintro rfl
    exact mul_self_config _

/-- The coefficient of `κ Σ_e (1 - X_e) - β Σ_p W_p |1⟩` on the configuration with the single
link `e₀` flipped is `-κ`. -/
theorem configBasis_repr_hamiltonian_one (κ β : ℂ) (e₀ : (ZMod L × ZMod L) × Bool) :
    (configBasis _ _).repr ((couplings (L := L) κ β).interaction.hamiltonian
        (configBasis _ _ (fun _ ↦ (), 1))) (fun _ ↦ (), Pi.mulSingle e₀ (-1)) = -κ := by
  have hne : ∀ e : (ZMod L × ZMod L) × Bool,
      ((fun _ ↦ (), 1) : (ZMod L × ZMod L → Unit) × ((ZMod L × ZMod L) × Bool → ℤˣ)) ≠
        (fun _ ↦ (), Pi.mulSingle e (-1)) := fun e h ↦ by
    have := congrFun (congrArg Prod.snd h) e
    simp at this
  have hδ : ∀ e : (ZMod L × ZMod L) × Bool,
      ((fun _ ↦ (), Pi.mulSingle e (-1)) :
        (ZMod L × ZMod L → Unit) × ((ZMod L × ZMod L) × Bool → ℤˣ)) =
        (fun _ ↦ (), Pi.mulSingle e₀ (-1)) ↔ e = e₀ := fun e ↦ by
    rw [Prod.ext_iff]
    simp only [true_and]
    exact (Pi.mulSingle_left_injective (by decide : (-1 : ℤˣ) ≠ 1)).eq_iff
  have hEb : electricHamiltonian (squareTorus L) (configBasis _ _ (fun _ ↦ (), 1)) =
      ∑ e, (configBasis _ _ (fun _ ↦ (), 1) -
        configBasis _ _ (fun _ ↦ (), Pi.mulSingle e (-1))) := by
    simp only [electricHamiltonian, electric_eq, map_sub, map_one,
      ← flipOp_mulSingle (squareTorus L), LinearMap.sum_apply, LinearMap.sub_apply,
      Module.End.one_apply, flipOp_configBasis, one_mul]
  have hE : (configBasis _ _).repr (electricHamiltonian (squareTorus L)
      (configBasis _ _ (fun _ ↦ (), 1))) (fun _ ↦ (), Pi.mulSingle e₀ (-1)) = -1 := by
    rw [hEb, ← Module.Basis.coord_apply, map_sum]
    simp only [map_sub, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      hne, hδ, ite_false, zero_sub, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hM : (configBasis _ _).repr (magneticHamiltonian (squareTorus L)
      (fun v ↦ ⟨v, squarePlaquette v⟩) (configBasis _ _ (fun _ ↦ (), 1)))
        (fun _ ↦ (), Pi.mulSingle e₀ (-1)) = 0 := by
    rw [tensorBasisBasis_apply, magneticHamiltonian_tensorBasis, map_smul, ← tensorBasisBasis_apply,
      Module.Basis.repr_self, Finsupp.smul_apply]
    simp
  rw [hamiltonian_eq, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_sub,
    map_smul, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, hE, hM,
    smul_eq_mul, smul_eq_mul, mul_zero, sub_zero, mul_neg_one]

/-- **A Wilson loop that crosses a link once does not commute with the Hamiltonian** for
`κ ≠ 0`: the electric term flips the link and changes the holonomy. -/
theorem not_commute_wilsonLoop_hamiltonian {x : ZMod L × ZMod L} (q : (squareTorus L).Path x x)
    (e₀ : (ZMod L × ZMod L) × Bool)
    (hq : q.holonomy (Pi.mulSingle e₀ (-1) : (ZMod L × ZMod L) × Bool → ℤˣ) = -1) {κ : ℂ}
    (hκ : κ ≠ 0) (β : ℂ) :
    ¬ Commute ((latticeSystem (squareTorus L)).wilsonLoop q)
      (couplings (L := L) κ β).interaction.hamiltonian := by
  intro h
  have hW : ∀ ψ p, (configBasis _ _).repr ((latticeSystem (squareTorus L)).wilsonLoop q ψ) p =
      (((q.holonomy p.2 : ℤˣ) : ℤ) : ℂ) * (configBasis _ _).repr ψ p := fun ψ p ↦
    (configBasis _ _).repr_apply_eq_mul_of_apply_eq_smul _
      (fun p ↦ (((q.holonomy p.2 : ℤˣ) : ℤ) : ℂ)) (fun p ↦ by
        rw [tensorBasisBasis_apply]
        exact wilsonLoop_tensorBasis' _ _ p.2) ψ p
  have hW1 : (latticeSystem (squareTorus L)).wilsonLoop q (configBasis _ _ (fun _ ↦ (), 1)) =
      configBasis _ _ (fun _ ↦ (), 1) := by
    rw [tensorBasisBasis_apply, wilsonLoop_tensorBasis', holonomy_one]
    simp
  have := congrArg (fun φ ↦ (configBasis _ _).repr φ (fun _ ↦ (), Pi.mulSingle e₀ (-1)))
    (LinearMap.congr_fun h.eq (configBasis _ _ (fun _ ↦ (), 1)))
  simp only [Module.End.mul_apply, hW1, hW, configBasis_repr_hamiltonian_one] at this
  rw [hq] at this
  push_cast at this
  exact hκ (by linear_combination this / 2)

/-- **The row Wilson loops do not commute with the Hamiltonian** for `κ ≠ 0`. -/
theorem not_commute_rowWilsonLoop_hamiltonian (y : ZMod L) {κ : ℂ} (hκ : κ ≠ 0) (β : ℂ) :
    ¬ Commute (rowWilsonLoop L y) (couplings (L := L) κ β).interaction.hamiltonian :=
  not_commute_wilsonLoop_hamiltonian _ ((0, y), false)
    (by rw [holonomy_rowLoop, prod_mulSingle_row]; simp) hκ β

/-- **The column Wilson loops do not commute with the Hamiltonian** for `κ ≠ 0`. -/
theorem not_commute_columnWilsonLoop_hamiltonian (x : ZMod L) {κ : ℂ} (hκ : κ ≠ 0) (β : ℂ) :
    ¬ Commute (columnWilsonLoop L x) (couplings (L := L) κ β).interaction.hamiltonian :=
  not_commute_wilsonLoop_hamiltonian _ ((x, 0), true)
    (by rw [holonomy_columnLoop, prod_mulSingle_column]; simp) hκ β

/-! ### The Pauli algebra of the loops -/

omit [NeZero L] in
theorem windingConfig_mul (w w' : ℤˣ × ℤˣ) :
    windingConfig (L := L) (w * w') = windingConfig w * windingConfig w' := by
  funext e
  obtain ⟨⟨a, b⟩, d⟩ := e
  cases d <;> simp only [windingConfig, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply] <;>
    split_ifs <;> simp

theorem tHooftLoop_mul (w w' : ℤˣ × ℤˣ) :
    tHooftLoop L (w * w') = tHooftLoop L w * tHooftLoop L w' := by
  rw [tHooftLoop, windingConfig_mul, map_mul]
  rfl

theorem tHooftLoop_one : tHooftLoop L 1 = 1 := by
  rw [tHooftLoop, show windingConfig (L := L) 1 = 1 from funext fun e ↦ by
    obtain ⟨⟨a, b⟩, d⟩ := e
    cases d <;> simp [windingConfig], map_one]

theorem tHooftLoop_mul_self (w : ℤˣ × ℤˣ) : tHooftLoop L w * tHooftLoop L w = 1 :=
  flipOp_mul_self _

theorem commute_tHooftLoop_tHooftLoop (w w' : ℤˣ × ℤˣ) :
    Commute (tHooftLoop L w) (tHooftLoop L w') :=
  (Commute.all _ _).map _

theorem rowWilsonLoop_mul_self (y : ZMod L) : rowWilsonLoop L y * rowWilsonLoop L y = 1 :=
  wilsonLoop_mul_self _ _

theorem columnWilsonLoop_mul_self (x : ZMod L) :
    columnWilsonLoop L x * columnWilsonLoop L x = 1 :=
  wilsonLoop_mul_self _ _

theorem commute_rowWilsonLoop_columnWilsonLoop (y x : ZMod L) :
    Commute (rowWilsonLoop L y) (columnWilsonLoop L x) :=
  commute_wilsonLoop_wilsonLoop _ _ _

theorem holonomy_rowLoop_windingConfig (w : ℤˣ × ℤˣ) (y : ZMod L) :
    (rowLoop y).holonomy (windingConfig w) = w.1 := by
  rw [holonomy_rowLoop]
  simp [windingConfig]

theorem holonomy_columnLoop_windingConfig (w : ℤˣ × ℤˣ) (x : ZMod L) :
    (columnLoop x).holonomy (windingConfig w) = w.2 := by
  rw [holonomy_columnLoop]
  simp [windingConfig]

/-- **A row Wilson loop and a 't Hooft loop commute up to the sign `w.1`**: the row crosses the
links flipped by `tHooftLoop L w` `w.1`-oddly. In particular `rowWilsonLoop L y` anticommutes
with `tHooftLoop L (-1, 1)` and commutes with `tHooftLoop L (1, -1)`. -/
theorem rowWilsonLoop_mul_tHooftLoop (y : ZMod L) (w : ℤˣ × ℤˣ) :
    rowWilsonLoop L y * tHooftLoop L w =
      ((w.1 : ℤ) : ℂ) • (tHooftLoop L w * rowWilsonLoop L y) := by
  rw [rowWilsonLoop, tHooftLoop, wilsonLoop_mul_flipOp, holonomy_rowLoop_windingConfig]

/-- **A column Wilson loop and a 't Hooft loop commute up to the sign `w.2`.** -/
theorem columnWilsonLoop_mul_tHooftLoop (x : ZMod L) (w : ℤˣ × ℤˣ) :
    columnWilsonLoop L x * tHooftLoop L w =
      ((w.2 : ℤ) : ℂ) • (tHooftLoop L w * columnWilsonLoop L x) := by
  rw [columnWilsonLoop, tHooftLoop, wilsonLoop_mul_flipOp, holonomy_columnLoop_windingConfig]

/-! ### The loops on the ground space of the toric code -/

private theorem units_eq_of_mul_mul_mul_eq_one' : ∀ a b c : ℤˣ, a * b * a * c = 1 → b = c := by
  decide

/-- In a flat configuration every column has the same holonomy. -/
theorem prod_column_succ (h : (ZMod L × ZMod L) × Bool → ℤˣ) (hflat : ∀ v, plaquetteSign h v = 1)
    (x : ZMod L) :
    ∏ y : ZMod L, h ((x + 1, y), true) = ∏ y : ZMod L, h ((x, y), true) := by
  have h1 : ∏ y : ZMod L, plaquetteSign h (x, y) = 1 := prod_eq_one fun y _ ↦ hflat _
  have h2 : ∏ y : ZMod L, h ((x, y + 1), false) = ∏ y, h ((x, y), false) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  simp only [plaquetteSign, prod_mul_distrib, h2] at h1
  exact units_eq_of_mul_mul_mul_eq_one' _ _ _ h1

theorem prod_column_eq (h : (ZMod L × ZMod L) × Bool → ℤˣ) (hflat : ∀ v, plaquetteSign h v = 1)
    (x : ZMod L) :
    ∏ y : ZMod L, h ((x, y), true) = ∏ y : ZMod L, h ((0, y), true) := by
  rw [← ZMod.natCast_zmod_val x]
  generalize x.val = n
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih => rw [Nat.cast_succ, prod_column_succ h hflat, ih]

private theorem units_prod_mul_self (w : ℤˣ × ℤˣ) : w * w = 1 :=
  Prod.ext (Int.units_mul_self _) (Int.units_mul_self _)

/-- **A 't Hooft loop shifts the windings of the ground states**: `tHooftLoop L w` sends the
ground state of winding `w'` to the ground state of winding `w * w'`. In particular
`tHooftLoop L (-1, 1)` flips the first winding and `tHooftLoop L (1, -1)` the second. -/
theorem tHooftLoop_toricCodeGroundBasis (w w' : ℤˣ × ℤˣ) :
    tHooftLoop L w (toricCodeGroundBasis L w' : 𝓗) = toricCodeGroundBasis L (w * w') := by
  refine (configBasis _ _).ext_elem fun p ↦ ?_
  rw [tHooftLoop, configBasis_repr_flipOp, configBasis_repr_toricCodeGroundBasis,
    configBasis_repr_toricCodeGroundBasis]
  simp only [plaquetteSign_mul, plaquetteSign_windingConfig, mul_one, winding_mul,
    winding_windingConfig]
  have hiff : winding p.2 * w = w' ↔ winding p.2 = w * w' := by
    constructor
    · rintro rfl
      rw [mul_comm w, mul_assoc, units_prod_mul_self, mul_one]
    · rintro h
      rw [h, mul_comm w, mul_assoc, units_prod_mul_self, mul_one]
  simp only [hiff]

/-- **The row Wilson loops measure the first winding of the ground states**: every row Wilson
loop acts on the ground state of winding `w` as `w.1`. -/
theorem rowWilsonLoop_toricCodeGroundBasis (y : ZMod L) (w : ℤˣ × ℤˣ) :
    rowWilsonLoop L y (toricCodeGroundBasis L w : 𝓗) =
      ((w.1 : ℤ) : ℂ) • (toricCodeGroundBasis L w : 𝓗) := by
  refine (configBasis _ _).ext_elem fun p ↦ ?_
  rw [rowWilsonLoop, (configBasis _ _).repr_apply_eq_mul_of_apply_eq_smul _
    (fun q ↦ ((((rowLoop y).holonomy q.2 : ℤˣ) : ℤ) : ℂ)) (fun q ↦ by
      rw [tensorBasisBasis_apply]
      exact wilsonLoop_tensorBasis' _ _ q.2), map_smul, Finsupp.smul_apply,
    configBasis_repr_toricCodeGroundBasis, smul_eq_mul]
  split_ifs with h
  · rw [holonomy_rowLoop, prod_row_eq _ h.1, ← h.2]
    rfl
  · simp

/-- **The column Wilson loops measure the second winding of the ground states.** -/
theorem columnWilsonLoop_toricCodeGroundBasis (x : ZMod L) (w : ℤˣ × ℤˣ) :
    columnWilsonLoop L x (toricCodeGroundBasis L w : 𝓗) =
      ((w.2 : ℤ) : ℂ) • (toricCodeGroundBasis L w : 𝓗) := by
  refine (configBasis _ _).ext_elem fun p ↦ ?_
  rw [columnWilsonLoop, (configBasis _ _).repr_apply_eq_mul_of_apply_eq_smul _
    (fun q ↦ ((((columnLoop x).holonomy q.2 : ℤˣ) : ℤ) : ℂ)) (fun q ↦ by
      rw [tensorBasisBasis_apply]
      exact wilsonLoop_tensorBasis' _ _ q.2), map_smul, Finsupp.smul_apply,
    configBasis_repr_toricCodeGroundBasis, smul_eq_mul]
  split_ifs with h
  · rw [holonomy_columnLoop, prod_column_eq _ h.1, ← h.2]
    rfl
  · simp

private theorem sign_projector_eq : ∀ w w' : ℤˣ × ℤˣ,
    (1 + ((w.1 : ℤ) : ℂ) * ((w'.1 : ℤ) : ℂ)) * (1 + ((w.2 : ℤ) : ℂ) * ((w'.2 : ℤ) : ℂ)) =
      if w' = w then 4 else 0 := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> rcases Int.units_eq_one_or d with rfl | rfl <;>
    norm_num

/-- **The ground space of the toric code is an irreducible representation of the loop
algebra**: a subspace of the gauge-invariant ground space that is invariant under the two Wilson
loops `rowWilsonLoop L 0`, `columnWilsonLoop L 0` and the two 't Hooft loops
`tHooftLoop L (-1, 1)`, `tHooftLoop L (1, -1)` is zero or the whole ground space. The four loops
act as the Pauli operators `Z₁, Z₂, X₁, X₂` of two qubits in the basis
`LGT.Z2.toricCodeGroundBasis`. -/
theorem eq_bot_or_eq_toricCodeGroundSpace (U : Submodule ℂ 𝓗) (hU : U ≤ toricCodeGroundSpace L)
    (hW₁ : ∀ ψ ∈ U, rowWilsonLoop L 0 ψ ∈ U) (hW₂ : ∀ ψ ∈ U, columnWilsonLoop L 0 ψ ∈ U)
    (hT₁ : ∀ ψ ∈ U, tHooftLoop L (-1, 1) ψ ∈ U) (hT₂ : ∀ ψ ∈ U, tHooftLoop L (1, -1) ψ ∈ U) :
    U = ⊥ ∨ U = toricCodeGroundSpace L := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨ψ, hψU, hψ0⟩ := (Submodule.ne_bot_iff U).mp hbot
  refine le_antisymm hU fun φ hφ ↦ ?_
  set b := toricCodeGroundBasis L
  have hT : ∀ u, ∀ φ ∈ U, tHooftLoop L u φ ∈ U := by
    rintro ⟨a, c⟩ φ hφ
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or c with rfl | rfl
    · rw [show ((1 : ℤˣ), (1 : ℤˣ)) = 1 from rfl, tHooftLoop_one]
      exact hφ
    · exact hT₂ φ hφ
    · exact hT₁ φ hφ
    · rw [show ((-1 : ℤˣ), (-1 : ℤˣ)) = (-1, 1) * (1, -1) by decide, tHooftLoop_mul,
        Module.End.mul_apply]
      exact hT₁ _ (hT₂ φ hφ)
  have hsum : ∀ χ : toricCodeGroundSpace L, (χ : 𝓗) = ∑ w, b.repr χ w • (b w : 𝓗) := fun χ ↦ by
    have := congrArg Subtype.val (b.sum_repr χ)
    rw [Submodule.coe_sum] at this
    exact this.symm
  obtain ⟨χ, rfl⟩ : ∃ χ : toricCodeGroundSpace L, (χ : 𝓗) = ψ := ⟨⟨ψ, hU hψU⟩, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, b.repr χ w ≠ 0 := by
    by_contra! h
    exact hψ0 (by rw [hsum]; simp [h])
  let Q : Module.End ℂ 𝓗 :=
    (1 + ((w.1 : ℤ) : ℂ) • rowWilsonLoop L 0) * (1 + ((w.2 : ℤ) : ℂ) • columnWilsonLoop L 0)
  have hQb : ∀ w', Q (b w') = (if w' = w then 4 else 0 : ℂ) • (b w' : 𝓗) := fun w' ↦ by
    rw [← sign_projector_eq]
    simp only [Q, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
      LinearMap.smul_apply, columnWilsonLoop_toricCodeGroundBasis, map_add, map_smul,
      rowWilsonLoop_toricCodeGroundBasis, b]
    module
  have hQU : Q χ ∈ U := by
    have h1 : ∀ χ ∈ U, (1 + ((w.2 : ℤ) : ℂ) • columnWilsonLoop L 0) χ ∈ U := fun χ hχ ↦ by
      simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply]
      exact U.add_mem hχ (U.smul_mem _ (hW₂ χ hχ))
    have h2 : ∀ χ ∈ U, (1 + ((w.1 : ℤ) : ℂ) • rowWilsonLoop L 0) χ ∈ U := fun χ hχ ↦ by
      simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply]
      exact U.add_mem hχ (U.smul_mem _ (hW₁ χ hχ))
    exact h2 _ (h1 _ hψU)
  have hQψ : Q χ = (4 * b.repr χ w) • (b w : 𝓗) := by
    rw [hsum, map_sum, Finset.sum_eq_single w (fun w' _ h ↦ by simp [hQb, h]) (by simp),
      map_smul, hQb]
    simp only [ite_true, smul_smul, mul_comm]
  have hbw : (b w : 𝓗) ∈ U := by
    rw [hQψ] at hQU
    exact (U.smul_mem_iff (mul_ne_zero (by norm_num) hw)).mp hQU
  have hb : ∀ w', (b w' : 𝓗) ∈ U := fun w' ↦ by
    have := hT (w' * w) _ hbw
    rwa [tHooftLoop_toricCodeGroundBasis, mul_assoc, units_prod_mul_self, mul_one] at this
  obtain ⟨φ, rfl⟩ : ∃ φ' : toricCodeGroundSpace L, (φ' : 𝓗) = φ := ⟨⟨φ, hφ⟩, rfl⟩
  rw [hsum]
  exact U.sum_mem fun w' _ ↦ U.smul_mem _ (hb w')

/-! ### The 't Hooft loops and the sectors of the duality -/

theorem sectorSign_neg_one_one : ∀ s : ℤˣ × ℤˣ, sectorSign s (-1, 1) = s.1 := by
  unfold sectorSign signPairing
  decide

theorem sectorSign_one_neg_one : ∀ s : ℤˣ × ℤˣ, sectorSign s (1, -1) = s.2 := by
  unfold sectorSign signPairing
  decide

/-- **The twisted duality maps diagonalize the 't Hooft loops**: on the image of the duality
map of the sector `s`, the 't Hooft loop `tHooftLoop L w` acts as the character
`sectorSign s w`. -/
theorem tHooftLoop_comp_torusDualityMap (w s : ℤˣ × ℤˣ) :
    tHooftLoop L w ∘ₗ torusDualityMap s = ((sectorSign s w : ℤ) : ℂ) • torusDualityMap s := by
  refine LinearMap.ext fun x ↦ (configBasis _ _).ext_elem fun q ↦ ?_
  have hΦ : fluxMap (squareTorus L) (squareTorusPlaquettes L) (q.2 * windingConfig w) =
      fluxMap (squareTorus L) (squareTorusPlaquettes L) q.2 := funext fun v ↦ by
    rw [fluxMap_torus, fluxMap_torus, plaquetteSign_mul, plaquetteSign_windingConfig, mul_one]
  rw [LinearMap.comp_apply, tHooftLoop, configBasis_repr_flipOp, LinearMap.smul_apply, map_smul,
    Finsupp.smul_apply, configBasis_repr_torusDualityMap, configBasis_repr_torusDualityMap,
    smul_eq_mul, hΦ, winding_mul, winding_windingConfig, sectorSign_mul_right, Units.val_mul,
    Int.cast_mul]
  ring

private theorem intCast_units_injective {a b : ℤˣ} (h : ((a : ℤ) : ℂ) = ((b : ℤ) : ℂ)) : a = b :=
  Units.ext (Int.cast_injective h)

/-- **The sectors of the duality are the eigenspaces of the 't Hooft loops**: the image of the
twisted duality map of the sector `s` consists of the gauge-invariant states on which the
't Hooft loop of the column `x = 0` acts as `s.1` and that of the row `y = 0` as `s.2`. In
particular the image of the untwisted duality map `LGT.Z2.dualityMap` is the gauge-invariant
subspace on which both 't Hooft loops act as `1`. -/
theorem range_torusDualityMap (s : ℤˣ × ℤˣ) :
    LinearMap.range (torusDualityMap (L := L) s) = (system (L := L)).physical ⊓
      Module.End.eigenspace (tHooftLoop L (-1, 1)) ((s.1 : ℤ) : ℂ) ⊓
      Module.End.eigenspace (tHooftLoop L (1, -1)) ((s.2 : ℤ) : ℂ) := by
  have hT := fun w s x ↦ LinearMap.congr_fun (tHooftLoop_comp_torusDualityMap (L := L) w s) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hT
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨⟨torusDualityMap_mem_physical s x, ?_⟩, ?_⟩ <;>
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hT]
    · rw [sectorSign_neg_one_one]
    · rw [sectorSign_one_neg_one]
  · rintro ψ ⟨⟨hψ, h1⟩, h2⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at h1 h2
    obtain ⟨x, hx, rfl⟩ := exists_torusDualitySum_eq hψ
    have key : ∀ w, tHooftLoop L w (torusDualitySum x) =
        ((sectorSign s w : ℤ) : ℂ) • torusDualitySum x →
        ∀ s', sectorSign s' w ≠ sectorSign s w → x s' = 0 := by
      intro w hw s' hs'
      have hsum : torusDualitySum
          (fun s' ↦ (((sectorSign s' w : ℤ) : ℂ) - ((sectorSign s w : ℤ) : ℂ)) • x s') = 0 := by
        calc torusDualitySum
              (fun s' ↦ (((sectorSign s' w : ℤ) : ℂ) - ((sectorSign s w : ℤ) : ℂ)) • x s') =
            ∑ s', (((sectorSign s' w : ℤ) : ℂ) • torusDualityMap s' (x s') -
              ((sectorSign s w : ℤ) : ℂ) • torusDualityMap s' (x s')) := by
              rw [torusDualitySum_apply]
              exact Finset.sum_congr rfl fun s' _ ↦ by rw [map_smul]; exact sub_smul (M := 𝓗) _ _ _
          _ = tHooftLoop L w (torusDualitySum x) -
              ((sectorSign s w : ℤ) : ℂ) • torusDualitySum x := by
              rw [Finset.sum_sub_distrib, ← Finset.smul_sum, torusDualitySum_apply, map_sum]
              simp only [hT]
          _ = 0 := by rw [hw, sub_self]
      have h0 := torusDualitySum_eq_zero
        (x := fun s' ↦ (((sectorSign s' w : ℤ) : ℂ) - ((sectorSign s w : ℤ) : ℂ)) • x s')
        (fun s' ↦ Submodule.smul_mem _ _ (hx s')) hsum
      exact (smul_eq_zero.mp (congrFun h0 s')).resolve_left
        (sub_ne_zero.mpr fun h ↦ hs' (intCast_units_injective h))
    have hzero : ∀ s', s' ≠ s → x s' = 0 := by
      intro s' hs'
      by_cases h : s'.1 = s.1
      · refine key (1, -1) (by rw [sectorSign_one_neg_one]; exact h2) s' ?_
        rw [sectorSign_one_neg_one, sectorSign_one_neg_one]
        exact fun h' ↦ hs' (Prod.ext h h')
      · refine key (-1, 1) (by rw [sectorSign_neg_one_one]; exact h1) s' ?_
        rwa [sectorSign_neg_one_one, sectorSign_neg_one_one]
    refine ⟨x s, ?_⟩
    rw [torusDualitySum_apply, Finset.sum_eq_single s (fun s' _ hs' ↦ by rw [hzero s' hs',
      map_zero]) (by simp)]

/-- **The untwisted sector is the common fixed space of the 't Hooft loops**: the image of the
duality map `LGT.Z2.dualityMap` of the torus is the gauge-invariant subspace on which both
't Hooft loops act as `1`. -/
theorem range_dualityMap_torus :
    LinearMap.range (dualityMap (squareTorus L) (squareTorusPlaquettes L)) =
      (system (L := L)).physical ⊓ Module.End.eigenspace (tHooftLoop L (-1, 1)) 1 ⊓
        Module.End.eigenspace (tHooftLoop L (1, -1)) 1 := by
  rw [← torusDualityMap_one, range_torusDualityMap]
  simp

end Torus

end Z2

end LGT

end
