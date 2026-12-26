/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTruncation
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless

/-!
# Finite lattices that agree with `ℤ^d` on a box

The links of the infinite lattice `ℤ^d` are the pairs `(y, μ)`, the link from `y` to `y + μ̂`
(`LGT.IntLink`). The box with corner `u` and side `L` consists of the vertices `y` with
`u_i ≤ y_i < u_i + L`; the vertex `y` has a distance of at least `m` from its boundary if
`u_i + m ≤ y_i` and `y_i + m < u_i + L` for all `i` (`LGT.InBox`).

A finite lattice with links in `ℤ^d` agrees with `ℤ^d` on the box
(`LGT.AgreesOnBox`), if it contains the links and the plaquettes of the box, and if every
plaquette through a link that starts at a vertex in the interior of the box is a plaquette of
the box. Nothing is assumed on the other links and plaquettes, that is, on the boundary
conditions. Examples are

* the open lattice with corner `u` and side `L` (`LGT.agreesOnBox_hypercubicOpen`);
* the torus of side `L`, whose links outside the box are those that wrap around
  (`LGT.agreesOnBox_hypercubicTorus`);
* any of these for a smaller box (`LGT.AgreesOnBox.mono`).

The function `LGT.boxLevel` of the vertices is zero at a distance of at least `m` from the boundary
and varies by at most one on the plaquettes of such a lattice (`LGT.AgreesOnBox.boxLevel_le`).
-/

open Finset

namespace LGT

/-- The links `(y, μ)` of `ℤ^d`, from `y` to `y + μ̂`. -/
abbrev IntLink (d : ℕ) : Type := (Fin d → ℤ) × Fin d

variable {d : ℕ}

/-- The vertex `y` of the box with corner `u` and side `L`, at a distance of at least `m` from the
boundary. -/
def InBox (u : Fin d → ℤ) (L m : ℕ) (y : Fin d → ℤ) : Prop :=
  ∀ i, u i + m ≤ y i ∧ y i + m < u i + L

theorem InBox.mono {u : Fin d → ℤ} {L m m' : ℕ} (h : m' ≤ m) {y : Fin d → ℤ} (hy : InBox u L m y) :
    InBox u L m' y := fun i ↦ by
  have := hy i
  omega

/-- The distance from the boundary changes by at most one between vertices whose coordinates differ
by at most one. -/
theorem InBox.of_abs_sub_le {u : Fin d → ℤ} {L m : ℕ} {y y' : Fin d → ℤ}
    (hy : InBox u L (m + 1) y) (h : ∀ i, |y i - y' i| ≤ 1) : InBox u L m y' := fun i ↦ by
  have h1 := hy i
  have h2 := abs_le.1 (h i)
  push_cast at h1
  omega

/-- The steps of the plaquette of `ℤ^d` at `y` in the directions `μ`, `ν`: along `(y, μ)` and
`(y + μ̂, ν)`, back along `(y + ν̂, μ)` and `(y, ν)`. -/
def intPlaquetteSteps (y : Fin d → ℤ) (μ ν : Fin d) : List (IntLink d × Bool) :=
  [((y, μ), false), ((y + Pi.single μ 1, ν), false), ((y + Pi.single ν 1, μ), true), ((y, ν), true)]

theorem intPlaquetteSteps_injective {y y' : Fin d → ℤ} {μ μ' ν ν' : Fin d}
    (h : intPlaquetteSteps y μ ν = intPlaquetteSteps y' μ' ν') : y = y' ∧ μ = μ' ∧ ν = ν' := by
  simp only [intPlaquetteSteps, List.cons.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.2.1.1.2⟩

/-- The links of a plaquette start at vertices whose coordinates differ by at most one. -/
theorem abs_sub_le_of_mem_intPlaquetteSteps {y : Fin d → ℤ} {μ ν : Fin d} {t t' : IntLink d × Bool}
    (h : t ∈ intPlaquetteSteps y μ ν) (h' : t' ∈ intPlaquetteSteps y μ ν) (i : Fin d) :
    |t.1.1 i - t'.1.1 i| ≤ 1 := by
  have key : ∀ t ∈ intPlaquetteSteps y μ ν, y i ≤ t.1.1 i ∧ t.1.1 i ≤ y i + 1 := fun t ht ↦ by
    have hs : ∀ κ : Fin d, (0 : ℤ) ≤ (Pi.single κ 1 : Fin d → ℤ) i ∧
        (Pi.single κ 1 : Fin d → ℤ) i ≤ 1 := fun κ ↦ by
      rw [Pi.single_apply]
      split_ifs <;> simp
    simp only [intPlaquetteSteps, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [hs]
  have h1 := key t h
  have h2 := key t' h'
  rw [abs_le]
  omega

section Agrees

variable {V E P : Type*} [DecidableEq E] {Λ : Lattice V E}

/-- **A finite lattice with links in `ℤ^d` that agrees with `ℤ^d` on the box** with corner `u` and
side `L`. The boundary conditions are arbitrary. -/
structure AgreesOnBox (plaq : P → Σ x : V, Λ.Path x x) (η : E ↪ IntLink d) (u : Fin d → ℤ)
    (L : ℕ) : Prop where
  /-- The links of the box are links of the lattice. -/
  link : ∀ y μ, InBox u L 0 y → y μ + 1 < u μ + L → (y, μ) ∈ Set.range η
  /-- The plaquettes of the box are plaquettes of the lattice. -/
  plaquette : ∀ y μ ν, μ < ν → InBox u L 0 y → y μ + 1 < u μ + L → y ν + 1 < u ν + L →
    ∃ p, (plaq p).2.steps.map (Prod.map η id) = intPlaquetteSteps y μ ν
  /-- A plaquette through a link that starts in the interior is a plaquette of the box. -/
  interior : ∀ p, ∀ e ∈ (plaq p).2.links, InBox u L 1 (η e).1 →
    ∃ y μ ν, μ < ν ∧ InBox u L 0 y ∧ y μ + 1 < u μ + L ∧ y ν + 1 < u ν + L ∧
      (plaq p).2.steps.map (Prod.map η id) = intPlaquetteSteps y μ ν
  /-- Every plaquette is counted once. -/
  injective : ∀ p p', (plaq p).2.steps = (plaq p').2.steps → p = p'
  /-- Every plaquette has a link. -/
  nonempty : ∀ p, (plaq p).2.links.Nonempty

/-- The coordinates of the vertices of a smaller box. -/
theorem InBox.of_subset {u u' : Fin d → ℤ} {L L' m : ℕ} (hu : ∀ i, u i ≤ u' i)
    (hL : ∀ i, u' i + L' ≤ u i + L) {y : Fin d → ℤ} (hy : InBox u' L' m y) : InBox u L m y :=
  fun i ↦ by
    have h1 := hy i
    have h2 := hu i
    have h3 := hL i
    omega

/-- **A lattice that agrees with `ℤ^d` on a box agrees with it on every smaller box.** -/
theorem AgreesOnBox.mono {plaq : P → Σ x : V, Λ.Path x x} {η : E ↪ IntLink d} {u u' : Fin d → ℤ}
    {L L' : ℕ} (h : AgreesOnBox plaq η u L) (hu : ∀ i, u i ≤ u' i)
    (hL : ∀ i, u' i + L' ≤ u i + L) : AgreesOnBox plaq η u' L' where
  link y μ hy hμ := h.link y μ (hy.of_subset hu hL) (hμ.trans_le (hL μ))
  plaquette y μ ν hμν hy hμ hν :=
    h.plaquette y μ ν hμν (hy.of_subset hu hL) (hμ.trans_le (hL μ)) (hν.trans_le (hL ν))
  interior p e he hy := by
    obtain ⟨y, μ, ν, hμν, -, -, -, hst⟩ := h.interior p e he (hy.of_subset hu hL)
    -- the base point and the corners are at distance one from the interior link
    have hmem : ∃ t ∈ intPlaquetteSteps y μ ν, t.1 = η e := by
      rw [Lattice.Path.mem_links_iff, Lattice.Path.linkList] at he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      exact ⟨Prod.map η id t, hst ▸ List.mem_map_of_mem ht, rfl⟩
    obtain ⟨t, ht, hte⟩ := hmem
    have hbox : ∀ t' ∈ intPlaquetteSteps y μ ν, InBox u' L' 0 t'.1.1 := fun t' ht' ↦ by
      refine InBox.of_abs_sub_le (y := (η e).1) hy fun i ↦ ?_
      rw [← hte]
      exact abs_sub_le_of_mem_intPlaquetteSteps ht ht' i
    have h1 := hbox ((y, μ), false) (by simp [intPlaquetteSteps])
    have h2 := hbox ((y + Pi.single μ 1, ν), false) (by simp [intPlaquetteSteps]) μ
    have h3 := hbox ((y + Pi.single ν 1, μ), true) (by simp [intPlaquetteSteps]) ν
    simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_zero, add_zero] at h2 h3
    exact ⟨y, μ, ν, hμν, h1, h2.2, h3.2, hst⟩
  injective := h.injective
  nonempty := h.nonempty

open Classical in
/-- The number of steps to the vertices at a distance of at least `m` from the boundary, at most
`m`. -/
noncomputable def boxLevel (u : Fin d → ℤ) (L m : ℕ) (y : Fin d → ℤ) : ℕ :=
  m - Nat.findGreatest (fun j ↦ InBox u L j y) m

theorem boxLevel_eq_zero {u : Fin d → ℤ} {L m : ℕ} {y : Fin d → ℤ} (hy : InBox u L m y) :
    boxLevel u L m y = 0 := by
  classical
  have := Nat.le_findGreatest (P := fun j ↦ InBox u L j y) le_rfl hy
  rw [boxLevel]
  omega

theorem inBox_one_of_boxLevel_lt {u : Fin d → ℤ} {L m : ℕ} {y : Fin d → ℤ}
    (hy : boxLevel u L m y < m) : InBox u L 1 y := by
  classical
  rw [boxLevel] at hy
  have h1 : Nat.findGreatest (fun j ↦ InBox u L j y) m ≠ 0 := by omega
  exact (Nat.findGreatest_of_ne_zero rfl h1).mono (by omega)

/-- **The level varies by at most one on the plaquettes.** -/
theorem AgreesOnBox.boxLevel_le {plaq : P → Σ x : V, Λ.Path x x} {η : E ↪ IntLink d}
    {u : Fin d → ℤ} {L : ℕ} (h : AgreesOnBox plaq η u L) (m : ℕ) (p : P) {e e' : E}
    (he : e ∈ (plaq p).2.links) (he' : e' ∈ (plaq p).2.links) :
    boxLevel u L m (η e).1 ≤ boxLevel u L m (η e').1 + 1 := by
  classical
  rw [boxLevel, boxLevel]
  set j := Nat.findGreatest (fun j ↦ InBox u L j (η e').1) m with hj
  by_cases hj1 : j ≤ 1
  · omega
  have hje : InBox u L j (η e').1 := Nat.findGreatest_of_ne_zero hj.symm (by omega)
  have hjm : j ≤ m := Nat.findGreatest_le m
  obtain ⟨y, μ, ν, -, -, -, -, hst⟩ := h.interior p e' he' (hje.mono (by omega))
  have hmem : ∀ e ∈ (plaq p).2.links, ∃ t ∈ intPlaquetteSteps y μ ν, t.1 = η e := fun e he ↦ by
    rw [Lattice.Path.mem_links_iff, Lattice.Path.linkList] at he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    exact ⟨Prod.map η id t, hst ▸ List.mem_map_of_mem ht, rfl⟩
  obtain ⟨t, ht, hte⟩ := hmem e he
  obtain ⟨t', ht', hte'⟩ := hmem e' he'
  have h1 : InBox u L (j - 1) (η e).1 := by
    refine InBox.of_abs_sub_le (y := (η e').1) (by rwa [Nat.sub_add_cancel (by omega)])
      fun i ↦ ?_
    rw [← hte, ← hte']
    exact abs_sub_le_of_mem_intPlaquetteSteps ht' ht i
  have h2 := Nat.le_findGreatest (P := fun j ↦ InBox u L j (η e).1) (by omega : j - 1 ≤ m) h1
  omega

end Agrees

/-! ### The open lattice -/

/-- The links of the open lattice, with the corner at `u`. -/
def openLinkEmb (u : Fin d → ℤ) (L : ℕ) : HypercubicOpenLink L d ↪ IntLink d :=
  ⟨fun e ↦ (fun i ↦ u i + ((e.val.1 i : ℕ) : ℤ), e.val.2), fun e e' h ↦ by
    refine Subtype.ext (Prod.ext (funext fun i ↦ Fin.ext ?_) (Prod.ext_iff.1 h).2)
    have := congrFun (Prod.ext_iff.1 h).1 i
    dsimp only at this
    omega⟩

/-- The vertices of the box. -/
theorem exists_eq_add_coe {u y : Fin d → ℤ} {L : ℕ} (hy : InBox u L 0 y) :
    ∃ x : Fin d → Fin L, ∀ i, y i = u i + ((x i : ℕ) : ℤ) := by
  refine ⟨fun i ↦ ⟨(y i - u i).toNat, ?_⟩, fun i ↦ ?_⟩
  · have := hy i
    push_cast at this
    omega
  · have := hy i
    push_cast at this
    dsimp only
    omega

/-- A step of the open lattice in `ℤ^d`. -/
theorem coe_hypercubicOpenStep (u : Fin d → ℤ) {L : ℕ} (x : Fin d → Fin L) {κ : Fin d}
    (h : (x κ : ℕ) + 1 < L) : (fun i ↦ u i + ((hypercubicOpenStep x κ h i : ℕ) : ℤ)) =
      (fun i ↦ u i + ((x i : ℕ) : ℤ)) + Pi.single κ 1 := funext fun i ↦ by
  rw [Pi.add_apply]
  by_cases hi : i = κ
  · subst hi
    rw [hypercubicOpenStep_self, Pi.single_eq_same]
    push_cast
    ring
  · rw [hypercubicOpenStep_of_ne _ _ hi, Pi.single_eq_of_ne hi, add_zero]

theorem map_steps_hypercubicOpenSquares (u : Fin d → ℤ) (L : ℕ)
    (p : {p : HypercubicOpenPlaquetteIndex L d // p.val.2.val.1 < p.val.2.val.2}) :
    (hypercubicOpenSquares L d p).2.steps.map (Prod.map (openLinkEmb u L) id) =
      intPlaquetteSteps (fun i ↦ u i + ((p.val.val.1 i : ℕ) : ℤ)) p.val.val.2.val.1
        p.val.val.2.val.2 := by
  obtain ⟨⟨⟨x, ⟨⟨μ, ν⟩, hne⟩⟩, h1, h2⟩, hlt⟩ := p
  simp only [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.steps_forward,
    Lattice.Path.steps_backward, Lattice.Path.steps_cast, Lattice.Path.steps_nil, List.map_cons,
    List.map_nil, intPlaquetteSteps]
  simp only [openLinkEmb, Prod.map, id_eq]
  refine List.cons_eq_cons.2 ⟨rfl, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩
  · exact congrArg (fun z ↦ ((z, ν), false)) (coe_hypercubicOpenStep u x h1)
  · exact congrArg (fun z ↦ ((z, μ), true)) (coe_hypercubicOpenStep u x h2)

/-- **The open lattice agrees with `ℤ^d` on its box.** -/
theorem agreesOnBox_hypercubicOpen (u : Fin d → ℤ) (L : ℕ) :
    AgreesOnBox (hypercubicOpenSquares L d) (openLinkEmb u L) u L where
  link y μ hy hμ := by
    obtain ⟨x, hx⟩ := exists_eq_add_coe hy
    refine ⟨⟨(x, μ), ?_⟩, Prod.ext (funext fun i ↦ (hx i).symm) rfl⟩
    have := hx μ
    dsimp only
    omega
  plaquette y μ ν hμν hy hμ hν := by
    obtain ⟨x, hx⟩ := exists_eq_add_coe hy
    have h1 := hx μ
    have h2 := hx ν
    refine ⟨⟨⟨(x, ⟨(μ, ν), hμν.ne⟩), ?_, ?_⟩, hμν⟩, ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega
    · rw [map_steps_hypercubicOpenSquares]
      exact congrArg (intPlaquetteSteps · μ ν) (funext fun i ↦ (hx i).symm)
  interior p e _ _ := by
    refine ⟨_, _, _, p.property, fun i ↦ ?_, ?_, ?_, map_steps_hypercubicOpenSquares u L p⟩
    · have := (p.val.val.1 i).isLt
      push_cast
      omega
    · have := p.val.property.1
      omega
    · have := p.val.property.2
      omega
  injective p p' h := by
    have h1 := congrArg (List.map (Prod.map (openLinkEmb u L) id)) h
    rw [map_steps_hypercubicOpenSquares, map_steps_hypercubicOpenSquares] at h1
    obtain ⟨h2, h3, h4⟩ := intPlaquetteSteps_injective h1
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i ↦ Fin.ext ?_)
      (Subtype.ext (Prod.ext h3 h4))))
    have := congrFun h2 i
    omega
  nonempty p := ⟨p.val.link₁, by
    simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.links]⟩

/-! ### The torus -/

/-- The links of the torus, with the representatives of the vertices in the box with corner `u`. -/
def torusLinkEmb (u : Fin d → ℤ) (L : ℕ) [NeZero L] : (Fin d → ZMod L) × Fin d ↪ IntLink d :=
  ⟨fun e ↦ (fun i ↦ u i + ((e.1 i).val : ℤ), e.2), fun e e' h ↦ by
    refine Prod.ext (funext fun i ↦ ZMod.val_injective L ?_) (Prod.ext_iff.1 h).2
    have := congrFun (Prod.ext_iff.1 h).1 i
    dsimp only at this
    omega⟩

/-- A step that does not wrap around. -/
theorem torusLinkEmb_add_single {u : Fin d → ℤ} {L : ℕ} [NeZero L] {x : Fin d → ZMod L} {κ : Fin d}
    (h : (x κ).val + 1 < L) :
    (fun i ↦ u i + (((x + Pi.single κ 1 : Fin d → ZMod L) i).val : ℤ)) =
      (fun i ↦ u i + ((x i).val : ℤ)) + Pi.single κ 1 := funext fun i ↦ by
  rw [Pi.add_apply, Pi.add_apply]
  by_cases hi : i = κ
  · subst hi
    have hL : Fact (1 < L) := ⟨by omega⟩
    rw [Pi.single_eq_same, Pi.single_eq_same, ZMod.val_add_of_lt (by rwa [ZMod.val_one]),
      ZMod.val_one]
    push_cast
    ring
  · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, add_zero, add_zero]

theorem map_steps_hypercubicSquares (u : Fin d → ℤ) (L : ℕ) [NeZero L]
    (p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2})
    (h1 : (p.1 p.2.val.1).val + 1 < L) (h2 : (p.1 p.2.val.2).val + 1 < L) :
    (hypercubicSquares L d p).2.steps.map (Prod.map (torusLinkEmb u L) id) =
      intPlaquetteSteps (fun i ↦ u i + ((p.1 i).val : ℤ)) p.2.val.1 p.2.val.2 := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  simp only [hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps_forward,
    Lattice.Path.steps_backward, Lattice.Path.steps_cast, Lattice.Path.steps_nil, List.map_cons,
    List.map_nil, intPlaquetteSteps]
  simp only [torusLinkEmb, Prod.map, id_eq]
  refine List.cons_eq_cons.2 ⟨rfl, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩
  · exact congrArg (fun z ↦ ((z, ν), false)) (torusLinkEmb_add_single h1)
  · exact congrArg (fun z ↦ ((z, μ), true)) (torusLinkEmb_add_single h2)

/-- **The torus agrees with `ℤ^d` on the box** that contains one representative of every vertex. -/
theorem agreesOnBox_hypercubicTorus (u : Fin d → ℤ) (L : ℕ) [NeZero L] :
    AgreesOnBox (hypercubicSquares L d) (torusLinkEmb u L) u L where
  link y μ hy hμ := by
    obtain ⟨x, hx⟩ := exists_eq_add_coe hy
    refine ⟨(fun i ↦ ((x i : ℕ) : ZMod L), μ), Prod.ext (funext fun i ↦ ?_) rfl⟩
    change u i + ((((x i : ℕ) : ZMod L).val : ℕ) : ℤ) = y i
    rw [ZMod.val_natCast_of_lt (x i).isLt, hx i]
  plaquette y μ ν hμν hy hμ hν := by
    obtain ⟨x, hx⟩ := exists_eq_add_coe hy
    have h1 := hx μ
    have h2 := hx ν
    have hv : ∀ i, (((x i : ℕ) : ZMod L).val) = x i := fun i ↦ ZMod.val_natCast_of_lt (x i).isLt
    refine ⟨(fun i ↦ ((x i : ℕ) : ZMod L), ⟨(μ, ν), hμν⟩), ?_⟩
    rw [map_steps_hypercubicSquares u L _ (by dsimp only; rw [hv]; omega)
      (by dsimp only; rw [hv]; omega)]
    refine congrArg (intPlaquetteSteps · μ ν) (funext fun i ↦ ?_)
    dsimp only
    rw [hv, hx i]
  interior p e he hy := by
    obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
    -- no step of the plaquette wraps around
    have key : ∀ κ : Fin d, 1 ≤ ((x + Pi.single κ 1 : Fin d → ZMod L) κ).val →
        (x κ).val + 1 < L := fun κ h ↦ by
      by_contra hκ
      have h1 := ZMod.val_lt (x κ)
      have h2 : (x κ).val + 1 = L := by omega
      have h3 : (x + Pi.single κ 1 : Fin d → ZMod L) κ = 0 := by
        rw [Pi.add_apply, Pi.single_eq_same, ← ZMod.natCast_zmod_val (x κ), ← Nat.cast_one,
          ← Nat.cast_add, h2, ZMod.natCast_self]
      rw [h3, ZMod.val_zero] at h
      omega
    have hint : ∀ (z : Fin d → ZMod L), InBox u L 1 (fun i ↦ u i + ((z i).val : ℤ)) →
        ∀ i, 1 ≤ (z i).val ∧ (z i).val + 1 < L := fun z hz i ↦ by
      have := hz i
      push_cast at this
      omega
    have hbase : (x μ).val + 1 < L ∧ (x ν).val + 1 < L := by
      change e ∈ (hypercubicPlaquette x μ ν).links at he
      rw [links_hypercubicPlaquette] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨(hint _ hy μ).2, (hint _ hy ν).2⟩
      · refine ⟨key μ (hint _ hy μ).1, ?_⟩
        have := (hint (x + Pi.single μ 1) hy ν).2
        rwa [Pi.add_apply, Pi.single_eq_of_ne hlt.ne', add_zero] at this
      · refine ⟨?_, key ν (hint _ hy ν).1⟩
        have := (hint (x + Pi.single ν 1) hy μ).2
        rwa [Pi.add_apply, Pi.single_eq_of_ne hlt.ne, add_zero] at this
      · exact ⟨(hint _ hy μ).2, (hint _ hy ν).2⟩
    refine ⟨_, _, _, hlt, fun i ↦ ?_, ?_, ?_,
      map_steps_hypercubicSquares u L (x, ⟨(μ, ν), hlt⟩) hbase.1 hbase.2⟩
    · have := ZMod.val_lt (x i)
      push_cast
      omega
    · have := hbase.1
      dsimp only
      omega
    · have := hbase.2
      dsimp only
      omega
  injective p p' h := by
    obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
    obtain ⟨x', ⟨⟨μ', ν'⟩, hlt'⟩⟩ := p'
    simp only [hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps_forward,
      List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, -⟩, ⟨⟨-, rfl⟩, -⟩, -⟩ := h
    rfl
  nonempty p := ⟨(p.1, p.2.val.1), by
    rw [hypercubicSquares, links_hypercubicPlaquette]
    simp⟩

end LGT
