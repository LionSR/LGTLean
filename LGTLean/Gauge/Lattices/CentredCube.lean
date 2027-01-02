/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBoxes
import LGTLean.Net.LocalNetPropagation
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Centred cubes in the lattice `ℤ^d` and in the tori

The lattice `ℤ^d` is the torus `LGT.hypercubicTorus 0 d`, since the residues modulo `0` are the
integers. So `ℤ^d` and the tori of period `L` can be treated together. The cube of the vertices with
the coordinates `-n, …, n` is contained in the torus of period `L` if `L = 0` or `2 n < L`.

* `LGT.centredVertex`, `LGT.centredLink`: the vertices and links of the cube, the open lattice with
  `2 n + 1` vertices in every direction, in the torus of period `L`. The image is the set of the
  vertices with `LGT.cubeNorm` at most `n`, the largest absolute value of a coordinate for the
  representatives next to zero (`LGT.exists_centredVertex`).
* `LGT.cubeLift`: the torus of period `L` in `ℤ^d`, every vertex being represented by the
  coordinates next to zero. On the cube this is the identity (`LGT.cubeLift_centredVertex`).
* `LGT.steps_hypercubicSquares_cube`: the plaquettes of the cube are plaquettes of the torus.
* `LGT.staggering`: the two sublattices.
* `LGT.notMem_ball_of_cubeNorm`: a term whose base point has the norm `k` is not reached from a
  region in the cube with half side `m` in fewer than `(k - m - 2) / 2` steps through overlapping
  supports.
* `LGT.exists_cubeRank`: there is a numbering of the vertices of `ℤ^d` by growing cubes.
-/

open Finset

namespace LGT

variable {d n L : ℕ}

/-! ### Representatives next to zero -/

theorem valMinAbs_intCast {z : ℤ} (h : L = 0 ∨ 2 * z.natAbs < L) :
    ((z : ZMod L)).valMinAbs = z := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [ZMod.valMinAbs_def_zero]
    exact Int.cast_id
  · have : NeZero L := ⟨hL.ne'⟩
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> omega

/-- The largest absolute value of a coordinate of a vertex, for the representatives next to
zero. -/
def cubeNorm (v : Fin d → ZMod L) : ℕ :=
  univ.sup fun i ↦ (v i).valMinAbs.natAbs

theorem cubeNorm_le_iff {v : Fin d → ZMod L} {k : ℕ} :
    cubeNorm v ≤ k ↔ ∀ i, (v i).valMinAbs.natAbs ≤ k := by
  simp [cubeNorm]

theorem natAbs_le_cubeNorm (v : Fin d → ZMod L) (i : Fin d) :
    (v i).valMinAbs.natAbs ≤ cubeNorm v := cubeNorm_le_iff.1 le_rfl i

theorem natAbs_valMinAbs_one_le : ((1 : ZMod L).valMinAbs).natAbs ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rfl
  · have : NeZero L := ⟨hL.ne'⟩
    rw [ZMod.valMinAbs_natAbs_eq_min]
    refine (min_le_left _ _).trans ?_
    rw [← Nat.cast_one, ZMod.val_natCast]
    exact Nat.mod_le _ _

theorem natAbs_valMinAbs_single_le (μ i : Fin d) :
    ((Pi.single μ 1 : Fin d → ZMod L) i).valMinAbs.natAbs ≤ 1 := by
  by_cases h : i = μ
  · rw [h, Pi.single_eq_same]
    exact natAbs_valMinAbs_one_le
  · rw [Pi.single_eq_of_ne h, ZMod.valMinAbs_zero]
    exact zero_le_one

/-- A step changes the norm by at most one. -/
theorem cubeNorm_add_single_le (v : Fin d → ZMod L) (μ : Fin d) :
    cubeNorm (v + Pi.single μ 1) ≤ cubeNorm v + 1 := cubeNorm_le_iff.2 fun i ↦ by
  refine (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans
    (add_le_add (natAbs_le_cubeNorm v i) (natAbs_valMinAbs_single_le μ i)))

theorem cubeNorm_le_add_single (v : Fin d → ZMod L) (μ : Fin d) :
    cubeNorm v ≤ cubeNorm (v + Pi.single μ 1) + 1 := cubeNorm_le_iff.2 fun i ↦ by
  have h1 : v i = (v + Pi.single μ 1 : Fin d → ZMod L) i + -(Pi.single μ 1 : Fin d → ZMod L) i := by
    rw [Pi.add_apply, add_neg_cancel_right]
  rw [h1]
  refine (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans
    (add_le_add (natAbs_le_cubeNorm _ i) ?_))
  rw [ZMod.natAbs_valMinAbs_neg]
  exact natAbs_valMinAbs_single_le μ i

/-! ### The cube -/

/-- The cube with the coordinates `-n, …, n` fits into the torus of period `L`; the period `0`
stands for `ℤ^d`. -/
def CubeFits (n L : ℕ) : Prop := L = 0 ∨ 2 * n < L

theorem cubeFits_zero : CubeFits n 0 := .inl rfl

/-- The vertices of the cube in the torus of period `L`. -/
def centredVertex (h : CubeFits n L) : (Fin d → Fin (2 * n + 1)) ↪ (Fin d → ZMod L) :=
  ⟨fun x i ↦ (((x i : ℕ) : ℤ) - n : ℤ), fun x y hxy ↦ funext fun i ↦ Fin.ext (by
    have h1 := congrArg ZMod.valMinAbs (congrFun hxy i)
    have hx := (x i).isLt
    have hy := (y i).isLt
    dsimp only at h1
    rw [valMinAbs_intCast (by unfold CubeFits at h; omega),
      valMinAbs_intCast (by unfold CubeFits at h; omega)] at h1
    omega)⟩

theorem centredVertex_apply (h : CubeFits n L) (x : Fin d → Fin (2 * n + 1)) (i : Fin d) :
    centredVertex h x i = (((x i : ℕ) : ℤ) - n : ℤ) := rfl

theorem valMinAbs_centredVertex (h : CubeFits n L) (x : Fin d → Fin (2 * n + 1)) (i : Fin d) :
    (centredVertex h x i).valMinAbs = ((x i : ℕ) : ℤ) - n := by
  have hx := (x i).isLt
  exact valMinAbs_intCast (by unfold CubeFits at h; omega)

theorem cubeNorm_centredVertex_le (h : CubeFits n L) (x : Fin d → Fin (2 * n + 1)) :
    cubeNorm (centredVertex h x) ≤ n := cubeNorm_le_iff.2 fun i ↦ by
  have hx := (x i).isLt
  rw [valMinAbs_centredVertex]
  omega

/-- The cube consists of the vertices with norm at most `n`. -/
theorem exists_centredVertex (h : CubeFits n L) {v : Fin d → ZMod L} (hv : cubeNorm v ≤ n) :
    ∃ x, centredVertex h x = v := by
  have h1 := cubeNorm_le_iff.1 hv
  refine ⟨fun i ↦ ⟨((v i).valMinAbs + n).toNat, by have := h1 i; omega⟩, funext fun i ↦ ?_⟩
  have h2 := h1 i
  rw [centredVertex_apply]
  conv_rhs => rw [← ZMod.coe_valMinAbs (v i)]
  congr 1
  dsimp only
  omega

/-- A step in the cube is a step in the torus. -/
theorem centredVertex_step (h : CubeFits n L) (x : Fin d → Fin (2 * n + 1)) {μ : Fin d}
    (hμ : (x μ : ℕ) + 1 < 2 * n + 1) :
    centredVertex h (hypercubicOpenStep x μ hμ) = centredVertex h x + Pi.single μ 1 :=
  funext fun i ↦ by
    rw [Pi.add_apply, centredVertex_apply, centredVertex_apply]
    by_cases hi : i = μ
    · subst hi
      rw [hypercubicOpenStep_self, Pi.single_eq_same]
      push_cast
      ring
    · rw [hypercubicOpenStep_of_ne _ _ hi, Pi.single_eq_of_ne hi, add_zero]

/-- The links of the cube in the torus of period `L`. -/
def centredLink (h : CubeFits n L) : HypercubicOpenLink (2 * n + 1) d ↪ (Fin d → ZMod L) × Fin d :=
  ⟨fun e ↦ (centredVertex h e.val.1, e.val.2), fun _ _ he ↦ Subtype.ext
    (Prod.ext ((centredVertex h).injective (Prod.ext_iff.1 he).1) (Prod.ext_iff.1 he).2)⟩

theorem centredLink_apply (h : CubeFits n L) (e : HypercubicOpenLink (2 * n + 1) d) :
    centredLink h e = (centredVertex h e.val.1, e.val.2) := rfl

/-- A link between two vertices of the cube is one of the cube. -/
theorem exists_centredLink (h : CubeFits n L) {v : Fin d → ZMod L} {μ : Fin d}
    (hv : cubeNorm v ≤ n) (hv' : (v μ).valMinAbs + 1 ≤ n) : ∃ e, centredLink h e = (v, μ) := by
  obtain ⟨x, rfl⟩ := exists_centredVertex h hv
  rw [valMinAbs_centredVertex] at hv'
  exact ⟨⟨(x, μ), by dsimp only; omega⟩, rfl⟩

/-- The plaquettes of the cube, every square being counted once. -/
abbrev CentredPlaquette (n d : ℕ) : Type :=
  {p : HypercubicOpenPlaquetteIndex (2 * n + 1) d // p.val.2.val.1 < p.val.2.val.2}

/-- The plaquettes of the cube in the torus of period `L`. -/
def centredPlaquette (h : CubeFits n L) :
    CentredPlaquette n d ↪ (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} :=
  ⟨fun p ↦ (centredVertex h p.val.val.1, ⟨p.val.val.2.val, p.property⟩), fun p p' hp ↦ by
    have h1 := (centredVertex h).injective (Prod.ext_iff.1 hp).1
    have h2 := congrArg Subtype.val (Prod.ext_iff.1 hp).2
    exact Subtype.ext (Subtype.ext (Prod.ext h1 (Subtype.ext h2)))⟩

/-- **The plaquettes of the cube are plaquettes of the torus.** -/
theorem steps_hypercubicSquares_cube (h : CubeFits n L) (p : CentredPlaquette n d) :
    (hypercubicSquares L d (centredPlaquette h p)).2.steps =
      (hypercubicOpenSquares (2 * n + 1) d p).2.steps.map (Prod.map (centredLink h) id) := by
  obtain ⟨⟨⟨x, ⟨⟨μ, ν⟩, hne⟩⟩, h1, h2⟩, hlt⟩ := p
  simp only [hypercubicSquares, hypercubicPlaquette, hypercubicOpenSquares,
    hypercubicOpenPlaquette, Lattice.Path.steps_forward,
    Lattice.Path.steps_backward, Lattice.Path.steps_cast, Lattice.Path.steps_nil, List.map_cons,
    List.map_nil, Prod.map, id_eq, centredLink_apply, centredPlaquette, centredVertex_step]
  rfl

/-- A square with its corners in the cube is one of the cube. -/
theorem exists_centredPlaquette (h : CubeFits n L)
    {p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}} (hv : cubeNorm p.1 + 1 ≤ n) :
    ∃ q, centredPlaquette h q = p := by
  obtain ⟨v, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  dsimp only at hv
  have h1 := natAbs_le_cubeNorm v μ
  have h2 := natAbs_le_cubeNorm v ν
  obtain ⟨x, rfl⟩ := exists_centredVertex h (Nat.le_of_succ_le hv)
  rw [valMinAbs_centredVertex] at h1 h2
  exact ⟨⟨⟨(x, ⟨(μ, ν), hlt.ne⟩), by dsimp only; omega, by dsimp only; omega⟩, hlt⟩, rfl⟩

/-! ### The torus in `ℤ^d` -/

variable (d L) in
/-- **The vertices of the torus in `ℤ^d`**, with the coordinates next to zero. -/
def cubeLift : (Fin d → ZMod L) ↪ (Fin d → ZMod 0) :=
  ⟨fun v i ↦ (v i).valMinAbs, fun _ _ h ↦ funext fun i ↦
    ZMod.injective_valMinAbs (congrFun h i)⟩

theorem cubeLift_apply (v : Fin d → ZMod L) (i : Fin d) : cubeLift d L v i = (v i).valMinAbs := rfl

theorem cubeNorm_cubeLift (v : Fin d → ZMod L) : cubeNorm (cubeLift d L v) = cubeNorm v := rfl

variable (d L) in
/-- The links of the torus in `ℤ^d`, starting at the representatives of the vertices. -/
def cubeLiftLink : (Fin d → ZMod L) × Fin d ↪ (Fin d → ZMod 0) × Fin d :=
  (cubeLift d L).prodMap (Function.Embedding.refl _)

theorem cubeLift_centredVertex (h : CubeFits n L) (x : Fin d → Fin (2 * n + 1)) :
    cubeLift d L (centredVertex h x) = centredVertex cubeFits_zero x := funext fun i ↦ by
  rw [cubeLift_apply, valMinAbs_centredVertex, centredVertex_apply]
  exact Int.cast_id.symm

theorem cubeLiftLink_centredLink (h : CubeFits n L) (e : HypercubicOpenLink (2 * n + 1) d) :
    cubeLiftLink d L (centredLink h e) = centredLink cubeFits_zero e :=
  Prod.ext (cubeLift_centredVertex h _) rfl

/-! ### The two sublattices -/

/-- **The staggering**: the vertices whose parity is `c`, one of the two sublattices of a torus of
even period or of `ℤ^d`. -/
def staggering (hL : 2 ∣ L) (c : ZMod 2) (v : Fin d → ZMod L) : Bool :=
  decide (hypercubicParity hL v = c)

/-- A link joins the two sublattices. -/
theorem staggering_dst (hL : 2 ∣ L) (c : ZMod 2) (e : (Fin d → ZMod L) × Fin d) :
    staggering hL c ((hypercubicTorus L d).dst e) =
      !staggering hL c ((hypercubicTorus L d).src e) := by
  change decide (hypercubicParity hL ((hypercubicTorus L d).dst e) = c) =
    !decide (hypercubicParity hL ((hypercubicTorus L d).src e) = c)
  rw [hypercubicParity_dst]
  generalize hypercubicParity hL ((hypercubicTorus L d).src e) = a
  revert a c
  decide

/-- The staggering of the torus is that of the representatives in `ℤ^d`. -/
theorem staggering_cubeLift (hL : 2 ∣ L) (c : ZMod 2) (v : Fin d → ZMod L) :
    staggering (dvd_zero 2) c (cubeLift d L v) = staggering hL c v := by
  have h1 : hypercubicParity (dvd_zero 2) (cubeLift d L v) = hypercubicParity hL v := by
    refine sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [← ZMod.coe_valMinAbs (v i), map_intCast]
    exact map_intCast (ZMod.castHom (dvd_zero 2) (ZMod 2)) ((v i).valMinAbs)
  simp only [staggering, h1]

theorem staggering_centredVertex (hL : 2 ∣ L) (c : ZMod 2) (h : CubeFits n L)
    (x : Fin d → Fin (2 * n + 1)) : staggering hL c (centredVertex h x) =
      staggering (dvd_zero 2) c (centredVertex cubeFits_zero x) := by
  rw [← staggering_cubeLift hL c, cubeLift_centredVertex]

/-! ### Distances -/

/-- **The terms at a distance.** Every support has a base point such that the vertices of its sites
have norms that differ from that of the base point by at most one. A term whose base point has the
norm `k` is not reached from a region of sites with norm at most `m` in fewer than `(k - m - 2) / 2`
steps through overlapping supports. -/
theorem notMem_ball_of_cubeNorm {V K : Type*} [DecidableEq K] {S : K → Finset V}
    [ManyBody.IsLocallyFinite S] {N : V → ℕ} {base : K → ℕ}
    (h1 : ∀ k, ∀ s ∈ S k, N s ≤ base k + 1) (h2 : ∀ k, ∀ s ∈ S k, base k ≤ N s + 1)
    (h0 : ∀ k, (S k).Nonempty) {Y : Finset V} {m : ℕ} (hY : ∀ y ∈ Y, N y ≤ m) (k : K) :
    k ∉ ManyBody.ball S Y ((base k - m - 2) / 2) := fun hk ↦ by
  obtain ⟨s, hs⟩ := h0 k
  obtain ⟨y, hy, h3⟩ := ManyBody.exists_le_of_mem_ball
    (δ := fun s s' ↦ (N s - N s') + (N s' - N s)) (fun u v w ↦ by omega) (c := 2)
    (fun k s hs s' hs' ↦ by
      have := h1 k s hs
      have := h2 k s hs
      have := h1 k s' hs'
      have := h2 k s' hs'
      omega) hk hs
  have h4 := hY y hy
  have h5 := h2 k s hs
  have h6 : 0 < (base k - m - 2) / 2 := by
    obtain ⟨r, hr, -⟩ := ManyBody.mem_ball.1 hk
    omega
  omega

/-! ### A numbering by growing cubes -/

/-- **A numbering of a countable set by growing sets**: if a function has finite fibres, the
elements can be numbered so that those with a smaller value have a smaller number. -/
theorem exists_rank_of_finite_fibres {X : Type*} [Countable X] (f : X → ℕ)
    (hf : ∀ k, {x | f x ≤ k}.Finite) : ∃ r : X ↪ ℕ, ∀ x y, f x < f y → r x < r y := by
  obtain ⟨c, hc⟩ := exists_injective_nat X
  let R : X → X → Prop := fun x y ↦ f x < f y ∨ f x = f y ∧ c x < c y
  have hfin : ∀ y, {x | R x y}.Finite := fun y ↦ (hf (f y)).subset fun x hx ↦ by
    rcases hx with h | h
    exacts [h.le, h.1.le]
  have hmono : ∀ x y, R x y → (hfin x).toFinset.card < (hfin y).toFinset.card := fun x y hxy ↦ by
    refine card_lt_card ((ssubset_iff_of_subset fun z hz ↦ ?_).2 ⟨x, ?_, ?_⟩)
    · rw [Set.Finite.mem_toFinset] at hz ⊢
      change R z x at hz
      change R z y
      simp only [R] at hz hxy ⊢
      omega
    · exact (hfin y).mem_toFinset.2 hxy
    · rw [Set.Finite.mem_toFinset]
      change ¬R x x
      simp only [R]
      omega
  refine ⟨⟨fun x ↦ (hfin x).toFinset.card, fun x y hxy ↦ ?_⟩, fun x y h ↦ hmono x y (.inl h)⟩
  by_contra hne
  have h1 : R x y ∨ R y x := by
    have := hc.ne hne
    simp only [R]
    omega
  rcases h1 with h | h
  · exact (hmono x y h).ne hxy
  · exact (hmono y x h).ne hxy.symm

/-- The cubes of `ℤ^d` are finite. -/
theorem finite_cubeNorm_le (k : ℕ) : {v : Fin d → ZMod 0 | cubeNorm v ≤ k}.Finite :=
  (Set.finite_range (centredVertex (cubeFits_zero (n := k)))).subset fun _ hv ↦
    exists_centredVertex cubeFits_zero hv

/-- **A numbering of the vertices of `ℤ^d` by growing cubes.** -/
theorem exists_cubeRank (d : ℕ) :
    ∃ r : (Fin d → ZMod 0) ↪ ℕ, ∀ x y, cubeNorm x < cubeNorm y → r x < r y :=
  have : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
  exists_rank_of_finite_fibres cubeNorm finite_cubeNorm_le

end LGT
