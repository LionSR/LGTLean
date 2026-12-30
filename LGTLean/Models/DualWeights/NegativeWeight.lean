/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.Gluing
import Mathlib.Data.ZMod.Basic

/-!
# A negative weight in the strong coupling expansion of pure Yang–Mills theory

Expand the Boltzmann factor of the Wilson action in the traces of the plaquettes. The partition
function of `SU(N)` lattice gauge theory becomes (arXiv:1811.02817, equation `Yang_exp`)

`Z = ∑_{n, n̄} ∏_p (β/2N)^{n_p + n̄_p} / (n_p! n̄_p!) · W(n, n̄)`,
`W(n, n̄) = ∫ ∏_ℓ dU_ℓ ∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p}`.

The source decomposes `W(n, n̄)` into a sum over an irreducible representation for every link and
states that all terms are nonnegative (equation `final_form` and the sentence after it, TeX lines
189 and 197); arXiv:1911.08389, TeX line 647, states that the representation of pure Yang–Mills
theory "is sign problem free after contracting the tensor network". Both statements imply
`W(n, n̄) ≥ 0`.

This file shows that `W(n, n̄)` can be negative. On every periodic lattice of dimension `d ≥ 4` and
extent `L ≥ 3`, and for every `N ≥ 2`, there are occupation numbers with

`W(n, n̄) = - N^{-33}`  (`weight_occupation`, `exists_weight_two`, `exists_weight_three`),

so the claim fails (`not_weight_nonneg`). For `SU(2)` and `SU(3)` all occupation numbers are `0` or
`1`.

**The occupation numbers.** The 34 plaquettes of `surface` form a projective plane in a box of
`2 × 3 × 3 × 3` sites. They contain the four links of a plaquette `D` that is not one of them, and
the boundary `c` of `D` is a one-sided curve in the projective plane: cut along `c`, the surface is
a disc whose boundary runs twice around `c` in the same direction. Each of the 34 plaquettes is
occupied once, with the orientation of the disc, and `D` is occupied `N - 2` times. Integrating the
links outside `c` glues the 34 plaquettes to the disc and gives `N^{-33} ∫ tr(C²) (tr C)^{N-2} dC`,
where `C` is the holonomy of `c`. The last integral is `-1`.

That nonorientable surfaces occur in the strong coupling expansion for `SU(2)` is well known; the
statement here is that they give negative weights in the cited representation.

The gluing is checked by the kernel on labels for the links of the box (`glues_surface`).
-/

open MeasureTheory Finset

namespace LGT.DualWeights

/-! ### The weights -/

section Lattice

variable {N d L : ℕ}

/-- The sites of the periodic lattice of dimension `d` and extent `L`. -/
abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

/-- The links: the link `(x, μ)` joins `x` to `x + μ`. -/
abbrev Link (d L : ℕ) : Type := Site d L × Fin d

/-- The plaquettes: a site and two directions `μ < ν`. -/
abbrev Plaquette (d L : ℕ) : Type := Site d L × {p : Fin d × Fin d // p.1 < p.2}

/-- The plaquette variable `U_p = U_μ(x) U_ν(x + μ) U_μ(x + ν)† U_ν(x)†`. -/
def plaquetteVariable (U : Link d L → SU N) (p : Plaquette d L) : SU N :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  U (x, μ) * U (x + Pi.single μ 1, ν) * (U (x + Pi.single ν 1, μ))⁻¹ * (U (x, ν))⁻¹

variable [NeZero L]

/-- **The weight `W(n, n̄)`** of arXiv:1811.02817, equation `Yang_exp`: the integral over all links
of `∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p}`. -/
noncomputable def weight (N : ℕ) (n nbar : Plaquette d L → ℕ) : ℂ :=
  ∫ U, ∏ p, tr (plaquetteVariable U p) ^ n p * tr (plaquetteVariable U p)⁻¹ ^ nbar p
    ∂linkMeasure N (Link d L)

end Lattice

/-! ### The surface -/

section Surface

/-- Labels for the sites of the box `{0, 1, 2}⁴`: the digits of the label in base three are the
coordinates. -/
abbrev Label : Type := Fin 81

/-- A coordinate of a labelled site. -/
def digit (v : Label) (i : Fin 4) : ℕ := v.val / 3 ^ i.val % 3

/-- The neighbour of a labelled site in the direction `i`. -/
def shift (v : Label) (i : Fin 4) : Label := Fin.ofNat 81 (v.val + 3 ^ i.val)

theorem digit_shift : ∀ v i, digit v i < 2 →
    ∀ j, digit (shift v i) j = digit v j + if j = i then 1 else 0 := by
  decide +kernel

theorem digit_injective : ∀ v w : Label, (∀ i, digit v i = digit w i) → v = w := by
  decide +kernel

/-- A labelled plaquette with an orientation: a site, two directions `μ < ν`, and a sign. -/
abbrev Face : Type := Label × {p : Fin 4 × Fin 4 // p.1 < p.2} × Bool

/-- The boundary of a face, as a word in the links. -/
def boundary (f : Face) : List ((Label × Fin 4) × Bool) :=
  let v := f.1
  let μ := f.2.1.1.1
  let ν := f.2.1.1.2
  if f.2.2 then
    [((v, μ), true), ((shift v μ, ν), true), ((shift v ν, μ), false), ((v, ν), false)]
  else
    [((v, ν), true), ((shift v ν, μ), true), ((shift v μ, ν), false), ((v, μ), false)]

/-- The first plaquette of the surface. -/
def firstFace : Face := (27, ⟨(0, 1), by decide⟩, true)

/-- The other 33 plaquettes of the surface, each with the link along which it is glued to the
preceding ones. The site `v` has the coordinates `digit v i`. -/
def gluing : List (Face × ((Label × Fin 4) × Bool)) :=
  [((0, ⟨(1, 3), by decide⟩, false), ((27, 1), false)),
    ((3, ⟨(1, 3), by decide⟩, false), ((3, 3), false)),
    ((30, ⟨(0, 1), by decide⟩, true), ((30, 1), true)),
    ((28, ⟨(1, 3), by decide⟩, false), ((28, 1), true)),
    ((27, ⟨(0, 2), by decide⟩, false), ((27, 0), true)),
    ((0, ⟨(2, 3), by decide⟩, true), ((27, 2), true)),
    ((0, ⟨(1, 2), by decide⟩, true), ((0, 2), true)),
    ((3, ⟨(1, 2), by decide⟩, true), ((3, 2), true)),
    ((28, ⟨(2, 3), by decide⟩, true), ((28, 3), true)),
    ((55, ⟨(1, 2), by decide⟩, false), ((55, 1), true)),
    ((6, ⟨(2, 3), by decide⟩, false), ((6, 2), true)),
    ((12, ⟨(1, 3), by decide⟩, true), ((12, 1), false)),
    ((33, ⟨(0, 2), by decide⟩, true), ((33, 2), true)),
    ((31, ⟨(2, 3), by decide⟩, false), ((31, 3), false)),
    ((31, ⟨(1, 2), by decide⟩, false), ((34, 2), true)),
    ((37, ⟨(2, 3), by decide⟩, true), ((37, 3), true)),
    ((36, ⟨(0, 2), by decide⟩, false), ((37, 2), true)),
    ((64, ⟨(1, 2), by decide⟩, false), ((64, 1), true)),
    ((9, ⟨(2, 3), by decide⟩, true), ((36, 2), true)),
    ((9, ⟨(1, 2), by decide⟩, true), ((9, 2), true)),
    ((46, ⟨(1, 3), by decide⟩, true), ((73, 1), true)),
    ((18, ⟨(1, 3), by decide⟩, true), ((18, 3), true)),
    ((45, ⟨(0, 1), by decide⟩, false), ((46, 1), true)),
    ((12, ⟨(2, 3), by decide⟩, false), ((21, 3), true)),
    ((39, ⟨(0, 2), by decide⟩, true), ((48, 0), true)),
    ((67, ⟨(1, 2), by decide⟩, false), ((67, 2), false)),
    ((49, ⟨(1, 3), by decide⟩, true), ((76, 1), true)),
    ((40, ⟨(1, 2), by decide⟩, true), ((49, 1), true)),
    ((43, ⟨(2, 3), by decide⟩, false), ((70, 2), false)),
    ((39, ⟨(0, 3), by decide⟩, true), ((40, 3), false)),
    ((66, ⟨(0, 1), by decide⟩, true), ((66, 0), false)),
    ((42, ⟨(0, 3), by decide⟩, false), ((69, 0), false)),
    ((39, ⟨(1, 3), by decide⟩, false), ((39, 3), false))]

/-- The 34 plaquettes of the surface with their orientations. -/
def surface : List Face := firstFace :: gluing.map Prod.fst

/-- The plaquette `D` bounded by the one-sided curve. -/
def disc : Face := (39, ⟨(0, 1), by decide⟩, true)

theorem length_surface : surface.length = 34 := by decide +kernel

theorem nodup_surface : (surface.map fun f ↦ (f.1, f.2.1)).Nodup := by decide +kernel

theorem disc_notMem_surface : (disc.1, disc.2.1) ∉ surface.map fun f ↦ (f.1, f.2.1) := by
  decide +kernel

/-- The plaquettes lie in the box. -/
theorem surface_mem_box :
    ∀ f ∈ disc :: surface, digit f.1 f.2.1.1.1 < 2 ∧ digit f.1 f.2.1.1.2 < 2 := by
  decide +kernel

/-- **The surface, cut along the boundary of `D`, is a disc that is bounded by twice this curve.**
-/
theorem glues_surface : glues (boundary disc) (boundary firstFace)
    (gluing.map fun p ↦ (boundary p.1, p.2)) = true := by
  decide +kernel

end Surface

/-! ### The surface in the lattice -/

section Embedding

variable {N d L : ℕ}

/-- The site of the lattice with a given label. The coordinates beyond the fourth vanish. -/
def site (d L : ℕ) (v : Label) : Site d L :=
  fun j ↦ if h : j.val < 4 then (digit v ⟨j, h⟩ : ZMod L) else 0

/-- The link of the lattice with a given label. -/
def link (hd : 4 ≤ d) (L : ℕ) (e : Label × Fin 4) : Link d L := (site d L e.1, Fin.castLE hd e.2)

/-- The plaquette of the lattice with a given label. -/
def plaquette (hd : 4 ≤ d) (L : ℕ) (f : Label × {p : Fin 4 × Fin 4 // p.1 < p.2}) :
    Plaquette d L :=
  (site d L f.1, ⟨(Fin.castLE hd f.2.1.1, Fin.castLE hd f.2.1.2), f.2.2⟩)

theorem site_injective (hd : 4 ≤ d) (hL : 3 ≤ L) : (site d L).Injective := by
  intro v w h
  refine digit_injective v w fun i ↦ ?_
  have h1 := congrFun h (Fin.castLE hd i)
  simp only [site, Fin.val_castLE, i.isLt, dite_true, Fin.eta] at h1
  have hlt (u : Label) : digit u i < L := (Nat.mod_lt _ (by norm_num)).trans_le hL
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  rwa [Nat.mod_eq_of_lt (hlt v), Nat.mod_eq_of_lt (hlt w)] at h2

theorem link_injective (hd : 4 ≤ d) (hL : 3 ≤ L) : (link hd L).Injective := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  exact Prod.ext (site_injective hd hL h1) (Fin.castLE_injective hd h2)

theorem plaquette_injective (hd : 4 ≤ d) (hL : 3 ≤ L) : (plaquette hd L).Injective := by
  rintro ⟨v, ⟨⟨i, j⟩, hij⟩⟩ ⟨w, ⟨⟨k, l⟩, hkl⟩⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  have h3 := congrArg Subtype.val h2
  obtain ⟨h4, h5⟩ := Prod.ext_iff.mp h3
  have h6 : i = k := Fin.castLE_injective hd h4
  have h7 : j = l := Fin.castLE_injective hd h5
  have h8 : v = w := site_injective hd hL h1
  subst h6 h7 h8
  rfl

theorem site_shift (hd : 4 ≤ d) (v : Label) (i : Fin 4) (h : digit v i < 2) :
    site d L (shift v i) = site d L v + Pi.single (Fin.castLE hd i) 1 := by
  funext j
  by_cases hj : j.val < 4
  · have hij : (j = Fin.castLE hd i) ↔ ((⟨j, hj⟩ : Fin 4) = i) := by
      simp [Fin.ext_iff]
    simp only [site, hj, dite_true, Pi.add_apply, digit_shift v i h, Pi.single_apply, hij]
    split_ifs <;> simp
  · have hij : j ≠ Fin.castLE hd i := by
      rintro rfl; exact hj i.isLt
    simp [site, hj, hij]

/-- The trace along the boundary of a face is the trace of the plaquette variable or of its
inverse. -/
theorem loop_boundary (hd : 4 ≤ d) (U : Link d L → SU N) (f : Face)
    (h1 : digit f.1 f.2.1.1.1 < 2) (h2 : digit f.1 f.2.1.1.2 < 2) :
    loop (U ∘ link hd L) (boundary f) =
      if f.2.2 then tr (plaquetteVariable U (plaquette hd L (f.1, f.2.1)))
      else tr (plaquetteVariable U (plaquette hd L (f.1, f.2.1)))⁻¹ := by
  obtain ⟨v, ⟨⟨i, j⟩, hij⟩, s⟩ := f
  cases s <;>
  simp [loop, boundary, value, plaquetteVariable, plaquette, link, site_shift hd v i h1,
    site_shift hd v j h2, mul_assoc]

/-- A product of traces along the boundaries of the faces of a list, in terms of the numbers of
times a plaquette occurs in it with each orientation. -/
theorem prod_loop_boundary [NeZero L] (hd : 4 ≤ d) (U : Link d L → SU N) (s : List Face)
    (hs : ∀ f ∈ s, digit f.1 f.2.1.1.1 < 2 ∧ digit f.1 f.2.1.1.2 < 2) :
    (s.map fun f ↦ loop (U ∘ link hd L) (boundary f)).prod =
      ∏ p, tr (plaquetteVariable U p) ^
          (s.map fun f ↦ (plaquette hd L (f.1, f.2.1), f.2.2)).count (p, true) *
        tr (plaquetteVariable U p)⁻¹ ^
          (s.map fun f ↦ (plaquette hd L (f.1, f.2.1), f.2.2)).count (p, false) := by
  let F : Plaquette d L × Bool → ℂ := fun q ↦
    if q.2 then tr (plaquetteVariable U q.1) else tr (plaquetteVariable U q.1)⁻¹
  generalize hl : (s.map fun f ↦ (plaquette hd L (f.1, f.2.1), f.2.2)) = l
  have h1 : (s.map fun f ↦ loop (U ∘ link hd L) (boundary f)) = l.map F := by
    rw [← hl, List.map_map]
    exact List.map_congr_left fun f hf ↦ loop_boundary hd U f (hs f hf).1 (hs f hf).2
  have h2 : (l.map F).prod = ∏ q, F q ^ l.count q := by
    rw [Finset.prod_list_map_count,
      show (instBEqOfDecidableEq : BEq (Plaquette d L × Bool)) = instBEqProd from
        lawful_beq_subsingleton _ _]
    refine Finset.prod_subset (f := fun q ↦ F q ^ l.count q) (subset_univ l.toFinset) ?_
    intro q _ hq
    change F q ^ l.count q = 1
    rw [List.count_eq_zero_of_not_mem (by simpa using hq), pow_zero]
  rw [h1, h2, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, F, ite_true, Bool.false_eq_true, ite_false]

end Embedding

/-! ### The occupation numbers -/

section Result

variable {N d L : ℕ}

/-- The occupation numbers `n`: one on the plaquettes of the surface with positive orientation, and
`N - 2` on `D`. -/
def occupation (N : ℕ) (hd : 4 ≤ d) (L : ℕ) (p : Plaquette d L) : ℕ :=
  (surface.map fun f ↦ (plaquette hd L (f.1, f.2.1), f.2.2)).count (p, true) +
    if p = plaquette hd L (disc.1, disc.2.1) then N - 2 else 0

/-- The occupation numbers `n̄`: one on the plaquettes of the surface with negative orientation. -/
def occupationBar (hd : 4 ≤ d) (L : ℕ) (p : Plaquette d L) : ℕ :=
  (surface.map fun f ↦ (plaquette hd L (f.1, f.2.1), f.2.2)).count (p, false)

variable [NeZero L]

/-- **A negative weight.** On a periodic lattice of dimension at least four and extent at least
three, and for every `N ≥ 2`, the weight of `occupation` and `occupationBar` is `- N^{-33}`. -/
theorem weight_occupation (hN : 2 ≤ N) (hd : 4 ≤ d) (hL : 3 ≤ L) :
    weight N (occupation N hd L) (occupationBar hd L) = -((N : ℂ) ^ 33)⁻¹ := by
  have hb : boundary disc = ((39, 0), true) :: (boundary disc).tail := by decide +kernel
  have hc : (39, 0) ∉ (boundary disc).tail.map Prod.fst := by decide +kernel
  have hbox := surface_mem_box
  have hlen : (gluing.map fun p ↦ (boundary p.1, p.2)).length = 33 := by decide +kernel
  have hg := glues_surface
  have hsign : disc.2.2 = true := rfl
  have hsurf : surface = firstFace :: gluing.map Prod.fst := rfl
  unfold occupation occupationBar
  generalize surface = s, gluing = P, disc = D, firstFace = f₀ at *
  rw [hb] at hg
  have key := integral_glue_eq (E := Link d L) hN (link_injective hd hL) (39, 0) hc _ _ hg
  rw [hlen, inv_pow, ← hb] at key
  rw [← key, weight]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  have hD := loop_boundary hd U D (hbox D List.mem_cons_self).1 (hbox D List.mem_cons_self).2
  have hS := prod_loop_boundary hd U s fun f hf ↦ hbox f (List.mem_cons_of_mem _ hf)
  have hl : (s.map fun f ↦ loop (U ∘ link hd L) (boundary f)).prod =
      loop (U ∘ link hd L) (boundary f₀) *
        ((P.map fun p ↦ (boundary p.1, p.2)).map fun p ↦ loop (U ∘ link hd L) p.1).prod := by
    rw [hsurf, List.map_cons, List.prod_cons, List.map_map, List.map_map]
    rfl
  have hdisc : ∏ p : Plaquette d L, tr (plaquetteVariable U p) ^
      (if p = plaquette hd L (D.1, D.2.1) then N - 2 else 0) =
      tr (plaquetteVariable U (plaquette hd L (D.1, D.2.1))) ^ (N - 2) := by
    rw [prod_eq_single (plaquette hd L (D.1, D.2.1)) (fun p _ hp ↦ by simp [hp])
      (by simp), ite_eq_left rfl]
  dsimp only
  rw [← mul_assoc, ← hl, hS, hD, hsign, ite_eq_left rfl, ← hdisc, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [pow_add]
  ring

omit [NeZero L] in
/-- The occupation numbers are at most `max 1 (N - 2)`; in particular every occupation number of the
example is `0` or `1` for `SU(2)` and `SU(3)`. -/
theorem occupation_le (hd : 4 ≤ d) (hL : 3 ≤ L) (p : Plaquette d L) :
    occupation N hd L p ≤ max 1 (N - 2) ∧ occupationBar hd L p ≤ 1 := by
  have hinj : (fun q : (Label × {p : Fin 4 × Fin 4 // p.1 < p.2}) ↦ plaquette hd L q).Injective :=
    plaquette_injective hd hL
  have hnodup : (surface.map fun f ↦ plaquette hd L (f.1, f.2.1)).Nodup := by
    have := nodup_surface.map hinj
    rwa [List.map_map] at this
  have hnodup' : (surface.map fun f ↦ (plaquette hd L (f.1, f.2.1), f.2.2)).Nodup := by
    refine List.Nodup.of_map Prod.fst ?_
    rw [List.map_map]
    exact hnodup
  refine ⟨?_, List.nodup_iff_count_le_one.mp hnodup' _⟩
  unfold occupation
  split_ifs with hp
  · have h0 : (p, true) ∉ surface.map fun f ↦ (plaquette hd L (f.1, f.2.1), f.2.2) := by
      intro h
      obtain ⟨f, hf, hfp⟩ := List.mem_map.mp h
      have h1 : plaquette hd L (f.1, f.2.1) = plaquette hd L (disc.1, disc.2.1) :=
        (congrArg Prod.fst hfp).trans hp
      refine disc_notMem_surface ?_
      rw [← hinj h1]
      exact List.mem_map_of_mem hf
    rw [List.count_eq_zero_of_not_mem h0, zero_add]
    exact le_max_right _ _
  · exact (List.nodup_iff_count_le_one.mp hnodup' _).trans (le_max_left _ _)

/-- **`SU(2)`**: a weight equal to `-2^{-33}` with occupation numbers `0` and `1`. -/
theorem exists_weight_two (hd : 4 ≤ d) (hL : 3 ≤ L) : ∃ n nbar : Plaquette d L → ℕ,
    (∀ p, n p ≤ 1 ∧ nbar p ≤ 1) ∧ weight 2 n nbar = -((2 : ℂ) ^ 33)⁻¹ :=
  ⟨occupation 2 hd L, occupationBar hd L, occupation_le hd hL,
    by simpa using weight_occupation le_rfl hd hL⟩

/-- **`SU(3)`**: a weight equal to `-3^{-33}` with occupation numbers `0` and `1`. -/
theorem exists_weight_three (hd : 4 ≤ d) (hL : 3 ≤ L) : ∃ n nbar : Plaquette d L → ℕ,
    (∀ p, n p ≤ 1 ∧ nbar p ≤ 1) ∧ weight 3 n nbar = -((3 : ℂ) ^ 33)⁻¹ :=
  ⟨occupation 3 hd L, occupationBar hd L, occupation_le hd hL,
    by simpa using weight_occupation (N := 3) (by norm_num) hd hL⟩

/-- **The weights of the strong coupling expansion are not all nonnegative**, for any `SU(N)` with
`N ≥ 2`, on any periodic lattice of dimension at least four and extent at least three. This
contradicts `W(n, n̄, λ) ≥ 0` in arXiv:1811.02817, equation `final_form`, since `W(n, n̄)` is the
sum of these numbers over `λ`. -/
theorem not_weight_nonneg (hN : 2 ≤ N) (hd : 4 ≤ d) (hL : 3 ≤ L) :
    ¬ ∀ n nbar : Plaquette d L → ℕ, 0 ≤ (weight N n nbar).re := by
  intro h
  have h1 := h (occupation N hd L) (occupationBar hd L)
  rw [weight_occupation hN hd hL] at h1
  have h2 : (-((N : ℂ) ^ 33)⁻¹).re = -((N : ℝ) ^ 33)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
      Complex.ofReal_re]
  rw [h2] at h1
  have h3 : 0 < ((N : ℝ) ^ 33)⁻¹ := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  linarith

end Result

end LGT.DualWeights
