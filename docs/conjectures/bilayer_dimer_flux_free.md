# Strong fragmentation of the bilayer dimer model without flux: argument for checking

**Status: proved in Lean for every even circumference `2r ≥ 4`**, in the form of sections 7 to 11 and without explicit constants. This includes the
circumference 6 of the figure in arXiv:2011.10055.

| Statement (`N_X` the number of states of length `X`; constants depend on `r`) | Theorem in `LGTLean/Models/BilayerDimer/` |
|---|---|
| There are `C` and `ρ < 1` such that every fragment has at most `C ρ^X N_X` states, for every `X` | `exists_card_fragment_le` |
| The sector `W = 0`, `𝒬 = 0` has at least `N_X / (A (X + 1)³)` states | `exists_card_state_le_sector` |
| **Every fragment has at most `C ρ^X` times the number of states of this sector** | `exists_card_fragment_le_sector` |
| **Every fragment has at most `C ρ^X` times the number of states with `W = 0`**, the comparison of the source | `exists_card_fragment_le_flux_zero` |
| **Finite flux: every fragment with `\|W\| ≤ (1 - η) X` has at most `C ρ^X` times the number of states with the same `W`** | `exists_card_fragment_le_flux` |
| **Finite flux: for `ε X ≤ \|W\| ≤ (1 - η) X` every set of states with flux `W` and given values of all `Q_φ` has at most `C ρ^X` times the number of states with flux `W`** | `exists_card_labels_le` |
| At `W = 0` the sets with given `Q_φ` are not exponentially small, and one of them contains exponentially many fragments | `exists_large_label_set`, `exists_many_fragments` |
| The sector is a union of fragments; `𝒬 = Σ_φ φ Q_φ` | `fragment_subset_sector`, `totalCharge_eq_sum` |
| `𝒬` is the sum of the corner charges, `eq:S3.5` of the source, on the cylinder | `cornerSum_eq`, `mem_sector_iff` |

Not in Lean: the explicit constants of sections 3 to 5, and the sectors with `W ≠ 0` and a given `𝒬`.

**The geometry is that of the source** (`main.tex`): a cylinder with open ends in `x` and a finite circumference `L_y` (line 490; the figure has
`L_x = 100`, `L_y = 6`, line 497), the flips in all elementary plaquettes of the bilayer lattice, between the layers too (`eq:2`, `eq:14`, `eq:15`),
and the parts of the states with a fixed flux `W_y` (line 490). "Strongly fragmented" is used for a largest sector that is exponentially suppressed
(line 506).

**Independent checks.** One session compared the definitions in Lean (states, flips, `W`, `𝒬`, fragments, the sector) with the source at commit 010031d1, when they
were restricted to circumference 4 in part, and found that they agree; it also read sections 7 and 8. Before that, another session checked sections 0 to 5 (circumference 4) by hand and with its own programs and found them correct. It
did not read sections 6 to 9. Sections 7 to 11 are covered by Lean.

Sections 1 to 6 are the first form of the argument, with explicit constants. The model and the literature are in `dynamics_candidates.md`, section on
arXiv:2011.10055.

## Statement

**Claim.** Open cylinder of circumference 4 and length `X ≥ 22`, two layers. Let `N_X(0)` be the number of states with
flux `W = 0`. Every fragment `F` (class of states connected by flips) with `W = 0` satisfies

> `|F| / N_X(0) ≤ 660 (X + 1) e^{-n p / 8}`, with `n = ⌊X / 22⌋` and `p = 1/3727628949871526691279343 > 0`.

So the part of the largest fragment is exponentially small in `X`. The rate obtained is far from the real one. For
circumference 6 the same holds with other constants (last section). arXiv:2011.10055, lines 497 and 503, concludes
from the subcharges `Q_φ` that the model is only weakly fragmented at `W = 0`.

`python3 scripts/numerics/bilayer_dimer_constants.py` does all finite checks marked **[C]**, in exact arithmetic.

## 0. Setting

Sites `(x, y, z)`, `0 ≤ x < X`, `y ∈ ℤ/4`, `z ∈ {0, 1}`. A state has one dimer at every site. `b_z(x, y)` is the number of
dimers in the layer `z` on the link from `(x, y)` to `(x, y + 1)`, `h(x, y)` the one between the layers. With
`sgn(x, y) = (-1)^{x+y}`:

- `φ(x, y) = Σ_{x' < x} sgn(x', y) (b_0(x', y) - b_1(x', y))`, the chirality; `W = φ(X, y)` for any `y`
  (`flux_add_one` in Lean).
- A dimer between the layers at `(x, y)` is the letter `a_φ^{ε}` with `φ = φ(x, y)`, `ε = sgn(x, y)`.
- The *word* `w(s)` is the product of all letters in the order of `x`, in the group
  `Γ = ⟨ a_φ, φ ∈ ℤ | a_φ a_ψ = a_ψ a_φ for |φ - ψ| ≤ 1 ⟩`.

**Fact 0** (Lean: `Flip.word_eq`, `Connected.word_eq`, `IsState.abs_chirality_sub_lt`). The order in one column does not
matter, and `w` is constant on every fragment. For the order: from one site of a column to the next, `φ` changes by at most 1, and
it does not change on the step to a site with a dimer between the layers, since no dimer arrives there from the left. So the
letters of two sites at distance 2 differ by at most 1 in `φ`.

The flips are those of two parallel dimers in the plaquettes of the lattice. For circumference 4 the four sites around the cylinder
in one layer and one column form a closed walk of length 4 too. This is not a plaquette: a move there would change `W`.

A *mask* is a set of the 8 sites of a column. For a state let `M_x` be the set of sites `(y, z)` with a dimer from `x` to
`x + 1`, `M_{-1} = M_{X-1} = ∅`. Let `T(m, m')` be the number of ways to fill one column with the mask `m` coming from the
left and `m'` going to the right. `T` is symmetric, since the condition at a site is that the numbers of dimers add up to
1. The number of states is `N_X = (T^X)(∅, ∅)`. Let `R` be the set of masks reachable from `∅`.

**[C]** `|R| = 70`. Every `m ∈ R` has `T²(m, ∅) ≥ 1`. For all `m, m' ∈ R`, `T²(m, m') ≤ T²(m, ∅)`. The sum of all
entries of `T` on `R` is 659. Also `T(∅, ∅) ≥ 1`.

## 1. The pieces

A stretch of columns is *closed* if the masks at its two ends are empty. Then `φ` does not depend on `y` at its
two ends, since `φ(x, y) - φ(x, y + 1) = ± (`dimers arriving at `(x, y + 1)` from the left in layer 0, minus layer 1`)`
(`chirality_sub` in Lean).

*The base piece `P`*, 3 columns, dimers as sets of `y`:

| column | to the right, layer 0 | to the right, layer 1 | `b_0` | `b_1` | `h` |
|---|---|---|---|---|---|
| 0 | 0, 1 | 1, 2 | 2 | 3 | – |
| 1 | 2 | 0 | – | – | 3 |
| 2 | – | – | 3 | 2 | 1 |

`P'` is `P` with the layers exchanged and rotated by `y ↦ y - 1`. Both are closed and have flux 0. If the piece begins at a
column with chirality `φ`, its letters are, in this order **[C]**:

| | begins at even `x` | begins at odd `x` |
|---|---|---|
| `P` | `a_{φ+1} a_φ^{-1} = x` | `a_{φ-1}^{-1} a_φ = y^{-1}` |
| `P'` | `a_{φ+1}^{-1} a_φ = x^{-1}` | `a_{φ-1} a_φ^{-1} = y` |

where `x = x_φ := a_{φ+1} a_φ^{-1}`, `y = y_φ := a_{φ-1} a_φ^{-1}`; the two letters of a piece commute.

*The eight window states.* For `b = (b_1, b_2, b_3) ∈ {±1}³` let `S_b` be the six pieces, 18 columns, beginning at an
even `x`, with the word

> `e_b = α_b β_b`, `α_b = x^{b_1} y^{b_2} x^{b_3}`, `β_b = y^{b_1} x^{b_2} y^{b_3}`.

**Exchange.** Let a state coincide with some `S_b` on the columns `[x_0, x_0 + 18)`, `x_0` even. Replace `S_b` by `S_{b'}`. The
result is a state: the condition of one dimer at every site involves, for sites outside, only dimers outside and the masks at the
ends of the window, which are empty before and after; for sites inside it holds since `S_{b'}` is closed. All
dimers outside are unchanged. Since both pieces have flux 0 at every `y`, the chiralities at all `x ≥ x_0 + 18` are unchanged, and
so are `W` and all letters outside. The chirality `φ` at `x_0` depends only on the columns before `x_0`. So only the
factor `e_b` in the word changes, to `e_{b'}` with the same `φ`.

## 2. One factor `1/√2` for every window

**Lemma 1.** Let `Γ` act on finitely supported `f : Γ → ℝ` by `(g f)(w) = f(g^{-1} w)`, `‖f‖² = Σ f(w)²`. For every `φ` and the
eight elements `e_b` built from `x_φ`, `y_φ`: `‖ (1/8) Σ_b e_b f ‖ ≤ (1/√2) ‖f‖`.

*Proof.* Let `F` be the free group on `x, y`. There is a homomorphism `π : Γ → F` with `a_{φ+1} ↦ x`, `a_{φ-1} ↦ y` and all other
letters `↦ 1`: of all pairs of generators only these two have images that do not commute, and there is no relation between them, since
`(φ+1) - (φ-1) = 2 > 1`. Then `π(x_φ) = x`, `π(y_φ) = y`. Let

- `B_b ⊂ F` be the reduced words that begin with `β_b^{-1}`, and `A_b ⊂ F` those that begin with `α_b`.

The eight `α_b` are different reduced words of length 3, and so are the `β_b^{-1}`. So the `A_b` are pairwise disjoint, and the
`B_b` are pairwise disjoint. If `g ∉ B_b`, then in `β_b g` at most two letters of `β_b` cancel, the first letter `y^{b_1}`
of `β_b` stays, and `α_b β_b g` begins with `α_b`, whose last letter is a power of `x`. So `e_b (F ∖ B_b) ⊂ A_b`.

Write `f_b = f · 1[π(·) ∈ B_b]` and `f = f_b + f_b'`. The functions `e_b f_b'` have supports in the disjoint sets
`π^{-1}(A_b)`, so `‖Σ_b e_b f_b'‖² = Σ_b ‖f_b'‖² ≤ 8 ‖f‖²`. For the others, `‖Σ_b e_b f_b‖ ≤ Σ_b ‖f_b‖ ≤ √8 (Σ_b ‖f_b‖²)^{1/2} ≤ √8 ‖f‖`,
since the `f_b` have disjoint supports. Together `‖Σ_b e_b f‖ ≤ 2 √8 ‖f‖`, and `2 √8 / 8 = 1/√2`. ∎

**Lemma 2.** Let `u_0, …, u_k ∈ Γ` and `φ_1, …, φ_k ∈ ℤ`, and let `b^{(1)}, …, b^{(k)}` be independent and uniform in
`{±1}³`. For every `g ∈ Γ`, the probability of `u_0 e^{(1)} u_1 e^{(2)} ⋯ e^{(k)} u_k = g` is at most `2^{-k/2}`, where
`e^{(i)}` is `e_{b^{(i)}}` built from `x_{φ_i}`, `y_{φ_i}`.

*Proof.* The distribution of the product is `μ = u_0 E_1 u_1 E_2 ⋯ E_k δ_{u_k}` with `E_i` the averages of Lemma 1. The `u_i` keep the
norm, so `‖μ‖ ≤ 2^{-k/2}`, and `μ(g) ≤ ‖μ‖`. ∎

*In Lean:* `PingPong.energy_le` (Lemma 1 for any `n` elements with such sets, with `2 √n`), `productCount_sq_le`,
`pingPong_eightWord` in `LGTLean/Net/PingPongCount.lean`, and `windowCount_sq_le` in
`LGTLean/Models/BilayerDimer/WordCount.lean`: at most `32^{k/2}` of the `8^k` choices give the same element. There the group is
`ℤ → F`, one copy of the free group for every `φ`, instead of `Γ`; the letters satisfy the same relations (`commute_allLetters`), so
Fact 0 applies.

(An earlier version of this step used the average of `x^{±1} y^{±1}` over the four signs, of norm `√(27/32)`, from the free
multiplicative convolution of two arcsine laws. It is not needed.)

## 3. Many windows

Let `n = ⌊X/22⌋` and divide the first `22 n` columns into blocks of length 22. The window of a block consists of its columns 2 to 19;
it begins at an even `x`. The window is *marked* if the state there is one of the eight `S_b`. Let `k(s)` be the
number of marked windows.

**Lemma 3.** Among all `N_X` states, the part with `k(s) ≤ n p / 2` is at most `e^{-n p / 8}`.

*Proof.* Fix the masks at the ends of all blocks and the columns after the last block. The possible fillings of the blocks are then
independent, and all combinations are states. For a block with the masks `m, m' ∈ R` at its ends there are `T^{22}(m, m')` fillings,
and `T²(m, ∅) · 8 · T²(∅, m')` of them are marked. The minimum of the quotient over all `m, m' ∈ R` with a filling is
**[C]** `p = 1/3727628949871526691279343`. So under the uniform distribution of the fillings, the windows are marked
independently with probabilities at least `p`, and the Chernoff bound `P(Bin(n, p) ≤ n p / 2) ≤ e^{-n p / 8}` applies. This holds for
all fixed data, hence for all states. ∎

(The masks at the ends of the blocks are in `R`, because every mask of a state is reached from `∅` at the left end.)

## 4. The condition `W = 0`

**Lemma 4.** `N_X(0) ≥ N_X / (659 (X + 1))` for `X ≥ 4`.

*Proof.* Let `X = 2L`, or `X = 2L + 1`, `L ≥ 2`.

- *Lower bound.* Two states of length `L`, one after the other, give a state of length `2L`, but the signs `sgn` in the second
  half have the factor `(-1)^L`. Let `N_L(W)` be the number of states of length `L` with flux `W`. The exchange of the layers gives
  `N_L(W) = N_L(-W)`, so the factor does not matter, and `N_{2L}(0) ≥ Σ_W N_L(W) N_L(-W) = Σ_W N_L(W)²`. A column adds `-1`, `0` or `1` to
  `φ(·, y)`, so there are at most `2L + 1` values of `W`, and by Cauchy–Schwarz `N_{2L}(0) ≥ N_L² / (2L + 1)`. A further column with
  four dimers between the layers gives `N_{2L+1}(0) ≥ N_{2L}(0)`.
- *Upper bound.* For `m ∈ R`, `T^L(∅, m) = Σ_{m_1} T^{L-2}(∅, m_1) T²(m_1, m) ≤ Σ_{m_1} T^{L-2}(∅, m_1) T²(m_1, ∅) = N_L`. So
  `N_{2L} = Σ_{m ∈ R} T^L(∅, m) T^L(m, ∅) ≤ 70 N_L²` and `N_{2L+1} = Σ_{m, m'} T^L(∅, m) T(m, m') T^L(m', ∅) ≤ 659 N_L²`. ∎

## 5. Conclusion

Let `F` be a fragment with `W = 0`, and `g` the value of the word on it. Then `F` is contained in
`{W = 0, w = g, k > np/2} ∪ {k ≤ np/2}`.

- *First set.* Call two states with `W = 0` equivalent if they have the same marked windows and coincide outside of them.
  By the exchange in section 1 a class with `k` marked windows has exactly `8^k` elements: the windows are disjoint, a window stays marked,
  no other window becomes marked or unmarked, and `W` does not change. In a class the word is
  `u_0 e^{(1)} u_1 ⋯ e^{(k)} u_k` with `u_i` and `φ_i` fixed. By Lemma 2 at most the part `2^{-k/2}` of the class
  has `w = g`. So the first set has at most `2^{-np/4} N_X(0)` states.
- *Second set.* By Lemmas 3 and 4 it has at most `e^{-np/8} N_X ≤ 659 (X + 1) e^{-np/8} N_X(0)` states.

Since `2^{-1/4} < e^{-1/8}`, the sum is at most `660 (X + 1) e^{-np/8} N_X(0)`. ∎

The same proof works at any fixed value of `W`, as long as `N_X(W)` is not exponentially small compared to `N_X`.

## 6. Circumference 6

What changes:

- `a_φ` and `a_ψ` commute for `|φ - ψ| ≤ 2` (Fact 0 with `m = 3`). In Lemma 1 use `x = a_{φ+1} a_φ^{-1}` and
  `y = a_{φ+4} a_{φ+3}^{-1}`, and `π` with `a_{φ+1} ↦ x`, `a_{φ+4} ↦ y`, all others `↦ 1`. This is allowed since `4 - 1 = 3 > 2`.
- The pieces **[C]**: for `x^{±1}` a closed piece of 3 columns with flux 0, beginning at an even `x`; for `y^{±1}` one of 9 columns,
  beginning at an odd `x`: three columns with only dimers around the cylinder, each with flux `+1`, a piece of 3 columns, and
  three columns with flux `-1` each. They are printed by the script, which checks that they are states, closed, of flux 0,
  and have these letters in this order. The windows have 36 columns, the blocks 40.
- **[C]** `|R| = 924`, and every `m ∈ R` has `T²(m, ∅) ≥ 1`.
- The constants `p > 0` and the one in Lemma 4 exist by the same argument, but were not computed. In Lemma 4 use
  `T²(m_1, m) ≤ κ T²(m_1, ∅)` with a finite `κ`.

Other circumferences were not checked. Circumference and length going to infinity together is not covered: `p` depends on the
circumference.

## 7. The sector with the global charge zero

The source has a second global conserved quantity, `𝒬` (`eq:S3.5`), with `𝒬 = Σ_φ φ Q_φ` (line 366). Fragmentation is defined relative
to the sectors of all global symmetries, so the comparison should be with the states with `W = 0` and a given `𝒬`.

**Lemma 5.** `N_X(W = 0, 𝒬 = 0) ≥ N_X / poly(X)`.

*Proof.* A closed stretch of columns has as many sites of one sublattice as of the other in one layer, and every dimer in the layer
covers one of each. So the charges of its dimers between the layers add up to 0. If a closed state `s'` follows a closed
state `s`, all chiralities of `s'` increase by `W(s)`, which changes `𝒬` by `W(s) · 0`. So `W` and `𝒬` are additive (for `s'` counted with the
signs of its position). Let the length `L` of `s` be even. The exchange of the layers changes the sign of `W` and of `𝒬`. So
`N_{2L}(0, 0) ≥ Σ_{W, 𝒬} N_L(W, 𝒬)² ≥ N_L² / K_L`, where `K_L` is the number of values of `(W, 𝒬)`. There are at most 4 charges in a
column, and `|φ| ≤ L`, so `K_L ≤ (2L + 1)(8L² + 1)`. Up to three columns with only dimers between the layers give the other lengths.
The upper bound for `N_X` is as in Lemma 4. ∎

So in the sector `W = 0`, `𝒬 = 0` every fragment has an exponentially small part, too: the bound for `|F| / N_X` below is divided by
the part of the sector.

## 8. A shorter proof of the main bound

This form needs no marked windows and no minimum over 70 × 70 pairs, and is the one in Lean. It bounds `|F| / N_X` for every
fragment, whatever its flux; sections 4 and 7 then give the part of a sector.

Let `H = Γ ⋊ ℤ` with a generator `t`, `t a_φ t^{-1} = a_{φ+1}`. A column with the mask `m` on its left has the element
`h = (Π_y a_{r(y)}^{ε}) t^{d}`, where `r(y) = φ(x, y) - φ(x, 0)` depends only on `m` and the parity of `x`, and `d` is the change of
`φ(·, 0)`. The product of the elements of all columns is `w(s) t^{W}`, which is constant on fragments.

For a mask `m`, let `P_k(m, ·)` be the function on `H` that counts the fillings of the last `k` columns with `m` on the left by their
product, and `N_k(m) = Σ_h P_k(m, h)`. Suppose `‖P_k(m)‖ ≤ c N_k(m)` in `ℓ²(H)` for all `m`.

- `P_{j+k}(m)` is the sum over the fillings `q` of `j` columns of the translates of `P_k(m_q)`, with `m_q` the mask at the end of `q`. So
  `‖P_{j+k}(m)‖ ≤ c N_{j+k}(m)`.
- For `m = ∅`, `j = 18` and an even start, eight of the `q` are the `S_b`. They have flux 0, so their elements `e_b` lie in `Γ` and carry the same power `t^0`. Lemma 1 holds for
  such elements acting on `ℓ²(Γ ⋊ ℤ)`, which is a sum of copies of `ℓ²(Γ)`, one for each power of `t`. So they contribute at most `√32 c N_k(∅)` instead of `8 c N_k(∅)`. So
  `‖P_{18+k}(∅)‖ ≤ c (N_{18+k}(∅) - 2 N_k(∅))`.
- Every `m` that occurs has a filling of two columns that leads to `∅`. So `‖P_{20+k}(m)‖ ≤ c (N_{20+k}(m) - 2 N_k(∅))`.
- `N_{20+k}(m) ≤ D N_k(∅)` with a constant `D`, for `k ≥ 2`.

So `‖P_{20+k}(m)‖ ≤ c (1 - 2/D) N_{20+k}(m)`, and by induction `|F| ≤ ‖P_X(∅)‖ ≤ (1 - 2/D)^{⌊(X-2)/20⌋} N_X`. ∎

## 9. Every even circumference

Let the circumference be `2r ≥ 4`. The letters `a_φ`, `a_ψ` commute for `|φ - ψ| < r`. Section 8 needs only the following.

- *Closing.* Let `m` be a mask that occurs in a state, so that some columns lead from `∅` to `m`. The condition on a column is symmetric under a reflection
  in `x`, so the reflected columns lead from `m` to `∅`. There are finitely many masks, and columns with only dimers between the layers can be added. So one even
  number of columns suffices for all masks. No list of the masks is needed.
- *The piece.* Three columns, with `y = 0, …, 2r - 1`:

| column | to the right, layer 0 | to the right, layer 1 | `b_0` | `b_1` | `h` |
|---|---|---|---|---|---|
| 0 | `0, …, 2r-3` | `1, …, 2r-2` | `2r-2` | `2r-1` | – |
| 1 | `2r-2` | `0` | – | – | `2r-1` |
| 2 | – | – | odd `y ≠ 2r-3` | odd `y < 2r-3`, and `2r-2` | `2r-3` |

  It is closed, has flux 0, and at an even position the word `a_1 a_0^{-1}`. A fourth column with only dimers between the layers makes the length even.
- *The second piece.* `r` winding loops before it and `r` in the other direction after it give `a_{r+1} a_r^{-1}`.
- *The words.* Put all letters except `a_1` and `a_{r+1}` equal to 1; these two do not commute, and `x = a_1 a_0^{-1}`, `y = a_{r+1} a_r^{-1}` become free
  generators. The eight words `w w`, `w` a word of three letters `x` or `y`, satisfy Lemma 1 with the same proof, since no two neighbouring letters are inverse. So
  the pieces with inverse words are not needed.

## 10. Finite flux density

**Theorem** (Lean: `exists_card_fragment_le_flux`, `FiniteFlux.lean`). Let `r ≥ 2` and `0 < η ≤ 1`. There are `C` and `ρ < 1` such that for all `X` and every fragment `F` with a flux
`|W| ≤ (1 - η) X`, `|F| ≤ C ρ^X N_X(W)`.

For `W/X = 0.4` and circumference 6 this is the conclusion of the source at finite flux density (lines 497–506). What it is not is stated at the end of this section.

**Why section 9 is not enough.** It gives `|F| ≤ C ρ^X N_X` with a `ρ` very close to 1. At finite density `N_X(W) / N_X` is exponentially small itself, for circumference 6 and
`W/X = 0.4` about `e^{-0.92 X}`.

**Step 1, a weight** (Lean: `exists_card_fragment_mul_le`). Give every state the weight `u^W`, `u > 0`, and let `Z_X(u) = Σ_W N_X(W) u^W`. The windows have flux 0, so all eight have
the weight 1, and section 8 goes through: `|F| u^W ≤ C ρ^X Z_X(u)`, with the same `C` and `ρ < 1` for all `u` with `u, u^{-1} ≤ V`.

**Step 2, the right `u`** (Lean: `exists_weight`, `FluxCount.lean`). There is `V = V(η)` such that for every `σ < 1`, for `X` large and all `|W| ≤ (1 - η) X`, some `u` with `u, u^{-1} ≤ V` has
`N_X(W) u^W ≥ σ^X Z_X(u) / C`.

1. Fix an even `L`, let `n` be about `X/L`, and `j = ⌊W/n⌋`, so `|j + ½| ≤ (1 - η/4) L`. Among all lines through two points of the graph of `g(k) = log N_L(k)`, `|k| ≤ L`, one with `k₁ ≤ j` and one with
   `k₂ > j`, take one with the largest value at `j + ½`. It lies above the whole graph: a point above it would give a line with a larger value. Let `s` be its slope and `u = e^{-s}`. So `N_L(k) u^k ≤ e^β` for all `k`,
   with equality for `k₁` and `k₂`.
2. `0 ≤ g ≤ L D` with `D` independent of `L`, and `j + ½` is at least `(η/4) L` away from `±L`. So `|s| ≤ 4 D / η`.
3. `W = a k₁ + b k₂ + δ` with `a + b = n` and `0 ≤ δ < k₂ - k₁ ≤ 2L`. So `a` blocks with the flux `k₁`, `b` blocks with `k₂`, and a rest of length between `2L` and `3L` with the flux `δ` have the flux `W`. This gives
   `N_X(W) u^W ≥ e^{β n} V^{-2L}`.
4. `Z_L(u) ≤ (2L + 1) e^β`, and `Z_X(u) ≤ C_L (K Z_L(u))^n` with `K` independent of `L`, since the masks at the cuts can be closed. Together the loss is `(K (2L + 1))^n`. For `L` large this is less than `σ^{-X}`.

With `σ = √ρ` the theorem follows. The order of the constants is `η`, then `V`, then `C` and `ρ` of step 1, then `σ`, `L` and the least length `X₀`. So `ρ` depends on `η`.

An earlier version of step 2 (commit 785cdcdd) used independent blocks and Chebyshev's inequality. The independent check found it correct, up to the rest of the length in the upper bound and the order of the constants, and proposed
the same deterministic argument as above on its own.

**Numerics** (`scripts/numerics/bilayer_dimer_tilt.py`, floating point): with the best `u` the part `N_X(W) u^W / Z_X(u)` decreases only like `1/√X`.

| `Y` | `W/X` | `X = 20` | `X = 40` | `X = 80` | `log(N_X(W)/N_X)/X` at `X = 80` |
|---|---|---|---|---|---|
| 4 | 0.4 | 0.202 | 0.144 | 0.102 | -0.583 |
| 6 | 0.4 | 0.241 | 0.171 | 0.121 | -0.916 |
| 6 | 0.8 | 0.245 | 0.175 | 0.124 | -3.066 |

**What it does not show.**

- The source goes by another route: it samples the single `Q_φ`, takes them as independent (line 491), and concludes that every set of states with given values of all `Q_φ` is exponentially small (line 506). Such a
  set is a union of fragments, so this intermediate claim is stronger than the theorem. The free group is of no use for it, since the `Q_φ` commute. It is proved in section 11 in another way, for fluxes proportional to the length.
- Only the flux is fixed, as in line 490 of the source, and not the second global charge `𝒬`. For `W = 0` both are fixed in section 7.
- `C` and `ρ` depend on `r` and `η` and are not explicit. Nothing is said for `|W|/X → 1`, or for a circumference that grows with `X`.

## 11. The sets with given `Q_φ` at finite flux

**Theorem** (Lean: `exists_card_labels_le`, `LabelSets.lean`, with the signed sums in `SignedSum.lean`). The intermediate claim of the source (line 506). Let `r ≥ 2`, `ε > 0`, `0 < η ≤ 1`. There are `C` and `ρ < 1` such that for all `X`, all `W` with `ε X ≤ |W| ≤ (1 - η) X`, and all values
`q = (q_φ)`, the number of states with flux `W` and `Q_φ = q_φ` for all `φ` is at most `C ρ^X N_X(W)`.

**Numerics** (`scripts/numerics/bilayer_dimer_labels.py`). Share of the most frequent set of labels, 4000 uniform samples with `W = 0.4 X`; it was `Q = 0` except in the
last case, where the samples do not decide it:

| `X` | `Y = 4` | `-log(share)/X` | `Y = 6` | `-log(share)/X` |
|---|---|---|---|---|
| 10 | 0.635 | 0.046 | 0.336 | 0.109 |
| 20 | 0.420 | 0.043 | 0.110 | 0.110 |
| 40 | 0.174 | 0.044 | 0.013 | 0.109 |
| 60 | 0.073 | 0.044 | 0.0015 (6 samples) | 0.108 |
| 80 | 0.026 | 0.046 | 0.0005 (2 samples) | – |

Exact enumeration for `Y = 4`, `W = X/2`, `X = 2, 4, 6, 8, 10`: 0.889, 0.831, 0.762, 0.699, 0.641.

**Argument.** Take `W > 0`; the exchange of the layers gives `W < 0`. Use the weights `u^W` with `u, u^{-1} ≤ V(η)` of section 10.

1. *Signs.* For `z : ℤ → {±1}` let `χ_z(s) = Π_φ z_φ^{Q_φ(s)}`. If `s` has the labels `q`, then `χ_z(s) χ_z(q) = 1` for all `z`; the average over `z` of `χ_z(s) χ_z(q)` is 1 if all `Q_φ(s) - q_φ` are even, and 0 otherwise. So the number of
   states with the labels `q` and the flux `W`, times `u^W`, is at most the average over `z` of `|T(z)|`, where `T(z) = Σ_{s, W(s) = W} u^W χ_z(s)`. Only the finitely many `z_φ` with `|φ| ≤ X` matter.
2. *Two windows.* The piece of section 9 with its fourth column (4 columns, closed, flux 0) and four columns with only dimers between the layers can be exchanged. If the window begins at the chirality `φ`, the first has the factor `z_{φ+1} z_φ`
   in `χ_z`, the second has the factor 1. So **the two contributions cancel if `z_{φ+1} = -z_φ`**.
3. *Levels.* Let `B = c + 4`, where `c` is the closing length, and let `ℓ_j = 4Bj`, for `j ≥ 1` with `ℓ_j + 2B ≤ W`. There are at least `W/(4B) - 2` such `j`. Read the state in blocks of `B` columns. The chirality at the ends of the blocks begins with
   0, ends near `W`, and changes by at most `B` in a block. So for every `j` there is a first block that begins at a chirality in `[ℓ_j, ℓ_j + B)`. In this block `c` columns can lead to the empty mask, and then one of the two windows follows, which begins at
   a chirality in `I_j = [ℓ_j - B, ℓ_j + 2B)`. The sets `I_j ∪ (I_j + 1)` are disjoint for different `j`.
4. *Bound for given signs.* Let `g_j(z) = θ` if `z_{φ+1} = -z_φ` for all `φ ∈ I_j`, and `g_j(z) = 1` otherwise, with `θ = θ(r, V) < 1` as in section 8. Then `|T(z)| ≤ Z_X(u) Π_j g_j(z)`. Proof by induction on the number of blocks that are left, for the sums `T_k(m, h)` over the
   fillings after the mask `m` at the chirality `h`. The claim is `|T_k(m, h)| ≤ Z_k(m) Π_{i ≥ j} g_i(z)` for all `h < ℓ_j + B`.
   If `h < ℓ_j`, the next block ends below `ℓ_j + B`, and the claim for the same `j` applies to all fillings. If `h ≥ ℓ_j`, the next block ends below `ℓ_j + 2B ≤ ℓ_{j+1} + B`, and the claim for `j + 1` applies; if `g_j(z) = θ`, the two windows cancel, and the sum of the absolute values
   of the others is at most `θ Z_k(m) Π_{i > j} g_i(z)`, as in section 8. At the end no level can be left, or `T = 0`, since `W` is not reached.
5. *Average.* The `g_j` depend on disjoint sets of signs, so the average of the product is the product of the averages. Each average is `κ = 1 - 2^{-3B} (1 - θ) < 1`. So the number in step 1 is at most `κ^{W/(4B) - 2} Z_X(u) ≤ C κ^{ε X/(4B)} Z_X(u)`.
6. By `exists_weight` there is `u` with `N_X(W) u^W ≥ σ^X Z_X(u) / C'` for any `σ < 1` chosen before. Take `σ = κ^{ε/(8B)}`. ∎

So no bound for the number of heights with a window is needed: the levels are fixed, and a path from 0 to `W` has to pass all of them. The rate is again far from the real one.
In Lean only the signs near the levels vary, and the average in step 1 is the orthogonality of characters.

**Remarks.**

- It implies the theorem of section 10 for `|W| ≥ ε X`, since a set of labels is a union of fragments. It does not use the free group, and only the parities of the `Q_φ`.
- `ε > 0` is needed for the statement, see section 12.
- The window has to begin at an even position, where the piece has the letters `a_{φ+1} a_φ^{-1}`; at an odd one it has `a_{φ-1}^{-1} a_φ`. This is so, since `B` and `c` are even.

**Independent check.** Another session examined steps 1 to 6 on paper and found no gap. Its sampled rates are 0.044–0.045 for circumference 4 and 0.109–0.113 for circumference 6.

## 12. The sets with given `Q_φ` without flux: not exponentially small

**Status.** The claim was proposed by the session that made the independent checks. A weaker form, which is enough for the consequences, is in Lean (`LabelsWithoutFlux.lean`), for every even circumference `2r`:

- `exists_large_label_set`: for every `σ < 1` there is `c > 0` such that for all `X` some set of states with `W = 0` and given `Q_φ` has at least the part `c σ^X` of the states with `W = 0`.
- `exists_many_fragments`: for `2r ≥ 4` there are `c > 0` and `τ > 1` such that for all `X` there are `c τ^X` states with `W = 0` and the same values of all `Q_φ`, no two of them connected by flips.

The bound `exp(-C √X log X)` itself is on paper only.

**Claim.** Let `r ≥ 2`. There is `C` such that for every `X ≥ 2` some set of states with `W = 0` and given values of all `Q_φ` has at least the part `exp(-C √X log X)` of the states with `W = 0`.

1. Let `L` be even. Then `N_{2L}(0) ≥ Σ_W N_L(W) N_L(-W) = Σ_W N_L(W)² ≥ N_L² / (2L + 1)`, by the exchange of the layers and Cauchy–Schwarz.
2. Let `X = 2L n + t`, `0 ≤ t < 2L`. Take `n` closed states of length `2L` with flux 0, one after the other, and `t` columns with only dimers between the layers. This gives at least `N_{2L}(0)^n ≥ (N_L² / (2L + 1))^n` states with `W = 0`.
3. `N_X ≤ (K N_L)^{2n} D^t` with `K` independent of `L` (`stateSum_blocks_le` with `u = 1`). So these states are at least the part `(K² (2L + 1))^{-n} D^{-2L}` of all `N_X ≥ N_X(0)` states.
4. In a block the chirality at the height 0 begins and ends with 0 and changes by at most 1 in a column, so it is at most `L` in absolute value. At other heights it differs by at most `r`. So `Q_φ = 0` for `|φ| > L + r`, and `|Q_φ| ≤ 2r X`. These states have at most
   `(4 r X + 1)^{2(L + r) + 1}` different sets of labels, and one of them has at least the average number of states.
5. The logarithm of the loss is of the order `(X / L) log L + L log X`. With `L` of the order `√X` this is `O(√X log X)`. ∎

**Consequences.**

- The theorem of section 11 is false at `W = 0`. This is not an error of the source, which claims line 506 at finite flux only. What the source sees in the labels without flux (line 503), that they do not show an exponential suppression, is correct in the limit of large length. The conclusion on the fragments
  is not, since the labels are too coarse.
- **One set of labels can contain exponentially many fragments.** With `exists_card_fragment_le_flux_zero`, the set of the claim has at least `c ρ^{-X} exp(-C √X log X)` fragments. This is stronger than the families of `exists_frozen_family` and `exists_flux_free_family` as a statement on the labels, for every even circumference from 4 on.

**The exponent.** The heuristic picture is a lamplighter walk, with a return probability of about `e^{-c X^{1/3}}`: a path that stays in a strip of width `h` costs `e^{-c X/h²}`, and leaves only about `h` labels free. This is a heuristic and not proved. In step 2 the blocks return to 0 at
fixed places, which costs more than to stay in a strip. The samples up to `X = 80` do not decide the exponent.

## Sampling

The independent check found for the part of the largest class with the same word among samples with `W = 0`, circumference 4:
0.83, 0.63, 0.40, 0.25, 0.135, 0.066, 0.025 for lengths from 10 to 180, close to `e^{-0.02 X}`; a decay like `e^{-c √X}` did not fit. The
proved rate is far smaller: the bound of section 5 is below 1 only for `X` of order `10^{28}`.

For the size of the figure in the source, 100 × 6 and `W = 0`, the independent check found by sampling that the largest set of states with the same values of all `Q_φ` has about 6 % of the states: 0.53, 0.16 and 0.059 for the
lengths 20, 60 and 100. This agrees with the 5 % for all `Q_φ = 0` in `dynamics_candidates.md`. So the statement that a small number of very large sectors dominates (line 503) is not supported by the sampling at this size even for the
labels of the source. This is numerics only.

## Points where a check is most useful

1. The word in Fact 0 is in the order of `x` and conserved also by the flips in the plaquettes that lie in one layer; there
   the chirality of one site changes, but this site has no dimer between the layers.
2. Lemma 1: `e_b (F ∖ B_b) ⊂ A_b`, and `π` is defined on `Γ`.
3. Section 5: the condition `W = 0` and the marks are the same in a whole class.
4. Whether "weakly fragmented" in the source is meant as the part of the largest sector in the states with `W = 0`. The source
   refers to "the terminology of Ref. [Sala et al.]" (line 503).
