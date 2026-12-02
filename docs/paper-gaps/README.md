# Paper-Gap Notes

This directory records places where the formal development differs from, or
needs more detail than, the cited source. A note identifies the exact source
passage, states the mathematical input in the notation of the paper, and names
the current formal boundary. The format and the markers that cite these notes
are those of TNLean (`docs/paper-gaps/README.md` and the faithfulness rule of
its `CLAUDE.md`).

A note is required in particular whenever a statement that the source makes
for a compact gauge group is formalized only for a finite group or for a
truncated link space.

Notes:

- `bccj13_schwinger_link_variable.tex` (local correction, resolved): the spin
  Hamiltonian `eq:Hspin` of arXiv:1305.3765 omits the link variable in its
  hopping term while keeping the electric field operators; the formalized
  elimination of the gauge field keeps the link variable. Also records the
  identification of the couplings and what is not formalized.
- `kmzc17_local_symmetry_normal.tex` (scope restriction, open): Theorem
  `thm:TrivTensorTrans` of arXiv:1708.00362 is formalized for normal tensors,
  not for tensors in canonical form.
- `zc19_hardcore_projector_order.tex` (local correction, resolved): in
  arXiv:1905.00652 the physical hopping term `Hspinphys` and the final
  Hamiltonian have the projector `P_0(x + e_i)` on the right of the link
  operator; as printed the term vanishes on the physical states. The
  formalized Hamiltonian has the projectors in the order that the hop requires.
- `zcr16_hyperfine_hint_normalization.tex` (local correction, resolved): in the
  hyperfine realization of the `SU(2)` link of arXiv:1503.02312, `M` already
  carries the factor `1/√2` and equals `U`, so the interaction `H_int` of
  line 2352 has a superfluous `1/√2`.
