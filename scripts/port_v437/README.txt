Temporary: delete this directory once all branches are on v4.37.0-rc2.

Porting LGTLean files from Lean/Mathlib v4.36.0-rc1 to v4.37.0-rc2 (TNLean b7da9f6, QICLean v0.3.0)

Order (from the root of a worktree whose HEAD is the ported branch):
  git merge --no-commit BRANCH
  python3 theirs.py $(git diff --name-only --diff-filter=U)     # conflict hunks: BRANCH's side
  python3 port.py $(git diff --name-only HEAD -- LGTLean | grep lean$)
      compares with HEAD: lines already ported there are left alone. After committing, give
      --base REV with REV the ported commit before the merge.
  python3 wrap.py                                               # lines over 100 characters
  lake build > LOG 2>&1 ; ./errs.sh LOG                         # LGTLean messages only
  python3 autofix.py LOG ; python3 wrap.py                      # .1/.2 of subtypes, unused simp args
      LOG must come from the files as they are now: it is applied by line and column.
  python3 stmt.py BRANCH                                        # changed declaration headers

What port.py does not do:
1. `rw [... map_smul_univ ...]` leaves RingHom.id under a product. Add `simp only [RingHom.id_apply]`
   after the rw. (Inside simp only, and for map_update_smul, port.py adds the lemma itself.)
2. The field map_update_smul' of a MultilinearMap has `RingHom.id _ c •` on the right: begin its
   proof with `rw [RingHom.id_apply]`.
3. `rw [Matrix.toLin'_apply]`: port.py writes toLin'_apply', mulVecLin_apply. If the next lemma is
   about mulVecLin (mulVecLin_mul, mulVecLin_one), remove mulVecLin_apply.
4. "timeout at whnf" on the first line of a declaration: an implicit family (B, Lk, Rk, u, a) is no
   longer found by unification. Give it by name. Do not raise maxHeartbeats. If `change` times out
   on a product of endomorphisms, do `rw [..., mul_apply_eq_comp]` before it.
5. A bare mul_apply etc. is made Matrix.mul_apply only if the file opens Matrix. If it meant another
   type's lemma, use the root mul_apply (functions) or mul_apply_eq_comp (endomorphisms).
6. Module.End / QICLean names it only reports: blockKron, ..._of_irreducible_cp,
   Kraus.fixed_eq_scalar_of_irreducible_unital, the RitzSubspace import, the result of
   ft_sector_data_of_isBNTSectorPresentation (see States/GlobalSymmetryCF).
7. "This command contains N lines of code": put `set_option linter.longDeclaration false in` before
   the docstring.
8. An unused `all_goals`; `ring` that reports "Try this: ring_nf".
9. Any other `Unknown identifier` from QICLean or TNLean: the name was changed there; search the new sources.
10. Matrix.rank is now a cardinal rank: instead of unfolding it (`rw [Matrix.rank]`), rewrite with
    `← Matrix.finrank_range_mulVecLin`.
11. Finset.inf_eq_inter is a syntactic equality: delete it from the rw list.
