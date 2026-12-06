# Primary sources

## Li-Liu, "A Conditional Proof of the Goldbach Conjecture"

LiLiu-conditional-Goldbach-2026-11.pdf and .txt.

Announced 2026-11-12 by the National Center for Mathematics at Shandong
University, https://mrc.sdu.edu.cn/english/info/1018/1514.htm .  Not on arXiv.
This is the paper the note cites as [LiLiu]: GRH for Dirichlet L-functions plus
either of two additional spectral hypotheses implies binary Goldbach for all
sufficiently large even N.

Key locations in the text file:
- Proposition 3.2 (the character kernel), line 815
- Proposition 4.4 / 4.5 (holomorphy of the model and the residual), lines 375, 397
- Lemma 4.1 and (4.2), the three Beta identities, line 1027
- Lemma 5.2 (Fourier-Laplace representation), line 1400
- the Hardy space H^2(S) and its norm (5.1), line 1365
- the unitary U_H and the boundary norm identity (5.3), line 1390

## Li-Liu, "Theorem (1+1.9) on the Goldbach Conjecture"

LiLiu-1plus19-arxiv-2606.05224.pdf and .txt.

arXiv:2606.05224, June 2026.  A different paper: an unconditional sieve-theory
result on Goldbach-type problems.  It contains no spectral hypothesis, no
residual operator T_N, no Hardy space and no Beta integrals, so it is not the
source for anything in this project.  Kept only to record that it was checked
and is not the reference.

## Google DeepMind formal-papers: coverage check (2026-12-06)

Question checked: does https://github.com/google-deepmind/formal-papers
formalise either Li-Liu paper?  Answer: no, as of 2026-12-06.

Evidence:

- The project keeps PaperLib in formal-papers and the actual formalised works
  in year-sharded repositories formal-papers-YYYY.  Both Li-Liu works are 2026,
  so the relevant repository is https://github.com/google-deepmind/formal-papers-2026 .
- We fetched the complete tree of formal-papers-2026 (about 69,300 paths).
  There is no arxiv/2606.05224 directory, no path or README mentioning Goldbach,
  and no li-liu / jiamin / jianya directory.
- GitHub code search for 'Goldbach' in the google-deepmind organisation only
  finds older formal-papers years (2011, 2014, 2021, 2023, 2024) and PaperLib's
  general Goldbach modules; code search for '2606.05224' returns 0.
- The conditional Goldbach paper has no arXiv identifier (it is a Shandong
  University preprint), while formal-papers-2026 is organised by arXiv id, so
  the paper cannot be in that repository unless it is later deposited on arXiv.

Note: formal-papers-2026 does contain arxiv/2610.25573, 'Goldbach and
Alexandroff Shake Hands' by Lourival Lima and Jorge Vielma.  That is a
different paper and different authors, not Li-Liu.

Conclusion: the Google DeepMind collection does not duplicate this project's
Li-Liu formalisation.  The check should be repeated if either Li-Liu preprint
is later posted to arXiv or if formal-papers-2026 is updated.
