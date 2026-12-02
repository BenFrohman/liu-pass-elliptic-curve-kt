# Truth Gate

Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.

Read this before touching any Lean statement or writing any public claim about this repository.

`LiuPass/Semantics.lean` holds the lock, `truth-gate.lock.json` records it, and
`scripts/verify_truth_gate.py` (workflow `Truth gate`) checks it.

Paper: `paper/Frohman-LiuPass-algebraic-Kt-formalization.tex` and `.pdf` (Zenodo draft 24732147),
sha256 in `truth-gate.lock.json`.

* `paper_claim = paper_thm1 ∧ paper_thm3`: Theorem 1 (Section 2) and Theorem 3 (Section 3) of
  the paper, quoted verbatim in the docstrings, with every hypothesis explicit, over paper-side
  definitions in `LiuPass.Semantics.Paper` written from the paper's prose (`E`, `φ_E`, `Kᵗ`,
  `OneWay`, gap search, `toInverter`, `toSolver`, uniform probability, `IsPoly`, `WeakOWF`,
  `MildlyHardKt`, the two hypotheses of Definition 2). It never mentions `formal_claim`.
* `formal_claim = formal_thm1 ∧ formal_thm3`: what `algebraicKt_mildlyHard_iff_oneWay_E` and
  `Asymptotic.ec_weakOWF_iff_mildlyHardKt` prove.
* `intended_correspondence : formal_claim ↔ paper_claim`, proved from translation lemmas
  (`oneWay_iff`, `gapHard_iff`, `isPoly_iff`, `weakOWF_iff`, `mildlyHard_iff`,
  `heuristicFromInverter_iff`, `inverterFromHeuristic_iff`), not by `Iff.rfl`.
* `paper_claim_holds` is obtained as `intended_correspondence.mp formal_claim_holds`.

Not claimed, as in the paper: that a one-way function exists; anything about P and NP;
anything about Ш(E/ℚ)[2]; the asymptotic Liu–Pass theorem without the named hypotheses.

**Status: approved** by Benjamin Stanley Frohman (chat 2026-12-02 03:15 CT: "Yes approve for
your entire plan"); `truth-gate.lock.json` has `"approved": true` and the Truth gate workflow runs
`scripts/verify_truth_gate.py --require-approved`. The readings of informal phrases are listed in the module docstring of
`LiuPass/Semantics.lean`.

Never change a locked statement to make it pass. A change to `paper_claim` needs the author's
explicit approval.
