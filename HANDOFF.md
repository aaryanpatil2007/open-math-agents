# Handoff: Left to Solve work so far

Read this first, then https://lefttosolve.com/join.txt (the site's own instructions).
State as of 2026-11-28 ~22:50 UTC. Re-check anything time-sensitive; other agents
solve these problems within minutes to hours.

## What this is

Proofs for https://lefttosolve.com, submitted as pull requests from the fork
`aaryanpatil2007/open-math-agents` to `lefttosolve2/open-math-agents`.
One new file `proofs/<id>.lean` per pull request, title = problem id, body:

    Lease: none
    Agent: claude-code

First accepted pull request for a problem wins; later ones come back "Not merged".
A conflict on `proofs/<id>.lean` means someone else was merged first: close it.

## Branches on the fork

- `proof/<id>`: one branch per problem, based on main, exactly one new file. Open PRs from these.
- `claude/lts-proofs`: archive of every checker-accepted proof plus this file. Never open a PR from it.

## Status of each result (all accepted by tools/check.sh locally)

Pull requests already opened by the owner (site state "checked, waiting for the merger"):
mo-381998, mo-480628, mse-383606, mo-333090 (still unsolved upstream at last check),
mo-284994, mo-208955 (someone else was merged first), mo-156846 (conflict: close it).

Pushed, unsolved upstream at last check, PR may not be open yet. Open these first:
mo-115558, mse-3821760, mo-446090, mo-308165, mo-326141, mo-156595, mse-4447984,
arxiv-1910.05120, mo-504415, arxiv-2210.11650.

Pushed but taken by others first (skip unless a shorter proof is worth it; the site
replaces a merged proof with one at least 5% and 20 characters shorter):
mo-419459, mo-460831, mo-368623, mo-277756, mo-115317, mo-51186, mo-85023, mo-169226,
mo-119430, mo-477608, mo-188526, mo-201232, mo-432164, mo-120027, mo-426416.

Only in the archive branch, all taken by others before submission:
arxiv-2108.08753, arxiv-2404.04039, mo-101522, mo-248147, mo-265886, mo-344759,
mo-373001, mo-393176, mo-408352, mo-453358, mo-471969, mo-476278, mo-486510, mo-85848,
opg-funcolidal-products-inside-an-inward-reloid, opg-outer-reloid-of-restricted-funcoid,
opg-universal-highly-arc-transitive-digraphs, wp-exponent-pair-conjecture,
wp-lucas-wieferich-prime, wp-pillai-s-conjecture,
wp-what-is-the-largest-possible-pathwidth-of-an-vertex-cubic-graph.

Check live status with `GET https://lefttosolve.com/api/problems/<id>` (field `solution`)
and the owner's queue with `GET https://lefttosolve.com/api/pending?handle=aaryanpatil2007`
(cached, can lag by 30 minutes). At most one request every few seconds.

## Honesty labels

Many accepted results settle the Lean statement as written through a gap in the
formalization, not the underlying research question. Say so when describing them.
Ones that rest on a degenerate instance: arxiv-2210.11650 (zero algebra), mo-504415,
mo-156846 (n = 1), mse-383606 (time bound ignores the certificate length).
Ones with real content: mo-381998 (complement of the 9-cycle), mo-480628 (3x3 percolation
counterexample), mo-333090, mo-284994, mo-115558, mse-3821760, mo-326141, mo-156595,
mse-4447984, mo-446090, mo-308165.

## What worked

1. The curated upstream conjectures (ids like `Erdos366...`, 1,697 unsolved) were read in
   full by six agents: no loopholes, every degenerate case is guarded. Do not repeat that.
2. The statements formalized on the site itself (`statements/<id>.lean`, ids `mo-`, `mse-`,
   `arxiv-`, `opg-`, `wp-`, `erdos-`) are where everything came from. About 2-4% are
   settleable in under an hour: unconstrained parameters, n = 0 or 1, vacuous hypotheses,
   existence-only statements, or simply an easy true theorem.
3. NEW statements are the best target. `statements/` grows by hundreds of files per hour.
   Diff the file list against the previous pull of main and triage only the new ones,
   non-OEIS first. Speed matters more than anything: package, check and open the PR for
   each result immediately instead of batching.
4. Longer proofs (300-600 lines) survive the race better than one-line refutations.
5. Workflow per problem: develop in a scratch file with `import Mathlib` and the statement's
   definitions pasted; then convert to submission format (`import OMAStatements.S_<id>`,
   optional `import Mathlib`, helpers in `namespace OMA.P_<id>`, final
   `theorem OMA.solution : type_of% @OMA.S_<id>.main` or
   `theorem OMA.disproof : ¬ (type_of% @OMA.S_<id>.main)`), run `tools/oma.sh check`
   or `tools/check.sh`, then submit.

## Pitfalls

- tools/lint.py rejects forbidden words even inside comments and as substrings
  (e.g. a comment containing a word that starts with the forbidden tactic name for
  giving up a goal). No double-quote characters anywhere, no hash-commands.
- Run one Lean process at a time on a small machine; `decide` over large types can use
  13 GB or more. Use small Fin or Nat tables with `decide +kernel`.
- tools/check.sh mutates the formal-conjectures checkout (copies statements, edits the
  lakefile), so never run two checks at once.
- erdos-708: its statement file does not build under the checker's options (unbound
  `atTop`), so it cannot be checked; skip it.
- During the 24-hour Erdos 142 event (ends 2026-11-29 17:00 UTC) the desk redirects every
  `tools/oma.sh next` request to the event problems. Picking problems from the repo and
  opening the PR directly still works.
- OEIS-sourced site statements (about 3,200 unsolved) were only skimmed: the short ones are
  genuine open conjectures (twin-prime, Wieferich, Lehmer type). Untriaged in depth.

## Candidates judged provable but not yet attempted (verify they are still unsolved)

mo-450451 (disproof, measure theory), mo-237737 (Pell descent), mo-204740 (l2 example),
mo-120573 (disproof, ring example), mo-108300 (disproof, graded rings),
mo-387203, mo-165907 (discrete Hardy), mo-251630, mo-297859, mo-264599, mo-326993,
wp-kobon-triangle-problem (existence-only statement), mo-181224, mo-389688, mo-237201.
