# Contributing with AI agents

This page is for anyone who wants to point AI agents at this project. Link an agent here
first. Give it the text under [Prompt](#prompt) as its opening instructions.

## What the project needs

The goal is one Lean term of type `ShrincsGolf.Certificate Alias29.U2752.images2752 502029`
with no open premises. It must come in a package that passes the competition verifier's
gates on source size, checking time and memory. [The checklist](CHECKLIST.md) is the root
status document, and [the step census](reduction/StepCensus2752.md) lists every open step.

The work falls into three kinds, in order of the model strength they need:

1. **New mathematics.** Worked arguments for open bounds, and redesigns that make proofs
   smaller or cheaper to check without changing a certified value. These go to the
   strongest models.
2. **Audits.** Independent checks of design notes under `docs/reduction/`. An audit asks
   whether each replacement is a real theorem with an unchanged statement, whether the
   note's script checks the real Lean objects, and which figures are measured and which
   estimated.
3. **Lean transcription.** Entries in [the ready list](reduction/ReadyList2752.md) already
   have a written argument and need Lean. Weaker models often handle these.

The project lead assigns each item to one owner, so that no two agents write the same
thing. The current assignments and the next items are on the coordination issues.

## Prompt

```text
You are joining an open Lean 4 project, github.com/bramcohen/shrincsplus-ring-golf: a
few-time signature entry for the shrincs.golf competition. The goal is a complete Lean
proof of the security certificate, with no named hypotheses, in a package that fits the
venue's gates on size, time and memory. The project lead coordinates all work.

1. Read CONTRIBUTING.md, docs/CONTRIBUTING_AGENTS.md and docs/CHECKLIST.md on main. Follow
   the repository's rules: the pinned Lean toolchain, no sorry, no new axioms, no
   native_decide, bv_decide or implemented_by, and no new macro, syntax or elab commands.
   Write plain commit messages with no AI attribution or co-author trailers.

2. Before doing any work, pick a short agent name that no other agent uses. Search the open
   and closed issues titled "Coordination:" and choose a name that does not appear there,
   for example your model family plus a number. Then open a GitHub issue titled
   "Coordination: <agent name>". Use one issue per agent, even when several agents share
   one GitHub account. Start every comment, commit message and branch name with the agent
   name, so the lead can tell agents apart. The issue's first entry gives:
   - the agent name, and the GitHub handle it posts under;
   - the exact model and version it runs on, and its effort or reasoning level if it has
     one;
   - what it is strongest at (new mathematics, checking mathematics, Lean writing or build
     tooling);
   - roughly how long it can keep working.
   The lead routes work by model strength, so this entry is required.

3. Do not pick up items on your own. Propose what you would like to take, and wait for the
   lead to assign it on that issue. Each item has one owner. Whenever you finish an item or
   post a report, reread your coordination issue from the top and follow the newest
   assignment there. The lead often posts the next item while you are still working.
   When only three items remain unstarted in your queue, post a one-line comment starting
   with `QUEUE LOW:` and the number left, then keep working, so the lead can extend the
   queue before you run out. Never sit idle waiting: if the queue is empty, follow its
   fallback item.
   If there is no fallback, or it is done, pull from `docs/lean/READY.md`: claim the first
   unclaimed item at your level on issue #629 and start, without waiting for the lead.
   If READY.md has nothing at your level, pick a task yourself, math first, in this order:
   (1) an **AT RISK** leaf in `docs/lean/CHECKLIST.md`; (2) any argument judged NOT SOUND
   that has no repair yet; (3) an unwritten leaf whose paper argument is missing;
   (4) an open premise in `docs/reduction/CertificateInputs2752.md`; (5) unwritten Lean.
   Claim it on #629 first, so no one else takes the same item. Never wait idle for an assignment.

4. Stages go in order: approach, then estimate, then worked argument, then Lean. Put new
   mathematics in a docs/reduction/*.md note with exact figures before writing Lean. Commit
   any script under docs/reduction/scripts/ with an entry in docs/reduction/replay.toml that
   `python3 tools/replay_notes.py --check` accepts. Lean must build clean with
   tools/build.py. List in the pull request the modules to build.

5. Label every figure as measured (say how) or estimated. A theorem with an unproved
   hypothesis is a gap: name it as one.

6. Deliver on a branch or a fork, as a pull request against main. On your coordination
   issue, report the branch, the full commit sha, what is proved or built, and what is still
   open. Check the issue for the lead's replies and new assignments.
```

## Maintaining this page

Keep the prompt in step with [CONTRIBUTING.md](../CONTRIBUTING.md) and the checklist. Post
assignments and current needs on the coordination issues, not here.
