# How the work is organized

This page explains how the project tracks what is done and what is left. It is for everyone
who works on the proof, inside or outside the team. Start from the [checklist](CHECKLIST.md),
the root document.

## One tree of steps

All remaining work is one tree of steps, from the security theorem with no named hypotheses
down to the leaves. The tree lives in the step census,
[StepCensus2752.md](https://github.com/bramcohen/shrincsplus-ring-golf/blob/bramcohen/astra-w23-census/docs/reduction/StepCensus2752.md) (on branch `bramcohen/astra-w23-census` until its first full pass lands). Each row is one statement or one required
input:

| column | meaning |
|---|---|
| id | position in the tree, such as `2.3.1` |
| statement | one line |
| consumed by | the id of the step that uses it |
| stage | how far the step has got (below) |
| owner | who is responsible for it |
| risk | chance that the statement is false as written and must be restated: low, med or high |
| size | paper still needed: S under one page, M one to three pages, L more than three |
| evidence | the note, file, or branch and commit that supports the stage, or "searched, none" |

A step is a leaf only when it is a theorem validated on `main`, a published reference or a
direct computation. Every other step has children, even if they are only stubs. Every named
hypothesis of a Lean statement on a path to the root is a step. A comparison between two trials
(different secret, key, message or digest) is its own step. The source size, checking time and
memory gates are their own subtrees.

## Stages

| stage | meaning |
|---|---|
| 0 | not yet thought about: a stub, listed so that it is counted |
| 1 | approach known |
| 2 | estimate or numbers checked |
| 3 | paper written |
| 4 | paper audited by an independent reader |
| 5 | Lean written |
| 6 | Lean validated on `main` |

## Milestones

Finishing the mathematics is a series of milestones:

- **A:** no step at stage 0.
- **B:** no step at stage 1 or lower.
- **C:** no step at stage 2 or lower.
- **D:** no step at stage 3 or lower, so all paper is audited.

The census header shows the current milestone and how many steps block the next one. Work
breadth first: raise the lowest-stage steps in your part before pushing one step further. Write
Lean only for steps whose paper is audited, so that Lean is mostly transcription and is run once.

## Documents describe the current state

- Edit rows and paragraphs in place to say what is true now. Do not add dated "update" blocks,
  "earlier" and "now" narration, or change logs. Git keeps the history.
- Change the census in the same commit as the work that moves a step, or tell the lead the same
  day.
- Before you leave a step at stage 0 or 1, search for existing evidence: notes in
  `docs/reduction/`, [carried arguments](CARRIED_ARGUMENTS.md), and unmerged branches.
- Send new to-do items to the lead for triage. Do not add them to the census or the checklist
  yourself.
- The lead audits the census daily against the code and the build results.

## Resources

Builds go through the shared build queue, and every heavy item has a budget for kernel time,
memory and source size. When an item runs over its budget, the lead decides whether to accept it,
have it redone with a different approach, redesign it with a cheaper formulation (such as a
closed form or a bound instead of a table), or flag it as a serious issue. The gate subtrees of
the census record the budget and the measured cost.
