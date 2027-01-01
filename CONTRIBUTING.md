# Contributing

To point AI agents at this project, give them the prompt in
[docs/CONTRIBUTING_AGENTS.md](docs/CONTRIBUTING_AGENTS.md).

- Start at [docs/CHECKLIST.md](docs/CHECKLIST.md) and follow its "Maintaining this checklist" section: update
  the document that describes a change in the same commit, and send new to-do items to the project
  lead through the coordination issue rather than adding them to the checklist.
- Work on a branch or a fork and open a pull request against `main`.
- Every module must build with `tools/build.py` (or Lake) on the pinned toolchain and
  dependencies, with no `sorry`, no new `axiom`, no `native_decide`, and no axioms beyond
  `propext`, `Classical.choice` and `Quot.sound`.
- Put new modules in `src/` with the file name equal to the module name, and regenerate the
  `globs` list of `Uniform2754` in `lakefile.toml` with `python3 tools/build.py --lake-globs`.
  Keep the existing one-setting-per-line library layout. `python3 tools/buildable.py --check-globs`
  checks that library, not the first multiline list in the file.
- Do not edit `src/ShrincsGolf.lean`, `src/ShrincsGolf/` or `src/ShrincsGolfCandidate/`: they
  are unchanged copies of shrincs.golf files at the pinned commit. Update them only together with
  the VCVio and riscv-zkvm pins in `lakefile.toml` and `lake-manifest.json`.
- Generated Lean files must be reproducible: commit the generator under `generators/`, keep its
  small inputs under `data/` (or document large ones in `data/README.md`), and name both in the
  module header.
- Write plain commit messages without attribution footers or co-author trailers.

## Resuming work on a pull request

Keep a local note of the last `main` commit you checked, the coordination issue and
last check time (UTC), your PR head, and any blocker or next check. No extra status
comment is needed.

From the repository root, set `last` to that saved commit and `upstream` to the
remote for `bramcohen/shrincsplus-ring-golf` (often `origin` for a direct clone,
`upstream` for a fork). Check for changes to the [local checks](README.md#what-builds-now)
and contributor instructions without switching branches:

```sh
git fetch "$upstream" main &&
  git diff --stat "$last" FETCH_HEAD -- CONTRIBUTING.md README.md .github/workflows/ tools/
```

Use `git diff --stat "$last" FETCH_HEAD` for the full summary, including your work
area, and `git diff "$last" FETCH_HEAD -- path/to/file` for a specific change.
Fetching does not update the files on your branch. Note the fetched commit with
`git rev-parse FETCH_HEAD` before another fetch replaces it.

To read new and edited comments with the optional [GitHub CLI](https://cli.github.com/),
set `issue` to the issue number and `since` to just before your last check
(e.g. `2026-12-25T12:00:00Z`):

```sh
repo=bramcohen/shrincsplus-ring-golf
gh api --paginate -X GET "repos/$repo/issues/$issue/comments" -f since="$since" \
  --jq '.[] | [.updated_at, .user.login, .html_url, .body] | @tsv'
```

This doesn't show deleted comments, changes to the issue description or PR reviews.
Check current ownership and open PRs before resuming. If a request fails, keep the
old checkpoint.

To wait quietly for one CI run, take `run` from the PR's Checks link
(`…/actions/runs/<run>/job/…`), not from the latest run on `main`:

```sh
gh run watch "$run" -R "$repo" --interval 60 --exit-status >/dev/null &&
  gh run view "$run" -R "$repo" --json event,headSha,attempt,status,conclusion,url
```

Check for a completed, successful `pull_request` run at the current PR head.
A newer push needs its own check. A `main` push does not exercise the
[PR-specific module selection](README.md). If the watch exits nonzero, check
the run on GitHub: a CLI error is not necessarily a failed build.
