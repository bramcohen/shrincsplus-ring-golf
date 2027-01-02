# RS-18. Packed Lean header measurements

The reduced certificate root at `561069c34debdb36deebb6ee699de37850895de3` stages
at **54,093,672 bytes** and **681 entries**, measured using S2 with packer
`a5fa905a9326bfa8a8d15156b19e82035efe9158`, Python 3.14.4 on Linux arm64 and
`PYTHONHASHSEED=2`. The staged digest is
`77f999e73014f22530d7f140e109e5b237a8aa9973993fca0ddf652757e7ed34`.
The stage contains a conditional certificate with unresolved premises.

## Header sharing and name resolution

The existing emitter already hoists common opens recognized by its allowlist,
coalesces consecutive equal namespaces, and combines some sections with
matching headers. An exploratory R2 replay shared identical leading opens and
one-line variable commands across 121 adjacent member runs. It measured
**53,972,842 bytes**, or **120,830 fewer bytes** than the pinned reduced root.
This experiment preserved each member's inner section and protected the root
pack files. Its byte saving remains outside the forecast because the rewrite
can change name resolution.

The pinned Lean 4.33.1 check below illustrates the failure. The first section
opens the root `Target` and declares `Demo.Target`. The next section's
`open Target` resolves to `Demo.Target`. An outer shared `open Target`
executed before the new namespace exists would keep the root target for both
sections.

```lean
namespace Target
def token : Nat := 1
end Target

namespace Demo
section
open Target
namespace Target
def token : Nat := 2
end Target
end

section
open Target
def result : Nat := token
end
end Demo

example : Demo.result = 2 := rfl
```

## Narrow replay

Adjacent plain `open` commands in a single scope can be combined into a
namespace list. Lean 4.33.1 resolves names in this list left to right and adds
each result to the open namespace state before resolving the next name. This
keeps dependent opens such as `open Outer` followed by `open Inner` in the
original order. Combining two lines saves the five ASCII bytes in the second
`open `. Scoped opens, selected or renamed names, and commands attached to
a local `in` remain in their original form. The replay skips files containing
Lean syntax quotations or raw strings and guards ordinary literals and comments
with the existing minifier lexer. It copies the two root pack files,
`Solution.lean`, and `claim.json` byte-for-byte.

On the pinned staged tree, the guarded replay combined **12,920 commands**
across **329 helpers** and measured **54,029,072 bytes**, a saving of
**64,600 bytes**, with **681 entries**. The measured digest is
`586f1722eb577b96c8cf179d4ace657a9bd1bea10d3cad0668691ca1db6365be`.
The pinned source checker reported only the 32 MiB size error. The pinned
Lean compiler accepted a small fixture with a relative second namespace in
both the two-command and combined forms.

From the repository root, stage the pinned input and run the replay against
a fresh output directory.

```sh
PYTHONHASHSEED=2 python3 -B tools/pack2752.py \
  --git-ref 561069c34debdb36deebb6ee699de37850895de3 \
  --roots Uniform2752CertificateReduced --root-decls certificate_reduced \
  --mode s2 --emit-venue \
  --venue-cert-decl Uniform2752Certificate2752.certificate_reduced \
  --out-dir /tmp/rs18-base --summary-json /tmp/rs18-base.json
python3 -B docs/reduction/scripts/pack_adjacent_opens.py \
  /tmp/rs18-base /tmp/rs18-base.json /tmp/rs18-open
python3 -B tools/replay_notes.py pack_adjacent_opens
```

The last command exercises the six lexical replay cases. The pinned source
checker reports source bytes, claim format, and path limits. The full reduced
root has open premises, and this note reports no kernel-valid full package,
memory measurement, or venue acceptance.
