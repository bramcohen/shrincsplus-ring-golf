# Size gate for the 2,752-byte entry

The latest measured bundle in this note passes the venue's preliminary source
policy check at **31,446,627 source bytes and 480 entries**. This is the staged
conditional assembly on `102326b88d35a86451ec83c045535a9d7ff0f064`. The closed
certificate root remains open. [Bundle gate report](https://github.com/bramcohen/shrincsplus-ring-golf/issues/560#issuecomment-8293136627)

## Venue measurement

The pinned checker walks the staged `submission/` directory. It counts every
descendant entry, including directories, and sums the on-disk bytes of the
admitted regular files. These are `Solution.lean`, `claim.json` and Lean helpers
under `ShrincsGolfCandidate/`. The limits are **33,554,432 B** combined,
**8,388,608 B** per file and **1,000 entries**, with a separate **512 B** cap
on `claim.json`. Apply the limits to the post-minification tree. Tar headers,
compression, and the venue's installed dependencies are outside the source-byte
sum. [Venue rules](https://github.com/Layr-Labs/shrincs.golf/blob/a0ba3289c17b6f1a6d3c54db1ada88383f7c8125/RULES.md#L218-L246) · [Pinned checker](https://github.com/Layr-Labs/shrincs.golf/blob/a0ba3289c17b6f1a6d3c54db1ada88383f7c8125/verifier/check_submission.py#L109-L159)

## Reproduction

Check out packer revision `a5fa905a9326bfa8a8d15156b19e82035efe9158` and fetch
the source revision. Use `verifier/check_submission.py` from a checkout of
`Layr-Labs/shrincs.golf` at `a0ba3289c17b6f1a6d3c54db1ada88383f7c8125`.

```sh
PYTHONHASHSEED=2 python3 -B tools/pack2752.py \
  --git-ref 102326b88d35a86451ec83c045535a9d7ff0f064 \
  --roots SignLogCompleteAssembly2752 Uniform2752FinalAssembly2752 SignLogOwnerComplete2752 \
  --root-decls images2752_certificate_of_inputs images2752_security_of_inputs images2752_complete_capped \
  --mode s2 --emit-venue --out-dir /tmp/shrincs-2752-submission \
  --summary-json /tmp/shrincs-2752-summary.json
python3 -B /path/to/shrincs.golf/verifier/check_submission.py /tmp/shrincs-2752-submission
```

The measurements below use that checker on materialized trees. The first three
rows request `SignLogCompleteAssembly2752` and `images2752_certificate_of_inputs`
only. The bundle rows also request the security and capped-completeness roots
as shown above. Venue staging adds `Images2752` in each run.

| Input revision | Measured source B | Entries | Check result |
|---|---:|---:|---|
| [`1ef2b49f16`](https://github.com/bramcohen/shrincsplus-ring-golf/commit/1ef2b49f16bb7d00e281be08019eaff55f4f8d1e) reduced int3 | 29,681,789 | 493 | Pass |
| [`115270e05d`](https://github.com/bramcohen/shrincsplus-ring-golf/commit/115270e05d536404017f8448e07feb65c8134b4a) audit input | 45,746,592 | 452 | 12,192,160 B over |
| [`68a675b32e`](https://github.com/bramcohen/shrincsplus-ring-golf/commit/68a675b32eee5cd8e9d51432c9247901fa1942b7) bundle baseline | 31,445,740 | 480 | Pass |
| [`2e7afd8095`](https://github.com/bramcohen/shrincsplus-ring-golf/commit/2e7afd809545498e0e6da5d836fa4055deef55ea) bundle | 31,446,013 | 480 | Pass |
| [`e1c68838ba`](https://github.com/bramcohen/shrincsplus-ring-golf/commit/e1c68838ba258e771e3325586e015ccac6b15418), [`3c1f6f8c6b`](https://github.com/bramcohen/shrincsplus-ring-golf/commit/3c1f6f8c6b125da558e3edba55cf4e557acabd8c) and [`102326b88d`](https://github.com/bramcohen/shrincsplus-ring-golf/commit/102326b88d35a86451ec83c045535a9d7ff0f064) bundles | **31,446,627** each | **480** each | **Pass** |

The last row leaves **2,107,805 B** combined headroom and **520 entries**. The
three packs share content digest
`82772168895133f3db18f5be0839a823394fb2ea7376eb9e6f67b6074603827f`.
Its largest helper, `ReaderPack41E024.lean`, is **1,759,214 B** and has
**6,629,394 B** of per-file margin. The staged `Solution.lean` expects
`Alias29.U2752.images2752_certificate`. The checklist's
`Uniform2752Certificate2752` module is absent at this source revision.
`images2752_certificate_of_inputs` still takes reader, low, heavy, signing
moment and signing-local arguments. These source policy measurements leave the
closed certificate, forbidden-source review, clean build, export, peak memory
and comparator replay open. [Bundle roots and blocker](https://github.com/bramcohen/shrincsplus-ring-golf/issues/560#issuecomment-8292824577) · [Largest helpers](https://github.com/bramcohen/shrincsplus-ring-golf/issues/560#issuecomment-8292938592)

## Comparing the figures

The historical **34.99 MiB** number was a central estimate. It started from
**29,634,511 measured helper bytes** on `1ef2b49f16` and added a projection for
separate branches and unwritten glue at a 0.64 packed/raw ratio. The old packer
counted helper bytes and projected the entry count. Holding the current packer
and root fixed, the measured source difference from `1ef2b49f16` to
`115270e05d` is **16,064,803 B**. The old and new packers differ by only
**47,291 B** on the reduced input in seed-2 reruns, mostly venue import prefixes
and the two entry files. [Historical forecast](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7d3387c6bf5dbc297e8495eab1328dc51855dac9/docs/reduction/FullScopeSize2752.md) · [Controlled comparison](https://github.com/bramcohen/shrincsplus-ring-golf/issues/560#issuecomment-8292698890)

The measured **14,300,852 B** drop from `115270e05d` to `68a675b32e` comes
mostly from smaller retained modules (**11,181,390 B** of net savings).
Modules that leave the packed scope remove **4,122,890 B**, new members add
**1,045,128 B**, and changed packer wrappers save **41,700 B**. The
`neon-3-shrincs-literals` baseline `d0ca06802b` has the same `src/` tree as
`68a675b32e` and yields the same packed bytes. That baseline still contains
795 `shrincs_block` command lines. Measure the converted tree when it lands.
[Closure comparison](https://github.com/bramcohen/shrincsplus-ring-golf/issues/560#issuecomment-8292830482) · [Literal-branch baseline](https://github.com/bramcohen/shrincsplus-ring-golf/issues/560#issuecomment-8292452478)

The estimated **82,000–227,700 B** of new proof and glue text for the
21 recorded unwritten checklist leaves excludes new supplier imports. A
deduplicated inspection found **34,372,154 raw B** outside the measured
closure among tracked candidate modules for already-written leaves. That
inspection includes alternative routes, so the actual closed root must resolve
which suppliers enter the submission before the size gate can close.
[Headroom forecast](https://github.com/bramcohen/shrincsplus-ring-golf/issues/560#issuecomment-8292932453)
