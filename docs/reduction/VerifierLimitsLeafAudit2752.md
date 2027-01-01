# Audit of the four verifier limit leaves

CERT.4, CERT.5, CERT.6 and CERT.8.3 cite
Alias29.U2752.Verifier.LayerBudget.limits_proved in VerifierLimits2752.
That module has the same Git blob at 392d492523 and integration
752b4c1cab. The source verdict for each leaf is **SOUND as stated**.

The declaration takes two image parameters kg and sg. Its submission is
submission kg sg Verifier.image. There are no proof hypotheses.
Specialize to Keygen.Image2752.image and SignerLog.image, which gives
images2752 by definition. SignLogCompleteAssembly2752 uses this
specialization for the certificate's three verifier fields.

| Leaf | Projection of limits_proved at the installed images |
|---|---|
| CERT.4 | .1 gives images2752.VerificationCycles 502029. |
| CERT.5 | .2.1 gives 502029 ≤ images2752.sizes.signature * VERIFICATION_CYCLES_PER_BYTE. |
| CERT.6 | .2.2.1 gives images2752.VerificationCompressionLimit. |
| CERT.8.3 | .2.2.2 gives the strict cycle limit for every fixed hash and verifier input. |

## Source chain

VerifierLayerRun.remaining_proved specializes layer to the actual
initial state by reflexivity. Its remaining obligation is indexed by a
parsed signature, accepted digest, layer and Before state. The local
proof links the entry, ordinary pairs and leaf, preserving the fixed
hash and the same parsed data at the next tree entry. The proof
of limits discharges the Remaining argument using remaining_proved.

VerifierBudget2752.close splits on whether a good parsed input exists.
The no-parse case uses LoadedPath.all_inputs. A continuing branch there
would supply a good parse, contradicting the branch assumption. For a
good parse, LoadedPath.from_loader supplies the continuing state.
Layers.tail composes the four layer bounds and the final comparison.
The resulting FixedSegment has a false continuation predicate and
bounds of 2,257 compressions and 208,619 residual cycles.

VerificationFixedHash.fixed_candidate_limits applies FixedSegment.sound
to the actual fixed-hash execution, uses the candidate digit check
for the compression limit, and combines the charge and residual bounds.
The source arithmetic gives

* 208,619 + 130 × 2,257 = 502,029.
* 2,752 × 200 = 550,400, which is below 2^36 = 68,719,476,736.
* 2,257 × 5,024 = 11,339,168 ≤ 11,340,992 = 2,752 × 4,121.

These are certified upper limits and exact arithmetic from the source.
They are not timings from the VM. VerifierLimits2752 does not print
axioms for limits_proved itself at the cited revision. Probe that
declaration explicitly if the bundle needs the exact axiom report.
