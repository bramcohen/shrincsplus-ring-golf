# Root application at the planned signing image

For row 1, combine [RootWitness2752](RootWitness2752.md) and
its independent audit at d219d3aa2 with the following source
checks. This is a paper application of the supplier proofs.
It leaves their Lean integration outstanding.

## Fixing the submission

Use Images2752 and SignLogImage2752 together as at 19424381b.
Here SignerLog.sub_eq follows by reduction of the three arguments
to submission. ReaderWriterLaunch2752 uses machinePrograms on
that sub. Main at 782f528e2a still uses Signer.image, with
190664 total bytes versus 190832 in the planned revision.
Both give signature size 2752. This is a direct check that the
size projection alone is insufficient for the program rewrite.
Use the image change T in [LeanRemaining2752](LeanRemaining2752.md).
SecurityClose2752 also uses the corresponding signer in the
verifier cycle bound. At both revisions line 66 occupies the
desired theorem name. Rename that four-input declaration to
images2752_security_of_inputs before adding the closed theorem.

## Substitution at the root

The statements of LowBalance2752, Uniform2752LargeRetained and
SecurityBands2752 agree at these two revisions. Use the latter's
opens and the planned submission throughout. In the expression
below each capitalized identifier denotes the proof supplied
by the indicated row, with no extra arguments to the target.

* Readers is 1.1 in the Nonempty formulation of RootWitness.
  Instantiate after receiving a, Q and both bounds. The physical
  constructor and the grid use the same default-dependent bounds.
* Retain, Joint and Late are 6.1–6.3. Retain is summed over Fin 26
  at 1136 + 123/1000. Joint is already multiplied by 2^20 with
  bound 2530580843. Late has bound 1144. Pass these directly
  to the low theorem without rescaling.
* Sweep, First, Middle and Final are 3.1–3.4 in order. All use
  i in range 98 and live k i. Sweep includes equality at i+1 = 46.
  The other three use i+1 < 46. First includes spillS once.
  Middle uses Ico 26 36 and Final takes the separate j in Ico 36 44.

~~~lean
theorem images2752_security : images2752.Security :=
  images2752_security_of_bills
    (fun a Q lo hi => Classical.choice (Readers a Q lo hi))
    (images2752_low_bill_of_bands Retain Joint Late)
    (LargePort.heavy_of_retained Sweep First Middle Final)
~~~

The low conclusion already includes the factor 5713/4002
and has bound 10375. The high conclusion has bound 71358/100.
Both include the factor 10^6. The bills theorem itself passes
KeygenFloor.hkg to Narrow.security_images2752_rankStep, so
there is no further keygen argument. Substituting the eight
supplier proofs gives the displayed closed type. The names
above are mathematical placeholders, not declarations reported
as built. Neither completion of a build nor satisfaction of the
resource limits follows from this substitution.
