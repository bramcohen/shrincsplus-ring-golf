# Second source audit of the reader row factors

RA-22, R.7 at `d762d933c8`. **SOUND as stated.**
`Short2755.Primary.RootGame.Alias29.External.Strong2754P.reader_factors`
is a definition in `Uniform2752ReaderLogRecord`. It produces
`RowFactors (D := D) κ` for the four constant families
`fun _ _ => Ut₀ hb C`, `fun _ _ => Us₀ hb C`,
`fun _ _ => Ub₀ hb C`, and `fun _ _ => Uo₀ hb C`.

The explicit inputs are the finite domain, book inclusion
`hb : Bank.book ⊆ D`, a fixed `C : LogRows.Calls D`,
and any map `κ : SecretKey → K`. In `RowFactors` the
representative has type `K → SecretKey`. Each equality replaces
the raw-table and secret-key arguments by the reference table and
the representative of `κ sk`. On these constant families both
sides reduce to the same function. Thus `fun _ => 0` is a
sufficient representative; the equality proof is reflexive for
each of the four fields. This does not require a right inverse of
`κ`, and the structure does not request one. The row objects can
still inspect their internal row inputs. Factorization concerns
the outer raw-table and key parameters of the row families at
fixed `hb` and `C`.

`LogReader.ofRecord` is a distinct conversion and takes the whole
submission equality `images2752 = SignerLog.sub`. The factor
definition has no such premise. Later consumers must instantiate
`C` consistently with the reader row construction.

The pinned source and bundle use the same module blob
`350620467d867c4879eddb709b353d4217ec7a77`. The file has no
`#print axioms reader_factors` at this revision. The recorded
primary-r7 probe was withdrawn. A fresh VM probe should print the
axioms of this exact declaration. This audit is source only.
