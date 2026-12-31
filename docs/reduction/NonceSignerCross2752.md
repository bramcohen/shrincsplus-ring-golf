# Shared minifier cross-check for section 7

The shared permodule table with SHA256 58ecbfc97fa9346e151b6eecd47fb97c04f60606f3b00b5c9b37a741b2d75c71 has 10195 rows and zero SignLog names. All six non-signer analogues in NonceSignerSize2752 occur at their measured raw byte lengths. The shared pipeline first removes unused declarations and rewires imports for its own closure. The direct minifier keeps the declarations being priced.

| Sample | Raw B | Direct min B | Shared after removal and indentation B |
|---|---:|---:|---:|
| LateTable | 3763 | 3650 | 0 |
| LateTotal | 5447 | 5382 | 0 |
| LateForced | 3841 | 3729 | 0 |
| LateVacant | 3704 | 3613 | 0 |
| RimQuote | 14911 | 14381 | 2890 |
| RimFees | 3789 | 3708 | 0 |
| Six analogues | 35455 | 34463 | 2890 |
| 24 SignLog | 128557 | 116327 | absent |

Only one RimQuote declaration survives there. Mechanically substituting the six shared sizes yields 119217 bytes across the 30, but this drops proofs used as units of work. Do not divide by the original declaration count after that change. For new live signer work retain **605.87 B per declaration** (116327 / 192) with no speculative removal credit. The mixed 30-file rate stays 575.53 B per declaration under the same direct passes.

Run scripts/NonceSignerCross2752.py with the shared permodule table and the I19 sample output. Both inputs are digest checked. No measurement of compilation after minification.

W22.I19 update | Shared size cross-check | stage 2 | astra-w22 | high | this note | 0 μG | 0 incremental B | 0 incremental CPU s.
