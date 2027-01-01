# A single installed population witness

In SignedRow use the section variables and opens of selectedPopulation
on c7b3ff653. The fitted per-member data are taken at the original
source. The room inequality must refer to the selected rows. Keeping
these two indices distinct is essential.

```lean
theorem selectedOfShots (rep : T.Represents keys)
    (room : Room (selectedRows Q rows rules) Q (sites a Q))
    (traceOK : TraceReady rows)
    (h : ∀ t, let s := returnSource rows rules (bank a Q) Q t
              s.ShotTransfer (domain a Q) ∧ s.HeadAgreement (domain a Q)) :
    ∃ (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) →
          Half → Half → Tables (domain a Q))
      (u : PoolReadout (installedDraw (selectedRows Q rows rules) Q (sites a Q) b)
        a (sites a Q) (Replicas (selectedRows Q rows rules) Q (sites a Q))),
      PoolBounds (scanInput (returnInput rows rules (bank a Q) Q))
        rules (bank a Q) Q (sites a Q) b (trials a Q) u
```

Apply agreementOfShots at the original rows, rules, bank and Q.
Apply selectedPopulation to rep, room, traceOK and that agreement.
The back table and the readout must be the pair delivered by one
application. This works because returnPrior is universal in the back
table, so it consumes the very table that scannedPopulation produces.
In particular one need not assume a separate readout or transfer a
Room proof across a change of signing data. If starting with ColumnLaw,
instantiate roomOfColumn at scanInput (returnInput rows rules (bank a Q) Q)
to discharge the second argument. Preserve the weaker Room interface.

## Layout

Group the seven NoncePool modules in Scope, Readout, Index, Raw, Fields,
Count, Complete order and the eight NonceTop modules in Step, Coeff,
Leaves, Trace, Kind, Optional, Installed, Population order. Put each
block at the first module with the external prerequisites of the block,
keeping all former paths as one-import forwarders. Top depends on Pool
only through Complete. ReturnChoice imports TopPopulation. Place the
new theorem after agreementOfShots in ReturnRelation. Keep all old
statements and check the original supplier and allowance clients.

The first seven files are 30431 bytes versus 27732 allocated. Their
six later preambles contain 11405 bytes before variable declarations
or inner namespaces. The next eight are 32668 versus 24928 with 12116
later preamble bytes. Thus 63099 versus 52660 becomes about 39578
before extra scopes, forwarders, the witness and new queries. Allowing
3000 for those leaves 10082 below allocation. Count only net measured
changes beyond NonceReceiptFold. Zero change to μG and no time credit.
