# Launch target from the saved label

W21.161 specializes the last rewrite in ReaderUpperAcross2752 §8
(audited in NonceTopAudit2752) at ac5b077bb. Within paidComparisons,
after obtaining c : l.PaidCells r, use

~~~lean
  have target : l.mid.getMem 0x18f0 = r.mid.getMem 0x18f0 := by
    rw [l.launch.top.target,r.launch.top.target,c.top.2]
~~~

Here the existing second conjunct of PaidCells.top identifies both labels.
SignHT3Path.Output.target takes the same word of their residues modulo
55304. Drop the separate target field. This step still requires comparison
of the saved labels themselves.
