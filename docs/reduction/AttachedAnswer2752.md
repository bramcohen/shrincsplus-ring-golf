# Upper answers and table words at one ordinary member

Use the namespace and opens of ReaderInstalledSource2752 and
ReaderGateDisj2752 at 1af747d8e. This specializes §9.6–7 without
requiring a witness of gate selection or a physical execution.

```lean
variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}

theorem Attached.upper_cell (a : Attached d S h sk G) (q : Query)
    (hq : q ∈ (d.upper h).cells) :
    ((d.upper h).Presc q → G.T q = h q) ∧
    ∀ es v, G.Δ.other es q v = (d.upper h).ans es q

theorem Attached.upper_pair {sk' : SecretKey}
    {H : ReaderGateP CappedWriter.size Empty V}
    (a : Attached d S h sk G) (b : Attached d S h sk' H) (q : Query)
    (hq : q ∈ (d.upper h).cells) :
    ((d.upper h).Presc q → G.T q = H.T q) ∧
    ∀ es v w, G.Δ.other es q v = H.Δ.other es q w
```

Rewrite the family in the table word law of G.place with a.families.
Family 3 of d.four S h decodes q to the subtype element with value q
and proof hq by the positive branch of the dependent conditional.
Thus gateAt_of_decode with d.disjoint selects that cell. Apply the
rewritten table word law to that selection and the prescription proof.
The word is h q by Menu.rawUpper and the cells update in upperData.
For the second claim about G rewrite G.ho, a.families and gateOther
using the same selection. The answer of upper ignores the view and is
the stated ans even when the word is unavailable. Compose the two cell
lemmas through h q and through that answer respectively. The same
history matters because availability may depend on it. No identification
of the two secret keys or the free parts of their tables is used.
