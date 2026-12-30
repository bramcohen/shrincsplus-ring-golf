# Installed ordinary reader at 2752

## The two zeros and the strict grant

Work in Population.Nonce.Installed. For a physical position x, site i and
bit b put childZero x i b at position x, row 2, site Bottom.child i b
(with the input widened to Fin 2049), degree zero. Set locator x i to
the false and true children in that order. Bottom.row_two gives
2*i+b without wrap. This is the pair consumed by Bottom.fromDraw.

Use the digest point P₀ and the ordinary hash h on the tag-3 message
packet of each issued signature. Write tickets P₀ h es p for the set
of b such that some Event.issue m (some sig) belongs to es and

    Draw2754P.read P₀ (h (Issued.SplitSalt.ask m
      (Signer.IssueWire.wire.salt sig))).toFin = (p,b).

Here p has type FitsCert.P. There is no ticket at an empty reply.
For a profile k : P → Fin 3 and caps A : ℕ → ℕ, define
available P₀ h k A es l by deciding the proposition

    ∃ p, l.1 = widen (packed p) ∧ ∃ n,
      Grant (k p) (fun t : ↥(tickets P₀ h es p) => t.val) A n
        l.2.1.val l.2.2.1 l.2.2.2.val.

Thus release means membership at some finite closure stage. Every
release gives Mem by Grant.sound. Every Grant needs an inhabitant of
its ticket index type. Induct on n with all location fields generalized.
Zero is false. At a successor take the witness in either initial rule,
recurse on the old or higher degree in either propagation rule, and
recurse on the left premise in a join. This proves

    theorem grantTicket {H : Type} {k : Fin 3} {a : H → Ticket}
        {A : ℕ → ℕ} {n j e : ℕ} {i : Site}
        (g : Grant k a A n j i e) : Nonempty H

At the first inactive place use the following statement.

    theorem unavailable (w : Trial K) {p : P} {j i : ℕ}
        (first : w.First j p) (le : i ≤ j)
        (k : P → Fin 3) (A : ℕ → ℕ) (l : Loc)
        (pos : l.1 = widen (packed p)) :
        available w.P w.h k A (Run w.p w.tree w.x i).1.2 l ≠ true

Indeed position_inj identifies the existential place with p. The ticket
obtained above has an issue witness. noPriorIssue at i identifies the
issued signature and excludes p, contradicting the first projection
of its digest equality. Applying this to the left child at each packet
gives the hidden field, independently of the two input labels.

    theorem hidden (w : Trial K) (G : ReaderGateP CappedWriter.size K V)
        (d : Tp w.N) (service : w.p = (schema G.Δ).service d)
        (k : P → Fin 3) (A : ℕ → ℕ)
        (rel : G.zavail = available w.P w.h k A)
        (layout : ∀ r : Ring, isQuarter r → G.Q.zeros r = locator r.p r.site)
        {p : P} {j i : ℕ} (first : w.First j p) (le : i ≤ j) (z : Zeros p) :
        ¬ releasedAt G w.x w.tree d p z i

For use on a refilled gate, equality of the two hashes on tag-3
packets alone suffices to transport available. Prove equality of the
ticket sets by extensionality, then rewrite the dependent Grant index.
The earlier signing service still needs the relation of these digest
answers to successful panel openings to transport releases to the
final gathered set. This lemma addresses the strict past at the mark.

ReaderInstalledGrant2752 transcribes the locator, ticket predicate,
closure and exclusion up to the first inactive sign.
