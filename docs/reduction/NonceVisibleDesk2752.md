# A desk for the realized ordinary replies (R.12.2 support)

Work in ReaderService. Fix a family C indexed by copies i. Each copy
supplies a tag b, a tree, a schema S with Empty coordinates, a suffix
tape d : Tp n, a posterior digest table H and posterior lookup o.
The direct instance uses eligible members with MemberTab, compiled
directRows d₀ hb at Q, the schema of the prepared menu layer, the
compiled tree and n = Q - 6. Take arbitrary suffixes or restrict to a
specified nonempty family of supported member and suffix pairs. A copy
may carry extra indices including its prefix and initial slot. No
representative of an empty member type is needed. Fix also a selector
fib per tag and arbitrary bids. These are parameters before choosing
the desk. The visible history E is es.map (annotate o).

Define sign and read occurrences by existence of j < n with
Run (S.service d) tree Desk.labels j at Raw.sign m k or Raw.ask q k
with history es. At an ask require cached q es = none for a fresh
occurrence. Use v = fun _ => none throughout since every view on
Empty × Coord is equal. The desired signature is S.sign es m v.
For direct rows this is Signing.issue with rows d₀.catalog u and
selector none by reduction, including both absent cases. The desired
read y is (S.rule es q v).getD (tapeAt d es). This is the actual
paid fallback, with offset four on Panel.suffix, by Panel.current_at.
For the direct layer use the installed lookup for the desired value
only. A posterior lookup, including none, indexes the desk.

Theorem realizable_iff. There exists one desk per tag with the
specified selector and bids reproducing the signs and fresh answers
on these occurrences through panel.schemaAt H o and the same suffix
if and only if the following four tests hold.

* At every (b,E,m,o m) the set of desired optional signatures is
  subsingleton.
* At every (b,E,q) of fresh nonpadding unframed reads, either the
  desired words are subsingleton or all equal their own fallback.
* At a fresh padding read the desired words are subsingleton per b
  across histories. The query is unframed by padding_unframed.
* At every fresh frame l the desired word is fib b (l,H l).

Proof. Collect sign, ordinary read and padding occurrences as
relations at the displayed keys. For a subsingleton relation choose
its value if inhabited and a specified default otherwise. This
selector works by uniqueness. Conversely evaluating a selector twice
proves uniqueness. For a relation on pairs (fallback,desired), choose
none if every pair is diagonal. Otherwise the first test on words
supplies a single desired word by the preceding argument with default
zero. Use some of this word. Conversely split the common option.
The some case forces all desired words equal and the none case forces
diagonality. Thus any empty word fibre can use none. Combine the three
selectors as Desk.payload, partialWord and back, using none for the
unused signature default and zero for unused padding. Desk.sign_history
and answer_history reduce the annotated indices. Split schemaAt.rule
on frame, then padding, and apply exactly the corresponding test.
Reversing these evaluations gives necessity with the same indices.

Theorem run_eq_on. A realizing desk gives equality of Run at every
j ≤ n. Induct on j from the common initial state. Rewrite the
predecessor state to the ordinary run and split its tree. At done
the steps agree. At sign both merges agree since the coordinate
type is empty. All views are equal to v, so the occurrence equation
gives the same optional signature and the same prepended issue.
At ask the merges again agree. For a cached word the common history
returns that word independently of both services. Otherwise the fresh
equation supplies the same word. The continuations and prepended read
events consequently agree. This handles repeats also for padding.

These are criteria for a fixed family, not a proof of consistency of
the intended producer. Two occurrences with identical visible sign
key and desired replies none and some z violate the first test.
Conversely two desired words 0 and 1 with respective fallbacks 0
and 1 at one ordinary key pass the second test. PaidBase supplies
upper facts but does not constrain these signature or read fibres.
Tag support, the actual observation correspondence and the four
tests for the producer remain separate obligations.
