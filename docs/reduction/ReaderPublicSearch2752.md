# Public query list for a synchronized lower search

W21.156 transcribes NonceUpperAcross2752 on 7cd021ff3. Inside
LogHeap.Logical.Traverse define

~~~lean
def SearchPublic (q : Query) := DirectGate.Direct q ∧ ∀ z, Away z q
def PublicList (qs : List Query) := ∀ q ∈ qs, SearchPublic q
~~~

For a query permitted at addr (judgeIndex l) p, the second field
of permission forces any reported row to be that address. Cases on
l show that a leaf row is impossible for every z. At treePacket use
the low 16 bits as in phaseAllowed to recover tag 0 and kind 1, 9
or 2. It has one block. Physical.word_zero gives the byte, and
classify_of and classifyWords give cls none, including the two
special public-key cases. Apply this to the first tip, its possible
continuation with the actual answer, and each join. As in taggedPrefix
use taggedStep on each earlier state and split the appended trail.
Thus every query up to SeekStop is public.

For each preserved callback use Entry.callbackAllowed and its
digit calculation. The low byte is 4, so DirectGate.offer applies.
Keep this property through frame transitivity on every retry.

Strengthen Together by adjoining PublicList to its returned list.
In the proof of together take the public trail on failure. Adjoin
the singleton callback using the preserved frame at the root.
In the more case append the recursive public list and decrease
by first.smaller as before. The physical and model FinishRun
witnesses are unchanged. The public list begins at the first seek
and excludes the preceding builder requests.
