# Transporting two different menu relations

This transcribes the separate-bank substitution in
ReaderPhysicalSynthetic2752 at eac0ad2db and ReaderPhysicalTraversal2752
at 62e02bb5d. Use a relation D : Height → MachineState → MachineState → Prop
and one transport rule in A5.Live.

~~~lean
class MenuMoves (D : Height → MachineState → MachineState → Prop) : Prop where
  move : ∀ {h s t u v}, D h s t → KeptCopy s u → KeptCopy t v → D h u v
~~~

MenuData.move supplies the old instance. For fixed initial states
a,b the relation fun h s t => MixedData h a b s t has the same rule
by MixedData.move. Thread D through ContextFor, BothFor, SeekingFor
and NewRowFor. Preserve the old names as abbreviations at MenuData.
The relation is fixed throughout a traversal. No universal transport
of the joint label equation is assumed.

In ContextFor.off move the descriptors as before and apply MenuMoves
to the two copyOff proofs. In ContextFor.reach use induction on Reach.
Start with the given context. On a next step apply off for the scan,
then move the descriptors by callback and D by the two copyAnswer
proofs. In ContextFor.empty use off at the scan and again for the
advanced cursors. All three steps are independent of which bank
was read. The same applies to BothFor.scan by the two scanCopy
proofs. A tip that actually reads the operands must still supply
its own comparison, as in NonceMixedRoot2752.

At the mixed initial seek apply the first projection of Front.vacant
and the first component of mixedReady. Cache.empty uses the two
SearchStart proofs. Use the original front and OrdinaryRows on the
left for Origins.empty. Use mixedInitial for frames and the directory,
mixedDescriptors with mixedData for the new context, the two ready
controls and their twin equations, and the left fresh counter.
Both root pointers are framePtr 1 by vacancy. The common width bound and
initialResting complete SeekingFor at one.
