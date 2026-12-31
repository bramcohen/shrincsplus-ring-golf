# Seek and scan steps for the synthetic owner

Specialize ReaderPhysicalTraversal2752, sections Seek and Scans,
with the synthetic launch in ReaderPhysicalSynthetic2752. Use
AcrossSmaller at the source bound B. The only continuation still
required by the scan is

~~~lean
def AcrossMatch (D : MenuRelation) (x : Paid) (g : Hash) (h : Height) (a b : MachineState) (B : ℕ) :=
  ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {u v j n k r},
    Held a b u v → MatchCutFor D x A c L u v j n k r →
    rank A c L u j - 40 < B → AcrossWithin x g a b u v (rank A c L u j - 40)
~~~

Parameterize MatchCut and Scanning by D as in BothFor, and use
MenuMoves for the copy under same and scan. Equal limits and end
pointers still give room and openAt. The descent uses the original
two descendRun witnesses and spine.push. Take acrossStatic on the
two runs and rankDescend for the move to the source.

For the leaf test run tipTest twice, move Held and BothFor, and
take menuParams at the original front and LocalSeek.start with
their respective Held frames. Apply mixedTipReturn and rankSame,
recurse at its smaller boundary and prepend the two walks. This
uses the actual bounded probe calculation in place of preview.

For new rows choose the left plan at zero, for paused rows restore
the two Paused proofs and choose at their common k. Book.agree
and Plan.move transport every earlier inequality and the equality
if present. Run fresh or suspended at these plans. Pair the
ordinary walks with the two hashes using OwnerWalkFor.ordinary.
Move BothFor and the spine by the two changes. On exhaustion,
rest.exhausted and the returned PC and pointer give the seek
boundary. Apply AcrossSmaller.walk with balance.empty. On a hit
use the saved cursor from the left rowLink for balance.hit and
retain the two matched rows. Apply AcrossMatch at the original B
with the new rank less forty, then prepend the scan. No match
is assumed to be a new induction boundary. The overhead is 19
for a fresh scan and at most 28 for a paused one. The full case
is SeekingFor.acrossFull. Thus the seek and fresh cases together
reduce AcrossProgress to this one continuation at every B.
