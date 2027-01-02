# Source slots before rebasing

W21.166, ReaderUpperAcross2752 §§7–8 at 38f69f360. In SignerHeap with
Signer.SaveTop.source and Signer.Scan.SavedPath use

~~~lean
theorem selectedData {x : Paid} {d w : MachineState} {a : Tree × Tree}
    (launch : Launch x d w)
    (got : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a) :
    ∃ t, atPair t a ∧ SavedPath.Data t d

theorem commonSource {s t : MachineState} {a : Tree × Tree}
    (left : atPair s a) (right : atPair t a)
    (i : ℕ) (lo : 2 ≤ i) (hi : i < 824) :
    ∃ b, atTree s i (source s i) b ∧ atTree t i (source t i) b
~~~

Use selectedTop and the existing HT3Walk.sameCopy on the two
Returned.boot paths and the launch copy. This composes the copied
words via the common boot state exactly as in §7. For commonSource,
use strong induction on i, starting at 2 and 3 with the root registers.
For i at least 4 apply the hypothesis at i/2. The lower bound of the
low constructor contradicts i/2 < 412. In the up case select the
same child in both states by i%2. The recursive source equation supplies
its pointer in each memory. No child link of a rebased copy is used.
