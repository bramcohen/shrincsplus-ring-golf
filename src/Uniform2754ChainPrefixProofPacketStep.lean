import Uniform2754ChainPrefixProofPacketBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {n u b : ℕ} {A : Deck}


structure Sheet where
  kept : Schedule
  other : Reserve

def lift (S : Sheet) : Packed.Page := ⟨detailTable S.kept,poolTable S.other⟩
def boosted (S : Sheet) : Sheet := {S with kept := fun i w => S.kept i (Badges.boost w)}

def useFine (u b n bits : ℕ) (A : Deck) (w : Window) (i : Bool) (Q : Schedule) (cut : ℕ) :=
  if w.k+w.x+w.y+w.z ≤ n then retained u b n bits A w i Q cut
  else Packed.low u b n w i false (detailTable Q) cut

def usePool (u b n bits : ℕ) (A : Deck) (k r : ℕ) (i : Bool) (P : Reserve) (cut : ℕ) :=
  if k+r ≤ n then fallback u b n bits A k r i P cut
  else Packed.high u b n k r i false (poolTable P) cut

theorem useFineEq (hd : 0 < den u b) (ok : Agrees A n u b)
    (bits : ℕ) (w : Window) (i j : Bool) (Q : Schedule) (cut : ℕ) :
    Packed.low u b n w i j (detailTable Q) cut = useFine u b n bits A w i Q cut := by
  unfold useFine
  split
  · exact retainedEq hd ok bits w i j Q cut (by assumption)
  unfold Packed.low
  simp only [exactFine u b n _ _ w.k w i _ Q le_rfl]

theorem usePoolEq (hd : 0 < den u b) (ok : Agrees A n u b)
    (bits k r : ℕ) (i j : Bool) (P : Reserve) (cut : ℕ) :
    Packed.high u b n k r i j (poolTable P) cut = usePool u b n bits A k r i P cut := by
  unfold usePool
  split
  · exact fallbackEq hd ok bits k r i j P cut (by assumption)
  unfold Packed.high
  simp only [exactPool u b n k r _ _ k i _ P le_rfl]

abbrev Switches := ℕ → Bool → Window → ℕ
def choices (C : Switches) : Coarse.Cuts := fun a i _ w => C a i w
def nextSheet (u b n bits : ℕ) (A : Deck) (C : Switches) (S : Sheet) : Sheet where
  kept := fun i w =>
    let cut := C b i w
    Packed.upward (useFine u b n bits A w i S.kept cut +
      usePool u b n bits A w.k (w.x+w.y+w.z) i S.other cut) (Packed.scale u b n 1)
  other := fun i k r => Packed.upward (usePool u b n bits A k r i S.other 0) (Packed.scale u b n 1)

theorem packetStep (hd : 0 < den u b) (ok : Agrees A n u b)
    (bits : ℕ) (C : Switches) (S : Sheet) :
    Packed.step u n (choices C) b (lift S) = lift (nextSheet u b n bits A C S) := by
  simp only [Packed.step,lift,nextSheet,choices,useFineEq hd ok bits,usePoolEq hd ok bits]
  rfl

#print axioms packetStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
