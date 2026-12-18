import Uniform2754ChainOrderedProofNativeInteger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census


abbrev Grid := List (List (List ℕ))

def array3 (m a : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : Grid :=
  (List.range (m+1)).map fun d =>
    (List.range (a+1)).map fun c =>
      (List.range (a-c+1)).map (F d c)

def entry3 (A : Grid) (d c r : ℕ) := (((A[d]?).getD [])[c]?.getD [])[r]?.getD 0

private theorem fetch {α : Type} (x : α) (f : ℕ → α) {d n : ℕ} (h : d<n) :
    (((List.range n).map f)[d]?).getD x = f d := by
  simp [List.getElem?_eq_getElem,h]

theorem getArray3 (F : ℕ → ℕ → ℕ → ℕ) {m a d c r : ℕ} (hd : d ≤ m) (hr : c+r ≤ a) :
    entry3 (array3 m a F) d c r = F d c r := by
  unfold array3 entry3
  rw [fetch _ _ (show d < m+1 by omega),fetch _ _ (show c < a+1 by omega),
    fetch _ _ (show r < a-c+1 by omega)]

def replay (T : ℕ → ℕ → ℕ) (m : ℕ) : List Tick → ℕ → Grid
  | [],a => array3 m a (fun d c r => if d=0 then T c r else 0)
  | t::L,a => array3 m a (tickStep t (entry3 (replay T m L (a+1))))

theorem replayEq (T : ℕ → ℕ → ℕ) (L : List Tick) {m a d c r : ℕ} (hd : d ≤ m) (hr : c+r ≤ a) :
    entry3 (replay T m L a) d c r = tickRun T L d c r := by
  induction L generalizing a d c r with
  | nil => rw [replay,getArray3 _ hd hr]; rfl
  | cons t L ih =>
    rw [replay,getArray3 _ hd hr]
    change tickStep _ _ _ _ _ = tickStep t (tickRun T L) d c r
    unfold tickStep
    rw [ih hd (by omega),ih hd (by omega),ih hd (by omega),ih (show d-1 ≤ m by omega) (by omega)]

theorem quoteReplay (u v : ℕ) (k : Fin 3) (p : Fin 44) (s m : ℕ) (tag : Paired.Status → Group)
    (L : List Group) :
    chargeNat u v k p s m tag L =
      entry3 (replay (fun c r => ⌈(v:ℚ)*coefficient p m c r⌉₊) m
        (L.map (tick u ∘ ceilingRates k p.val s m tag)) 0) m 0 0 :=
  (replayEq _ _ le_rfl le_rfl).symm
#print axioms quoteReplay
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
