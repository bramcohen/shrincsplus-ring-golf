import Uniform2754ChainRepairMove
import Uniform2754ChainRepairRoster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {A : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {S : Fin n → Finset Seed}
    {Y : Wide.Repair.Offer (Fin n)} {v : DrawRanks n} {q z : ℕ}

def billStep (s : ℕ) (c : Fin n → Credit) (r : Fin n → Run) (Y : Wide.Repair.Offer (Fin n)) :=
  fun i => Credit.move s (c i) (r i) (booked Y i)
def blankBill (n : ℕ) := fun _ : Fin n => Credit.fresh

theorem initialStep (m : r∈traces A) (l : s=28 ∨ s=32) :
    ∀ i,Credit.holds w (s+4) (sieve S (gate w s A Y r) i) (billStep s (blankBill n) r Y i) := by
  intro i
  obtain ⟨u,e⟩ := traced (i:=i) m
  unfold billStep Credit.move
  split
  · rename_i a
    exact Credit.fromFree u a (by omega) (fun _ h => (mem_filter.mp h).2.1 (e.mp a))
  split
  · trivial
  rename_i t b
  exact Credit.asPin (c:=.fresh) trivial (by omega) (by omega) rfl t
    (fun _ h => (mem_filter.mp h).2.2 _ (bookedSome b))

theorem lastStep {c : Fin n → Credit}
    (h : ∀ i,Credit.holds w 32 (S i) (c i)) (b : ∀ i,(c i).recent)
    (k : ∀ i,(c i).hot=((r i).atSlot 0).central) (m : r∈traces A) :
    ∀ i,Credit.holds w 36 (sieve S (gate w 32 A Y r) i) (billStep 32 c r Y i) := by
  intro i
  obtain ⟨u,e⟩ := traced (i:=i) m
  have a := Credit.shrink (h i) (show sieve S (gate w 32 A Y r) i ⊆ S i from filter_subset _ _)
  unfold billStep Credit.move
  split
  · rename_i l
    exact Credit.directNext a (b i) (k i) l u (fun _ h => (mem_filter.mp h).2.1 (e.mp l))
  rename_i off
  have g : (c i).hot=false := by rw [k,not_not.mp off];rfl
  split
  · exact Credit.heldLater a g
  rename_i t b
  exact Credit.asPin a (by decide) (by decide) g t
    (fun _ h => (mem_filter.mp h).2.2 _ (bookedSome b))

theorem billFresh {c : Fin n → Credit} (m : r∈traces A)
    (u : billStep s c r Y i=.fresh) : c i=.fresh ∧ i∉A ∪ marksOf Y := by
  unfold billStep Credit.move Credit.done at u
  split at u
  · split at u <;> contradiction
  rename_i h
  split at u
  · rename_i v
    exact ⟨u,fun j => (mem_union.mp j).elim (fun a => h ((traced m).2.mpr a)) (bookedNone v)⟩
  contradiction
#print axioms initialStep
#print axioms lastStep
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

