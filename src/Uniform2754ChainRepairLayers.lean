import Uniform2754ChainRepairRoles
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
open PhysicalRanks Paired
variable {A : Finset (Fin n)} {a : Fin n → Contacts.Path} {v : DrawRanks n} {r : Fin n → Run}
    {q z : ℕ} {Y : Wide.Repair.Offer (Fin n)}

def runList4 : Finset Run :=
  ((range 5).image Run.initial ∪ (range 4).image Run.visit ∪
      (range 4).image Run.send ∪ ((range 4) ×ˢ (range 5)).image (fun x => Run.joins x.1 x.2)).filter
    Run.valid

theorem listed4 {j : Run} (h : j.valid) (e : j≠.dark) : j∈runList4 := by
  refine mem_filter.mpr ⟨?_,h⟩
  cases j <;> simp [Run.valid] at * <;> omega

def traces (A : Finset (Fin n)) :=
  Fintype.piFinset fun i => if i∈A then runList4 else {.dark}

def first (r : Fin n → Run) := univ.filter fun i => ((r i).atSlot 0).central=true
def final (r : Fin n → Run) := univ.filter fun i => ((r i).atSlot 3).live=true
def realizes (r : Fin n → Run) (a : Fin n → Contacts.Path) (w : Contacts.Path) (s : ℕ)
    (A : Finset (Fin n)) := ∀ i∈A,Models (a i) w s (r i)
def holes (s : ℕ) (v : DrawRanks n) (A : Finset (Fin n)) (r : Fin n → Run) :=
  ([0,1,2,3] : List (Fin 4)).filter fun d =>
    decide (¬∃ i∈A,digit v.1 (s+d.val) <
      ((r i).atSlot d.val).bid (digit v.1 (s+d.val)) (digit (v.2 i) (s+d.val)))

theorem models4 (h : A ⊆ Wide.busy a w s) : ∃ r∈traces A,realizes r a w s A := by
  choose f g using fun i => classify (a i) w s
  refine ⟨fun i => if i∈A then f i else .dark,Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro i
    by_cases d : i∈A
    · simp only [if_pos d]
      exact listed4 (g i).1 fun e => (mem_filter.mp (h d)).2 (e ▸ g i)
    simp [d]
  intro i hi
  simp only [if_pos hi]
  exact g i

theorem holes_eq (m : realizes r a w s A) : missed a w v A s = holes s v A r := by
  have seen (d : Fin 4) : heard a w v A (s+d.val) ↔ ∃ i∈A,digit v.1 (s+d.val) <
      ((r i).atSlot d.val).bid (digit v.1 (s+d.val)) (digit (v.2 i) (s+d.val)) := by
    unfold heard
    apply exists_congr
    intro i
    refine and_congr_right fun h => ?_
    have e : Reentry.event (a i) w (s+d.val)=(r i).atSlot d.val := (m i h).2 _ d.isLt
    rw [sends,e]
  simp only [missed,holes,seen]

theorem keysets (p : r∈traces A) (m : realizes r a w s A) :
    central a w s A=first r ∧ central a w (s+4) A=final r := by
  have off (i : Fin n) (h : i∉A) : r i=.dark := by
    simpa only [if_neg h, mem_singleton] using Fintype.mem_piFinset.mp p i
  constructor
  · ext i
    simp only [central,first,mem_filter,mem_univ,true_and]
    by_cases h : i∈A
    · rw [and_iff_right h,←(m i h).2 0 (by decide)]
      exact (sameCenter _ _ _ 0).symm
    simp [off i h,h,Run.atSlot,Reentry.Event.central]
  ext i
  simp only [central,final,mem_filter,mem_univ,true_and]
  by_cases h : i∈A
  · rw [and_iff_right h,←(m i h).2 3 (by decide),carry]
    exact (sameCenter _ _ _ 4).symm
  simp [off i h,h,Run.atSlot,Reentry.Event.live]
#print axioms models4
#print axioms holes_eq
#print axioms keysets
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

