import Uniform2752InteriorParamSites

/-! A label can enter and leave within one block but cannot arrive twice. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Helpers
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)

def centersAt (t : ℕ) := univ.filter fun i => site k (a i) t = site k r t
def arrive (t : ℕ) := univ.filter fun i => ArrivesAt k r (a i) t
def leave (t : ℕ) := centersAt k a r t \ centersAt k a r (t+1)
def arrivals (t n : ℕ) := (range n).biUnion fun j => arrive k a r (t+j)
def exits (t n : ℕ) := (range n).biUnion fun j => leave k a r (t+j)

theorem enter (t : ℕ) :
    arrive k a r t = centersAt k a r (t+1) \ centersAt k a r t := by
  ext i
  simp [arrive,centersAt,arrival_iff]

theorem fresh (t n : ℕ) (small : n ≤ 10) :
    Disjoint (centersAt k a r t ∪ arrivals k a r t n) (arrive k a r (t+n)) := by
  refine disjoint_left.mpr fun i prior next => ?_
  have hit := (mem_filter.mp next).2
  rcases mem_union.mp prior with start|later
  · exact noArrival (s := t+n) (mem_filter.mp start).2 (by omega) (by omega) hit
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp later
  have lt := mem_range.mp hj
  exact noArrival (s := t+n) (arrival_iff.mp (mem_filter.mp h).2).1 (by omega) (by omega) hit

theorem balance (t n : ℕ) (small : n ≤ 11) :
    centersAt k a r t ∪ arrivals k a r t n = exits k a r t n ∪ centersAt k a r (t+n) ∧
    Disjoint (exits k a r t n) (centersAt k a r (t+n)) ∧
    Disjoint (centersAt k a r t) (arrivals k a r t n) := by
  induction n with
  | zero => simp [arrivals,exits]
  | succ n ih =>
    obtain ⟨prev,separate,old⟩ := ih (by omega)
    have new := fresh k a r t n (by omega)
    have au : arrivals k a r t (n+1) = arrive k a r (t+n) ∪ arrivals k a r t n := by
      simp only [arrivals,range_add_one,biUnion_insert]
    have eu : exits k a r t (n+1) = leave k a r (t+n) ∪ exits k a r t n := by
      simp only [exits,range_add_one,biUnion_insert]
    rw [au,eu,Nat.add_succ]
    refine ⟨?_,?_,?_⟩
    · rw [enter,union_left_comm,prev]
      ext i
      simp only [leave,mem_union,mem_sdiff]
      tauto
    · rw [prev,enter] at new
      refine disjoint_left.mpr fun i h live => ?_
      rcases mem_union.mp h with last|past
      · exact (mem_sdiff.mp last).2 live
      exact disjoint_left.mp new (mem_union_left _ past)
        (mem_sdiff.mpr ⟨live,disjoint_left.mp separate past⟩)
    · refine disjoint_left.mpr fun i start h => ?_
      rcases mem_union.mp h with last|past
      · exact disjoint_left.mp new (mem_union_left _ start) last
      exact disjoint_left.mp old start past

theorem counts (t : ℕ) :
    (centersAt k a r t).card + (arrivals k a r t 4).card =
      (exits k a r t 4).card + (centersAt k a r (t+4)).card := by
  obtain ⟨eq,out,inc⟩ := balance k a r t 4 (by decide)
  rw [← card_union_of_disjoint inc,eq,card_union_of_disjoint out]

theorem splitExits (t n : ℕ) (small : n ≤ 11) :
    Disjoint (exits k a r t n) (leave k a r (t+n)) :=
  disjoint_left.mpr fun _ old last =>
    disjoint_left.mp (balance k a r t n small).2.1 old (mem_sdiff.mp last).1

#print axioms enter
#print axioms fresh
#print axioms balance
#print axioms counts
#print axioms splitExits
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
