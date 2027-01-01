import Uniform2752InteriorJointBlockNames
import Uniform2752InteriorHistoryOrder

/-! JointPhysicalExclusion2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Law
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
variable {q : ℕ} (k : Fin 3)
open Contacts.BandOrder
variable (a : Bucket q) (r : Ticket) (t : ℕ)
local notation "goalSite" => (Event.path k r).site
local notation "center" => centersAt k a r

def orderTape : Tape (Fin q) where
  pos l := (Event.path k (a l)).site
  dir l := Event.turn (a l)
  follows _ _ := rfl

local notation "A" => orderTape k a

theorem atCenter : centered A goalSite t (center t) :=
  fun _ h => Fin.ext (mem_filter.mp h).2

theorem staysThrough (l : Fin q) (h : l ∈ center t \ exits k a r t 4) :
    ∀ s, t ≤ s → s ≤ t+4 → A.pos l s = goalSite s := by
  obtain ⟨start,stay⟩ := mem_sdiff.mp h
  have all (n : ℕ) (small : n ≤ 4) : l ∈ center (t+n) := by
    induction n with
    | zero => exact start
    | succ n ih =>
      by_contra miss
      exact stay (mem_biUnion.mpr ⟨n,mem_range.mpr small,
        mem_sdiff.mpr ⟨ih (by omega),miss⟩⟩)
  intro s lo hi
  apply atCenter k a r s
  simpa only [Nat.add_sub_of_le lo] using all (s-t) (by omega)

theorem endingArrival (s : ℕ) (lo : t ≤ s) (hi : s < t+4)
    (l : Fin q) (h : l ∈ center (t+4)) :
    A.pos l s = goalSite s ∨ ∃ i, s ≤ i ∧ i < t+4 ∧ l ∈ arrive k a r i := by
  have e := (balance k a r s (t+4-s) (by omega)).1
  rw [Nat.add_sub_of_le hi.le] at e
  have left := mem_union_right (exits k a r s (t+4-s)) h
  rw [← e] at left
  rcases mem_union.mp left with old|new
  · exact Or.inl (atCenter k a r s l old)
  obtain ⟨i,hi',mem⟩ := mem_biUnion.mp new
  have := mem_range.mp hi'
  exact Or.inr ⟨s+i,by omega,by omega,mem⟩

theorem afterExclusion (x : Record (Fin q)) (lo : t ≤ x.date) (hi : x.date ≤ t+12)
    (site : Ordinary A goalSite x.date (A.pos x.label x.date))
    (tie : x.date < t+4 → x.label ∉ arrive k a r x.date)
    (frame : ∀ i, x.date < i → i < t+4 → ∀ l ∈ arrive k a r i,
      Framed A x ⟨l,i,none⟩) : x.label ∉ center (t+4) := by
  refine later_slot (x := x) (atCenter k a r (t+4)) site lo hi rfl rfl ?_
  intro early l hl
  rcases endingArrival k a r t x.date lo early l hl with old|⟨i,h₁,h₂,mem⟩
  · exact Or.inl old
  refine Or.inr ⟨⟨l,i,none⟩,rfl,h₁,h₂,?_,fun lt => frame i lt h₂ l mem⟩
  change x.date = i → x.label ≠ l
  rintro rfl eq
  exact tie early (eq.symm ▸ mem)

#print axioms atCenter
#print axioms staysThrough
#print axioms endingArrival
#print axioms afterExclusion
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
