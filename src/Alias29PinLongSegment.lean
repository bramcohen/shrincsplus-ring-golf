import Alias29PinLongRun
import Alias29ContactsSegment
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Partial
set_option maxHeartbeats 900000
namespace Run
def first8 : Run → ℕ
  | dark => 8
  | initial _ => 0
  | joins i _ | visit i | send i => i

def finalBit8 : Run → ℕ
  | dark => 8
  | initial j | joins _ j => min (j+1) 8
  | visit i | send i => i+1

theorem span8 {r : Run} (h : r.valid8) (d : r ≠ .dark) :
    r.first8 + r.toll ≤ r.finalBit8 ∧ r.first8 < r.finalBit8 ∧ r.finalBit8 ≤ 8 := by
  cases r <;> simp only [first8,finalBit8,valid8,toll,ne_eq,not_true_eq_false] at * <;> omega

theorem definite8 {r : Run} (h : r.valid8) {n : ℕ} (l : r.first8 ≤ n) (u : n < r.finalBit8) :
    r.atSlot n ≠ .silent := by
  cases r <;> simp only [first8,finalBit8,valid8,atSlot] at * <;>
    (try split_ifs) <;> first | decide | omega

theorem arriving8 {r : Run} (h : r.valid8) (t : r.toll=1) :
    (r.atSlot r.first8).arrival = true := by
  cases r <;> simp [toll,first8,atSlot,Event.arrival] at *

end Run
theorem prescribed8 {a w : Path} {n : ℕ} {r : Run} (hr : Models8 a w r)
    (l : r.first8 ≤ n) (u : n < r.finalBit8) :
    a.dir (36+n) = fixedDir (r.atSlot n) (w.dir (36+n)) := by
  have d : r ≠ .dark := by rintro rfl;exact absurd (l.trans_lt u) (lt_irrefl _)
  have e := hr.2 n (u.trans_le (Run.span8 hr.1 d).2.2)
  rw [← e]
  apply determined
  change slot a w 36 n ≠ .silent
  rw [e]
  exact Run.definite8 hr.1 l u

theorem prescribedSite8 {a w : Path} {r : Run} (hr : Models8 a w r) (h : r.toll=1) :
    a.site (36+r.first8) = (requirement (w.site (36+r.first8)) (w.dir (36+r.first8))
      (r.atSlot r.first8)).1 := by
  have d : r ≠ .dark := by rintro rfl;contradiction
  obtain ⟨_,v,u⟩ := Run.span8 hr.1 d
  have e := hr.2 _ (v.trans_le u)
  have k := Run.arriving8 hr.1 h
  rw [← e] at k ⊢
  exact congrArg Prod.fst (forced k)
#print axioms prescribedSite8
#print axioms prescribed8
end Short2755.Primary.RootGame.Alias29.Reentry
