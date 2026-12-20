import Uniform2754HighSourceOrderedEventOrdRecurBills
import Uniform2754HighSourceOrderedEventOrdRecurRows
import Uniform2754HighSourceOrderedEventOrdRecurBasic

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur

structure Evidence (a : Input) : Prop where
  standard : a.standard = true
  passes : a.passes = true
  checks : a.checks = true

/-- Only the first date distinguishes the paths. -/
def path (i : Fin 31) (hill : Bool) := decide (i = 0) && hill

theorem all_cases (i : Fin 31) (hill : Bool) :
    let h := path i hill
    Evidence ⟨i,h,false,0⟩ ∧ Evidence ⟨i,h,false,6⟩ ∧
    Evidence ⟨i,h,true,0⟩ ∧ Evidence ⟨i,h,true,6⟩ ∧
    Evidence ⟨i,h,true,7⟩ ∧ Evidence ⟨i,h,true,8⟩ ∧ Evidence ⟨i,h,true,9⟩ := by
  intro h
  have hx : Input.standardAt i h = true ∧ Input.prices i h = true ∧ Input.rows i h = true := by
    by_cases he : h = true
    · rw [he]
      have hi : i = 0 := of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _) he).1
      rw [hi]
      exact ⟨Input.standard_hill,Input.prices31,Input.rows31⟩
    · rw [Bool.eq_false_iff.mpr he]
      exact ⟨Input.standard_all i,Input.prices_all i,Input.rows_all i⟩
  simp only [Input.standardAt,Input.prices,Input.rows,Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨s0,s1⟩,s2⟩,s3⟩,s4⟩,s5⟩,s6⟩,
    ⟨⟨⟨⟨⟨⟨p0,p1⟩,p2⟩,p3⟩,p4⟩,p5⟩,p6⟩,
    ⟨⟨⟨⟨⟨⟨r0,r1⟩,r2⟩,r3⟩,r4⟩,r5⟩,r6⟩⟩ := hx
  exact ⟨⟨s0,p0,r0⟩,⟨s1,p1,r1⟩,⟨s2,p2,r2⟩,⟨s3,p3,r3⟩,⟨s4,p4,r4⟩,
    ⟨s5,p5,r5⟩,⟨s6,p6,r6⟩⟩

theorem miss_cases (i : Fin 31) (hill busy : Bool) :
    Evidence ⟨i,path i hill,false,if busy then 6 else 0⟩ := by
  cases busy
  · exact (all_cases i hill).1
  · exact (all_cases i hill).2.1

theorem meet_cases (i : Fin 31) (hill : Bool) {n : ℕ} (hn : n = 0 ∨ 6 ≤ n ∧ n ≤ 9) :
    Evidence ⟨i,path i hill,true,n⟩ := by
  obtain ⟨_,_,h0,h6,h7,h8,h9⟩ := all_cases i hill
  rcases hn with rfl|⟨h,h'⟩
  · exact h0
  interval_cases n <;> assumption

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur
