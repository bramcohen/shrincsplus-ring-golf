import Uniform2754HighSourceOrderedEventOrdWordBridge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur

structure Evidence (a : Input) : Prop where
  standard : a.standard = true
  passes : a.passes = true
  checks : a.checks = true

/-- Only the first date distinguishes the paths. -/
def path (i : Fin 31) (hill : Template) :=
  if i.val == 0 then hill else Template.word false false

def Ready (i : Fin 31) (h : Template) : Prop :=
  Input.standardAt i h = true ∧ Input.prices i h = true ∧ Input.rows i h = true

def Tables : Prop := ∀ (i : Fin 31) (b c : Bool), Ready i (path i (.word b (!b && c)))

variable (ready : Tables)
include ready

theorem all_cases (i : Fin 31) (b c : Bool) :
    let h := path i (.word b (!b && c))
    Evidence ⟨i,h,false,0⟩ ∧ Evidence ⟨i,h,false,6⟩ ∧
    Evidence ⟨i,h,true,0⟩ ∧ Evidence ⟨i,h,true,6⟩ ∧
    Evidence ⟨i,h,true,7⟩ ∧ Evidence ⟨i,h,true,8⟩ ∧ Evidence ⟨i,h,true,9⟩ := by
  intro h
  have hx := ready i b c
  change Ready i h at hx
  unfold Ready at hx
  simp only [Input.standardAt,Input.prices,Input.rows,Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨s0,s1⟩,s2⟩,s3⟩,s4⟩,s5⟩,s6⟩,
    ⟨⟨⟨⟨⟨⟨p0,p1⟩,p2⟩,p3⟩,p4⟩,p5⟩,p6⟩,
    ⟨⟨⟨⟨⟨⟨r0,r1⟩,r2⟩,r3⟩,r4⟩,r5⟩,r6⟩⟩ := hx
  exact ⟨⟨s0,p0,r0⟩,⟨s1,p1,r1⟩,⟨s2,p2,r2⟩,⟨s3,p3,r3⟩,⟨s4,p4,r4⟩,
    ⟨s5,p5,r5⟩,⟨s6,p6,r6⟩⟩

theorem miss_cases (i : Fin 31) (b c busy : Bool) :
    Evidence ⟨i,path i (.word b (!b && c)),false,if busy then 6 else 0⟩ := by
  cases busy
  · exact (all_cases ready i b c).1
  · exact (all_cases ready i b c).2.1

theorem meet_cases (i : Fin 31) (b c : Bool) {n : ℕ} (hn : n = 0 ∨ 6 ≤ n ∧ n ≤ 9) :
    Evidence ⟨i,path i (.word b (!b && c)),true,n⟩ := by
  obtain ⟨_,_,h0,h6,h7,h8,h9⟩ := all_cases ready i b c
  rcases hn with rfl|⟨h,h'⟩
  · exact h0
  interval_cases n <;> assumption

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur
