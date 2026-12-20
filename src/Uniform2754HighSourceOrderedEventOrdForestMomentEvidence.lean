import Uniform2754HighSourceOrderedEventOrdForestMomentChecks
import Uniform2754HighSourceOrderedEventOrdForestMomentFees

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment

structure Evidence (a : Input) : Prop where
  standard : a.standard = true
  passes : a.passes = true
  checks : a.checks = true

def standardAt (i : Fin 15) :=
  Input.standard ⟨i,false,0⟩ && Input.standard ⟨i,false,6⟩ &&
  Input.standard ⟨i,true,0⟩ && Input.standard ⟨i,true,6⟩ &&
  Input.standard ⟨i,true,7⟩ && Input.standard ⟨i,true,8⟩ && Input.standard ⟨i,true,9⟩

set_option maxHeartbeats 4000000 in
theorem standard_all : ∀ i : Fin 15, standardAt i = true := by decide +kernel

theorem all_cases (i : Fin 15) :
    Evidence ⟨i,false,0⟩ ∧ Evidence ⟨i,false,6⟩ ∧
    Evidence ⟨i,true,0⟩ ∧ Evidence ⟨i,true,6⟩ ∧
    Evidence ⟨i,true,7⟩ ∧ Evidence ⟨i,true,8⟩ ∧ Evidence ⟨i,true,9⟩ := by
  have hs := standard_all i
  have hv := Input.verified_all i
  simp only [standardAt,Bool.and_eq_true] at hs
  simp only [Input.verified,Input.valid,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨s0,s1⟩,s2⟩,s3⟩,s4⟩,s5⟩,s6⟩ := hs
  obtain ⟨⟨⟨⟨⟨⟨v0,v1⟩,v2⟩,v3⟩,v4⟩,v5⟩,v6⟩ := hv
  exact ⟨⟨s0,v0.1,v0.2⟩,⟨s1,v1.1,v1.2⟩,⟨s2,v2.1,v2.2⟩,⟨s3,v3.1,v3.2⟩,
    ⟨s4,v4.1,v4.2⟩,⟨s5,v5.1,v5.2⟩,⟨s6,v6.1,v6.2⟩⟩

theorem miss_cases (i : Fin 15) (busy : Bool) :
    Evidence ⟨i,false,if busy then 6 else 0⟩ := by
  cases busy
  · exact (all_cases i).1
  · exact (all_cases i).2.1

theorem meet_cases (i : Fin 15) {n : ℕ} (hn : n = 0 ∨ 6 ≤ n ∧ n ≤ 9) :
    Evidence ⟨i,true,n⟩ := by
  obtain ⟨_,_,h0,h6,h7,h8,h9⟩ := all_cases i
  rcases hn with rfl|⟨h,h'⟩
  · exact h0
  interval_cases n <;> assumption

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
