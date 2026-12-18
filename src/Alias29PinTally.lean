import Alias29ContactsPhysical
import Alias29PinTNumbers
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
theorem rankT : (∑ i : Rank, ∑ j : Rank, terminalHits i.1 j.1) = 34070 := by
  rw [← terminalTotal]
  simp_rw [← sumTotal,Fintype.sum_sigma]
  simp
theorem bitT (x y : Site) (u v b : Bool) (i j : Rank) :
    (∑ c : Bool, if GuardT (realize x (b,c,i)) (realize y (u,v,j)) then 1 else 0) ≤
      terminalHits i.1 j.1 := by
  have d := distinct (step x b)
  simp only [Fintype.sum_bool, GuardT, End.leaf, End.mid, End.sib,realize,word,
    Bool.not_true,Bool.not_false,terminalHits]
  split_ifs <;> first | omega | grind
theorem doubleFirst {x : Site} {b c u v : Bool}
    (p : step (step x b) c = step (step x u) v) : b=u := by
  have h := twiceStep x b c
  rw [p] at h
  have g := twiceStep x u v
  unfold Geometry.same at h g
  cases b <;> cases u <;> cases c <;> cases v <;> simp_all <;> omega
theorem bitsT (x y : Site) (u v : Bool) (i j : Rank) :
    (∑ b : Bool, ∑ c : Bool, if GuardT (realize x (b,c,i)) (realize y (u,v,j)) then 1 else 0) ≤
      terminalHits i.1 j.1 := by
  by_cases e : ∃ b c, step (step x b) c = step (step y u) v
  · obtain ⟨b,c,p⟩ := e
    rw [sum_eq_single b]
    · exact bitT ..
    · intro k _ ne
      apply sum_eq_zero
      intro l _
      rw [if_neg]
      rintro (⟨q,_⟩|⟨q,_⟩)
      all_goals exact ne (doubleFirst (q.trans p.symm))
    · simp
  · have f (b c : Bool) : ¬GuardT (realize x (b,c,i)) (realize y (u,v,j)) := by
      rintro (⟨q,_⟩|⟨q,_⟩)
      · exact e ⟨b,c,q⟩
      · exact e ⟨b,!c,q⟩
    simp [f]
#print axioms rankT
#print axioms bitT
#print axioms bitsT
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
