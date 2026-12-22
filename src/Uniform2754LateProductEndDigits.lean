import Uniform2754LateProductEndData
namespace Uniform2754.LateProduct
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 80000000
set_option Elab.async false

def validateH (c : Nat) (i o : Bool) (e : Nat) :=
  (List.range (29-e)).all fun k => fastH c k e 0 i o == H c k e 0 i o

theorem checkEnd0 : (List.range 29).all (validateH 0 false false) = true := by
  decide +kernel

theorem checkEnd1 : (List.range 29).all (validateH 0 false true) = true := by
  decide +kernel

theorem checkEnd2 : (List.range 29).all (validateH 0 true false) = true := by
  decide +kernel

theorem checkEnd3 : (List.range 29).all (validateH 0 true true) = true := by
  decide +kernel

theorem checkEnd4 : (List.range 29).all (validateH 1 false false) = true := by
  decide +kernel

theorem checkEnd5 : (List.range 29).all (validateH 1 false true) = true := by
  decide +kernel

theorem checkEnd6 : (List.range 29).all (validateH 1 true false) = true := by
  decide +kernel

theorem checkEnd7 : (List.range 29).all (validateH 1 true true) = true := by
  decide +kernel

theorem fastH_eq {c k e : Nat} (i o : Bool) (hc : c < 2) (h : k+e ≤ 28) :
    fastH c k e 0 i o = H c k e 0 i o := by
  have checks : (List.range 29).all (validateH c i o) = true := by
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl <;> cases i <;> cases o
    · exact checkEnd0
    · exact checkEnd1
    · exact checkEnd2
    · exact checkEnd3
    · exact checkEnd4
    · exact checkEnd5
    · exact checkEnd6
    · exact checkEnd7
  have he := List.all_eq_true.mp checks e (List.mem_range.mpr (by omega))
  exact eq_of_beq (List.all_eq_true.mp he k (List.mem_range.mpr (by omega)))

#print axioms fastH_eq
end Uniform2754.LateProduct
