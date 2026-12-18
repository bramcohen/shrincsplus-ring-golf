import Uniform2754ImagesOpen
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans)
noncomputable section
set_option maxHeartbeats 580000
set_option maxRecDepth 5000
set_option exponentiation.threshold 600
variable (h : Packet → Ans) (r : Ring)
def walk (d : Fin 8) :=
  if e : d.val < 7 then
    lookup h (unary r.p r.row r.site ⟨d.val,e⟩ (walk ⟨d.val+1,by omega⟩))
  else lookup h r
termination_by 7-d.val

theorem resume (d : Fin 8) :
    continueAt h r.p r.row r.site d (walk h r d) = rebuild h r := by
  by_cases e : d.val < 7
  · let t : Fin 8 := ⟨d.val+1,by omega⟩
    have q := resume t
    unfold t at q
    rw [continueAt] at q
    rw [walk,dif_pos e]
    exact q
  · have a : d = 7 := Fin.ext (by change _ = 7;omega)
    subst d
    rw [walk,dif_neg (by decide)]
    rfl
termination_by 7-d.val

theorem walk_live {m : ℕ} (s : Site m) (a : Fin m) (u : intact (s.read h)) (d : Fin 8) :
    walk h (s.pair a) d = labelOf (s.read h d a) := by
  by_cases e : d.val < 7
  · let t : Fin 8 := ⟨d.val+1,by omega⟩
    have q := walk_live s a u t
    unfold t at q
    obtain ⟨b,c,f⟩ := s.fixed a
    rw [walk,dif_pos e,q,b,c,f]
    exact congrArg labelOf (s.unary_answer h u ⟨d.val,e⟩ a).symm
  · have a7 : d = Fin.last 7 := Fin.ext (by change _ = 7;omega)
    subst d
    rw [walk,dif_neg (by decide),s.pair_answer]
    rfl
termination_by 7-d.val
#print axioms resume
#print axioms walk_live
end
end Uniform2754.Calls.Wire.Opening
