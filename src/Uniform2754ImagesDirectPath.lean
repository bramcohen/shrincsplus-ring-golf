import Uniform2754ImagesOpen
import Uniform2754ImagesOwnerOpen
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans)
noncomputable section
set_option exponentiation.threshold 600
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
section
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

variable (h : Packet → Ans) (w : Width) (p : Position)
def qSite (i : Fin 128) (x : Base) (c : Bool) (t : Fin (HSize w)) :=
  quarter p (children i (index c)) (pick c (tickets w t)) (pick c x).1 (pick c x).2
def hSite (i : Fin 128) (x : Base) (t : Fin (HSize w)) :=
  half p i (rebuild h (qSite w p i x false t)) (rebuild h (qSite w p i x true t))

theorem localCheck (i : Fin 128) (x : Base) (t : Fin (HSize w)) (c : Bool) (d : Fin 8) :
    joinAt h p i c (pick c x) (pick c (tickets w t)) d
      (walk h (qSite w p i x (!c) t) d) = rebuild h (hSite h w p i x t) := by
  have a := resume h (qSite w p i x (!c) t) d
  change continueAt h p 1 (children i (index (!c))) d _ = _ at a
  unfold joinAt
  dsimp only
  rw [a]
  cases c <;> rfl

variable (o : Fin 64) (x : Base × Base) (k : Fin (rootCount w))
def sideSite (b : Bool) := hSite h w p (sub o (index b)) (pick b x) (pick b (rootTickets w k))
def chosenSite (b c : Bool) := qSite w p (sub o (index b)) (pick b x) c (pick b (rootTickets w k))
def record (b c : Bool) (d e : Fin 8) : Saved :=
  ⟨pick c (tickets w (pick b (rootTickets w k))),
    walk h (chosenSite w p o x k b (!c)) d,walk h (sideSite h w p o x k (!b)) e⟩
def actualRoot := finish h p o (rebuild h (sideSite h w p o x k false))
  (rebuild h (sideSite h w p o x k true))

theorem verifyAny (b c : Bool) (d e : Fin 8) :
    check h p o b c (pick c (pick b x)) d e (record h w p o x k b c d e) =
      actualRoot h w p o x k := by
  have a := resume h (sideSite h w p o x k (!b)) e
  let i := sub o (index (!b))
  change continueAt h p 0 ⟨i.val,by omega⟩ e _ = _ at a
  simp only [check,record,chosenSite]
  rw [localCheck,a]
  cases b <;> rfl
#print axioms verifyAny
end
end Uniform2754.Calls.Wire.Opening
