import Uniform2754HighSourceVirtual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {k : Fin 3} {x : Ticket} {i j : ℕ} {u : Site} {t : Fin 46} {a y z : Ticket}
def walk (p : Site) (w : Ticket) (start : ℕ) : ℕ → Site
  | 0 => p
  | h+1 => step (walk p w start h) (Event.turn w (start+h))

theorem followTail {cut : ℕ} {r : Ticket} (h : holds t cut r a) (d : ℕ)
    (le : t.val+1+d ≤ 46) :
    (Event.path k a).site (t.val+1+d) =
      walk ((Event.path k a).site (t.val+1)) r (t.val+1) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,Path.follows,walk,ih (by omega)]
    exact congrArg _ (show Event.turn a (t.val+1+d)=Event.turn r (t.val+1+d) from
      (h.1 ⟨_,by omega⟩ (by change t.val < t.val+1+d;omega)).symm)

def nextSite (k : Fin 3) (x : Ticket) (i j : ℕ) (u : Site) (t : Fin 46) (y : Ticket) :=
  let out := (firstFrame k x i).turnBit false
  if (!(Event.turn y t.val))=out then step u out
  else step (virtual k x i j) (Event.turn y t.val)

theorem ownerPath {cut : ℕ} (atSite : (Event.path k a).site t.val=u)
    (hit : (firstFrame k x i).atSite j u (1024+size j))
    (e : bridge t cut ((firstFrame k x i).turnBit false) a y z)
    (d : ℕ) (le : t.val+1+d≤46) :
    (Event.path k a).site (t.val+1+d) =
      walk (nextSite k x i j u t y) (resume t ((firstFrame k x i).turnBit false) y z)
        (t.val+1) d := by
  unfold nextSite resume
  rw [e.2.1,Bool.not_not]
  dsimp only
  split
  next h =>
    have r := e.2.2
    rw [if_pos h] at r
    rw [followTail r d le,Path.follows,atSite]
    change walk (step u (Event.turn a t.val)) _ _ _ = _
    rw [h]
  next h =>
    obtain ⟨q,w⟩ := seamVisit hit (virtualSite k x i j) e h
    rw [e.2.1] at q
    rw [followTail w d le,Path.follows,atSite]
    change walk (step u (Event.turn a t.val)) _ _ _ = _
    rw [q]
#print axioms ownerPath
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
