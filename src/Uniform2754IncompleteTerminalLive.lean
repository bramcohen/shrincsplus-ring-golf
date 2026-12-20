import Uniform2754IncompleteTerminalChoices
import Uniform2754IncompleteEndWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open _root_.Uniform2754.IncompleteWord (liveLen)
variable {x : Ticket} {bs : List Bool} {j d w : ℕ}

theorem splitRead (x : Ticket) (m n t : ℕ) :
    readBits x m (n+t) = readBits x m n ++ readBits x (m+n) t := by
  induction n generalizing m with
  | zero => simp [readBits]
  | succ n ih =>
    rw [Nat.succ_add,readBits,readBits,ih,List.cons_append,
      show m+1+n=m+(n+1) by omega]

theorem readFn (x : Ticket) (m n : ℕ) :
    readBits x m n = List.ofFn (fun i : Fin n => Event.turn x (m+i.val)) := by
  induction n generalizing m with
  | zero => simp [readBits]
  | succ n ih =>
    rw [readBits,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 2
    funext i
    rw [show m+1+i.val = m+(i.val+1) by omega]

theorem centerTurn {a b : Path} {i : ℕ} (le : i ≤ d)
    (h : slot a b w i = (Run.initial d).atSlot i) :
    a.dir (w+i) = if i = d then !(b.dir (w+i)) else b.dir (w+i) := by
  have c : a.site (w+i) = b.site (w+i) := by
    apply (sameCenter a b w i).mp
    rw [h]
    simp only [Run.atSlot,Event.central]
    split_ifs <;> first | rfl | omega
  rw [slot,Reentry.event,emit,if_pos c] at h
  simp only [Run.atSlot] at h
  cases p : a.dir (w+i) <;> cases q : b.dir (w+i) <;>
    rw [p,q] at h <;> split_ifs at * <;> simp_all

def livePrefix (B : ℕ) (bs : List Bool) (w j d : ℕ) :=
  List.ofFn fun i : Fin (liveLen j d) =>
    let c := turnAt B (origin bs) (w+j+i.val)
    if j+i.val = d then !c else c

theorem forcedPrefix (lo : B ≤ w) (hi : w+4 ≤ 44) (eq : bs = readBits r B (46-B))
    (h : ∀ i, j ≤ i → i < 4 →
      slot (Event.path k x) (Event.path k r) w i = (Run.initial d).atSlot i) :
    readBits x (w+j) (liveLen j d) = livePrefix B bs w j d := by
  rw [readFn,livePrefix,eq]
  apply congrArg List.ofFn
  funext i
  have len := i.isLt
  unfold liveLen at len
  split at len
  all_goals
    have v := centerTurn (by omega : j+i.val ≤ d) (h (j+i.val) (by omega) (by omega))
    rw [show w+j+i.val = w+(j+i.val) by omega]
    rw [(targetTracks k r (B:=B) (by omega)).dir (by dsimp [origin];omega) (by omega)]
    exact v

#print axioms splitRead
#print axioms forcedPrefix
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
