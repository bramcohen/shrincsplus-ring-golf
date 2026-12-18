import Uniform2754OutsideTripleEdgeTerminal
import Uniform2754HighSourceDirections
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Terminal
open Contacts Batch Finset Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 18000

def readRank (x : Ticket) := PhysicalRanks.rankEquiv.symm (Paths.splitRanks x.2).2

def putRank (x : Ticket) (v : Bid) : Ticket :=
  (x.1,Paths.splitRanks.symm ((Paths.splitRanks x.2).1,PhysicalRanks.rankEquiv v))

theorem putWord (x : Ticket) (v : Bid) : Event.last (putRank x v) = PhysicalRanks.word v.1 := by
  simp [Event.last,putRank]

theorem putSite (k : Fin 3) (x : Ticket) (v : Bid) :
    Event.path k (putRank x v) = Event.path k x := by
  have h : Event.owner k (putRank x v) = Event.owner k x := by simp only [Event.owner,putRank]
  have e : Event.turn (putRank x v) = Event.turn x := by funext j; simp only [Event.turn,putRank] <;> rfl
  simp only [Event.path,e,h]

theorem rankUndo (x : Ticket) (v : Bid) :
    putRank (putRank x v) (readRank x) = x ∧ readRank (putRank x v) = v := by
  simp [putRank,readRank]

variable {N a n : ℕ}

theorem digitsUndo (k : Fin 3) (x : Ticket) (b : Bits N) (hi : a+N≤46) :
    Wide.replace (Wide.replace x a b) a (read (Event.path k x) a N) = x := by
  apply Wide.draw.injective
  simp only [Wide.replace, Equiv.apply_symm_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  dsimp only
  split
  next p => simp only [read,Nat.add_sub_of_le p.1]; rfl
  next _ => rfl

theorem commute (x : Ticket) (v : Bid) (b : Bits N) :
    Wide.replace (putRank x v) a b = putRank (Wide.replace x a b) v := by
  apply Wide.draw.injective
  have f (t : Ticket) : Wide.draw (putRank t v) = ((Wide.draw t).1,(Wide.draw t).2.1,
      Paths.splitRanks.symm ((Paths.splitRanks t.2).1,PhysicalRanks.rankEquiv v)) := rfl
  rw [f,Wide.ranks]
  simp only [Wide.replace,Equiv.apply_symm_apply,f]

abbrev Fresh (n N : ℕ) := (Fin n → Bid) × Bid × Bits N

def newDraw (a : ℕ) (u : Bucket n × Ticket) (v : Fresh n N) : Bucket n × Ticket :=
  ((fun j => putRank (u.1 j) (v.1 j)),putRank (Wide.replace u.2 a v.2.2) v.2.1)

def oldDraw (k : Fin 3) (a N : ℕ) (u : Bucket n × Ticket) : Fresh n N :=
  (fun j => readRank (u.1 j), readRank u.2, read (Event.path k u.2) a N)

def exchange (k : Fin 3) (a : ℕ) (p : (Bucket n × Ticket) × Fresh n N) :=
  (newDraw a p.1 p.2, oldDraw k a N p.1)

theorem undo (k : Fin 3) (hi : a+N≤46) : Function.Involutive (exchange (n:=n) (N:=N) k a) := by
  rintro ⟨⟨b,x⟩,r,v,s⟩
  simp only [exchange,newDraw,oldDraw,Prod.mk.injEq,putSite,Wide.extract _ _ _ _ hi]
  refine ⟨⟨funext fun j => (rankUndo _ _).1,?_⟩,funext fun j => (rankUndo _ _).2,?_,True.intro⟩
  · rw [commute,digitsUndo k x s hi]
    exact (rankUndo x v).1
  · rw [(rankUndo (Wide.replace x a s) v).2]

theorem average (k : Fin 3) (hi : a+N≤46) (f : Bucket n × Ticket → ℚ) :
    avg f = avg (fun u => avg (fun v : Fresh n N => f (newDraw a u v))) := by
  haveI : Nonempty Bid := Fintype.card_pos_iff.mp (by rw [PhysicalRanks.cardRank]; decide)
  let e := (undo (n:=n) k hi).toPerm
  have z := avgCongr e (fun p => f p.1)
  rw [avgProd (B:=Fresh n N),avgProd (B:=Fresh n N)] at z
  simp only [avgConst] at z
  exact z

#print axioms average
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Terminal
