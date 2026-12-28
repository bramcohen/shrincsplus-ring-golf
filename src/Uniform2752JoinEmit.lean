import Uniform2752JoinSelected

/-! A suspended scan extends the actual packet prefix by exactly one
on a hit. Both the pointer comparison and the new CUR use the same
partner index, including when it is the last partner. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse Uniform2752.JoinPairs Uniform2752.JoinPartner
open Uniform2752.JoinState
open JoinRecover (Child PairAt)
open JoinLoop (fieldNat Updated)
open JoinContinue (Stored AtRow)
open TopSeek
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {l r : Child} {m a k n cap p : Nat} {s t : MachineState} {base : Word}
  {out : List Pair}

def packets (l r : Child) (m cap : Nat) :=
  (payloads (list l) (list r) (Uniform2752.JoinClean.agree m)
    Uniform2752.JoinClean.pack false).take cap

theorem packets_eq (l r : Child) (m cap : Nat) :
    packets l r m cap =
      (Uniform2752.JoinReuse.first (test l r m) l.first.length r.first.length cap).map
        (body l r) := by
  simp only [packets,payloads,order,Bool.false_eq_true,if_false,list,List.length_map,
    Uniform2752.JoinReuse.first,List.map_take,test,body]

theorem packet_prefix (h : Stored s (test l r m) l.first.length r.first.length cap p out) :
    out.map (body l r) = (packets l r m cap).take out.length := by
  have e := Frame.prefix h
  rw [packets_eq,← List.map_take,← e]

def Result (base : Word) (s t : MachineState) (l r : Child) (m cap a k n : Nat)
    (out : List Pair) : Prop :=
  (t.pc = base ∧ Updated s t (a+1) 0 ∧
    ∀ p, Stored t (test l r m) l.first.length r.first.length cap p out) ∨
  ∃ i < n, t.pc = loc base (LowerSeek.matchedIndex base) ∧
    Updated s t a ((startAt s .x8).toNat + 32*(k+i+1)) ∧
    PairAt l r (body l r (entry a (k+i))) (t.getReg .x17) (t.getReg .x18) ∧
    Stored t (test l r m) l.first.length r.first.length cap (startAt s .x8).toNat
      (out ++ [entry a (k+i)])

theorem Row.go (h : Row s l r m a) (site : LowerSeek.Site base) (pc : s.pc = loc base 24)
    (frame : Span (s.getReg .x4) 64) (partner : Span (s.getReg .x8) 64)
    (drawn : Span (s.getReg .x9) 64) (step : fieldNat s 0 = a) (fit : a+1 < 2^32)
    (st : AtRow s (test l r m) l.first.length r.first.length cap a out)
    (room : out.length < cap) :
    ∃ t cycles k n, Steps Signer.image s cycles cycles t ∧ cycles ≤ rowCost s + 4*n+6 ∧
      k+n = width l.first.length r.first.length a ∧ Result base s t l r m cap a k n out := by
  obtain ⟨k,n,start,len,inv⟩ := st
  obtain ⟨t,c,path,cost,res⟩ := JoinLoop.run site pc frame partner drawn h.fields step fit
    start len (fun i hi => (h.selected start len hi).1) inv room
  refine ⟨t,c,k,n,path,cost,len,?_⟩
  rcases res with ⟨next,w,done⟩ | ⟨i,hi,next,w,x,y,more⟩
  · refine Or.inl ⟨next,w,fun p => ?_⟩
    unfold Stored
    rw [w.step,w.cur]
    exact advanced done
  · refine Or.inr ⟨i,hi,next,w,?_,?_⟩
    · rw [x,y]
      exact (h.selected start len hi).2
    · unfold Stored
      rw [w.step,w.cur]
      exact saved len hi more

#print axioms packet_prefix
#print axioms Row.go
end
end Alias29.U2752.JoinPick
