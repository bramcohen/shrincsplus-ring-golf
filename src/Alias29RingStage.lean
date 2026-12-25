import Alias29RingRetain
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200

open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open Digest Loop Retry FieldTree.Sr
noncomputable section
variable {s n k i x t q P} {seed : BitVec 128} {v u : MachineState} {y c z d}


structure Choice where
  upper : List Nat × Node
  rows : Plan.Output
  nodes : VT × VT
  answer : BitVec 256

def fromResult (y : List Nat × Node) (z : Plan.Output) (r : ResultPair) : Option Choice :=
  r.map (fun p => ⟨y,z,p.1,p.2⟩)

def beginSearch (key : BitVec 128) : Pre.Remainder Choice :=
  fun _ x y => program key x >>= fun z => fromResult y z <$> joint x y z

def Ready (key : BitVec 128) (P : Guard) (q : Word → Query) (i : Word) (x : Accepted)
    (a : Choice) (t' : MachineState) :=
  ∃ s n k t, ∃ (h : Start P q s n k i x t) (g : Conditions key P), ∃ v c, ∃
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v a.upper c)
    , ∃ u d w b l, Entered (entryConditions h g.input p) u a.rows d ∧
      Found x a.upper u w (some (a.nodes,a.answer)) b ∧
      Restored x v w l (some (a.nodes,a.answer)) ∧ t' = treeEntry l

theorem tally {a b : ExecCost} {n : Nat} (ha : Cost a 32889433 810365)
    (hb : Cost b 141297741 819689) (hn : n ≤ 102) :
    Cost (a.add (b.add ⟨n,n,0,0⟩)) 174187276 1630054 := by
  simp only [Cost,ORACLE_QUERY_RISCV_CYCLES,ExecCost.add] at *
  omega

theorem report {w l : MachineState} {b r} (h : Start P q s n k i x t) (g : Conditions seed P)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c)
    (e : Entered (entryConditions h g.input p) u z d) (f : Found x y u w r b)
    (j : Restored x v w l r) :
    match fromResult y z r with
    | none => ResultOf P q s n k i x l (.miss .leaf)
    | some a => l.pc = 5060#64 ∧ l.getReg .x16 = 1#64 ∧ State q s (n+1) (k+1) i (treeEntry l) ∧
      Ready seed P q i x a (treeEntry l) := by
  have r' := afterStable h g p e f j
  have pc : l.pc = 5060#64 := by rw [j.pcRet,p.ra,(enterPre t h.pc).2.2];rfl
  cases r with
  | none =>
    obtain ⟨w',z',hu,_,src,_⟩ := h.source
    exact ⟨⟨r'.state h.state,⟨pc,j.value⟩,(r'.regs _ (by decide)).trans src.2.2.1,
      (r'.regs _ (by decide)).trans src.2.2.2.1⟩,g.recover (g.advance (entryGuard h g) r')⟩
  | some a =>
    exact ⟨pc,j.value.1,(r'.trans (stepStable l)).state h.state,s,n,k,t,h,g,v,c,p,u,d,w,b,l,e,f,j,rfl⟩
#print axioms report
end
end Alias29.Images.Ring
