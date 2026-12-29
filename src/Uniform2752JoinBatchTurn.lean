import Uniform2752JoinBatchIssue
import Uniform2752JoinBatchEdit

/-! Repeated scans terminate. A miss advances STEP and a hit
consumes a physical slot. Only hits use the HASH allowance. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus AnyAdded)
open JoinPick (changes)

open Signer.Scan.Attached.Route.LowerCall.Physical (Graph Point bump)
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Same step_any)
open LowerFrames (seekPC)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)

open Signer.Scan.Attached.Route.LowerCall (Again)
open JoinBand (Band)
open JoinLoop (Updated fieldNat)
variable {q : Hash} {u : MachineState} {m a p : Nat}

open Signer.Scan.Attached.Route.LowerCall.Batch (Listed Grid)
open Uniform2752.Digest (Place)
variable {init : MachineState} {xs ys : List Nat}

open JoinPick (Completed RawCursor)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
open Uniform2752.JoinPartner (width)
variable {nx ny : Nat}

def SentInternal (q : Hash) (l : Layer) (i : Nat) (init s : MachineState) :=
  ∃ t k, Run q s t k ∧ k + delivered s l i ≤ 2*capacity l i ∧ Move l i s t ∧
    delivered s l i ≤ delivered t l i ∧ delivered t l i ≤ 2*capacity l i ∧
    Links l i t ∧ ∃ r xs, Published l i init t r xs

def Finalize (q : Hash) (l : Layer) :=
  ∀ i init s nx ny, Active l i init s nx ny →
    s.pc = loc (seekPC l) (LowerSeek.matchedIndex (seekPC l)+60) →
    SentInternal q l i init s

theorem before_internal (pfx : Prefix l i s t) (path : Run q s t n)
    (add : delivered t l i = delivered s l i+n) (rest : SentInternal q l i init t) :
    SentInternal q l i init s := by
  obtain ⟨v,k,run,bill,move,grow,out⟩ := rest
  exact ⟨v,_,path.trans run,by omega,pfx.move move,by omega,out⟩

theorem Active.same (h : Active l i init s nx ny) (old : Same s t) :
    Prefix l i s t ∧ Active l i init t nx ny ∧ delivered t l i = delivered s l i := by
  have eq (z : Nat) : read t z = read s z := by
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,old.mem]
  have same (j : Nat) : delivered t l j = delivered s l j := by rw [delivered,delivered,eq]
  have reg := old.keep.regs
  have pre : Prefix l i s t :=
    ⟨reg _ (by decide),reg _ (by decide),reg _ (by decide),old.mem _,fun z _ _ _ _ => eq z⟩
  have cur := h.focus
  have := h.kids
  have focus : Focus t i :=
    ⟨old.base.trans cur.frame,(reg _ (by decide)).trans cur.root,
      (reg _ (by decide)).trans cur.ports.mode,(reg _ (by decide)).trans cur.ports.src,
      (reg _ (by decide)).trans cur.ports.bytes,(reg _ (by decide)).trans cur.ports.dst,
      (reg _ (by decide)).trans cur.ports.radix⟩
  refine ⟨pre,h.next pre focus ((reg _ (by decide)).trans h.mode)
    (h.row.copy ⟨by omega,fun z _ _ _ => eq z,eq _,old.mem _⟩) (same i).ge ?_,same i⟩
  exact graph_counts (h.graph.move (fun z _ => old.mem z)) (fun j _ _ => (same j).symm)

theorem Active.turn (h : Active l i init s nx ny) (win : Window l i s nx ny)
    (pc : s.pc = seekPC l) (last : Finalize q l) : SentInternal q l i init s := by
  generalize eq : (nx+ny-stepAt s i)+(capacity l i-delivered s l i) = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    obtain ⟨u,_,path,exit⟩ := h.scan pc win
    rcases exit with ⟨here,old⟩|⟨free,more,res⟩
    · obtain ⟨pre,next,num⟩ := h.same old
      have index : LowerSeek.fullIndex (seekPC l) = LowerSeek.matchedIndex (seekPC l)+60 := by
        cases l <;> rfl
      rw [index] at here
      exact before_internal pre (.steps path) num (last _ _ _ _ _ next here)
    rcases res with ⟨miss,change⟩ | ⟨k,_,len,hit,change,left,right⟩
    · obtain ⟨pre,next,num,step,off⟩ := h.edit change
      have w : Window l i u nx ny := by
        refine ⟨?_,fun ne => (ne off).elim⟩
        rw [drawsAt,off,step,if_pos rfl];omega
      apply before_internal pre (.steps path) num
      exact ih ((nx+ny-stepAt u i)+(capacity l i-delivered u l i)) (by omega) next w miss rfl
    obtain ⟨pre,next,num,step,pos⟩ := h.edit change
    have w : Window l i u nx ny := by
      constructor
      · rw [drawsAt,step];split <;> omega
      · intro _
        rw [step,pos]
        exact ⟨k,_,rfl,Nat.add_sub_of_le len⟩
    obtain ⟨t,run,keep,live,window,here,added,same⟩ :=
      next.issue q w (by omega) (next.found hit left right)
    apply before_internal pre (.steps path) num
    apply before_internal keep run added
    exact ih ((nx+ny-stepAt t i)+(capacity l i-delivered t l i)) (by omega) live window here rfl

#print axioms Active.turn
end
end Alias29.U2752.JoinSweep.Physical
