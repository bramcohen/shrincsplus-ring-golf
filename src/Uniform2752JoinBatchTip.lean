import Uniform2752JoinBatchRows
import Uniform2752JoinRowDispatch

/-! In recovery a tip continues requesting until its own row is full.
A duplicate may change the flag register on any request. -/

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

structure Prefix (l : Layer) (i : Nat) (s t : MachineState) : Prop where
  root : t.getReg .x6 = s.getReg .x6
  control : t.getReg .x3 = s.getReg .x3
  stack : t.getReg .x2 = s.getReg .x2
  tree : t.getMem 0x2008 = s.getMem 0x2008
  outside : JoinNode.Outside s t (base i) (start l i) (buffer l i+8*capacity l i)

theorem Prefix.move (h : Prefix l i s t) (k : Move l i t u) : Move l i s u :=
  ⟨k.pc,k.cursor,k.mode,k.root.trans h.root,k.control.trans h.control,k.stack.trans h.stack,
    k.ports,k.tree.trans h.tree,h.outside.trans k.outside⟩

theorem Write.prefix (h : Write s t) (hi : i < count l) (cur : Focus s i)
    (row : RowFrame l i s) (free : delivered s l i < capacity l i) : Prefix l i s t := by
  refine ⟨h.regs _ (by decide),h.regs _ (by decide),h.regs _ (by decide),h.tree,?_⟩
  intro z v lo frame sep
  unfold buffer at sep
  exact (h.patch hi cur row free).keep z v lo (by omega) (by omega)

theorem Write.focus (h : Write s t) (cur : Focus s i) : Focus t i :=
  ⟨h.frame.trans cur.frame,(h.regs _ (by decide)).trans cur.root,
    (h.regs _ (by decide)).trans cur.ports.mode,(h.regs _ (by decide)).trans cur.ports.src,
    (h.regs _ (by decide)).trans cur.ports.bytes,(h.regs _ (by decide)).trans cur.ports.dst,
    (h.regs _ (by decide)).trans cur.ports.radix⟩

def SentTip (q : Hash) (l : Layer) (init : MachineState) (i : Nat) (s : MachineState) :=
  ∃ t k, Run q s t k ∧ k ≤ residual l s i ∧ Move l i s t ∧
    delivered t l i = capacity l i ∧ ∃ xs, Published l i init t (capacity l i) xs

theorem send_tip (q : Hash) (lo : 2 ≤ i) (hi : i < count l) (cut : count l/2 ≤ i)
    (done : ∀ u, Focus u i → RowFrame l i u → delivered u l i = capacity l i →
      u.pc = seekPC l → u.getReg .x7 = 1 → SentTip q l init i u)
    (cur : Focus s i) (row : RowFrame l i s)
    (pc : s.pc = seekPC l) (mode : s.getReg .x7 = 1) : SentTip q l init i s := by
  generalize eq : capacity l i - delivered s l i = n
  induction n generalizing s with
  | zero =>
    have := row.size
    exact done s cur row (by omega) pc mode
  | succ n ih =>
    have free : delivered s l i < capacity l i := by omega
    obtain ⟨u,run,here,h⟩ := dispatch_tip_mode q lo hi cut cur row free pc
    rw [OwnerMatched.destination,mode,if_neg (by decide),if_pos rfl] at here
    obtain ⟨next,add⟩ := h.active lo hi cur row free
    obtain ⟨t,k,path,bound,move,out⟩ := ih (h.focus cur) next here
      ((h.regs _ (by decide)).trans mode) (by omega)
    refine ⟨t,_,run.trans path,?_,(h.prefix hi cur row free).move move,out⟩
    have num : capacity l i - delivered u l i = n := by omega
    rw [residual,if_pos cut,num] at bound
    rw [residual,if_pos cut,eq,Nat.succ_mul]
    omega

#print axioms send_tip
end
end Alias29.U2752.JoinSweep.Physical
