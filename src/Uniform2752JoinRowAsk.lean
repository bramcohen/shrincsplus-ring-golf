import Uniform2752JoinRowRead

/-! Dispatch a suspended physical row. If a child is requested, the
child's reply supplies the missing draw and keeps the parent frame. -/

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

open JoinPick (RawHave)

def Serve (l : Layer) (q : Hash) (j : Nat) :=
  ∀ {s}, State l s → Lazy l s → AtSeek s l j →
    ∃ t n, Path l q j s t n ∧ Reply l j s t

def Children (l : Layer) (q : Hash) (i : Nat) :=
  ∀ j, i < j → j < count l → Serve l q j

structure Waiting (l : Layer) (i : Nat) (s t : MachineState) : Prop where
  family : Family l i t
  same : delivered t l i = delivered s l i
  step : stepAt t i = stepAt s i
  seen : Seen t l i (stepAt t i+1)
  row : RawHave (seekPC l) t (delivered t l (2*i)) (delivered t l (2*i+1))

def Opened (l : Layer) (q : Hash) (i : Nat) (s : MachineState) :=
  ∃ t n, Path l q i s t n ∧ (AtFull t l ∨ Waiting l i s t)

theorem resume (f : Family l i s) (h : Path l q (i+1) s t n)
    (seen : Seen t l i (stepAt t i+1)) (pc : t.pc = loc (seekPC l) 18)
    (frame : t.getReg .x4 = w (base (requestIndex i (stepAt t i)))) : Opened l q i s := by
  have lo := f.lo
  have hi := f.kids
  have := count_le l
  obtain ⟨len,step,_⟩ := h.before (by omega) (by omega : i < i+1)
  have kids : read t (base i+16) = base (2*i) := by
    refine (h.earlier _ ?_ ?_ ?_).trans f.left
    all_goals unfold base; first | omega | constructor <;> omega
  have par : read t (base (requestIndex i (stepAt t i))+20) = base i := by
    have ix := h.state.rows (requestIndex i (stepAt t i))
      (by unfold requestIndex;omega) (by unfold requestIndex;omega)
    rw [ix.parent,show requestIndex i (stepAt t i)/2 = i by unfold requestIndex;omega]
  obtain ⟨v,path,kept,reg,row⟩ := raw_return (nx := delivered t l (2*i))
    (ny := delivered t l (2*i+1)) (LowerFrames.site l) pc (by omega) frame par kids rfl
  have move : Path l q (i+1) t v 0 := .quiet h.state path kept
  have mem := TopBatch.read_congr kept.mem
  have same (j : Nat) : delivered v l j = delivered t l j := by rw [delivered,delivered,mem]
  have eq : stepAt v i = stepAt t i := mem _
  refine ⟨v,_,(h.trans move).lower (Nat.le_succ i),.inr
    ⟨⟨lo,hi,reg,(mem _).trans kids⟩,(same _).trans len,eq.trans step,?_,?_⟩⟩
  · rw [Seen,eq,same,same];exact seen
  · rw [same,same];exact row

theorem Family.ask (f : Family l i s) (st : State l s) (mode : Lazy l s)
    (children : Children l q i) (off : cursorAt s i = 0)
    (path : Steps Signer.image s n n t) (keep : TopSeek.Kept s t)
    (here : AtSeek t l (requestIndex i (stepAt s i))) : Opened l q i s := by
  have lo := f.lo
  have high := f.kids
  let k := requestIndex i (stepAt s i)
  have lt : i < k := by unfold k requestIndex;omega
  have hi : k < count l := by unfold k requestIndex;omega
  have move : Path l q k s t 0 := .quiet st path keep
  obtain ⟨v,m,run,reply⟩ := children k lt hi move.state (mode.later move.regs) here
  have both := move.trans run
  rcases reply with full | ⟨back,reg,fresh⟩
  · exact ⟨v,_,both.lower lt.le,.inl full⟩
  have step := (both.before hi lt).2.1
  have seen := st.cursors.seen i lo high
  rw [drawsAt,off,if_pos rfl,Nat.add_zero] at seen
  have same : delivered t l k = delivered s l k := by
    rw [delivered,delivered,TopBatch.read_congr keep.mem]
  rw [same] at fresh
  apply resume f (both.lower lt) _ back (by rw [step];exact reg)
  rw [step]
  exact seen.returned fresh (both.grows _ (by omega) (by omega)) (both.grows _ (by omega) high)

#print axioms Family.ask
end
end Alias29.U2752.JoinSweep.Physical
