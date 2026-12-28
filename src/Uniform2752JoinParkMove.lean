import Uniform2752JoinParked

/-! Recover suspended internal lists at their own turn of the batch walk. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open JoinBand (Band)
open JoinPick (Prefix Linked test body partner)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinClean (Value)
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinState (Frame)
open JoinLoop (fieldNat)
open TopSeek (stateAddr)
open Uniform2752.JoinLabel (divisor)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
open TopBatch (read w small)
open LowerFrames (modulus cap_pos)
open TopBatch.Next (Layout)
open JoinRecover (Child)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {s t : MachineState} {x m cap d k j : Nat} {l r : Child}
  {value : Body → Value} {out : List Pair} {a : Layer}

theorem Parked.move (h : Parked s x l r m cap d k value out)
    (al : x%8 = 0) (hi : x+64 ≤ 2^24) (frame : Band s t x (x+64))
    (align : d%8 = 0) (lim : d+32*cap ≤ 2^24) (data : Band s t d (d+32*cap)) :
    Parked t x l r m cap d k value out := by
  have size : (out.map (body l r)).length ≤ cap := by rw [List.length_map];exact h.size
  refine ⟨?_,⟨data.stored lim align (by omega) h.data.stored,?_⟩,?_⟩
  · rw [frame (x+24) (by omega) (by omega) ⟨by omega,by omega⟩,
      frame (x+28) (by omega) (by omega) ⟨by omega,by omega⟩]
    exact h.cursor
  · intro i lt
    rw [data.part lim align (i := i) (by omega) 16 (by decide) (by decide)]
    exact h.data.links i lt
  · rw [frame (x+4) (by omega) (by omega) ⟨by omega,by omega⟩]
    exact h.count

theorem Parked.resume (h : Parked s (base j) l r m (capacity a j) (start a j) k value out)
    (cur : Cursor a s j t) (hi : j < LowerFrames.count a) :
    Prefix t l r m (capacity a j) (start a j) k value out := by
  have := count_le a
  have al : base j%8 = 0 := by unfold base;omega
  have bound : base j+64 ≤ 2^24 := by unfold base;omega
  have lo : 0xc0000 ≤ start a j := (list_span hi.le).1
  have extent := room hi
  have step := end_eq hi
  unfold buffer at extent step
  apply (parked_iff (cur.address hi) al bound).mp
  refine h.move al bound ?_ (start_align hi) (by omega) ?_
  · intro z left right valid
    exact cur.frames z (by unfold base at left;omega) (by unfold base at right ⊢;omega) valid
  · intro z left right valid
    exact cur.slots z (by omega) (by omega) valid

#print axioms Parked.resume
end
end Alias29.U2752.JoinSweep
