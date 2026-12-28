import Uniform2752JoinJob

/-! Finish the first list from any suspended prefix in mode one, up to
the real full label. Only successful appends use HASH. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse (Pair)
open JoinLoop (fieldNat)
open TopHash (slot)
open TopSeek (loc)
open Signer.Scan.RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {s t : MachineState} {b : Word} {q : Hash} {z : Job q} {out : List Pair}
  {fuel : Nat}

structure Complete (z : Job q) (b : Word) (s : MachineState) : Prop where
  pc : s.pc = loc b (LowerSeek.fullIndex b)
  data : Linked s z.d z.k z.l z.r z.value z.list
  count : (slot s).toNat = z.d+32*z.list.length

theorem finish_aux (site : LowerSeek.Site b) (pc : s.pc = b)
    (layout : Layout z s) (state : z.atSeek s out)
    (enough : z.limit < fieldNat s 0 + out.length + fuel) :
    ∃ t k, Run q s t k ∧ Stable s t z.d z.cap ∧ Complete z b t ∧
      out.length+k = z.list.length := by
  induction fuel generalizing s out with
  | zero =>
    obtain ⟨size,step⟩ := state.bounds
    unfold Job.limit at enough
    omega
  | succ fuel ih =>
    obtain ⟨t,k,xs,path,stable,next,count,exit⟩ := turn site pc layout state
    rcases exit with ⟨here,eq⟩ | ⟨back,advance⟩
    · have len : xs.length = z.list.length := by rw [← eq,List.length_map]
      have data := next.data
      rw [eq] at data
      exact ⟨t,k,path,stable,⟨here,data,by rw [next.count,len]⟩,count.symm.trans len⟩
    · obtain ⟨u,j,tail,keep,done,total⟩ :=
        ih back (layout.tail stable) next (by omega)
      exact ⟨u,k+j,path.trans tail,stable.trans keep,done,by omega⟩

theorem finish (site : LowerSeek.Site b) (pc : s.pc = b)
    (layout : Layout z s) (state : z.atSeek s out) :
    ∃ t, Run q s t (z.list.length-out.length) ∧ Stable s t z.d z.cap ∧
      Complete z b t ∧ out.length ≤ z.list.length := by
  obtain ⟨t,k,path,stable,done,count⟩ :=
    finish_aux (fuel := z.limit+1) site pc layout state (by omega)
  exact ⟨t,by rw [show z.list.length-out.length = k by omega];exact path,stable,done,by omega⟩

#print axioms finish
end
end Alias29.U2752.JoinPick
