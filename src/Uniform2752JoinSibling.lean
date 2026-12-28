import Uniform2752JoinOutside

/-! The descending heap walk leaves all already returned children intact. -/

namespace Alias29.U2752.JoinNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small Valid Output)
open Uniform2752.JoinStore (refs)
open Uniform2752.JoinBatch (addresses)
open Uniform2752.JoinPackets (Body)
open JoinBand (Band)
open TopBatch.Next (Layout)
open JoinAction (slots Located)
open JoinPick (Resident)
open JoinRecover (Child)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

local instance siblingEq : DecidableEq Body := Classical.typeDecidableEq _

variable {s t : MachineState} {x y a b d m : Nat} {c : Child}

private theorem array_kept {xs : List Nat} (out : TopBatch.Output s d xs)
    (al : d%4 = 0) (hi : d+4*xs.length ≤ 2^24)
    (h : Band s t d (d+4*xs.length)) : TopBatch.Output t d xs := by
  induction xs generalizing d with
  | nil => trivial
  | cons u us ih =>
    rw [List.length_cons] at h hi
    refine ⟨(h d le_rfl (by omega) ⟨al,by omega⟩).trans out.1,
      ih out.2 (by omega) (by omega) ?_⟩
    intro z lo up valid
    exact h z (by omega) (by omega) valid

theorem Returned.transport (h : Returned s y d m c)
    (al : y%4 = 0) (top : y+64 ≤ 2^24)
    (out : d%4 = 0) (space : d+4*c.batch.length ≤ 2^24)
    (frame : Band s t y (y+64)) (data : Band s t c.start (d+4*c.batch.length)) :
    Returned t y d m c := by
  have room := h.room
  have aligned := h.aligned
  have array : Band s t d (d+4*c.batch.length) :=
    fun z lo up v => data z (by omega) up v
  refine ⟨⟨⟨?_,?_⟩,data.stored space aligned (by omega) h.produced.stored⟩,
    ?_,?_,?_,?_,h.aligned,h.room⟩
  · apply array_kept h.produced.output.data out
    · simpa only [addresses,refs,List.length_map] using space
    · simpa only [addresses,refs,List.length_map] using array
  · intro i hi
    exact (data (c.start+32*i+24) (by omega) (by omega) ⟨by omega,by omega⟩).trans
      (h.produced.output.labels i hi)
  all_goals rw [frame _ (by omega) (by omega) ⟨by omega,by omega⟩]
  all_goals first | exact h.start | exact h.complete | exact h.out | exact h.used

theorem Returned.later (h : Returned s y d m c) (effect : Outside s t x a b)
    (lo : 0x2060 ≤ x) (afterFrame : x+64 ≤ y) (al : y%4 = 0)
    (early : y+64 ≤ a) (order : a ≤ b) (late : b ≤ c.start)
    (out : d%4 = 0) (space : d+4*c.batch.length ≤ 2^24) : Returned t y d m c := by
  have := h.room
  exact h.transport al (by omega) out space
    (effect.band (by omega) (.inr afterFrame) (.inl early))
    (effect.band (by omega) (.inr (by omega)) (.inr late))

#print axioms Returned.later
end
end Alias29.U2752.JoinNode
