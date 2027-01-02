import SignOwnerSelected
import SignOwnerOfferRun

/-! A selected owner offer pays one block through the final HALT.
The charge bound also applies if the machine runs out of fuel earlier. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done status Veto)
open Lower (Pairs)
open OwnerPath (Height height)
open OwnerCodec (tip)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {s t : MachineState} {l : Height} {r n : Nat} {p : Pairs} {hash : Hash}

theorem dispatch (offer : Offer l s) (route : Route l r n p s)
    (records : n + height l = 36 → Records (tip r p s))
    (hit : status s (hash (query s)) = 1) (good : ¬ Veto s) :
    ∃ t d c, RingRows.Run hash s t 1 ∧ Done (tree l) s t (hash (query s)) ∧ d ≤ c ∧ c ≤ 12394 ∧
      OwnerCodec.Returned l r n p t ∧
      (n + height l = 36 → Reveal.Opening.Ready (tip r p t)) ∧
      ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+d) s) =
        (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge c 1 := by
  obtain ⟨t,d,c,path,done,le,cap,_,_,run⟩ := Stores.OwnerOffer.Callback.issued_bounded offer.pc
    offer.ctrl offer.link offer.base offer.more offer.pair offer.counts hash
  exact ⟨_,_,_,path,done,le,cap,returned done hit good route,
    fun count => ready done (selected done hit good).2 (records count),run⟩

private theorem close {o d c : Nat}
    (run : ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+d) s) =
      (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge c 1)
    (tail : FixedSegment image hash (fun _ => False) t 0 o) (cap : c ≤ 12394) :
    FixedSegment image hash (fun _ => False) s 1 (o+12264) := by
  let z := evalWithAnswerFn hash (Riscv.execute image (o+1) t)
  have bounds : z.compressions ≤ 0 ∧ z.residual ≤ o := tail.sound (o+1)
  have blocks := Nat.eq_zero_of_le_zero bounds.1
  have cycles : z.cycles ≤ o := by
    have cost := bounds.2
    rw [Execution.residual,blocks,Nat.mul_zero,Nat.sub_zero] at cost
    exact cost
  have stop : z.exit ≠ .unfinished :=
    fun live => Nat.not_succ_le_self o ((execute_unfinished_steps_le image hash (o+1) t live).trans cycles)
  have path := FixedSegment.of_finished (image := image) (s := s) (h := hash) (o+1+d)
    (by rw [run]; exact stop)
  rw [run] at path
  refine path.weaken ?_ ?_
  · change 1 + z.compressions ≤ 1
    omega
  · change c + z.cycles - 130 * (1 + z.compressions) ≤ o + 12264
    omega

/-- The callback endpoint alone suffices to discharge an accepted continuation. -/
theorem selected_tail {a : BitVec 256} (done : Done (tree l) s t a)
    (route : Route l r n p s) (records : n + height l = 36 → Records (tip r p s))
    (hit : status s a = 1) (good : ¬ Veto s) (hash : Hash) :
    FixedSegment image hash (fun _ => False) t 0 (676*height l+80889) :=
  OwnerCodec.terminal (returned done hit good route)
    (fun count => ready done (selected done hit good).2 (records count)) hash

theorem terminal (offer : Offer l s) (route : Route l r n p s)
    (records : n + height l = 36 → Records (tip r p s))
    (hit : status s (hash (query s)) = 1) (good : ¬ Veto s) :
    FixedSegment image hash (fun _ => False) s 1 (676*height l+93153) := by
  obtain ⟨t,_,_,_,_,_,cap,back,opened,run⟩ := dispatch offer route records hit good
  exact close run (OwnerCodec.terminal back opened hash) cap

end Alias29.U2752.Signer.Scan.OwnerFinish
