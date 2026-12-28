import SignRouteOfferStep

/-! Count the one callback at a lazy offer with positive credit. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (layer unrank_ok)
open Stores.UpperOffer (Tree Pair regs Snapshot)
open Stores.UpperOffer.Callback (Back Completed Resume Veto)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

variable {A : Word → Prop} {old decoded s t u : MachineState} {p : Place}
  {v : BitVec 256} {n b : Nat} {l : Layer} {pairs : Lower.Pairs}
open Stores.UpperOffer (submit exhausted miss_return query)
open Stores.UpperOffer.Callback (after_hash finish_offer)
open RingRows (Run)

theorem act_one (h : Hash) (env : Environment l s) (stop : Stop p l s)
    (pc : s.pc = (parent l).base) (pos : 0 < slots s) :
    ∃ t, Run h s t 1 ∧ (End p l s t ∨ (Again h l s t ∧ slots t + 1 = slots s)) := by
  have none : Stores.UpperOffer.count s ≠ 0 := by
    intro eq
    unfold slots at pos
    rw [eq] at pos
    exact absurd pos (by decide)
  obtain ⟨t,r,out⟩ := issued h env stop.ctrl pc none (stop.pair pc none)
  have le : 1 ≤ slots s := by
    apply Nat.pos_of_ne_zero
    intro e
    exact none (BitVec.eq_of_toNat_eq e)
  refine ⟨t,r,?_⟩
  have closed {x : Word} (back : Back (parent l) t x) (tag : x = 0 ∨ x = 4) :
      End p l s t := by
    refine ⟨back.1.trans (link l),.inr (tag.imp (back.2.trans ·) (back.2.trans ·)),
      out.base,kept out,?_⟩
    intro yes
    have eq := back.2.symm.trans yes
    rcases tag with rfl|rfl <;> exact absurd eq (by decide)
  cases out.exit with
  | stop _ back => exact .inl (closed back (.inr rfl))
  | last _ _ back => exact .inl (closed back (.inl rfl))
  | veto _ _ back => exact .inl (closed back (.inl rfl))
  | resume _ more go =>
    refine .inr ⟨⟨out,go,out.debit.symm ▸ more,pc⟩,?_⟩
    unfold slots at le ⊢
    rw [out.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ Stores.UpperOffer.count s from le),
      show (1 : BitVec 32).toNat = 1 from rfl]
    omega
  | select _ good back _ =>
    obtain ⟨pairs,path⟩ := stop.path pc none good
    exact .inl ⟨back.1.trans (link l),.inl back.2,out.base,kept out,
      fun _ => ⟨pairs,path.picked out back⟩⟩

#print axioms act_one
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
