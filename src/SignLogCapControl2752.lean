import SignLogCapSelect2752
import SignLogCapBanks2752

/-! See docs/reduction/SignLogCapControl2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree Entry count)
open SignerLog.Scan.OfferWire (FieldsAt)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open TopSeek (stateAddr)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

structure Control (l : Tree) (p : Place) (c : Fin (newCT 0)) (s : MachineState) : Prop where
  node : s.getReg .x4 = 0x101040
  ctrl : s.getReg .x3 = 0x100000
  base : s.getReg .x2 = 0x18d0
  link : s.getMem 0x100000 = l.link
  table : Signer.OfferZero.Table s
  fields : FieldsAt s p
  carry : (s.getMem 0x18f0).toNat = c.val
  more : count s ≠ 0
  twins : s.getReg .x26 = 0

variable {l : Tree} {p : Place} {c : Fin (newCT 0)} {s t : MachineState} {ps : List Word}

theorem OwnerFrame.control (f : OwnerFrame l p c s ps) : Control l p c s :=
  ⟨f.node,f.ctrl,f.base,f.link,f.table,f.fields,f.carry,f.more,f.twins⟩

theorem Control.move (a : Control l p c s)
    (node : t.getReg .x4 = s.getReg .x4)
    (regs : RegsPreserved (.x1 :: TopSeek.scratch) s t)
    (keep : ∀ q, q ≠ 0x101058 → t.getMem q = s.getMem q) : Control l p c t := by
  refine ⟨node.trans a.node,(regs .x3 (by decide)).trans a.ctrl,
    (regs .x2 (by decide)).trans a.base,(keep _ (by decide)).trans a.link,
    ?_,?_,?_,?_,(regs .x26 (by decide)).trans a.twins⟩
  · intro k hk j hj
    have addr := Signer.OfferZero.ptr_nat hk hj
    rw [keep _ (fun h => by rw [h] at addr; change 0x101058 = _ at addr; omega)]
    exact a.table k hk j hj
  · constructor
    · rw [keep _ (by decide)]
      exact a.fields.pos
    · intro i
      rw [keep _ (by fin_cases i <;> decide)]
      exact a.fields.digitAt i
  · rw [keep _ (by decide)]
    exact a.carry
  · have eq : count t = count s := by
      unfold count
      rw [WordMem.getWord32_eq,WordMem.getWord32_eq,keep _ (by decide)]
    rw [eq]
    exact a.more

theorem Control.frame (a : Control l p c s) (get : Reload s t)
    (current : Entry (source s)) (others : ∀ q ∈ ps, Entry q) :
    OwnerFrame l p c t ps := by
  have f : Control l p c t := a.move get.node
    (fun r hr => get.regs r (fun e => hr (List.mem_cons_of_mem _ e)))
    (fun q _ => congrFun get.mem q)
  refine ⟨f.node,f.ctrl,f.base,f.link,f.table,f.fields,f.carry,f.more,?_,others,f.twins⟩
  rw [show t.getReg .x20 = source s from get.current]
  exact current

theorem Control.exit (a : Control l p c s) (adv : Advanced (.owner l) s t) :
    Control l p c t ∧ Fixed s t := by
  have addr : stateAddr s = 0x101058 := by
    unfold stateAddr
    rw [a.node]
    rfl
  have keep : ∀ q, q ≠ 0x101058 → t.getMem q = s.getMem q :=
    fun q ne => adv.keep q (by rw [addr]; exact ne)
  refine ⟨a.move adv.frame adv.regs keep,?_⟩
  intro q hq
  apply keep
  rintro rfl
  exact absurd hq (by unfold fixedAddr; decide)

end Alias29.U2752.LogHeads.Bucket.Site
