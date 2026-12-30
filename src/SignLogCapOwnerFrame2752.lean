import SignLogCapJunction2752
import SignLogCapOfferModels2752

/-! See docs/reduction/SignLogCapOwnerFrame2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree Entry Pair regs query count)
open Signer.Scan.Attached.Route (OwnerInputs)
open LogCap.OwnerPass (AtPair Context pad slots)
open SignerLog.Scan.OfferWire (FieldsAt answer)
open Uniform2752.GiveUp.LogRows.Orders (pack)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s u : MachineState} {l : Tree} {p : Place} {c : Fin (newCT 0)}
    {ps : List Word} {d : Word} {x y : RowLabel} {xs : List RowLabel} {b : Bool}

structure OwnerFrame (l : Tree) (p : Place) (c : Fin (newCT 0))
    (s : MachineState) (ps : List Word) : Prop where
  node : s.getReg .x4 = 0x101040
  ctrl : s.getReg .x3 = 0x100000
  base : s.getReg .x2 = 0x18d0
  link : s.getMem 0x100000 = l.link
  table : Signer.OfferZero.Table s
  fields : FieldsAt s p
  carry : (s.getMem 0x18f0).toNat = c.val
  more : count s ≠ 0
  current : Entry (s.getReg .x20)
  others : ∀ q ∈ ps, Entry q
  twins : s.getReg .x26 = 0

structure OwnerKept (l : Tree) (p : Place) (c : Fin (newCT 0)) (s u : MachineState) : Prop where
  ready : AtPair l u
  inputs : OwnerInputs s u
  fields : FieldsAt u p
  carry : (u.getMem 0x18f0).toNat = c.val
  refusals : pad u = pad s
  credit : slots u = slots s

theorem OwnerKept.context {a : BitVec 256} {sa : Salt} (keep : OwnerKept l p c s u)
    (ctx : Context p a sa s) : Context p a sa u := ctx.move keep.inputs

theorem Routed.owner (go : Routed (.owner l) s u b y x ps d xs)
    (f : OwnerFrame l p c s ps) : OwnerKept l p c s u := by
  obtain ⟨q,qs,eq,mem,pair,_,_⟩ := go.rest
  have fixed (w : Word) (hw : w ≠ 0x101058) : u.getMem w = s.getMem w := by
    have addr : alignToDword (Scan.cur s) = 0x101058 := by
      unfold Scan.cur
      rw [f.node]
      rfl
    exact (congrFun mem w).trans (MachineState.getMem_setMem_ne (fun e => hw (e.trans addr)))
  have same : count u = count s := by
    unfold count
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq,fixed _ (by decide)]
  have good : Pair (Signer.Scan.Stores.OwnerOffer.regs u) := by
    have other := f.others q (by rw [eq]; exact List.mem_cons_self ..)
    have fst := congrArg Prod.fst pair
    have snd := congrArg Prod.snd pair
    change u.getReg .x17 = _ at fst
    change u.getReg .x18 = _ at snd
    change Entry (u.getReg .x17) ∧ Entry (u.getReg .x18)
    rw [fst,snd]
    cases b
    · exact ⟨other,f.current⟩
    · exact ⟨f.current,other⟩
  have fields : FieldsAt u p := by
    constructor
    · rw [fixed _ (by decide)]
      exact f.fields.pos
    · intro i
      rw [fixed _ (by fin_cases i <;> decide)]
      exact f.fields.digitAt i
  refine ⟨⟨go.pc,(go.regs .x3 (by decide)).trans f.ctrl,
      (fixed _ (by decide)).trans f.link,(go.regs .x2 (by decide)).trans f.base,
      (by rw [same]; exact f.more),good,?_,?_⟩,?_,fields,?_,?_,congrArg BitVec.toNat same⟩
  · intro k hk j hj
    have addr := Signer.OfferZero.ptr_nat hk hj
    rw [fixed _ (fun h => by rw [h] at addr; change 0x101058 = _ at addr; omega)]
    exact f.table k hk j hj
  · intro veto
    exact veto.2 ((go.regs .x26 (by decide)).trans f.twins)
  · intro w hw
    apply fixed
    rintro rfl
    exact absurd hw (by decide)
  · rw [fixed _ (by decide)]
    exact f.carry
  · unfold pad
    rw [fixed _ (by decide)]

theorem Routed.answer_at (go : Routed (.owner l) s u b y x ps d xs)
    (fields : FieldsAt u p) (h : Hash) :
    h (query u) = answer h p 0 (pack (ordered b x y)) :=
  congrArg h (SignerLog.Scan.OfferWire.owner fields go.limbs)

end Alias29.U2752.LogHeads.Bucket.Site
