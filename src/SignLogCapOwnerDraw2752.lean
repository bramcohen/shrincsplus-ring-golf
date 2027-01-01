import SignLogCapBoundary2752

/-! See docs/reduction/SignLogCapOwnerDraw2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree Entry count query)
open Signer.Scan.Stores.OwnerOffer.Callback (status)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.OfferWire (ownerModel)
open LogCap.OwnerPass (Context Selection pad slots)
open Uniform2752.GiveUp.LogRows.Orders (pack)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open TopSeek (field)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Tree} {p : Place} {c : Fin (newCT 0)} {h : Hash} {d : Word}
    {ps : List Word} {xs : List RowLabel} {reserve budget n : ℕ} {s u : MachineState}
    {b : Bool} {y : RowLabel} {a : BitVec 256} {sa : Salt} {P : MachineState × ℕ → Prop}

structure Partners (p : Place) (a : BitVec 256) (s : MachineState) (b : Bool)
    (ps : List Word) : Prop where
  current : Entry (source s)
  others : ∀ q ∈ ps, Entry q
  paths : ∀ q ∈ ps, Selection p a (pairState s (ordered b q (source s)))

theorem Partners.reload {t : MachineState} (data : Partners p a s b ps) (get : Reload s t) :
    ∀ q ∈ ps, Selection p a (pairState t (ordered b q (t.getReg .x20))) := by
  intro q hq
  rw [show t.getReg .x20 = source s from get.current]
  let v := ordered b q (source s)
  have fixed : Fixed (pairState s v) (pairState t v) := fun w _ => congrFun get.mem w
  refine fixed.selection rfl rfl ?_ (data.paths q hq)
  change Entry v.1 ∧ Entry v.2
  unfold v ordered
  split
  · exact ⟨data.current,data.others q hq⟩
  · exact ⟨data.others q hq,data.current⟩

theorem Fresh.ownerSweep (fresh : Fresh (.owner l) s b y ps d xs)
    (pre : Prefix image h ownerStop u s n) (budgetOk : n+15+38*xs.length+(18+reserve) ≤ budget)
    (refusals : pad s = pad u) (credit : slots s = slots u)
    (start : Control l p c (raised s)) (ctx : Context p a sa (raised s))
    (partners : Partners p a (raised s) b ps) (small : (TopSeek.field (raised s) 24).toNat+1 < 2^32)
    (finish : ∀ v m t i, Prefix image h ownerStop v t i → i+reserve ≤ m →
      pad t = pad v → slots t = slots v → Boundary (.owner l) (raised s) t →
      Control l p c t → Fixed (raised s) t → P (v,m)) :
    ∃ B, Sweep (ownerModel h p l c (fun w => Context p a sa w ∧
      (status w (h (query w)) = 1 → Selection p a w))) h ownerStop
      (fun x => pack (ordered b x y)) P B ∧ B (u,budget) xs := by
  obtain ⟨w,path,get,scan,ptr⟩ := fresh.scan h
  have frame := start.frame get partners.current partners.others
  have fixed : Fixed (raised s) w := fun q _ => congrFun get.mem q
  have sel := selects_of_partners (h := h) (l := l) (c := c) (xs := xs) (d := d)
    (y := y) ptr (ctx.move fixed.inputs) (partners.reload get)
  refine ⟨_,(owner_block (reserve := 18+reserve) sel).sweep ?_,
    owner_start (s := (u,budget)) (pre.trans path) budgetOk ?_ ?_ scan frame ptr⟩
  · rintro ⟨v,m⟩ last
    obtain ⟨t,i,walk,room,padEq,slotsEq,exit,control,stay⟩ :=
      last.boundary frame.node ptr (by rw [get.same.bit]; exact small)
    exact finish v m t i walk room padEq slotsEq (exit.before get) control
      (fun q hq => (stay q hq).trans (fixed q hq))
  · refine Eq.trans ?_ refusals
    unfold pad MachineState.getMem
    rw [get.mem]
    rfl
  · refine Eq.trans ?_ credit
    unfold slots count MachineState.getWord32 MachineState.getMem
    rw [get.mem]
    rfl

end Alias29.U2752.LogHeads.Bucket.Site
