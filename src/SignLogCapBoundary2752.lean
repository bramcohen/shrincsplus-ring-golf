import SignLogCapControl2752

/-! See docs/reduction/SignLogCapBoundary2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open TopSeek (field stateAddr)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (pad slots)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

structure Boundary (z : Site) (s t : MachineState) : Prop where
  pc : t.pc = z.seek
  node : t.getReg .x4 = z.rootAddr
  ref : t.getReg .x4 = t.getReg .x6
  mode : t.getReg .x7 = 0
  twins : t.getReg .x26 = 0
  clear : TopSeek.field t 28 = 0
  next : (TopSeek.field t 24).toNat = (TopSeek.field s 24).toNat + 1
  keep : ∀ q, z.safe q → q ≠ z.rootAddr+24 → t.getMem q = s.getMem q

variable {z : Site} {s t w u : MachineState} {b : Bool} {y : RowLabel}

theorem Protected.boundary (a : Protected z s w) (node : s.getReg .x4 = z.rootAddr)
    (row : RootRow w b y) (zero : w.getReg .x26 = 0)
    (advance : Advanced z w t) (small : (TopSeek.field s 24).toNat+1 < 2^32) : Boundary z s t := by
  obtain ⟨root,clear,next,keep⟩ := a.exit node advance small
  exact ⟨advance.pc,root,advance.frame.trans
    (row.root.trans (advance.regs .x6 (by decide)).symm),
    (advance.regs .x7 (by decide)).trans row.lazy,
    (advance.regs .x26 (by decide)).trans zero,clear,next,keep⟩

theorem Boundary.high (a : Boundary z s t) : FixedFrom z.floorAddr s t := by
  intro q hq
  apply a.keep
  · cases z <;> simp only [floorAddr,Site.safe] at hq ⊢ <;> omega
  · rintro rfl
    cases z <;> simp only [floorAddr,rootAddr] at hq <;> exact absurd hq (by decide)

theorem Boundary.before (a : Boundary z s t) (get : Reload u s) : Boundary z u t :=
  ⟨a.pc,a.node,a.ref,a.mode,a.twins,a.clear,by rw [a.next,get.same.bit],
    fun q safe ne => (a.keep q safe ne).trans (congrFun get.mem q)⟩

variable {l : Tree} {p : Place} {c : Fin (newCT 0)} {h : Hash} {d : Word}
    {ps : List Word} {xs : List RowLabel} {reserve budget : ℕ}

theorem OwnerBlock.boundary
    (a : OwnerBlock h l p c b y d s ps xs (18+reserve) (u,budget) [])
    (root : s.getReg .x4 = 0x101040) (ptr : s.getReg .x20 = source s)
    (small : (TopSeek.field s 24).toNat+1 < 2^32) :
    ∃ t i, Prefix image h ownerStop u t i ∧ i+reserve ≤ budget ∧
      pad t = pad u ∧ slots t = slots u ∧ Boundary (.owner l) s t ∧
      Control l p c t ∧ Fixed s t := by
  obtain ⟨w,qs,t,i,path,room,refusals,credit,seen,scan,frame,adv⟩ := a.next
  have area := seen.protectedArea (owner_returns h l)
  obtain ⟨control,keep⟩ := frame.control.exit adv
  have first := seen.remaining ptr
  exact ⟨t,i,path,room,refusals,credit,area.boundary root scan.row frame.twins adv small,
    control,fun q hq => (keep q hq).trans (first.fixed q hq)⟩

end Alias29.U2752.LogHeads.Bucket.Site
