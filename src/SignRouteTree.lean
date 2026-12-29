import SignRouteOfferLoop
import SignLowerStartup

/-! Invoke the concrete tree prologue and post-leaf initialization,
then discharge a lower tree request from its leaf and search work. -/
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
open LowerFrames (Leaf)
open RingRows (Run)

variable {h : Hash} {leafPrice seekPrice : Nat} {L : MachineState → Prop}
  {I : MachineState → Nat → Prop}

theorem safe_words (x : Word)
    (hx : (SavedPath.region x ∨ CountCell x) ∨ Stores.Menu.payloadWords x) : Safe x := by
  rcases hx with (saved|cell)|payload
  · exact safe_saved saved
  · exact safe_count cell
  · exact .inr (.inr (.inr payload))

private theorem away {x : Word} (safe : Safe x) :
    x.toNat < 0x80000 ∨ 0xff6000 ≤ x.toNat := by
  unfold Safe at safe
  omega

theorem prologue {r : Word} (enter : Leaf l r s t) : Preserved s t := by
  intro x safe
  apply enter.mem <;> rintro rfl <;> exact absurd safe (by unfold Safe; decide)

private theorem ready_keep (ready : LowerFrames.Ready l s t) (x : Word)
    (bounds : x.toNat < 0x80000 ∨ 0xb2000 ≤ x.toNat) (ne : x ≠ 0x2008)
    (notCount : x ≠ 0xb2010) : t.getMem x = s.getMem x := by
  apply ready.mem x ne notCount
  rw [LowerFrames.length_eq]
  have := LowerFrames.count_le l
  unfold LowerFrames.base
  omega

theorem prepared (ready : LowerFrames.Ready l s t) : Preserved s t := by
  intro x safe
  have := away safe
  apply ready_keep ready x (by omega) <;> rintro rfl <;> exact absurd safe (by unfold Safe; decide)

theorem initialized (ready : LowerFrames.Ready l s t) : slots t = (LowerFrames.offers l).toNat := by
  change (extractWord32 (t.getMem 0xb2010) 0).toNat = _
  rw [ready.count,LowerFrames.low,(WordMem.extractWord32_replaceWord32_same _ _).1]
  cases l <;> decide

theorem offers_eq (l : Layer) : (LowerFrames.offers l).toNat =
    (Uniform2752.CountScreen.data (parent l).idx).offers := by
  cases l <;> decide

/-- The leaf builder returns to the PC set in x1 by the checked prologue.
L carries its data for the subsequent search. -/
structure LeafReturn (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = LowerFrames.resumePC l
  base : t.getReg .x2 = s.getReg .x2
  link : t.getMem 0xb2000 = s.getMem 0xb2000
  index : t.getMem 0xb2008 = s.getMem 0xb2008
  pad : t.getMem 0x18f8 = s.getMem 0x18f8
  frame : Preserved s t

def Leaves (h : Hash) (l : Layer) (s : MachineState) (L : MachineState → Prop) (cost : Nat) :=
  ∀ a, Leaf l (resultPC l) s a →
    ∃ u k, Run h a u k ∧ k ≤ cost ∧ LeafReturn l a u ∧ L u

/-- The first search starts after the frame initialization and root
descent. Heap, ports, counter, index and pad are already installed. -/
structure Initial (l : Layer) (s u t : MachineState) : Prop where
  pc : t.pc = LowerFrames.seekPC l
  node : t.getReg .x4 = LowerFrames.addr 2
  ready : LowerFrames.Ready l u t
  index : t.getMem 0x2008 = s.getMem 4320 >>> shift l
  saved : t.getMem 0xb2008 = s.getReg .x11
  pad : t.getMem 0x18f8 = 0
  frame : Preserved s t
  env : Environment l t

theorem Initial.of_ready {a : MachineState} (req : Request A old decoded p n b l s)
    (tab : allCounts (Bitmap.mem s)) (enter : Leaf l (resultPC l) s a)
    (out : LeafReturn l a u) (pc : t.pc = LowerFrames.seekPC l)
    (node : t.getReg .x4 = LowerFrames.addr 2) (ready : LowerFrames.Ready l u t) :
    Initial l s u t := by
  have f := ((prologue enter).trans out.frame).trans (prepared ready)
  have index := ready.index.trans (out.index.trans (enter.index.trans req.treeIndex))
  have saved := (ready_keep ready 0xb2008 (by decide) (by decide) (by decide)).trans
    (out.index.trans enter.index)
  have pad := (ready_keep ready 0x18f8 (by decide) (by decide) (by decide)).trans
    (out.pad.trans ((enter.mem _ (by decide) (by decide)).trans req.pad))
  have base := ready.state.trans (out.base.trans ((enter.kept .x2 (by decide)).trans req.base))
  have ra := (ready_keep ready 0xb2000 (by decide) (by decide) (by decide)).trans
    (out.link.trans enter.saved)
  exact ⟨pc,node,ready,index,saved,pad,f,base,ra,f.counts tab⟩

theorem initial (req : Request A old decoded p n b l s)
    (tab : allCounts (Bitmap.mem s)) (leaves : Leaves h l s L leafPrice) :
    ∃ u t k, Run h s t k ∧ k ≤ leafPrice ∧ L u ∧ Initial l s u t := by
  obtain ⟨a,go,enter⟩ := LowerFrames.entry req.pc
  rw [req.link] at enter
  obtain ⟨v,k,r,cost,out,loaded⟩ := leaves a enter
  obtain ⟨t,_,_,build,_,_,pc,node,ready⟩ := LowerFrames.startup out.pc
  exact ⟨v,t,0+(k+0),.trans (.steps go) (r.trans (.steps build)),by omega,loaded,
    Initial.of_ready req tab enter out pc node ready⟩

def Begin (l : Layer) (s : MachineState) (L : MachineState → Prop)
    (I : MachineState → Nat → Prop) (price : Nat) :=
  ∀ u t, L u → Initial l s u t → I t price

/-- The only remaining execution premises are the leaf builder and
search for root pairs, including the search on a resumed pass. -/
theorem run (req : Request A old decoded p n b l s) (ok : ∀ x, A x → Safe x)
    (tab : allCounts (Bitmap.mem s)) (leaves : Leaves h l s L leafPrice)
    (start : Begin l s L I seekPrice) (search : Search h p l I) :
    ∃ t k, Run h s t k ∧ k ≤ leafPrice + seekPrice + (LowerFrames.offers l).toNat ∧
      Report A p l s t ∧ Preserved s t := by
  obtain ⟨u,z,j,first,price,data,prep⟩ := initial req tab leaves
  obtain ⟨t,k,rest,limit,out⟩ := loop search (start _ _ data prep) prep.env
  rw [initialized prep.ready] at limit
  have combined := out.pre prep.frame
  exact ⟨t,j+k,first.trans rest,by omega,combined.report ok,combined.frame⟩

/-- The count table at the original scan suffices if the request
preserves its words. This is the paid-visit interface for one call. -/
theorem piece {budget : Nat} (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old)) (leaves : Leaves h l s L leafPrice)
    (start : Begin l s L I seekPrice) (search : Search h p l I)
    (fits : leafPrice + seekPrice + (LowerFrames.offers l).toNat ≤ budget) :
    PaidSign.Piece image h (Report A p l s) s budget := by
  have counts := allCounts.preserve (t:=s) tab (fun x hx => req.extra x (covers x hx))
  obtain ⟨t,k,w,le,report,_⟩ := run req ok counts leaves start search
  obtain ⟨o,path⟩ := w.piece (post := Report A p l s) report
  exact ⟨o,path.weaken (le.trans fits) le_rfl⟩

#print axioms initialized
#print axioms initial
#print axioms run
#print axioms piece
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
