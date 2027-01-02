import SignLogCapWalkEdgeRoot2752
import SignLogCapWalkPay2752
import SignLogCapWalkDescent2752
import SignLogCapWalkInit2752
import SignLogCapMenuRekey2752

/-! The offer cut of the owner walk (CERT.8.2.4.6 of docs/reduction/Carbon3OwnerWalkLive.md),
first part: the empty debit exit, and the selected exit of a paid offer. The
pair registers at `atOffer` are slots at the offer depth, so `Slots.stored`
and `Stored.selected` give the typed return.

Hypotheses: none beyond the live predicate of the cut being left. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (HeapKeep childLayout remaining)
open Signer.Scan.Stores.OwnerOffer (Pair count regs query Children Outside Snapshot)
open Signer.Scan.Stores.OwnerOffer.Callback (Veto Away Done Resume)
open LogHeads.Bucket.Site (ChildReady head)
open LogHeads.Bucket.Site.ChildInsert (CacheSlot CacheOK Key MenuSame)
open Signer.Scan.Attached.Route (height)
open SignerLog.Scan.TargetStages.Issue.Opening (SelectedReturn)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Returned)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {z tree t₀ u : MachineState} {q : Hash} {mark : Mark} {fs : History Place}
  {i j : Nat} {p : Place} {a : Account} {step : Nat} {xs : List Word} {e : Word}

/-- At an offer with no count left, the walk leaves through the empty debit. -/
theorem edge_offer_empty {b : Budget}
    (ret : Retained z tree q mark fs i j p t₀ u)
    (offer : OfferRegs t₀ u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .atOffer) b)
    (empty : count u = 0) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  obtain ⟨_, pc, _⟩ := cut
  have four : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  refine empty_edge ret.retry (ownerTree_link p) offer.stack offer.ctrl ret.link pc empty ?_
  have w := ok.2.2.2
  simp only [phi, reserve] at w
  omega

/-- A selected reply of the callback at an offer is a typed return. -/
theorem offer_selected {v : BitVec 256} {t : MachineState}
    (phys : Physical (height p) q t₀ a u) (ret : Retained z tree q mark fs i j p t₀ u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e))
    (done : Signer.Scan.Stores.OwnerOffer.Callback.Done (ownerTree p) u t v)
    (back : Signer.Scan.Stores.OwnerOffer.Callback.Back (ownerTree p) t 1) : SelectedReturn t := by
  obtain ⟨_, _, _, _, _, left, right⟩ := cut
  obtain ⟨n, row⟩ := ret.row
  exact Stored.selected (Slots.stored (k := Signer.Scan.PathWire.profile p) phys.store.slots
      left right) ret.header row ret.path (Slots.menu phys.store.slots phys.cache) done back

/-- The pair at an offer is a pair of entries. -/
theorem offer_pair (phys : Physical (height p) q t₀ a u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e)) :
    Pair (regs u) := by
  obtain ⟨_, _, _, _, _, left, right⟩ := cut
  exact ⟨phys.store.slots.valid _ _ left, phys.store.slots.valid _ _ right⟩

/-- The offer credit is inside the ordinary budget. -/
theorem offer_room {b : Budget} (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .atOffer) b) : credit u ≤ b.ordinary := by
  have w := ok.2.2.2
  simp only [phi, reserve, usage, credit] at w ⊢
  omega

private theorem resumeMenuSame {t : MachineState} {v : BitVec 256}
    (done : Done (ownerTree p) u t v) : MenuSame u t := by
  intro w ne hw
  apply done.frame
  · exact ⟨by unfold Outside; omega, by omega, by omega, ne⟩
  · rintro rfl
    exact absurd hw (by decide)

private theorem resumeCacheSlot {t : MachineState} {v : BitVec 256}
    (done : Done (ownerTree p) u t v) {w off : Word}
    (slot : CacheSlot w) (small : off.toNat < 64) : t.getMem (w+off) = u.getMem (w+off) := by
  have addr : (w+off).toNat = w.toNat + off.toNat :=
    BitVec.toNat_add_of_lt (by unfold CacheSlot at slot; omega)
  have lo : 0x80000 ≤ (w+off).toNat := by unfold CacheSlot at slot; omega
  have hi : (w+off).toNat < 0x100000 := by unfold CacheSlot at slot; omega
  apply done.frame
  · refine ⟨by unfold Outside; omega, by omega, by omega, ?_⟩
    rintro eq
    rw [eq] at lo
    exact absurd lo (by decide)
  · rintro eq
    rw [eq] at lo
    exact absurd lo (by decide)

private theorem resumeCacheRetention {t : MachineState} {v : BitVec 256}
    (done : Done (ownerTree p) u t v) : LogHeads.Bucket.Site.ChildInsert.Retained u t :=
  fun _ slot _ _ small => resumeCacheSlot done slot small

private theorem resumeCache {t : MachineState} {v : BitVec 256}
    (phys : Physical (height p) q t₀ a u) (done : Done (ownerTree p) u t v) :
    CacheOK q t t := by
  have before : CacheOK q t₀ t := phys.cache.keep (resumeCacheRetention done) (fun k live => by
    unfold Key.live at live ⊢
    rw [resumeCacheSlot done k.slot (off := 56) (by decide)] at live
    exact live)
  exact ((MenuSame.ofFrozen phys.frozen).trans (resumeMenuSame done)).transport before

private theorem resumeHigh {t : MachineState} {v : BitVec 256}
    (done : Done (ownerTree p) u t v) (w : Word) (lo : 0x100070 ≤ w.toNat) :
    t.getMem w = u.getMem w := by
  apply done.frame
  · refine ⟨.inr lo, .inr (by omega), .inr (by omega), ?_⟩
    rintro rfl
    exact absurd lo (by decide)
  · rintro rfl
    exact absurd lo (by decide)

private theorem resumeRecords {t : MachineState} {v : BitVec 256}
    (done : Done (ownerTree p) u t v) : HeapKeep (height p) a.c u t := by
  refine ⟨fun w lo _ => resumeHigh done w (by omega), ?_⟩
  intro w used off small
  have entry := ((childLayout (height p)).used_pool a.c).entry w used
  have lo := entry.1
  have hi := entry.2.1
  apply resumeHigh done
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

private theorem resumeStore {t : MachineState} {v : BitVec 256}
    (store : Store (height p) u a.c) (done : Done (ownerTree p) u t v) :
    Store (height p) t a.c := by
  have changeFrame : Heap.Update u t 1 0 := by
    refine ⟨by decide, ?_, ?_, fun w lo _ _ _ => resumeHigh done w (by omega)⟩
    · rw [TopSeek.first, TopSeek.first, resumeHigh done (framePtr 1) (by decide)]
    · have read := resumeHigh done (framePtr 1 + alignToDword (BitVec.ofNat 64 4)) (by decide)
      simp only [Heap.endAt, TopSeek.word, read, Nat.mul_zero, Nat.add_zero]
  have live : 1 < 2*(height p).count := by cases height p <;> decide
  have room : Heap.endAt u 1 + 32*0 ≤ Heap.limitAt u 1 :=
    (store.placed.cells 1 (by decide) live).size
  have inv := store.placed.toInventory.move changeFrame room
  have eq : Heap.bump a.c 1 0 = a.c := by funext r; simp [Heap.bump]
  rw [eq] at inv
  refine ⟨store.placed.move inv changeFrame,
    store.fields.move changeFrame.bound changeFrame.keep,
    store.slots.move (resumeCacheRetention done) ?_⟩
  intro j w valid
  have entry := store.slots.valid j w valid
  have lo := entry.1
  have hi := entry.2.1
  have off : (16 : Word).toNat = 16 := rfl
  apply resumeHigh done
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

private theorem rowUse {r : Nat} {w : Word} (lo : 2 ≤ r)
    (live : RowUsed (height p) a.c r w) : (childLayout (height p)).used a.c w := by
  obtain ⟨i, countBound, capacity, pos⟩ := live
  exact ⟨r, i, lo, countBound, capacity, pos⟩

private theorem resumeHeads {t : MachineState} {r : Nat}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word}
    (lo : 2 ≤ r) (hi : r < 4) (keep : HeapKeep (height p) a.c u t)
    (bank : Heads u (head ((childLayout (height p)).limit r)) (RowUsed (height p) a.c r) ps ends) :
    Heads t (head ((childLayout (height p)).limit r)) (RowUsed (height p) a.c r) ps ends :=
  bank.move (keep.headWord lo hi) (fun _ live => keep.tailWord (rowUse lo live))

private theorem resumePhysical {t : MachineState} {v : BitVec 256}
    (phys : Physical (height p) q t₀ a u) (done : Done (ownerTree p) u t v) :
    Physical (height p) q t a t := by
  have keep := resumeRecords (a := a) done
  obtain ⟨ps, ends, left⟩ := phys.heads2
  obtain ⟨qs, otherEnds, right⟩ := phys.heads3
  exact ⟨phys.valid, resumeStore phys.store done,
    ⟨ps, ends, resumeHeads (by decide) (by decide) keep left⟩,
    ⟨qs, otherEnds, resumeHeads (by decide) (by decide) keep right⟩,
    resumeCache phys done, fun _ _ => rfl⟩

private theorem resumeRows {t : MachineState} {v : BitVec 256}
    (done : Done (ownerTree p) u t v) (rows : AllRows (height p) a u) :
    AllRows (height p) a t := by
  intro r lo hi
  have bound := (Heap.width (height p)).2
  have ptr := Lazy.frame_nat (j := r) (by omega)
  have off : (24 : Word).toNat = 24 := rfl
  have mem : t.getMem (framePtr r+24) = u.getMem (framePtr r+24) := by
    apply resumeHigh done
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  exact (rows r lo hi).move mem (fun _ _ => rfl) rfl

private theorem resumeRoot {t : MachineState} {v : BitVec 256}
    (done : Done (ownerTree p) u t v) (node : t.getReg .x4 = 0x101040)
    (offer : OfferRegs t₀ u) (go : Resume (ownerTree p) u t)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e)) :
    At (height p) (ownerTree p) (ownerTop p) a t (.rootPending step xs e) := by
  obtain ⟨rows, _, root, lens, held, _, _⟩ := cut
  have rootReg := (congrArg Snapshot.root done.snapshot).trans offer.root
  have pass := (congrArg Snapshot.pass done.snapshot).trans offer.mode
  have pc : t.pc = (ownerTree p).seek := by
    have passZero : (regs u).pass = 0 := offer.mode
    exact go.pc.trans (if_pos passZero)
  have leftWord : TopSeek.word t 0x101040 16 = TopSeek.word u 0x101040 16 := by
    unfold TopSeek.word
    rw [resumeHigh done (0x101040 + alignToDword (BitVec.ofNat 64 16)) (by decide)]
  have stepWord : TopSeek.word t 0x101040 24 = TopSeek.word u 0x101040 24 := by
    unfold TopSeek.word
    rw [resumeHigh done (0x101040 + alignToDword (BitVec.ofNat 64 24)) (by decide)]
  have cursor : LogHeads.Scan.saved t = LogHeads.Scan.saved u := by
    unfold LogHeads.Scan.saved LogHeads.Scan.cur LogHeads.Append.pointer
    rw [node, offer.node, WordMem.getWord32_eq, WordMem.getWord32_eq,
      resumeHigh done (alignToDword ((0x101040 : Word)+28)) (by decide)]
  have keep := resumeRecords (a := a) done
  refine ⟨resumeRows done rows, pc, node,
    ⟨root.layout, root.stepLt, rootReg, pass, leftWord.trans root.leftPtr, ?_⟩, lens, ?_⟩
  · rw [stepWord]; exact root.stepVal
  · exact held.frame cursor (fun _ live => keep.tailWord (rowUse (by unfold peer; omega) live))

/-- Leave an empty offer or execute one paid offer and, when it resumes,
use its endpoint as the new entry index. -/
theorem edge_atOffer_paid_and_empty {b : Budget}
    (table : Signer.Scan.Stores.Menu.Table t₀)
    (degree : ∀ k < 2, Signer.MenuMiss.degree t₀ k ≤ 7)
    (phys : Physical (height p) q t₀ a u)
    (ret : Retained z tree q mark fs i j p t₀ u)
    (offer : OfferRegs t₀ u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .atOffer) b) :
    Edge q (Returned z tree q mark fs i j p) (LivePlus z tree q mark fs i j p) b u := by
  by_cases empty : count u = 0
  · cases edge_offer_empty ret offer cut ok empty with
    | finish exit => exact .finish exit
    | step tag n b' pay pos run =>
      refine .step tag n b' pay pos (run.bind (b' := 0) (o' := 0) ?_)
      intro t out
      exact FixedSegment.next (out.imp id fun live => ⟨t₀, table, degree, live⟩)
  · refine paid_edge ret.retry (ownerTree_link p) offer.stack offer.ctrl ret.link
      cut.2.1 (offer_pair phys cut) ret.offers empty ret.padLt ok.2.2.1 (offer_room ok)
      (fun _ done _ back _ => offer_selected phys ret cut done back) ?_
    intro t done go retry padBound countNext debit
    have entry := (MenuSame.ofFrozen phys.frozen).trans (resumeMenuSame done)
    have table' := table.high (fun w hi => entry.high w (by omega))
    have degree' : ∀ k < 2, Signer.MenuMiss.degree t k ≤ 7 := by
      intro k hk
      rw [entry.degree_eq]
      exact degree k hk
    have node := (congrArg Snapshot.node done.snapshot).trans offer.node
    have root := (congrArg Snapshot.root done.snapshot).trans offer.root
    have pass := (congrArg Snapshot.pass done.snapshot).trans offer.mode
    have pos : u.getMem 0x100008 = t.getMem 4320 := by
      rw [offer.posSave, ← entry 4320 (by decide) (.inl (by decide))]
    have childReady : ChildReady t :=
      ⟨done.base, (congrArg Snapshot.radix done.snapshot).trans offer.radix,
        go.hash, go.src, go.len, go.dst, go.pos.trans pos,
        (done.frame 0x100008 (by unfold Away Outside; decide) (by decide)).trans pos⟩
    have retained : Retained z tree q mark fs i j p t t := by
      obtain ⟨n, row⟩ := ret.row
      exact ⟨retry, done.link.trans ret.link, ret.header.callback done,
        ⟨n, (done.path_header 4368 (by decide)).trans row⟩,
        done.cursor.trans ret.path, done.table ret.offers, rfl, padBound⟩
    refine ⟨t, table', degree', a, .rootPending step xs e,
      resumePhysical phys done, retained, ⟨childReady, go.ctrl, root, pass⟩,
      resumeRoot done node offer go cut, ?_⟩
    exact offer_resume ok rfl rfl rfl rfl rfl rfl rfl rfl rfl countNext debit
      (by simp only [reserve]; omega)

#print axioms edge_offer_empty
#print axioms offer_selected
#print axioms offer_pair
#print axioms offer_room
#print axioms edge_atOffer_paid_and_empty
end Alias29.U2752.LogCap.OwnerWalk
