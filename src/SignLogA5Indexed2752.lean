import SignLogA5IndexedSave2752
import SignLogA5OwnerRank2752

/-! See SignLogA5Indexed2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Alias29.U2752.LogCap.OwnerPass (credit slots)
open Alias29.U2752.LogHeads.Append (Accept loaded Outcome clobber)
open Stores.Owner.LogRows (appending committed)
open Stores.Owner.Heap (Active headPtr)
open OwnerMatched (request)
variable {A c : ℕ → ℕ} {a : BitVec 256} {b d e g : MachineState}
  {q : Word} {xs : List Word} {L : Finset (Slot h)} {r : ℕ} {x : Paid}

structure Control (x : Paid) (s : MachineState) : Prop where
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = x.caller.link

theorem Pending.miss (f : Pending h A c j b s a) (eq : h = height x.p)
    (ctrl : Control x b) (before : Active h b c) (helper : HeapOnly s u)
    (out : Outcome (Alias29.U2752.LogHeads.Append.loaded (appending h s)) u q xs 256) (pc : u.pc = h.miss) :
    MissSite x.caller u := by
  have reg : u.getReg .x3 = s.getReg .x3 := out.regs .x3 (by unfold clobber; decide)
  have sp : u.getReg .x2 = s.getReg .x2 := out.regs .x2 (by unfold clobber; decide)
  exact ⟨pc.trans (by rw [eq]; exact x.missPC),
    reg.trans ((f.regs _ (by decide)).trans ctrl.ctrl),
    (helper _ (by decide)).trans ((f.safe _ (by decide)).trans ctrl.link),
    sp.trans (f.active before).base⟩

theorem IndexedRow.control (row : IndexedRow h A c b u j n k) (ctrl : Control x b) :
    Control x u := ⟨row.ctrl.trans ctrl.ctrl,row.link.trans ctrl.link⟩

theorem Context.indexed {P : MachineState → Prop} {B : ℕ} (ctx : Context h x.p s t) (eq : h = height x.p)
    (ok : Sound A c L s t) (heads : HeadRoom s) (dir : Directory A c s t)
    (l : MatchedRow h A c b s j n k r) (m : MatchedRow h A c d t j n k r)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26)
    (one : Control x s) (two : Control x t) (keep : Held e g s t) (enough : 4 ≤ B)
    (next : ∀ {u v}, Held e g u v → Control x u → Control x v →
      Stores.OwnerOffer.count u = Stores.OwnerOffer.count s →
      (∃ stage q val, Pending h A c j s stage (x.h (request s)) ∧
        Terminal h A c stage j q ∧ Linked h stage u j q val) →
      IndexedPair h A c L x.p s t u v j n (k+r+1) →
      pairBudgetFor P x.h x.p u v (B+credit u) (B+credit v)) :
    pairBudgetFor P x.h x.p s t (B+2613+credit s) (B+2613+credit t) := by
  obtain ⟨i,o,enter,_,st⟩ := ctx.childPair ok x.h l m child draw room same
  have tables := dir.pending ctx.desc st l.space m.space
  obtain ⟨items,ends,table,live,keys⟩ := tables j child
  have head := headUpdate heads st.left.unchanged
  obtain ⟨u,v,walk,lu,rv,out,yes,no⟩ := headWrite x.h x.p head st.sound.book.frames child
    st.first st.second st.low st.high (st.context.desc.head child) st.left.roomAfter table
    (fun i y hy => (live i y hy).index st.sound.book.left child)
  suffices tail : pairBudgetFor P x.h x.p u v (B+3+credit u) (B+3+credit v) from
    by rw [show B+2613 = B+3+2568+42 by omega]; exact enter.prepend (walk.prepend tail)
  by_cases accept : Accept i (items (childTag (x.h (request s)))) 256
  · obtain ⟨pc,changed⟩ := yes accept
    obtain ⟨save,⟨q',val,term,link⟩,pair⟩ := st.accepted x.h l m draw head tables table live keys lu rv out accept pc changed
    exact save.prepend (next (save.held (walk.held (enter.held keep)))
      (pair.left.control one) (pair.right.control two)
      (save.left.quiet.number.trans (walk.left.quiet.number.trans enter.left.quiet.number))
      ⟨_,q',val,st.left,term,link⟩ pair)
  · have size : 3 < h.count := by cases h <;> decide
    have pc := (no accept).1
    exact heapMiss x.h x.p (st.left.miss eq one (l.active (by omega)) lu out.left pc)
      (st.right.miss eq two (m.active (by omega)) rv out.right (out.pc.trans pc))
      (by omega) (by omega)

theorem Context.indexedBlocks {P : MachineState → Prop} {B : ℕ} (ctx : Context h x.p s t)
    (eq : h = height x.p) (ok : Sound A c L s t) (heads : HeadRoom s) (dir : Directory A c s t)
    (l : MatchedRow h A c b s j n k r) (m : MatchedRow h A c d t j n k r)
    (child : j = 2 ∨ j = 3) (draw : Drawn c j n)
    (room : endAt s j < limitAt s j) (same : t.getReg .x26 = s.getReg .x26)
    (one : Control x s) (two : Control x t) (keep : Held e g s t)
    (next : ∀ {u v}, Held e g u v → Control x u → Control x v →
      Stores.OwnerOffer.count u = Stores.OwnerOffer.count s →
      (∃ stage q val, Pending h A c j s stage (x.h (request s)) ∧
        Terminal h A c stage j q ∧ Linked h stage u j q val) →
      IndexedPair h A c L x.p s t u v j n (k+r+1) →
      OwnerBlockRun P x.h x.p u (B+slots u)) :
    OwnerBlockRun P x.h x.p s (B+slots s+1) := by
  obtain ⟨i,o,enter,priced,st⟩ := ctx.childPair ok x.h l m child draw room same
  have tables := dir.pending ctx.desc st l.space m.space
  obtain ⟨items,ends,table,live,keys⟩ := tables j child
  have head := headUpdate heads st.left.unchanged
  obtain ⟨u,v,walk,⟨_,dryHead,_⟩,lu,rv,out,yes,no⟩ :=
    headWriteDry x.h x.p head st.sound.book.frames child st.first st.second st.low st.high
      (st.context.desc.head child) st.left.roomAfter table
      (fun i y hy => (live i y hy).index st.sound.book.left child)
  suffices tail : OwnerBlockRun P x.h x.p u (B+slots s) from
    ((tail.prependDry walk dryHead).prependWalk enter priced).weaken (by omega)
  by_cases accept : Accept i (items (childTag (x.h (request s)))) 256
  · obtain ⟨pc,changed⟩ := yes accept
    obtain ⟨save,drySave,⟨q',val,term,link⟩,pair⟩ :=
      st.acceptedDry x.h l m draw head tables table live keys lu rv out accept pc changed
    have countEq := save.left.quiet.number.trans (walk.left.quiet.number.trans enter.left.quiet.number)
    have path := next (save.held (walk.held (enter.held keep)))
      (pair.left.control one) (pair.right.control two) countEq ⟨_,q',val,st.left,term,link⟩ pair
    rw [show slots (committed h u) = slots s from congrArg BitVec.toNat countEq] at path
    exact path.prependDry save drySave
  · have size : 3 < h.count := by cases h <;> decide
    have pc := (no accept).1
    exact ((st.left.miss eq one (l.active (by omega)) lu out.left pc).blockRun x.h x.p).weaken
      (Nat.zero_le _)

#print axioms Context.indexedBlocks

#print axioms Pending.miss
#print axioms IndexedRow.control
#print axioms Context.indexed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
