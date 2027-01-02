import SignLogA5IndexedRow2752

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

open Stores.Owner.LogRows (Buckets)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain pointer)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

open Stores.Owner.LogRows (committed appending Tagged)
open Stores.Owner.Heap (Active)
open Alias29.U2752.LogHeads.Append (loaded Outcome clobber)
variable {a : BitVec 256} {z : BitVec 32} {b : MachineState}

open Stores.Owner.LogRows (Appended)
open Alias29.U2752.LogHeads.Append (Accept)
variable {d e g : MachineState} {L : Finset (Slot h)} {r : ℕ}

structure IndexedPair (h : Height) (A c : ℕ → ℕ) (L : Finset (Slot h)) (p : Place)
    (b d u v : MachineState) (j n k : ℕ) : Prop where
  left : IndexedRow h A c b u j n k
  right : IndexedRow h A c d v j n k
  sound : Sound A (bump c j 1) L u v
  context : Context h p u v
  directory : Directory A (bump c j 1) u v
  heads : HeadRoom u
  twins : v.getReg .x26 = u.getReg .x26

theorem Staged.acceptedDry (st : Staged h A c L p j b d s t a) (oracle : Hash)
    (l : MatchedRow h A c e b j n k r) (m : MatchedRow h A c g d j n k r)
    (draw : Drawn c j n) (heads : HeadRoom s) (dir : Directory A c s t)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (live : ∀ i, ∀ x ∈ items i, At A c j x) (keys : Keyed s items) (one : HeapOnly s u) (two : HeapOnly t v)
    (out : Appended (Alias29.U2752.LogHeads.Append.loaded (appending h s)) (Alias29.U2752.LogHeads.Append.loaded (appending h t)) u v
      (ends (childTag a)) (items (childTag a))) (ok : Accept s (items (childTag a)) 256)
    (pc : u.pc = h.seek+576)
    (changed : Buckets u v (cells (headPtr s j))
      (fun i => if i = childTag a then items (childTag a) ++ [s.getReg .x8] else items i)
      (fun i => if i = childTag a then s.getReg .x8+28 else ends i)) :
    OwnerWalk oracle p u v (committed h u) (committed h v) 3 ∧
    Dry oracle u (committed h u) 3 ∧
    (∃ q val, Terminal h A c s j q ∧ Linked h s (committed h u) j q val) ∧
    IndexedPair h A c L p b d (committed h u) (committed h v) j n (k+r+1) := by
  have child := st.left.child
  have size : 3 < h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  have bound : j < 128 := by omega
  have left := saveAfter st.first bound out.left one
    (st.left.active (l.active hi)).pass st.left.roomAfter pc
  have right := saveAfter st.second bound out.right two
    (st.right.active (m.active hi)).pass st.right.roomAfter (out.pc.trans pc)
  have space := l.space.update st.left.unchanged
  have lay := st.sound.book.left
  have term := terminal lay space child st.left.roomAfter (table.left (childTag a))
    (fun x hx => (live _ x hx).index lay child)
  obtain ⟨val,lu,rv⟩ := out.saved ok
  have f := st.left.finish (z := val) one left out.left lu
  have g' := st.right.finish (z := val) two right out.right rv
  obtain ⟨sound,ctx⟩ := st.commit term f.link g'.link
  have fresh : Stores.Owner.LogRows.rootTag (s.getMem (s.getReg .x8)) = childTag a := by
    have addr : s.getReg .x8 = TopHash.slot b := st.left.fresh.record
    rw [addr,st.left.fields.1.lo]
    all_goals rfl
  have preserve (k : ℕ) (other : k = 2 ∨ k = 3) (x : Word)
      (atX : At A (bump c j 1) k x) : u.getMem x = s.getMem x := by
    obtain ⟨i,lt,rfl⟩ := atX
    obtain ⟨_,min,_,max⟩ := sound.book.left.span (j := k) (by omega) (by omega) lt
    rw [← saveAway left bound (w (A k+32*i)) (by rw [small (by omega)]; exact min)]
    exact f.link.written.full min max (term.clear (k := k) (by omega) (by omega) lt) 0 (.inl rfl)
  have tables := dir.insert space lay child st.first table live keys fresh preserve one out changed
  have outside : ¬ Direct.inside Issue.OwnerExit.windows (committed h u).pc := by
    change ¬ Direct.inside Issue.OwnerExit.windows (h.seek+72)
    cases h <;> decide
  have steps := commitSteps left bound
  have dry := drySteps (Issue.OwnerExit.stopped oracle steps outside) steps
  refine ⟨OwnerWalk.ordinary oracle p (commitStable left bound) (commitStable right bound)
    steps (commitSteps right bound) le_rfl le_rfl outside rfl,dry,
    ⟨_,_,term,f.link⟩,f.resume term l draw sound.book.left.inv,g'.resume term m draw sound.book.right.inv,
    sound,ctx,tables.afterSave child (one.inventory lay.inv) left right sound.book.left,
    headUpdate heads f.link.update,?_⟩
  exact (g'.regs _ (by decide)).trans (st.twins.trans (f.regs _ (by decide)).symm)

theorem Staged.accepted (st : Staged h A c L p j b d s t a) (oracle : Hash)
    (l : MatchedRow h A c e b j n k r) (m : MatchedRow h A c g d j n k r)
    (draw : Drawn c j n) (heads : HeadRoom s) (dir : Directory A c s t)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (live : ∀ i, ∀ x ∈ items i, At A c j x) (keys : Keyed s items) (one : HeapOnly s u) (two : HeapOnly t v)
    (out : Appended (Alias29.U2752.LogHeads.Append.loaded (appending h s)) (Alias29.U2752.LogHeads.Append.loaded (appending h t)) u v
      (ends (childTag a)) (items (childTag a))) (ok : Accept s (items (childTag a)) 256)
    (pc : u.pc = h.seek+576)
    (changed : Buckets u v (cells (headPtr s j))
      (fun i => if i = childTag a then items (childTag a) ++ [s.getReg .x8] else items i)
      (fun i => if i = childTag a then s.getReg .x8+28 else ends i)) :
    OwnerWalk oracle p u v (committed h u) (committed h v) 3 ∧
    (∃ q val, Terminal h A c s j q ∧ Linked h s (committed h u) j q val) ∧
    IndexedPair h A c L p b d (committed h u) (committed h v) j n (k+r+1) := by
  obtain ⟨walk,_,rest⟩ := st.acceptedDry oracle l m draw heads dir table live keys one two out ok pc changed
  exact ⟨walk,rest⟩

#print axioms Staged.accepted
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
