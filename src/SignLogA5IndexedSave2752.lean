import SignLogA5DirectoryReach2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open WordMem
open Uniform2752.Digest (Place)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory bump endAt limitAt)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

open Stores.Owner.LogRows (committed appending)
open Stores.Owner.Heap (Active)
open Alias29.U2752.LogHeads.Append (loaded Outcome)
variable {a : BitVec 256} {z : BitVec 32} {b : MachineState}

theorem Pending.roomAfter (d : Pending h A c j b s a) : endAt s j < limitAt s j := by
  have := d.child
  have hi : j < 128 := by omega
  have eq : limitAt s j = limitAt b j := congrArg BitVec.toNat (d.unchanged.field hi 8 (.inl rfl))
  simpa [d.unchanged.length hi,eq] using d.room

theorem Pending.cursor (d : Pending h A c j b s a) (helper : HeapOnly s t)
    (save : AtSave h t j (c j)) :
    (committed h t).getMem (framePtr j+24) = b.getMem (framePtr j+24) := by
  have child := d.child
  have loc := Stores.Owner.Lazy.frame_nat (j := j) (by omega)
  have off : (4 : Word).toNat = 4 := rfl
  have val : (24 : Word).toNat = 24 := rfl
  have pos : (framePtr j+24).toNat = 0x101000+64*j+24 := by
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  have ne : framePtr j+24 ≠ alignToDword (t.getReg .x4+4) := by
    intro eq
    have bad := congrArg BitVec.toNat eq
    rw [pos,save.node,alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)] at bad
    omega
  change (t.setWord32 (t.getReg .x4+4) ((t.getReg .x8+32).truncate 32)).getMem _ = _
  rw [setWord32_eq,MachineState.getMem_setMem_ne ne,helper _ (.inl (by omega)),d.safe _ (by omega)]

structure Finished (h : Height) (A c : ℕ → ℕ) (j : ℕ) (b s u : MachineState)
    (a : BitVec 256) (q : Word) (z : BitVec 32) : Prop where
  pending : Pending h A c j b s a
  link : Linked h s u j q z
  pc : u.pc = h.seek+72
  cursor : u.getMem (framePtr j+24) = b.getMem (framePtr j+24)
  regs : ∀ r : Reg, r ∈ [.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x10,.x11,.x12,.x26,.x27] →
    u.getReg r = s.getReg r

theorem Pending.finish (d : Pending h A c j b s a) (helper : HeapOnly s t)
    (save : AtSave h t j (c j)) (out : Outcome (Alias29.U2752.LogHeads.Append.loaded (appending h s)) t q xs 256)
    (mem : t.mem = (s.setWord32 q z).mem) :
    Finished h A c j b s (committed h t) a q z := by
  have := d.child
  have size : 3 < h.count := by cases h <;> decide
  refine ⟨d,linked d.after.inv (by omega) (by omega) helper save mem,rfl,d.cursor helper save,?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  have kept := out.regs r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact kept

theorem Finished.active (d : Finished h A c j b s u a q z)
    (before : Active h b c) (inv : Inventory h u (bump c j 1)) :
    Active h u (bump c j 1) := by
  have now := d.pending.active before
  exact ⟨inv,(d.regs _ (by decide)).trans now.base,(d.regs _ (by decide)).trans now.root,
    (d.regs _ (by decide)).trans now.pass,(d.regs _ (by decide)).trans now.ports.mode,
    (d.regs _ (by decide)).trans now.ports.src,(d.regs _ (by decide)).trans now.ports.bytes,
    (d.regs _ (by decide)).trans now.ports.dst,(d.regs _ (by decide)).trans now.ports.radix⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory Update bump Drawn)
open Signer.OwnerTip (w)
open TopSeek (word)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (headPtr)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

open Stores.Owner.LogRows (Tagged)
open Stores.Owner.Heap (Active)
variable {a : BitVec 256} {z : BitVec 32} {b : MachineState}

open TopSeek (loc)
variable {d e : MachineState} {r : ℕ}

theorem headUpdate (heads : HeadRoom s) (f : Update s u j n) : HeadRoom u := by
  intro i child
  unfold headPtr
  rw [f.field (show i < 128 by omega) 8 (.inl rfl)]
  exact heads i child

theorem Finished.update (f : Finished h A c j b s u a q z) : Update b u j 1 := by
  have hi := f.link.update.bound
  refine ⟨hi,f.link.update.start.trans (f.pending.unchanged.first hi),?_,?_⟩
  · rw [f.link.update.finish,f.pending.unchanged.length hi]
    simp
  · intro x lo lt ne diff
    exact (f.link.update.keep x lo lt ne diff).trans (f.pending.safe x (by omega))

structure IndexedRow (h : Height) (A c : ℕ → ℕ) (b u : MachineState) (j n k : ℕ) : Prop where
  active : Active h u (bump c j 1)
  space : Spacing h u
  pc : u.pc = loc h.seek 18
  ptr : u.getReg .x4 = framePtr j
  row : Stores.Owner.Lazy.Row u j n k
  saved : word u (framePtr j) 28 = Stores.Owner.Lazy.partner u j n k
  tag : Tagged u (w (A j+32*c j))
  supplier : Level A (bump c j 1) 0 (w (A j+32*c j))
  ctrl : u.getReg .x3 = b.getReg .x3
  link : u.getMem 0x100000 = b.getMem 0x100000
  update : Update b u j 1
  twins : u.getReg .x26 = b.getReg .x26

theorem Finished.resume (f : Finished h A c j b s u a q z) (term : Terminal h A c e j q)
    (row : MatchedRow h A c d b j n k r) (draw : Drawn c j n)
    (inv : Inventory h u (bump c j 1)) :
    IndexedRow h A c b u j n (k+r+1) := by
  have child := term.child
  have size : 3 < h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  have lo : 1 < j := by omega
  have live : c j < bump c j 1 j := by simp [bump]
  have active := f.active (row.active hi) inv
  have saved := row.hit.saved (Deep.rowLink h row.row)
  have addr : At A (bump c j 1) j (w (A j+32*c j)) := ⟨c j,live,rfl⟩
  refine ⟨active,(row.space.update f.pending.unchanged).update f.link.update,f.pc,
    (f.regs _ (by decide)).trans ((f.pending.regs _ (by decide)).trans f.pending.ptr),
    active.row lo.le hi ?_ (drawnBump lo draw).available row.hit.bound,?_,?_,addr.levelZero child,
    (f.regs _ (by decide)).trans (f.pending.regs _ (by decide)),
    (f.link.staticWords _ (by decide)).trans (f.pending.safe _ (by decide)),f.update,
    (f.regs _ (by decide)).trans (f.pending.regs _ (by decide))⟩
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,f.cursor]
    exact saved.1.step
  · have peer : Stores.Owner.Lazy.peer j n < 128 := by unfold Stores.Owner.Lazy.peer; omega
    rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,f.cursor,
      Stores.Owner.Lazy.partner,Stores.Owner.Lazy.record,f.link.update.first peer,f.pending.unchanged.first peer]
    exact saved.2
  · obtain ⟨pos,al,min,max⟩ := f.pending.position
    apply f.link.written.tagged min max al term.align (term.clear lo.le (by omega) live)
    rw [← pos]
    exact f.pending.tagged.1
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height)
open Stores.Owner.Heap (bump Drawn)
open Cache (Slot)
open Signer.OwnerTip (w small)
variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (Buckets)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

open Stores.Owner.LogRows (committed appending)
open Alias29.U2752.LogHeads.Append (loaded)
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
  refine ⟨OwnerWalk.ordinary oracle p (commitStable left bound) (commitStable right bound)
    (commitSteps left bound) (commitSteps right bound) le_rfl le_rfl ?_ rfl,
    ⟨_,_,term,f.link⟩,f.resume term l draw sound.book.left.inv,g'.resume term m draw sound.book.right.inv,
    sound,ctx,tables.afterSave child (one.inventory lay.inv) left right sound.book.left,
    headUpdate heads f.link.update,?_⟩
  · change ¬ Direct.inside Issue.OwnerExit.windows (h.seek+72)
    cases h <;> decide
  · exact (g'.regs _ (by decide)).trans (st.twins.trans (f.regs _ (by decide)).symm)
end

#print axioms Staged.accepted
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
