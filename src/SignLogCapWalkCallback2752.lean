import SignLogCapWalkLive2752
import SignLogCapWalkCursorMove2752

/-! The live predicate across a refusing offer callback (CERT.8.2.4.6 of
docs/reduction/Carbon3OwnerWalkLive.md, resume case). The callback keeps
every word except the callback stack [0x100010,0x100070), the two answer
buffers [0x4000,0x4060) and [0x42000,0x420a8), the refusal counter 0x18f8
and the packet word 0x2008 (`Callback.Done.frame`). The owner store,
both head banks, the root frame and the cache lie outside these bands;
the menu entry follows the counter through `entryAt`.

Hypotheses: none beyond the callback facts `Done` and `Resume`. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout)
open Signer.Scan.Stores.OwnerOffer (count regs Snapshot)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open LogHeads.Bucket.Site (head ChildReady)
open LogHeads.Append (pointer)
open LogHeads.Bucket.Site.ChildInsert (Silent entryAt entryAt_agree2 entryAt_pad)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Retry)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Signer.Scan.Stores.OwnerOffer.Tree} {u t t₀ z tree : MachineState} {v : BitVec 256}
  {h : Height} {q : Hash} {a : Account} {mark : Mark} {fs : History Place} {i j : Nat} {p : Place}

/-- The words a callback keeps. -/
def Free (x : Word) : Prop :=
  (x.toNat < 0x100010 ∨ 0x100070 ≤ x.toNat) ∧ (x.toNat < 0x4000 ∨ 0x4060 ≤ x.toNat) ∧
    (x.toNat < 0x42000 ∨ 0x420a8 ≤ x.toNat) ∧ x.toNat ≠ 0x18f8 ∧ x.toNat ≠ 0x2008

theorem callback_free (done : Done l u t v) {x : Word} (hx : Free x) : t.getMem x = u.getMem x := by
  obtain ⟨o, b, c, d, e⟩ := hx
  exact done.frame x ⟨o, b, c, fun eq => d (by rw [eq]; rfl)⟩ (fun eq => e (by rw [eq]; rfl))

theorem callback_pointer (done : Done l u t v) {x : Word} (lo : 0x100078 ≤ x.toNat) :
    pointer t x = pointer u x := by
  rw [pointer, pointer, WordMem.getWord32_eq, WordMem.getWord32_eq,
    callback_free done (by unfold Free; rw [alignToDword_toNat]; omega)]

theorem Store.callback {c : Nat → Nat} (st : Store h u c)
    (mem : ∀ x, Free x → t.getMem x = u.getMem x) : Store h t c := by
  have two : 2 < 2*h.count := by cases h <;> decide
  have band (x : Word) (lo : 0x101000 ≤ x.toNat) (hi : x.toNat < 0x104000) :
      t.getMem x = u.getMem x := mem x (by unfold Free; omega)
  have f2 := Lazy.frame_nat (j := 2) (by decide)
  have first : t.getMem (framePtr 2) = u.getMem (framePtr 2) := band _ (by omega) (by omega)
  have up : Heap.Update u t 2 0 := by
    refine ⟨by decide, ?_, ?_, fun x lo hi _ _ => band x lo (by omega)⟩
    · rw [TopSeek.first, TopSeek.first, first]
    · rw [Heap.endAt, Heap.endAt, TopSeek.word, TopSeek.word,
        show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl, BitVec.add_zero, first,
        Nat.mul_zero, Nat.add_zero]
  have inv := st.placed.toInventory.move up
    (by simpa using (st.placed.cells 2 (by omega) two).size)
  have eq : Heap.bump c 2 0 = c := by funext k; simp [Heap.bump]
  rw [eq] at inv
  have sil : Silent u t := Silent.outside (fun x lo hi => mem x (by unfold Free; omega))
  refine ⟨st.placed.move inv up, st.fields.move (j := 2) (by decide)
    (fun x lo hi _ _ => band x lo (by omega)), st.slots.move sil.keep ?_
    (mem 4376 (by unfold Free; decide))⟩
  intro k x hx
  have e := st.slots.valid k x hx
  unfold Signer.Scan.Stores.OwnerOffer.Entry at e
  have o16 : (16 : Word).toNat = 16 := rfl
  have pos : (x+16).toNat = x.toNat + 16 := by rw [BitVec.toNat_add_of_lt (by omega), o16]
  exact mem _ (by unfold Free; rw [pos]; omega)

theorem Heads.callback {c : Nat → Nat} {r : Nat} (lo : 2 ≤ r) (hi : r ≤ 3)
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word}
    (hd : Heads u (head ((childLayout h).limit r)) (RowUsed h c r) ps ends)
    (done : Done l u t v) : Heads t (head ((childLayout h).limit r)) (RowUsed h c r) ps ends :=
  hd.move (fun k => callback_pointer done (by have := head_low r lo hi k; omega))
    (fun x hx => callback_pointer done (by
      have := link_nat (used_nat lo hi hx).1 (used_nat lo hi hx).2; omega))

theorem Physical.callback (phys : Physical h q t₀ a u) (done : Done l u t v) :
    Physical h q t₀ a t := by
  have mem : ∀ x, Free x → t.getMem x = u.getMem x := fun x hx => callback_free done hx
  obtain ⟨ps2, e2, h2⟩ := phys.heads2
  obtain ⟨ps3, e3, h3⟩ := phys.heads3
  have agree := entryAt_agree2 t₀ t u
  have sil : Silent u t := Silent.outside (fun x lo hi => mem x (by unfold Free; omega))
  refine ⟨phys.valid, phys.store.callback mem,
    ⟨ps2, e2, h2.callback le_rfl (by decide) done⟩, ⟨ps3, e3, h3.callback (by decide) le_rfl done⟩,
    (sil.cache phys.cache).reentry agree, ?_, phys.depth⟩
  intro x hx
  by_cases eq : x = 0x18f8
  · rw [eq]
    exact (entryAt_pad t₀ t).symm
  · have ne : x.toNat ≠ 0x18f8 := fun e => eq (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    rw [agree x eq, mem x (by unfold Free; omega)]
    exact phys.frozen x hx

theorem Retained.callback (ret : Retained z tree q mark fs i j p t₀ u)
    (done : Done l u t v) (retry : Retry z tree q mark fs i j p t) (small : pad t < 14) :
    Retained z tree q mark fs i j p t₀ t := by
  have mem : ∀ x, Free x → t.getMem x = u.getMem x := fun x hx => callback_free done hx
  obtain ⟨n, row⟩ := ret.row
  exact ⟨retry, (mem 0x100000 (by unfold Free; decide)).trans ret.link,
    ret.header.callback done, ⟨n, (mem 4368 (by unfold Free; decide)).trans row⟩,
    (mem 0x1908 (by unfold Free; decide)).trans ret.path, done.table ret.offers,
    (mem 4320 (by unfold Free; decide)).trans ret.pos, small⟩

theorem TreeRegs.callback (ret : Retained z tree q mark fs i j p t₀ u) (offer : OfferRegs t₀ u)
    (done : Done l u t v) (go : Resume l u t) : TreeRegs t := by
  have mem : ∀ x, Free x → t.getMem x = u.getMem x := fun x hx => callback_free done hx
  have pos : t.getMem 4320 = t₀.getMem 4320 :=
    (mem 4320 (by unfold Free; decide)).trans ret.pos
  have packet : u.getMem 0x100008 = t.getMem 4320 := offer.posSave.trans pos.symm
  exact ⟨⟨done.base, (congrArg Snapshot.radix done.snapshot).trans offer.radix, go.hash, go.src,
      go.len, go.dst, go.pos.trans packet, (mem 0x100008 (by unfold Free; decide)).trans packet⟩,
    go.ctrl, (congrArg Snapshot.root done.snapshot).trans offer.root,
    (congrArg Snapshot.pass done.snapshot).trans offer.mode⟩

theorem word_callback (done : Done l u t v) {off : Nat} (hi : off < 32) :
    TopSeek.word t 0x101040 off = TopSeek.word u 0x101040 off := by
  unfold TopSeek.word
  rw [callback_free done (by
    unfold Free
    have o : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have al := alignToDword_toNat (BitVec.ofNat 64 off)
    rw [o] at al
    rw [BitVec.toNat_add_of_lt (by rw [al]; decide), al]
    have : (0x101040 : Word).toNat = 0x101040 := rfl
    omega)]

/-- The root cut after a refusing callback. -/
theorem At.callback {step : Nat} {xs : List Word} {e : Word} (offer : OfferRegs t₀ u)
    (cut : At h l (ownerTop p) a u (.atOffer step xs e))
    (done : Done l u t v) (go : Resume l u t) :
    At h l (ownerTop p) a t (.rootPending step xs e) := by
  have mem : ∀ x, Free x → t.getMem x = u.getMem x := fun x hx => callback_free done hx
  obtain ⟨all, _, rs, len, held, _, _⟩ := cut
  have node : t.getReg .x4 = 0x101040 := (congrArg Snapshot.node done.snapshot).trans offer.node
  have pass : (regs u).pass = 0 := offer.mode
  have top : h.count ≤ 64 := by cases h <;> decide
  refine ⟨?_, by rw [go.pc, if_pos pass], node, ?_, len, ?_⟩
  · intro r lo hi
    exact (all r lo hi).move (mem _ (by unfold Free; rw [frame24_nat (by omega)]; omega))
      (fun _ _ => rfl) rfl
  · exact ⟨rs.layout, rs.stepLt, (congrArg Snapshot.root done.snapshot).trans rs.rootReg,
      (congrArg Snapshot.pass done.snapshot).trans rs.lazyMode,
      (word_callback done (by decide)).trans rs.leftPtr,
      by rw [word_callback done (by decide)]; exact rs.stepVal⟩
  · have pk : peer 1 step = 2 ∨ peer 1 step = 3 := by unfold peer; omega
    have lo : 2 ≤ peer 1 step := by omega
    have hi : peer 1 step ≤ 3 := by omega
    refine held.frame ?_ (fun x hx => callback_pointer done (by
      have := link_nat (used_nat lo hi hx).1 (used_nat lo hi hx).2; omega))
    unfold LogHeads.Scan.saved LogHeads.Scan.cur
    rw [node, offer.node]
    exact callback_pointer done (by decide)

#print axioms callback_free
#print axioms Store.callback
#print axioms Physical.callback
#print axioms Retained.callback
#print axioms TreeRegs.callback
#print axioms At.callback
end Alias29.U2752.LogCap.OwnerWalk
