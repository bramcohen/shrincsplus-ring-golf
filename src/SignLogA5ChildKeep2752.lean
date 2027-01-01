import SignLogA5ChildEntry2752

/-! See SignLogA5PendingChild2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (rootTag)
open Uniform2752.JoinLabel (divisor Fits)
open TopHash (modulus residue mid)
open HT3.Matched (Table)
variable {A c : ℕ → ℕ} {a : BitVec 256} {m : ℕ}

open PathWindow.OwnerPair (oldNext atInsert insertAddr)
open TopHash (slot)
open OwnerMatched (request)
open TopSeek (loc)
open Issue (Prefix TracePrefix ownerStop)
open Stores.Owner.Heap (Active)
open Stores.Owner.LogRows (Tagged)

variable {L : Finset (Slot h)}

theorem Pending.safe (d : Pending h A c j s u a) (z : Word)
    (region : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat ∧ z.toNat < 0x104000 ∨
      0x800000 ≤ z.toNat) : u.getMem z = s.getMem z := by
  obtain ⟨_,_,low,high⟩ := d.position
  exact d.keep z (by omega) (by omega)

theorem Pending.stable (d : Pending h A c j s u a) : StableWords s u :=
  ⟨fun z hz => d.safe z (by unfold LogCap.OwnerPass.ownerRegion at hz; omega),
    d.safe _ (by decide),d.safe _ (by decide),d.safe _ (by decide)⟩

theorem Pending.copy (d : Pending h A c j s u a) : KeptCopy s u :=
  ⟨d.stable.quiet.low,fun z lo hi => d.safe z (by omega)⟩

theorem Pending.cache (d : Pending h A c j s u a) (L : Finset (Slot h)) :
    Cache.Keep L s u :=
  Cache.Keep.region L (fun z lo hi => d.safe z (by omega))

theorem Pending.transfer (d : Pending h A c j s u a) : Transfer h s u := by
  refine ⟨?_,d.stable.pos,.inl d.receipt.tree⟩
  intro i lo hi z off
  have := width h
  have := spanStatic (i := i) (by omega) z off
  exact d.safe _ (by omega)

theorem Pending.unchanged (d : Pending h A c j s u a) : Update s u 1 0 := by
  refine ⟨by decide,?_,?_,fun x lo hi _ _ => d.safe _ (by omega)⟩
  · rw [TopSeek.first,TopSeek.first,d.safe _ (by decide)]
  · rw [endAt,endAt,word,word,d.safe _ (by decide),Nat.mul_zero,Nat.add_zero]

theorem Pending.after (d : Pending h A c j s u a) : Layout h A c u := by
  have := width h
  have eq : bump c 1 0 = c := by funext k; simp [bump]
  refine ⟨?_,fun k lo hi =>
    (congrArg BitVec.toNat (d.unchanged.first (show k < 128 by omega))).trans
      (d.layout.start k lo hi)⟩
  rw [← eq]
  exact d.layout.inv.move d.unchanged (by simpa using (d.layout.inv.cells 1 le_rfl (by omega)).size)

theorem Pending.active (d : Pending h A c j s u a) (before : Active h s c) : Active h u c :=
  ⟨d.after.inv,(d.regs _ (by decide)).trans before.base,(d.regs _ (by decide)).trans before.root,
    (d.regs _ (by decide)).trans before.pass,(d.regs _ (by decide)).trans before.ports.mode,
    (d.regs _ (by decide)).trans before.ports.src,(d.regs _ (by decide)).trans before.ports.bytes,
    (d.regs _ (by decide)).trans before.ports.dst,(d.regs _ (by decide)).trans before.ports.radix⟩

theorem Pending.append (d : Pending h A c j s u a) (before : Active h s c) :
    AtAppend h c u j (childTag a) := by
  have child := d.child
  have size : 3 < h.count := by cases h <;> decide
  have addr : u.getReg .x8 = slot s := d.fresh.record
  refine ⟨d.pc,(d.regs _ (by decide)).trans d.ptr,(d.active before).root,d.index,?_,?_⟩
  · rw [addr,d.position.1,d.after.address (by omega : 1 ≤ j) (by omega) le_rfl]
  · rw [addr]
    exact d.tagged.2.1

theorem Pending.prior (d : Pending h A c j s u a) (space : Spacing h s)
    (lo : 1 ≤ k) (hi : k < 2*h.count) (lt : i < c k) : Keeps s u (A k+32*i) := by
  have size : 3 < h.count := by cases h <;> decide
  have := d.child
  obtain ⟨_,min,lim,max⟩ := d.layout.span lo hi lt
  have f := d.layout.inv.cells j (by omega) (by omega)
  have room := f.room d.room
  have cnt := f.count
  rw [d.layout.start j (by omega) (by omega)] at cnt
  intro r hr
  have pos : (w (A k+32*i+8*r)).toNat = A k+32*i+8*r := small (by omega)
  refine d.keep _ (by omega) ?_
  rcases lt_trichotomy k j with left|same|right
  · have := d.layout.ordered space lo left (by omega)
    omega
  · subst k
    omega
  · have := d.layout.ordered space (by omega) right hi
    omega

theorem Sound.pending (ok : Sound A c L s t) (l : Pending h A c j s u a)
    (r : Pending h A c j t v a) (left : Spacing h s) (right : Spacing h t) :
    Sound A c L u v := by
  refine ⟨⟨l.after,r.after,ok.book.cache.move (l.cache L) (r.cache L),?_⟩,?_⟩
  · intro k lo hi i lt
    obtain ⟨al,_,_,lim⟩ := l.layout.span lo hi lt
    exact (ok.book.rows k lo hi i lt).move al lim (fun _ => le_rfl) (fun _ hx => hx)
      (l.prior left lo hi lt) (r.prior right lo hi lt)
  · intro k lo hi i lt
    have keep := l.prior left lo hi lt
    have add : w (A k+32*i)+8 = w (A k+32*i+8) := by
      change w (A k+32*i)+w 8 = _
      unfold w
      rw [BitVec.ofNat_add]
    have low : u.getMem (w (A k+32*i)) = s.getMem (w (A k+32*i)) := keep 0 (by decide)
    have high : u.getMem (w (A k+32*i+8)) = s.getMem (w (A k+32*i+8)) := keep 1 (by decide)
    rw [Fit,add,low,high,← add]
    exact ok.fit k lo hi i lt

#print axioms Pending.safe
#print axioms Pending.stable
#print axioms Pending.copy
#print axioms Pending.cache
#print axioms Pending.transfer
#print axioms Pending.unchanged
#print axioms Pending.after
#print axioms Pending.active
#print axioms Pending.append
#print axioms Pending.prior
#print axioms Sound.pending
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
