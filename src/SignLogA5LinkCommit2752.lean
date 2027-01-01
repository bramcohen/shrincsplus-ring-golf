import SignLogA5LinkReads2752

/-! See SignLogA5LinkCell2752.md. -/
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

open Stores.Owner.LogRows (committed committed_update)
variable {A c : ℕ → ℕ} {q : Word} {x : BitVec 32} {L : Finset (Slot h)}
  {b d : MachineState} {a : BitVec 256}

structure Linked (h : Height) (s t : MachineState) (j : ℕ) (q : Word) (x : BitVec 32) : Prop where
  update : Update s t j 1
  stable : StableWords s t
  written : LinkedAt s t q x
  staticWords : ∀ z : Word, z.toNat < 0x101000 → t.getMem z = s.getMem z

theorem linked (inv : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (helper : HeapOnly s t) (save : AtSave h t j (c j)) (mem : t.mem = (s.setWord32 q x).mem) :
    Linked h s (committed h t) j q x := by
  have := width h
  have bound : j < 128 := by omega
  have f := committed_update ((helper.inventory inv).cells j lo hi) bound save.node save.addr save.room
  refine ⟨⟨bound,f.start.trans (helper.update.first bound),?_,?_⟩,helper.stable.trans (commitStable save bound),committedLink save bound mem,?_⟩
  · rw [f.finish,helper.update.length bound]
    split <;> omega
  · intro z low high ne diff
    exact (f.keep z low high ne diff).trans (helper z (.inl (by omega)))
  · intro z hz
    have loc := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat bound
    have off : (4 : Word).toNat = 4 := rfl
    have addr : 0x101000 ≤ (alignToDword (t.getReg .x4+4)).toNat := by
      rw [save.node,alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
      omega
    change (t.setWord32 (t.getReg .x4+4) ((t.getReg .x8+32).truncate 32)).getMem z = _
    rw [setWord32_eq,MachineState.getMem_setMem_ne (by rintro rfl; omega)]
    exact helper z (.inl (by omega))

theorem Linked.copy (l : Linked h s t j q x) : KeptCopy s t :=
  ⟨l.stable.quiet.low,fun z _ hi => l.staticWords z (by omega)⟩

theorem Linked.transfer (l : Linked h s t j q x) : Transfer h s t :=
  Transfer.update h l.update l.stable (l.staticWords _ (by decide))

theorem StagedFor.beforeLink {D : MenuRelation} (st : StagedFor D h A c L p j b d s t a) (lo : 1 ≤ k) (hi : k < 2*h.count)
    (lt : i < bump c j 1 k) :
    Cell A (bump c j 1) L s t k (A k+32*i) ∧ Fit s (w (A k+32*i)) := by
  by_cases old : i < c k
  · obtain ⟨al,_,_,lim⟩ := st.sound.book.left.span lo hi old
    exact ⟨(st.sound.book.rows k lo hi i old).move al lim
      (by intro z; unfold bump; split <;> omega) (fun _ hx => hx)
      (fun _ _ => rfl) (fun _ _ => rfl),st.sound.fit k lo hi i old⟩
  have eq : k = j := by by_contra ne; rw [bump,if_neg ne] at lt; contradiction
  subst k
  rw [bump,if_pos rfl] at lt
  rw [show i = c j by omega]
  exact ⟨st.cell,by rw [← st.left.position.1]; exact st.left.tagged.2.2⟩

theorem StagedFor.commit {D : MenuRelation} [MenuMoves D] (st : StagedFor D h A c L p j b d s t a) (term : Terminal h A c s j q)
    (l : Linked h s u j q x) (r : Linked h t v j q x) :
    Sound A (bump c j 1) L u v ∧ ContextFor D h p u v := by
  have size : 3 < h.count := by cases h <;> decide
  have := term.child
  have lo : 1 ≤ j := by omega
  have hi : j < 2*h.count := by omega
  have room : endAt t j < limitAt t j := by
    rw [st.context.desc.limits j lo hi,st.sound.book.frames.finish lo hi]
    exact term.room
  have left := st.sound.book.left.grow lo hi term.room l.update
  have right := st.sound.book.right.grow lo hi room r.update
  have lc : Cache.Keep L s u := Cache.Keep.region L (fun z _ lt => l.staticWords z (by omega))
  have rc : Cache.Keep L t v := Cache.Keep.region L (fun z _ lt => r.staticWords z (by omega))
  refine ⟨⟨⟨left,right,st.sound.book.cache.move lc rc,?_⟩,?_⟩,
    st.context.desc.move l.transfer r.transfer,MenuMoves.move st.context.data l.copy r.copy⟩
  · intro k low high i lt
    obtain ⟨al,min,_,max⟩ := left.span low high lt
    exact l.written.cell r.written min max al term.align (term.clear low high lt)
      (st.beforeLink low high lt).1
  · intro k low high i lt
    obtain ⟨_,min,_,max⟩ := left.span low high lt
    exact l.written.payload min max (term.clear low high lt) (st.beforeLink low high lt).2

#print axioms linked
#print axioms Linked.copy
#print axioms Linked.transfer
#print axioms StagedFor.beforeLink
#print axioms StagedFor.commit
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
