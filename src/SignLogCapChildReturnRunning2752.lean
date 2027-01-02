import SignLogCapChildBankReturn2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (MenuSame)
variable {X : OwnerData} {reserve : Nat}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (rebase tipValue)

theorem byteSame (a : MenuSame entry s) (lt : n < 616) (side : i < 2) :
    selectByte s n i = selectByte entry n i := by
  rw [selectByte,selectByte,MachineState.getByte,MachineState.getByte,a.high]
  rw [alignToDword_toNat,Signer.OwnerTip.w,bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem tipSame (a : MenuSame entry s) (tab : Menu.Table entry) (g : Hash)
    (lt : n < 616) (small : j < 64) :
    tipValue g s j (selectByte s n 0) (selectByte s n 1) =
    tipValue g entry j (selectByte entry n 0) (selectByte entry n 1) := by
  have low : selectByte entry n 0 < 25 := tab.1 (2*n) (by omega)
  have high : selectByte entry n 1 < 25 := by
    rw [selectByte,Nat.add_assoc]
    exact tab.1 (2*n+1) (by omega)
  rw [byteSame a lt (by decide : 0 < 2),byteSame a lt (by decide : 1 < 2)]
  rw [tipValue,tipValue,a 4320 (by decide) (.inl (by decide)),
    a.half_eq g small (by decide : 0 < 2) low,a.half_eq g small (by decide : 1 < 2) high]

theorem tipLimit (f : Frames h t c v) (leaf : h.count ≤ j) (hi : j < 2*h.count) :
    (childLayout h).cap j ≤ 616 := by
  have min : 2 ≤ h.count := by cases h <;> decide
  have lo : 2 ≤ j := by omega
  obtain ⟨cap,_,eq,limit⟩ := (f.placed.cells j (by omega) hi).capacity
  rw [f.placed.bases j lo hi,f.placed.limits j lo hi,
    Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot] at eq
  have := limit leaf
  omega

theorem Inputs.rebased (a : Inputs h g entry lists v) (f : Frames h t c v) (w : MachineState)
    (choices : Signer.OwnerMenu.Choices (rebase entry w)) :
    Inputs h g (rebase entry w) lists v := by
  have patch := MenuSame.patch entry w
  have dep := patch 4376 (by decide) (.inl (by decide))
  have pos := patch 4320 (by decide) (.inl (by decide))
  refine ⟨?_,choices,dep.trans a.depth,a.table.high (fun z hz => patch.high z (by omega)),?_⟩
  · rw [pos]
    refine ⟨a.listsOK.labels,a.listsOK.nodup,a.listsOK.cap,a.listsOK.join,?_⟩
    intro j leaf hi n live
    have min : 2 ≤ h.count := by cases h <;> decide
    have max := (Heap.width h).2
    have lt := live.trans_le ((a.listsOK.cap j (by omega) hi).trans (tipLimit f leaf hi))
    rw [tipSame patch a.table g lt (by omega : j-h.count < 64)]
    exact a.listsOK.tip j leaf hi n live
  · intro k hk
    rw [patch.degree_eq]
    exact a.degree k hk
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open TopSeek (word)
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site (head)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
variable {X : OwnerData} {reserve : Nat}

open Heap (Update)

theorem ownerBoundaryKeep (out : Boundary (.owner l) s t) (z : Word)
    (lo : 0x101000 ≤ z.toNat) (hi : z.toNat < 0x103000)
    (ne : z ≠ framePtr 1+24) : t.getMem z = s.getMem z :=
  out.keep z (by unfold Site.safe; omega) ne

theorem ownerUpdate (out : Boundary (.owner l) s t) : Update s t 1 0 := by
  have head := ownerBoundaryKeep out (framePtr 1) (by decide) (by decide) (by decide)
  refine ⟨by decide,?_,?_,fun z lo hi _ ne => ownerBoundaryKeep out z lo hi ne⟩
  · rw [TopSeek.first,TopSeek.first,head]
  · rw [endAt,endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
        BitVec.add_zero,head,Nat.mul_zero,Nat.add_zero]

theorem boundaryPlaced (out : Boundary (.owner l) s t) (pl : Placed (childLayout h) h s c) :
    Placed (childLayout h) h t c := by
  have upd := ownerUpdate out
  have hi : 1 < 2*h.count := by cases h <;> decide
  have moved := pl.toInventory.move upd (by simpa using (pl.cells 1 le_rfl hi).size)
  have eq : Heap.bump c 1 0 = c := by funext i; simp [Heap.bump]
  rw [eq] at moved
  exact pl.move moved upd

theorem ownerAppended (pl : Placed (childLayout h) h s c) (upd : Update s t j 1)
    (lo : 2 ≤ j) (hi : j < 2*h.count) (room : c j < (childLayout h).cap j) :
    Placed (childLayout h) h t (bump c j) := by
  have inc := pl.toInventory.append upd (by omega) hi (pl.room lo hi room)
  have eq : Heap.bump c j 1 = bump c j := by
    funext r
    simp only [Heap.bump,bump]
    split <;> simp
  rw [eq] at inc
  exact pl.move inc upd
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (endAt)
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open TopSeek (word)
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
open Alias29.U2752.LogHeads.Bucket.Site (head)
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
variable {X : OwnerData} {reserve : Nat}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (afterEnd)
open Heap (Update)

theorem BankReturn.changed {w : MachineState}
    (ret : BankReturn h g entry l p veto b n y s w)
    (side : j = if b then 2 else 3) (ptr : s.getReg .x4 = framePtr j) :
    ∃ z, Update s z j 1 ∧ Boundary (.owner l) z w := by
  obtain ⟨t,u,link,mem,_,_,addr,call,cell,ins,out,_,_,_⟩ := ret
  have eq : (Site.owner l).childFrame b = framePtr j := by rw [side]; cases b <;> rfl
  have near : j < 4 := by rw [side]; cases b <;> decide
  have low := ((childLayout h).pool.link cell).1
  have small : (framePtr j).toNat < 0x103000 := by rw [Lazy.frame_nat (by omega)]; omega
  have high : 0x101000 ≤ (framePtr j).toNat := by rw [Lazy.frame_nat (by omega)]; omega
  refine ⟨_,⟨by omega,?_,?_,?_⟩,out⟩
  · have start := ins.item (childLayout h).pool cell call.node 0
    rw [Site.itemPtr,Site.itemPtr,eq,show BitVec.ofNat 64 (32*0) = 0#64 from rfl,
      BitVec.add_zero,BitVec.add_zero] at start
    rw [start,TopSeek.first,TopSeek.first,mem.frames _ (by omega) (by omega)]
  · have last := afterEnd call (childLayout h).pool ins out
    rw [eq,addr] at last
    have align : (framePtr j).toNat % 8 = 0 := by rw [Lazy.frame_nat (by omega)]; omega
    have endWord : word w (framePtr j) 4 = TopHash.slot s + 32 :=
      (TopSeek.word_eq_getWord32 align w 4).trans last
    have head := ownerBoundaryKeep out (framePtr j) high small (by rw [side]; cases b <;> decide)
    rw [word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero,head] at endWord
    have valid := mem.valid.2.1
    have off : (32 : Word).toNat = 32 := rfl
    have fin := congrArg BitVec.toNat endWord
    rw [BitVec.toNat_add_of_lt (by omega),Heap.slot_eq ptr,off] at fin
    rw [endAt,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
    exact fin
  · intro z lo hi ne _
    exact (ins.keepChild call.node z (by rintro rfl; omega) (by rw [eq]; exact ne)).trans
      (mem.frames z (by omega) (by omega))

theorem BankReturn.framePair {w : MachineState}
    (ret : BankReturn h g entry l p veto b n y s w)
    (side : j = if b then 2 else 3) (ptr : s.getReg .x4 = framePtr j)
    (f : Frames h s c v) (room : c j < (childLayout h).cap j)
    (filled : (childLayout h).Filled (bump c j) (remaining h) (parentMod h) v w) :
    Frames h w (bump c j) v := by
  obtain ⟨z,upd,out⟩ := ret.changed side ptr
  have lo : 2 ≤ j := by rw [side]; cases b <;> decide
  have hi : j < 2*h.count := by rw [side]; cases b <;> cases h <;> decide
  have mid := ownerAppended f.placed upd lo hi room
  have first : Static h z := f.fields.move upd.bound upd.keep
  exact ⟨boundaryPlaced out mid,first.move (ownerUpdate out).bound (ownerUpdate out).keep,filled⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
variable {X : OwnerData} {reserve : Nat}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (afterKeep)

theorem BankReturn.keptCursor (ret : BankReturn h g entry l p veto b n y s t)
    (lo : 2 ≤ i) (hi : i < h.count) :
    t.getMem (framePtr i+24) = s.getMem (framePtr i+24) := by
  obtain ⟨z,u,link,mem,_,_,_,call,cell,ins,out,_⟩ := ret
  have max := (Heap.width h).2
  have addr := Lazy.frame_nat (j := i) (by omega)
  have off : (24 : Word).toNat = 24 := rfl
  have pos : (framePtr i+24).toNat = 0x101000+64*i+24 := by
    rw [BitVec.toNat_add_of_lt (by omega),addr,off]
  have root : ((Site.owner l).rootAddr+24).toNat = 0x101040+24 := rfl
  have child : ((Site.owner l).childFrame b).toNat = if b then 0x101080 else 0x1010c0 := by
    cases b <;> rfl
  refine (afterKeep call (childLayout h).pool cell ins out _ (by omega) (by omega) ?_ ?_).trans
    (mem.frames _ (by omega) (by omega))
  · intro eq
    rw [eq] at pos
    omega
  · intro eq
    rw [eq,child] at pos
    split at pos <;> omega

theorem BankReturn.spent_next (ret : BankReturn h g entry l p veto b n y s t)
    (side : j = if b then 2 else 3) (c : Nat → Nat) :
    spent h t (bump c j) = spent h s c + 800 := by
  have lo : 2 ≤ j := by rw [side]; cases b <;> decide
  have near : j < 4 := by rw [side]; cases b <;> decide
  have min : 4 ≤ h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  refine spent_change lo (by omega) (fun i ne => by simp [bump,ne])
    (fun _ low high _ => ret.keptCursor low high) ?_
  simp only [costAt,show bump c j j = c j + 1 by simp [bump],if_pos hi,if_neg (Nat.not_le.mpr near),
    tested_same (h := h) (ret.keptCursor lo hi)]
  omega
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {b : Bool} {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt}
  {u : MachineState} {d : Nat → Nat}
variable {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}
    {xs ys : List RowLabel} {r : Nat} {q : Word}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site
  (OwnerData ReadyArrival Insertion Inserted Boundary raised LinkCell)
variable {X : OwnerData} {reserve : Nat}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (afterReady rebase)

theorem RootHit.returnRunning (hit : RootHit l h g entry lists v j s c)
    (inputs : Inputs h g entry lists v)
    (side : j = if b then 2 else 3)
    (ret : BankReturn h g entry l p veto b n y s t)
    (filled : (childLayout h).Filled (bump c j) (remaining h) (parentMod h) v t) :
    Running h g (rebase entry t) lists v (fun _ => True) t (bump c j) ∧
    Inputs h g (rebase entry t) lists v ∧
    spent h t (bump c j) = spent h s c + 800 := by
  have lo : 2 ≤ j := by rw [side]; cases b <;> decide
  have hi : j < 2*h.count := by rw [side]; cases b <;> cases h <;> decide
  have room := hit.live.trans_le (inputs.listsOK.cap j lo hi)
  have frames := ret.framePair side hit.ptr hit.run.frames room filled
  have wait : Waiting h lists v (fun _ => True) t (bump c j) :=
    hit.waiting.same fun _ low high _ => ret.keptCursor low high
  have cost := ret.spent_next side c
  obtain ⟨z,u,link,_,cache,fr,_,call,cell,ins,out,fixed,ready,menu⟩ := ret
  obtain ⟨_,_,frozen,ok,choices,_⟩ :=
    afterReady call (childLayout h).pool cell ins out fixed menu cache fr inputs.choices
  exact ⟨⟨frames,wait,ready,frozen,ok,out.ref.symm.trans out.node,out.mode,out.twins⟩,
    inputs.rebased frames t choices,cost⟩
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
