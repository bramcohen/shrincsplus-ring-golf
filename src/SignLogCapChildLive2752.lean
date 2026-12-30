import SignLogCapChildLeaf2752
import SignLogCapTreeFrame2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan Signer.Scan.Stores
open Signer.OwnerMenu (Choices)
open Lower (children)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def LiveTip (s : MachineState) (x : Word) :=
  ∃ (g : Cached.Args) (old : MachineState), g.dest = x ∧ Cached.Valid g ∧ Menu.Bounds g old ∧
    g.owner.toNat < 2^(s.getMem 4376).toNat ∧
    (∀ i, i < 2 → s.getWord32 (g.link i) = (Cached.ptr g old i).truncate 32) ∧
    (∀ i, i < 2 → s.getMem (Cached.ptr g old i+56) ≠ 0)

variable {entry s t : MachineState} {q : Hash} {x : Word}

theorem LiveTip.move (live : LiveTip s x) (keep : Retained s t)
    (heightEq : t.getMem 4376 = s.getMem 4376)
    (pair : t.getMem (x+16) = s.getMem (x+16)) : LiveTip t x := by
  obtain ⟨g,old,rfl,v,b,act,links,flags⟩ := live
  refine ⟨g,old,rfl,v,b,by rw [heightEq]; exact act,?_,?_⟩
  · intro i hi
    have al := v.aligned
    have room := v.hi
    have h16 : (16 : Word).toNat = 16 := rfl
    have addr : alignToDword (g.link i) = g.dest + 16 := by
      apply BitVec.eq_of_toNat_eq
      rw [alignToDword_toNat,v.link_nat hi,BitVec.toNat_add_of_lt (by omega)]
      omega
    rw [← links i hi,getWord32_eq,getWord32_eq,addr,pair]
  · intro i hi
    have slot : CacheSlot (Cached.ptr g old i) := by
      rw [Menu.ptr_half v hi]
      exact half_slot v.owner hi (b.half_index i hi)
    rw [keep _ slot (flags i hi) 56 (by decide)]
    exact flags i hi

theorem LiveTip.leaf (live : LiveTip t x) (ok : CacheOK q entry t)
    (ft : Frozen entry t) (c : Choices t) (small : payloadBound t x) : EntryTree t 0 x := by
  obtain ⟨g,old,rfl,v,b,act,links,flags⟩ := live
  let z := t.setReg .x17 g.dest
  have cert : CacheOK q entry z := ok
  have dst : z.getReg .x17 = g.dest := by simp [z,MachineState.setReg,MachineState.getReg]
  obtain ⟨menu,data⟩ := cert.opening v b (by rw [ft 4376 (.inl (by decide))] at act; exact act) dst (links 0 (by decide)) (links 1 (by decide)) flags c
  exact .leaf ⟨v.lo,v.hi,v.aligned⟩ small menu data

def LiveLeaves (s : MachineState) : Nat → Word → Prop
  | 0,x => LiveTip s x
  | j+1,x => LiveLeaves s j (children s x).1 ∧ LiveLeaves s j (children s x).2

structure OccupiedFrame (P : Word → Prop) (s t : MachineState) : Prop where
  height : t.getMem 4376 = s.getMem 4376
  keep : Retained s t
  first : ∀ x, P x → t.getMem x = s.getMem x
  second : ∀ x, P x → t.getMem (x+8) = s.getMem (x+8)
  pair : ∀ x, P x → t.getMem (x+16) = s.getMem (x+16)

theorem OccupiedFrame.move {P : Word → Prop} {j : Nat} (same : OccupiedFrame P s t)
    (tree : EntryTree s j x) (area : Allocated P s j x) (live : LiveLeaves s j x)
    (ok : CacheOK q entry t) (ft : Frozen entry t) (c : Choices t) :
    EntryTree t j x ∧ Allocated P t j x ∧ LiveLeaves t j x := by
  have keep {p : Word} (hp : P p) (small : payloadBound s p) : payloadBound t p := by
    unfold payloadBound PathWire.words
    rw [same.first p hp,same.second p hp]
    exact small
  induction tree with
  | @leaf p valid small menu data =>
    have leaf : LiveTip s p := live
    have next := leaf.move same.keep same.height (same.pair p area)
    exact ⟨next.leaf ok ft c (keep (p := p) area small),area,next⟩
  | @join p i valid small _ _ left right =>
    rw [Allocated] at area
    rw [LiveLeaves] at live
    obtain ⟨l,al,fl⟩ := left area.2.1 live.1
    obtain ⟨r,ar,fr⟩ := right area.2.2 live.2
    have eq : children t p = children s p := by
      simp only [children,same.pair p area.1]
    rw [Allocated,LiveLeaves,eq]
    refine ⟨.join valid (keep area.1 small) ?_ ?_,⟨area.1,al,ar⟩,fl,fr⟩
    · rw [eq]; exact l
    · rw [eq]; exact r

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
