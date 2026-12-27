import SignOwnerHeapSeek

/-! A nonfull leaf dispatch uses the current count, owner number and
list location from inventory. The menu retains the other frames even
when its twin search marks a previously inserted record. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
open Attached.Route (WalkFrame OwnerInputs)
variable {q : Hash}

def baseAt (j : Nat) := 0x101000 + 64*j

theorem first_read (s : MachineState) (lt : j < 128) :
    beginAt s j = OwnerTip.read s (baseAt j) := by
  have a := word_read (f := 0x101000 + 64*j) (frame_span lt).1 s 0
  rw [Nat.add_zero,word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] at a
  exact a

theorem last_read (s : MachineState) (lt : j < 128) :
    endAt s j = OwnerTip.read s (baseAt j+4) :=
  word_read (f := 0x101000 + 64*j) (frame_span lt).1 s 4

theorem Active.tip (v : Active h s c) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (pc : s.pc = h.seek) (ptr : s.getReg .x4 = framePtr j) (room : endAt s j < limitAt s j) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = h.tip ∧ t.getReg .x4 = framePtr j ∧ Kept s t ∧
      Active h t c ∧ endAt t j < limitAt t j := by
  have low : 1 < h.count := by cases h <;> decide
  have := width h
  have lt : j < 128 := by omega
  have node : OpenNode s (framePtr j) 0 :=
    ⟨by rw [BitVec.ult,decide_eq_true_eq]; exact room,
      ((v.cells j (by omega) hi).leaf leaf).1⟩
  obtain ⟨t,run,here,pos,keep⟩ := node.test pc ptr (frame_span lt) v.root
    (Lazy.frame_ne (by omega) lt)
  refine ⟨_,run,here.trans (by cases h <;> rfl),pos,keep,v.kept keep,?_⟩
  rw [endAt,limitAt,word,word,MachineState.getMem,MachineState.getMem,keep.mem]
  exact room

theorem Active.entry (v : Active h s c) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (pc : s.pc = h.tip) (ptr : s.getReg .x4 = framePtr j) (room : endAt s j < limitAt s j)
    (params : Menu.Parameters s) :
    OwnerMenu.Entry s h.tip (baseAt j) (beginAt s j) (c j) ∧
      OwnerTip.read s (baseAt j+40) = j-h.count := by
  have := width h
  have lt : j < 128 := by omega
  have f := v.cells j (by omega) hi
  have first := f.low
  have high := f.high
  have last := f.count
  have next := f.room room
  obtain ⟨cap,_,eq,small⟩ := f.capacity
  have bound := small leaf
  have number : OwnerTip.read s (baseAt j+40) = j-h.count :=
    (word_read (f := 0x101000 + 64*j) (frame_span lt).1 s 40).symm.trans (f.leaf leaf).2
  refine ⟨⟨⟨ptr,?_,(first_read s lt).symm,(last_read s lt).symm.trans last.symm,f.align,
    ?_,by omega⟩,?_,pc,?_,first,by omega,?_,by omega,
    ⟨v.base,v.ports.mode,v.ports.src,v.ports.bytes,v.ports.dst⟩,params.table,params.digits⟩,
    number⟩
  · unfold baseAt; omega
  · unfold baseAt; omega
  · cases h <;> unfold OwnerMenu.Site <;> decide
  · unfold baseAt; omega
  · rw [number]; omega

variable {a f : Nat} {pc : Word}

theorem menu_keep (e : OwnerMenu.Entry s pc f a n) (out : OwnerMenu.Result q s u t pc f a n)
    (x : Word) (lo : 0x100000 ≤ x.toNat) (hi : x.toNat < 0x104000)
    (ne : x.toNat ≠ f) : t.getMem x = s.getMem x := by
  have := e.list_lo
  refine out.frame x (e.outside x lo) ne (.inl (by omega)) ?_
  intro i eq
  have := (OwnerTip.search_found eq).1
  omega

theorem menu_walk {A : Word → Prop} (e : OwnerMenu.Entry s pc f a n)
    (out : OwnerMenu.Result q s u t pc f a n) (support : ∀ x, A x → Retained x) :
    WalkFrame A s t := by
  have lo := e.frame_lo
  refine ⟨out.ports.state.trans e.ports.state.symm,out.saved _ (by decide),
    menu_keep e out _ (by decide) (by decide) ?_,menu_keep e out _ (by decide) (by decide) ?_,
    out.retained e support⟩
  · change 0x100000 ≠ f; omega
  · change 0x100010 ≠ f; omega

theorem menu_update (lt : j < 128) (e : OwnerMenu.Entry s pc (baseAt j) a n)
    (out : OwnerMenu.Result q s u t pc (baseAt j) a n) : Update s t j 1 := by
  refine ⟨lt,?_,?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    change beginAt t j = beginAt s j
    rw [first_read t lt,first_read s lt,out.start,e.first]
  · rw [last_read t lt,last_read s lt,out.last,e.last]
  · intro x lo hi ne _
    apply menu_keep e out x (by omega) (by omega)
    intro eq
    exact ne (BitVec.eq_of_toNat_eq (eq.trans (frame_nat lt).symm))

structure Served (h : Height) (q : Hash) (s u t : MachineState) (c : Nat → Nat)
    (j : Nat) : Prop where
  entry : OwnerMenu.Entry s h.tip (baseAt j) (beginAt s j) (c j)
  number : OwnerTip.read s (baseAt j+40) = j-h.count
  path : MenuMiss.Path q s t (Menu.price (OwnerMenu.args s (baseAt j) (beginAt s j) (c j)) s)
  call : u.pc = 0x6f60
  result : OwnerMenu.Result q s u t h.tip (baseAt j) (beginAt s j) (c j)
  pc : t.pc = loc h.seek 18
  ptr : t.getReg .x4 = framePtr j
  active : Active h t (bump c j 1)
  params : Menu.Parameters t
  update : Update s t j 1
  inputs : OwnerInputs s t

theorem Active.menu (v : Active h s c) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (pc : s.pc = h.tip) (ptr : s.getReg .x4 = framePtr j) (room : endAt s j < limitAt s j)
    (params : Menu.Parameters s) (q : Hash) : ∃ u t, Served h q s u t c j := by
  have := width h
  obtain ⟨e,number⟩ := v.entry leaf hi pc ptr room params
  obtain ⟨u,t,head,call,tail,out⟩ := OwnerMenu.run q e
  have update := menu_update (by omega) e out
  have inputs := OwnerInputs.menu e out
  refine ⟨u,t,e,number,head.trans tail,call,out,?_,(out.saved _ (by decide)).trans ptr,
    ⟨v.toInventory.append update (by omega) hi room,out.ports.state,
      (out.saved _ (by decide)).trans v.root,(out.saved _ (by decide)).trans v.pass,
      ⟨out.ports.mode,out.ports.src,out.ports.len,out.ports.dst,out.divisor.trans v.ports.radix⟩⟩,
    params.keep (fun x hx => inputs x (by omega)) (inputs _ (by decide)),update,inputs⟩
  rw [out.pc,OwnerTip.dispatch,v.pass,if_pos rfl]
  cases h <;> rfl

#print axioms Active.tip
#print axioms Active.menu
#print axioms menu_walk
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
