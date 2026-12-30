import OwnerTipFrame2752
import SignMenuRun2752

/-! Call the actual menu at each owner height with the frame's owner
number and the byte length of the older list. -/

namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OwnerTip Scan.Stores
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 800000

variable {s t u v : MachineState} {p : Word} {f a n : Nat} {q : Hash}

def Site (p : Word) := p = 0x789c ∨ p = 0x8080 ∨ p = 0x88e4

theorem Site.code_at (h : Site p) : CodeAt Signer.image p OwnerTip.code := by
  rcases h with rfl|rfl|rfl
  · exact OwnerTip.height4
  · exact OwnerTip.height5
  · exact OwnerTip.height6

theorem Site.even (h : Site p) : (p+28) &&& ~~~1#64 = p+28 := by
  rcases h with rfl|rfl|rfl <;> decide

structure Entry (s : MachineState) (p : Word) (f a n : Nat) : Prop
    extends OwnerTip.Ready s f a n where
  site : Site p
  pc : s.pc = p
  frame_lo : 0x101000 ≤ f
  list_lo : 0x104000 ≤ a
  list_hi : a+32*n+32 ≤ 0x800000
  owner : read s (f+40) < 64
  count : n < 616
  ports : Cached.Ports s
  table : Menu.Table s
  degree : ∀ j < 2, MenuMiss.degree s j ≤ 7

/-- An entry at any tip address p, for any image holding the tip code there. -/
structure EntryOn (s : MachineState) (p : Word) (f a n : Nat) : Prop
    extends OwnerTip.Ready s f a n where
  pc : s.pc = p
  frame_lo : 0x101000 ≤ f
  list_lo : 0x104000 ≤ a
  list_hi : a+32*n+32 ≤ 0x800000
  owner : read s (f+40) < 64
  count : n < 616
  ports : Cached.Ports s
  table : Menu.Table s
  degree : ∀ j < 2, MenuMiss.degree s j ≤ 7

theorem Entry.on (e : Entry s p f a n) : EntryOn s p f a n :=
  ⟨e.toReady,e.pc,e.frame_lo,e.list_lo,e.list_hi,e.owner,e.count,e.ports,e.table,e.degree⟩

def args (s : MachineState) (f a n : Nat) : Cached.Args :=
  ⟨w (a+32*n), w (read s (f+40)), w (32*n)⟩

theorem EntryOn.valid (e : EntryOn s p f a n) : Cached.Valid (args s f a n) := by
  have lo := e.list_lo
  have hi := e.list_hi
  have al := e.records
  have own := e.owner
  have cnt := e.count
  constructor <;> dsimp only [args] <;> rw [small (by omega)] <;> omega

theorem Entry.valid (e : Entry s p f a n) : Cached.Valid (args s f a n) := e.on.valid

def halves (s : MachineState) (f a n : Nat) :=
  Menu.halfPrice (args s f a n) s 0 + Menu.halfPrice (args s f a n) s 1

def reply (q : Hash) (s u : MachineState) (f a n : Nat) :=
  q (Menu.rootRequest (args s f a n) s u)

def Outside (s : MachineState) (f : Nat) (z : Word) :=
  (z.toNat < 0x1928 ∨ 0x1980 ≤ z.toNat) ∧ MenuMiss.Safe (read s (f+40)) z

theorem Entry.outside (e : Entry s p f a n) (z : Word) (hz : 0x100000 ≤ z.toNat) :
    Outside s f z := by
  have h := e.owner
  unfold Outside MenuMiss.Safe MenuMiss.menu
  omega

def Saved (s t : MachineState) := ∀ r : Reg, r ∈ [.x3,.x4,.x6,.x7,.x28,.x29,.x30,.x31] →
  t.getReg r = s.getReg r

/-- u is the actual state at the root HASH setup. v is the menu return. -/
structure Back (q : Hash) (s u v : MachineState) (p : Word) (f a n : Nat) : Prop
    extends OwnerTip.Returned v p f a n where
  ports : Cached.Ports v
  saved : Saved s v
  link : v.getReg .x1 = p+28
  divisor : v.getReg .x27 = s.getReg .x27
  twins : v.getReg .x26 = s.getReg .x26
  root : Cached.Root (args s f a n) (reply q s u f a n) v
  left : v.getWord32 ((args s f a n).link 0) = (Cached.ptr (args s f a n) s 0).truncate 32
  right : v.getWord32 ((args s f a n).link 1) = (Cached.ptr (args s f a n) s 1).truncate 32
  position : v.getMem 0x2008 = s.getMem 4320
  mem : ∀ z : Word, Outside s f z →
    (z.toNat < a+32*n ∨ a+32*n+24 ≤ z.toNat) → v.getMem z = s.getMem z

private theorem preserved (call : Calling s t p f a n) (out : Menu.Returned (Cached.args t) t v)
    (e : EntryOn s p f a n) (even : (p+28) &&& ~~~1#64 = p+28) :
    OwnerTip.Returned v p f a n ∧ Saved s v ∧ v.getReg .x1 = p+28 := by
  have regs := out.registers
  simp only [Cached.regs, Prod.mk.injEq] at regs
  obtain ⟨h1,h3,h4,h6,h7,h8,h9,h28,h29,h30,h31⟩ := regs
  refine ⟨call.returned e.toReady out.pc even h4 h8 h9,?_,h1.trans call.link⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact Eq.trans (by assumption) (call.keep _ (by decide))

private theorem same (e : EntryOn s p f a n) (call : Calling s t p f a n)
    (out : Menu.Returned (args s f a n) t v) (z : Word) (away : Outside s f z)
    (other : z.toNat < a+32*n ∨ a+32*n+24 ≤ z.toNat) : v.getMem z = s.getMem z := by
  have own := e.owner
  have hi := e.room
  have ja : (args s f a n).dest.toNat = a+32*n := small (by omega)
  refine (out.frame z away.1 ?_ ⟨?_,?_⟩ ?_).trans (congrFun call.mem z)
  · dsimp only [args]
    rw [small (by omega)]
    exact away.2
  · rintro rfl; omega
  · rintro rfl
    rw [e.valid.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at other
    omega
  · rintro rfl
    rw [e.valid.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at other
    omega

/-- The seven tip instructions on an image holding the tip code at p, then the whole
menu on an image holding the menu. -/
theorem front_split {tip im : Image} [MenuCode im] (hc : CodeAt tip p OwnerTip.code)
    (even : (p+28) &&& ~~~1#64 = p+28) (q : Hash) (e : EntryOn s p f a n) :
    ∃ t u v, Steps tip s 7 7 t ∧ t.pc = 0x6da8 ∧
      MenuMiss.PathOn im q t u (halves s f a n) ∧ u.pc = 0x6f60 ∧ MenuMiss.PathOn im q u v 1 ∧
      Back q s u v p f a n := by
  obtain ⟨t, first, c⟩ := OwnerTip.prepare hc e.pc e.toReady
  have arg : Cached.args t = args s f a n := by
    rw [Cached.args, c.dst, c.owner, c.offset]
    rfl
  have valid : Cached.Valid (Cached.args t) := arg.symm ▸ e.valid
  have ports : Cached.Ports t := ⟨(c.keep _ (by decide)).trans e.ports.state,
    (c.keep _ (by decide)).trans e.ports.mode,(c.keep _ (by decide)).trans e.ports.src,
    (c.keep _ (by decide)).trans e.ports.len,(c.keep _ (by decide)).trans e.ports.dst⟩
  have table : Menu.Table t := e.table.keep (fun z _ => congrFun c.mem z)
  have deg (j : Nat) (hj : j < 2) : MenuMiss.degree t j ≤ 7 := by
    rw [MenuMiss.degree,MachineState.getMem,c.mem]
    exact e.degree j hj
  obtain ⟨u,v,head,pc,tail,out,root,divisor⟩ := Menu.call_walk (im := im) q c.pc ports valid (table.bounds valid deg)
  obtain ⟨back,saved,link⟩ := preserved c out e even
  rw [arg] at head out root
  have ptr (j : Nat) : Cached.ptr (args s f a n) t j = Cached.ptr (args s f a n) s j := by
    rw [Cached.ptr,Cached.ptr,MachineState.getByte,MachineState.getByte,
      MachineState.getMem,MachineState.getMem,c.mem]
  have before := head
  simp only [Menu.halfPrice,ptr,MachineState.getMem,c.mem,Nat.zero_add] at before
  have left := out.left
  have right := out.right
  rw [ptr] at left right
  rw [Menu.rootRequest,ptr,ptr] at root
  exact ⟨t,u,v,first,c.pc,before,pc,tail,back,out.ports,saved,link,divisor.trans (c.keep _ (by decide)),
    out.x26.trans (c.keep _ (by decide)),root,left,right,
    out.position.trans (congrFun c.mem _),same e c out⟩

/-- The tip call and the whole menu, on one image holding both. -/
theorem front_on {im : Image} [MenuCode im] (hc : CodeAt im p OwnerTip.code)
    (even : (p+28) &&& ~~~1#64 = p+28) (q : Hash) (e : EntryOn s p f a n) :
    ∃ u v, MenuMiss.PathOn im q s u (halves s f a n) ∧ u.pc = 0x6f60 ∧ MenuMiss.PathOn im q u v 1 ∧
      Back q s u v p f a n := by
  obtain ⟨t,u,v,first,_,head,pc,tail,back⟩ := front_split (im := im) hc even q e
  exact ⟨u,v,by simpa using (MenuMiss.PathOn.steps first).trans head,pc,tail,back⟩

theorem front (q : Hash) (e : Entry s p f a n) :
    ∃ u v, MenuMiss.Path q s u (halves s f a n) ∧ u.pc = 0x6f60 ∧ MenuMiss.Path q u v 1 ∧
      Back q s u v p f a n := by
  obtain ⟨u,v,head,pc,tail,back⟩ := front_on e.site.code_at e.site.even q e.on
  exact ⟨u,v,head.piece,pc,tail.piece,back⟩

#print axioms front_split
#print axioms front_on
#print axioms front

end Alias29.U2752.Signer.OwnerMenu
