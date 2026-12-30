import SignLogA5Half2752

/-! See SignLogA5MenuSides2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Cached (Args Valid ptr Side WalkRegs)
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Hot addrOf halfSlot halfAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {g : Args} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25}

section Frame
variable {j : ℕ}
private theorem asWord (x : Word) : x = Alias29.U2752.Signer.MenuMiss.w x.toNat := by
  rw [Alias29.U2752.Signer.MenuMiss.w,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem ownerBase (g : Args) : g.base = Alias29.U2752.Signer.MenuMiss.w (Alias29.U2752.Signer.MenuMiss.menu g.owner.toNat) := by
  have e := asWord g.owner
  change (g.owner <<< (13:Nat)) + Alias29.U2752.Signer.MenuMiss.w 0x80000 = _
  conv_lhs => rw [e,Alias29.U2752.Signer.MenuMiss.shl,Alias29.U2752.Signer.MenuMiss.add]
  rw [Alias29.U2752.Signer.MenuMiss.menu,show g.owner.toNat*2^13+0x80000 = 0x80000+8192*g.owner.toNat by omega]

theorem selected (v : Valid g) (hi : j < 2) (s : MachineState) :
    ptr g s j = Alias29.U2752.Signer.MenuMiss.half g.owner.toNat j (s.getByte (g.table j)).toNat := by
  have := v.owner
  apply BitVec.eq_of_toNat_eq
  rw [Alias29.U2752.Signer.Scan.Stores.Cached.ptr,v.half_nat hi,Alias29.U2752.Signer.MenuMiss.half,Alias29.U2752.Signer.MenuMiss.w,Alias29.U2752.Signer.MenuMiss.menu,
    bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem returned {k : Nat} (c : Alias29.U2752.Signer.Scan.Stores.Cached.Side g j s)
    (out : Alias29.U2752.Signer.MenuMiss.Filled g.owner.toNat j k s t) :
    Alias29.U2752.Signer.Scan.Stores.Cached.Side g j t ∧ Alias29.U2752.Signer.Scan.Stores.Cached.WalkRegs s t :=
  ⟨⟨⟨⟨(out.regs _ (by decide)).trans c.state,(out.regs _ (by decide)).trans c.mode,
    (out.regs _ (by decide)).trans c.src,(out.regs _ (by decide)).trans c.len,
    (out.regs _ (by decide)).trans c.dst⟩,(out.regs _ (by decide)).trans c.radix,
    (out.regs _ (by decide)).trans c.owner,(out.regs _ (by decide)).trans c.base,
    (out.regs _ (by decide)).trans c.dest⟩,(out.regs _ (by decide)).trans c.side,
    (out.regs _ (by decide)).trans c.table⟩,⟨out.regs _ (by decide),out.regs _ (by decide)⟩⟩

theorem heapCopy (a : HeapOnly s t) : KeptCopy s t :=
  ⟨fun z hz => a z (by omega),fun z lo hi => a z (.inl (by omega))⟩

theorem bounds (a : KeptCopy s t) (valid : Valid g) (b : Alias29.U2752.Signer.Scan.Stores.Menu.Bounds g s) : Alias29.U2752.Signer.Scan.Stores.Menu.Bounds g t := by
  have high : Alias29.U2752.Signer.Scan.Stores.Menu.High s t := fun z hz => a.inputs z (by omega)
  constructor
  · intro j hj
    rw [(commonHalf high valid hj).1]
    exact b.half_index j hj
  · intro k hk j hj
    rw [commonNonce high hk hj]
    exact b.nonce k hk j hj
  · intro j hj
    rw [Alias29.U2752.Signer.MenuMiss.degree,a.inputs 5120 (by decide)]
    exact b.degree j hj
end Frame

theorem location (valid : Valid g) (owner : g.owner.toNat = o.val)
    (key : (s.getByte (g.table i.val)).toNat = k.val) :
    ptr g s i.val = addrOf (halfSlot o i k) := by
  rw [selected valid i.isLt,halfAddr,owner,key]

structure Arrived (g : Args) (j : ℕ) (s t : MachineState) : Prop where
  pc : t.pc = 0x6f50
  side : Side g j t
  frame : Alias29.U2752.Signer.MenuMiss.FrameAt g.owner.toNat j s t
  regs : WalkRegs s t

private theorem input (a : Probe.Tested g i.val s u) (valid : Valid g)
    (owner : g.owner.toNat = o.val) (key : (s.getByte (g.table i.val)).toNat = k.val) :
    Alias29.U2752.Signer.MenuMiss.Input o.val i.val k.val u ∧ u.getReg .x8 = Alias29.U2752.Signer.MenuMiss.w k.val := by
  have c := a.side
  have loc := location (i := i) (k := k) valid owner key
  rw [halfAddr] at loc
  have own : u.getReg .x9 = Alias29.U2752.Signer.MenuMiss.w o.val := by rw [c.owner,← owner]; exact asWord _
  have base : u.getReg .x19 = Alias29.U2752.Signer.MenuMiss.w (Alias29.U2752.Signer.MenuMiss.menu o.val) := by rw [c.base,ownerBase,owner]
  exact ⟨⟨by rw [← owner]; exact valid.owner,i.isLt,k.isLt,c.state,c.radix,c.mode,own,
    c.src,c.len,c.dst,base,c.side,a.half.trans loc⟩,a.index.trans ((Alias29.U2752.Signer.MenuMiss.byte _).trans (congrArg Alias29.U2752.Signer.MenuMiss.w key))⟩

private theorem arrive (side : Side g i.val s) (owner : g.owner.toNat = o.val)
    (f : Alias29.U2752.Signer.MenuMiss.Filled o.val i.val k.val s t) : Arrived g i.val s t := by
  rw [← owner] at f
  have out := returned side f
  exact ⟨f.pc,out.1,f.precise,out.2⟩

private theorem branch (a : Probe.Tested g i.val s u)
    (flags : ∀ x, Hot s x ↔ x ∈ L) (loc : ptr g s i.val = addrOf (halfSlot o i k)) :
    u.pc = if halfSlot o i k ∈ L then 0x6f50 else 0x6e30 := by
  rw [a.pc,Probe.target,loc]
  have iff := flags (halfSlot o i k)
  unfold Hot at iff
  by_cases e : s.getMem (addrOf (halfSlot o i k)+56) = 0
  · rw [if_pos e,if_neg (fun m => iff.mpr m e)]
  · rw [if_neg e,if_pos (iff.mp e)]

theorem route (q : Hash) (valid : Valid g) (owner : g.owner.toNat = o.val)
    (data : MenuData h s t) (cache : Paired L s t)
    (a : Probe.Tested g i.val s u) (b : Probe.Tested g i.val t v)
    (key : (s.getByte (g.table i.val)).toNat = k.val) (size : Alias29.U2752.Signer.Scan.Stores.Menu.Bounds g s)
    (la : OfferAt p s) (lb : OfferAt p t) :
    ∃ l r len M, good q ownerStop (.leaf p) u l len ∧ good q ownerStop (.leaf p) v r len ∧
      Paired M l r ∧ L ⊆ M ∧ halfSlot o i k ∈ M ∧ len + credit M ≤ 72 + credit L ∧
      Arrived g i.val u l ∧ Arrived g i.val v r := by
  have key' : (t.getByte (g.table i.val)).toNat = k.val := by
    rw [(commonHalf data.high valid i.isLt).1,key]
  have x := a.heap valid i.isLt
  have y := b.heap valid i.isLt
  have stage := cache.move (Cache.Keep.heap L x) (Cache.Keep.heap L y)
  have l := branch a cache.left (location (i := i) (k := k) valid owner key)
  have r := branch b cache.right (location (i := i) (k := k) valid owner key')
  by_cases hit : halfSlot o i k ∈ L
  · rw [if_pos hit] at l r
    exact ⟨u,v,0,L,goodRefl,goodRefl,stage,fun _ hx => hx,hit,by omega,
      ⟨l,a.side,fun _ _ => rfl,rfl,rfl⟩,r,b.side,fun _ _ => rfl,rfl,rfl⟩
  rw [if_neg hit] at l r
  obtain ⟨left,lk⟩ := input a valid owner key
  obtain ⟨right,rk⟩ := input b valid owner key'
  have same := data.move (heapCopy x) (heapCopy y)
  have ok := bounds (heapCopy x) valid size
  obtain ⟨l',r',len,M,pre,post,pair,sub,live,cost,first,second⟩ :=
    HalfPath.fillBoth q same stage hit left right l r lk rk
      (la.move (heapCopy x).inputs) (lb.move (heapCopy y).inputs) (ok.nonce k.val k.isLt) ok.degree
  exact ⟨l',r',len,M,pre,post,pair,sub,live,cost,arrive a.side owner first,arrive b.side owner second⟩

#print axioms selected
#print axioms heapCopy
#print axioms bounds
#print axioms location
#print axioms route
#print axioms asWord
#print axioms ownerBase
#print axioms returned
#print axioms input
#print axioms arrive
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
