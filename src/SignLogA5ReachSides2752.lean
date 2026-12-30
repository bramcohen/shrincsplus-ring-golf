import SignLogA5ReachSide2752

/-! Compose both physical side tests and the link frame. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores (Cached Menu)
open Cached (Args Valid ptr Side WalkRegs)
open Signer (MenuMiss)
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Hot addrOf halfSlot halfAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {g : Args} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25}


section
variable {j : ℕ}
private theorem Advanced.other (a : Advanced g j s t) (v : Valid g) (hi : j < 2)
    (z : Word) (hz : MenuMiss.SafeAt g.owner.toNat j z) (ne : z ≠ g.dest+16) :
    t.getMem z = s.getMem z := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (f _ hz).trans (w.other v hi z ne)

private theorem Advanced.saved (a : Advanced g j s t) (v : Valid g) (hi : j < 2) :
    Cached.saved t = Cached.saved s := by
  obtain ⟨u,w,f⟩ := a.mem
  rw [← w.saved v hi]
  unfold Cached.saved
  repeat' rw [f _ (Or.inl (Or.inl (by decide)))]

private theorem read_link (v : Valid g) (f : MenuMiss.FrameAt g.owner.toNat j s t)
    (m : Nat) (hj : m < 2) : t.getWord32 (g.link m) = s.getWord32 (g.link m) := by
  unfold MachineState.getWord32
  rw [f]
  left; right
  have := v.owner
  have := v.lo
  rw [alignToDword_toNat,v.link_nat hj]
  unfold MenuMiss.menu
  omega

private theorem Advanced.word (a : Advanced g j s t) (v : Valid g) (hi : j < 2) :
    t.getWord32 (g.link j) = (ptr g s j).truncate 32 := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (read_link v f j hi).trans w.word

private theorem Advanced.preserve (a : Advanced g 1 s t) (v : Valid g) :
    t.getWord32 (g.link 0) = s.getWord32 (g.link 0) := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (read_link v f 0 (by decide)).trans (Cached.first_survives v w)

private theorem Advanced.copy (a : Advanced g j s t) (valid : Valid g) (hi : j < 2) :
    KeptCopy s t := by
  obtain ⟨u,w,f⟩ := a.mem
  have first : HeapOnly s u := by
    intro q hq
    apply w.other valid hi
    rintro rfl
    rw [valid.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at hq
    have := valid.lo
    have := valid.hi
    omega
  have x := heapCopy first
  have y := QuarterPath.copy f valid.owner
  exact ⟨fun z hz => (y.inputs z hz).trans (x.inputs z hz),
    fun z l r => (y.labels z l r).trans (x.labels z l r)⟩

end

private theorem link (valid : Valid g) (a : Advanced g 0 s u) (b : Advanced g 1 u v)
    {l r : Word} (x : ptr g s 0 = l) (y : ptr g u 1 = r) : Linked g l r s v := by
  have f := a.copy valid (by decide)
  have e := b.copy valid (by decide)
  have high : Menu.High s u := fun z hz => f.inputs z (by omega)
  exact ⟨b.pc.trans rfl,b.side.toReady,(b.saved valid (by decide)).trans (a.saved valid (by decide)),
    by rw [b.preserve valid,a.word valid (by decide),x],by rw [b.word valid (by decide),y],
    fun z hz ne => (b.other valid (by decide) z (.inl hz) ne).trans
      (a.other valid (by decide) z (.inl hz) ne),b.walk.trans a.walk,
    ⟨fun z hz => (e.inputs z hz).trans (f.inputs z hz),
    fun z lo hi => (e.labels z lo hi).trans (f.labels z lo hi)⟩,x,((commonHalf high valid (i := 1) (by decide)).2.symm.trans y)⟩

theorem paySides (q : Hash) (valid : Valid g) (owner : g.owner.toNat = o.val)
    (data : MenuData h s t) (cache : Paired L s t) (size : Menu.Bounds g s)
    (la : OfferAt p s) (lb : OfferAt p t)
    (pc : s.pc = 0x6e00) (pc' : t.pc = 0x6e00) (l : Side g 0 s) (r : Side g 0 t) :
    ∃ u v n M, Meter q p s u n 48 114 ∧ Meter q p t v n 48 114 ∧
      Paired M u v ∧ L ⊆ M ∧ n + credit M ≤ 176 + credit L ∧
      ∃ x ∈ M, ∃ y ∈ M, 20 ≤ x.2.val ∧ 20 ≤ y.2.val ∧ Cached.Half (addrOf x) ∧ Cached.Half (addrOf y) ∧
        Linked g (addrOf x) (addrOf y) s u ∧ Linked g (addrOf x) (addrOf y) t v := by
  obtain ⟨a,b,n,N,one,two,mid,sub,cost,f,e,k,live,x,x'⟩ :=
    paySide q valid owner data cache size la lb 0 pc pc' l r
  have first := f.copy valid (by decide)
  have second := e.copy valid (by decide)
  obtain ⟨u,v,m,M,three,four,last,sub',cost',d,c,j,live',y,y'⟩ :=
    paySide q valid owner (data.move first second) mid (bounds first valid size)
      (la.move first.inputs) (lb.move second.inputs) 1 (f.pc.trans rfl) (e.pc.trans rfl) f.side e.side
  exact ⟨u,v,n+m,M,Meter.trans one three,Meter.trans two four,
    last,fun _ hz => sub' (sub hz),by omega,_,sub' live,_,live',by change 20 ≤ 20+25*(0 : Fin 2).val+k.val; omega,by change 20 ≤ 20+25*(1 : Fin 2).val+j.val; omega,x ▸ valid.half (i := 0) (by decide) s,
    y ▸ valid.half (i := 1) (by decide) a,link valid f d x y,link valid e c x' y'⟩

#print axioms Advanced.other
#print axioms Advanced.saved
#print axioms read_link
#print axioms Advanced.word
#print axioms Advanced.preserve
#print axioms Advanced.copy
#print axioms link
#print axioms paySides
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
