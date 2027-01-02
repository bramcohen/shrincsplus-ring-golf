import Uniform2752NonceTrackedRoute
import SignLogA5MenuSides2752

/-! NonceTrackedTip2752. -/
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


section
variable {j : ℕ}
private theorem Advanced.other (a : Advanced g j s t) (v : Valid g) (hi : j < 2)
    (z : Word) (hz : Alias29.U2752.Signer.MenuMiss.SafeAt g.owner.toNat j z) (ne : z ≠ g.dest+16) :
    t.getMem z = s.getMem z := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (f _ hz).trans (w.other v hi z ne)

private theorem Advanced.saved (a : Advanced g j s t) (v : Valid g) (hi : j < 2) :
    Alias29.U2752.Signer.Scan.Stores.Cached.saved t = Alias29.U2752.Signer.Scan.Stores.Cached.saved s := by
  obtain ⟨u,w,f⟩ := a.mem
  rw [← w.saved v hi]
  unfold Alias29.U2752.Signer.Scan.Stores.Cached.saved
  repeat' rw [f _ (Or.inl (Or.inl (by decide)))]

private theorem read_link (v : Valid g) (f : Alias29.U2752.Signer.MenuMiss.FrameAt g.owner.toNat j s t)
    (m : Nat) (hj : m < 2) : t.getWord32 (g.link m) = s.getWord32 (g.link m) := by
  unfold MachineState.getWord32
  rw [f]
  left; right
  have := v.owner
  have := v.lo
  rw [alignToDword_toNat,v.link_nat hj]
  unfold Alias29.U2752.Signer.MenuMiss.menu
  omega

private theorem Advanced.word (a : Advanced g j s t) (v : Valid g) (hi : j < 2) :
    t.getWord32 (g.link j) = (ptr g s j).truncate 32 := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (read_link v f j hi).trans w.word

private theorem Advanced.preserve (a : Advanced g 1 s t) (v : Valid g) :
    t.getWord32 (g.link 0) = s.getWord32 (g.link 0) := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (read_link v f 0 (by decide)).trans (Alias29.U2752.Signer.Scan.Stores.Cached.first_survives v w)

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

private theorem finish {a : MachineState} {n : ℕ} (q : Hash) (hi : j < 2)
    (pre : Steps image s 12 15 a) (test : Probe.Tested g j s a)
    (path : good q ownerStop (.leaf p) a u n) (arr : Arrived g j a u) :
    ∃ t, good q ownerStop (.leaf p) s t (12+n+4) ∧ Advanced g j s t ∧ t.mem = u.mem := by
  obtain ⟨t,steps,pc,c,m,w⟩ := Probe.advanceSide arr.pc arr.side hi
  have first := quiet q p pre (by rw [test.pc,Probe.target]; split <;> decide)
  have last := quiet q p steps (by rw [pc]; split <;> decide)
  exact ⟨t,goodTrans _ _ _ _ _ _ _ _ (goodTrans _ _ _ _ _ _ _ _ first.goodPath path) last.goodPath,
    ⟨pc,c,⟨a,test.write,fun z hz => (congrFun m z).trans (arr.frame z hz)⟩,
      w.trans (arr.regs.trans test.regs)⟩,m⟩

private theorem finishTracked {K : Slot h → Prop} {a : MachineState} {n : ℕ} (q : Hash) (hi : j < 2)
    (pre : Steps image s 12 15 a) (test : Probe.Tested g j s a)
    (path : GoodAt p q K a u n) (arr : Arrived g j a u) :
    ∃ t, GoodAt p q K s t (12+n+4) ∧ Advanced g j s t ∧ t.mem = u.mem := by
  obtain ⟨t,steps,pc,c,m,w⟩ := Probe.advanceSide arr.pc arr.side hi
  have first := quiet q p pre (by rw [test.pc,Probe.target]; split <;> decide)
  have last := quiet q p steps (by rw [pc]; split <;> decide)
  exact ⟨t,GoodAt.trans (GoodAt.trans (GoodAt.noCalls first) path) (GoodAt.noCalls last),
    ⟨pc,c,⟨a,test.write,fun z hz => (congrFun m z).trans (arr.frame z hz)⟩,
      w.trans (arr.regs.trans test.regs)⟩,m⟩
end

theorem turnTracked (q : Hash) {z : Hash} (valid : Valid g) (owner : g.owner.toNat = o.val)
    (reads : TrackedProbe q z p g o L s t) (cache : Paired L s t) (size : Alias29.U2752.Signer.Scan.Stores.Menu.Bounds g s)
    (la : OfferAt p s) (lb : OfferAt p t) (i : Fin 2)
    (pc : s.pc = 0x6e00) (pc' : t.pc = 0x6e00) (l : Side g i.val s) (r : Side g i.val t) :
    ∃ u v n, ∃ (M : Finset (Slot h)), good q ownerStop (.leaf p) s u n ∧ GoodAt p z (fun w : Slot h => w ∈ M) t v n ∧
      Paired M u v ∧ Cache.Growth q p L M s u ∧ L ⊆ M ∧ n + credit M ≤ 88 + credit L ∧
      Advanced g i.val s u ∧ Advanced g i.val t v ∧
      ∃ k, halfSlot o i k ∈ M ∧ ptr g s i.val = addrOf (halfSlot o i k) ∧
        ptr g t i.val = addrOf (halfSlot o i k) := by
  let k : Fin 25 := ⟨_,size.half_index i.val i.isLt⟩
  have key : (s.getByte (g.table i.val)).toNat = k.val := rfl
  have idc (w : MachineState) : KeptCopy w w := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  have data := reads (M := L) (idc s) (idc t)
    (Cache.Growth.stay (idc s) (fun _ _ _ _ => rfl)) i k key
  obtain ⟨a,pre,x⟩ := Probe.test pc valid l i.isLt
  obtain ⟨b,pre',y⟩ := Probe.test pc' valid r i.isLt
  obtain ⟨u,v,n,M,left,right,pair,grow,sub,live,cost,ra,rb⟩ :=
    routeTracked (i := i) q valid owner data cache x y key size la lb
  obtain ⟨u',one,out,mem⟩ := finish q i.isLt pre x left ra
  obtain ⟨v',two,out',mem'⟩ := finishTracked z i.isLt pre' y right rb
  have post := pair.move (Cache.Keep.region M (t := u') (fun z _ _ => congrFun mem z))
    (Cache.Keep.region M (t := v') (fun z _ _ => congrFun mem' z))
  have more : Cache.Growth q p M M u u' := Cache.Growth.stay
    ⟨fun z _ => congrFun mem z,fun z _ _ => congrFun mem z⟩ (fun z _ k _ => congrFun mem _)
  exact ⟨u',v',_,M,one,two,post,grow.trans more,sub,by omega,out,out',k,live,location (i := i) (k := k) valid owner key,
    location (i := i) (k := k) valid owner (by rw [(commonHalf data.high valid i.isLt).1,key])⟩

private theorem link (valid : Valid g) (a : Advanced g 0 s u) (b : Advanced g 1 u v)
    {l r : Word} (x : ptr g s 0 = l) (y : ptr g u 1 = r) : Linked g l r s v := by
  have f := a.copy valid (by decide)
  have e := b.copy valid (by decide)
  have high : Alias29.U2752.Signer.Scan.Stores.Menu.High s u := fun z hz => f.inputs z (by omega)
  exact ⟨b.pc.trans rfl,b.side.toReady,(b.saved valid (by decide)).trans (a.saved valid (by decide)),
    by rw [b.preserve valid,a.word valid (by decide),x],by rw [b.word valid (by decide),y],
    fun z hz ne => (b.other valid (by decide) z (.inl hz) ne).trans
      (a.other valid (by decide) z (.inl hz) ne),b.walk.trans a.walk,
    ⟨fun z hz => (e.inputs z hz).trans (f.inputs z hz),
    fun z lo hi => (e.labels z lo hi).trans (f.labels z lo hi)⟩,x,((commonHalf high valid (i := 1) (by decide)).2.symm.trans y)⟩

theorem bothTracked (q : Hash) {z : Hash} (valid : Valid g) (owner : g.owner.toNat = o.val)
    (reads : TrackedProbe q z p g o L s t) (cache : Paired L s t) (size : Alias29.U2752.Signer.Scan.Stores.Menu.Bounds g s)
    (la : OfferAt p s) (lb : OfferAt p t)
    (pc : s.pc = 0x6e00) (pc' : t.pc = 0x6e00) (l : Side g 0 s) (r : Side g 0 t) :
    ∃ u v n, ∃ (M : Finset (Slot h)), good q ownerStop (.leaf p) s u n ∧ GoodAt p z (fun w : Slot h => w ∈ M) t v n ∧
      Paired M u v ∧ Cache.Growth q p L M s u ∧ L ⊆ M ∧ n + credit M ≤ 176 + credit L ∧
      ∃ k j : Fin 25, ∃ x ∈ M, ∃ y ∈ M, x = halfSlot o 0 k ∧ y = halfSlot o 1 j ∧ 20 ≤ x.2.val ∧ 20 ≤ y.2.val ∧ Alias29.U2752.Signer.Scan.Stores.Cached.Half (addrOf x) ∧ Alias29.U2752.Signer.Scan.Stores.Cached.Half (addrOf y) ∧
        Linked g (addrOf x) (addrOf y) s u ∧ Linked g (addrOf x) (addrOf y) t v := by
  obtain ⟨a,b,n,N,one,two,mid,g1,sub,cost,f,e,k,live,x,x'⟩ :=
    turnTracked q valid owner reads cache size la lb 0 pc pc' l r
  have first := f.copy valid (by decide)
  have second := e.copy valid (by decide)
  obtain ⟨u,v,m,M,three,four,last,g2,sub',cost',d,c,j,live',y,y'⟩ :=
    turnTracked q valid owner (reads.move first second g1) mid (bounds first valid size)
      (la.move first.inputs) (lb.move second.inputs) 1 (f.pc.trans rfl) (e.pc.trans rfl) f.side e.side
  exact ⟨u,v,n+m,M,goodTrans _ _ _ _ _ _ _ _ one three,(two.mono (fun _ hz => sub' hz)).trans four,
    last,g1.trans g2,fun _ hz => sub' (sub hz),by omega,k,j,_,sub' live,_,live',rfl,rfl,by change 20 ≤ 20+25*(0 : Fin 2).val+k.val; omega,by change 20 ≤ 20+25*(1 : Fin 2).val+j.val; omega,x ▸ valid.half (i := 0) (by decide) s,
    y ▸ valid.half (i := 1) (by decide) a,link valid f d x y,link valid e c x' y'⟩

#print axioms link
#print axioms finishTracked
#print axioms finish
#print axioms Advanced.copy
#print axioms Advanced.preserve
#print axioms Advanced.word
#print axioms read_link
#print axioms Advanced.saved
#print axioms Advanced.other
#print axioms turnTracked
#print axioms bothTracked
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
