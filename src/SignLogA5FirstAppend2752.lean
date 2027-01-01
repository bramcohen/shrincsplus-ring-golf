import SignLogA5TipAppend2752

/-! See SignLogA5FirstAppend2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (beginAt width)
open Attached.Route (height)
open Cache (Slot credit)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {h : Height} {s t a b l r : MachineState} {q : Hash} {tip : Word}
  {f m n : ℕ} {x : Paid} {d w u z : MachineState} {y : ℕ}

theorem tipPreserves (e : Alias29.U2752.Signer.OwnerMenu.Entry s tip f m n)
    (out : Alias29.U2752.Signer.OwnerMenu.Result q s u t tip f m n) :
    StableWords s t ∧ KeptCopy s t := by
  have := e.frame_lo
  have := e.apart
  have := e.list_hi
  have := e.owner
  have safe (v : Word) (hv : v.toNat < 0x1928 ∨ 0x10000 ≤ v.toNat ∧ v.toNat < 0x80000 ∨
      0x100000 ≤ v.toNat ∧ v.toNat < 0x101000 ∨ 0x800000 ≤ v.toNat) :
      t.getMem v = s.getMem v := by
    refine out.frame v ?_ (by omega) (by omega) ?_
    · unfold Alias29.U2752.Signer.OwnerMenu.Outside Signer.MenuMiss.Safe Signer.MenuMiss.menu
      omega
    · intro i found
      obtain ⟨lo,hi,_⟩ := Alias29.U2752.Signer.OwnerTip.search_found found
      omega
  have stable : StableWords s t :=
    ⟨fun v hv => safe v (by unfold LogCap.OwnerPass.ownerRegion at hv; omega),
      safe _ (by decide),safe _ (by decide),safe _ (by decide)⟩
  exact ⟨stable,stable.quiet.low,fun v lo hi => safe v (by omega)⟩

def firstRank (h : Height) (M : Finset (Slot h)) :=
  ownerAllowance - h.descent - 264 - 267*4480 + credit M

theorem firstPrice (M : Finset (Slot h)) (len : ℕ)
    (paid : len + credit M ≤ 264 + 7*0 + credit (∅ : Finset (Slot h))) :
    firstRank h M + len ≤ ownerAllowance-h.descent ∧ firstRank h M < ownerAllowance-h.descent := by
  have large : 264 + 267*4480 ≤ ownerAllowance-h.descent := by cases h <;> decide
  unfold firstRank
  simp only [credit,Finset.card_empty] at paid ⊢
  omega

structure FirstReturn (x : Paid) (a b s t : MachineState) (n : ℕ) : Prop where
  tips : ∃ l r, ∃ M : Finset (Slot (height x.p)), Held a b l r ∧ FirstTip (height x.p) a l ∧ FirstTip (height x.p) b r ∧
    beginAt r (height x.p).count = beginAt l (height x.p).count ∧
    Append.Extended x.h M l r s t (height x.p).tip (Stores.Owner.Heap.baseAt (height x.p).count)
      (beginAt l (height x.p).count) 0 ∧ n = firstRank (height x.p) M

theorem Front.firstAppend (front : Front x d w y u z a b) (held : Held a b s t)
    (left : FirstTip (height x.p) a s) (right : FirstTip (height x.p) b t) :
    ∃ l r len n, OwnerWalk x.h x.p s t l r len ∧ FirstReturn x a b l r n ∧
      n+len ≤ ownerAllowance-(height x.p).descent ∧ n < ownerAllowance-(height x.p).descent := by
  let H := height x.p
  obtain ⟨cold,cold',same,labels⟩ := front.coldPair left right
  have := width H
  have start : beginAt t H.count = beginAt s H.count := by
    have eq := front.initial.frames.starts H.count (by omega) (by omega)
    unfold beginAt
    have keep (p q : MachineState) (mem : p.mem = q.mem) (v : Word) :
        TopSeek.first p v = TopSeek.first q v := by
      rw [TopSeek.first,TopSeek.first,MachineState.getMem,MachineState.getMem,mem]
    rw [keep t b right.mem,keep s a left.mem,eq]
  have entry := cold'.entry
  change Alias29.U2752.Signer.OwnerMenu.Entry t H.tip (Stores.Owner.Heap.baseAt H.count) (beginAt t H.count) 0 at entry
  unfold firstArgs at same
  change Alias29.U2752.Signer.OwnerMenu.args t (Stores.Owner.Heap.baseAt H.count) (beginAt t H.count) 0 =
    Alias29.U2752.Signer.OwnerMenu.args s (Stores.Owner.Heap.baseAt H.count) (beginAt s H.count) 0 at same
  rw [start] at entry same
  let o : Fin H.count := ⟨0,by omega⟩
  have owner : (firstArgs H s).owner.toNat = o.val := by
    unfold firstArgs Alias29.U2752.Signer.OwnerMenu.args
    rw [cold.number]
    rfl
  have cache := Cache.empty (d := H) cold.clear cold'.clear
  have pass := (left.regs .x7 (by decide)).trans front.pair.first.ready.seek.pass
  have pass' := (right.regs .x7 (by decide)).trans front.pair.second.ready.seek.pass
  have zero := (left.regs .x26 (by decide)).trans front.pair.first.ready.seek.twin
  have zero' := (right.regs .x26 (by decide)).trans front.pair.second.ready.seek.twin
  obtain ⟨l,r,len,M,one,two,out,_,price⟩ := Append.run (o := o) x.h (front.menuData held labels)
    cache (front.offers.1.move held.left) (front.offers.2.move held.right) cold.entry entry same
    owner (fun _ hk => False.elim (by omega)) pass pass' (zero'.trans zero.symm)
  obtain ⟨i,j,X,Y,_⟩ := out.calls
  exact ⟨l,r,len,firstRank H M,⟨(tipPreserves cold.entry X).1,(tipPreserves entry Y).1,
    ⟨len,one.1,le_rfl⟩,len,two,le_rfl⟩,⟨s,t,M,held,left,right,start,out,rfl⟩,firstPrice M len price⟩

theorem Front.throughFirst (front : Front x d w y u z a b) (I : OwnerInv)
    (enter : ∀ s t n, FirstReturn x a b s t n → I s t n)
    (later : ∀ s t n, Held a b s t → I s t n →
      Phase x a b (FromRoot (height x.p) a b I) s t n) :
    Advances x a b (FromRoot (height x.p) a b I) := by
  refine front.fromRoot I ?_ later
  intro s t held l r
  obtain ⟨v,v',len,rank,walk,jump,paid,less⟩ := front.firstAppend held l r
  exact .move walk (.later (enter _ _ _ jump)) paid less

#print axioms Front.throughFirst
#print axioms tipPreserves
#print axioms firstPrice
#print axioms Front.firstAppend
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
