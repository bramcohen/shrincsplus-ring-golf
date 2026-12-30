import SignLogA5FirstTip2752

/-! Common table selectors and cold menu arguments on the actual paired traversal.
See SignLogA5ColdMenu2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
open Alias29.U2752.Signer.Scan
open Stores
open Stores.Owner (Height)
open Stores.Owner.Heap (beginAt width)
open Attached.Route (height)
open Alias29.U2752.LogCap.OwnerPass (offerFrame)
open Stores.OwnerOffer (Outside)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {x : Paid} {d w u z a b s t : MachineState} {y : ℕ} {h : Height}
  {g : Stores.Cached.Args} {i k : ℕ}

theorem Front.commonTable (f : Front x d w y u z a b) (held : Held a b s t) :
    Menu.High s t := by
  intro q hq
  have left : s.getMem q = x.entry.getMem q :=
    (held.left q (.inr (.inr (.inr hq)))).trans
      ((f.pair.first.ready.retry q (.inr hq)).trans
        ((f.ring.keep q (.inl (.inr hq))).trans (x.scan.carry.high q hq)))
  have right : t.getMem q = x.entry.getMem q :=
    (held.rh q (by omega)).trans ((f.isolated q (by omega)).trans (x.front.high q hq))
  exact right.trans left.symm

theorem commonHalf (same : Menu.High s t) (valid : Cached.Valid g) (hi : i < 2) :
    t.getByte (g.table i) = s.getByte (g.table i) ∧ Cached.ptr g t i = Cached.ptr g s i := by
  have bound : 0xff6000 ≤ (alignToDword (g.table i)).toNat := by
    rw [alignToDword_toNat,valid.table_nat hi]
    omega
  have byte : t.getByte (g.table i) = s.getByte (g.table i) := by
    rw [MachineState.getByte,MachineState.getByte,same _ bound]
  exact ⟨byte,by rw [Cached.ptr,Cached.ptr,byte]⟩

theorem commonNonce (same : Menu.High s t) (hk : k < 25) (hi : i < 2) :
    MenuMiss.nonce t k i = MenuMiss.nonce s k i := by
  have bound : 0xff6000 ≤ (alignToDword (MenuMiss.table k + MenuMiss.w i)).toNat := by
    rw [alignToDword_toNat,MenuMiss.table,MenuMiss.w,MenuMiss.w,BitVec.toNat_add,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  rw [MenuMiss.nonce,MenuMiss.nonce,MachineState.getByte,MachineState.getByte,same _ bound]

theorem callbackCopy (f : offerFrame s t) : KeptCopy s t := by
  refine ⟨f.low,?_⟩
  intro q lo hi
  refine f q ⟨by unfold Outside; omega,by omega,by omega,?_⟩ ?_ <;>
    rintro rfl <;> exact absurd lo (by decide)

def firstArgs (h : Height) (s : MachineState) :=
  OwnerMenu.args s (Stores.Owner.Heap.baseAt h.count) (beginAt s h.count) 0

structure ColdMenu (h : Height) (s : MachineState) : Prop where
  params : Menu.Parameters s
  entry : OwnerMenu.Entry s h.tip (Stores.Owner.Heap.baseAt h.count) (beginAt s h.count) 0
  number : OwnerTip.read s (Stores.Owner.Heap.baseAt h.count+40) = 0
  clear : ∀ o, o < h.count → Menu.Clear o s
  miss : ∀ j, j < 2 → ¬ Cached.Hit (firstArgs h s) s j
  price : Menu.price (firstArgs h s) s = 49

theorem FirstTip.cold (tip : FirstTip h a s) (v : Vacant h a)
    (start : SearchStart h z a) : ColdMenu h s := by
  have := width h
  have prep := v.root.ready.kept tip.toKept
  obtain ⟨entry,num⟩ := prep.active.entry le_rfl (by omega) tip.pc tip.ptr tip.room prep.params
  rw [Nat.sub_self] at num
  have flags : ∀ o, o < h.count → Menu.Clear o s :=
    fun o ho j hj => (congrFun tip.mem _).trans (start.ready.clear o ho j hj)
  have cold : Menu.Clear (firstArgs h s).owner.toNat s := by
    simp only [firstArgs,OwnerMenu.args,num]
    exact flags 0 (by omega)
  exact ⟨prep.params,entry,num,flags,fun _ hi => cold.miss entry.valid prep.params hi,
    cold.price entry.valid prep.params⟩

theorem Front.coldPair (f : Front x d w y u z a b)
    (l : FirstTip (height x.p) a s) (r : FirstTip (height x.p) b t) :
    ColdMenu (height x.p) s ∧ ColdMenu (height x.p) t ∧
    firstArgs (height x.p) t = firstArgs (height x.p) s ∧
    SameLabels (height x.p).value.toNat s t := by
  have left := l.cold f.vacant.1 f.pair.first
  have right := r.cold f.vacant.2 f.pair.second
  have lc : KeptCopy a s := ⟨fun _ _ => congrFun l.mem _,fun _ _ _ => congrFun l.mem _⟩
  have rc : KeptCopy b t := ⟨fun _ _ => congrFun r.mem _,fun _ _ _ => congrFun r.mem _⟩
  refine ⟨left,right,?_,f.pair.labels.move (by cases height x.p <;> decide) lc rc⟩
  have := width (height x.p)
  have eq := f.initial.frames.starts (height x.p).count (by omega) (by omega)
  have start : beginAt t (height x.p).count = beginAt s (height x.p).count := by
    unfold beginAt
    have keep (p q : MachineState) (mem : p.mem = q.mem) (x : Word) :
        TopSeek.first p x = TopSeek.first q x := by
      rw [TopSeek.first,TopSeek.first,MachineState.getMem,MachineState.getMem,mem]
    rw [keep t b r.mem,keep s a l.mem,eq]
  rw [firstArgs,firstArgs,OwnerMenu.args,OwnerMenu.args,right.number,left.number,start]

#print axioms Front.commonTable
#print axioms commonHalf
#print axioms commonNonce
#print axioms callbackCopy
#print axioms FirstTip.cold
#print axioms Front.coldPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
