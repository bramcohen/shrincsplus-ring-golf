import SignLogA5FirstSteps2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open Stores.Owner (Height framePtr OpenNode)
open Stores.Owner.Heap (endAt limitAt width)
open Stores.Owner.Lazy (frame_span frame_ne)
open TopSeek (word)
variable {h : Height} {s t a b : MachineState} {j m : ℕ}

structure FirstTip (h : Height) (a s : MachineState) : Prop extends TopSeek.Kept a s where
  pc : s.pc = h.tip
  ptr : s.getReg .x4 = framePtr h.count
  owner : (word s (framePtr h.count) 40).toNat = 0
  room : endAt s h.count < limitAt s h.count

private theorem Vacant.space (v : Vacant h a) (k : TopSeek.Kept a s)
    (lo : 1 < j) (hi : j < 2*h.count) : endAt s j < limitAt s j := by
  rw [endAt,limitAt,word,word,MachineState.getMem,MachineState.getMem,k.mem]
  exact v.room j lo hi

private theorem Vacant.below (v : Vacant h a) (k : TopSeek.Kept a s)
    (pc : s.pc = h.seek) (ptr : s.getReg .x4 = framePtr j)
    (lo : 1 < j) (eq : j * 2^m = h.count) :
    ∃ t, Steps image s (18*m+6) (18*m+6) t ∧ FirstTip h a t := by
  induction m generalizing j s with
  | zero =>
    rw [pow_zero,mul_one] at eq
    subst j
    have := width h
    have active := v.root.ready.active.kept k
    have lt : h.count < 128 := by omega
    have room := v.space k lo (by omega)
    have leaf := (active.cells h.count (by omega) (by omega)).leaf le_rfl
    have node : OpenNode s (framePtr h.count) 0 :=
      ⟨by rw [BitVec.ult,decide_eq_true_eq]; exact room,leaf.1⟩
    obtain ⟨t,go,next,pos,keep⟩ := First.nodeTest (h := h) node pc ptr (frame_span lt)
      active.root (frame_ne lo lt)
    have total := k.trans keep
    refine ⟨t,go,total,next.trans (by cases h <;> rfl),pos,?_,v.space total lo (by omega)⟩
    rw [word,MachineState.getMem,keep.mem]
    exact leaf.2.trans (Nat.sub_self _)
  | succ m ih =>
    have next : 2*j * 2^m = h.count := by
      rw [pow_succ] at eq
      exact (show 2*j * 2^m = j*(2^m*2) by ac_rfl).trans eq
    have hi : j < h.count := by
      have := Nat.mul_le_mul_left (2*j) (show 1 ≤ 2^m from Nat.pow_pos (by decide))
      omega
    have active := v.root.ready.active.kept k
    have wait := (v.waiting j (by omega) hi).kept k
    have parent := active.node (by omega) hi wait.step
    have room := v.space k lo (by omega)
    obtain ⟨u,go,there,node,keep⟩ := First.descendRun (h := h) parent pc ptr
      (.inr (by rw [BitVec.ult,decide_eq_true_eq]; exact room)) wait.cursor
    obtain ⟨t,run,tip⟩ := ih (j := 2*j) (k.trans keep) there node (by omega) next
    rw [Stores.Owner.Lazy.tests,if_neg (by omega : j ≠ 1)] at go
    have price : 6+12+(18*m+6) = 18*(m+1)+6 := by omega
    exact ⟨t,(go.trans run).of_eq price price,tip⟩

theorem Vacant.firstTip (v : Vacant h a) :
    ∃ s, Steps image a h.descent h.descent s ∧ FirstTip h a s := by
  have hi : 1 < h.count := by cases h <;> decide
  have parent := v.root.ready.active.node le_rfl hi v.root.waiting.step
  obtain ⟨u,go,there,node,keep⟩ := First.descendRun (h := h) parent v.root.pc v.root.ptr
    (.inl rfl) v.root.waiting.cursor
  obtain ⟨s,run,tip⟩ := v.below (j := 2) (m := h.value.toNat-1) keep there node
    (by decide) (by cases h <;> rfl)
  have price : 13+(18*(h.value.toNat-1)+6) = h.descent := by cases h <;> rfl
  exact ⟨s,(go.trans run).of_eq price price,tip⟩

variable {x : Paid} {d w u z : MachineState} {y : ℕ}

theorem Front.firstTip (f : Front x d w y u z a b) :
    ∃ s t, OwnerWalk x.h x.p a b s t (height x.p).descent ∧
      FirstTip (height x.p) a s ∧ FirstTip (height x.p) b t := by
  obtain ⟨s,l,left⟩ := f.vacant.1.firstTip
  obtain ⟨t,r,right⟩ := f.vacant.2.firstTip
  have stable : HeapOnly a s := fun q _ => congrFun left.mem q
  have stable' : HeapOnly b t := fun q _ => congrFun right.mem q
  refine ⟨s,t,OwnerWalk.ordinary x.h x.p stable.stable stable'.stable l r le_rfl le_rfl ?_
    (right.pc.trans left.pc.symm),left,right⟩
  rw [left.pc]
  cases height x.p <;> decide

inductive FromRoot (h : Height) (a b : MachineState) (I : OwnerInv) : MachineState → MachineState → ℕ → Prop where
  | start : FromRoot h a b I a b ownerAllowance
  | tip {s t} (left : FirstTip h a s) (right : FirstTip h b t) :
      FromRoot h a b I s t (ownerAllowance-h.descent)
  | later {s t n} (inv : I s t n) : FromRoot h a b I s t n

theorem Front.fromRoot (f : Front x d w y u z a b) (I : OwnerInv)
    (tip : ∀ s t, Held a b s t → FirstTip (height x.p) a s → FirstTip (height x.p) b t →
      Phase x a b (FromRoot (height x.p) a b I) s t (ownerAllowance-(height x.p).descent))
    (later : ∀ s t n, Held a b s t → I s t n →
      Phase x a b (FromRoot (height x.p) a b I) s t n) :
    Advances x a b (FromRoot (height x.p) a b I) := by
  intro s t n held inv
  cases inv with
  | start =>
    obtain ⟨l,r,walk,left,right⟩ := f.firstTip
    exact .move walk (.tip left right) (by cases height x.p <;> decide)
      (by cases height x.p <;> decide)
  | tip left right => exact tip _ _ held left right
  | later i => exact later _ _ _ held i
end

section
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
open Stores
open Stores.Owner (Height)
open Stores.Owner.Heap (beginAt width)
open Alias29.U2752.LogCap.OwnerPass (offerFrame)
open Stores.OwnerOffer (Outside)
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
end

#print axioms Front.coldPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
