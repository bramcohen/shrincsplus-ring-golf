import Alias29RetrySim
namespace Alias29.Images.Loop
open _root_.Alias29.Digest _root_.Alias29.Images _root_.Alias29.Images.Hot _root_.Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
noncomputable section
set_option maxHeartbeats 90000
set_option maxRecDepth 3400
structure State (q : Word → Query) (s : Hot.Filter)
    (n k : Nat) (i : Word) (u : MachineState) : Prop where
  masks : Matches u s
  data : At u 16736256 signData
  query : stream u = q
  pointer : u.getReg .x21 = 4992#64
  count : Retry.Count u n k
  counter : u.getReg .x18 = i
structure ReadyAt (q : Word → Query) (s : Hot.Filter)
    (n k : Nat) (i : Word) (u : MachineState) : Prop extends State q s n k i u where
  pc : u.pc = initPC
  work : 0 < n
  tries : 0 < k
variable {q : Word → Query} {s : Hot.Filter} {n k : Nat} {i : Word}
variable {u t : MachineState}
theorem shiftQuery (h : Hot.Low u t) (a : t.getReg .x8 = u.getReg .x8)
    (b : t.getReg .x9 = u.getReg .x9) : stream t = stream u := by
  rw [stream,stream,a,b,h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)]

theorem carryCount (r : ReadyAt q s n k i u)
    (stable : Caller.stable t = Caller.stable u)
    {c : Nat} (hc : c ≤ n) (hi : (t.getReg .x18).toNat+1 = (u.getReg .x18).toNat+c) :
    Retry.Count t (n-c+1) k := by
  have p := r.count
  unfold Retry.Count at *
  simp only [Caller.stable,Prod.mk.injEq] at stable
  rw [show t.getReg .x19 = u.getReg .x19 by tauto, show t.getReg .x20 = u.getReg .x20 by tauto]
  omega

theorem liftHit (r : ReadyAt q s n k i u) {z : MachineState} {x : Accepted}
    (g : Caller.Same u z) (h : Caller.Signed z t x)
    {c : Nat} (hc : c ≤ n) (hi : (z.getReg .x18).toNat+1 = (u.getReg .x18).toNat+c) :
    State q s (n-c+1) k (z.getReg .x18) t := by
  obtain ⟨_,he,_,_,st,out,_⟩ := h
  have keep : Caller.stable t = Caller.stable u := st.trans g.2.2.1
  have cnt := carryCount (t:=t) r keep hc (by rw [he];exact hi)
  simp only [Caller.stable,Prod.mk.injEq] at keep
  have low : Hot.Low u t := fun a ha => (out a (Or.inl ha)).trans (g.2.1 a ha)
  have high : Caller.High u t 5168 := fun a ha =>
    (out a (Or.inr (Or.inr ha))).trans (g.1 a (by omega))
  have mem : ∀ a : Word, 5168 ≤ a.toNat → t.getMem a = u.getMem a := high
  have hm : Matches t s := by
    obtain ⟨l,b,top,pair⟩ := r.masks
    refine ⟨(show t.getReg .x23 = u.getReg .x23 by tauto).trans l,
      (show t.getReg .x22 = u.getReg .x22 by tauto).trans b,?_,?_⟩
    · intro j
      rw [top]
      unfold forbidden
      rw [mem _ (le_trans (by decide : 5168 ≤ 5168) (by
        change 5168 ≤ (addr (BitVec.ofNat 64 393216) _).toNat
        rw [address _ _ (by decide) (by omega)];omega))]
    · intro j y
      rw [pair]
      unfold forbidden
      rw [mem _ (by
        change 5168 ≤ (addr (BitVec.ofNat 64 397312) _).toNat
        rw [address _ _ (by decide) (by omega)];omega)]
  exact ⟨hm,high.keep r.data (by decide) (by rw [signLength];decide),
    (shiftQuery low (by tauto) (by tauto)).trans r.query,
    (show t.getReg .x21 = u.getReg .x21 by tauto).trans r.pointer,cnt,he⟩

theorem shiftMiss {s' : Hot.Filter} (r : State q s (n+1) (k+1) i u)
    (e : regs t = regs u) (a : clean u t) (hm : Matches t s') :
    State q s' (n+1) (k+1) i t := by
  simp only [regs,Prod.mk.injEq] at e
  have src : Caller.High u t 423680 := fun x h => a x (Or.inr h)
  have low : Hot.Low u t := fun x h => a x (Or.inl (by omega))
  refine ⟨hm,src.keep r.data (by decide) (by rw [signLength];decide),
    (shiftQuery low (by tauto) (by tauto)).trans r.query,
    (show t.getReg .x21 = u.getReg .x21 by tauto).trans r.pointer,?_,
    (show t.getReg .x18 = u.getReg .x18 by tauto).trans r.counter⟩
  unfold Retry.Count
  rw [show t.getReg .x18 = u.getReg .x18 by tauto,show t.getReg .x19 = u.getReg .x19 by tauto,
      show t.getReg .x20 = u.getReg .x20 by tauto]
  exact r.count

theorem advance (r : State q s (n+1) (k+1) i u) (a : Retry.Advance u t n k) :
    ReadyAt q s n k (i+1) t := by
  obtain ⟨hn,hk,hp,hm,_,ha,hb,_,hc,hd,he,hx,_,ct⟩ := a
  have low : Hot.Low u t := fun x _ => congrFun hm x
  refine ⟨⟨?_,Caller.saveAt hm r.data,(shiftQuery low ha hb).trans r.query,hc.trans r.pointer,ct,?_⟩,hp,hn,hk⟩
  · obtain ⟨l,w,b,d⟩ := r.masks
    refine ⟨he.trans l,hd.trans w,?_,?_⟩
    · intro j
      rw [b]
      unfold forbidden MachineState.getMem
      rw [hm]
    · intro j y
      rw [d]
      unfold forbidden MachineState.getMem
      rw [hm]
  · apply BitVec.eq_of_toNat_eq
    rw [hx,r.counter,BitVec.toNat_add,show (1 : Word).toNat = 1 by rfl,Nat.mod_eq_of_lt]
    have h := (t.getReg .x18).isLt
    rw [hx,r.counter] at h
    exact h

def Halted (t : MachineState) := fetch Sign.image t = some (.base .ECALL) ∧
    t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 1#64

def update (s : Hot.Filter) (x : Accepted) (m : Miss) :=
  m.update (Fields.coord x).2.2.2 (Fields.coord x).2.2.1 s

structure Missed (q : Word → Query) (s : Hot.Filter) (n k : Nat)
    (i : Word) (x : Accepted) (m : Miss) (u : MachineState) : Prop extends State q s n k i u where
  hp : Retry.start u m
  row : u.getReg .x24 = BitVec.ofNat 64 (Fields.coord x).2.2.2.val
  slot : u.getReg .x25 = BitVec.ofNat 64 (Fields.coord x).2.2.1.val

theorem retry {x : Accepted} {m : Miss} (rm : Missed q s (n+1) (k+1) i x m u) :
    ∃ j t, Steps Sign.image u j j t ∧ j ≤ 26 ∧
      (ReadyAt q (update s x m) n k (i+1) t ∨ ((n=0 ∨ k=0) ∧ Halted t)) := by
  obtain ⟨l,t,h,hl,hp,e,a,m⟩ := report u s (Fields.coord x).2.2.2 (Fields.coord x).2.2.1 m rm.hp rm.row rm.slot rm.masks
  have r := shiftMiss rm.toState e a m
  obtain ⟨p,z,g,hp',ad⟩ := Retry.count t n k hp r.count
  refine ⟨_,_,h.trans g,by omega,?_⟩
  rcases ad with next|⟨eq,halt,x5,x10,_⟩
  · exact Or.inl (advance r next)
  · exact Or.inr ⟨eq,halt,x5,x10⟩
#print axioms retry
#print axioms liftHit
end
end Alias29.Images.Loop
