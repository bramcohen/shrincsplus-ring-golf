import SignOwnerPathWalk

/-! Reverse fill of owner fields. The exact frame also covers each
unused third word in the 24-byte field layout. -/

namespace Alias29.U2752.Signer.Scan.OwnerPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3 (dst Written)
open Lower (Cell children Pairs)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

variable {l : Height} {s t u : MachineState} {i j k r n : Nat} {p : Pairs}

def Untouched (k n : Nat) (x : Word) : Prop :=
  ∀ q, q < n → x ≠ dst (k+q+1) ∧ x ≠ dst (k+q+1)+8

def Frame (k n : Nat) (s t : MachineState) : Prop :=
  ∀ x, Untouched k n x → t.getMem x = s.getMem x

theorem Frame.one {a : Word × Word} (w : Written k a s t) : Frame k 1 s t :=
  fun x hx => w.frame x (hx 0 (by decide)).1 (hx 0 (by decide)).2

theorem Frame.cons (f : Frame k 1 s t) (g : Frame (k+1) n t u) : Frame k (n+1) s u := by
  intro x hx
  refine (g x ?_).trans (f x (fun q hq => hx q (by omega)))
  intro q hq
  rw [show k+1+q = k+q.succ by omega]
  exact hx q.succ (by omega)

theorem untouched_of_outside (room : k+n ≤ 38) (x : Word)
    (hx : x.toNat < (dst (k+n)).toNat ∨ (dst k).toNat ≤ x.toNat) : Untouched k n x := by
  intro q hq
  have := dst_nat (k := k) (by omega)
  have := dst_nat room
  have eq := dst_nat (k := k+q+1) (by omega)
  constructor
  · intro e; rw [e] at hx; omega
  · intro e
    rw [e,BitVec.toNat_add,eq,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)] at hx
    omega

theorem Frame.read (frame : Frame k n s t) (room : k+n ≤ 38) {a : Word} (cell : Cell a) :
    t.getMem a = s.getMem a ∧ t.getMem (a+8) = s.getMem (a+8) ∧
      t.getMem (a+16) = s.getMem (a+16) := by
  have := dst_nat (k := k) (by omega)
  unfold Cell at cell
  refine ⟨frame _ (untouched_of_outside room _ (.inr (by omega))),
    frame _ (untouched_of_outside room _ (.inr ?_)),frame _ (untouched_of_outside room _ (.inr ?_))⟩
  · rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl]
    omega
  · rw [BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl]
    omega

theorem Frame.trail (frame : Frame k n s t) (room : k+n ≤ 38) (tr : Trail l r p s) : Trail l r p t := by
  refine ⟨tr.child,tr.other,?_⟩
  intro j hj
  rw [children,(frame.read room (tr.child _ hj)).2.2]
  exact tr.next _ hj

theorem Frame.table (frame : Frame k n s t) (room : k+n ≤ 38) (ok : Table l s) : Table l t := by
  intro i hi
  have h := ok i hi
  unfold MachineState.getHalfword at h ⊢
  rw [frame _ (untouched_of_outside room _ (.inr ?_))]
  · exact h
  · rw [alignToDword_toNat,tab_nat l hi,dst_nat (by omega)]
    unfold modBase
    omega

theorem Frame.record_eq (frame : Frame k n s t) (room : k+n ≤ 38) (tr : Trail l r p s)
    (i : Nat) (hj : j ≤ top l) : record l r i j p t = record l r i j p s := by
  have keep := frame.read room (tr.other _ hj)
  unfold record
  rw [keep.1,keep.2.1]

def Strip (l : Height) (r i k j : Nat) (p : Pairs) (s t : MachineState) : Prop :=
  ∀ q, q ≤ j →
    (t.getMem (dst (k+q+1)),t.getMem (dst (k+q+1)+8)) = record l r (i+q) (j-q) p s

theorem Cursor.one (cur : Cursor l r j p (tab l i) (dst k) s)
    (sum : i+j = top l) (room : k < 38) (tr : Trail l r p s) (table : Table l s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 666 ∧ c ≤ 672 ∧
      Down l r j p (tab l i) (dst (k+1)) t ∧ Written k (record l r i j p s) s t := by
  have hj : j ≤ top l := by omega
  obtain ⟨v,n,load,cap,state,mem⟩ := cur.load hj (tr.other _ hj)
  have same : Frame k 1 s v := fun x _ => congrFun mem x
  obtain ⟨t,m,c,put,lim,clim,down,out⟩ := state.emit (by omega) hj room (same.table room table)
  rw [same.record_eq room tr i hj] at out
  exact ⟨_,n+m,n+c,load.trans put,by omega,by omega,down,
    out.lo,out.hi,fun x a b => (out.frame x a b).trans (congrFun mem x)⟩

theorem iterate (j : Nat) (cur : Cursor l r j p (tab l i) (dst k) s)
    (sum : i+j = top l) (room : k+(j+1) ≤ 38) (tr : Trail l r p s) (table : Table l s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 670*j+666 ∧ c ≤ 676*j+672 ∧
      Down l r 0 p (tab l (top l)) (dst (k+(j+1))) t ∧ Frame k (j+1) s t ∧
      Strip l r i k j p s t := by
  induction j generalizing i k s with
  | zero =>
    obtain ⟨t,n,c,run,nc,cc,last,out⟩ := cur.one sum room tr table
    refine ⟨_,_,_,run,by omega,by omega,by rw [← sum]; exact last,Frame.one out,?_⟩
    intro q hq
    obtain rfl := Nat.eq_zero_of_le_zero hq
    exact Prod.ext out.lo out.hi
  | succ j ih =>
    obtain ⟨w,n,c,run,nc,cc,down,out⟩ := cur.one sum (by omega) tr table
    have hj : j < top l := by omega
    have kept := Frame.one out
    obtain ⟨u,step,again,mem⟩ := down.advance (tr.child _ hj) ((kept.trail (by omega) tr).next _ hj)
    rw [tab_next] at again
    have now : Frame k 1 s u := fun x hx => (congrFun mem x).trans (kept x hx)
    obtain ⟨t,a,b,tail,ac,bc,last,rest,strip⟩ := ih again (by omega) (by omega)
      (now.trail (by omega) tr) (now.table (by omega) table)
    rw [show k+1+(j+1) = k+(j.succ+1) by omega] at last
    refine ⟨_,n+4+a,c+4+b,(run.trans step).trans tail,by omega,by omega,last,now.cons rest,?_⟩
    intro q hq
    cases q with
    | zero =>
      have size := dst_nat (k := k+1) (by omega)
      have le : (dst (k+1)).toNat ≤ (dst (k+1)+8).toNat := by
        rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
        omega
      have cap : k+1+(j+1) ≤ 38 := by omega
      rw [Nat.add_zero,rest _ (untouched_of_outside cap _ (.inr le_rfl)),
        rest _ (untouched_of_outside cap _ (.inr le))]
      exact Prod.ext ((congrFun mem _).trans out.lo) ((congrFun mem _).trans out.hi)
    | succ q =>
      have eq := strip q (by omega)
      rw [show k+1+q = k+q.succ by omega,show i+1+q = i+q.succ by omega,
        now.record_eq (by omega) tr _ (by omega : j-q ≤ top l)] at eq
      rw [show j.succ-q.succ = j-q by omega]
      exact eq

end Alias29.U2752.Signer.Scan.OwnerPath
