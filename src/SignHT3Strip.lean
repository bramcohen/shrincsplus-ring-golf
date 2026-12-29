import SignHT3Walk

/-! Iterate the ordinary HT3 edges. The written strip grows towards
lower addresses, and no edge changes the saved heap or moduli. -/
namespace Alias29.U2752.Signer.Scan.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

variable {s t u : MachineState} {r i j : Nat}

/-- Above the leaf fields, only the low and high words of the
36 path slots may be written. This retains every padding word. -/
def PathFrame (s t : MachineState) : Prop :=
  ∀ x : Word, 0x70d80 ≤ x.toNat →
    (∀ n, n < 36 → x ≠ dst (n+1) ∧ x ≠ dst (n+1)+8) → t.getMem x = s.getMem x

def Frame (i : Nat) (s t : MachineState) : Prop :=
  ∀ x, x.toNat < 0x71038 ∨ (dst i).toNat ≤ x.toNat → t.getMem x = s.getMem x

theorem Written.frameAt {v : Word × Word} (out : Written i v s t) (hi : i < 7) : Frame i s t := by
  have a := dst_nat (i := i) (by omega)
  have b := dst_nat (i := i+1) hi
  intro x hx
  apply out.frame x
  · intro e; rw [e] at hx; omega
  · intro e
    rw [e,BitVec.toNat_add,b,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)] at hx
    omega

theorem Frame.children (frame : Frame i s t) (heap : Children s) : Children t := by
  intro k lo hi
  rw [frame _ (.inl ?_)]
  · exact heap _ lo hi
  · rw [ptr,word,BitVec.toNat_add,BitVec.toNat_ofNat,show (16 : Word).toNat = 16 from rfl]
    omega

theorem Frame.modAt_eq (frame : Frame i s t) (hi : i ≤ 7) (k : Nat) (hk : k < 7) :
    modAt t k = modAt s k := by
  unfold modAt MachineState.getHalfword
  rw [frame _ (.inr ?_)]
  rw [alignToDword_toNat, tab_nat hk, dst_nat hi]
  omega

theorem Frame.table (frame : Frame i s t) (hi : i ≤ 7) (ok : Table s) : Table t := by
  intro k hk
  rw [frame.modAt_eq hi k hk]
  exact ok k hk

theorem Frame.record_eq (frame : Frame i s t) (hi : i ≤ 7) (hr : r < 412)
    (hj : j+1 ≤ top r) (k : Nat) (hk : k < 7) : record t r k j = record s r k j := by
  have bound := (sibling_bounds hr hj).2
  unfold record modulus
  rw [frame.modAt_eq hi k hk,frame _ (.inl ?_),frame _ (.inl ?_)]
  · rw [ptr,word,BitVec.toNat_add,BitVec.toNat_ofNat,show (8 : Word).toNat = 8 from rfl]
    omega
  · rw [ptr,word,BitVec.toNat_ofNat]
    omega

theorem Frame.more (f : Frame i s t) (g : Frame (i+1) t u) (hi : i < 7) : Frame i s u := by
  intro x hx
  have := dst_nat (i := i) (by omega)
  have := dst_nat (i := i+1) hi
  exact (g x (by omega)).trans (f x hx)

def Strip (s t : MachineState) (r i j : Nat) : Prop :=
  ∀ k, i ≤ k → k < i+j →
    (t.getMem (dst (k+1)),t.getMem (dst (k+1)+8)) = record s r k (i+j-(k+1))

theorem iterate_framed_of_code {im : Image} (prog : WalkCode im)
    (j : Nat) (cur : Cursor r j (tab i) (dst i) s)
    (hr : r < 412) (sum : i+j+1 = top r) (heap : Children s) (table : Table s) :
    ∃ t n c, Steps im s n c t ∧ n ≤ 687*j+9 ∧ c ≤ 702*j+9 ∧
      Loaded r 0 (tab (i+j)) (dst (i+j)) t ∧ Frame i s t ∧ HT3.PathFrame s t ∧ Strip s t r i j := by
  induction j generalizing i s with
  | zero =>
    obtain ⟨t,n,run,cap,endState,mem⟩ := cur.load_of_code prog.walk hr (Nat.zero_le _)
    refine ⟨_,_,_,run,by omega,by omega,endState,?_,fun x _ _ => congrFun mem x,?_⟩
    · intro x _
      exact congrFun mem x
    · intro k hk h; omega
  | succ j ih =>
    have bound : top r ≤ 8 := by unfold top; split <;> decide
    have hi : i < 7 := by omega
    obtain ⟨v,n,load,cap,state,mem⟩ := cur.load_of_code prog.walk hr (by omega)
    have same : Frame i s v := fun x _ => congrFun mem x
    obtain ⟨w,k,c,body,lim,clim,next,out⟩ := state.internal_of_code prog hi (by omega) (same.table (by omega) table)
    have write : Written i (record s r i j) s w := by
      rw [← same.record_eq (by omega) hr (by omega : j+1 ≤ top r) _ hi]
      exact ⟨out.lo,out.hi,fun x p q => (out.frame x p q).trans (congrFun mem x)⟩
    have kept := write.frameAt hi
    obtain ⟨step,again,unchanged⟩ := next.next_of_code prog.walk hr (by omega) (kept.children heap)
    rw [tab_next] at again
    have now : Frame i s (more.res.toState w) := fun x hx => (congrFun unchanged x).trans (kept x hx)
    obtain ⟨t,l,h,tail,lc,hc,finalSt,rest,preserved,strip⟩ := ih again (by omega)
      (now.children heap) (now.table (by omega) table)
    rw [show i+1+j = i+j.succ by omega] at finalSt
    refine ⟨_,n+k+4+l,n+c+4+h,((load.trans body).trans step).trans tail,by omega,by omega,
      finalSt,now.more rest hi,?_,?_⟩
    · intro x high away
      obtain ⟨lo,hi⟩ := away i (by omega)
      exact (preserved x high away).trans ((congrFun unchanged x).trans (write.frame x lo hi))
    intro q low high
    by_cases eq : q = i
    · subst q
      have size := dst_nat (i := i+1) hi
      have le : (dst (i+1)).toNat ≤ (dst (i+1)+8).toNat := by
        rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
        omega
      rw [rest _ (.inr le_rfl), rest _ (.inr le), show i+j.succ-(i+1) = j by omega]
      exact Prod.ext ((congrFun unchanged _).trans write.lo) ((congrFun unchanged _).trans write.hi)
    · rw [strip q (by omega) (by omega), show i+1+j = i+j.succ by omega,
        now.record_eq (by omega) hr (by omega : i+j.succ-(q+1)+1 ≤ top r) q (by omega)]

theorem iterate_framed (j : Nat) (cur : Cursor r j (tab i) (dst i) s)
    (hr : r < 412) (sum : i+j+1 = top r) (heap : Children s) (table : Table s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 687*j+9 ∧ c ≤ 702*j+9 ∧
      Loaded r 0 (tab (i+j)) (dst (i+j)) t ∧ Frame i s t ∧ HT3.PathFrame s t ∧ Strip s t r i j :=
  iterate_framed_of_code walkCode j cur hr sum heap table

theorem iterate (j : Nat) (cur : Cursor r j (tab i) (dst i) s)
    (hr : r < 412) (sum : i+j+1 = top r) (heap : Children s) (table : Table s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 687*j+9 ∧ c ≤ 702*j+9 ∧
      Loaded r 0 (tab (i+j)) (dst (i+j)) t ∧ Frame i s t ∧ Strip s t r i j := by
  obtain ⟨t,n,c,go,cap,cycles,last,frame,_,strip⟩ := iterate_framed j cur hr sum heap table
  exact ⟨t,n,c,go,cap,cycles,last,frame,strip⟩

#print axioms iterate_framed
#print axioms iterate
end Alias29.U2752.Signer.Scan.HT3
