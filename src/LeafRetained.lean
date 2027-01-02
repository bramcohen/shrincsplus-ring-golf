import LeafTreeCall
import SignRevealTop

/-! Ordered HT3 mark ranges with an interpreter witness on each side
of every retained register value. -/

namespace Alias29.U2752.Retained
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

variable {h : Hash} {s u t : MachineState} {l p r n m j : Nat}

/-- An exact number of instructions in the actual signer. -/
def Trace (h : Hash) (s t : MachineState) (n : Nat) :=
  ∃ c b, Runs .sign h s t n c b

theorem Trace.refl (h : Hash) (s : MachineState) : Trace h s s 0 :=
  ⟨0,0,LeafAll.steps (Steps.refl _)⟩

theorem Trace.trans (a : Trace h s u n) (b : Trace h u t m) : Trace h s t (n+m) := by
  obtain ⟨_,_,x⟩ := a
  obtain ⟨_,_,y⟩ := b
  exact ⟨_,_,LeafAll.join x y⟩

theorem Trace.unique (a : Trace h s u n) (b : Trace h s t n) : u = t := by
  obtain ⟨_,_,x⟩ := a
  obtain ⟨_,_,y⟩ := b
  exact congrArg Execution.state ((x 0).symm.trans (y 0))

/-- The final field is precisely the zero extension made by the reveal LWU. -/
def read (s : MachineState) (i : Nat) : Signer.Scan.Reveal.Record :=
  ⟨s.getMem (low i), s.getMem (low i + 8), (s.getWord32 (high i)).zeroExtend 64⟩

def live (s : MachineState) : Signer.Scan.Reveal.Record :=
  ⟨s.getReg .x13, s.getReg .x14, ((s.getReg .x15).truncate 32).zeroExtend 64⟩

def Bank (a : Word) := 0x830000 ≤ a.toNat ∧ a.toNat < 0xe40000 + 4*389340

theorem same (frame : ∀ a, Bank a → t.getMem a = s.getMem a)
    (bound : j < 389340) : read t j = read s j := by
  have lo := low_nat bound
  have mid := low8_nat bound
  have hi := high_nat bound
  have aligned := alignToDword_toNat (high j)
  unfold read MachineState.getWord32
  rw [frame (low j) (by unfold Bank; omega), frame (low j + 8) (by unfold Bank; omega),
    frame (alignToDword (high j)) (by unfold Bank; omega)]

theorem changed {i : Nat} (e : LeafMark.Written s t i) : read t i = live s := by
  rw [read, e.lo, e.mid, e.hi]
  rfl

theorem prior {i : Nat} (e : LeafMark.Written s t i) (bound : i < 389340) (hj : j < i) :
    read t j = read s j := by
  have a := low_nat bound
  have b := low8_nat bound
  have c := high_nat bound
  have d := alignToDword_toNat (high i)
  have x := low_nat (show j < 389340 by omega)
  have y := low8_nat (show j < 389340 by omega)
  rw [read, e.other j (by omega) (by omega),
    e.frame (low j) (ne_of_apply_ne BitVec.toNat (by omega))
      (ne_of_apply_ne BitVec.toNat (by omega)) (ne_of_apply_ne BitVec.toNat (by omega)),
    e.frame (low j + 8) (ne_of_apply_ne BitVec.toNat (by omega))
      (ne_of_apply_ne BitVec.toNat (by omega)) (ne_of_apply_ne BitVec.toNat (by omega))]
  rfl

/-- A precise cut in the execution at the instruction that stores this
leaf, digit and step. The prefix and suffix add up to the full trace. -/
def Visit (h : Hash) (s t : MachineState) (n f d k : Nat) (v : MachineState) :=
  Ready .sign v f d k ∧ ∃ a b, a+b = n ∧ Trace h s v a ∧ Trace h v t b

structure Range (h : Hash) (s t : MachineState) (l r n : Nat) : Prop where
  ordered : l ≤ r
  bound : r ≤ 389340
  trace : Trace h s t n
  keep : ∀ i < l, read t i = read s i
  stored : ∀ f d k, f < 412 → d < 22 → k ≤ LeafMark.last d →
    l ≤ LeafMark.index f d k → LeafMark.index f d k < r →
      ∃ v, Visit h s t n f d k v ∧ read t (LeafMark.index f d k) = live v

theorem Range.trans (a : Range h s u l p n) (b : Range h u t p r m) :
    Range h s t l r (n+m) := by
  refine ⟨a.ordered.trans b.ordered,b.bound,a.trace.trans b.trace,
    fun i hi => (b.keep i (hi.trans_le a.ordered)).trans (a.keep i hi),?_⟩
  intro f d k hf hd hk lo hi
  by_cases small : LeafMark.index f d k < p
  · obtain ⟨v,⟨ready,x,y,sum,pre,post⟩,mem⟩ := a.stored f d k hf hd hk lo small
    exact ⟨v, ⟨ready,x,y+m,by omega,pre,post.trans b.trace⟩,(b.keep _ small).trans mem⟩
  · obtain ⟨v,⟨ready,x,y,sum,pre,post⟩,mem⟩ := b.stored f d k hf hd hk (by omega) hi
    exact ⟨v, ⟨ready,n+x,y,by omega,a.trace.trans pre,post⟩,mem⟩

theorem Range.cast (q : Range h s t l r n) {l' r' n' : Nat}
    (left : l = l') (right : r = r') (cost : n = n') : Range h s t l' r' n' :=
  left ▸ right ▸ cost ▸ q

theorem skip (x : Trace h s t n) (limit : l ≤ 389340)
    (frame : ∀ a, Bank a → t.getMem a = s.getMem a) : Range h s t l l n :=
  ⟨le_rfl,limit,x,fun _ hi => same frame (by omega),fun _ _ _ _ _ _ _ _ => by omega⟩

private theorem unique_slot {f d k f' d' k' : Nat} (hd : d < 22) (hk : k ≤ LeafMark.last d)
    (hd' : d' < 22) (hk' : k' ≤ LeafMark.last d') (eq : LeafMark.index f d k = LeafMark.index f' d' k') :
    f = f' ∧ d = d' ∧ k = k' := by
  unfold LeafMark.index at eq
  unfold LeafMark.last at hk hk'
  have le : k ≤ 42 := by split at hk <;> omega
  have le' : k' ≤ 42 := by split at hk' <;> omega
  have eqf : f = f' := by
    have a : 945*f < 945*f' + 945 := by omega
    have b : 945*f' < 945*f + 945 := by omega
    omega
  subst f'
  split at hk <;> split at hk' <;> omega

theorem save {f d k : Nat} (ready : Ready .sign s f d k)
    (hf : f < 412) (hd : d < 22) (hk : k ≤ LeafMark.last d)
    (x : Trace h s t n) (e : LeafMark.Written s t (LeafMark.index f d k)) :
    Range h s t (LeafMark.index f d k) (LeafMark.index f d k + 1) n := by
  have bound := index_lt hf hd hk
  refine ⟨by omega,bound,x,fun _ hi => prior e bound hi,?_⟩
  intro a b c _ hb hc lo hi
  obtain ⟨rfl,rfl,rfl⟩ := unique_slot hd hk hb hc (show LeafMark.index f d k = LeafMark.index a b c by omega)
  exact ⟨s,⟨ready,0,n,Nat.zero_add _,Trace.refl _ _,x⟩,changed e⟩

end Alias29.U2752.Retained
