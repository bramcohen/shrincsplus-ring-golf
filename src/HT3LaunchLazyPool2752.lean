import HT3LaunchLazyResult2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open LeafMark (Mode Runs)
variable {m : Mode} {h : Hash} {s u z : MachineState} {a : Draw}
  {seed : BitVec 128} {ra sp : Word} {w : List Word} {k n p i steps blocks : Nat}

structure Transition (m : Mode) (h : Hash) (s u z : MachineState) (a : Draw)
    (w : List Word) (k n p steps blocks : Nat) : Prop where
  run : Runs m h u z steps (steps+147*blocks) blocks
  marks : ∀ q, Retained.Bank q → z.getMem q = u.getMem q
  result :
    (blocks = 0 ∧ steps = k+(4*a.remaining+5) ∧ Exhausted m u z a ∧
      Seeking m s z ((addr a.j+24) :: w) a.j) ∨
    (blocks = 1 ∧ ∃ i t v, steps = k+(4*i+9)+(43+scanSteps v n) ∧
      Steps m.image u (k+(4*i+9)) (k+(4*i+9)) t ∧ Returned m h s u t v z a w n p i)

theorem Entry.run (e : Entry m u a k) (l : Layout u a)
    (r : Loaded m h seed ra sp s) (live : LiveHeap s u w) (link : 0xb2000 ∉ w)
    (o : Output u w a.j n p) :
    ∃ z steps blocks, Transition m h s u z a w k n p steps blocks := by
  classical
  by_cases has : ∃ i < a.remaining, a.equal u i
  · obtain ⟨hi,eq⟩ := Nat.find_spec has
    have no : a.missed u (Nat.find has) := fun q lt hq =>
      Nat.find_min has lt ⟨lt_trans lt hi,hq⟩
    obtain ⟨t,front,b⟩ := e.found l hi no eq
    obtain ⟨v,z,out⟩ := b.emit l r live link o
    have run := LeafAll.join (LeafAll.steps front) out.append.run
    exact ⟨z,_,1,LeafAll.price_eq run rfl (by omega) rfl,out.marks,
      .inr ⟨rfl,_,t,v,rfl,front,out⟩⟩
  have no : a.missed u a.remaining := fun q lt hq => has ⟨q,lt,hq⟩
  obtain ⟨z,front,b⟩ := e.exhausted l no
  exact ⟨z,_,0,LeafAll.steps front,b.marks l,.inl ⟨rfl,rfl,b,b.pc,b.frame,b.mode,
    fun hx => l.link link (.tail _ hx),b.live l live⟩⟩

theorem Transition.bound (b : Transition m h s u z a w k n p steps blocks) :
    blocks ≤ 1 ∧ steps ≤ k+(4*a.remaining+5)+(48+7*n)*blocks := by
  rcases b.result with ⟨rfl,rfl,_⟩ | ⟨rfl,i,t,v,price,_,out⟩
  · simp
  have lt := out.choice.lt
  have scan := TopTwins.scanCost_bound v 0 n
  unfold scanSteps at price
  simp only [Nat.mul_one]
  omega

def Draw.next (a : Draw) (i : Nat) := {a with seen := a.seen+i+1}

theorem Found.next {t : MachineState} (b : Found m u t a i) (l : Layout u a) :
    (a.next i).cursor = a.partner i + 32 ∧
    (a.next i).seen ≤ a.length ∧ (a.next i).remaining + i + 1 = a.remaining := by
  have lt := b.lt
  have seen := l.count
  unfold Draw.remaining at *
  simp only [Draw.next,Draw.cursor,Draw.partner,Draw.length]
  constructor
  · rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.ofNat_add,
      BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · unfold Draw.length at lt seen
    omega

theorem Returned.next {t v : MachineState} (b : Returned m h s u t v z a w n p i)
    (l : Layout u a) (o : Output u w a.j n p) :
    Layout z (a.next i) ∧ word z (addr a.j) 28 = (a.next i).cursor ∧
      (a.next i).remaining < a.remaining := by
  obtain ⟨cur,le,len⟩ := b.choice.next l
  have lo := l.lo
  have hi := l.hi
  have low := o.low
  have parent := Frames.addr_nat (j := a.j) (by omega)
  have state := l.state
  have stable (j : Nat) (small : a.j < j) (large : j < 824) :
      word z (addr j) 0 = word u (addr j) 0 := by
    have pos := Frames.addr_nat (j := j) (by omega)
    have keep := b.keep (addr j)
      (by intro e; have := congrArg BitVec.toNat e; omega)
      (by intro e; have := congrArg BitVec.toNat e; omega) (.inr (by omega)) (.inl (by omega))
    rw [← first_eq,← first_eq,first,first,keep]
  refine ⟨⟨lo,hi,b.append.mode,b.step,?_,?_,l.valid,l.low,l.align,l.high,le⟩,b.cur.trans cur.symm,
    by omega⟩
  · change word z (addr a.child) 0 + BitVec.ofNat 64 (32*a.k) = a.drawn
    rw [stable _ (by unfold Draw.child; split <;> omega) (by unfold Draw.child; split <;> omega)]
    exact l.draw
  · change word z (addr a.sibling) 0 = a.base
    rw [stable _ (by unfold Draw.sibling; split <;> omega) (by unfold Draw.sibling; split <;> omega)]
    exact l.start
end
section
open RiscvZkvm.Rv64 OracleComp
open Uniform2752.JoinLabel (Fits divisor)
open Frames (capacity lists)
def base : Nat → Nat
  | 0 => 0xc0000
  | j+1 => base j + 72 * capacity j

private theorem shifted (x n : Nat) :
    Frames.w x <<< n = Frames.w (x * 2^n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod,
    BitVec.toNat_ofNat]

theorem base_word (j : Nat) : lists j = Frames.w (base j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [lists,Frames.advance,Frames.stop,Frames.output,Frames.limit,ih,shifted,shifted]
    simp only [Frames.w,← BitVec.ofNat_add]
    congr 1
    rw [base]
    omega

theorem base_mono : Monotone base := by
  apply monotone_nat_of_le_succ
  intro j
  rw [base]
  omega

theorem base_aligned (j : Nat) : base j % 8 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [base]; omega

theorem base_end : base 824 ≤ 0x830000 := by decide +kernel

theorem pool {j : Nat} (hi : j < 824) :
    0xb2010 ≤ base j ∧ base j + 32*capacity j ≤ 0x830000 := by
  have low : base 0 ≤ base j := base_mono (Nat.zero_le _)
  have high := (base_mono (show j+1 ≤ 824 from hi)).trans base_end
  rw [base] at high
  change 0xc0000 ≤ base j at low
  omega

theorem separate {i j : Nat} (lt : i < j) : base i + 32*capacity i ≤ base j := by
  have eq := base_mono (show i+1 ≤ j from lt)
  rw [base] at eq
  omega

private theorem trunc {n : Nat} (lt : n < 2^32) :
    ((Frames.w n).truncate 32).zeroExtend 64 = Frames.w n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
    Nat.mod_eq_of_lt lt]

theorem list_start {j : Nat} (hi : j < 824) :
    ((lists j).truncate 32).zeroExtend 64 = Frames.w (base j) := by
  rw [base_word]
  exact trunc (by have := (pool hi).2; omega)

theorem list_limit {j : Nat} (hi : j < 824) :
    (((Frames.limit j (lists j)).truncate 32).zeroExtend 64).toNat = base j + 32*capacity j := by
  have bound := (pool hi).2
  rw [Frames.limit,base_word,shifted,← BitVec.ofNat_add,trunc (by omega),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem node_modulus {j : Nat} (hi : j < 412) : Fits (Frames.modulus j) ∧
    ((Frames.w (Frames.modulus j)).truncate 32).zeroExtend 64 = divisor (Frames.modulus j) := by
  have all : ∀ i : Fin 412, Fits (Frames.modulus i.val) := by
    unfold Fits
    decide +kernel
  have fit := all ⟨j,hi⟩
  exact ⟨fit,trunc (by have : Frames.modulus j ≤ 2^19 := fit.2.1; omega)⟩
end
#print axioms base_word
#print axioms base_mono
#print axioms base_aligned
#print axioms base_end
#print axioms pool
#print axioms separate
#print axioms list_start
#print axioms list_limit
#print axioms node_modulus
end Alias29.U2752.HT3.Launch.Group.Lazy
