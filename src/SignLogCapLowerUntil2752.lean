import SignLogCapLowerCredit2752
import SignLogCapLowerHandoff2752

namespace Alias29.U2752.LogHeap.Meter
set_option maxRecDepth 17000
set_option maxHeartbeats 1800000

section
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
def blocksLeft (l : Layer) (a : Account) := 2*slots l - 2*Account.total l a
def remaining (l : Layer) (a : Account) (q : Nat) := work l - (Account.cost l a + 200000 + q)

variable {l : Layer} {a b : Account} {i step r v q k d : Nat}

structure Pays (l : Layer) (a : Account) (q : Nat) (b : Account) (k c o : Nat) : Prop where
  blocks : c + blocksLeft l b ≤ blocksLeft l a
  cost : o + remaining l b k ≤ remaining l a q
  less : remaining l b k < remaining l a q

theorem budget_room (l : Layer) : 400000 ≤ 252*slots l := by cases l <;> decide

theorem ample (valid : Account.Valid l a) (le : q ≤ 130000) :
    1000 ≤ remaining l a q := by
  have := valid.budget.2
  have := budget_room l
  unfold remaining
  omega

theorem phases (valid : Account.Valid l a) (advance : q + d ≤ k)
    (limit : k ≤ 130000) (pos : 0 < d) : Pays l a q a k 0 d := by
  have := ample valid limit
  constructor
  · omega
  all_goals unfold remaining at *; omega

theorem Charge.pays (charge : Charge l a i step r v) (depth : d ≤ 1984) :
    Pays l a (64*d+16) (a.scan i v) (64*d+34) 0 (18+4*v) := by
  have room := ample charge.valid (q := 64*d+34) (by omega)
  have := charge.cost
  constructor
  · rw [blocksLeft,blocksLeft,charge.blocks,Nat.zero_add]
  all_goals unfold remaining at *; omega

theorem Produced.pays (prod : Produced l a b i v) (depth : d ≤ 1984) :
    Pays l a (64*(d+1)+16) b (64*d) 1 (77+4*v+returnCost i (a.len i)) := by
  have room := ample prod.valid (q := 64*d) (by omega)
  have := prod.cost
  have := prod.blocks
  have := prod.valid.budget.1
  constructor
  · unfold blocksLeft; omega
  all_goals unfold remaining at *; omega

theorem tip_pays (valid : Account.Valid l a) (lo : 4 ≤ i) (hi : i < count l)
    (free : a.len i < capacity l i) (depth : d ≤ 1984) :
    Pays l a (64*(d+1)+6) (a.bump i) (64*d) 2 (103+7*a.len i) := by
  have room := ample (valid.bump_one free) (q := 64*d) (by omega)
  have cost := Account.bump_cost a (by omega : 2 ≤ i) hi
  rw [Account.price,if_neg (by omega : ¬ i < 4)] at cost
  have := Account.bump_total a (by omega : 2 ≤ i) hi
  have := (valid.bump_one free).budget.1
  constructor
  · unfold blocksLeft; omega
  all_goals unfold remaining at *; omega
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Transfer Stop Again)
open Uniform2752.Digest (Place)
abbrev Invariant := MachineState → Nat → Nat → Prop

structure Pass (s t : MachineState) : Prop where
  transfer : Transfer s t
  pad : t.getMem 0x18f8 = s.getMem 0x18f8

def UntilWith (h : Hash) (p : Place) (l : Layer) (I : Invariant)
    (path : MachineState → MachineState → Nat → Nat → Prop) (s : MachineState) (b o : Nat) :=
  ∃ u c d left rest, path s u c d ∧
    c + left ≤ b ∧ d + rest ≤ o ∧ Pass s u ∧ Stop p l u ∧
    ∀ t, Again h l u t → I t left rest

abbrev Until (h : Hash) (p : Place) (l : Layer) (I : Invariant) :=
  UntilWith h p l I (fun s u => FixedSegment SignerLog.image h (fun w => w = u) s)

variable {h : Hash} {p : Place} {l : Layer} {s t u : MachineState} {I : Invariant}
    {b o c d k n q r : Nat} {a z : Account}

theorem Pass.trans (f : Pass s t) (g : Pass t u) : Pass s u :=
  ⟨⟨g.transfer.base.trans f.transfer.base,g.transfer.saved.trans f.transfer.saved,
    g.transfer.count.trans f.transfer.count,f.transfer.frame.trans g.transfer.frame⟩,
    g.pad.trans f.pad⟩

theorem pass_kept (keep : TopSeek.Kept s t) : Pass s t :=
  ⟨⟨keep.regs _ (by decide),congrFun keep.mem _,congrFun keep.mem _,
    fun _ _ => congrFun keep.mem _⟩,congrFun keep.mem _⟩

theorem UntilWith.pre {path : MachineState → MachineState → Nat → Nat → Prop}
    (tail : UntilWith h p l I path t k n) (run : path s t c d)
    (join : ∀ u c' d', path t u c' d' → path s u (c+c') (d+d'))
    (tr : Pass s t) (cb : c+k ≤ b) (co : d+n ≤ o) : UntilWith h p l I path s b o := by
  obtain ⟨u,c',d',left,rest,restPath,hb,ho,pass,stop,again⟩ := tail
  exact ⟨u,c+c',d+d',left,rest,join u c' d' restPath,by omega,by omega,tr.trans pass,stop,again⟩

theorem Until.pre (tail : Until h p l I t k n)
    (run : FixedSegment SignerLog.image h (fun w => w = t) s c d)
    (tr : Pass s t) (cb : c+k ≤ b) (co : d+n ≤ o) : Until h p l I s b o := by
  apply UntilWith.pre tail run _ tr cb co
  intro u b' o' path
  exact run.bind (fun w eq => by subst w; exact path)

#print axioms UntilWith.pre

theorem Until.pay (tail : Until h p l I t (blocksLeft l z) (remaining l z r))
    (run : FixedSegment SignerLog.image h (fun w => w = t) s c d)
    (tr : Pass s t) (price : Pays l a q z r c d) :
    Until h p l I s (blocksLeft l a) (remaining l a q) :=
  tail.pre run tr price.blocks price.cost

theorem Until.steps (tail : Until h p l I t (blocksLeft l z) (remaining l z r))
    (run : Steps SignerLog.image s d d t) (tr : Pass s t)
    (price : Pays l a q z r 0 d) :
    Until h p l I s (blocksLeft l a) (remaining l a q) :=
  tail.pay (.steps run (.next rfl)) tr price

theorem terminal (run : FixedSegment SignerLog.image h (fun w => w = t) s c d)
    (tr : Pass s t) (stop : Stop p l t) (no : ∀ h v, ¬Again h l t v)
    (cb : c ≤ b) (co : d ≤ o) : Until h p l I s b o :=
  ⟨t,c,d,0,0,run,cb,co,tr,stop,fun v go => (no h v go).elim⟩
end

end Alias29.U2752.LogHeap.Meter
