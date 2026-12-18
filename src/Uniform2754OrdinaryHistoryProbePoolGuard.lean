import Uniform2754OrdinaryHistoryProbeRimOrient
import Uniform2754RimArithmeticSieve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Cut GuardRank)

def alignedMid (x y : Site) (m : ℕ) := y.val=(2*x.val+m)%2049

structure Coords (a w : End) (p : Cut) : Prop where
  mid : alignedMid w.x a.mid p.1
  opp : alignedMid w.x a.opp p.2
  low : p.1 < 2049
  high : p.2 < 2049

variable {a w : End} {p : Cut} {x y : Site} {m : ℕ}

theorem midAt (h : alignedMid x y m) (k : m < 2049) (b : Bool) :
    y=step x b ↔ m=b.toNat := by
  unfold alignedMid at h
  rw [Fin.ext_iff,h]
  cases b <;> simp only [step,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem leafAt (h : alignedMid x y m) (b c d : Bool) :
    step y d=step (step x b) c ↔ (2*m+d.toNat)%2049=2*b.toNat+c.toNat := by
  rw [Fin.ext_iff]
  unfold alignedMid at h
  simp only [step,h]
  have u : b.toNat ≤ 1 := by cases b <;> decide
  have v : c.toNat ≤ 1 := by cases c <;> decide
  omega

theorem pairAt (h : alignedMid x y m) (k : m < 2049) (b c : Bool) :
    Pair y (step (step x b) c) ↔
    (2*b.toNat+4098+c.toNat-2*m)%2049 ≤ 1 := by
  rw [Pair,eq_comm,show step (step x b) c=step y true ↔ step y true=step (step x b) c from eq_comm,
    leafAt h,leafAt h]
  have u : b.toNat ≤ 1 := by cases b <;> decide
  have v : c.toNat ≤ 1 := by cases c <;> decide
  simp only [Bool.toNat_false,Bool.toNat_true]
  rw [show ∀ d : ℕ,d ≤ 1 ↔ d=0 ∨ d=1 from fun d => by omega]
  apply or_congr <;> omega

structure HasRank (a : End) (q : GuardRank) : Prop where
  first : a.word.a=q.i
  second : a.word.b=q.j
  third : a.word.c=q.k

theorem opposite (b : Bool) : (!b).toNat = 1-b.toNat := by cases b <;> rfl
theorem oppose (n : ℕ) (b : Bool) : n+(1-b.toNat)=n+1-b.toNat := by
  cases b <;> simp

theorem hitList {g q : GuardRank} (hg : HasRank w g) (hq : HasRank a q)
    (c : Coords a w p) :
    RimArithmetic.hits g q w.u.toNat w.v.toNat a.v.toNat p =
      [decide (GuardS a w),decide (GuardT a w),
        decide (GuardR a w ∨ GuardX a w false),decide (GuardR a w ∨ GuardX a w true)] := by
  simp only [RimArithmetic.hits,GuardS,GuardT,GuardR,GuardX,End.leaf,End.sib,
    show w.mid=step w.x w.u by rfl,show w.opp=step w.x (!w.u) by rfl,
    midAt c.mid c.low,midAt c.opp c.high,leafAt c.mid,pairAt c.mid c.low,
    hg.first,hg.second,hg.third,hq.first,hq.second,hq.third,
    Bool.toNat_false,Bool.toNat_true,Nat.add_zero,oppose,opposite]

#print axioms hitList
def helperEnd (w : Path) (u : Rim.StampKey w) (c : PhysicalRanks.Column) (q : GuardWord) : End :=
  ⟨Rim.returnSite u c,c.1,c.2.1,q⟩
def firstSpot (w : Path) := Rim.spot (t:=44) (n:=0) w (by decide) (by decide)
def nextSpot (w : Path) := Rim.spot (t:=44) (n:=1) w (by decide) (by decide)

def frontPair (j : Fin 2) (u : ℕ) : Cut :=
  ((2048+2*j.val+u)%2049,(2049+2*j.val-u)%2049)
def backPair (j : Fin 3) (u : ℕ) : Cut :=
  (1024+j.val,1025+j.val-2*u)

theorem frontCoord (w : Path) (j : Fin 2) (c : PhysicalRanks.Column) (g q : GuardWord) :
    Coords (helperEnd w (firstSpot w j) c q) (endAt w g) (frontPair j c.1.toNat) := by
  have z : Rim.returnSite (firstSpot w j) c=Rim.mark (w.site 44) 0 j.val := by
    rw [firstSpot,Rim.returnSite,Rim.spotTime,if_pos rfl,Rim.spotSite]
  constructor
  · simp only [alignedMid,endAt,End.mid,helperEnd,z,frontPair,Rim.mark,step,pow_zero,mul_one]
    omega
  · simp only [alignedMid,endAt,End.opp,helperEnd,z,frontPair,Rim.mark,step,pow_zero,mul_one,opposite]
    have k : c.1.toNat ≤ 1 := by cases c.1 <;> decide
    omega
  · exact Nat.mod_lt _ (by decide)
  exact Nat.mod_lt _ (by decide)

theorem backCoord (w : Path) (j : Fin 3) (c : PhysicalRanks.Column) (g q : GuardWord) :
    Coords (helperEnd w (nextSpot w j) c q) (endAt w g) (backPair j c.1.toNat) := by
  have z : step (Rim.returnSite (nextSpot w j) c) c.1=Rim.mark (w.site 44) 1 j.val := by
    rw [nextSpot,Rim.returnSite,Rim.spotTime,if_neg (by decide)]
    exact (previous (Rim.pt (nextSpot w j)) c.1).choose_spec
  have k : c.1.toNat ≤ 1 := by cases c.1 <;> decide
  constructor
  · simp only [alignedMid,endAt,End.mid,helperEnd,z,backPair,Rim.mark,pow_one]
    omega
  · have r := congrArg Fin.val z
    simp only [alignedMid,endAt,End.opp,helperEnd,backPair,Rim.mark,step,pow_one,opposite] at r ⊢
    omega
  · simp only [backPair];omega
  simp only [backPair];omega
#print axioms frontCoord
#print axioms backCoord
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
