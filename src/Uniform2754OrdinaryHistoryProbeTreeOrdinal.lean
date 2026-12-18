import Uniform2754OrdinaryHistoryProbeTreeAnswer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree

def ordinal : List Bool → ℕ
  | [] => 0
  | b::xs => b.toNat * 2^xs.length + ordinal xs

theorem small (xs : List Bool) : ordinal xs < 2^xs.length := by
  induction xs with
  | nil => simp [ordinal]
  | cons b xs ih =>
    cases b <;> simp only [ordinal,List.length_cons,pow_succ,Bool.toNat_true,
      Bool.toNat_false,one_mul,zero_mul] <;> omega

theorem sameOrdinal (x y : List Bool) (l : x.length=y.length) (h : ordinal x=ordinal y) :
    x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons b xs ih =>
    cases y with
    | nil => simp at l
    | cons c ys =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at l
      have i := small xs
      have j := small ys
      rw [l] at i
      rw [ordinal,ordinal,l] at h
      have k : b=c := by
        cases b <;> cases c <;> simp at h ⊢ <;> omega
      subst c
      rw [ih ys l (Nat.add_left_cancel h)]

theorem appendLast (xs : List Bool) (b : Bool) :
    ordinal (xs++[b]) = 2*ordinal xs + b.toNat := by
  induction xs with
  | nil => simp [ordinal]
  | cons c xs ih =>
    simp only [List.cons_append,ordinal,List.length_append,List.length_singleton,pow_succ,ih]
    ring

theorem traceLast (xs : List Bool) (b : Bool) (ys : List Bool) (t : ℕ) (x : Site) :
    (trace (xs++b::ys) t x (t+xs.length)).val =
      (x.val * 2^xs.length + ordinal xs + 1024 + b.toNat)%2049 := by
  induction xs generalizing x t with
  | nil => simp [trace,ordinal,incoming]
  | cons c xs ih =>
    have g : t + (c::xs).length = t+1+xs.length := by simp;omega
    rw [g,List.cons_append,trace,if_neg (by omega),ih]
    simp only [step,List.length_cons,ordinal,pow_succ]
    rw [show x.val*(2^xs.length*2)+(c.toNat*2^xs.length+ordinal xs) =
      (2*x.val+c.toNat)*2^xs.length+ordinal xs by ring]
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
#print axioms sameOrdinal
#print axioms traceLast
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
