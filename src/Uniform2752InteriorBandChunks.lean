import Uniform2752InteriorBandPrimitive
import Uniform2752InteriorBandTableEval

/-! Share the scalar products of four eight-entry rows. See InteriorTransportPrimitive2752.md. -/
namespace Uniform2752InteriorBandRates.Cache
open Uniform2752InteriorBandLane Uniform2752InteriorBandTransport
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def chunk (i : Nat) := (colN.drop (8*i)).take 8

def okRow (a : List Nat) :=
  Nat.beq a.length 8 && a.all (fun x => decide (x < 2^32))

def choose (x : Bool) (a : List Nat) := if x then a else sel zero10

theorem choose_ok {a : List Nat} (ha : okRow a = true) (x : Bool) :
    okRow (choose x a) = true := by
  cases x
  · rfl
  · exact ha

theorem choose_dot (x : Bool) (a c : List Nat) :
    dot (choose x a) c = if x then dotN a c else 0 := by
  cases x
  · have e (n : Nat) (l : List Nat) : dot (List.replicate n 0) l = 0 := by
      induction n generalizing l with
      | zero => cases l <;> rfl
      | succ n ih => cases l <;> simp [List.replicate_succ,dot,ih]
    exact e 8 c
  · exact (dotN_eq _ _).symm

theorem dot_append (a b c d : List Nat) (h : a.length = c.length) :
    dot (a ++ b) (c ++ d) = dot a c + dot b d := by
  induction a generalizing c with
  | nil => cases c <;> simp_all [dot]
  | cons x a ih =>
    cases c with
    | nil => simp at h
    | cons y c =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.cons_append,List.cons_append,dot,dot,ih c h,Nat.add_assoc]

def shortBest (z : Nat) := Nat.mod (reduceN 6 z) 281474976710656

theorem fourRun (rs : List (List Nat)) {a b c d : List Nat}
    (ha : okRow a = true) (hb : okRow b = true) (hc : okRow c = true) (hd : okRow d = true) :
    run 6 32 rs colN (a ++ (b ++ (c ++ (d ++ [])))) =
    shortBest (dot a (chunk 0) + (dot b (chunk 1) + (dot c (chunk 2) + dot d (chunk 3)))) := by
  simp only [okRow,Bool.and_eq_true,Nat.beq_eq] at ha hb hc hd
  have ok : ((a ++ (b ++ (c ++ d))).length ≤ 32 ∧
      (a ++ (b ++ (c ++ d))).all (fun u => decide (u < 2^32)) = true) := by
    simp only [List.length_append,List.all_append,ha.1,hb.1,hc.1,hd.1,ha.2,hb.2,hc.2,hd.2]
    exact ⟨Nat.le_refl _,rfl⟩
  rw [List.append_nil,run,if_pos ok,← bestN_eq,bestN,dotN_eq]
  have e : colN = chunk 0 ++ (chunk 1 ++ (chunk 2 ++ chunk 3)) := by decide +kernel
  rw [e,dot_append _ _ _ _ ha.1,dot_append _ _ _ _ hb.1,dot_append _ _ _ _ hc.1]
  rfl

#print axioms fourRun
end Uniform2752InteriorBandRates.Cache
