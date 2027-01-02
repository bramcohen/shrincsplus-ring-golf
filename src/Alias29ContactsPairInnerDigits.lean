import Alias29ContactsPairInnerCalc
namespace Short2755.Primary.RootGame.Alias29.FastPairs
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
section
open PhysicalRanks Contacts Contacts.Masks
private theorem bonusEq {q : Nat → Nat} {u v : Bool} {m : Mask} {a : Nat} (z : q 16 = 0) (h : List Nat)
    (ok : ((four u v m 1024 ++ four u v m 1025).all (fun x => x < 10 || x == 16) &&
           (buildHist (four u v m 1024 ++ four u v m 1025) == h)) = true)
    (ea : evalHist q 0 h = a) :
    bonus q u v m = a := by
  have e := sideCount_eq_hist q z (four u v m 1024 ++ four u v m 1025) h ok
  rw [ea] at e
  simpa [bonus, sideCount, List.map_append, List.sum_append] using e

theorem bonus0_0 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape false false false false) = (8 * q 0) :=
  bonusEq z [8,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_1 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape true false false false) = (6 * q 0 + 1 * q 2) :=
  bonusEq z [6,0,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_2 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape false true false false) = (6 * q 0 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [6,0,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_3 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape true true false false) = (6 * q 0 + 1 * q 6) :=
  bonusEq z [6,0,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_4 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape false false true false) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_5 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape true false true false) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_6 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape false true true false) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_7 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape true true true false) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_8 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape false false false true) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_9 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape true false false true) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_10 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape false true false true) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_11 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape true true false true) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_12 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape false false true true) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_13 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape true false true true) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_14 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape false true true true) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus0_15 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false false (shape true true true true) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_0 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape false false false false) = (8 * q 0) :=
  bonusEq z [8,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_1 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape true false false false) = (6 * q 0 + 1 * q 2) :=
  bonusEq z [6,0,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_2 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape false true false false) = (6 * q 0 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [6,0,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_3 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape true true false false) = (6 * q 0 + 1 * q 6) :=
  bonusEq z [6,0,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_4 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape false false true false) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_5 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape true false true false) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_6 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape false true true false) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_7 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape true true true false) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_8 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape false false false true) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_9 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape true false false true) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_10 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape false true false true) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_11 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape true true false true) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_12 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape false false true true) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_13 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape true false true true) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_14 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape false true true true) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus1_15 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q false true (shape true true true true) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_0 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape false false false false) = (8 * q 0) :=
  bonusEq z [8,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_1 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape true false false false) = (6 * q 0 + 1 * q 2) :=
  bonusEq z [6,0,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_2 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape false true false false) = (6 * q 0 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [6,0,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_3 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape true true false false) = (6 * q 0 + 1 * q 6) :=
  bonusEq z [6,0,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_4 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape false false true false) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_5 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape true false true false) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_6 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape false true true false) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_7 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape true true true false) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_8 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape false false false true) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_9 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape true false false true) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_10 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape false true false true) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_11 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape true true false true) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_12 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape false false true true) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_13 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape true false true true) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_14 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape false true true true) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus2_15 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true false (shape true true true true) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_0 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape false false false false) = (8 * q 0) :=
  bonusEq z [8,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_1 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape true false false false) = (6 * q 0 + 1 * q 2) :=
  bonusEq z [6,0,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_2 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape false true false false) = (6 * q 0 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [6,0,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_3 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape true true false false) = (6 * q 0 + 1 * q 6) :=
  bonusEq z [6,0,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_4 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape false false true false) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_5 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape true false true false) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_6 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape false true true false) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_7 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape true true true false) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_8 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape false false false true) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_9 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape true false false true) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_10 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape false true false true) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_11 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape true true false true) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_12 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape false false true true) = (4 * q 0 + 2 * q 1) :=
  bonusEq z [4,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_13 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape true false true true) = (2 * q 0 + 2 * q 1 + 1 * q 2) :=
  bonusEq z [2,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_14 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape false true true true) = (2 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  bonusEq z [2,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega)

theorem bonus3_15 (q : Nat → Nat) (z : q 16 = 0) :
    bonus q true true (shape true true true true) = (2 * q 0 + 2 * q 1 + 1 * q 6) :=
  bonusEq z [2,2,0,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega)

def innerCode (q : Nat → Nat) (f : Nat → Nat → Int) : Int :=
  ((32:Int) * q 0) * f (4 * q 0) (24 * q 0) +
  ((-24:Int) * q 0 + (-4:Int) * q 2) * f (2 * q 0 + 1 * q 2) (18 * q 0 + 3 * q 2) +
  ((-24:Int) * q 0 + (-4:Int) * q 4 + (-4:Int) * q 8) * f (2 * q 0 + 1 * q 4 + 1 * q 8) (18 * q 0 + 3 * q 4 + 3 * q 8) +
  ((24:Int) * q 0 + (4:Int) * q 6) * f (2 * q 0 + 1 * q 6) (14 * q 0 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) +
  ((-32:Int) * q 0 + (-16:Int) * q 1) * f (2 * q 1) (16 * q 0 + 2 * q 1) +
  ((4:Int) * q 0 + (4:Int) * q 1 + (2:Int) * q 2) * f (1 * q 3) (14 * q 0 + 2 * q 1 + 1 * q 2) +
  ((12:Int) * q 0 + (12:Int) * q 1 + (6:Int) * q 4 + (6:Int) * q 8) * f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) +
  ((-4:Int) * q 0 + (-4:Int) * q 1 + (-2:Int) * q 6) * f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) +
  ((12:Int) * q 0 + (12:Int) * q 1 + (6:Int) * q 2) * f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) +
  ((-8:Int) * q 0 + (-8:Int) * q 1 + (-4:Int) * q 6) * f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) +
  ((16:Int) * q 0 + (8:Int) * q 1) * f (2 * q 1) (12 * q 0 + 2 * q 1) +
  ((-4:Int) * q 0 + (-4:Int) * q 1 + (-2:Int) * q 2) * f (1 * q 3) (10 * q 0 + 2 * q 1 + 1 * q 2) +
  ((-4:Int) * q 0 + (-4:Int) * q 1 + (-2:Int) * q 4 + (-2:Int) * q 8) * f (1 * q 5 + 1 * q 9) (6 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) +
  ((4:Int) * q 0 + (4:Int) * q 1 + (2:Int) * q 6) * f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) +
  ((4:Int) * q 0 + (4:Int) * q 1 + (2:Int) * q 4 + (2:Int) * q 8) * f (1 * q 5 + 1 * q 9) (14 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) +
  ((-4:Int) * q 0 + (-4:Int) * q 1 + (-2:Int) * q 6) * f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6) +
  ((-4:Int) * q 0 + (-4:Int) * q 1 + (-2:Int) * q 2) * f (1 * q 3) (6 * q 0 + 2 * q 1 + 3 * q 2) +
  ((-4:Int) * q 0 + (-4:Int) * q 1 + (-2:Int) * q 4 + (-2:Int) * q 8) * f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) +
  ((4:Int) * q 0 + (4:Int) * q 1 + (2:Int) * q 6) * f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6)
set_option maxHeartbeats 5000000 in
theorem fastInner (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    fixedShape q f = innerCode q f := by
  simp only [fixedShape,twice,sign4,parity,Bool.false_eq_true,↓reduceIte,
    c0_0 q f z, bonus0_0 q z, c0_1 q f z, bonus0_1 q z, c0_2 q f z, bonus0_2 q z, c0_3 q f z, bonus0_3 q z, c0_4 q f z, bonus0_4 q z, c0_5 q f z, bonus0_5 q z, c0_6 q f z, bonus0_6 q z, c0_7 q f z, bonus0_7 q z, c0_8 q f z, bonus0_8 q z, c0_9 q f z, bonus0_9 q z, c0_10 q f z, bonus0_10 q z, c0_11 q f z, bonus0_11 q z, c0_12 q f z, bonus0_12 q z, c0_13 q f z, bonus0_13 q z, c0_14 q f z, bonus0_14 q z, c0_15 q f z, bonus0_15 q z, c1_0 q f z, bonus1_0 q z, c1_1 q f z, bonus1_1 q z, c1_2 q f z, bonus1_2 q z, c1_3 q f z, bonus1_3 q z, c1_4 q f z, bonus1_4 q z, c1_5 q f z, bonus1_5 q z, c1_6 q f z, bonus1_6 q z, c1_7 q f z, bonus1_7 q z, c1_8 q f z, bonus1_8 q z, c1_9 q f z, bonus1_9 q z, c1_10 q f z, bonus1_10 q z, c1_11 q f z, bonus1_11 q z, c1_12 q f z, bonus1_12 q z, c1_13 q f z, bonus1_13 q z, c1_14 q f z, bonus1_14 q z, c1_15 q f z, bonus1_15 q z, c2_0 q f z, bonus2_0 q z, c2_1 q f z, bonus2_1 q z, c2_2 q f z, bonus2_2 q z, c2_3 q f z, bonus2_3 q z, c2_4 q f z, bonus2_4 q z, c2_5 q f z, bonus2_5 q z, c2_6 q f z, bonus2_6 q z, c2_7 q f z, bonus2_7 q z, c2_8 q f z, bonus2_8 q z, c2_9 q f z, bonus2_9 q z, c2_10 q f z, bonus2_10 q z, c2_11 q f z, bonus2_11 q z, c2_12 q f z, bonus2_12 q z, c2_13 q f z, bonus2_13 q z, c2_14 q f z, bonus2_14 q z, c2_15 q f z, bonus2_15 q z, c3_0 q f z, bonus3_0 q z, c3_1 q f z, bonus3_1 q z, c3_2 q f z, bonus3_2 q z, c3_3 q f z, bonus3_3 q z, c3_4 q f z, bonus3_4 q z, c3_5 q f z, bonus3_5 q z, c3_6 q f z, bonus3_6 q z, c3_7 q f z, bonus3_7 q z, c3_8 q f z, bonus3_8 q z, c3_9 q f z, bonus3_9 q z, c3_10 q f z, bonus3_10 q z, c3_11 q f z, bonus3_11 q z, c3_12 q f z, bonus3_12 q z, c3_13 q f z, bonus3_13 q z, c3_14 q f z, bonus3_14 q z, c3_15 q f z, bonus3_15 q z]
  unfold innerCode
  push_cast
  ring

def rapidInner (f : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => (multiplicity i : Int) * innerCode (cell (aa i) (bb i) (cc i)) f + rapidInner f i

theorem rapidEq (f : Nat → Nat → Int) (n : Nat) : evalInner f n = rapidInner f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evalInner,rapidInner,ih,fastInner _ _ (by simp [cell])]
#print axioms rapidEq
end

theorem inner00 : rapidInner (mono 0 0) 165 = 0 := by decide +kernel
theorem inner01 : rapidInner (mono 0 1) 165 = 37114784 := by decide +kernel
theorem inner02 : rapidInner (mono 0 2) 165 = 1626282634192 := by decide +kernel
theorem inner03 : rapidInner (mono 0 3) 165 = 26222948297609552 := by decide +kernel
theorem inner10 : rapidInner (mono 1 0) 165 = 67346012 := by decide +kernel
theorem inner11 : rapidInner (mono 1 1) 165 = 895488572860 := by decide +kernel
theorem inner12 : rapidInner (mono 1 2) 165 = 9238417482235348 := by decide +kernel
theorem inner13 : rapidInner (mono 1 3) 165 = 81972246327219949900 := by decide +kernel
theorem inner20 : rapidInner (mono 2 0) 165 = 294209718764 := by decide +kernel
theorem inner21 : rapidInner (mono 2 1) 165 = 2467292773919148 := by decide +kernel
theorem inner22 : rapidInner (mono 2 2) 165 = 19242964462597529796 := by decide +kernel
theorem inner23 : rapidInner (mono 2 3) 165 = 142356722163848370358908 := by decide +kernel
theorem inner30 : rapidInner (mono 3 0) 165 = 560516149398068 := by decide +kernel
theorem inner31 : rapidInner (mono 3 1) 165 = 4055264489134925764 := by decide +kernel
theorem inner32 : rapidInner (mono 3 2) 165 = 28475941270414107251500 := by decide +kernel
theorem inner33 : rapidInner (mono 3 3) 165 = 195227457095728205351568724 := by decide +kernel
end
end Short2755.Primary.RootGame.Alias29.FastPairs
