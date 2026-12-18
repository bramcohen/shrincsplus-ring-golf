import Alias29ContactsPairGatherPool40
import Alias29ContactsPairGatherPool41
import Alias29ContactsPairGatherPool42
import Alias29ContactsPairGatherPool43
import Alias29ContactsPairGatherPool44
import Alias29ContactsPairGatherPool45
import Alias29ContactsPairGatherPool46
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf40 (l : Nat) := match l with
  | 0 => packet400
  | 1 => packet401
  | 2 => packet402
  | 3 => packet403
  | 4 => packet404
  | 5 => packet405
  | 6 => packet406
  | _ => fun _ _ _ => 0
theorem shelf40_ok (l : Nat) (h : l≤6) (i o : Bool) :
    agrees 16 2 0 l i o (shelf40 l i o) := by
  cases l
  · exact packet400_ok i o
  rename_i l
  cases l
  · exact packet401_ok i o
  rename_i l
  cases l
  · exact packet402_ok i o
  rename_i l
  cases l
  · exact packet403_ok i o
  rename_i l
  cases l
  · exact packet404_ok i o
  rename_i l
  cases l
  · exact packet405_ok i o
  rename_i l
  cases l
  · exact packet406_ok i o
  rename_i l
  omega
def shelf41 (l : Nat) := match l with
  | 0 => packet410
  | 1 => packet411
  | 2 => packet412
  | 3 => packet413
  | 4 => packet414
  | 5 => packet415
  | _ => fun _ _ _ => 0
theorem shelf41_ok (l : Nat) (h : l≤5) (i o : Bool) :
    agrees 16 2 1 l i o (shelf41 l i o) := by
  cases l
  · exact packet410_ok i o
  rename_i l
  cases l
  · exact packet411_ok i o
  rename_i l
  cases l
  · exact packet412_ok i o
  rename_i l
  cases l
  · exact packet413_ok i o
  rename_i l
  cases l
  · exact packet414_ok i o
  rename_i l
  cases l
  · exact packet415_ok i o
  rename_i l
  omega
def shelf42 (l : Nat) := match l with
  | 0 => packet420
  | 1 => packet421
  | 2 => packet422
  | 3 => packet423
  | 4 => packet424
  | _ => fun _ _ _ => 0
theorem shelf42_ok (l : Nat) (h : l≤4) (i o : Bool) :
    agrees 16 2 2 l i o (shelf42 l i o) := by
  cases l
  · exact packet420_ok i o
  rename_i l
  cases l
  · exact packet421_ok i o
  rename_i l
  cases l
  · exact packet422_ok i o
  rename_i l
  cases l
  · exact packet423_ok i o
  rename_i l
  cases l
  · exact packet424_ok i o
  rename_i l
  omega
def shelf43 (l : Nat) := match l with
  | 0 => packet430
  | 1 => packet431
  | 2 => packet432
  | 3 => packet433
  | _ => fun _ _ _ => 0
theorem shelf43_ok (l : Nat) (h : l≤3) (i o : Bool) :
    agrees 16 2 3 l i o (shelf43 l i o) := by
  cases l
  · exact packet430_ok i o
  rename_i l
  cases l
  · exact packet431_ok i o
  rename_i l
  cases l
  · exact packet432_ok i o
  rename_i l
  cases l
  · exact packet433_ok i o
  rename_i l
  omega
def shelf44 (l : Nat) := match l with
  | 0 => packet440
  | 1 => packet441
  | 2 => packet442
  | _ => fun _ _ _ => 0
theorem shelf44_ok (l : Nat) (h : l≤2) (i o : Bool) :
    agrees 16 2 4 l i o (shelf44 l i o) := by
  cases l
  · exact packet440_ok i o
  rename_i l
  cases l
  · exact packet441_ok i o
  rename_i l
  cases l
  · exact packet442_ok i o
  rename_i l
  omega
def shelf45 (l : Nat) := match l with
  | 0 => packet450
  | 1 => packet451
  | _ => fun _ _ _ => 0
theorem shelf45_ok (l : Nat) (h : l≤1) (i o : Bool) :
    agrees 16 2 5 l i o (shelf45 l i o) := by
  cases l
  · exact packet450_ok i o
  rename_i l
  cases l
  · exact packet451_ok i o
  rename_i l
  omega
def shelf46 (l : Nat) := match l with
  | 0 => packet460
  | _ => fun _ _ _ => 0
theorem shelf46_ok (l : Nat) (h : l≤0) (i o : Bool) :
    agrees 16 2 6 l i o (shelf46 l i o) := by
  cases l
  · exact packet460_ok i o
  rename_i l
  omega
def block4 (e : Nat) := match e with
  | 0 => shelf40
  | 1 => shelf41
  | 2 => shelf42
  | 3 => shelf43
  | 4 => shelf44
  | 5 => shelf45
  | 6 => shelf46
  | _ => fun _ _ _ _ => 0
theorem block4_ok (e l : Nat) (h : e+l≤6) (i o : Bool) :
    agrees 16 2 e l i o (block4 e l i o) := by
  cases e
  · exact shelf40_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf41_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf42_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf43_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf44_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf45_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf46_ok l (by omega) i o
  rename_i e
  omega
#print axioms block4_ok
end Alias29.PairLite
