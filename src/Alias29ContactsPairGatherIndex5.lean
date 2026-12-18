import Alias29ContactsPairGatherPool50
import Alias29ContactsPairGatherPool51
import Alias29ContactsPairGatherPool52
import Alias29ContactsPairGatherPool53
import Alias29ContactsPairGatherPool54
import Alias29ContactsPairGatherPool55
import Alias29ContactsPairGatherPool56
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf50 (l : Nat) := match l with
  | 0 => packet500
  | 1 => packet501
  | 2 => packet502
  | 3 => packet503
  | 4 => packet504
  | 5 => packet505
  | 6 => packet506
  | _ => fun _ _ _ => 0
theorem shelf50_ok (l : Nat) (h : l≤6) (i o : Bool) :
    agrees 16 9 0 l i o (shelf50 l i o) := by
  cases l
  · exact packet500_ok i o
  rename_i l
  cases l
  · exact packet501_ok i o
  rename_i l
  cases l
  · exact packet502_ok i o
  rename_i l
  cases l
  · exact packet503_ok i o
  rename_i l
  cases l
  · exact packet504_ok i o
  rename_i l
  cases l
  · exact packet505_ok i o
  rename_i l
  cases l
  · exact packet506_ok i o
  rename_i l
  omega
def shelf51 (l : Nat) := match l with
  | 0 => packet510
  | 1 => packet511
  | 2 => packet512
  | 3 => packet513
  | 4 => packet514
  | 5 => packet515
  | _ => fun _ _ _ => 0
theorem shelf51_ok (l : Nat) (h : l≤5) (i o : Bool) :
    agrees 16 9 1 l i o (shelf51 l i o) := by
  cases l
  · exact packet510_ok i o
  rename_i l
  cases l
  · exact packet511_ok i o
  rename_i l
  cases l
  · exact packet512_ok i o
  rename_i l
  cases l
  · exact packet513_ok i o
  rename_i l
  cases l
  · exact packet514_ok i o
  rename_i l
  cases l
  · exact packet515_ok i o
  rename_i l
  omega
def shelf52 (l : Nat) := match l with
  | 0 => packet520
  | 1 => packet521
  | 2 => packet522
  | 3 => packet523
  | 4 => packet524
  | _ => fun _ _ _ => 0
theorem shelf52_ok (l : Nat) (h : l≤4) (i o : Bool) :
    agrees 16 9 2 l i o (shelf52 l i o) := by
  cases l
  · exact packet520_ok i o
  rename_i l
  cases l
  · exact packet521_ok i o
  rename_i l
  cases l
  · exact packet522_ok i o
  rename_i l
  cases l
  · exact packet523_ok i o
  rename_i l
  cases l
  · exact packet524_ok i o
  rename_i l
  omega
def shelf53 (l : Nat) := match l with
  | 0 => packet530
  | 1 => packet531
  | 2 => packet532
  | 3 => packet533
  | _ => fun _ _ _ => 0
theorem shelf53_ok (l : Nat) (h : l≤3) (i o : Bool) :
    agrees 16 9 3 l i o (shelf53 l i o) := by
  cases l
  · exact packet530_ok i o
  rename_i l
  cases l
  · exact packet531_ok i o
  rename_i l
  cases l
  · exact packet532_ok i o
  rename_i l
  cases l
  · exact packet533_ok i o
  rename_i l
  omega
def shelf54 (l : Nat) := match l with
  | 0 => packet540
  | 1 => packet541
  | 2 => packet542
  | _ => fun _ _ _ => 0
theorem shelf54_ok (l : Nat) (h : l≤2) (i o : Bool) :
    agrees 16 9 4 l i o (shelf54 l i o) := by
  cases l
  · exact packet540_ok i o
  rename_i l
  cases l
  · exact packet541_ok i o
  rename_i l
  cases l
  · exact packet542_ok i o
  rename_i l
  omega
def shelf55 (l : Nat) := match l with
  | 0 => packet550
  | 1 => packet551
  | _ => fun _ _ _ => 0
theorem shelf55_ok (l : Nat) (h : l≤1) (i o : Bool) :
    agrees 16 9 5 l i o (shelf55 l i o) := by
  cases l
  · exact packet550_ok i o
  rename_i l
  cases l
  · exact packet551_ok i o
  rename_i l
  omega
def shelf56 (l : Nat) := match l with
  | 0 => packet560
  | _ => fun _ _ _ => 0
theorem shelf56_ok (l : Nat) (h : l≤0) (i o : Bool) :
    agrees 16 9 6 l i o (shelf56 l i o) := by
  cases l
  · exact packet560_ok i o
  rename_i l
  omega
def block5 (e : Nat) := match e with
  | 0 => shelf50
  | 1 => shelf51
  | 2 => shelf52
  | 3 => shelf53
  | 4 => shelf54
  | 5 => shelf55
  | 6 => shelf56
  | _ => fun _ _ _ _ => 0
theorem block5_ok (e l : Nat) (h : e+l≤6) (i o : Bool) :
    agrees 16 9 e l i o (block5 e l i o) := by
  cases e
  · exact shelf50_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf51_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf52_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf53_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf54_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf55_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf56_ok l (by omega) i o
  rename_i e
  omega
#print axioms block5_ok
end Alias29.PairLite
