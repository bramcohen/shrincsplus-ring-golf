import Alias29ContactsPairGatherPool30
import Alias29ContactsPairGatherPool31
import Alias29ContactsPairGatherPool32
import Alias29ContactsPairGatherPool33
import Alias29ContactsPairGatherPool34
import Alias29ContactsPairGatherPool35
import Alias29ContactsPairGatherPool36
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf30 (l : Nat) := match l with
  | 0 => packet300
  | 1 => packet301
  | 2 => packet302
  | 3 => packet303
  | 4 => packet304
  | 5 => packet305
  | 6 => packet306
  | _ => fun _ _ _ => 0
theorem shelf30_ok (l : Nat) (h : l≤6) (i o : Bool) :
    agrees 64 1 0 l i o (shelf30 l i o) := by
  cases l
  · exact packet300_ok i o
  rename_i l
  cases l
  · exact packet301_ok i o
  rename_i l
  cases l
  · exact packet302_ok i o
  rename_i l
  cases l
  · exact packet303_ok i o
  rename_i l
  cases l
  · exact packet304_ok i o
  rename_i l
  cases l
  · exact packet305_ok i o
  rename_i l
  cases l
  · exact packet306_ok i o
  rename_i l
  omega
def shelf31 (l : Nat) := match l with
  | 0 => packet310
  | 1 => packet311
  | 2 => packet312
  | 3 => packet313
  | 4 => packet314
  | 5 => packet315
  | _ => fun _ _ _ => 0
theorem shelf31_ok (l : Nat) (h : l≤5) (i o : Bool) :
    agrees 64 1 1 l i o (shelf31 l i o) := by
  cases l
  · exact packet310_ok i o
  rename_i l
  cases l
  · exact packet311_ok i o
  rename_i l
  cases l
  · exact packet312_ok i o
  rename_i l
  cases l
  · exact packet313_ok i o
  rename_i l
  cases l
  · exact packet314_ok i o
  rename_i l
  cases l
  · exact packet315_ok i o
  rename_i l
  omega
def shelf32 (l : Nat) := match l with
  | 0 => packet320
  | 1 => packet321
  | 2 => packet322
  | 3 => packet323
  | 4 => packet324
  | _ => fun _ _ _ => 0
theorem shelf32_ok (l : Nat) (h : l≤4) (i o : Bool) :
    agrees 64 1 2 l i o (shelf32 l i o) := by
  cases l
  · exact packet320_ok i o
  rename_i l
  cases l
  · exact packet321_ok i o
  rename_i l
  cases l
  · exact packet322_ok i o
  rename_i l
  cases l
  · exact packet323_ok i o
  rename_i l
  cases l
  · exact packet324_ok i o
  rename_i l
  omega
def shelf33 (l : Nat) := match l with
  | 0 => packet330
  | 1 => packet331
  | 2 => packet332
  | 3 => packet333
  | _ => fun _ _ _ => 0
theorem shelf33_ok (l : Nat) (h : l≤3) (i o : Bool) :
    agrees 64 1 3 l i o (shelf33 l i o) := by
  cases l
  · exact packet330_ok i o
  rename_i l
  cases l
  · exact packet331_ok i o
  rename_i l
  cases l
  · exact packet332_ok i o
  rename_i l
  cases l
  · exact packet333_ok i o
  rename_i l
  omega
def shelf34 (l : Nat) := match l with
  | 0 => packet340
  | 1 => packet341
  | 2 => packet342
  | _ => fun _ _ _ => 0
theorem shelf34_ok (l : Nat) (h : l≤2) (i o : Bool) :
    agrees 64 1 4 l i o (shelf34 l i o) := by
  cases l
  · exact packet340_ok i o
  rename_i l
  cases l
  · exact packet341_ok i o
  rename_i l
  cases l
  · exact packet342_ok i o
  rename_i l
  omega
def shelf35 (l : Nat) := match l with
  | 0 => packet350
  | 1 => packet351
  | _ => fun _ _ _ => 0
theorem shelf35_ok (l : Nat) (h : l≤1) (i o : Bool) :
    agrees 64 1 5 l i o (shelf35 l i o) := by
  cases l
  · exact packet350_ok i o
  rename_i l
  cases l
  · exact packet351_ok i o
  rename_i l
  omega
def shelf36 (l : Nat) := match l with
  | 0 => packet360
  | _ => fun _ _ _ => 0
theorem shelf36_ok (l : Nat) (h : l≤0) (i o : Bool) :
    agrees 64 1 6 l i o (shelf36 l i o) := by
  cases l
  · exact packet360_ok i o
  rename_i l
  omega
def block3 (e : Nat) := match e with
  | 0 => shelf30
  | 1 => shelf31
  | 2 => shelf32
  | 3 => shelf33
  | 4 => shelf34
  | 5 => shelf35
  | 6 => shelf36
  | _ => fun _ _ _ _ => 0
theorem block3_ok (e l : Nat) (h : e+l≤6) (i o : Bool) :
    agrees 64 1 e l i o (block3 e l i o) := by
  cases e
  · exact shelf30_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf31_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf32_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf33_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf34_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf35_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf36_ok l (by omega) i o
  rename_i e
  omega
#print axioms block3_ok
end Alias29.PairLite
