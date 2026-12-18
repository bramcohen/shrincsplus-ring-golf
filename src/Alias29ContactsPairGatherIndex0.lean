import Alias29ContactsPairGatherPool00
import Alias29ContactsPairGatherPool01
import Alias29ContactsPairGatherPool02
import Alias29ContactsPairGatherPool03
import Alias29ContactsPairGatherPool04
import Alias29ContactsPairGatherPool05
import Alias29ContactsPairGatherPool06
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf00 (l : Nat) := match l with
  | 0 => packet000
  | 1 => packet001
  | 2 => packet002
  | 3 => packet003
  | 4 => packet004
  | 5 => packet005
  | 6 => packet006
  | _ => fun _ _ _ => 0
theorem shelf00_ok (l : Nat) (h : l≤6) (i o : Bool) :
    agrees 16 0 0 l i o (shelf00 l i o) := by
  cases l
  · exact packet000_ok i o
  rename_i l
  cases l
  · exact packet001_ok i o
  rename_i l
  cases l
  · exact packet002_ok i o
  rename_i l
  cases l
  · exact packet003_ok i o
  rename_i l
  cases l
  · exact packet004_ok i o
  rename_i l
  cases l
  · exact packet005_ok i o
  rename_i l
  cases l
  · exact packet006_ok i o
  rename_i l
  omega
def shelf01 (l : Nat) := match l with
  | 0 => packet010
  | 1 => packet011
  | 2 => packet012
  | 3 => packet013
  | 4 => packet014
  | 5 => packet015
  | _ => fun _ _ _ => 0
theorem shelf01_ok (l : Nat) (h : l≤5) (i o : Bool) :
    agrees 16 0 1 l i o (shelf01 l i o) := by
  cases l
  · exact packet010_ok i o
  rename_i l
  cases l
  · exact packet011_ok i o
  rename_i l
  cases l
  · exact packet012_ok i o
  rename_i l
  cases l
  · exact packet013_ok i o
  rename_i l
  cases l
  · exact packet014_ok i o
  rename_i l
  cases l
  · exact packet015_ok i o
  rename_i l
  omega
def shelf02 (l : Nat) := match l with
  | 0 => packet020
  | 1 => packet021
  | 2 => packet022
  | 3 => packet023
  | 4 => packet024
  | _ => fun _ _ _ => 0
theorem shelf02_ok (l : Nat) (h : l≤4) (i o : Bool) :
    agrees 16 0 2 l i o (shelf02 l i o) := by
  cases l
  · exact packet020_ok i o
  rename_i l
  cases l
  · exact packet021_ok i o
  rename_i l
  cases l
  · exact packet022_ok i o
  rename_i l
  cases l
  · exact packet023_ok i o
  rename_i l
  cases l
  · exact packet024_ok i o
  rename_i l
  omega
def shelf03 (l : Nat) := match l with
  | 0 => packet030
  | 1 => packet031
  | 2 => packet032
  | 3 => packet033
  | _ => fun _ _ _ => 0
theorem shelf03_ok (l : Nat) (h : l≤3) (i o : Bool) :
    agrees 16 0 3 l i o (shelf03 l i o) := by
  cases l
  · exact packet030_ok i o
  rename_i l
  cases l
  · exact packet031_ok i o
  rename_i l
  cases l
  · exact packet032_ok i o
  rename_i l
  cases l
  · exact packet033_ok i o
  rename_i l
  omega
def shelf04 (l : Nat) := match l with
  | 0 => packet040
  | 1 => packet041
  | 2 => packet042
  | _ => fun _ _ _ => 0
theorem shelf04_ok (l : Nat) (h : l≤2) (i o : Bool) :
    agrees 16 0 4 l i o (shelf04 l i o) := by
  cases l
  · exact packet040_ok i o
  rename_i l
  cases l
  · exact packet041_ok i o
  rename_i l
  cases l
  · exact packet042_ok i o
  rename_i l
  omega
def shelf05 (l : Nat) := match l with
  | 0 => packet050
  | 1 => packet051
  | _ => fun _ _ _ => 0
theorem shelf05_ok (l : Nat) (h : l≤1) (i o : Bool) :
    agrees 16 0 5 l i o (shelf05 l i o) := by
  cases l
  · exact packet050_ok i o
  rename_i l
  cases l
  · exact packet051_ok i o
  rename_i l
  omega
def shelf06 (l : Nat) := match l with
  | 0 => packet060
  | _ => fun _ _ _ => 0
theorem shelf06_ok (l : Nat) (h : l≤0) (i o : Bool) :
    agrees 16 0 6 l i o (shelf06 l i o) := by
  cases l
  · exact packet060_ok i o
  rename_i l
  omega
def block0 (e : Nat) := match e with
  | 0 => shelf00
  | 1 => shelf01
  | 2 => shelf02
  | 3 => shelf03
  | 4 => shelf04
  | 5 => shelf05
  | 6 => shelf06
  | _ => fun _ _ _ _ => 0
theorem block0_ok (e l : Nat) (h : e+l≤6) (i o : Bool) :
    agrees 16 0 e l i o (block0 e l i o) := by
  cases e
  · exact shelf00_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf01_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf02_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf03_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf04_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf05_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf06_ok l (by omega) i o
  rename_i e
  omega
#print axioms block0_ok
end Alias29.PairLite
