import Alias29ContactsPairGatherPool10
import Alias29ContactsPairGatherPool11
import Alias29ContactsPairGatherPool12
import Alias29ContactsPairGatherPool13
import Alias29ContactsPairGatherPool14
import Alias29ContactsPairGatherPool15
import Alias29ContactsPairGatherPool16
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf10 (l : Nat) := match l with
  | 0 => packet100
  | 1 => packet101
  | 2 => packet102
  | 3 => packet103
  | 4 => packet104
  | 5 => packet105
  | 6 => packet106
  | _ => fun _ _ _ => 0
theorem shelf10_ok (l : Nat) (h : l≤6) (i o : Bool) :
    agrees 16 1 0 l i o (shelf10 l i o) := by
  cases l
  · exact packet100_ok i o
  rename_i l
  cases l
  · exact packet101_ok i o
  rename_i l
  cases l
  · exact packet102_ok i o
  rename_i l
  cases l
  · exact packet103_ok i o
  rename_i l
  cases l
  · exact packet104_ok i o
  rename_i l
  cases l
  · exact packet105_ok i o
  rename_i l
  cases l
  · exact packet106_ok i o
  rename_i l
  omega
def shelf11 (l : Nat) := match l with
  | 0 => packet110
  | 1 => packet111
  | 2 => packet112
  | 3 => packet113
  | 4 => packet114
  | 5 => packet115
  | _ => fun _ _ _ => 0
theorem shelf11_ok (l : Nat) (h : l≤5) (i o : Bool) :
    agrees 16 1 1 l i o (shelf11 l i o) := by
  cases l
  · exact packet110_ok i o
  rename_i l
  cases l
  · exact packet111_ok i o
  rename_i l
  cases l
  · exact packet112_ok i o
  rename_i l
  cases l
  · exact packet113_ok i o
  rename_i l
  cases l
  · exact packet114_ok i o
  rename_i l
  cases l
  · exact packet115_ok i o
  rename_i l
  omega
def shelf12 (l : Nat) := match l with
  | 0 => packet120
  | 1 => packet121
  | 2 => packet122
  | 3 => packet123
  | 4 => packet124
  | _ => fun _ _ _ => 0
theorem shelf12_ok (l : Nat) (h : l≤4) (i o : Bool) :
    agrees 16 1 2 l i o (shelf12 l i o) := by
  cases l
  · exact packet120_ok i o
  rename_i l
  cases l
  · exact packet121_ok i o
  rename_i l
  cases l
  · exact packet122_ok i o
  rename_i l
  cases l
  · exact packet123_ok i o
  rename_i l
  cases l
  · exact packet124_ok i o
  rename_i l
  omega
def shelf13 (l : Nat) := match l with
  | 0 => packet130
  | 1 => packet131
  | 2 => packet132
  | 3 => packet133
  | _ => fun _ _ _ => 0
theorem shelf13_ok (l : Nat) (h : l≤3) (i o : Bool) :
    agrees 16 1 3 l i o (shelf13 l i o) := by
  cases l
  · exact packet130_ok i o
  rename_i l
  cases l
  · exact packet131_ok i o
  rename_i l
  cases l
  · exact packet132_ok i o
  rename_i l
  cases l
  · exact packet133_ok i o
  rename_i l
  omega
def shelf14 (l : Nat) := match l with
  | 0 => packet140
  | 1 => packet141
  | 2 => packet142
  | _ => fun _ _ _ => 0
theorem shelf14_ok (l : Nat) (h : l≤2) (i o : Bool) :
    agrees 16 1 4 l i o (shelf14 l i o) := by
  cases l
  · exact packet140_ok i o
  rename_i l
  cases l
  · exact packet141_ok i o
  rename_i l
  cases l
  · exact packet142_ok i o
  rename_i l
  omega
def shelf15 (l : Nat) := match l with
  | 0 => packet150
  | 1 => packet151
  | _ => fun _ _ _ => 0
theorem shelf15_ok (l : Nat) (h : l≤1) (i o : Bool) :
    agrees 16 1 5 l i o (shelf15 l i o) := by
  cases l
  · exact packet150_ok i o
  rename_i l
  cases l
  · exact packet151_ok i o
  rename_i l
  omega
def shelf16 (l : Nat) := match l with
  | 0 => packet160
  | _ => fun _ _ _ => 0
theorem shelf16_ok (l : Nat) (h : l≤0) (i o : Bool) :
    agrees 16 1 6 l i o (shelf16 l i o) := by
  cases l
  · exact packet160_ok i o
  rename_i l
  omega
def block1 (e : Nat) := match e with
  | 0 => shelf10
  | 1 => shelf11
  | 2 => shelf12
  | 3 => shelf13
  | 4 => shelf14
  | 5 => shelf15
  | 6 => shelf16
  | _ => fun _ _ _ _ => 0
theorem block1_ok (e l : Nat) (h : e+l≤6) (i o : Bool) :
    agrees 16 1 e l i o (block1 e l i o) := by
  cases e
  · exact shelf10_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf11_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf12_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf13_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf14_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf15_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf16_ok l (by omega) i o
  rename_i e
  omega
#print axioms block1_ok
end Alias29.PairLite
