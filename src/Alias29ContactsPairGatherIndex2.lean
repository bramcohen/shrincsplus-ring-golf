import Alias29ContactsPairGatherPool20
import Alias29ContactsPairGatherPool21
import Alias29ContactsPairGatherPool22
import Alias29ContactsPairGatherPool23
import Alias29ContactsPairGatherPool24
import Alias29ContactsPairGatherPool25
import Alias29ContactsPairGatherPool26
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf20 (l : Nat) := match l with
  | 0 => packet200
  | 1 => packet201
  | 2 => packet202
  | 3 => packet203
  | 4 => packet204
  | 5 => packet205
  | 6 => packet206
  | _ => fun _ _ _ => 0
theorem shelf20_ok (l : Nat) (h : l≤6) (i o : Bool) :
    agrees 32 1 0 l i o (shelf20 l i o) := by
  cases l
  · exact packet200_ok i o
  rename_i l
  cases l
  · exact packet201_ok i o
  rename_i l
  cases l
  · exact packet202_ok i o
  rename_i l
  cases l
  · exact packet203_ok i o
  rename_i l
  cases l
  · exact packet204_ok i o
  rename_i l
  cases l
  · exact packet205_ok i o
  rename_i l
  cases l
  · exact packet206_ok i o
  rename_i l
  omega
def shelf21 (l : Nat) := match l with
  | 0 => packet210
  | 1 => packet211
  | 2 => packet212
  | 3 => packet213
  | 4 => packet214
  | 5 => packet215
  | _ => fun _ _ _ => 0
theorem shelf21_ok (l : Nat) (h : l≤5) (i o : Bool) :
    agrees 32 1 1 l i o (shelf21 l i o) := by
  cases l
  · exact packet210_ok i o
  rename_i l
  cases l
  · exact packet211_ok i o
  rename_i l
  cases l
  · exact packet212_ok i o
  rename_i l
  cases l
  · exact packet213_ok i o
  rename_i l
  cases l
  · exact packet214_ok i o
  rename_i l
  cases l
  · exact packet215_ok i o
  rename_i l
  omega
def shelf22 (l : Nat) := match l with
  | 0 => packet220
  | 1 => packet221
  | 2 => packet222
  | 3 => packet223
  | 4 => packet224
  | _ => fun _ _ _ => 0
theorem shelf22_ok (l : Nat) (h : l≤4) (i o : Bool) :
    agrees 32 1 2 l i o (shelf22 l i o) := by
  cases l
  · exact packet220_ok i o
  rename_i l
  cases l
  · exact packet221_ok i o
  rename_i l
  cases l
  · exact packet222_ok i o
  rename_i l
  cases l
  · exact packet223_ok i o
  rename_i l
  cases l
  · exact packet224_ok i o
  rename_i l
  omega
def shelf23 (l : Nat) := match l with
  | 0 => packet230
  | 1 => packet231
  | 2 => packet232
  | 3 => packet233
  | _ => fun _ _ _ => 0
theorem shelf23_ok (l : Nat) (h : l≤3) (i o : Bool) :
    agrees 32 1 3 l i o (shelf23 l i o) := by
  cases l
  · exact packet230_ok i o
  rename_i l
  cases l
  · exact packet231_ok i o
  rename_i l
  cases l
  · exact packet232_ok i o
  rename_i l
  cases l
  · exact packet233_ok i o
  rename_i l
  omega
def shelf24 (l : Nat) := match l with
  | 0 => packet240
  | 1 => packet241
  | 2 => packet242
  | _ => fun _ _ _ => 0
theorem shelf24_ok (l : Nat) (h : l≤2) (i o : Bool) :
    agrees 32 1 4 l i o (shelf24 l i o) := by
  cases l
  · exact packet240_ok i o
  rename_i l
  cases l
  · exact packet241_ok i o
  rename_i l
  cases l
  · exact packet242_ok i o
  rename_i l
  omega
def shelf25 (l : Nat) := match l with
  | 0 => packet250
  | 1 => packet251
  | _ => fun _ _ _ => 0
theorem shelf25_ok (l : Nat) (h : l≤1) (i o : Bool) :
    agrees 32 1 5 l i o (shelf25 l i o) := by
  cases l
  · exact packet250_ok i o
  rename_i l
  cases l
  · exact packet251_ok i o
  rename_i l
  omega
def shelf26 (l : Nat) := match l with
  | 0 => packet260
  | _ => fun _ _ _ => 0
theorem shelf26_ok (l : Nat) (h : l≤0) (i o : Bool) :
    agrees 32 1 6 l i o (shelf26 l i o) := by
  cases l
  · exact packet260_ok i o
  rename_i l
  omega
def block2 (e : Nat) := match e with
  | 0 => shelf20
  | 1 => shelf21
  | 2 => shelf22
  | 3 => shelf23
  | 4 => shelf24
  | 5 => shelf25
  | 6 => shelf26
  | _ => fun _ _ _ _ => 0
theorem block2_ok (e l : Nat) (h : e+l≤6) (i o : Bool) :
    agrees 32 1 e l i o (block2 e l i o) := by
  cases e
  · exact shelf20_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf21_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf22_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf23_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf24_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf25_ok l (by omega) i o
  rename_i e
  cases e
  · exact shelf26_ok l (by omega) i o
  rename_i e
  omega
#print axioms block2_ok
end Alias29.PairLite
