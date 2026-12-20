import Uniform2754HighSourceOrderedEventOrdForestIndex
import Uniform2754HighSourceOrderedEventOrdRecurEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000

variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off


def parentCC (t : ℕ) : Z := -2 * Forest.eps b (t-1) + ((b (t-1)).toNat : Z)
def winCC (t : ℕ) : Z := -2 * Forest.eps b t

theorem X_eq (t : ℕ) : ((rows h).X t : Z) = 2 * parentCC h t - 2 := by
  have hu : (rows h).child (t-1) ((rows h).root (t-1)) 1 ≤ 2049 :=
    (Nat.mod_lt _ (by decide : 0 < 2049)).le
  rw [Rows.X,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sub hu,← root_val,← child_val,
      ZMod.natCast_zmod_val,Forest.kidsd,parentCC]
  push_cast
  rw [show (2049:Z) = 0 by decide]
  ring

theorem T_eq (t : ℕ) : ((rows h).T t : Z) = winCC h t := by
  have hu : (rows h).root t ≤ 2049 := by rw [← root_val]; exact (ZMod.val_lt _).le
  rw [Rows.T,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sub hu,← root_val,
    ZMod.natCast_zmod_val,winCC]
  push_cast
  rw [show (2049:Z) = 0 by decide]
  ring

private theorem pos_eq (y n : ℕ) (x : Z) :
    ((y:Z)+n - (-2*x)).val = (y+n+2*x.val)%2049 := by
  rw [← ZMod.val_natCast (n:=2049)]
  push_cast
  simp [sub_eq_add_neg]

theorem cap_eq (i : Fin 31) (x : Z) :
    (((rows h).cap (i.val+11) x.val : ℕ) : ℚ) / 1000000 =
      Date.Recur.envelope i h (2*parentCC h (i.val+11)-2) (winCC h (i.val+11)) (-2*x) := by
  have hr : (2*parentCC h (i.val+11)-2+34 - (-2*x)).val =
      ((rows h).X (i.val+11)+34+2*x.val)%2049 := by
    rw [← X_eq]
    simpa using pos_eq ((rows h).X (i.val+11)) 34 x
  have hw : (winCC h (i.val+11)+1031 - (-2*x)).val =
      ((rows h).T (i.val+11)+1031+2*x.val)%2049 := by
    rw [← T_eq]
    simpa using pos_eq ((rows h).T (i.val+11)) 1031 x
  have hh : (rows h).hill = h := by cases h <;> rfl
  have hi : (i.val+11 == 11) = (i.val == 0) := by simp
  simp only [Rows.cap,Date.Recur.envelope,hr,hw,hi,hh,Date.Recur.Input.env,Date.Recur.Input.bg,Bool.not_false,Bool.and_true,Bool.false_eq_true,if_false,if_true]
  split_ifs <;> rfl

#print axioms cap_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
