import Uniform2754OutsideTripleMajor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
open Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 17000

/-- At height eleven, offset each width-37 window by 16 from the
left endpoint of a generation-five marker. The direction is important for
generation-six markers centered on boundaries between two windows. -/
def early : Grid 5 11 37 31 where
  start b := 64*b.val+48
  range b := by change 0 ≤ _ ∧ _ ≤ 2048; omega
  disjoint i x u v b c r s := by
    apply Fin.ext
    interval_cases i <;> norm_num [touches,size] at r s <;> omega
  boundary i x u v _ e b r := by
    interval_cases i <;> norm_num [touches,size] at r e <;> omega

private def point (d : ℤ) (n : ℕ) : ℤ :=
  if n=0 then 0 else if d*n=1024 then 992 else d*n-16


def grid16 : Grid 4 10 32 17 where
  start b := point 64 b.val
  range b := by
    change 0 ≤ point 64 b.val ∧ point 64 b.val + 32 ≤ 1024
    unfold point
    split_ifs <;> omega
  disjoint i x u v b c r s := by
    apply Fin.ext
    interval_cases i <;> norm_num [touches,size,point] at r s <;>
      split_ifs at r s <;> omega
  boundary _ _ _ _ e := by omega

def grid8 : Grid 3 10 32 9 where
  start b := point 128 b.val
  range b := by
    change 0 ≤ point 128 b.val ∧ point 128 b.val + 32 ≤ 1024
    unfold point
    split_ifs <;> omega
  disjoint i x u v b c r s := by
    apply Fin.ext
    interval_cases i <;> norm_num [touches,size,point] at r s <;>
      split_ifs at r s <;> omega
  boundary _ _ _ _ e := by omega

def grid4 : Grid 2 10 32 5 where
  start b := point 256 b.val
  range b := by
    change 0 ≤ point 256 b.val ∧ point 256 b.val + 32 ≤ 1024
    unfold point
    split_ifs <;> omega
  disjoint i x u v b c r s := by
    apply Fin.ext
    interval_cases i <;> norm_num [touches,size,point] at r s <;>
      split_ifs at r s <;> omega
  boundary _ _ _ _ e := by omega

#print axioms early
#print axioms grid16
#print axioms grid8
#print axioms grid4
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
