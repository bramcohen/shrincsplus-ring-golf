import WindowBridge
namespace Short2755.Credit
open Assessment Coverage Windows
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000
structure Prices where
  m : ℚ
  h : ℚ
  v : ℚ
  l : ℚ
def scaled (a b c d : ℚ) : Prices := ⟨a/10^12,b/10^12,c/10^12,d/10^12⟩
def part (active : Bool) (w : Row) : Prices :=
  match active,w.cap with
  | true,1024 => scaled 566907187266 11849284933 31875166998 8765619599
  | true,611382492 => scaled 569230331985 11904951823 32045217818 8804825130
  | true,2056437386 => scaled 574754572562 12037464177 32450439924 8898117030
  | true,5333738689 => scaled 587458117071 12342936425 33386820957 9112992029
  | true,12148001999 => scaled 614663962544 13000560769 35413034238 9574730660
  | true,23265933138 => scaled 661431892552 14141533252 38960443545 10373259480
  | true,39128479546 => scaled 733560676244 15925619811 44582452592 11615911469
  | true,55336026449 => scaled 814298283871 17955027756 51078310957 13021589177
  | true,71761947897 => scaled 903970429402 20245649277 58525660795 14599427663
  | false,1024 => scaled 29857828736 328119312 1065409750 281037587
  | false,611382492 => scaled 29911545099 329347735 1072415634 281835282
  | false,2056437386 => scaled 30039298716 332282465 1089176180 283738729
  | false,5333738689 => scaled 30333238254 339104416 1128259154 288151467
  | false,12148001999 => scaled 30963930057 354061203 1214494285 297771851
  | false,23265933138 => scaled 32054358952 380896232 1370817813 314869484
  | false,39128479546 => scaled 33759918084 425128511 1631938677 342685644
  | false,55336026449 => scaled 35715738516 478817067 1952988254 375988548
  | false,71761947897 => scaled 37959081159 543693204 2345021150 415742874
  | _,_ => scaled 0 0 0 0
def factor (stress : Bool) : ℚ := if stress then 45/100 else 1/2
def within (stress : Bool) (w : Row) : Prop :=
  let a := part true w
  let b := part false w
  let t := ceiling stress w
  let s := factor stress
  b.m + s*a.m ≤ t.m ∧ b.h + s*a.h ≤ t.h ∧
  b.v + s^2*a.v ≤ t.v ∧ b.l + s^2*a.l ≤ t.l
theorem fits (stress : Bool) (w : Row) (hw : w ∈ schedule stress) : within stress w := by
  cases stress <;>
    simp [schedule,Relaxed.relaxedTable,tightTable] at hw <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold within <;> decide +kernel
#print axioms fits
end Short2755.Credit
