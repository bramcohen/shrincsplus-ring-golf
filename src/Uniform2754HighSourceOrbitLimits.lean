import Alias29WaveGaps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Contacts Contacts.Wave
set_option maxHeartbeats 25000000
set_option maxRecDepth 25000
def horizon (n : ℕ) := if n ≤ 73 then 34 else 8
structure Support (n z a : ℕ) : Prop where
  valid : Wave.valid n z
  reach : ∀ j : Fin (horizon n),Wave.pass n z a ⟨j.val,by have r := j.isLt; unfold horizon at r; split at r <;> omega⟩
def cap74 : ℕ := 38395035037097671321186174898101538998520572953433104206741959639708361628057181532424000696483656141707846247560646769643165318863016834356882715873504642035618013611024986187211937065085131423332962625726090141184032842
def gaps74 : ℕ := 13909069384268865484247114
theorem forecast74 : Support 74 cap74 gaps74 := ⟨by decide +kernel,by decide +kernel⟩
def cap75 : ℕ := 38764589293512491595744670698890325895588278105243274475177106735513571261096552257686405660890552062039996954426092792074671955816342675920068310942742405236002462031341288884520494637305631327418274432631103196006580299
def gaps75 : ℕ := 14060332721719681606637643
theorem forecast75 : Support 75 cap75 gaps75 := ⟨by decide +kernel,by decide +kernel⟩
def cap76 : ℕ := 39139659286353872514838292553418369561810007416673754531102289315367768836613778074243809064631718613795382251628905669105490686990176389713759018124456309664539504716646352224136598626064676270688038088988632155506081868
def gaps76 : ℕ := 14362637999646031537659980
theorem forecast76 : Support 76 cap76 gaps76 := ⟨by decide +kernel,by decide +kernel⟩
def cap77 : ℕ := 39520245015621814078467040461685669997185760887724544374517507379270954354608858982095756626572627564126190774808797226884482512207441218645432521186252119457717147777141171995365363309610236682358138219461625991153713229
def gaps77 : ℕ := 14513827550120552821844045
theorem forecast77 : Support 77 cap77 gaps77 := ⟨by decide +kernel,by decide +kernel⟩
def cap : ℕ → ℕ
  | 29 => cap29
  | 30 => cap30
  | 31 => cap31
  | 32 => cap32
  | 33 => cap33
  | 34 => cap34
  | 35 => cap35
  | 36 => cap36
  | 37 => cap37
  | 38 => cap38
  | 39 => cap39
  | 40 => cap40
  | 41 => cap41
  | 42 => cap42
  | 43 => cap43
  | 44 => cap44
  | 45 => cap45
  | 46 => cap46
  | 47 => cap47
  | 48 => cap48
  | 49 => cap49
  | 50 => cap50
  | 51 => cap51
  | 52 => cap52
  | 53 => cap53
  | 54 => cap54
  | 55 => cap55
  | 56 => cap56
  | 57 => cap57
  | 58 => cap58
  | 59 => cap59
  | 60 => cap60
  | 61 => cap61
  | 62 => cap62
  | 63 => cap63
  | 64 => cap64
  | 65 => cap65
  | 66 => cap66
  | 67 => cap67
  | 68 => cap68
  | 69 => cap69
  | 70 => cap70
  | 71 => cap71
  | 72 => cap72
  | 73 => cap73
  | 74 => cap74
  | 75 => cap75
  | 76 => cap76
  | 77 => cap77
  | _ => 0
def digits : ℕ → ℕ
  | 29 => gaps29
  | 30 => gaps30
  | 31 => gaps31
  | 32 => gaps32
  | 33 => gaps33
  | 34 => gaps34
  | 35 => gaps35
  | 36 => gaps36
  | 37 => gaps37
  | 38 => gaps38
  | 39 => gaps39
  | 40 => gaps40
  | 41 => gaps41
  | 42 => gaps42
  | 43 => gaps43
  | 44 => gaps44
  | 45 => gaps45
  | 46 => gaps46
  | 47 => gaps47
  | 48 => gaps48
  | 49 => gaps49
  | 50 => gaps50
  | 51 => gaps51
  | 52 => gaps52
  | 53 => gaps53
  | 54 => gaps54
  | 55 => gaps55
  | 56 => gaps56
  | 57 => gaps57
  | 58 => gaps58
  | 59 => gaps59
  | 60 => gaps60
  | 61 => gaps61
  | 62 => gaps62
  | 63 => gaps63
  | 64 => gaps64
  | 65 => gaps65
  | 66 => gaps66
  | 67 => gaps67
  | 68 => gaps68
  | 69 => gaps69
  | 70 => gaps70
  | 71 => gaps71
  | 72 => gaps72
  | 73 => gaps73
  | 74 => gaps74
  | 75 => gaps75
  | 76 => gaps76
  | 77 => gaps77
  | _ => 0
theorem forecast (n : ℕ) (lo : 29 ≤ n) (hi : n ≤ 77) :
    Support n (cap n) (digits n) := by
  interval_cases n
  · exact ⟨forecast29.limits,fun j => forecast29.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast30.limits,fun j => forecast30.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast31.limits,fun j => forecast31.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast32.limits,fun j => forecast32.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast33.limits,fun j => forecast33.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast34.limits,fun j => forecast34.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast35.limits,fun j => forecast35.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast36.limits,fun j => forecast36.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast37.limits,fun j => forecast37.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast38.limits,fun j => forecast38.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast39.limits,fun j => forecast39.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast40.limits,fun j => forecast40.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast41.limits,fun j => forecast41.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast42.limits,fun j => forecast42.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast43.limits,fun j => forecast43.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast44.limits,fun j => forecast44.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast45.limits,fun j => forecast45.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast46.limits,fun j => forecast46.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast47.limits,fun j => forecast47.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast48.limits,fun j => forecast48.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast49.limits,fun j => forecast49.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast50.limits,fun j => forecast50.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast51.limits,fun j => forecast51.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast52.limits,fun j => forecast52.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast53.limits,fun j => forecast53.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast54.limits,fun j => forecast54.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast55.limits,fun j => forecast55.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast56.limits,fun j => forecast56.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast57.limits,fun j => forecast57.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast58.limits,fun j => forecast58.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast59.limits,fun j => forecast59.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast60.limits,fun j => forecast60.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast61.limits,fun j => forecast61.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast62.limits,fun j => forecast62.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast63.limits,fun j => forecast63.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast64.limits,fun j => forecast64.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast65.limits,fun j => forecast65.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast66.limits,fun j => forecast66.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast67.limits,fun j => forecast67.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast68.limits,fun j => forecast68.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast69.limits,fun j => forecast69.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast70.limits,fun j => forecast70.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast71.limits,fun j => forecast71.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast72.limits,fun j => forecast72.reach ⟨j.val,j.isLt⟩⟩
  · exact ⟨forecast73.limits,fun j => forecast73.reach ⟨j.val,j.isLt⟩⟩
  · exact forecast74
  · exact forecast75
  · exact forecast76
  · exact forecast77

def gapLimit (n t : ℕ) := if t = 46 then 0 else Wave.allowance (digits n) (45-t)
#print axioms forecast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
