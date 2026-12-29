import RetainCommonWidth2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal

def upperPair (q : ℕ) (i : Fin 3) : ℕ × ℕ :=
  match q with
  | 6 => if i.val = 0 then (14237231512141344439, 1678) else if i.val = 1 then (15252206965000572647, 1701) else (12580924730040840475, 1724)
  | 7 => if i.val = 0 then (13547321229927283147, 1885) else if i.val = 1 then (16219467332188382293, 1912) else (14030301367571765915, 1939)
  | 8 => if i.val = 0 then (10380519015209755869, 2092) else if i.val = 1 then (13945119565957683821, 2123) else (12695390689595578050, 2154)
  | 9 => if i.val = 0 then (13688382471251869189, 2298) else if i.val = 1 then (10346587706808885079, 2334) else (9937321490088630878, 2369)
  | 10 => if i.val = 0 then (15894423293510446772, 2504) else if i.val = 1 then (13549948639367289618, 2544) else (13754863199533929578, 2583)
  | 11 => if i.val = 0 then (17126881709604072835, 2710) else if i.val = 1 then (16494979980313466967, 2754) else (17721169462871889001, 2797)
  | 12 => if i.val = 0 then (17738016588134613424, 2916) else if i.val = 1 then (9661100848310829688, 2965) else (10993954681189163086, 3012)
  | 13 => if i.val = 0 then (17099102357599968271, 3122) else if i.val = 1 then (10549011104308139275, 3175) else (12730357096137080818, 3226)
  | 14 => if i.val = 0 then (16190927631808979290, 3328) else if i.val = 1 then (11327894428066910282, 3385) else (14510737073257708950, 3440)
  | 15 => if i.val = 0 then (14164060096091360748, 3534) else if i.val = 1 then (11247805430075548026, 3595) else (15303460486649437635, 3654)
  | 16 => if i.val = 0 then (11850575619964227018, 3740) else if i.val = 1 then (10687335686983325521, 3805) else (15450552280405359603, 3868)
  | 17 => if i.val = 0 then (9666666697021198067, 3946) else if i.val = 1 then (9906761928962006669, 4015) else (15225138899066182656, 4082)
  | 18 => if i.val = 0 then (16199070234480745554, 4151) else if i.val = 1 then (9440530258936137281, 4225) else (15433334392704617726, 4296)
  | 19 => if i.val = 0 then (13396551841650728025, 4357) else if i.val = 1 then (17760845156862981706, 4434) else (15443495684445494249, 4510)
  | 20 => if i.val = 0 then (11301143829304640131, 4563) else if i.val = 1 then (17054916544899025172, 4644) else (15784887052354938960, 4724)
  | 21 => if i.val = 0 then (9733260120195350634, 4769) else if i.val = 1 then (16715746629560961748, 4854) else (16462944158837132212, 4938)
  | 22 => if i.val = 0 then (16255879837915652404, 4974) else if i.val = 1 then (15913072285667694585, 5064) else (16702819204983029892, 5152)
  | 23 => if i.val = 0 then (12733665414156146707, 5180) else if i.val = 1 then (14202809052071291461, 5274) else (15882022493602442778, 5366)
  | 24 => if i.val = 0 then (11041463074166391510, 5386) else if i.val = 1 then (14031927516892918907, 5484) else (16718592888963297950, 5580)
  | 25 => if i.val = 0 then (9744451580822257926, 5592) else if i.val = 1 then (14125166553598173646, 5694) else (17962978145627394816, 5794)
  | 26 => if i.val = 0 then (14476180707499302871, 5797) else if i.val = 1 then (11978870661368542149, 5904) else (16312100073210501555, 6008)
  | 27 => if i.val = 0 then (16532774990352888991, 6003) else if i.val = 1 then (15591923172593528432, 6114) else (11367258098615583331, 6223)
  | 28 => if i.val = 0 then (12776303249183470127, 6209) else if i.val = 1 then (13769153652358074720, 6324) else (10806893942140833451, 6437)
  | _ => (0, 0)

def upper (t : Fin 28) (i : Fin 3) :=
  let p := upperPair (t.val+1) i
  p.1 <<< p.2

def fits (t : Fin 28) :=
  upper t 0 ≤ exactTarget t 0 ∧ upper t 1 ≤ exactTarget t 1 ∧ upper t 2 ≤ exactTarget t 2

theorem fits6 : fits 5 := by unfold fits; decide +kernel
theorem fits7 : fits 6 := by unfold fits; decide +kernel
theorem fits8 : fits 7 := by unfold fits; decide +kernel
theorem fits9 : fits 8 := by unfold fits; decide +kernel
theorem fits10 : fits 9 := by unfold fits; decide +kernel
theorem fits11 : fits 10 := by unfold fits; decide +kernel
theorem fits12 : fits 11 := by unfold fits; decide +kernel
theorem fits13 : fits 12 := by unfold fits; decide +kernel
theorem fits14 : fits 13 := by unfold fits; decide +kernel
theorem fits15 : fits 14 := by unfold fits; decide +kernel
theorem fits16 : fits 15 := by unfold fits; decide +kernel
theorem fits17 : fits 16 := by unfold fits; decide +kernel
theorem fits18 : fits 17 := by unfold fits; decide +kernel
theorem fits19 : fits 18 := by unfold fits; decide +kernel
theorem fits20 : fits 19 := by unfold fits; decide +kernel
theorem fits21 : fits 20 := by unfold fits; decide +kernel
theorem fits22 : fits 21 := by unfold fits; decide +kernel
theorem fits23 : fits 22 := by unfold fits; decide +kernel
theorem fits24 : fits 23 := by unfold fits; decide +kernel
theorem fits25 : fits 24 := by unfold fits; decide +kernel
theorem fits26 : fits 25 := by unfold fits; decide +kernel
theorem fits27 : fits 26 := by unfold fits; decide +kernel
theorem fits28 : fits 27 := by unfold fits; decide +kernel

theorem upper_le (t : Fin 28) (ht : 6 ≤ t.val+1) (i : Fin 3) :
    upper t i ≤ exactTarget t i := by
  have h : fits t := by
    obtain ⟨v,hv⟩ := t
    change 6 ≤ v+1 at ht
    have lo : 5 ≤ v := by omega
    interval_cases v
    · exact fits6
    · exact fits7
    · exact fits8
    · exact fits9
    · exact fits10
    · exact fits11
    · exact fits12
    · exact fits13
    · exact fits14
    · exact fits15
    · exact fits16
    · exact fits17
    · exact fits18
    · exact fits19
    · exact fits20
    · exact fits21
    · exact fits22
    · exact fits23
    · exact fits24
    · exact fits25
    · exact fits26
    · exact fits27
    · exact fits28

  rcases h with ⟨a,b,c⟩
  fin_cases i
  · exact a
  · exact b
  · exact c

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
