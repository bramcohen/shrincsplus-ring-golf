import Uniform2754ChainRadiusProofJointShiftLightSixCollect
import Uniform2754ChainRadiusProofJointShiftLightSixCeilings
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.SixPool



namespace SmallLane
set_option Elab.async false
set_option maxHeartbeats 32000000


def budget : ℕ → ℕ → ℕ → Bool → ℕ
  | 0,0,0,false => 1023732656529 <<< 254
  | 0,0,1,false => 703318685869 <<< 279
  | 0,0,2,false => 728747391296 <<< 302
  | 0,0,2,true => 663949788229 <<< 302
  | 0,0,3,false => 715798294771 <<< 325
  | 0,0,3,true => 715741516749 <<< 323
  | 0,0,4,false => 793484402739 <<< 342
  | 0,0,4,true => 899529222650 <<< 341
  | 0,1,0,false => 799068731674 <<< 280
  | 0,1,1,false => 822948603397 <<< 300
  | 0,1,2,false => 568163131819 <<< 324
  | 0,1,2,true => 596155863719 <<< 320
  | 0,1,3,false => 560528616495 <<< 341
  | 0,1,3,true => 599444776241 <<< 339
  | 0,2,0,false => 1000530780066 <<< 301
  | 0,2,0,true => 669259390509 <<< 300
  | 0,2,1,false => 1015662190726 <<< 322
  | 0,2,1,true => 635766670981 <<< 320
  | 0,2,2,false => 700591206011 <<< 340
  | 0,2,2,true => 1070252533853 <<< 338
  | 0,3,0,false => 891899467519 <<< 321
  | 0,3,0,true => 566436611881 <<< 320
  | 0,3,1,false => 633200005375 <<< 339
  | 0,3,1,true => 1025212871053 <<< 337
  | 0,4,0,false => 831871213123 <<< 338
  | 0,4,0,true => 1085075368031 <<< 337
  | 1,0,0,false => 695654955747 <<< 281
  | 1,0,1,false => 625924421907 <<< 301
  | 1,0,2,false => 730248351975 <<< 321
  | 1,0,2,true => 794852272204 <<< 317
  | 1,0,3,false => 682054322433 <<< 338
  | 1,0,3,true => 793573925331 <<< 336
  | 1,1,0,false => 643036963302 <<< 300
  | 1,1,1,false => 1036182007416 <<< 319
  | 1,1,2,false => 1076994750429 <<< 336
  | 1,1,2,true => 813250041116 <<< 333
  | 1,2,0,false => 815426367481 <<< 318
  | 1,2,0,true => 1006909570104 <<< 315
  | 1,2,1,false => 1036759884779 <<< 335
  | 1,2,1,true => 901824035952 <<< 333
  | 1,3,0,false => 1063721476638 <<< 334
  | 1,3,0,true => 931095834505 <<< 333
  | 2,0,0,false => 1028310864541 <<< 297
  | 2,0,1,false => 639374281231 <<< 317
  | 2,0,2,false => 649974316466 <<< 334
  | 2,0,2,true => 1081806376455 <<< 330
  | 2,1,0,false => 819494193946 <<< 315
  | 2,1,1,false => 939253286864 <<< 332
  | 2,2,0,false => 882677188365 <<< 331
  | 2,2,0,true => 822586718383 <<< 329
  | 3,0,0,false => 1013051937655 <<< 312
  | 3,0,1,false => 580619983040 <<< 330
  | 3,1,0,false => 811706222533 <<< 328
  | 4,0,0,false => 1023746357922 <<< 325

  | _,_,_,_ => 0

def within (e l : ℕ) := ∀ k : Fin (5-e-l), ∀ off, tally ceiling6 k.val e l 2 off ≤ budget k.val e l off

theorem zero : ∀ r c s, ceiling6 r 0 c s = 0 := by
  intro r c s
  unfold ceiling6
  split <;> first | rfl | omega
#print axioms zero
end SmallLane
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
