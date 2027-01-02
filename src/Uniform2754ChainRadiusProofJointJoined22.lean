import Uniform2754ChainRadiusProofJointPacked22Small
import Uniform2754ChainRadiusProofJointPacked22Big
import Uniform2754ChainRadiusProofJointSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open _root_.Uniform2754.Small.Packed
set_option exponentiation.threshold 8192

theorem loneHot (k : ℕ) : lanePrice (hotGroups freq22) 1 0 k = if k=0 then 1 else 0 := by
  have h : jointPack (29-1) (2^128) ((hotGroups freq22).map (setLane 1)) = 1 := by
    decide +kernel
  rw [lanePrice,h,limb,add_zero]
  split
  · subst k; norm_num
  rename_i hk
  have e : 1 < ((2:ℕ)^128)^(29*k) := one_lt_pow₀ (by decide) (by omega)
  rw [Nat.div_eq_of_lt e]
  simp

theorem loneQuiet (k : ℕ) : lanePrice (quietGroups freq22) 1 0 k = if k=0 then 1 else 0 := by
  have h : jointPack (29-1) (2^128) ((quietGroups freq22).map (setLane 1)) = 1 := by
    decide +kernel
  rw [lanePrice,h,limb,add_zero]
  split
  · subst k; norm_num
  rename_i hk
  have e : 1 < ((2:ℕ)^128)^(29*k) := one_lt_pow₀ (by decide) (by omega)
  rw [Nat.div_eq_of_lt e]
  simp

theorem onlyCold (Y : ℕ → ℕ → Channel) (i : ℕ) :
    coldWeights 8 0 (hotGroups freq22) (quietGroups freq22) Y i =
    ∑ p ∈ range 9, ∑ D ∈ range (8-p+1), if 29*D+p=i then Y p 0 true D 0 else 0 := by
  unfold coldWeights coldPiece
  refine sum_congr rfl fun p hp => ?_
  have h : p ≤ 8 := by rw [mem_range] at hp;omega
  have age : admissibleAges 8 0 p = {0} := by
    ext t
    simp [admissibleAges];omega
  rw [age,sum_singleton]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp [loneHot,loneQuiet,ite_mul]
  intro k _ hk
  simp [loneHot,loneQuiet,hk]

theorem entry22 (Y : ℕ → ℕ → Channel) (i : ℕ) :
    coldWeights 8 0 (hotGroups freq22) (quietGroups freq22) Y i =
    if i%29 ≤ 8 ∧ i/29 ≤ 8-i%29 then Y (i%29) 0 true (i/29) 0 else 0 := by
  rw [onlyCold]
  split
  · rename_i ok
    rw [sum_eq_single_of_mem (i%29) (by simp;omega)]
    · rw [sum_eq_single_of_mem (i/29) (mem_range.mpr (by omega)),if_pos (by omega)]
      intro D _ ne; rw [if_neg (by omega)]
    intro p hp ne
    rw [mem_range] at hp
    exact sum_eq_zero fun D _ => if_neg (by omega)
  rename_i no
  refine sum_eq_zero fun p hp => sum_eq_zero fun D hD => ?_
  rw [mem_range] at hp hD
  exact if_neg (by omega)

theorem numeric22 {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq22)
    {l : Mask} (hl : l ∈ Bands.first 0) (M : Table 22 0 l 8 0 8 0)
    (pay : ∀ p ≤ 8, ∀ D ≤ 8-p, directTable (2^500) 22 0 l 8 8 0 p 0 true D 0 * 2^320 ≤
      _root_.RadiusMini.R22.weight (29*D+p) * common (2^500) 22) :
    histTotal 22 16 0 l freq22 8 0 ≤ (_root_.RadiusMini.R22.answer:ℚ) / ((2^320 : ℕ):ℚ) := by
  have eb : mass freq22 (fun _ => 1) = 8 := by
    rw [(sizes freq22).1,(sizes freq22).2.1,(sizes freq22).2.2.1,(sizes freq22).2.2.2]
    decide +kernel
  have ea : mass freq22 (fun c => c.2.2.2) = 0 := by
    have ht : tierSize freq22 1 = 0 := by rw [(sizes freq22).2.1]; decide +kernel
    rw [←ht,tierSize]
    simp [mass,ten,tier]
  have small := eb.le.trans (show 8 ≤ 28 by decide)
  rw [shareTable ok (by decide) 16 l 8 0 8 0 eb ea (by decide) M]
  apply scope22
  intro i _
  refine (mul_le_mul_of_nonneg_right
    (numericUpper (unit:=2^500) (by positivity) (by decide) (by decide) hl 16 8 8 0
      (by decide) (by decide) _ small M i) (Nat.cast_nonneg _)).trans ?_
  rw [entry22]
  split
  · rename_i h
    have hpos : 0 < (common (2^500) 22 : ℚ) := by
      unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
      positivity
    have hh := pay _ h.1 _ h.2
    rw [show 29*(i/29)+i%29=i by omega] at hh
    rw [numericTable,div_mul_eq_mul_div,div_le_iff₀ hpos]
    exact_mod_cast hh
  rw [zero_mul]
  exact Nat.cast_nonneg _

#print axioms numeric22
end Joint
end LatePair
end Duty
end

section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

theorem lowTickets22 :
    ∀ big : Bool, ∀ x h : Fin 2, h.val ≤ x.val →
      initialRows 22 0 14 ({0} : Mask) big x.val 0 h.val = 0 := by
  decide +kernel

theorem emptyGroup22 (lim : ℕ) (v : Mask) {D : ℕ} (hD : D ≤ 1) (j a : ℕ) :
    integerGroup 22 0 8 lim {0} v D j a = 0 := by
  simp only [integerGroup,sparseCell,loopEq]
  refine sum_eq_zero fun B _ => sum_eq_zero fun r _ => sum_eq_zero fun x _ =>
    sum_eq_zero fun h hh => ?_
  rw [mem_range] at hh
  split
  · have z : initialRows 22 0 (22-8) ({0} : Mask) B.high x 0 h = 0 :=
      lowTickets22 B.high ⟨x,by omega⟩ ⟨h,by omega⟩ (show h ≤ x by omega)
    simp [z,raiseTicket]
  rfl

theorem free22 (unit p D : ℕ) (hD : D ≤ 1) :
    directTable unit 22 0 {0} 8 8 0 p 0 true D 0 = 0 := by
  simp [directTable,directRow,dotDigit,emptyGroup22 _ _ hD]

#print axioms free22
end Joint
end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open MenuDP
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

def front22 : ℕ → ℕ → ℕ
  | 2, 0 => 0x5800000000000000000000
  | 2, 1 => 0x70000000000000000000
  | 2, 2 => 0x240000000000000000
  | 3, 0 => 0x6109d89d8ec00000000000000000000000
  | 3, 1 => 0xe7c3b13b1f8000000000000000000000
  | 3, 2 => 0xb6b89d89e200000000000000000000
  | 3, 3 => 0x2f6d89d8a0000000000000000000
  | 4, 0 => 0x1f2a113baeee0000000000000479aaaaab7b0000000000
  | 4, 1 => 0x69d7e5c06b56aaaaaaaaaaaab9a4d55557f000000000
  | 4, 2 => 0x85e881a6b55000000000000012bf00000320000000
  | 4, 3 => 0x4ab55be732555555555555555fb7555557000000
  | 4, 4 => 0xf7b89d8eaaaaaaaaaaaaaaaacceaaaaab0000
  | 5, 0 => 0x261eeca03585eeaab01adaaaae2dd68ba5355400000000000000000000
  | 5, 1 => 0xa7de71afc99c833b2b91e0000f254974670970000000000000000000
  | 5, 2 => 0x126b5be44673ef497bbebd5556f67ee8bb414c00000000000000000
  | 5, 3 => 0x101a41813c7c51770ecc0000016660ba2f7850000000000000000
  | 5, 4 => 0x7001f0867a9af2b90caaaaaab4451745d7d000000000000000
  | 5, 5 => 0x13540525bbb302fbd555555556fa2e8ba400000000000000
  | 6, 0 => 0xe1247f2c2358ebe5cd9bf06e86f91c224c970374693bf400079db5000000000000000
  | 6, 1 => 0x4c5ba1e8d0a5308b7ddc837cc7c7613f7f84e3973d6c9c000286f2c0000000000000
  | 6, 2 => 0xac8590faaaeea2ff919a10734beb82491a9275a846e9910005947f000000000000
  | 6, 3 => 0xcfb37dc4d6f14c727988f539308f8d87a6a2ee8871d1cce394c8040000000000
  | 6, 4 => 0x8c6f536e729c05b4acbfaad0cdff256d763862e8c106955559a98000000000
  | 6, 5 => 0x327c281fe6d3f9ac39dfe1bdde7291fa67d5a87c216eaaaaac3000000000
  | 6, 6 => 0x784178f76b0ea342d8fb521a070647d9ba9c22a68d1c71c7200000000
  | 7, 0 => 0x1a7ecd526d47899ae5e0d27d49dd3fb3925384995d7ea1d3ebca826e542e9372400000000000000000
  | 7, 1 => 0xa8d7e55d079cb6f7833ff13e5b6b780d63abe37ccaf18f3739affecb5a055c8e0000000000000000
  | 7, 2 => 0x1cc057788f6b1e17091b1b29fd792cd4e93cd2575a3bfc257ff72555f9ab8f6d000000000000000
  | 7, 3 => 0x2b686d0dd753235e527da5fb135336e348b4d289e5434015ba114e7f401a9b980000000000000
  | 7, 4 => 0x2736c9d6bce7f23de704ba3e8b70e7037649fa71aaa9c7415bf0a1bc0017a6c000000000000
  | 7, 5 => 0x153132b1451776915bfcd757d9c71075e55d26c4b08a86ec937404c0ccd96a00000000000
  | 7, 6 => 0x657817a5a108c2a75c4b5c2c5c8a84fdd3dfa081e910d94140f85133336f0000000000
  | 7, 7 => 0xcf7183faa5a1671783ba72ef9794db305633deedd1620b1516eac68068800000000
  | 8, 0 => 0x4a6e930dda8ea3164bb434e1a8ca65eede273de77a9f5e8ba853d434458357db00000000000000000000000000000
  | 8, 1 => 0x225e5d91b36923e765d6ff6b558f2c6cecc3d3537624364b222fd6def471799d7800000000000000000000000000
  | 8, 2 => 0x6f006dc830c3132a7f49c22c47489c2d92c493e47a085451c56a8ad33e5fa7e4e0000000000000000000000000
  | 8, 3 => 0xccbd6b3b3d5b60352aec76249d88f9f8e90bd367aba71319a1c08f18004f75a8800000000000000000000000
  | 8, 4 => 0xebed1ed352cd6bc7a9295e975e219817924121e3ed43a913c743843ebf5e54680000000000000000000000
  | 8, 5 => 0xadf101544721ba67588c79df5194c20667592bde3d3668f335aade924183744000000000000000000000
  | 8, 6 => 0x501fb9c2e1c66eba701144969279f23f0db605f5b8ee2d266db1d6dbe7b14800000000000000000000
  | 8, 7 => 0x151313b8c980936fd8c54b10d37d1ab5b8c393d14a55e7478d6be80f9f3a00000000000000000000
  | 8, 8 => 0x26bae1613732d15d40f6764b69138695ef4c0c0327e17c7e19a948fafe8000000000000000000
  | _, _ => 0

theorem match22 :
    ∀ big : Bool, ∀ x h : Fin 4, h.val ≤ x.val →
      initialRows 22 0 14 ({0} : Mask) big x.val 0 h.val = front22 x.val h.val := by
  decide +kernel

#print axioms match22
end Joint
end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open MenuDP
open MenuDP.BatchMenu.Scalar.Direct
open Bands.Cohorts.ChainRim.Adjusted.Tight
open _root_.Uniform2754.Small.Packed
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 120000

theorem frontRead22 (big : Bool) (count x h : ℕ) (hx : x ≤ 8) (hh : h ≤ x) :
    initialRows 22 0 count ({0} : Mask) big x 0 h = front22 x h := by
  have ints : ∀ x h : Fin 9, h.val ≤ x.val →
      limb (BatchMenu.radix x.val) (WarmMini.Pilot22.expected x.val) h.val =
        front22 x.val h.val := by decide +kernel
  refine Eq.trans ?_ (ints ⟨x,by omega⟩ ⟨h,by omega⟩ hh)
  cases big
  · exact Pilot22Small.allRows _ _ _ hx hh
  exact Pilot22Big.allRows _ _ _ hx hh

def fastGroup22 (lim : ℕ) (v : Mask) (D j a : ℕ) :=
  ∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range 23,
    sparseCell 22 D j a r B front22
      (fun e i => finalRows 22 (lateClass v lim) v B.high e a i)

theorem groupRead22 (lim : ℕ) (v : Mask) (D j a : ℕ) (hD : D ≤ 8) :
    integerGroup 22 0 8 lim {0} v D j a = fastGroup22 lim v D j a := by
  simp only [integerGroup,fastGroup22,sparseCell,loopEq]
  refine sum_congr rfl fun B _ => sum_congr rfl fun r _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  split
  · rw [frontRead22 _ _ _ _ (by omega) (by omega)]
  rfl

theorem reduced22 {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq22)
    (hl : ({0} : Mask) ∈ Bands.first 0)
    (pay : ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p →
      directTable (2^500) 22 0 {0} 8 8 0 p 0 true D 0 * 2^320 ≤
        _root_.RadiusMini.R22.weight (29*D+p) * common (2^500) 22) :
    histTotal 22 16 0 {0} freq22 8 0 ≤ (_root_.RadiusMini.R22.answer:ℚ) / ((2^320 : ℕ):ℚ) := by
  apply numeric22 ok hl (tableDefault 22 0 {0} 8 0 8 0)
  intro p hp D hD
  by_cases h : D ≤ 1
  · rw [free22 _ _ _ h,zero_mul];exact Nat.zero_le _
  exact pay p (by omega) D (by omega) hD

#print axioms frontRead22
#print axioms reduced22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
