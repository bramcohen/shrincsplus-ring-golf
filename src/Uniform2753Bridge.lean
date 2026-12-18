import Uniform2754Offer
import Alias29Miss
namespace Uniform2753.Bridge
open Alt131 Alias29.SearchCost
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000
def newNX : ℕ → ℕ | 0 => 3277700015397539168787054512441760 | 1 => 3133848225165727269093951078903182 | 2 => 3125430406857011707020086152918290 | _ => 3148529139868753445447607718517575
def newNS : ℕ → ℕ | 0 => 3277622706240811086687925888731159 | 1 => 3133767108444647209476361534146873 | 2 => 3125354490480436377892997946621546 | _ => 3148449763139801128391180769370194
def newCT : ℕ → ℕ | 0 => 53125 | 1 => 55563 | 2 => 55713 | _ => 55304
def newQ : ℕ → ℕ | 0 => 236 | 1 => 259 | 2 => 243 | _ => 253
def newSR : ℕ → ℕ | 0 => 11867019031 | 1 => 11969605154 | 2 => 11975954386 | _ => 11958620963
def newV : ℕ → ℕ | 0 => 436 | 1 => 396 | 2 => 434 | _ => 397
def offers : ℕ → ℕ | 0 => 722181 | 1 => 898520 | 2 => 1090041 | _ => 1328199

def loss : ℕ → ℚ
  | 0 => 39/2^36 + 1/2^80
  | i+1 => 1/2^(ER i) + 1/2^86
def chance (i : ℕ) : ℚ := ((KH * newNS i : ℕ) : ℚ) / 2^144
def skip (i : ℕ) : ℕ := S - (KH * newNS i * S / 2^144)
def tape (i : ℕ) : ℚ := (pwU (skip i) 22 (offers i) : ℚ) / S
def reject (i : ℕ) : ℚ := ((newNX i - newNS i : ℕ) : ℚ) / newNX i
def rate (i : ℕ) : ℚ := 1/2^(B i) + (newQ i / 10^7)^14

theorem gates : ∀ i < 4,
    0 < newNS i ∧ newNS i ≤ newNX i ∧
    KH * newNX i * newCT i < 2^144 ∧
    0 < 1-ZR*(1-chance i) ∧
    ZR*chance i ≤ (newSR i / 10^10)*(1-ZR*(1-chance i)) := by decide +kernel

theorem checks : ∀ i < 4,
    chance i ≤ 1 ∧ (1-chance i)*S ≤ skip i ∧ offers i < 2^22 ∧
    loss i + tape i + (reject i)^14 ≤ rate i ∧
    rate i ≤ pL i ∧ pL i * ((2^B i-1 : ℕ) : ℚ) ≤ 1 := by decide +kernel

theorem tape_bound {i : ℕ} (hi : i < 4) :
    (1-(chance i:ℝ))^(offers i) ≤ (tape i : ℝ) := by
  obtain ⟨h1,hb,ht,_⟩ := checks i hi
  have h := (Rat.cast_le (K:=ℝ)).mpr hb
  push_cast at h
  unfold tape
  push_cast
  rw [le_div_iff₀ S_pos]
  exact pwU_ge (sub_nonneg.mpr (by exact_mod_cast h1)) h 22 _ ht

theorem stage {i : ℕ} (hi : i < 4) :
    (loss i:ℝ) + (1-(chance i:ℝ))^(offers i) + (reject i:ℝ)^14 ≤ (pL i:ℝ) := by
  obtain ⟨_,_,_,h,h',_⟩ := checks i hi
  have e := (Rat.cast_le (K:=ℝ)).mpr (h.trans h')
  push_cast at e
  exact (add_le_add_left (add_le_add_right (tape_bound hi) _) _).trans e

#print axioms gates
#print axioms stage
end
end Uniform2753.Bridge
