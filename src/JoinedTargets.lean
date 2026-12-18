import JoinCost
namespace Short2755.Primary.Grid.Join
open Windows Coverage Credit
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
def targetUnits (w : Row) : ℕ := match w.cap with
  | 1024 => 11373833 + 10117977 + 281212 + 1477920 + 469122 + 189478 + 289352 + 689362 + 423079 + 641420
  | 611382492 => 11374035 + 10124197 + 282129 + 1478434 + 469506 + 189750 + 290133 + 690231 + 423653 + 641917
  | 2056437386 => 11374519 + 10138908 + 284305 + 1479650 + 470414 + 190394 + 291985 + 692287 + 425011 + 643094
  | 5333738689 => 11375659 + 10172312 + 289289 + 1482412 + 472476 + 191860 + 296215 + 696963 + 428102 + 645765
  | 12148001999 => 11378217 + 10241945 + 299859 + 1488178 + 476780 + 194929 + 305145 + 706743 + 434569 + 651327
  | 23265933138 => 11382928 + 10356055 + 317720 + 1497648 + 483843 + 199999 + 320111 + 722867 + 445240 + 660426
  | 39128479546 => 11390781 + 10519855 + 344546 + 1511288 + 494001 + 207362 + 342314 + 746215 + 460717 + 673457
  | 55336026449 => 11400144 + 10688312 + 373619 + 1525372 + 504464 + 215038 + 366039 + 770474 + 476824 + 686819
  | 71761947897 => 11410976 + 10860027 + 404831 + 1539786 + 515140 + 222968 + 391156 + 795454 + 493438 + 700397
  | _ => 0
def fallbackUnits (w : Row) : ℕ := match w.cap with
  | 1024 => 142842
  | 611382492 => 143228
  | 2056437386 => 144141
  | 5333738689 => 146228
  | 12148001999 => 150636
  | 23265933138 => 158021
  | 39128479546 => 168978
  | 55336026449 => 180686
  | 71761947897 => 193080
  | _ => 0
def planned : ℕ := 2310000
def margin (w : Row) := Flex.available w - ((targetUnits w + planned : ℕ) : ℚ)/10^9

theorem targets (w : Row) (hw : w ∈ tightTable) :
    0 ≤ (part true w).m ∧ 205830/10^9 ≤ margin w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

-- Unused allowance in either estimate may pay for the other.
def funded {w : Row} {r : Raw} (s : Witness w r) :=
  let m := (part true w).m
  let charge := (s.es.map Entry.charge).sum
  (charge - (targetUnits w : ℚ)/10^9*m) +
    (s.extra - (planned : ℚ)/10^9*m) ≤ margin w * m

theorem checkedWindow {w : Row} {r : Raw} (s : Witness w r) (h : funded s) :
    Flex.Bounds w r := by
  apply connect s
  unfold funded margin at h
  simp only [Nat.cast_add] at h
  unfold Flex.active
  linarith only [h]

theorem closeJoined (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw)
    (inputs : ∀ w ∈ tightTable, ∃ s : Witness w (raw w), funded s)
    (rates : ∀ w (_hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Flex.Ready w (raw w) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * (Flex.tighter/2^127) := by
  apply Flex.closeTighter q low high p raw _ rates
  intro w hw
  obtain ⟨s,h⟩ := inputs w hw
  exact checkedWindow s h
#print axioms targets
#print axioms closeJoined
end Short2755.Primary.Grid.Join

namespace Short2755.Primary.Grid.Join
open Windows Coverage Credit
set_option maxHeartbeats 30000000
theorem noWrapEstimate (w : Row) (hw : w ∈ tightTable) :
    ((fallbackUnits w : ℚ) + 62990)/10^9 ≤ margin w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms noWrapEstimate
end Short2755.Primary.Grid.Join
