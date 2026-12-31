import Uniform2754ChainRepairGapValues
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired
variable {j b c : ℕ} {A : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {g : Fin n → Status} {d : Fin n → ℤ} {z : Fin n}
set_option autoImplicit false

def remaining (a j : ℕ) := 4*a+14-j
def ceilingAt (l : ℕ) := if l = 0 then 1 else if l = 1 then 2 else if l = 2 then 4 else 8
def clippedPrice (l p : ℕ) := min (ceilingAt l) p
theorem remaining_next (a j : ℕ) : remaining a (j+1) = remaining a j - 1 := by
  unfold remaining
  omega

theorem price_next (l p : ℕ) :
    clippedPrice (l-1) (clippedPrice l p) = clippedPrice (l-1) p := by
  have h : ceilingAt (l-1) ≤ ceilingAt l := by
    unfold ceilingAt
    repeat' split
    all_goals omega
  unfold clippedPrice
  rw [← Nat.min_assoc, Nat.min_eq_left h]

theorem released_fee (a i b c : ℕ) (d : ℤ) (hi : i < 4) (hc : c < 4) (hd : d ≠ 0) :
    GapReceipt.tagFee (4*b+c+1) (4*a+i+1) d =
      clippedPrice (remaining a (4*b+c)) (2 * priorFee d) := by
  have bf : baseFee (4*b+c+1) (4*a+i+1) =
      if remaining a (4*b+c) = 0 then 1 else 2 := by
    unfold baseFee remaining
    dsimp only
    repeat' split
    all_goals omega
  have ofe : outerFee (4*b+c+1) (4*a+i+1) = ceilingAt (remaining a (4*b+c)) := by
    unfold outerFee
    dsimp only
    rw [bf]
    unfold ceilingAt remaining
    repeat' split
    all_goals omega
  rw [GapReceipt.tagFee, ofe, bf]
  unfold clippedPrice ceilingAt priorFee
  repeat' split
  all_goals omega

theorem released_tier (a i b c rad : ℕ) (m : Bool) (hc : c < 4) :
    tier b c (.released a i rad m) =
      clippedPrice (remaining a (4*b+c)) (if premium rad m = 4 then 8 else 2) := by
  rw [tier]
  unfold clippedPrice ceilingAt remaining
  by_cases h : premium rad m = 4
  · rw [if_pos h]
    repeat' split
    all_goals omega
  · rw [if_neg h]
    repeat' split
    all_goals omega

def packetKey (j : ℕ) (d : ℤ) : Status → ℕ × ℕ
  | .pending => (1,1)
  | .centered => (2,2)
  | .released a _ rad m =>
    let l := remaining a j
    (clippedPrice l (2 * priorFee d),
      clippedPrice l (if premium rad m = 4 then 8 else 2))

theorem Packet.key (p : Packet k A w (4*b+c) M g d z) (hc : c < 4) (x : Fin n) :
    packetPrice (4*b+c) g d x = ((packetKey (4*b+c) (d x) (g x)).1 : ℚ) ∧
    tier b c (g x) = (packetKey (4*b+c) (d x) (g x)).2 := by
  unfold packetPrice GapReceipt.tagRate
  simp only [free, live, mem_filter, mem_univ, true_and]
  cases e : g x with
  | pending => simp [packetKey, tier]
  | centered => simp [packetKey, tier]
  | released a i rad m =>
    have hi := ((p.stage x).freed a i rad m e).1
    have hd := (p.priced x a i rad m e).1
    simp [packetKey, atTime, released_fee a i b c (d x) hi hc hd,
      released_tier a i b c rad m hc]

#print axioms remaining_next
#print axioms price_next
#print axioms released_fee
#print axioms released_tier
#print axioms Packet.key
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
