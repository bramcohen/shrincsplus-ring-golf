import Uniform2754RimArithmeticScaleOther
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
set_option maxHeartbeats 3000000
section
def gate (m i : ℕ) := (!m.testBit i).toNat

/-- Five potential physical positions, with ownership of the two exterior
positions on each side governed by the corresponding cut. -/
def five (A B m : ℕ) (cut : Cut) (C : ℕ) (s : Kind → ℕ) :=
  (if A = 0 then gate m 2 else gate m 3) * s (if B=A then .sibling else .target) +
  (decide (cut.1 = 0)).toNat * s (if A=0 then .near else .far) +
  (decide (cut.2 = 0)).toNat * s (if A=1 then .near else .far) +
  (decide (cut.1 < 2)).toNat *
    (if A=0 then s (if B=0 then .target else .sibling) else 4 * C * gate m 2) +
  (decide (cut.2 < 2)).toNat *
    (if A=1 then s (if B=1 then .target else .sibling) else 4 * C * gate m 3)

def atPosition (g q : GuardRank) (A B m _u v : ℕ) (p : Cut) :=
  (passed (hits g q A B v p) m).toNat

theorem scan (g q : GuardRank) (A B m u v : ℕ) (cut : Cut) :
    ((positions cut u).filter fun p => passed (hits g q A B v p) m).length =
    atPosition g q A B m u v (1025,1026-2*u) +
    (decide (cut.1 = 0)).toNat * atPosition g q A B m u v ((2048+u)%2049,(2049-u)%2049) +
    (decide (cut.2 = 0)).toNat * atPosition g q A B m u v ((2050+u)%2049,(2051-u)%2049) +
    (decide (cut.1 < 2)).toNat * atPosition g q A B m u v (1024,1025-2*u) +
    (decide (cut.2 < 2)).toNat * atPosition g q A B m u v (1026,1027-2*u) := by
  have one (p : Cut) :
      ([p].filter fun t => passed (hits g q A B v t) m).length = atPosition g q A B m u v p := by
    unfold atPosition
    cases h : passed (hits g q A B v p) m <;> simp [h]
  have cond (P : Prop) [Decidable P] (p : Cut) :
      ((if P then [p] else []).filter fun t => passed (hits g q A B v t) m).length =
      (decide P).toNat * atPosition g q A B m u v p := by
    by_cases h : P <;> simp [h,one]
  simp only [positions,List.filter_append,List.length_append,cond,one]

private theorem gate2 (s t : Bool) (m : ℕ) :
    (passed [s,t,true,false] m).toNat = gate m 2 * (passed [s,t,false,false] m).toNat := by
  change ((! (s && m.testBit 0)) && ((! (t && m.testBit 1)) && ((!m.testBit 2) && true))).toNat = _
  cases h : m.testBit 2 <;> simp [gate,passed,h]

private theorem gate3 (s t : Bool) (m : ℕ) :
    (passed [s,t,false,true] m).toNat = gate m 3 * (passed [s,t,false,false] m).toNat := by
  cases h : m.testBit 3 <;> simp [gate,passed,h]

theorem scan_total (g q : GuardRank) {A B : ℕ} (ha : A ∈ turns) (hb : B ∈ turns)
    (m : ℕ) (cut : Cut) :
    (turns.map fun u => (turns.map fun v =>
      ((positions cut u).filter fun p => passed (hits g q A B v p) m).length).sum).sum =
    five A B m cut 1 (fun k => count g q k m) := by
  have empty : (passed [false,false,false,false] m).toNat = 1 := by simp [passed]
  simp only [scan]
  simp [turns] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp [turns,atPosition,hits,five,count,describe,read,gate2,gate3,empty] <;> ring

end

theorem linear (g : GuardRank) {A : ℕ} (ha : A ∈ turns) (B m : ℕ) (cut : Cut)
    (L : List GuardRank) :
    (L.map fun q => q.w * five A B m cut 1 (fun k => count g q k m)).sum =
    five A B m cut (L.map GuardRank.w).sum
      (fun k => (L.map fun q => q.w * count g q k m).sum) := by
  induction L with
  | nil => simp [five]
  | cons q L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [turns] at ha
    rcases ha with rfl | rfl <;> simp [five] <;> ring

theorem other_eq (g : GuardRank) {A B : ℕ} (ha : A ∈ turns) (hb : B ∈ turns)
    (cut : Cut) (m : ℕ) (hm : m < 16) :
    avoid g A B (positions cut) m =
      five A B m cut 255 (fun k => digit (side g k) m) := by
  have e (q : GuardRank) := scan_total g q ha hb m cut
  unfold passed at e
  simp only [avoid,e,linear g ha,side_eq g _ m hm,rankSanity.1]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
