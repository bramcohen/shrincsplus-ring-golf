import Uniform2754Checks
import Alias29PortNum

/-! Weighted shortage and collision bills for the three lazy owner profiles.
The numerical lemma is the existing local port of the leader's SearchNum.check_sound.
The physical-to-indexed coupling, list extension, and geometric offer tape are separate. -/
namespace Uniform2754.Shortage
open ShrincsGolfCandidate.Match
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000000

noncomputable def short (b m n : ℕ) := pT (Fin (2 ^ b)) m m n

theorem root : short 7 9667 722181 ≤ 1023 / 2 ^ 46 :=
  Num.check_sound 7 9667 722180 537385 4066 262 36 rootCheck

theorem first : short 9 2319 9667 ≤ 1023 / 2 ^ 46 :=
  Num.check_sound 9 2319 9666 25477 3808 14 36 firstCheck

theorem second : short 9 1183 2319 ≤ 1023 / 2 ^ 46 :=
  Num.check_sound 9 1183 2318 12913 3541 10 36 secondCheck

theorem third : short 4 162 1183 ≤ 1023 / 2 ^ 46 :=
  Num.check_sound 4 162 1182 93050 3740 45 36 thirdCheck

theorem fourth : short 4 77 162 ≤ 1023 / 2 ^ 47 :=
  Num.check_sound 4 77 161 41538 3383 20 37 fourthCheck

theorem owner16 : short 8 616 1183 ≤ 1023 / 2 ^ 44 :=
  Num.check_sound 8 616 1182 14733 3400 11 34 owner16Check

theorem owner32 : short 8 274 162 ≤ 1023 / 2 ^ 49 :=
  Num.check_sound 8 274 161 6571 2481 7 39 owner32Check

theorem owner64 : short 8 211 77 ≤ 1023 / 2 ^ 49 :=
  Num.check_sound 8 211 76 5012 2027 7 39 owner64Check

theorem zero (m n : ℕ) (hn : n ≤ m*m) : short 0 m n = 0 := by
  have e : ∀ p : (Fin m → Fin (2 ^ 0)) × (Fin m → Fin (2 ^ 0)), cnt p.1 p.2 = m * m := by
    intro p
    have e : ∀ q : Fin m × Fin m, p.1 q.1 = p.2 q.2 := fun q => Subsingleton.elim (α := Fin 1) _ _
    simp [cnt, e]
  rw [short, pT, pr_congr (Q := fun _ => False) fun p => by rw [e]; simpa using hn]
  norm_num [pr]

/-- Each row lists the number of matched bits and cap per child, root first. -/
def profile (u : ℕ) : List (ℕ × ℕ) :=
  [(7,9667),(9,2319),(9,1183)] ++
    if u = 16 then [(8,616),(0,25),(0,5)]
    else if u = 32 then [(4,162),(8,274),(0,17),(0,5)]
    else [(4,162),(4,77),(8,211),(0,15),(0,5)]

noncomputable def loss : ℕ → List (ℕ × ℕ) → ℝ
  | _, [] => 0
  | n, (b,m)::xs => short b m n + 2 * loss m xs

/-- Two child lists per join, with eight calls for each quarter or half entry. -/
def pairs : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (b,m)::xs => 2 * ((if b = 0 then 8 else 1) * (m*(m-1)/2) + pairs xs)

noncomputable def bill (u : ℕ) := loss 722181 (profile u) + (pairs (profile u) : ℝ) / 2 ^ 126

theorem bill16 : bill 16 ≤ 39 / 2^36 := by
  have h : pairs (profile 16) < 2^36 := by decide +kernel
  have h' : (pairs (profile 16) : ℝ) < 2^36 := by exact_mod_cast h
  unfold bill
  change (short 7 9667 722181 + 2 * (short 9 2319 9667 + 2 * (short 9 1183 2319 + 2 * (short 8 616 1183 + 2 * (short 0 25 616 + 2 * (short 0 5 25 + 2 * (0))))))) + (pairs (profile 16) : ℝ) / 2 ^ 126 ≤ _
  rw [zero 25 616 (by decide), zero 5 25 (by decide)]
  linarith only [root,first,second,owner16,h']

theorem bill32 : bill 32 ≤ 17 / 2^36 := by
  have h : pairs (profile 32) < 2^36 := by decide +kernel
  have h' : (pairs (profile 32) : ℝ) < 2^36 := by exact_mod_cast h
  unfold bill
  change (short 7 9667 722181 + 2 * (short 9 2319 9667 + 2 * (short 9 1183 2319 + 2 * (short 4 162 1183 + 2 * (short 8 274 162 + 2 * (short 0 17 274 + 2 * (short 0 5 17 + 2 * (0)))))))) + (pairs (profile 32) : ℝ) / 2 ^ 126 ≤ _
  rw [zero 17 274 (by decide), zero 5 17 (by decide)]
  linarith only [root,first,second,third,owner32,h']

theorem bill64 : bill 64 ≤ 27 / 2^36 := by
  have h : pairs (profile 64) < 2^36 := by decide +kernel
  have h' : (pairs (profile 64) : ℝ) < 2^36 := by exact_mod_cast h
  unfold bill
  change (short 7 9667 722181 + 2 * (short 9 2319 9667 + 2 * (short 9 1183 2319 + 2 * (short 4 162 1183 + 2 * (short 4 77 162 + 2 * (short 8 211 77 + 2 * (short 0 15 211 + 2 * (short 0 5 15 + 2 * (0))))))))) + (pairs (profile 64) : ℝ) / 2 ^ 126 ≤ _
  rw [zero 15 211 (by decide), zero 5 15 (by decide)]
  linarith only [root,first,second,third,fourth,owner64,h']

#print axioms bill16
#print axioms bill32
#print axioms bill64
end Uniform2754.Shortage
