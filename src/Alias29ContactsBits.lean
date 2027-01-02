import Alias29ContactsReturn
import Alias29ContactsIntervals
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
section
/-- Gap-two releases carry either a marked rate or a prepaid factor, never both. -/
def credit (wide mark : Bool) : ℕ := if wide && !mark then 2 else 1

/-- Per source position with prescribed outgoing bit, in units of 1/4096. -/
def incomingRate (age slot : ℕ) (mark : Bool) :=
  if age ≤ 1 ∨ (age=2 ∧ slot<2) then 0
  else if age ≤ 3 then (if mark then 4 else 2)
  else 1

/-- Per guard site in units of 1/2048. -/
def terminalRate (age : ℕ) (mark : Bool) :=
  if age ≤ 2 then 0 else if age=3 then (if mark then 8 else 4) else 1

theorem charged : ∀ w m, 1 ≤ credit w m := by decide

theorem incomingCost {n age s t : ℕ} {w m : Bool}
    (hs : s < 4) (ht : t < 4) (time : 1+s+n=4*age+t)
    (lo : 9 ≤ n) (hi : w=false → 10 ≤ n) :
    ceiling (2^n) * 4096 ≤ credit w m * incomingRate age t m * (2*2^n) := by
  have start : 2 ≤ age := by omega
  have live : ¬(age=2 ∧ t<2) := by omega
  rw [incomingRate,if_neg (show ¬(age ≤ 1 ∨ age=2 ∧ t<2) by omega)]
  by_cases young : age ≤ 3
  · rw [if_pos young]
    by_cases good : 10 ≤ n
    · have h := ceilingPower good (by decide)
      cases w <;> cases m <;> norm_num [credit] at * <;> omega
    · have h := ceilingPower lo (by decide)
      cases w <;> cases m <;> norm_num [credit] at * <;> omega
  · rw [if_neg young]
    have h := ceilingPower (show 11 ≤ n by omega) (by decide)
    cases w <;> cases m <;> norm_num [credit] at * <;> omega

theorem terminalCost {n age s : ℕ} {w m : Bool}
    (hs : s < 4) (time : 1+s+n=4*age)
    (lo : 8 ≤ n) (hi : w=false → 9 ≤ n) :
    ceiling (2^n) * 2048 ≤ credit w m * terminalRate age m * 2^n := by
  rw [terminalRate,if_neg (show ¬age ≤ 2 by omega)]
  by_cases young : age=3
  · rw [if_pos young]
    by_cases good : 9 ≤ n
    · have h := ceilingPower good (by decide)
      cases w <;> cases m <;> norm_num [credit] at * <;> omega
    · have h := ceilingPower lo (by decide)
      cases w <;> cases m <;> norm_num [credit] at * <;> omega
  · rw [if_neg young]
    have h := ceilingPower (show 11 ≤ n by omega) (by decide)
    cases w <;> cases m <;> norm_num [credit] at * <;> omega

variable {H : Type} (p : Tapes H) (target : Path)

theorem ordinary {h : H} {a i j n b : ℕ} {wide : Bool}
    (out : Release p target (4*a+i) h wide)
    (back : Used p target (4*b+j) h)
    (hi : i < 4) (hj : j < 4) (gap : 4*a+i+1+n=4*b+j) (mark : Bool) :
    ceiling (2^n)*4096 ≤ credit wide mark * incomingRate (b-a) j mark * (2*2^n) := by
  rw [←gap] at back
  have e := ageOrdinary p target out back
  exact incomingCost hi hj (by omega) e.1 e.2

theorem terminal {h : H} {a i n : ℕ} {wide : Bool}
    (out : Release p target (4*a+i) h wide)
    (back : Support ((p.pos h 44).val - (target.site 44).val : ℤ))
    (hi : i < 4) (gap : 4*a+i+1+n=44) (mark : Bool) :
    ceiling (2^n)*2048 ≤ credit wide mark * terminalRate (11-a) mark * 2^n := by
  rw [←gap] at back
  have e := ageGuard p target out back
  exact terminalCost hi (by omega) e.1 e.2

#print axioms ordinary
#print axioms terminal
end

abbrev Bits (n : ℕ) := Fin n → Bool

def encode : (n : ℕ) → Bits n → ℕ
  | 0,_ => 0
  | n+1,b => 2*encode n (fun i => b i.castSucc) + (b (Fin.last n)).toNat

theorem small (n : ℕ) (b : Bits n) : encode n b < 2^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have e := ih (fun i => b i.castSucc)
    rw [encode,pow_succ]
    cases b (Fin.last n) <;> simp <;> omega

theorem faithful (n : ℕ) : Function.Injective (encode n) := by
  induction n with
  | zero => intro f g _;exact Subsingleton.elim _ _
  | succ n ih =>
    intro f g h
    rw [encode,encode] at h
    have e : f (Fin.last n) = g (Fin.last n) ∧
        encode n (fun i => f i.castSucc) = encode n (fun i => g i.castSucc) := by
      cases u : f (Fin.last n) <;> cases v : g (Fin.last n) <;>
        simp [u,v] at h ⊢ <;> omega
    funext i
    refine Fin.lastCases e.1 (fun j => ?_) i
    exact congrFun (ih e.2) j

theorem bitCount (n : ℕ) : Fintype.card (Bits n) = 2^n := by simp [Bits]

def read (p : Path) (a n : ℕ) : Bits n := fun i => p.dir (a+i.val)

theorem position (p : Path) (a n : ℕ) :
    (p.site (a+n)).val = ((p.site a).val * 2^n + encode n (read p a n)) % 2049 := by
  induction n with
  | zero => simp [encode,Nat.mod_eq_of_lt (p.site a).isLt]
  | succ n ih =>
    rw [←Nat.add_assoc,p.follows,encode,pow_succ,←Nat.mul_assoc]
    have h : (fun i : Fin n => read p a (n+1) i.castSucc) = read p a n := rfl
    rw [h]
    unfold step
    simp only [ih]
    change (2*(((p.site a).val * 2^n + encode n (read p a n)) % 2049) +
      (p.dir (a+n)).toNat)%2049 = ((p.site a).val * 2^n * 2 +
      (2 * encode n (read p a n) + (p.dir (a+n)).toNat))%2049
    omega

def endpoint (x n : ℕ) (b : Bits n) := (x*2^n+encode n b)%2049
def fiber (x n r : ℕ) := univ.filter (fun b : Bits n => endpoint x n b = r)

theorem fiberCap (x n r : ℕ) : (fiber x n r).card ≤ ceiling (2^n) := by
  refine le_trans ?_ (bandMax (x*2^n) (2^n) r)
  refine card_le_card_of_injOn (fun b => x*2^n+encode n b) ?_ ?_
  · intro b m
    have h := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (small n b) _⟩,h⟩
  · intro b _ c _ e;exact faithful n (Nat.add_left_cancel e)

def firstFiber (u n x r : ℕ) :=
  univ.filter (fun z : Fin u × Bits n => z.1.val ≠ x ∧ endpoint z.1.val n z.2 = r)

theorem flatten_lt {a b n : ℕ} (h : a < b) (w : Bits n) : a*2^n + encode n w < b*2^n := by
  have t := Nat.mul_le_mul_right (2^n) (show a+1 ≤ b by omega)
  rw [Nat.add_mul,one_mul] at t
  have := small n w
  omega

theorem firstCap {u n x r : ℕ} (hx : x < u) (hr : r < 2049) :
    (firstFiber u n x r).card ≤ ceiling (u*2^n) - 2^n/2049 := by
  refine le_trans ?_ (initialMax hx hr)
  refine card_le_card_of_injOn (fun z => z.1.val*2^n + encode n z.2) ?_ ?_
  · intro z m
    obtain ⟨a,b⟩ := (mem_filter.mp m).2
    have e := flatten_lt z.1.isLt z.2
    dsimp only
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,b⟩,?_⟩
    intro k
    have t := mem_Ico.mp (mem_filter.mp k).1
    rcases lt_or_gt_of_ne a with l|l
    · have := flatten_lt l z.2;omega
    · have v := Nat.mul_le_mul_right (2^n) (show x+1 ≤ z.1.val by omega)
      rw [Nat.add_mul,one_mul] at v;omega
  · intro y _ z _ e
    dsimp only at e
    rcases lt_trichotomy y.1.val z.1.val with l|l|l
    · have := flatten_lt l y.2;omega
    · refine Prod.ext (Fin.ext l) (faithful _ ?_)
      rw [l] at e
      exact Nat.add_left_cancel e
    · have := flatten_lt l z.2;omega

#print axioms firstCap
#print axioms position
end Short2755.Primary.RootGame.Alias29.Reentry
