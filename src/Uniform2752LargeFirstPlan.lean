import Uniform2752LargeFirstCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Contacts.Sieve Contacts.Sieve.Large Contacts.Sieve.Small
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

/-- Continue the ordered list exactly when the next term is cheaper
even at the maximum surcharge for prescribed tails. -/
def extendList (r m R c : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel+1, k =>
    let d := max 1 (R*26)
    let x := (r-m-k)*3*R
    let y := 2048*(c-8*k)
    if 8*k < c ∧ x * max d ((k+1)*1024) < y*d then
      extendList r m R c fuel (k+1)
    else k

theorem extend_legal (r m R c fuel k : ℕ) (ok : k = 0 ∨ 8*(k-1) < c) :
    let n := extendList r m R c fuel k
    n ≤ k + fuel ∧ (n = 0 ∨ 8*(n-1) < c) := by
  induction fuel generalizing k with
  | zero => exact ⟨le_rfl,ok⟩
  | succ fuel ih =>
    simp only [extendList]
    split
    next h =>
      have := ih (k+1) (Or.inr (by simpa using h.1))
      simpa only [Nat.add_right_comm k 1 fuel,Nat.add_assoc,Nat.add_comm 1 fuel] using this
    next => exact ⟨Nat.le_add_right _ _,ok⟩

theorem two_lower (R c : ℕ) : R - c / 4 ≤ (4*R - c + 3) / 4 := by omega

def takeCount (q r m R c : ℕ) :=
  if 8*(q-m) < c then q-m+1 else extendList r m R c (q-m) 0

theorem take_legal (q r m R c : ℕ) :
    takeCount q r m R c = 0 ∨ 8*(takeCount q r m R c - 1) < c := by
  unfold takeCount
  split
  next h => exact Or.inr (by simpa using h)
  next => exact (extend_legal r m R c (q-m) 0 (Or.inl rfl)).2

theorem choices_zero {X : Type} (w : X → ℕ) (n c : ℕ) (s : Finset X)
    (pay : List X → ℚ) (zero : ∀ xs, xs.length = n → pay xs = 0) :
    choices w n c s pay = 0 := by
  induction n generalizing c s pay with
  | zero => exact zero [] rfl
  | succ n ih =>
    rw [choices]
    refine sum_eq_zero fun x _ => mul_eq_zero_of_right _ ?_
    exact ih _ _ _ (fun ys hy => zero (x :: ys) (by simp [hy]))

def requiredCells (q : ℕ) (xs : List Arc) : ℕ :=
  let R := (gaps xs.toFinset).card
  let C := FirstBooks.C q
  (if xs.length ≤ 5 ∧ R ≤ 144 then windowDemand C xs.toFinset else R - C 2 / 4)
    - 4 * eta (gaps xs.toFinset)

theorem required_le (q : ℕ) (xs : List Arc) :
    requiredCells q xs ≤ windowDemand (FirstBooks.C q) xs.toFinset -
      4 * eta (gaps xs.toFinset) := by
  unfold requiredCells
  apply Nat.sub_le_sub_right
  split
  · exact le_rfl
  · have two := le_sup (s := Icc 2 6) (f := fun h : ℕ =>
        ((resid h (gaps xs.toFinset)).card - FirstBooks.C q h + (2^h - 1)) / 2^h)
        (show (2:ℕ) ∈ Icc 2 6 by decide)
    rw [resid_two (gaps xs.toFinset) (fun _ hz => mem_Ico.mp (mem_filter.mp hz).1)] at two
    exact (two_lower _ _).trans two

def firstPlan (q r : ℕ) : Plan q where
  len xs := takeCount q r xs.length (gaps xs.toFinset).card (requiredCells q xs)
  need := requiredCells q
  budget := fun xs _ => required_le q xs
  legal := fun xs _ => take_legal q r xs.length (gaps xs.toFinset).card (requiredCells q xs)

theorem impossible_zero {q : ℕ} (r : ℕ) (p : Tapes (Fin q)) (f : FrameOf) (t : ℕ)
    (xs : List Arc) (tooMany : q < xs.length ∨ 8*(q-xs.length) < requiredCells q xs) :
    routePrice f p t xs ((firstPlan q r).len xs) (requiredCells q xs) = 0 := by
  unfold routePrice
  apply choices_zero
  intro ys len
  have big : q < xs.length + ys.length := by
    change ys.length = takeCount q r xs.length (gaps xs.toFinset).card (requiredCells q xs) at len
    rcases tooMany with h | h
    · omega
    · rw [takeCount,if_pos h] at len
      omega
  unfold markerPrice assignments
  exact if_neg (not_le.mpr big)

#print axioms impossible_zero
#print axioms extend_legal
#print axioms two_lower
#print axioms take_legal
#print axioms choices_zero
#print axioms required_le

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
