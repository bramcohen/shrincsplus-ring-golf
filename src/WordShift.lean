import WordProduct
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local irreducible] edge lowPos other Rank.endpoint pos Rank.digit grant requirement vectorMax pick

variable (i : Fin 31) (x : Phys) (B : Fin (load i) → Path)
def wholeWord (s : Index) (u : Vec) (b : Signs) :=
  independent (A:=fun _ : Fin (load i) => Word) (fun j w => grant x (B j) s w)
    (fun _ _ => 1/255) u b

def shiftCost (s : Index) (d : ℕ) :=
  ∑ u ∈ univ.image (actualMax i x B s),
    differenceAt (wholeWord i x B s) u * jump (locate (rankRatio s u)) d

theorem shiftExact (s : Index) (d : ℕ) :
    shiftCost i x B s d = umean (Column i)
      (fun w => jump (locate (rankRatio s (actualMax i x B s w))) d) := by
  have e := shiftCounts (A:=fun _ : Fin (load i) => Word) (fun j w => grant x (B j) s w)
    (fun _ _ => 1/255) s d
  apply e.symm.trans
  simp only [umean,Column,Fintype.card_fun,Word,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Finset.sum_div]
  apply sum_congr rfl
  intro w _
  unfold measure
  rw [prod_const,card_univ,Fintype.card_fin,div_pow,one_pow]
  change 1 / _ * jump (locate (rankRatio s (actualMax i x B s w))) d = _
  ring

theorem shiftNonnegative (s : Index) (d : ℕ) : 0 ≤ shiftCost i x B s d := by
  rw [shiftExact]
  exact umean_nonneg (fun _ => jumpNN _ _)

def shifted (s : Index) (g : Curve) (j : ℕ) :=
  ∑ d ∈ range 54, shiftCost i x B s d * g (min 242 (j+d))

theorem actExact (hi : layer i=0) (s : Index) (g : Curve) (j : ℕ) :
    umean (Column i) (fun w => action (pick i B x s w) g j) = shifted i x B s g j := by
  simp_rw [pickRank i x B hi,unfoldAction]
  rw [umean_sum,shifted]
  apply sum_congr rfl
  intro d _
  rw [umean_mul_right,shiftExact]

def rankDP (last : Curve) : List Index → Curve
  | [] => last
  | s::l => shifted i x B s (rankDP last l)

theorem rankExact (hi : layer i=0) (last : Curve) (l : List Index) :
    avg (pick i B x) last l = rankDP i x B last l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [avg,rankDP,ih]
    funext j
    exact actExact _ _ _ hi _ _ _

theorem rankNN (last : Curve) (h : ∀ j, 0 ≤ last j) (l : List Index) (j : ℕ) :
    0 ≤ rankDP i x B last l j := by
  induction l generalizing j with
  | nil => exact h j
  | cons s l ih =>
    rw [rankDP,shifted]
    exact sum_nonneg (fun d _ => mul_nonneg (shiftNonnegative _ _ _ _ _) (ih _))

theorem amountExact (hi : layer i=0) (last : ℕ → Curve) (h : ∀ n j, 0 ≤ last n j)
    (seven : Bool) (l : Lane) (a : Item i x) (ha : a ∈ fibre i x l) :
    amount i x last seven a =
      rankDP i x (paths i x a) (last (l 13).output) slots 0 *
        ∏ j, priceOne x (paths i x a j) seven := by
  rw [exactRoute i x last seven hi l a ha,rankExact _ _ _ hi,max_eq_right (rankNN _ _ _ _ (h _) _ _)]

#print axioms amountExact
#print axioms shiftExact
end
end Short2755.Primary.Trio.Track.Block
