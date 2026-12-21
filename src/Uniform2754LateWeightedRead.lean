import Uniform2754LateWeightedLookup

/-! Sorting masks preserves the union of required tests and every product
in inclusion-exclusion. A hit in a checked price tree is therefore exact. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

variable {b t : ℕ} {last : Bool} {l : List Target} {c prices : Tree}

theorem quick_eq (tab : checkTable (t/4) l) (ok : c.check (testMoment l))
    (ms : List ℕ) (last : Bool) : quickPrice c t last ms = rankPrice t last ms := by
  simp only [quickPrice,rankPrice,quickCount,rankCount,lookup_eq tab ok,exactMoment,List.map_map,
    Function.comp_def]

theorem union_perm {ms xs : List ℕ} (h : ms.Perm xs) (a : ℕ) :
    ms.foldl (· ||| ·) a = xs.foldl (· ||| ·) a := by
  induction h generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y xs =>
    simp only [List.foldl_cons,Nat.or_assoc,Nat.or_comm y x]
  | trans _ _ ih jh => exact (ih _).trans (jh _)

theorem count_perm {ms xs : List ℕ} (h : ms.Perm xs) (b fail : ℕ) :
    rankCount b fail ms = rankCount b fail xs := by
  have e (d z : ℕ) :
      (ms.map fun m => below b z (m &&& (d ||| fail))).prod =
      (xs.map fun m => below b z (m &&& (d ||| fail))).prod :=
    (h.map _).prod_eq
  simp only [rankCount,union_perm h,e]

theorem price_perm {ms xs : List ℕ} (h : ms.Perm xs) (t : ℕ) (last : Bool) :
    rankPrice t last ms = rankPrice t last xs := by
  have e : ms.isEmpty = xs.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff,←List.length_eq_zero_iff,h.length_eq]
  simp only [rankPrice,e,count_perm h,h.length_eq]

theorem read_eq (tab : checkTable (t/4) l) (ok : c.check (testMoment l))
    (hp : prices.check (testPrice c t last)) (ms : List ℕ) :
    readPrice prices t last ms = rankPrice t last ms := by
  unfold readPrice
  dsimp only
  split
  next v hit =>
    have test := Tree.sound hp _ _ _ hit
    unfold testPrice at test
    rw [←eq_of_beq test,quick_eq tab ok]
    exact price_perm (List.perm_insertionSort _ _) _ _
  · rfl

#print axioms read_eq
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
