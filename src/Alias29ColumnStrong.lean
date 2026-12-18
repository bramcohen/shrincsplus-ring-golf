import Alias29ColumnTrial
namespace Short2755.Primary.RootGame.Alias29.External.Next
open _root_.Alias29.Digest
open CellChoice.Build.KeyTail ShrincsGolfCandidate.CodeW Census
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 15000
set_option exponentiation.threshold 10000
variable (v : Marks) {f : Failures} (h : strong f) (u : Key) (t : u.t = target v)
include t
theorem strong_pick (s : Search.Cache) (ok : s ⊆ f.suffix) (x : Answer) :
    check (strongKey u f h).m u.t x = true ↔
      (filterAt v (f.top \ ∅) s).pick x ∧ liveAt f x := by
  have j : usable f := ⟨h.1,le_trans h.2.1 (by decide),le_trans h.2.2.1 (by decide),
    le_trans h.2.2.2 (by decide)⟩
  rw [←wide v j (∅,s) ok, t]
  unfold Wide.good check read
  split
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Search.anyPlace,true_and]
    simp only [strongKey,Mask.allowed,Wide.data,Wide.ofFailures]
    exact and_comm
  · simp

omit t in
theorem fix_cache (s : Search.Cache) (x : Answer) :
    (repair f (∅,s) x).1 = ∅ := by
  unfold repair
  dsimp only
  split
  · rfl
  split
  · rfl
  · exact Finset.erase_empty _

theorem cost (s : Search.Cache) (k : ℕ) (x : Answer) :
    Search.next (strongKey u f h) (Search.remember (strongKey u f h)) s k x =
      if (filterAt v (f.top \ ∅) s).pick x then ((repair f (∅,s) x).2,k) else (s,k+1) := by
  have no : f.top = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2.2.2)
  simp only [Search.next,Search.remember,strongKey,filter_eq,probe,blocked,no,t,
    Finset.sdiff_empty,Finset.notMem_empty,or_false]
  cases a : check Search.bare (target v) x with
  | false => simp
  | true =>
    by_cases b : (read x).1.2.2 ∈ s
    · simp [b]
    simp only [b,if_false,decide_false,Bool.not_false,Bool.true_and,if_true,repair]
    split <;> first | rfl | split <;> rfl

theorem strong_trial (g : Answer → ℚ) (n : ℕ) (s : Search.Cache) (k : ℕ) (ok : s ⊆ f.suffix) :
    trial v f g n (∅,s) k =
      Search.scan (strongKey u f h) (Search.remember (strongKey u f h)) g n s k := by
  induction n generalizing s k with
  | zero => rw [trial,Search.scan]
  | succ n ih =>
    cases k with
    | zero => rw [trial,Search.scan]
    | succ k =>
      rw [trial,Search.scan]
      apply congrArg (umean Answer)
      funext x
      have e := strong_pick v h u t s ok x
      change check _ (strongKey u f h).t x = true ↔ _ at e
      simp only [e,cost v h u t]
      cases m : (filterAt v (f.top \ ∅) s).pick x with
      | false =>
        simp only [Bool.false_eq_true,false_and,if_false,zero_add]
        exact ih _ _ ok
      | true =>
        simp only [true_and,if_true]
        by_cases a : liveAt f x
        · simp only [a,if_true,add_zero]
        simp only [a,if_false,zero_add]
        have eq := ih _ k (repair_sub (∅,s) ok x)
        have pair : (∅,(repair f (∅,s) x).2) = repair f (∅,s) x :=
          Prod.ext (fix_cache (f:=f) s x).symm rfl
        rw [pair] at eq
        exact eq
#print axioms strong_trial
end
end Short2755.Primary.RootGame.Alias29.External.Next
