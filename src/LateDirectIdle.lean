import LateDirectBankSums

namespace Uniform2754.LateProduct.Fast.Bank.Idle
open Alias29 PairLite
set_option exponentiation.threshold 16000
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

theorem first {f : Nat} (hf : 1 ≤ f ∧ f ≤ 3) : 0 < starts (width f) (block f) := by
  simp only [starts, block, width, if_neg (show f ≠ 0 by omega), if_pos hf.2]
  split_ifs <;> decide

theorem passes (p : Nat → Bool) (h : ∀ k, p k = true) (n : Nat) : every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [every, ih, h]; rfl

theorem compare (T : Table) (p : Nat) (g : Nat → Nat) (h : ∀ k, g k = 0) (n : Nat) :
    check T p g n = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [check, ih, h, Nat.zero_le, decide_true, Bool.and_self]

theorem empty (b u : Nat) (h : 0 < starts u b) (d R T L : Nat) (o : Bool)
    (s : List Sums.Quad) :
    Sums.wrap (Sums.applyPrice u b d R T L true o) s = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨c,x,y,z,w⟩ := a
    simp [Sums.wrap, ih, Sums.applyPrice, Sums.fastTariff, Sums.fee, PairLite.reserve, h]

theorem pooled (T : Table) {f : Nat} (hf : 1 ≤ f ∧ f ≤ 3) (d : Nat) (o : Bool) :
    Sums.test T f d true o = true := by
  refine passes _ (fun k => compare _ _ _ (fun s => ?_) _) _
  simp [Sums.rate, Sums.boundPair, Sums.fast, empty _ _ (first hf), Sums.read]

theorem total (f : Nat → Int) (h : ∀ x, f x = 0) (n : Nat) : FastRows.total f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [FastRows.total, ih, h, Int.add_zero]

theorem side (b : Nat) (i : Bool) (f : Nat → Int) (h : ∀ x, f x = 0) : Box.side b i f = 0 := by
  unfold Box.side
  dsimp only
  split
  · exact total f h _
  rw [total _ (fun _ => h _) _, total f h, Int.sub_self]

theorem eval (u b : Nat) (h : 0 < starts u b) (e l : Nat) (o : Bool) (t : Nat) :
    Ten.eval u b e l true o t = 0 := by
  have inner (v j c : Bool) (z w : Nat) : Ten.inner u b e v true j c z w = 0 := by
    unfold Ten.inner
    refine side _ _ _ (fun y => side _ _ _ (fun x => ?_))
    simp [Ten.point, PairLite.reserve, h]
  have get (v j c r : Bool) : Ten.gather u b e l v true j c r o = 0 := by
    simp [Ten.gather, inner, show ∀ a, Box.side b a (fun _ => 0) = 0 from
      fun a => side b a _ (fun _ => rfl)]
  simp [Ten.eval, Ten.quote, get]

theorem prefixTest (T : Table) {f : Nat} (hf : 1 ≤ f ∧ f ≤ 3) (e l : Nat) :
    column T f e l true = true := by
  have z (k : Nat) (o : Bool) (t s : Nat) : digit f k e l true o t s = 0 := by
    simp [digit, show f ≠ 0 by omega, eval _ _ (first hf)]
  have row (k : Nat) (o : Bool) : compareRow T f k e l true o = true := by
    unfold compareRow
    rw [Bool.and_eq_true]
    exact ⟨compare _ _ _ (z k o 0) _,
      compare _ _ _ (fun s => by simp only [z,Nat.add_zero]) _⟩
  unfold column
  refine passes _ (fun k => ?_) _
  rw [Bool.and_eq_true]
  exact ⟨row k false, row k true⟩

end Uniform2754.LateProduct.Fast.Bank.Idle
