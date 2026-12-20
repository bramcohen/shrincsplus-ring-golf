import Uniform2754HighSourceOrderedEventOrdSortForce

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (b : Fin 11) (xs : List Helper) (q : ℕ)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ)

theorem book_overflow (hq : xs.length ≤ q)
    (h : ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    iidValue k x (4*b.val) xs (groupPay paid fee tail g) ≤
      (xs.map (fun i => probability i.keep)).prod *
        bookPay k (4*b.val) none q 0 paid fee tail g
          (frequency (wordDigits b (readWord b x)) (wordDigits b)) := by
  let ys := List.replicate (q-xs.length) (representative true)
  have hp : ∀ r ∈ ys.map (uniformRow x b), normalizedRow r := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact uniform_normal x b i
  rw [split_iid k x b]
  apply (mean_overflow k x (4*b.val) _ _ paid fee tail g (by omega)
    (all_ready k x b xs h) hp hf hn hm).trans
  rw [forced_book k x b xs ys paid fee tail g h,
    show xs.length + ys.length = q by simp [ys,Nat.add_sub_of_le hq]]

theorem book_overflow_front (d : Fin 4) (hq : xs.length ≤ q)
    (h : ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    iidValue k x (4*b.val) xs (frontGroup paid fee tail g d) ≤
      (xs.map (fun i => probability i.keep)).prod *
        bookPay k (4*b.val) none q 0 paid fee tail g
          (frequency (wordDigits b (readWord b x)) (wordDigits b)) := by
  let ys := List.replicate (q-xs.length) (representative true)
  have hp : ∀ r ∈ ys.map (uniformRow x b), normalizedRow r := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact uniform_normal x b i
  rw [split_iid k x b]
  apply (mean_overflow_front k x (4*b.val) _ _ paid fee tail g d (by omega)
    (all_ready k x b xs h) hp hf hn hm).trans
  rw [forced_book k x b xs ys paid fee tail g h,
    show xs.length + ys.length = q by simp [ys,Nat.add_sub_of_le hq]]

#print axioms book_overflow
#print axioms book_overflow_front
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
