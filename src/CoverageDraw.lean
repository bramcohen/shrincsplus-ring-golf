import CoverageWords
import Uniform2752DrawCount

/-! The decoder enforces validity. After it succeeds the verifier tests
only the nine absorbing digits. The signer also counts zero starts
across the whole word, including the short first digit of HT3. -/

namespace Uniform2752.CountScreen.Coverage
open Uniform2753.CountScreen (Row starts)
open Uniform2753.CountScreen.Rates (hits)
open Finset

private def count {α : Type} (f : α → Bool) (is : List α) (a : BitVec 64) :=
  is.foldl (fun v i => v + if f i then 1#64 else 0#64) a

private theorem count_eq {α : Type} (f : α → Bool) (is : List α) (a : BitVec 64) :
    count f is a = a + .ofNat 64 (is.countP f) := by
  induction is generalizing a with
  | nil => simp [count]
  | cons i is ih =>
    simp only [count, List.foldl_cons] at ih ⊢
    rw [ih, List.countP_cons, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc]
    cases f i <;> rfl

def maximum (l : ℕ) (j : ℕ) : BitVec 64 :=
  if l % 2 = 0 then 53#64 else if l = 3 ∧ j = 0 then 41#64 else 42#64

def zeros (l : ℕ) (d : (layer l).Word) :=
  count (fun i => BitVec.ofNat 64 (d i) == maximum l i.val) (List.finRange _) 0#64

def strict (l : ℕ) (d : (layer l).Word) : Bool :=
  wide l d && decide (zeros l d ≤ 2#64)

theorem zeros_eq {l : ℕ} (hl : l < 4) {d : (layer l).Word} (hd : (layer l).Valid d) :
    (zeros l d).toNat = starts (layer l).widths d := by
  have localMax (i : Fin ((layer l).plain + 9)) :
      (BitVec.ofNat 64 (d i) == maximum l i.val) = decide (d i = (layer l).widths i - 1) := by
    have hi := hd.1 i
    rw [geometry.2.2 l hl i] at hi ⊢
    rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, decide_eq_true_eq]
    unfold maximum
    split_ifs at hi ⊢ <;> simp only [BitVec.toNat_ofNat] <;> omega
  simp only [zeros, localMax, count_eq, BitVec.zero_add, BitVec.toNat_ofNat,
    List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  simp only [decide_eq_true_eq, starts]
  apply Nat.mod_eq_of_lt
  refine lt_of_le_of_lt (card_filter_le _ _) ?_
  rw [card_univ, Fintype.card_fin, geometry.2.1 l hl]
  omega

theorem strict_iff {l : ℕ} (hl : l < 4) {d : (layer l).Word} (hd : (layer l).Valid d) :
    strict l d = true ↔ (layer l).Screened d := by
  simp only [strict, Bool.and_eq_true, wide_iff hl hd, decide_eq_true_eq,
    BitVec.le_def, zeros_eq hl hd, Row.Screened, hd, true_and]
  rfl

private theorem accept_congr {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256)
    {f g : (layer l).Word → Bool} (e : ∀ d, (layer l).Valid d → (f d = true ↔ g d = true)) :
    Draw.accept l c f a = Draw.accept l c g a := by
  rw [Draw.accept, Draw.accept, Draw.decode_eq hl]
  split
  · obtain ⟨bounds, sum, _⟩ :=
      unrank_ok hl (Nat.mod_lt (Draw.read a).toNat (Draw.widths l hl).1)
    rw [Option.any_some, Option.any_some, Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true]
    exact and_congr_right fun _ => e _ ⟨bounds, sum⟩
  · rfl

/-- The requested carry need not be in range. The rejected tail
does not require any assumption on the screen. -/
theorem wide_accept {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
    Draw.accept l c (wide l) a = Draw.accept l c (Draw.covering (layer l)) a := by
  apply accept_congr hl
  intro d hd
  simp only [wide_iff hl hd, Draw.covering, decide_eq_true_eq]

theorem strict_accept {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
    Draw.accept l c (strict l) a =
      Draw.accept l c (fun d => decide ((layer l).Screened d)) a := by
  apply accept_congr hl
  intro d hd
  simp only [strict_iff hl hd, decide_eq_true_eq]

theorem accepted {l : ℕ} (c : ℕ) (a : BitVec 256)
    (ok : Draw.accept l c (strict l) a = true) : Draw.accept l c (wide l) a = true := by
  unfold Draw.accept at ok ⊢
  cases h : Draw.decode l (Draw.read a) <;> simp [h, strict] at ok ⊢
  exact ⟨ok.1, ok.2.1⟩

theorem counts_eq {l c : ℕ} (hl : l < 4) (hc : c < newCT l) :
    (univ.filter fun a => Draw.accept l c (wide l) a).card = 2^112 * (hits * newNS l) ∧
    (univ.filter fun a => Draw.accept l c (strict l) a).card =
      2^112 * (hits * (data l).screened) := by
  simp only [wide_accept hl, strict_accept hl]
  exact ⟨Draw.covering_card hl hc, Draw.screened_card hl hc⟩

#print axioms zeros_eq
#print axioms strict_iff
#print axioms wide_accept
#print axioms strict_accept
#print axioms accepted
#print axioms counts_eq
end Uniform2752.CountScreen.Coverage
