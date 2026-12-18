import RootPrefixRates
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 200000000
set_option maxRecDepth 30000
theorem sameM (s : Fin 14) (hs : 2 ≤ s.val) (a : Word) (d : ℕ) :
    digit s a d = digit 2 a d := by
  have h0 : s.val ≠ 0 := by omega
  have h1 : s.val ≠ 1 := by omega
  have h2 : ¬ s.val < 2 := by omega
  simp [digit,digitsOf,words,roundE,roundWt,ShrincsGolfCandidate.CodeW.caps,h0,h1,h2,s.isLt]

theorem matchM (s : Fin 14) (hs : 2 ≤ s.val) (a b : Word) :
    (∀ d : Depth s, digit s a d ≤ digit s b d) ↔ keyM a = keyM b := by
  have h : roundL s = 3 := by simp [roundL,not_lt.mpr hs,s.isLt]
  have aa := digitsM a
  have bb := digitsM b
  unfold keyM
  simp_rw [sameM s hs]
  constructor
  · intro k
    have h0 := k ⟨0,by omega⟩
    have h1 := k ⟨1,by omega⟩
    have h2 := k ⟨2,by omega⟩
    simp only at h0 h1 h2
    omega
  · intro e d
    have v : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by unfold Depth at d; omega
    rcases v with x|x|x <;> rw [x] <;> omega
theorem project {q : ℕ} (n : Fin q) (f : Word → ℚ) :
    umean (Fin q → Word) (fun m => f (m n)) = umean Word f := by
  have t := product (fun l a => if l=n then f a else 1)
  have e (l : Fin q) :
      umean Word (fun a => if l=n then f a else 1) = if l=n then umean Word f else 1 := by
    by_cases h : l=n <;> simp [h,umean_const]
  simp_rw [e] at t
  simpa using t

variable (i : Fin 31) (B : Fin (load i) → Path) (s : Fin 14) (p : Path) (n : Fin (load i))
def Solo :=
  let U := 16*2^layer i
  let r := physical U s
  ∀ d : Depth s, ¬clear U p B r d ∧
    ∀ l, endpoint U (B l) r d = endpoint U p r d ↔ l = n

theorem soloFraction (hs : 2 ≤ s.val) (h : Solo i B s p n) (m : Fin (load i) → Word) :
    fraction i B p s m = (mult (m n) : ℚ)/255 := by
  have e (a : Word) : localPass (16*2^layer i) p B s m a ↔ keyM (m n) = keyM a := by
    rw [byDepth,eq_comm,←matchM s hs]
    apply forall_congr'
    intro d
    simp only [testAt,(h d).1,(h d).2,false_or,exists_eq_left]
  unfold fraction passBit umean mult
  simp only [e,Word,Fintype.card_fin,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]

theorem soloRates (hs : 2 ≤ s.val) (h : Solo i B s p n) :
    one i B p s = 1/45 ∧ two i B p p s = 8571/255^3 := by
  unfold one two
  have hf : fraction i B p s = fun m => (mult (m n) : ℚ)/255 :=
    funext (soloFraction i B s p n hs h)
  rw [hf,project n (fun a => (mult a : ℚ)/255),
      project n (fun a => (mult a : ℚ)/255 * ((mult a : ℚ)/255))]
  have e (a : Word) : (mult a : ℚ)/255 * ((mult a : ℚ)/255) = ((mult a ^ 2 : ℕ) : ℚ)/255^2 := by
    push_cast; ring
  unfold umean
  simp only [e,←sum_div,←Nat.cast_sum,rates.1,rates.2,Word,Fintype.card_fin]
  norm_num
#print axioms soloRates
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
