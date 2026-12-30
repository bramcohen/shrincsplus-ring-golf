import Uniform2752InteriorParamKey

/-! The split never reuses a numerical key. See InteriorSeeded2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.TariffKeys
open Uniform2752InteriorBandTariff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem copies (n w : ℕ) (ks : List ℕ) :
    number (List.replicate n w ++ ks) = number ks + n * 5^code w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change number ([w] ++ (List.replicate n w ++ ks)) = _
    rw [addNumber,ih,Nat.succ_mul]
    have one : number [w] = 5^code w := by simp [number,keyOf]
    rw [one]
    omega

theorem branchRange (f : ℕ → Terms → Terms) (left w b s : ℕ) (T : Terms)
    (init : Below T b)
    (child : ∀ n A, Below A (b+n*s) → Below (f n A) (b+n*s+s)) (n : ℕ) :
    Below ((List.range n).foldl (Loop.step f left w) (T,false)).1 (b+n*s) := by
  induction n with
  | zero => simpa using init
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.succ_mul,
      ← Nat.add_assoc]
    rw [Loop.step]
    split
    · exact ih.mono (Nat.le_add_right _ _)
    · exact child n _ ih

def Stage (K : Consts) (q fuel w cap : ℕ) :=
  ∀ T ks left, Below T (number ks) →
    Below (Uniform2752InteriorBandTariff.split K q fuel T ks left w) (number ks + cap)

theorem lastStage (K : Consts) (q : ℕ) : Stage K q 1 32 15625 := by
  intro T ks left init
  rw [Uniform2752InteriorBandTariff.split]
  split
  · exact init.insert (Nat.lt_add_of_pos_right (by decide)) _
  · rw [if_pos (by decide : 32 < 64)]
    exact leafKeys K q T ks left init

theorem liftStage {K : Consts} {q fuel w : ℕ} (large : 64 ≤ w)
    (prev : Stage K q fuel (w/2) (5^code w)) :
    Stage K q (fuel+1) w (5 * 5^code w) := by
  intro T ks left init
  rw [Uniform2752InteriorBandTariff.split]
  split
  · exact init.insert (Nat.lt_add_of_pos_right (by positivity)) _
  rw [if_neg (not_lt.mpr large)]
  let f := fun n A => Uniform2752InteriorBandTariff.split K q fuel A
    (List.replicate n w ++ ks) (left-n*w) (w/2)
  have child (n : ℕ) (A : Terms) (h : Below A (number ks + n * 5^code w)) :
      Below (f n A) (number ks + n * 5^code w + 5^code w) := by
    rw [← copies] at h ⊢
    exact prev _ _ _ h
  exact (branchRange f left w (number ks) (5^code w) T init child
    (1 + min (W w) (4-ks.length))).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

theorem allKeys (K : Consts) (q left : ℕ) :
    ((Uniform2752InteriorBandTariff.split K q 3 [] [] left 128).map ticketKey).Nodup := by
  have middle : Stage K q 2 64 (5^code 128) :=
    liftStage (w := 64) (by decide) (lastStage K q)
  have root := liftStage (w := 128) (by decide) middle
  exact (root [] [] left (by simp [Below])).1

#print axioms copies
#print axioms branchRange
#print axioms lastStage
#print axioms liftStage
#print axioms allKeys
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.TariffKeys
