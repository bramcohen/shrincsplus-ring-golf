import Uniform2754ChainWarmProofTraceBulkSelect
import Uniform2754ChainWarmProofTraceBulkMat
namespace WarmCore.Intake.Light.Bulk
open Token
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

abbrev Layer := Nat → Nat → Nat → Nat → Nat

def layer (q l : Nat) (f : Layer) :=
  accumulate (fun g => accumulate (fun c => accumulate (fun G =>
    accumulate (fun C => f g c G C) (min c 1+1)) (min g 1+1)) (q-l-g+1)) (q-l+1)

def validLayer (q l : Nat) (f : Layer) :=
  (List.range (q-l+1)).all fun g => (List.range (q-l-g+1)).all fun c =>
  (List.range (min g 1+1)).all fun G => (List.range (min c 1+1)).all fun C =>
    bounded l (f g c G C)

theorem accPlace (n N b j : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → Place j (f i) (g i) b) (hn : n ≤ N) :
    Place j (accumulate f n) (accumulate g n) (N*b) := by
  suffices a : Place j (accumulate f n) (accumulate g n) (n*b) by
    obtain ⟨hd,r,k,hx,hr⟩ := a
    have e := Nat.mul_le_mul_right b hn
    exact ⟨Nat.le_trans hd e,r,k,hx,Nat.le_trans hr (Nat.mul_le_mul_right _ e)⟩
  clear hn
  induction n with
  | zero => rw [Nat.zero_mul]; exact Place.zero j
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

theorem layer_read (q l : Nat) (f : Layer) (j : Nat) (hq : q ≤ 28)
    (ok : validLayer q l f = true) (hl : l ≤ 9) (hj : j ≤ l+l+1)
    (a : Nat → Nat) (ha : ∀ x i, digitAt (a x) i ≤ digitAt x i) :
    digitAt (layer q l (fun g c G C => a (f g c G C))) j =
      layer q l (fun g c G C => digitAt (a (f g c G C)) j) := by
  simp only [validLayer,List.all_eq_true,List.mem_range] at ok
  apply Place.read (m := 29*(29*(2*(2*limit)))) _ (by decide +kernel)
  unfold layer
  apply accPlace _ _ _ _ _ _ _ (by omega)
  intro g hg
  apply accPlace _ _ _ _ _ _ _ (by omega)
  intro c hc
  apply accPlace _ _ _ _ _ _ _ (by omega)
  intro G hG
  apply accPlace _ _ _ _ _ _ _ (by omega)
  intro C hC
  exact bounded_digit _ _ _ fun i hi => Nat.lt_of_le_of_lt (ha _ i)
    (fee_lt _ _ _ hl (by omega) (ok g hg c hc G hG C hC))

theorem acc_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    accumulate f n = accumulate g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate,accumulate,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem acc_plus (f g : Nat → Nat) (n : Nat) :
    accumulate (fun i => f i+g i) n = accumulate f n + accumulate g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate,ih,accumulate,accumulate]; omega

#print axioms layer_read
end WarmCore.Intake.Light.Bulk
