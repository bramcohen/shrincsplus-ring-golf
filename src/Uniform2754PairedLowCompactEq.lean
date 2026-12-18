import Uniform2754PairedLowCompact
import Uniform2754PairedLowDigitTest
import Uniform2754PairedLowCompareEq
import Uniform2754PairedLowCompose
namespace Alias29.PairLite.Tape.P1.Compact
open FastRows Finset Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
theorem sixEq (s : ℕ) (G : Gain) (n : ℕ) :
    six s G n = forward s (flat G) (n*6) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul,six,ih]
    simp only [row6,forward]
    rw [flatAt 5 n G (by decide),flatAt 4 n G (by decide),flatAt 3 n G (by decide),
      flatAt 2 n G (by decide),flatAt 1 n G (by decide),show flat G (n*6)=G false 0 n from flatAt 0 n G (by decide)]
    norm_num [Nat.shiftLeft_eq,mul_comm 6 s,mul_comm 4 s,mul_comm 2 s,pow_mul]
    ring

theorem boundedSum (G : Gain) (n : ℕ) (h : ∀ j, j<n → flat G j ≤ 2^208) :
    acc (flat G) n ≤ n * 2^208 := by
  rw [seriesAcc]
  exact (sum_le_sum (fun j hj => h j (mem_range.mp hj))).trans_eq (by simp)

def Bounded (B : Rates) (q : ℕ) :=
  ∀ (w : Bool) f k x y z, f<3 → k≤q →
    (w=false → k<6 ∧ x<9 ∧ y<9 ∧ z<9) → B w f k x y z ≤ 2^208

def Coherent (C : Columns) :=
  ∀ (k x y z f : ℕ), k<6 → x<9 → y<9 → z<9 → f<3 →
    retained C k x y z = true → digit (C x y z) f k ≠ 0

theorem digitBound (v f k : ℕ) : digit v f k ≤ 2^208 :=
  (Nat.mod_lt _ (by decide : 0 < 2^208)).le

theorem layerBound (q : ℕ) (B : Rates) (C : Columns) (V : ℕ)
    (hc : Coherent C) : Bounded (layer q B C V) q := by
  rw [layer,memoEq,packed,memoEq]
  intro w f k x y z hf hk h
  unfold directOrWide
  split
  · simp only [carry, hf,hk,and_self,if_true]
    apply digitBound
  · rename_i fail
    simp at fail
    obtain ⟨hh,hx,hy,hz⟩ := h fail.1
    have nz := hc k x y z f hh hx hy hz hf fail.2
    simp [carry,lookup,hf,hh,hx,hy,hz,nz]
    have hb := digitBound (C x y z) f k
    omega

theorem codeBound (a t : ℕ) (ht : t<3) : Tape.code a (lift a t) < 9 := by
  unfold Tape.code lift
  split_ifs <;> omega

theorem gainBound {B : Rates} {q : ℕ} (h : Bounded B q) (f k x y d : ℕ)
    (hq : k+d≤q) (hx : x<9) (hy : y<9) :
    ∀ j, j<nr k d → flat (gain B false f (k+d) x y) j ≤ 2^208 := by
  intro j hj
  unfold nr at hj
  have hs : j/6 ≤ q := by omega
  let r := min 4 (k+d-j/6)
  let t := (j%6)/2
  have hr := codeBound r t (by unfold t; omega)
  have read (i : ℕ) (hi : i<3) :
      (if (false || decide (6 ≤ j/6)) then B true i (j/6) 0 0 0
        else B false i (j/6) (Tape.code r (lift r t)) x y) ≤ 2^208 := by
    split
    · exact h _ _ _ _ _ _ hi hs (by simp)
    · rename_i hn
      simp at hn
      exact h _ _ _ _ _ _ hi hs (fun _ => ⟨hn,hr,hx,hy⟩)
  have readGuard (i : ℕ) (hi : i<3) :
      guarded B (false || decide (6 ≤ j/6)) i (j/6) (Tape.code r (lift r t)) x y ≤ 2^208 := by
    by_cases e : i=1
    · rw [guarded,if_pos e]
      exact max_le (read 0 (by decide)) (read 1 (by decide))
    · rw [guarded,if_neg e]
      exact read i hi
  unfold flat gain
  dsimp only
  apply readGuard
  split_ifs <;> omega


theorem coherentOfCheck {C : Columns} (h : coherentCheck C = true) : Coherent C := by
  intro k x y z f hk hx hy hz hf hr
  have a := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  have b := List.all_eq_true.mp a y (List.mem_range.mpr hy)
  have c := List.all_eq_true.mp b z (List.mem_range.mpr hz)
  have d := List.all_eq_true.mp c k (List.mem_range.mpr hk)
  rw [if_pos hr] at d
  exact of_decide_eq_true (List.all_eq_true.mp d f (List.mem_range.mpr hf))

variable {T : Data} {q D b Q DD : ℕ} {B : Rates}

theorem lowEq (v : Verified b Q DD T) (hd : D ≤ DD) (h : b≠10 → Bounded B q)
    (f k x y d e : ℕ) :
    lowPay T q D b B f k x y d e = charge registered 16 b B false false f k x y d e := by
  by_cases a : k<6 ∧ d<D ∧ k+d≤q ∧ x<9 ∧ y<9
  · have eq := v.1 ⟨k,a.1⟩ ⟨d,by omega⟩ (decide (f=2))
    let g := gain B false (if f=2 then 1 else f) (k+d) x y
    let c := capital registered 16 b k d false (decide (f=2))
    have share := sharingEq registered registered_ok 16 b B false false f k x y d e
    simp only [sharing,canonEq] at share
    simp only [lowPay,if_pos a,canonEq,sixEq,eq]
    by_cases z : c=0
    · unfold c at z
      simp only [z,if_true] at share ⊢
      exact share
    unfold c at z
    simp only [if_neg z] at share ⊢
    by_cases p : c * (if b=10 then acc (flat g) (nr k d) else nr k d * 2^208) < 2^stride k d
    · have p' : c * acc (flat g) (nr k d) < 2^stride k d := by
        by_cases e10 : b=10
        · simpa only [if_pos e10] using p
        rw [if_neg e10] at p
        exact lt_of_le_of_lt (Nat.mul_le_mul_left c (boundedSum _ _
          (gainBound (h e10) _ _ _ _ _ a.2.2.1 a.2.2.2.1 a.2.2.2.2))) p
      rw [if_pos p'] at share
      rw [if_pos p]
      exact share
    rw [if_neg p,sharedGain]
    rfl
  simp only [lowPay,if_neg a]
  exact sharingEq registered registered_ok _ _ _ _ _ _ _ _ _ _ _

theorem highLe (v : Verified b Q DD T) (hq : q ≤ Q) (B : Rates) (f k d : ℕ) :
    tailCost registered 16 b B f k d ≤ highPay T q b B f k d := by
  have eq : peak (sharing registered 16 b B false true f k 0 0 d) d =
      tailCost registered 16 b B f k d := by
    rw [tailCost,funext (sharingEq registered registered_ok 16 b B false true f k 0 0 d)]
  simp only [highPay,canonEq,eq]
  split
  · exact le_rfl
  have h := v.2.1 ⟨k,by omega⟩ ⟨d,by omega⟩ (decide (f=2)) (by simp;omega) (by simp;omega)
  have p := matrixProof 16 b k d (decide (f=2)) _ _ h
  by_cases cap : (T.high k d (decide (f=2))).1 * acc (flat (gain B true (if f=2 then 1 else f)
      (k+d) 0 0)) (nr k d) < 2^stride k d
  · rw [if_pos cap]
    exact packedBound 16 b k d f B p.2 p.1.1 p.1.2 cap
  rw [if_neg cap]

theorem wideEq (v : Verified b Q DD T) (hq : q ≤ Q) (B : Rates) (f k d : ℕ) :
    widePay T q b B f k d = charge registered 16 b B true true f k 0 0 d 0 := by
  rw [← sharingEq registered registered_ok]
  by_cases h : q<k+d
  · simp only [widePay,if_pos h]
  have eq := v.2.2 ⟨k,by omega⟩ ⟨d,by omega⟩ (decide (f=2)) (by simp;omega)
  simp only [widePay,if_neg h,eq,sharing,canonEq,sixEq,nr,stride,Nat.mul_zero,zero_add]

theorem stageLe (v : Verified b Q DD T) (hq : q ≤ Q) (hd : D ≤ DD)
    (h : b≠10 → Bounded B q) :
    Below (step registered 16 b q D B) (stage T q D b B) := by
  apply envelope 16 b q D B _ (highPay T q b B)
  · exact fun f k d _ _ => highLe v hq B f k d
  · intro f k x y z
    simp only [stage,memoEq,if_true,wideEq v hq,broad]
  intro f k x y z
  simp only [stage,memoEq,Bool.false_eq_true,if_false,canonEq,funext (lowEq v hd h _ _ _ _ _)]
#print axioms stageLe
end Alias29.PairLite.Tape.P1.Compact
