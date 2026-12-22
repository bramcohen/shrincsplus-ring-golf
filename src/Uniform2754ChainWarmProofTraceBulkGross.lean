import Uniform2754ChainWarmProofTraceBulkLayer
import Uniform2754ChainWarmProofTraceStreamSupport

namespace WarmCore.Intake.Light.Bulk
open Token
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

def arm (q k i F : Nat) (w : Occupancy) :=
  layer q (k+i) (fun g c G C => w k i g c F G C)

theorem acc_two (f : Nat → Nat) : accumulate f 2 = f 0 + f 1 := by
  simp only [accumulate,Nat.zero_add]

theorem gross_arms (w : Occupancy) (q k : Nat) :
    gross w q k = accumulate (fun i => arm q k i 0 w + arm q k i 1 w) (q-k+1) := by
  simp only [gross,arm,layer,acc_two,acc_plus,Nat.sub_sub]

def position (k i F : Nat) := if F = 1 then k+i+1+k else k

def words (q : Nat) (r : Bank) (a : Nat → Nat → Nat) (l : Nat) :=
  Flow.atNat l fun l => layer q l fun g c G C => a l (r l g c G C)

def good (q late : Nat) (r : Bank) :=
  decide (q ≤ 28 ∧ late ≤ high) &&
    (List.range (min q 9+1)).all fun l => validLayer q l (r l)

def keptArm (q late : Nat) (r : Bank) (k i F : Nat) :=
  if k+i ≤ 9 ∧ F ≤ i then
    digitAt (words q r (fun l => keep l late) (k+i)) (position k i F)
  else 0

def fullArm (q : Nat) (r : Bank) (k i F : Nat) :=
  if k+i ≤ 9 then digitAt (words q r (fun _ x => x) (k+i)) (position k i F) else 0

theorem pos_le (k i F : Nat) : position k i F ≤ k+i+(k+i)+1 := by
  unfold position; split <;> omega

theorem layer_zero (q l : Nat) : layer q l (fun _ _ _ _ => 0) = 0 := by
  unfold layer
  repeat' first | apply WarmCore.Intake.Light.Stream.accZero | intro
  rfl

theorem kept_eq (q late : Nat) (r : Bank) (k i F : Nat) (hi : k+i ≤ q)
    (ok : good q late r = true) :
    keptArm q late r k i F = arm q k i F (eligible (clip late r)) := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  unfold keptArm arm
  split
  next h =>
    have b := ok.2 (k+i) (by omega)
    simp only [words,Flow.atNat_eq]
    rw [layer_read q (k+i) (r (k+i)) _ ok.1.1 b h.1 (pos_le k i F)
      (keep (k+i) late) (fun x j => by rw [keep,and_digit]; exact Nat.and_le_left)]
    simp only [validLayer,List.all_eq_true,List.mem_range] at b
    unfold layer
    apply acc_congr; intro g hg
    apply acc_congr; intro c hc
    apply acc_congr; intro G hG
    apply acc_congr; intro C hC
    dsimp only
    rw [keep_eq _ _ _ _ h.1 (pos_le k i F) ok.1.2 (b g hg c hc G hG C hC)]
    simp only [eligible,clip,if_neg (show ¬ i<F by omega),if_neg (show ¬9<k+i by omega)]
    rfl
  next h =>
    by_cases he : i < F
    · simp only [eligible,if_pos he,layer_zero]
    simp only [eligible,if_neg he,clip,if_pos (show 9<k+i by omega),layer_zero]

theorem layer_add (q l : Nat) (a b : Layer) :
    layer q l a + layer q l b = layer q l (fun g c G C => a g c G C + b g c G C) := by
  simp only [layer,acc_plus]

theorem full_eq (q late : Nat) (r : Bank) (k i F : Nat) (hi : k+i ≤ q)
    (ok : good q late r = true) :
    fullArm q r k i F = arm q k i F (reject (clip late r) r) + keptArm q late r k i F := by
  rw [kept_eq _ _ _ _ _ _ hi ok]
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  unfold fullArm arm
  rw [layer_add]
  split
  next h =>
    simp only [words,Flow.atNat_eq]
    rw [layer_read q (k+i) (r (k+i)) _ ok.1.1 (ok.2 _ (by omega)) h (pos_le k i F)
      (fun x => x) (fun _ _ => Nat.le_refl _)]
    apply congrArg (layer q (k+i))
    funext g c G C
    change read r k i g c F G C = _
    simp only [reject,eligible,clip,if_neg (show ¬9<k+i by omega),h,true_and,Flow.trim]
    split <;> by_cases hf : i < F <;> by_cases hz : read r k i g c F G C = 0 <;> simp [hf,hz]
  next h =>
    simp only [reject,eligible,clip,h,false_and,if_false,if_pos (show 9<k+i by omega),
      ite_self,Nat.zero_add,layer_zero]

def kept (q late : Nat) (r : Bank) (k : Nat) :=
  accumulate (fun i => keptArm q late r k i 0 + keptArm q late r k i 1) (q-k+1)

def full (q : Nat) (r : Bank) (k : Nat) :=
  accumulate (fun i => fullArm q r k i 0 + fullArm q r k i 1) (q-k+1)

theorem kept_ok (q late : Nat) (r : Bank) (ok : good q late r = true) (k : Nat) (hk : k ≤ q) :
    kept q late r k = gross (eligible (clip late r)) q k := by
  rw [kept,gross_arms]
  apply acc_congr
  intro i hi
  rw [kept_eq q late r k i 0 (by omega) ok,kept_eq q late r k i 1 (by omega) ok]

theorem full_ok (q late : Nat) (r : Bank) (ok : good q late r = true) (k : Nat) (hk : k ≤ q) :
    full q r k = gross (reject (clip late r) r) q k + kept q late r k := by
  rw [full,gross_arms,kept,←acc_plus]
  apply acc_congr
  intro i hi
  rw [full_eq q late r k i 0 (by omega) ok,full_eq q late r k i 1 (by omega) ok]
  omega

def compareGross (q late : Nat) (r : Bank) (fine closed : List Nat) :=
  good q late r &&
    decide ((List.range (q+1)).map (kept q late r) = fine) &&
    decide ((List.range (q+1)).map (fun k => full q r k - kept q late r k) = closed)

theorem gross_ok {q late : Nat} {r : Bank} {fine closed : List Nat}
    (ok : compareGross q late r fine closed = true) :
    (List.range (q+1)).map (gross (eligible (clip late r)) q) = fine ∧
    (List.range (q+1)).map (gross (reject (clip late r) r) q) = closed := by
  simp only [compareGross,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [←ok.1.2,←ok.2]
  constructor
  · apply List.map_congr_left
    intro k hk
    exact (kept_ok q late r ok.1.1 k (Nat.le_of_lt_succ (List.mem_range.mp hk))).symm
  apply List.map_congr_left
  intro k hk
  rw [full_ok q late r ok.1.1 k (Nat.le_of_lt_succ (List.mem_range.mp hk)),Nat.add_sub_cancel]

#print axioms gross_ok

open _root_.WarmCore.Intake.Light.Stream

theorem patch_words (q : Nat) (raw r : Bank) (a : Nat → Nat → Nat) (l : Nat)
    (hl : l ≤ 9) (hq : l ≤ q) :
    words q (patch q raw r) a l = words q r a l := by
  simp only [words,Flow.atNat_eq,layer]
  apply acc_congr; intro g hg
  apply acc_congr; intro c hc
  apply acc_congr; intro G hG
  apply acc_congr; intro C hC
  simp only [patch,if_pos (show l < 10 ∧ l+g+c ≤ q ∧ G ≤ min g 1 ∧ C ≤ min c 1 by omega)]

/-- Every cell used by the two gross totals lies inside the checked cache.
The raw rank outside this region is irrelevant to both totals. -/
theorem patch_gross {q late : Nat} {raw r : Bank} {fine closed : List Nat}
    (ok : compareGross q late r fine closed = true) :
    compareGross q late (patch q raw r) fine closed = true := by
  simp only [compareGross,Bool.and_eq_true,decide_eq_true_eq,good,validLayer,
    List.all_eq_true,List.mem_range] at ok ⊢
  have t (k : Nat) (hk : k ∈ List.range (q+1)) :
      kept q late (patch q raw r) k = kept q late r k ∧
      full q (patch q raw r) k = full q r k := by
    rw [List.mem_range] at hk
    constructor <;> simp only [kept,full] <;> apply acc_congr <;> intro i hi
    all_goals
      by_cases h : k+i ≤ 9
      · simp only [keptArm,fullArm,patch_words q raw r _ (k+i) h (by omega)]
      · simp only [keptArm,fullArm,h,false_and,if_false]
  refine ⟨⟨⟨ok.1.1.1,?_⟩,?_⟩,?_⟩
  · intro l hl g hg c hc G hG C hC
    unfold patch
    rw [if_pos (by omega)]
    exact ok.1.1.2 l hl g hg c hc G hG C hC
  · rw [←ok.1.2]
    exact List.map_congr_left (fun k hk => (t k hk).1)
  · rw [←ok.2]
    apply List.map_congr_left
    intro k hk
    rw [(t k hk).1,(t k hk).2]

#print axioms patch_gross
end WarmCore.Intake.Light.Bulk
