import Uniform2754HighSourceRollingRecurrence
import Uniform2754CarrierDerivative

/-! Physical one-pool lanes in the first and second rolls. The input
function can incorporate the menu group by vanishing outside it. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative
noncomputable section

def source (w : Block) (x b : ℕ) : Census := ⟨w.survivors,x,b,0,0⟩

def target (e : Bool) (w : Block) (x y : ℕ) : Census :=
  ⟨w.k,w.fresh+w.early,w.marks-w.early+x+(if e then y else 0),
    if e then 0 else y,0⟩

def rate (e : Bool) : ℚ := 1 / (if e then 256 else 512)

theorem route (e : Bool) (w : Block) (x b y j : ℕ) :
    advance e w (source w x b) (target e w x y) j 0 =
    if b=y+j ∧ w.returns ≤ j ∧ j-w.returns ≤ w.departures then
      localFee e w j else 0 := by
  have iff : (admissible w (source w x b) j 0 ∧
      changed e w (source w x b) j 0 = target e w x y) ↔
      (b=y+j ∧ w.returns ≤ j ∧ j-w.returns ≤ w.departures) := by
    cases e <;> simp [admissible,changed,source,target] <;> omega
  simp only [advance,iff,add_zero]

theorem lane_eq (e : Bool) (w : Block) (x b y : ℕ) :
    lane e w (source w x b) (target e w x y) =
    ∑ r ∈ range (w.departures+1),
      if b=y+(w.returns+r) then
        (rise y (w.returns+r) : ℚ) * localFee e w (w.returns+r) else 0 := by
  rw [lane]
  change (∑ j ∈ range (b+1), ∑ l ∈ range 1,
    reuse b 0 0 j l * advance e w (source w x b) (target e w x y) j l) = _
  simp only [sum_range_one,route]
  by_cases ok : y+w.returns ≤ b ∧ b ≤ y+w.returns+w.departures
  · let r := b-y-w.returns
    have eq : b=y+(w.returns+r) := by unfold r; omega
    rw [sum_eq_single_of_mem (w.returns+r) (by simp; omega),
      sum_eq_single_of_mem r (by simp; omega)]
    · rw [if_pos (by omega),if_pos eq,rise_choose,← eq]
      simp [reuse,phi,mul_comm]
    · intro t _ ne
      rw [if_neg (by omega)]
    · intro j _ ne
      rw [if_neg (by omega),mul_zero]
  · rw [sum_eq_zero, sum_eq_zero]
    · intro r hr
      simp only [mem_range] at hr
      rw [if_neg (by omega)]
    · intro j _
      rw [if_neg (by omega),mul_zero]

theorem physical (e : Bool) (w : Block) (x y H : ℕ) (p : ℕ → ℚ)
    (hp : ∀ b, H < b → p b = 0) :
    (∑ b ∈ range (H+1), p b * lane e w (source w x b) (target e w x y)) =
    w.rank * w.marker * diff w.returns (_root_.Uniform2754.CarrierDerivative.direct (rate e) w.departures p) y := by
  simp only [lane_eq,diff,_root_.Uniform2754.CarrierDerivative.direct,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_eq_single (y+(w.returns+r))]
  · rw [if_pos rfl,localFee,release,Nat.add_sub_cancel_left,rise_add,Nat.cast_mul,add_assoc y]
    unfold rate
    ring
  · intro b _ ne
    rw [if_neg ne,mul_zero]
  · intro miss
    rw [hp _ (by simp only [mem_range] at miss; omega),zero_mul]

def leftover (e : Bool) (w : Block) (x : ℕ) (z : Census) :=
  if e then z.b-(w.marks-w.early+x) else z.c

theorem recover (e : Bool) (w : Block) (x y : ℕ) :
    leftover e w x (target e w x y) = y := by
  cases e <;> simp [leftover,target]

theorem off (e : Bool) (w : Block) (i x b : ℕ) (z : Census)
    (miss : ¬(i=w.survivors ∧ z = target e w x (leftover e w x z))) :
    lane e w ⟨i,x,b,0,0⟩ z = 0 := by
  rw [lane]
  change (∑ j ∈ range (b+1), ∑ l ∈ range 1,
    reuse b 0 0 j l * advance e w ⟨i,x,b,0,0⟩ z j l) = _
  simp only [sum_range_one]
  refine sum_eq_zero fun j _ => ?_
  have ne : ¬ (admissible w ⟨i,x,b,0,0⟩ j 0 ∧ changed e w ⟨i,x,b,0,0⟩ j 0 = z) := by
    rintro ⟨ha,rfl⟩
    apply miss
    have eq : changed e w ⟨i,x,b,0,0⟩ j 0 = target e w x (b-j) := rfl
    rw [eq,recover]
    exact ⟨ha.1,rfl⟩
  rw [advance,if_neg ne,mul_zero]

def billed (e : Bool) (i x : ℕ) (p : ℕ → ℚ) (z : Census) (w : Block) :=
  let y := leftover e w x z
  if i=w.survivors ∧ z = target e w x y then
    w.rank * w.marker * diff w.returns (_root_.Uniform2754.CarrierDerivative.direct (rate e) w.departures p) y else 0

theorem billed_eq (e : Bool) (i x H : ℕ) (p : ℕ → ℚ) (z : Census) (w : Block)
    (hp : ∀ b, H < b → p b = 0) :
    (∑ b ∈ range (H+1), p b * lane e w ⟨i,x,b,0,0⟩ z) = billed e i x p z w := by
  unfold billed
  dsimp only
  split
  · rename_i hit
    rw [← physical e w x _ H p hp]
    exact sum_congr rfl fun b _ => by rw [hit.1,← hit.2]; rfl
  · rename_i miss
    exact sum_eq_zero fun b _ => by rw [off e w i x b z miss,mul_zero]

theorem menu (e : Bool) (i x H : ℕ) (p : ℕ → ℚ) (z : Census) (ws : List Block)
    (hp : ∀ b, H < b → p b = 0) :
    (∑ b ∈ range (H+1), p b * (ws.map (fun w => lane e w ⟨i,x,b,0,0⟩ z)).sum) =
      (ws.map (billed e i x p z)).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,ih,billed_eq e i x H p z w hp]

#print axioms menu
#print axioms physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
