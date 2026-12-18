import Uniform2754ChainRepairPhysicalMarkLe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid
variable {c : Account} {N : ℕ} {p : Lane} {u : Visit} {r : Run}

def returnRate (s : ℕ) (p : Lane) : ℚ :=
  if p=.centered ∨ p=.none then 1 else (1 / (2:ℚ)^(directLag (s+4))) * factor p

def runRate (s : ℕ) (r : Run) (p : Lane) : ℚ :=
  (1 / (2:ℚ)^(r.finalBit-r.first)) * returnRate s p

theorem runRateNN (s : ℕ) (r : Run) (p : Lane) : 0 ≤ runRate s r p := by
  unfold runRate returnRate
  have := factorNN p
  split <;> positivity

theorem repeatedLe {M : ℚ} (m : 0 ≤ M) {d : ℕ} (l : d ≤ s+4)
    (v : p ≠ .centered) :
    reserve N (.ordinary (.gone d M)) (s+4) p ≤ M * returnRate s p := by
  by_cases z : p=.none
  · simp [reserve,z,settle,fee,Credit.fee,returnRate]
  have basic : again d M ≤ M * (1/(2:ℚ)^(directLag (s+4))) := by
    rw [again,mul_one_div]
    apply div_le_div_of_nonneg_left m (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    unfold directLag;omega
  rw [reserve,if_neg z,returnRate,if_neg (not_or.mpr ⟨v,z⟩),←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right basic (factorNN _))
  by_cases e : p=.d
  · have age : far (.ordinary (.gone d M)) (earliest (s+4) p)=true := by
      apply decide_eq_true
      simp only [e,earliest,distant]
      omega
    rw [age,factor,if_pos e,mul_one_div]
    exact le_rfl
  rw [factor,if_neg e,mul_one,price]
  split
  · change again d M / 3 ≤ again d M
    have z : 0 ≤ again d M := by unfold again;positivity
    linarith
  exact le_rfl

theorem runAfter {M : ℚ} (m : 0 ≤ M) (v : r.valid) (k : r≠.dark)
    (eq : (r.atSlot 3).live=true ↔ p=.centered) :
    reserve N (.ordinary (Credit.done s r M)) (s+4) p ≤ M * runRate s r p := by
  have nn : 0 ≤ directMass r M := by unfold directMass;positivity
  rw [runRate,←mul_assoc,mul_one_div,Credit.done]
  split
  · rename_i a
    rw [eq.mp a,returnRate,if_pos (Or.inl rfl),mul_one]
    unfold reserve
    rw [if_neg (by decide : Lane.centered ≠ .none),price]
    split
    · rename_i e; exact False.elim (due e)
    exact le_rfl
  rename_i no
  have l : s+r.finalBit≤ s+4 := by have := Run.span v k;omega
  exact repeatedLe nn l (mt eq.mpr no)

theorem runLe (h : sound c) (v : r.valid) (k : r≠.dark) {vs : List Visit}
    (a : (view r vs).agrees p) :
    reserve N ((choose s c r vs).target s c) (s+4) p ≤
      reserve N c s ((view r vs).advances (decide (s=32)) p) * runRate s r p := by
  have f : (view r vs).finishes=(r.atSlot 3).live := by
    simp only [view,if_neg k]
    split_ifs <;> simp_all [Operation.finishes]
  simp only [choose,if_neg k,Act.target]
  refine (runAfter (priceNN h _) v k (by rw [←f];exact a.1)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (runRateNN ..)
  simp only [view,if_neg k]
  split_ifs <;> simp only [Operation.advances,reserve,reduceCtorEq,if_false] <;>
    apply priceLe h <;> simp [earliest]

#print axioms runLe
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

