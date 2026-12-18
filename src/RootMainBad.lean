import RootMainRun
import RootPrefixInv
namespace Short2755.Primary.RootGame.Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
    (P : Prm G D) (covered : List D → D → Prop)
    (mono : ∀ (a b : List D) (g : D), (∀ y ∈ a, y ∈ b) → covered a g → covered b g)
    (q L N : ℕ) (adv : Adv G Msg D)

def leave (b e : List D) (n : ℕ) : ℚ :=
  if N < n then 1 else
  2*(n:ℚ)*(if ∃ k < n, Xk covered (b.take q) e k then (1:ℚ)/n else 0)

theorem leaveNN (b e : List D) (n : ℕ) : 0 ≤ leave covered q N b e n := by
  unfold leave
  split
  · norm_num
  · split <;> positivity

include mono in
theorem point (b e : List D) (hb : b.length = L) (he : e.length = N)
    (t : St G Msg D) (ht : t ∈ support (run P adv q L (initSt b e))) :
    ind (detBad covered t.core) ≤ ind (seenMain covered (b++e) t) +
      ENNReal.ofReal (leave covered q N b e t.core.early.length : ℝ) := by
  by_cases h : detBad covered t.core
  · rw [ind_of h]
    by_cases big : N < t.core.early.length
    · rw [leave,if_pos big,Rat.cast_one,ENNReal.ofReal_one]
      exact le_add_self
    rw [←hb] at ht
    have ok : t.core.early.length ≤ e.length := by omega
    rcases prefixBad P b e q adv t ht covered mono ok h with a|a|a
    · rw [ind_of (show seenMain covered (b++e) t from .inl a)]
      exact le_self_add
    · rw [ind_of (show seenMain covered (b++e) t from .inr a)]
      exact le_self_add
    rw [leave,if_neg big,if_pos a]
    obtain ⟨k,hk,_⟩ := a
    have pos : 0 < (t.core.early.length:ℚ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
    rw [mul_assoc,mul_one_div,div_self pos.ne',mul_one]
    exact le_add_of_nonneg_of_le bot_le (by norm_num)
  rw [ind_of_not h]
  exact bot_le

include mono in
theorem perTape (b e : List D) (hb : b.length = L) (he : e.length = N)
    (x : ℚ) (lo : 0 ≤ x) (hi : x ≤ 1)
    (other : expectedValue P.oth (fun b => ind (b = true)) ≤ ENNReal.ofReal (x:ℝ))
    (target : Ycov P covered (b++e) ≤ ENNReal.ofReal (x:ℝ)) :
    expectedValue (run P adv q L (initSt b e)) (fun s => ind (detBad covered s.core)) ≤
    expectedValue (run P adv q L (initSt b e)) (fun s => ENNReal.ofReal
      ((1-(1-x)^q + leave covered q N b e s.core.early.length : ℚ):ℝ)) := by
  apply (expectedValue_mono_of_support (point P covered mono q L N adv b e hb he)).trans
  rw [expectedValue_add]
  apply (add_le_add (firstMain P covered (b++e) lo hi other target q L adv b e) le_rfl).trans
  have pos : 0 ≤ (1-(1-x)^q:ℚ) :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  simp only [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr pos)
    (Rat.cast_nonneg.mpr (leaveNN covered q N b e _)),expectedValue_add,ev_const]
  exact le_rfl
#print axioms perTape
end
end Short2755.Primary.RootGame.Counter92
