import Uniform2754OrdinaryHistoryDeepProbe
import Uniform2754OrdinaryHistoryTimedWhole
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


abbrev Claims := Probe → Prop
variable {M : Type} [Fintype M] (f : Ticket → M)
theorem freqLaw (F : M → ℚ) :
    (∑ m : M, freq f m * F m) = avg (fun a => F (f a)) := by
  letI : DecidableEq M := Classical.typeDecidableEq M
  unfold freq massAt avg
  simp only [div_mul_eq_mul_div, sum_mul]
  rw [←sum_div,sum_comm]
  refine congrArg (fun x : ℚ => x/Fintype.card Ticket) (sum_congr rfl fun a _ => ?_)
  rw [sum_eq_single (f a)]
  · rw [if_pos rfl,one_mul]
  · intro m _ ne
    rw [if_neg (Ne.symm ne),zero_mul]
  · exact fun z => False.elim (z (mem_univ _))

variable (k : Fin 3) (j : ℕ) (r : Ticket)

def billFrom (x : Claims) (n : ℕ) :=
  stage (report k j r) (fun b => b.val) (enough j) n x

theorem billStep (x : Claims) (n : ℕ) :
    billFrom k j r x (n+1) =
    avg (fun a => billFrom k j r (combineProbe x (probe k j r a)) n) := by
  unfold billFrom
  rw [atNext,freqLaw]
  rfl

structure Ledger (k : Fin 3) (j : ℕ) (r : Ticket) (S : Type) where
  tag : Claims → S → Prop
  empty : S
  seed : tag (fun _ => False) empty
  quote : ℕ → S → ℚ
  stop : ∀ x s,tag x s → Masks.ind (enough j x) ≤ quote 0 s
  add : ∀ n x s,tag x s →
    ∃ next : Ticket → S,
      (∀ a,tag (combineProbe x (probe k j r a)) (next a)) ∧
      avg (fun a => quote n (next a)) ≤ quote (n+1) s

variable {S : Type} (L : Ledger k j r S)
theorem Ledger.safe (n : ℕ) (x : Claims) (s : S) (h : L.tag x s) :
    billFrom k j r x n ≤ L.quote n s := by
  induction n generalizing x s with
  | zero =>
    rw [billFrom,atZero]
    exact L.stop x s h
  | succ n ih =>
    obtain ⟨next,e,le⟩ := L.add n x s h
    rw [billStep]
    exact (avgMono (fun a => ih _ _ (e a))).trans le

theorem Ledger.sound (n : ℕ) : probeOrdinary k j r n ≤ L.quote n L.empty := by
  have b := Ledger.safe k j r L n _ _ L.seed
  rw [billFrom,startStage] at b
  exact b

#print axioms Ledger.sound
variable {S : Type}
abbrev Ledgers (S : Type) := ∀ k j r,Ledger k j r S

def ledgerPrice (L : Ledgers S) (j : Fin 44) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else if covers j then 0 else
    Load.unitCap k * avg (fun r => (L k j.val r).quote (i.val+1) (L k j.val r).empty)

theorem ledgerBound (L : Ledgers S) (j : Fin 44) :
    tableCost (remaining j) ≤ tableCost (ledgerPrice L j) := by
  apply tableMono
  intro k i
  unfold remaining ledgerPrice
  split_ifs <;> first | exact le_rfl | skip
  rw [expandOrdinary]
  exact mul_le_mul_of_nonneg_left (avgMono (fun r => Ledger.sound _ _ _ (L k j.val r) _)) (Load.capPos k)

def ledgerSum (L : Ledgers S) := ∑ j : Fin 44,tableCost (ledgerPrice L j)
theorem restLedger (L : Ledgers S) : tableCost otherLayers ≤ ledgerSum L := by
  rw [remainingSum]
  exact sum_le_sum (fun j _ => ledgerBound L j)

theorem ledger26 (choose : Guide) (L : Ledgers S) {x y : ℚ}
    (new : tableCost (keptLayers (timedComputed choose) 26) ≤ x/10^6)
    (rest : ledgerSum L ≤ y/10^6) :
    smallBill deepRate ≤ (x+y+123/1000)/10^6 :=
  timed26 choose new ((restLedger L).trans rest)

#print axioms ledger26
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
