import Uniform2754OrdinaryHistoryTimedWhole
import Uniform2754OrdinaryHistoryPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
def enough (j : ℕ) (m : Probe → Prop) :=
  j<44 ∧ ¬(∀ b,m (.early j b)) ∧
  (∀ i < j,∀ b,m (.early i b)) ∧
  (∀ i,j ≤ i → i<44 → ∀ ys : List Bool,ys.length=45-i → m (.later i ys)) ∧
  ∀ i,m (.last i)

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n)

theorem admittedDeep : enough j (collect k j r a) ↔ deepAt j k n a r := by
  constructor
  · rintro ⟨lt,miss,past,later,last⟩
    have lose := mt (earlySome k j r a le_rfl).mpr miss
    have old (i) (hi : i < j) := (earlySome k j r a hi.le).mp (past i hi)
    refine ⟨⟨?_,(Masks.splitGuard _ _).mpr last⟩,lt,fun e => lose (Or.inl e),
      fun e => lose (Or.inr e),old⟩
    intro i hi
    rcases lt_or_ge i j with l|l
    · exact prefixPass _ _ _ _ hi (old i l)
    exact (laterSome k j r a l hi).mp (later i l hi)
  rintro ⟨⟨valid,guard⟩,lt,d,p,old⟩
  refine ⟨lt,?_,fun i hi => (earlySome k j r a hi.le).mpr (old i hi),
    fun i l hi => (laterSome k j r a l hi).mpr (valid i hi),
    (Masks.splitGuard _ _).mp guard⟩
  intro h
  exact ((earlySome k j r a le_rfl).mp h).elim d p

variable {M : Type} [Fintype M] (f : Ticket → M) (g : M → Probe → Prop)

def freq (x : M) := massAt (fun (_ : Unit) (_ : Ticket) => 1) f () x

def folded (n : ℕ) (P : (Probe → Prop) → Prop) :=
  ∑ b : Fin n → M,(∏ h,freq f (b h)) * Masks.ind (P (fun u => ∃ h,g (b h) u))

theorem foldIdentity (P : (Probe → Prop) → Prop) :
    avg (fun a : Bucket n => Masks.ind (P (fun u => ∃ h,g (f (a h)) u))) = folded f g n P := by
  have e := disintegrate (fun (_ : Fin n) (_ : Ticket) => (1:ℚ)) f
    (fun b => Masks.ind (P (fun u => ∃ h,g (b h) u)))
  simp only [prod_const_one,one_mul] at e
  exact e

def probeOrdinary (n : ℕ) :=
  folded (report k j r) (fun m => m.val) n (enough j)

theorem expandOrdinary (n : ℕ) : occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun r => probeOrdinary k j r n) := by
  unfold probeOrdinary
  simp_rw [←foldIdentity]
  unfold occurrenceCost
  rw [avgTimes]
  apply congrArg (fun z => Load.unitCap k * z)
  simp_rw [←admittedDeep]
  unfold avg
  rw [←sum_div,←sum_div,sum_comm]
  exact div_right_comm _ _ _

variable {M : Type} [Fintype M] (f : Ticket → M) (g : M → Probe → Prop)
    (P : (Probe → Prop) → Prop)
def combineProbe (x y : Probe → Prop) := fun q => x q ∨ y q
def stage (n : ℕ) (x : Probe → Prop) :=
  folded f g n (fun z => P (combineProbe x z))

theorem atZero (x : Probe → Prop) :
    stage f g P 0 x = Masks.ind (P x) := by
  have e (b : Fin 0 → M) : combineProbe x (fun u => ∃ h,g (b h) u) = x := by
    funext u
    simp [combineProbe]
  unfold stage folded
  simp_rw [e]
  simp

theorem atNext (n : ℕ) (x : Probe → Prop) :
    stage f g P (n+1) x =
    ∑ m : M,freq f m*stage f g P n (combineProbe x (g m)) := by
  unfold stage folded
  rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => M),Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.exists_fin_succ,mul_assoc]
  have e (w : Probe → Prop) : combineProbe (combineProbe x (g m)) w =
      combineProbe x (fun q => g m q ∨ w q) := by
    funext q
    simp only [combineProbe,or_assoc]
  rw [e]

omit [Fintype M] in
theorem freqPos (m : M) : 0 ≤ freq f m := by
  unfold freq massAt avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  split <;> norm_num

theorem startStage (n : ℕ) : stage f g P n (fun _ => False) = folded f g n P := by
  unfold stage
  have e (z : Probe → Prop) : combineProbe (fun _ => False) z = z := by
    funext q
    simp [combineProbe]
  simp_rw [e]
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
