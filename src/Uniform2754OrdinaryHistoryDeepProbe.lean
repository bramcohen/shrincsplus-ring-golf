import Uniform2754OrdinaryHistoryPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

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

#print axioms admittedDeep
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

#print axioms expandOrdinary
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

#print axioms atNext
#print axioms startStage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
