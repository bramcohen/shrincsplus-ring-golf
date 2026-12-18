import Uniform2754OrdinaryHistoryProbeMixture
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Compare
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {A B : Type} {d n j : ℕ}
variable (s : Screen j) (view : Trace A B d → Claims)
def joint (x : Data A B d n) : Claims := fun q => ∃ i,view (x i) q
def required (b : Bool) (x : Data A B d n) :=
  ¬joint view x (.early j b) ∧ ∀ q ∈ s.U b,joint view x q
def screenedFee (x : Data A B d n) := ∑ b,Masks.ind (required s view b x)

theorem screenedPos (x : Data A B d n) : 0 ≤ screenedFee s view x := by
  apply sum_nonneg
  intro b _
  unfold Masks.ind
  split <;> norm_num

theorem covers {k : Fin 3} {r : Ticket} (f : Ticket → Trace A B d)
    (localMatch : ∀ a b q,q ∈ insert (.early j b) (s.U b) →
      (view (f a) q ↔ probe k j r a q))
    (a : Bucket n) (h : deepAt j k n a r) : 1 ≤ screenedFee s view (f ∘ a) := by
  have e := (admittedDeep k j r a).mpr h
  obtain ⟨b,miss,old⟩ := (whichLoss _ _ e.1).mp e
  have passed : required s view b (f ∘ a) := by
    constructor
    · rintro ⟨i,l⟩
      exact miss ⟨i,(localMatch (a i) b _ (mem_insert_self _ _)).mp l⟩
    intro q hq
    obtain ⟨i,w⟩ := old q (s.need _ _ hq)
    exact ⟨i,(localMatch (a i) b _ (mem_insert_of_mem hq)).mpr w⟩
  rw [screenedFee]
  refine le_trans ?_ (single_le_sum (f:=fun u => Masks.ind (required s view u (f ∘ a)))
    (fun _ _ => by unfold Masks.ind;split <;> norm_num) (mem_univ b))
  simp [Masks.ind,passed]

def silent (j : ℕ) (b : Bool) (T : Finset Probe) (w : Trace A B d) :=
  ¬view w (.early j b) ∧ ∀ q ∈ T,¬view w q

theorem signedFee (x : Data A B d n) (b : Bool) :
    Masks.ind (required s view b x) =
    ∑ T ∈ (s.U b).powerset,(-1:ℚ)^T.card * ∏ i,Masks.ind (silent view j b T (x i)) := by
  have h (T : Finset Probe) : (∏ i,Masks.ind (silent view j b T (x i))) =
      Masks.ind (¬joint view x (.early j b) ∧ ∀ q ∈ T,¬joint view x q) := by
    rw [←Masks.allProduct (fun i => silent view j b T (x i))]
    apply congrArg Masks.ind
    apply propext
    simp only [silent,joint,not_exists]
    exact ⟨fun l => ⟨fun i => (l i).1,fun q e i => (l i).2 q e⟩,
      fun l i => ⟨l.1 i,fun q e => l.2 q e i⟩⟩
  simp_rw [h]
  by_cases bad : joint view x (.early j b)
  · simp [required,bad,Masks.ind]
  let U := (s.U b).filter fun q => ¬joint view x q
  have e : U.powerset = (s.U b).powerset.filter (fun T => ∀ q ∈ T,¬joint view x q) := by
    ext T
    simp only [U,mem_powerset,mem_filter,subset_iff]
    grind
  have l : required s view b x ↔ U=∅ := by simp [required,bad,U,filter_eq_empty_iff]
  have g : (∏ _ ∈ U,(1+(-1:ℚ))) = ∑ T ∈ U.powerset,∏ _ ∈ T,(-1:ℚ) := prod_one_add U
  rw [e,sum_filter] at g
  simp only [prod_const] at g
  simp only [bad,not_false_eq_true,true_and,l,Masks.ind,mul_ite,mul_one,mul_zero,←g]
  by_cases z : U=∅
  · simp [z]
  simp [z,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr z))]

#print axioms covers
#print axioms signedFee
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
