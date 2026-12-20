import Uniform2754HighSourceOrderedEventOrdPremiumPool

/-! Exact all-Direct and missing-day slices on the evaluator's helper grid.
The helper laws include the box mass, so even zero-mass boxes need no division. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (a : ℕ) (R : Finset (Fin 4))
    (H : Fin q → Ticket → Prop) (out : Ticket → RE)

def boxLaw (n : ℕ) (z : RE) : ℚ :=
  if h : n < q then probability (fun y => H ⟨n,h⟩ y ∧ out y = z) else 0

def absent (r : Res) : Finset ↥R :=
  univ.filter fun d => ¬ r d.val = true

def gridFee (S : Finset ↥R) (F : ℕ → ℚ) : ℚ :=
  ∑ m ∈ grid q, dp (boxLaw H out) q m * (Masks.ind (absent R m.1 = S) * F m.2)

theorem missing_acc (ho : ∀ y d, (out y).r d = true ↔ resolves k x y (a + d.val))
    (b : Bucket q) :
    missing k x a R b = absent R (OrderedChain.acc (fun i => out (b i))).1 := by
  ext d
  unfold missing absent
  rw [mem_filter,mem_filter,acc_fst]
  simp only [ho,blockDay]

theorem direct_grid (ho : ∀ y d, (out y).r d = true ↔ resolves k x y (a + d.val))
    (S : Finset ↥R) (F : ℕ → ℚ) :
    directSlice k x a R H (endValue out (fun e => F (countC e))) S =
      gridFee R H out S F := by
  let g := fun b : Bucket q => fun i => out (b i)
  let φ := fun m : Res × ℕ => Masks.ind (absent R m.1 = S) * F m.2
  have hv : (fun b : Bucket q =>
      Masks.ind (history H b ∧ missing k x a R b = S) *
        endValue out (fun e => F (countC e)) b) =
      fun b => Masks.ind (history H b) * φ (OrderedChain.acc (g b)) := by
    funext b
    rw [missing_acc k x a R out ho]
    simp only [φ,g,acc_snd,endValue,countC]
    by_cases hb : history H b <;> simp [Masks.ind,hb]
  unfold directSlice gridFee
  rw [hv,weighted_partition (history H) g (fun f => φ (OrderedChain.acc f)), ← dp_collapse (boxLaw H out) q φ]
  apply sum_congr rfl
  intro f _
  have h : probability (fun b => history H b ∧ g b = f) =
      probability (history (fibreBox H out f)) := by
    apply prob_congr
    intro b
    exact ⟨fun hg i => ⟨hg.1 i,congrFun hg.2 i⟩,
      fun hg => ⟨fun i => (hg i).1,funext fun i => (hg i).2⟩⟩
  rw [h,historyProb]
  congr 1
  apply prod_congr rfl
  intro i _
  simp only [boxLaw,dif_pos i.isLt]
  rfl

#print axioms direct_grid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
