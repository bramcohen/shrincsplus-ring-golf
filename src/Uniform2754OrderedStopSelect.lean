import Uniform2754OrderedStopInput
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Contacts Batch Paths Finset Reentry.Partial Reentry.Partial.Flex Reentry.Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

namespace Stopping
variable {g d : ℕ} {a w : Path} {X I : Type} [Fintype I] [DecidableEq I]

open PhysicalRanks

def pick (i : I) (G d : ℕ) (k : Bundle8 I) := decide (exit G (k.2.1 i) = d)

theorem selected_exit {p : X → Path} {S : I → Finset X}
    {R : Ranks I} {g : I → Status} (i : I) {G : ℕ} (hg : G ≤ 8) (hd : d ≤ G) (on : (g i).live=true)
    (force : ∀ x ∈ S i,trace G d (p x) w)
    (t : Reentry.Partial.Whole I) (b : PhysicalRanks.Column) (a : I → X × PhysicalRanks.Column)
    (v : Flex.valid w R g t) (ha : a ∈ t.winning p w S b) :
    pick i G d (tag8 t) = true := by
  have mem := Fintype.mem_piFinset.mp (mem_filter.mp ha).1 i
  have q : (a i).1 ∈ Reentry.Partial.pool p w (S i) (t.run i) := by
    rw [Reentry.Partial.Whole.space] at mem
    split at mem
    · exact (mem_filter.mp (mem_product.mp mem).1).1
    have fit := v.2.1.1 i
    have none : t.marks i = Option.none := by
      cases e : t.marks i with
      | none => rfl
      | some z =>
        have eq := fit.2.1
        rw [(fit.2.2 z e).1,on] at eq
        contradiction
    rw [none,Reentry.Partial.bandBox] at mem
    exact (mem_product.mp mem).1
  obtain ⟨h,m⟩ := mem_filter.mp q
  apply decide_eq_true
  change exit G (t.run i) = d
  have c := (v.2.1.1 i).2.1.trans on
  cases e : t.run i with
  | initial j =>
    rw [e] at m
    exact hit_exit hg hd (force _ h) m
  | _ =>
    rw [e] at c
    simp [Run.atSlot,Reentry.Event.central] at c <;>
      split_ifs at c <;> simp at c <;> omega

theorem exit_table (P : I → X → Path) (U : I → Finset X)
    (g : I → Status) (W : I → Bool → ℚ) (h : ∀ i, Input (P i) w (U i) (g i) (W i))
    (i : I) {G : ℕ} (hg : G ≤ 8) (hd : d ≤ G) (on : (g i).live=true)
    (force : ∀ x ∈ U i,trace G d (P i x) w) :
    (∑ a ∈ Fintype.piFinset U, avg (finalMean w (fun i => P i (a i)))) ≤
      avg (selectedPay (pick i G d) true W g) := by
  have b := selectedMean (pick i G d) true (fun j => taggedInput j P (U j) _ _ (h j))
    (fun _ => selected_exit i hg hd on (by
      intro a ha
      obtain ⟨y,m,rfl⟩ := mem_map.mp ha
      exact force _ m))
  refine le_trans (le_of_eq ?_) b
  refine sum_bij' (fun y _ i => (i,y i)) (fun z _ i => (z i).2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    exact Fintype.mem_piFinset.mpr fun i => mem_map.mpr ⟨y i,Fintype.mem_piFinset.mp hy i,rfl⟩
  · intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨a,m,q⟩ := mem_map.mp (Fintype.mem_piFinset.mp hz i)
    rw [←q]
    exact m
  · exact fun _ _ => rfl
  intro z hz
  funext i
  obtain ⟨a,m,q⟩ := mem_map.mp (Fintype.mem_piFinset.mp hz i)
  change (i,(z i).2)=z i
  rw [←q]
  rfl


theorem total (i : I) (G : ℕ) (W : I → Bool → ℚ) (s : I → Status) :
    ∑ d ∈ range (G+1), avg (selectedPay (pick i G d) true W s) =
      Flex.amount W s table8 := by
  rw [←compute,meanPay]
  simp only [avg,←sum_div]
  apply congrArg (fun q : ℚ => q / _)
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  unfold selectedPay sumPay
  simp only [sum_filter,pick,decide_eq_true_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  have hit : exit G (k.2.1 i) ∈ range (G+1) := by
    rw [mem_range]
    cases k.2.1 i <;> simp [exit]
  simp [hit]

def extra (C : ℚ) (W : I → Bool → ℚ) (i : Option I) (_b : Bool) : ℚ :=
  i.elim C (fun j => W j _b)

theorem scaled (C : ℚ) (W : I → Bool → ℚ) (s : Option I → Status) :
    avg (selectedPay (pick none g d) true (extra C W) s) =
      C * avg (selectedPay (pick none g d) true (extra 1 W) s) := by
  rw [←avgTimes]
  apply congrArg avg
  funext R
  unfold selectedPay
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [Flex.pay,Fintype.prod_option,extra,Option.elim]
  ring

#print axioms scaled
#print axioms total
#print axioms exit_table
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
