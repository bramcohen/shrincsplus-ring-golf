import Uniform2754CompleteFactored
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

/-- Rows only need to be computed on the simplex cut out by the target
load. This also removes the truncation test from the inner release sum. -/
def releases (n d : ℕ) (U : Grid) (o r x y D g i : ℕ) :=
  ∑ t ∈ small (o-i), if CompletePolicy.penalty (r+t+y+D)=g then
    U ⟨i,r+t,x,y,D⟩ * releaseFactor n d i o t else 0

theorem release_eq (d : ℕ) (U : Grid) (o r x y D g i : ℕ)
    (fit : o+r+x+y+D ≤ n) (hi : i ≤ o) :
    xRow n d U o r x y D g i = releases n d U o r x y D g i := by
  let keep := (small n).filter (fun u => r ≤ u ∧ u-r ≤ o-i)
  trans ∑ u ∈ keep, xTerm n d U o r x y D g i u
  · symm
    apply sum_subset (filter_subset _ _)
    intro u hu no
    by_cases h : r ≤ u
    · have lt : o-i < u-r := lt_of_not_ge (fun a => no (mem_filter.mpr ⟨hu,h,a⟩))
      simp [xTerm,releaseFactor,Nat.choose_eq_zero_of_lt lt]
    simp [xTerm,h]
  symm
  refine sum_bij' (fun t _ => r+t) (fun u _ => u-r) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [small,keep,mem_filter,mem_range] at ht ⊢
    omega
  · intro u hu
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hu).2.2)
  · exact fun t _ => Nat.add_sub_cancel_left r t
  · exact fun u hu => Nat.add_sub_of_le (mem_filter.mp hu).2.1
  intro t ht
  have bound : i+(r+t)+x+y+D ≤ n := by have := mem_range.mp ht; omega
  simp [xTerm,bound]

def ranked (n d : ℕ) (U : Grid) (A : RankNumbers)
    (k f r x y D g : ℕ) (m : CarrierFinite.Mask) :=
  ∑ i ∈ small (k+f), releases n d U (k+f) r x y D g i * A d k f i m

theorem ranked_eq (d : ℕ) (U : Grid) (A : RankNumbers)
    (k f r x y D g : ℕ) (m : CarrierFinite.Mask) (fit : k+f+r+x+y+D ≤ n) :
    yRow n d U A k f r x y D g m = ranked n d U A k f r x y D g m := by
  have range_eq : (small n).filter (fun i => i ≤ k+f) = small (k+f) := by
    ext
    simp only [mem_filter,small,mem_range]
    omega
  rw [yRow,←sum_filter,range_eq,ranked]
  refine sum_congr rfl fun i hi => ?_
  rw [release_eq d U _ _ _ _ _ _ _ fit (Nat.le_of_lt_succ (mem_range.mp hi))]


def held (d : ℕ) (z : Rolling.Census) (x : ℕ) :=
  if d=32 then if z.c=0 then small (z.b-x) else ∅ else {z.c}

theorem held_axes (d : ℕ) (z : Rolling.Census) (x y D : ℕ) :
    axes d ⟨0,0,x,y,D⟩ z ↔ x ∈ small z.b ∧ y ∈ held d z x ∧ D=z.d := by
  by_cases h : d=32
  · by_cases c : z.c=0 <;> simp [axes,endCarry,held,small,h,c] <;> omega
  · simp [axes,endCarry,held,small,h]
    omega

theorem held_fit (d : ℕ) (z : Rolling.Census) (x y a r : ℕ)
    (hz : z.load ≤ n) (hx : x ∈ small z.b) (hy : y ∈ held d z x)
    (ha : a ≤ z.a) (hr : r ≤ a+lateMarks d ⟨0,0,x,y,z.d⟩ z) :
    openAt z a+r+x+y+z.d ≤ n := by
  have ok := (held_axes d z x y z.d).mpr ⟨hx,hy,rfl⟩
  unfold Rolling.Census.load at hz
  by_cases h : d=32 <;>
    simp [openAt,axes,endCarry,lateMarks,h] at ok hr ⊢ <;> omega

def narrow (n d : ℕ) (U : Grid) (A : RankNumbers) (B : SlotNumbers) (z : Rolling.Census) :=
  ∑ x ∈ small z.b, ∑ y ∈ held d z x, ∑ a ∈ small z.a,
    let j := a+lateMarks d ⟨0,0,x,y,z.d⟩ z
    ∑ r ∈ small j, ∑ g ∈ range 3, ∑ m ∈ CarrierFinite.masks,
      ranked n d U A z.centers (z.a-a) r x y z.d g m *
      B d (demandRep g) (openAt z a) j a r m

theorem narrow_eq (d : ℕ) (U : Grid) (A : RankNumbers) (B : SlotNumbers)
    (z : Rolling.Census) (hz : z.load ≤ n) :
    factored n d U A B z = narrow n d U A B z := by
  have load := hz
  unfold Rolling.Census.load at load
  have vanish (x y D a r : ℕ) (no : ¬ (x ∈ small z.b ∧ y ∈ held d z x ∧ D=z.d)) :
      xyRow n d U A B z x y D a r = 0 := by
    simp only [xyRow,held_axes,no,false_and,if_false]
  unfold factored narrow
  rw [←sum_subset (s₂:=small n) (s₁:=small z.b) (range_mono (show z.b+1 ≤ n+1 by omega))]
  · refine sum_congr rfl fun x hx => ?_
    have sub : held d z x ⊆ small n := by
      intro y hy
      have h := (held_axes d z x y z.d).mpr ⟨hx,hy,rfl⟩
      by_cases e : d=32 <;> simp [axes,endCarry,small,e] at h ⊢ <;> omega
    rw [←sum_subset sub]
    · refine sum_congr rfl fun y hy => ?_
      rw [sum_eq_single_of_mem z.d (show z.d ∈ small n from mem_range.mpr (by omega))]
      · refine sum_congr rfl fun a ha => ?_
        let j := a+lateMarks d ⟨0,0,x,y,z.d⟩ z
        have early : a ≤ z.a := Nat.le_of_lt_succ (mem_range.mp ha)
        have fit := held_fit d z x y a j hz hx hy early le_rfl
        have hj : j ≤ n := by omega
        have ax := (held_axes d z x y z.d).mpr ⟨hx,hy,rfl⟩
        rw [←sum_subset (s₂:=small n) (s₁:=small j) (range_mono (Nat.succ_le_succ hj))]
        · refine sum_congr rfl fun r hr => ?_
          have le : r ≤ j := Nat.le_of_lt_succ (mem_range.mp hr)
          unfold xyRow
          dsimp only
          rw [if_pos ⟨ax,le⟩]
          refine sum_congr rfl fun g _ => sum_congr rfl fun m _ => ?_
          rw [ranked_eq d U A _ _ _ _ _ _ _ m (held_fit d z x y a r hz hx hy early le)]
        intro r _ no
        exact if_neg fun h => no (mem_range.mpr (Nat.lt_succ_of_le h.2))
      intro D _ ne
      exact sum_eq_zero fun a _ => sum_eq_zero fun r _ => vanish _ _ _ _ _ (fun h => ne h.2.2)
    intro y _ no
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      vanish _ _ _ _ _ (fun h => no h.2.1)
  intro x _ no
  exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
    sum_eq_zero fun _ _ => vanish _ _ _ _ _ (fun h => no h.1)

#print axioms narrow_eq

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
