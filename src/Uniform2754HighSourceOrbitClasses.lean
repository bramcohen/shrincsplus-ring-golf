import Uniform2754HighSourceOrbitBaseline
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill
open Finset Contacts Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable (k : Fin 3) (n i h : ℕ) (hh : h≤11)

def classOf (m : ℕ) : Fin 9 := ⟨min 8 (m-3),by exact Nat.lt_succ_of_le (min_le_left ..)⟩

def completeClass (i h : ℕ) (hh : h≤11) (j : Fin 9) : Occurrence :=
  fun k n b x => whole i h k n b x ∧ classOf (selected k n i h hh x b).length=j

theorem counted (x : Ticket) (b : Bucket n) (j : Fin 9)
    (e : completeClass i h hh j k n b x) :
    3 ≤ (selected k n i h hh x b).length ∧
    ((j.val < 8 → (selected k n i h hh x b).length = j.val+3) ∧
      (j.val = 8 → 11 ≤ (selected k n i h hh x b).length)) := by
  have len : 3 ≤ (selected k n i h hh x b).length := by
    rw [selected,dif_pos e.1]
    exact (physicalShapes k n i h x b e.1 hh).choose_spec.2.1
  have e' : min 8 ((selected k n i h hh x b).length-3)=j.val := congrArg Fin.val e.2
  omega

theorem classes (x : Ticket) (b : Bucket n) :
    Masks.ind (whole i h k n b x) =
      ∑ j,Masks.ind (completeClass i h hh j k n b x) := by
  by_cases e : whole i h k n b x
  · simp [completeClass,Masks.ind,e]
  simp [completeClass,Masks.ind,e]

theorem exactClasses :
    occurrenceCost (deepAt i) k n =
    (∑ j,occurrenceCost (completeClass i h hh j) k n)+occurrenceCost (partialAt i h) k n := by
  rw [partition k n i h]
  congr 1
  unfold occurrenceCost
  simp_rw [classes k n i h hh,avgSeries,mul_sum,avgSeries]

theorem three :
    occurrenceCost (completeClass i h hh 0) k n = occurrenceCost (selectedThree i h hh) k n := by
  unfold occurrenceCost
  have law (b : Bucket n) (x : Ticket) :
      completeClass i h hh 0 k n b x ↔ selectedThree i h hh k n b x := by
    constructor
    · intro e
      exact ⟨e.1,(counted k n i h hh x b _ e).2.1 (by decide)⟩
    intro e
    exact ⟨e.1,by rw [e.2];rfl⟩
  simp_rw [law]

theorem shortClass (hi : i<44) (j : Fin 9) (short : j.val < 8) :
    occurrenceCost (completeClass i h hh j) k n ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ templates h (j.val+3),roleQuote k y i n hi g) := by
  refine casesCost k n _ (fun _ => templates h (j.val+3))
    (fun y g b => ∃ f : Fin g.length ↪ Fin n, fixedRole k y i g f b)
    (fun y => roleQuote k y i n hi) ?_ (fun y g _ => roleCeiling k y i hi g)
  intro y b e
  have len := (counted k n i h hh y b _ e).2.1 short
  rw [selected,dif_pos e.1] at len
  obtain ⟨w,_,_⟩ := (physicalShapes k n i h y b e.1 hh).choose_spec
  have key := Cover.enumerated w hh
  rw [←len]
  exact ⟨_,List.mem_toFinset.mpr key,
    injectRoles k y i hh b ⟨e.1.1.2,fun t _ l => e.1.1.1.1 t l,e.1.1.1.2⟩ _ w (by omega)⟩
#print axioms exactClasses
#print axioms three
#print axioms shortClass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill
