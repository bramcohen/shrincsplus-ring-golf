import Uniform2754OrderedStartRelative
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}



abbrev Tail (s : ℕ) := Fin (46-s) → Bool

abbrev Relative (s : ℕ) (R : Finset (Fin n)) := R → Density.Key s

def shiftKey (z : Site) (a : Density.Key s) : Density.Key s := (z + a.1,a.2)

def extendKey (R : Finset (Fin n)) (a : Relative s R) (i : Fin n) : Density.Key s :=
  if h : i ∈ R then a ⟨i,h⟩ else (0,fun _ => false)

def readKey (s : ℕ) (R : Finset (Fin n)) (z : Site) (v : Fin n → Seed) : Relative s R :=
  fun i => ((Density.key s (v i)).1 - z,(Density.key s (v i)).2)

def inactive (S : Fin n → Finset Seed) (R : Finset (Fin n)) : ℚ :=
  ∏ i ∈ univ \ R, ((S i).card : ℚ)

def coefficient (S : Fin n → Finset Seed) (R : Finset (Fin n)) (z : Site)
    (a : Relative s R) : ℚ :=
  ∏ i ∈ R, ((Density.fiber (S i) (shiftKey z (extendKey R a i))).card : ℚ)

theorem ownerCount (S : Fin n → Finset Seed) (R : Finset (Fin n)) (z : Site)
    (a : Relative s R) :
    (((Fintype.piFinset S).filter fun v => readKey s R z v = a).card : ℚ) =
      inactive S R * coefficient S R z a := by
  let V := fun i => if i ∈ R then Density.fiber (S i) (shiftKey z (extendKey R a i)) else S i
  have eq : ((Fintype.piFinset S).filter fun v => readKey s R z v = a) =
      Fintype.piFinset V := by
    ext v
    simp only [mem_filter,Fintype.mem_piFinset]
    constructor
    · rintro ⟨u,k⟩ i
      unfold V
      split
      next hi =>
        refine mem_filter.mpr ⟨u i,?_⟩
        rw [extendKey,dif_pos hi,←k]
        simp [readKey,shiftKey,add_sub_cancel]
      exact u i
    intro h
    constructor
    · intro i
      have m := h i
      unfold V at m
      split at m
      · exact (mem_filter.mp m).1
      exact m
    funext i
    have m := h i
    rw [show V i = Density.fiber (S i) (shiftKey z (a i)) by
      simp only [V,if_pos i.property,extendKey,dif_pos i.property]] at m
    simp only [readKey,(mem_filter.mp m).2,shiftKey,add_sub_cancel_left,Prod.mk.eta]
  rw [eq,Fintype.card_piFinset,Nat.cast_prod,
    ←prod_sdiff (f := fun i => ((V i).card : ℚ)) (subset_univ R)]
  unfold inactive coefficient
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp only [V,if_neg (mem_sdiff.mp hi).2]
  apply prod_congr rfl
  intro i hi
  simp only [V,if_pos hi]

theorem byRelative (S : Fin n → Finset Seed) (R : Finset (Fin n)) (z : Site)
    (G : Relative s R → ℚ) :
    (∑ v ∈ Fintype.piFinset S, G (readKey s R z v)) =
      inactive S R * ∑ a, coefficient S R z a * G a := by
  rw [←sum_fiberwise (s:=Fintype.piFinset S) (g:=readKey s R z),mul_sum]
  apply sum_congr rfl
  intro a _
  rw [←mul_assoc,←ownerCount,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun v hv => congrArg G (mem_filter.mp hv).2

#print axioms Seeds.byRelative
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
