import Uniform2754OrderedStartKeys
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



def remaining (s : ℕ) (t : Tape) : Tail s := fun i => t ⟨i.val,by omega⟩

theorem byTail (hi : s ≤ 46) (F : Tail s → ℚ) :
    (∑ t : Tape, F (remaining s t)) = 2^s * ∑ a, F a := by
  rw [←sum_fiberwise (s:=univ) (g:=remaining s),mul_sum]
  apply sum_congr rfl
  intro a _
  let make := fun b : Fin s → Bool => Density.assemble (s:=s) (0,a) b
  have eq : univ.filter (fun t => remaining s t = a) = univ.image make := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro ht
      refine ⟨Density.history hi (0,t),?_⟩
      unfold make
      rw [←ht]
      exact congrArg Prod.snd (Density.restoreKey hi (0,t))
    rintro ⟨b,rfl⟩
    exact congrArg Prod.snd (Density.keyRestore (s:=s) (0,a) b)
  have left : Function.LeftInverse (fun t => Density.history hi (0,t)) make :=
    fun b => Density.historyRestore hi (s:=s) (0,a) b
  have inj := left.injective
  have c : ((univ.filter (fun t => remaining s t = a)).card : ℚ) = 2^s := by
    rw [eq,card_image_of_injective _ inj]
    simp
  rw [←c,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun t ht => congrArg F (mem_filter.mp ht).2

theorem fullRelative (hi : s ≤ 46) (S : Fin n → Finset Seed) (R : Finset (Fin n))
    (z : Tape → Site) (G : Tail s → Relative s R → ℚ) :
    (∑ t : Tape, ∑ v ∈ Fintype.piFinset (Density.expand S R),
      G (remaining s t) (readKey s R (z t) v)) =
      inactive S R * ((2:ℚ)^s)^R.card * 2^s * ∑ a, ∑ r, G a r := by
  have idle : inactive (Density.expand S R) R = inactive S R := by
    apply prod_congr rfl
    intro i hi
    simp only [Density.expand,if_neg (mem_sdiff.mp hi).2]
  have coeff (x : Site) (a : Relative s R) :
      coefficient (Density.expand S R) R x a = ((2:ℚ)^s)^R.card := by
    rw [←prod_const]
    apply prod_congr rfl
    intro i h
    simp only [Density.expand,if_pos h,Density.fullFiber hi,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [byRelative,idle,coeff,←mul_sum]
  rw [byTail hi (fun a => ∑ r, G a r)]
  simp only [mul_assoc]

#print axioms Seeds.fullRelative
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
