import Uniform2754OrdinaryHistoryProbePoolGates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Cut GuardRank passed)
variable {J : Type} {w : Path} {ranks : Ranks J}
local instance poolBaseProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

def base (w : Path) (ranks : Ranks J) (B : Finset Probe) :=
  ((univ : Finset PhysicalRanks.Column).filter fun c =>
    ∀ i : Fin 4,Probe.last i ∈ B → ¬Masks.supplies
      ⟨w.site 44,c.1,c.2.1,ranks.column c⟩ (endAt w ranks.last) i).card

theorem baseEq (hc : ∀ c : PhysicalRanks.Column,ranks.column c=PhysicalRanks.word c.2.2.1)
    (w : Path) (m : ℕ) :
    base w ranks (guardMask m) = centerBase (endAt w ranks.last) m := by
  have h (i : Fin 4) : Probe.last i ∈ guardMask m ↔ i ∈ taken m := by
    simp [guardMask]
  have k (c : PhysicalRanks.Column) :
      maskCount (PhysicalRanks.realize (w.site 44) c) (endAt w ranks.last) m =
        if ∀ i : Fin 4,Probe.last i ∈ guardMask m → ¬Masks.supplies
          ⟨w.site 44,c.1,c.2.1,ranks.column c⟩ (endAt w ranks.last) i then (1:ℕ) else 0 := by
    unfold maskCount
    refine if_congr ?_ rfl rfl
    simp only [h,hc,PhysicalRanks.realize]
  change _ = ∑ c,maskCount (PhysicalRanks.realize (w.site 44) c) (endAt w ranks.last) m
  simp_rw [k]
  simp [base]

def guardValue (w : Path) (ranks : Ranks J) (U : Rim.Span) (n k : ℕ) (B : Finset Probe) : ℤ :=
  (base w ranks B:ℤ)^n * (Rim.five ranks w U B:ℤ)^k

def guardTerm (U : Rim.Span) (n k : ℕ) (g : GuardRank) (a b : ℕ) :=
  ((List.range 16).map fun m =>
    (-1:ℤ)^(((List.range 4).filter m.testBit).length) *
    (RimArithmetic.avoid g a b (fun u => [(u,1-u)]) m:ℤ)^n *
    (RimArithmetic.avoid g a b (RimArithmetic.positions (cutOf U)) m:ℤ)^k).sum

theorem signedInt (g : Finset Probe → ℤ) :
    (∑ Q ∈ guardSet.powerset,(-1:ℤ)^Q.card*g Q) =
      ((List.range 16).map fun m => (-1:ℤ)^(((List.range 4).filter m.testBit).length)
        * g (guardMask m)).sum := by
  have a : Function.Injective Probe.last := fun _ _ h => Probe.last.inj h
  have z : Set.InjOn taken ↑(range 16) := by
    apply injOn_of_card_image_eq
    rw [maskBij,card_powerset,card_range,card_univ,Fintype.card_fin]
    decide
  have n : ∀ m : Fin 16,(taken m.val).card=((List.range 4).filter m.val.testBit).length := by
    decide +kernel
  rw [guardSet,powerset_image,sum_image (image_injOn_powerset_of_injOn a.injOn),
    ←maskBij,sum_image z,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply sum_congr rfl
  intro m h
  rw [card_image_of_injective _ a,n ⟨m,mem_range.mp h⟩]
  rfl


theorem guardTotal (target : PhysicalRanks.Column → Path)
    (rho : PhysicalRanks.Column → Ranks J)
    (a : ∀ c,(target c).dir 44=c.1)
    (b : ∀ c,(target c).dir 45=c.2.1)
    (goal : ∀ c,(rho c).last=PhysicalRanks.word c.2.2.1)
    (hc : ∀ c d,(rho c).column d=PhysicalRanks.word d.2.2.1)
    (U : Rim.Span) (n k : ℕ) :
    (∑ c,∑ B ∈ guardSet.powerset,(-1:ℤ)^B.card *
      guardValue (target c) (rho c) U n k B) =
    RimArithmetic.sieve (cutOf U) n k := by
  have e (c : PhysicalRanks.Column) :
      (∑ B ∈ guardSet.powerset,(-1:ℤ)^B.card *
        guardValue (target c) (rho c) U n k B) =
        guardTerm U n k (profile c.2.2.1) c.1.toNat c.2.1.toNat := by
    have hg : HasRank (endAt (target c) (rho c).last) (profile c.2.2.1) := by
      rw [goal]
      exact wordProfile _ _ _ _
    rw [signedInt,guardTerm]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m _
    rw [guardValue,baseEq (hc c),centerBaseEq hg,fiveEq hg (hc c),a c,b c]
    simp only [endAt,a c,b c,mul_assoc]
  rw [columnSum _ _ e]
  simp only [RimArithmetic.sieve,guardTerm,nsmul_eq_mul]
#print axioms guardTotal
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
