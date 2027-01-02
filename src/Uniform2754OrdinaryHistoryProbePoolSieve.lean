import Uniform2754OrdinaryHistoryProbePoolLedger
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
section
variable {J : Type} {w : Path} {ranks : Ranks J}

local instance poolGatesProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

abbrev cutOf (U : Rim.Span) : Cut := (U false,U true)

def checks (w : Path) (u : Rim.StampKey w) (c : PhysicalRanks.Column)
    (g : GuardWord) (m : ℕ) :=
  maskCount (PhysicalRanks.realize (Rim.returnSite u c) c) (endAt w g) m

theorem checksEq (hc : ∀ c : PhysicalRanks.Column,ranks.column c=PhysicalRanks.word c.2.2.1)
    (m : ℕ) (u : Rim.StampKey w) :
    (Rim.blankCols ranks w u (guardMask m)).card =
      ∑ c,checks w u c ranks.last m := by
  have h (c : PhysicalRanks.Column) :
      checks w u c ranks.last m =
        if ∀ q ∈ guardMask m, ¬Rim.atGuard ranks w u c q then (1:ℕ) else 0 := by
    unfold checks maskCount
    refine if_congr ?_ rfl rfl
    rw [guardMask,forall_mem_image]
    simp only [Rim.atGuard,hc,PhysicalRanks.realize]
  simp_rw [h]
  simp [Rim.blankCols]

def openGate (U : Rim.Span) (u : Rim.StampKey w) (c : PhysicalRanks.Column)
    (g : GuardWord) (m : ℕ) :=
  if Rim.flagged U (w.site 44) (Rim.stamp u-44) (Rim.pt u) then 0 else checks w u c g m

def sample (w : Path) (U : Rim.Span) (c : PhysicalRanks.Column) (g : GuardWord) (m : ℕ) :=
  (∑ j : Fin 2,openGate U (firstSpot w j) c g m) +
  (∑ j : Fin 3,openGate U (nextSpot w j) c g m)

theorem samplesEq (hc : ∀ c : PhysicalRanks.Column,ranks.column c=PhysicalRanks.word c.2.2.1)
    (w : Path) (U : Rim.Span) (m : ℕ) :
    Rim.five ranks w U (guardMask m) = ∑ c,sample w U c ranks.last m := by
  have eq (u : Rim.StampKey w) :
      Rim.available ranks U u (guardMask m) = ∑ c,openGate U u c ranks.last m := by
    unfold Rim.available openGate
    rw [checksEq hc]
    split <;> rename_i h <;> simp only [h,if_true,if_false,sum_const_zero]
  rw [Rim.five]
  simp only [sample,sum_add_distrib,eq]
  exact congrArg₂ (·+·) (sum_comm) (sum_comm)
#print axioms samplesEq
theorem frontGate (w : Path) (U : Rim.Span) (j : Fin 2)
    (c : PhysicalRanks.Column) (g : GuardWord) (m : ℕ) :
    openGate U (firstSpot w j) c g m =
      if U (decide (j.val=1))=0 then checks w (firstSpot w j) c g m else 0 := by
  have e : Rim.flagged U (w.site 44) (Rim.stamp (firstSpot w j)-44)
      (Rim.pt (firstSpot w j)) ↔ ¬U (decide (j.val=1))=0 := by
    rw [firstSpot,Rim.spotTime,Rim.spotSite,show 44+0-44=0 by decide,
      Rim.flaggedAt U _ (by decide) (Nat.le_of_lt_succ j.isLt)]
    fin_cases j <;> simp [Bool.exists_bool,Rim.offset] <;> omega
  simp only [openGate,e,ite_not]

def backOpen (U : Rim.Span) (j : Fin 3) :=
  j.val=1 ∨ U (decide (j.val=2)) < 2

theorem backGate (w : Path) (U : Rim.Span) (j : Fin 3)
    (c : PhysicalRanks.Column) (g : GuardWord) (m : ℕ) :
    openGate U (nextSpot w j) c g m =
      if backOpen U j then checks w (nextSpot w j) c g m else 0 := by
  have e : Rim.flagged U (w.site 44) (Rim.stamp (nextSpot w j)-44)
      (Rim.pt (nextSpot w j)) ↔ ¬backOpen U j := by
    rw [nextSpot,Rim.spotTime,Rim.spotSite,show 44+1-44=1 by decide,
      Rim.flaggedAt U _ (by decide) (Nat.le_of_lt_succ j.isLt)]
    fin_cases j <;> simp [Bool.exists_bool,Rim.offset,backOpen] <;> omega
  simp only [openGate,e,ite_not]
#print axioms backGate
def tick (x : Cut → Bool) (p : Cut) : ℕ := if x p then 1 else 0

theorem optLen (x : Cut → Bool) (p : Cut) (h : Prop) [Decidable h] :
    ((if h then [p] else []).filter x).length=if h then tick x p else 0 := by
  by_cases y : h <;> cases z : x p <;> simp [y,z,tick]

theorem firstCoordLaw (U : Rim.Span) (x : Cut → Bool) (u : ℕ) :
    ((RimArithmetic.positions (cutOf U) u).filter x).length =
    (∑ j : Fin 2,if U (decide (j.val=1))=0 then tick x (frontPair j u) else 0) +
    (∑ j : Fin 3,if backOpen U j then tick x (backPair j u) else 0) := by
  simp only [RimArithmetic.positions,List.filter_append,List.length_append]
  rw [optLen,optLen,optLen,optLen]
  have h (p : Cut) : ([p].filter x).length=tick x p := by
    cases z : x p <;> simp [tick,z]
  rw [h,Fin.sum_univ_two,Fin.sum_univ_three]
  change tick x (backPair 1 u) + (if U false=0 then tick x (frontPair 0 u) else 0) +
      (if U true=0 then tick x (frontPair 1 u) else 0) +
      (if U false<2 then tick x (backPair 0 u) else 0) +
      (if U true<2 then tick x (backPair 2 u) else 0) = _
  have q : backOpen U 0 ↔ U false<2 := by simp [backOpen]
  have r : backOpen U 2 ↔ U true<2 := by simp [backOpen]
  have s : backOpen U 1 := Or.inl rfl
  simp only [q,r,if_pos s]
  change _ =
    ((if U false=0 then tick x (frontPair 0 u) else 0) +
      (if U true=0 then tick x (frontPair 1 u) else 0)) +
    ((if U false<2 then tick x (backPair 0 u) else 0) +
      tick x (backPair 1 u) + (if U true<2 then tick x (backPair 2 u) else 0))
  omega
#print axioms firstCoordLaw
theorem sampleStop {g : GuardRank} {b : GuardWord} (hg : HasRank (endAt w b) g)
    (U : Rim.Span) (c : PhysicalRanks.Column) (m : ℕ) :
    sample w U c b m =
      stop (endAt w b) g m (RimArithmetic.positions (cutOf U))
        (profile c.2.2.1) c.1.toNat c.2.1.toNat := by
  rw [stop,firstCoordLaw,sample]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro j _
    rw [frontGate]
    refine if_congr Iff.rfl ?_ rfl
    exact (stopAt hg m _ _ c (frontCoord w j c b (PhysicalRanks.word c.2.2.1))).symm
  apply sum_congr rfl
  intro j _
  rw [backGate]
  refine if_congr Iff.rfl ?_ rfl
  exact (stopAt hg m _ _ c (backCoord w j c b (PhysicalRanks.word c.2.2.1))).symm

theorem fiveEq {g : GuardRank} (hg : HasRank (endAt w ranks.last) g)
    (hc : ∀ c : PhysicalRanks.Column,ranks.column c=PhysicalRanks.word c.2.2.1)
    (U : Rim.Span) (m : ℕ) :
    Rim.five ranks w U (guardMask m) =
      RimArithmetic.avoid g (w.dir 44).toNat (w.dir 45).toNat
        (RimArithmetic.positions (cutOf U)) m := by
  rw [samplesEq hc,columnSum _ _ (fun c => sampleStop hg U c m)]
  simp only [RimArithmetic.avoid,stop,RimArithmetic.passed,smul_eq_mul,endAt]
end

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
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
