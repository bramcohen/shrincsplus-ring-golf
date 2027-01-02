import Uniform2754OrdinaryHistoryProbeRimOrient
import Uniform2754RimArithmeticSieve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Cut GuardRank)

def alignedMid (x y : Site) (m : ℕ) := y.val=(2*x.val+m)%2049

structure Coords (a w : End) (p : Cut) : Prop where
  mid : alignedMid w.x a.mid p.1
  opp : alignedMid w.x a.opp p.2
  low : p.1 < 2049
  high : p.2 < 2049

variable {a w : End} {p : Cut} {x y : Site} {m : ℕ}

theorem midAt (h : alignedMid x y m) (k : m < 2049) (b : Bool) :
    y=step x b ↔ m=b.toNat := by
  unfold alignedMid at h
  rw [Fin.ext_iff,h]
  cases b <;> simp only [step,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem leafAt (h : alignedMid x y m) (b c d : Bool) :
    step y d=step (step x b) c ↔ (2*m+d.toNat)%2049=2*b.toNat+c.toNat := by
  rw [Fin.ext_iff]
  unfold alignedMid at h
  simp only [step,h]
  have u : b.toNat ≤ 1 := by cases b <;> decide
  have v : c.toNat ≤ 1 := by cases c <;> decide
  omega

theorem pairAt (h : alignedMid x y m) (k : m < 2049) (b c : Bool) :
    Pair y (step (step x b) c) ↔
    (2*b.toNat+4098+c.toNat-2*m)%2049 ≤ 1 := by
  rw [Pair,eq_comm,show step (step x b) c=step y true ↔ step y true=step (step x b) c from eq_comm,
    leafAt h,leafAt h]
  have u : b.toNat ≤ 1 := by cases b <;> decide
  have v : c.toNat ≤ 1 := by cases c <;> decide
  simp only [Bool.toNat_false,Bool.toNat_true]
  rw [show ∀ d : ℕ,d ≤ 1 ↔ d=0 ∨ d=1 from fun d => by omega]
  apply or_congr <;> omega

structure HasRank (a : End) (q : GuardRank) : Prop where
  first : a.word.a=q.i
  second : a.word.b=q.j
  third : a.word.c=q.k

theorem opposite (b : Bool) : (!b).toNat = 1-b.toNat := by cases b <;> rfl
theorem oppose (n : ℕ) (b : Bool) : n+(1-b.toNat)=n+1-b.toNat := by
  cases b <;> simp

theorem hitList {g q : GuardRank} (hg : HasRank w g) (hq : HasRank a q)
    (c : Coords a w p) :
    RimArithmetic.hits g q w.u.toNat w.v.toNat a.v.toNat p =
      [decide (GuardS a w),decide (GuardT a w),
        decide (GuardR a w ∨ GuardX a w false),decide (GuardR a w ∨ GuardX a w true)] := by
  simp only [RimArithmetic.hits,GuardS,GuardT,GuardR,GuardX,End.leaf,End.sib,
    show w.mid=step w.x w.u by rfl,show w.opp=step w.x (!w.u) by rfl,
    midAt c.mid c.low,midAt c.opp c.high,leafAt c.mid,pairAt c.mid c.low,
    hg.first,hg.second,hg.third,hq.first,hq.second,hq.third,
    Bool.toNat_false,Bool.toNat_true,Nat.add_zero,oppose,opposite]

def helperEnd (w : Path) (u : Rim.StampKey w) (c : PhysicalRanks.Column) (q : GuardWord) : End :=
  ⟨Rim.returnSite u c,c.1,c.2.1,q⟩
def firstSpot (w : Path) := Rim.spot (t:=44) (n:=0) w (by decide) (by decide)
def nextSpot (w : Path) := Rim.spot (t:=44) (n:=1) w (by decide) (by decide)

def frontPair (j : Fin 2) (u : ℕ) : Cut :=
  ((2048+2*j.val+u)%2049,(2049+2*j.val-u)%2049)
def backPair (j : Fin 3) (u : ℕ) : Cut :=
  (1024+j.val,1025+j.val-2*u)

theorem frontCoord (w : Path) (j : Fin 2) (c : PhysicalRanks.Column) (g q : GuardWord) :
    Coords (helperEnd w (firstSpot w j) c q) (endAt w g) (frontPair j c.1.toNat) := by
  have z : Rim.returnSite (firstSpot w j) c=Rim.mark (w.site 44) 0 j.val := by
    rw [firstSpot,Rim.returnSite,Rim.spotTime,if_pos rfl,Rim.spotSite]
  constructor
  · simp only [alignedMid,endAt,End.mid,helperEnd,z,frontPair,Rim.mark,step,pow_zero,mul_one]
    omega
  · simp only [alignedMid,endAt,End.opp,helperEnd,z,frontPair,Rim.mark,step,pow_zero,mul_one,opposite]
    have k : c.1.toNat ≤ 1 := by cases c.1 <;> decide
    omega
  · exact Nat.mod_lt _ (by decide)
  exact Nat.mod_lt _ (by decide)

theorem backCoord (w : Path) (j : Fin 3) (c : PhysicalRanks.Column) (g q : GuardWord) :
    Coords (helperEnd w (nextSpot w j) c q) (endAt w g) (backPair j c.1.toNat) := by
  have z : step (Rim.returnSite (nextSpot w j) c) c.1=Rim.mark (w.site 44) 1 j.val := by
    rw [nextSpot,Rim.returnSite,Rim.spotTime,if_neg (by decide)]
    exact (previous (Rim.pt (nextSpot w j)) c.1).choose_spec
  have k : c.1.toNat ≤ 1 := by cases c.1 <;> decide
  constructor
  · simp only [alignedMid,endAt,End.mid,helperEnd,z,backPair,Rim.mark,pow_one]
    omega
  · have r := congrArg Fin.val z
    simp only [alignedMid,endAt,End.opp,helperEnd,backPair,Rim.mark,step,pow_one,opposite] at r ⊢
    omega
  · simp only [backPair];omega
  simp only [backPair];omega
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Cut GuardRank guardRanks turns)
open PhysicalRanks (Column Rank)

def profile (i : PhysicalRanks.Key) : GuardRank :=
  ⟨PhysicalRanks.first i,PhysicalRanks.second i,PhysicalRanks.weight i⟩

def raw := (List.finRange 165).map profile

theorem asList : raw.filter (fun g => decide (0 < g.w)) = guardRanks := by
  let tag := fun g : GuardRank => (g.i,g.j,g.w)
  have e : Function.Injective tag := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp [tag] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  apply List.map_injective_iff.mpr e
  dsimp [tag]
  decide +kernel

theorem rankSum {A : Type} [AddCommMonoid A] (g : GuardRank → A) :
    (∑ r : Rank,g (profile r.1)) = (guardRanks.map fun q => q.w • g q).sum := by
  have h (l : List GuardRank) :
      ((l.filter (fun q => decide (0 < q.w))).map fun q => q.w • g q).sum =
      (l.map fun q => q.w • g q).sum := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      by_cases e : q.w=0
      · simp [e,ih]
      simp [Nat.pos_of_ne_zero e,ih]
  rw [←asList,h,raw,List.map_map,Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin]
  rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  rfl

theorem columnSum {A : Type} [AddCommMonoid A] (f : PhysicalRanks.Column → A)
    (g : GuardRank → ℕ → ℕ → A)
    (e : ∀ c : PhysicalRanks.Column,f c = g (profile c.2.2.1) c.1.toNat c.2.1.toNat) :
    (∑ c,f c) = (guardRanks.map fun q => q.w •
      (turns.map fun u => (turns.map fun v => g q u v).sum).sum).sum := by
  simp_rw [e,Fintype.sum_prod_type,Fintype.sum_bool]
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  refine (rankSum (fun q => (g q 1 1+g q 1 0)+(g q 0 1+g q 0 0))).trans ?_
  simp only [turns,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    add_comm (g _ 0 0),add_comm (g _ 1 0)]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [add_comm]
open RimArithmetic (Cut GuardRank passed hits)
local instance poolMaskProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

def taken (m : ℕ) := (univ : Finset (Fin 4)).filter fun i => m.testBit i.val
def guardMask (m : ℕ) := (taken m).image Probe.last

theorem maskBij : (range 16).image taken = (univ : Finset (Fin 4)).powerset := by
  decide +kernel

theorem signedMask (g : Finset Probe → ℚ) :
    (∑ Q ∈ guardSet.powerset,(-1:ℚ)^Q.card*g Q) =
      ((List.range 16).map fun m => (-1:ℚ)^(((List.range 4).filter m.testBit).length)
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

theorem maskPass {a w : End} {p : Cut} {g q : GuardRank} (hg : HasRank w g)
    (hq : HasRank a q) (c : Coords a w p) (m : ℕ) :
    passed (RimArithmetic.hits g q w.u.toNat w.v.toNat a.v.toNat p) m ↔
      ∀ i ∈ taken m,¬ Masks.supplies a w i := by
  rw [hitList hg hq c]
  have e (s t x y : Prop) [Decidable s] [Decidable t] [Decidable x] [Decidable y] :
      passed [decide s,decide t,decide x,decide y] m ↔
        (m.testBit 0 → ¬s) ∧ (m.testBit 1 → ¬t) ∧ (m.testBit 2 → ¬x) ∧ (m.testBit 3 → ¬y) := by
    simp [passed,List.zipIdx]
    <;> grind
  rw [e]
  simp [Fin.forall_fin_succ,taken,Masks.supplies]
theorem wordProfile (i : PhysicalRanks.Key) (x : Site) (a b : Bool) :
    HasRank ⟨x,a,b,PhysicalRanks.word i⟩ (profile i) := by
  refine ⟨rfl,rfl,?_⟩
  simp only [PhysicalRanks.word,profile,PhysicalRanks.third,GuardRank.k]
  omega

def stop (w : End) (g : GuardRank) (m : ℕ) (ps : ℕ → List Cut)
    (q : GuardRank) (u v : ℕ) :=
  ((ps u).filter fun p => passed
    (RimArithmetic.hits g q w.u.toNat w.v.toNat v p) m).length

def maskCount (a w : End) (m : ℕ) := if ∀ i ∈ taken m,¬ Masks.supplies a w i then
  (1:ℕ) else 0

theorem stopAt {w : End} {g : GuardRank} (hg : HasRank w g) (m : ℕ)
    (p : Cut) (x : Site) (c : PhysicalRanks.Column)
    (k : Coords (PhysicalRanks.realize x c) w p) :
    (if passed (RimArithmetic.hits g (profile c.2.2.1) w.u.toNat w.v.toNat c.2.1.toNat p) m
      then (1:ℕ) else 0) =
    maskCount (PhysicalRanks.realize x c) w m := by
  have h := maskPass hg (wordProfile c.2.2.1 x c.1 c.2.1) k m
  exact if_congr h rfl rfl

def centerBase (w : End) (m : ℕ) :=
  ∑ c : PhysicalRanks.Column,maskCount (PhysicalRanks.realize w.x c) w m

theorem centerCoord (w : End) (c : PhysicalRanks.Column) :
    Coords (PhysicalRanks.realize w.x c) w (c.1.toNat,1-c.1.toNat) := by
  constructor
  · rfl
  · simp [alignedMid,PhysicalRanks.realize,End.opp,opposite,step]
  · cases c.1 <;> decide
  cases c.1 <;> decide

theorem centerBaseEq {w : End} {g : GuardRank} (hg : HasRank w g) (m : ℕ) :
    centerBase w m =
      RimArithmetic.avoid g w.u.toNat w.v.toNat (fun u => [(u,1-u)]) m := by
  have h (c : PhysicalRanks.Column) :
      maskCount (PhysicalRanks.realize w.x c) w m =
      stop w g m (fun u => [(u,1-u)]) (profile c.2.2.1) c.1.toNat c.2.1.toNat := by
    rw [←stopAt hg m _ _ _ (centerCoord w c)]
    simp only [stop,List.filter_cons,List.filter_nil]
    split <;> rfl
  rw [centerBase,columnSum _ _ h]
  simp only [RimArithmetic.avoid,stop,RimArithmetic.passed,smul_eq_mul]
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Cut GuardRank passed)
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
end Seam.Pool
end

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
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
