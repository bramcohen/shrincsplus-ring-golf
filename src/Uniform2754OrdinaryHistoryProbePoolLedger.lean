import Uniform2754OrdinaryHistoryProbePoolGuard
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
#print axioms columnSum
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
#print axioms signedMask
#print axioms maskPass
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
#print axioms centerBaseEq
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
