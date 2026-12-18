import Uniform2754ChainRepairGapStems
import Uniform2754ChainRepairGapMerge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable {j : ℕ} {i : Fin 63} {J : Type} (F : Roster n k j i J)
abbrev Layout := ℤ × List Spot
def key (z : Row F) : Layout := (start F z,(marks F z).map forget)
def geom (s : Layout) : Grouped.Shape :=
  ⟨F.w.depth,F.w.width,s.1+F.w.offset,s.2⟩
def mass (a : J) :=
  probability (F.node a).Q * probability (history (F.node a).A) * 2

structure Tariff where
  rate : J → Fin n → ℚ
  pos : ∀ a∈F.H,∀ l,1 ≤ rate a l
  src : ∀ z : Row F,(entry F z).d.Source (rate (label F z))

def scaled (d : Tariff F) (a : J) := Plan.adjustedRate k j (d.rate a)

def source (d : Tariff F) (s : Layout) :
    Grouped.Prefix (Grouped.fiber univ (key F) s) (entry F) F.H (scaled F d) (mass F)
      (label F) where
  sent z _ := (spec F z).1
  unique := by
    intro a ha b hb e
    have m := congrArg Prod.fst (((mem_filter.mp ha).2 : key F a=s).trans
      ((mem_filter.mp hb).2 : key F b=s).symm)
    have p := congrArg Prod.fst e
    have q := congrArg Prod.snd e
    exact Subtype.ext (Prod.ext p (Prod.ext m q))
  nn _ _ := mul_nonneg (mul_nonneg (probNN _) (probNN _)) (by norm_num)
  lo a h z := by
    have e : 1 ≤ degreeScale k.val (j+1) := le_max_left ..
    unfold scaled Plan.adjustedRate
    exact le_trans (by norm_num : (1:ℚ)/2048 ≤ 1*(1/2048))
      (mul_le_mul (d.pos a h z) (by linarith) (by norm_num)
       (le_trans zero_le_one (d.pos a h z)))
  rates z := d.rate (label F z)
  source z _ := d.src z
  priced z _ := by
    change (1:ℚ)*_ ≤ _
    rw [one_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (probNN _)) (by norm_num)
    exact probMono (fun _ m => m.1)
  scaled _ _ _ := le_rfl

theorem matchKey (s : Layout) :
    Grouped.agrees (Grouped.fiber univ (key F) s) (entry F) (geom F s) := by
  intro z h
  rw [←show key F z=s from (mem_filter.mp h).2]
  exact ⟨rfl,rfl,rfl,rfl⟩
#print axioms source
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

