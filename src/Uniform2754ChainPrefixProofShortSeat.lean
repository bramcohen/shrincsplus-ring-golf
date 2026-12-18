import Uniform2754ChainPrefixProofShortFold
import Alias29ContactsPairRankReserved
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

theorem trimmed (g : Status) (o : Option Bool) (q : Choice) (h : admits c q) :
    shortField b c g o t R q = sliceNum b.val g o false t (2^(3-c)*R) q := by
  unfold admits at h
  by_cases e : o = band g q
  · by_cases w : q.shape = .dark
    · simp [shortField,sliceNum,stayNum,rawNum,mass16,e,w]
    rw [shortField,mass16,if_pos (And.intro e h)]
    by_cases v : (q.shape.atSlot 3).live=true <;>
      simp [sliceNum,stayNum,rawNum,e,w,v] <;> ring
  simp [shortField,sliceNum,mass16,rawNum,e]

def sDigit (i : Fin 4) :=
  ((slotItems i).map (shortField b c .pending (some (side i)) t R)).sum

theorem silent (i : Fin 4) (x y : Bool) (h : ∀ j,t j≤cap b.val+1) (hi : i.val ≤ c) :
    shortField b c .pending (some (side i)) t R (.muted i.val x y) =
    (if x then 64 else 16)*radix b.val := by
  apply Eq.trans (trimmed b c t R _ _ _ _)
  · exact silentPrice _ _ _ _ _ _ _ h
  simp [admits,Choice.shape,Run.first,Run.finalBit,hi]

theorem itemSum (h : ∀ j,t j≤cap b.val+1) (i : Fin 4)
    (hi : i∈m → i.val ≤ c) (hb : 0<b.val) :
    (∑ x, item b c u m t R i x) =
    if i∈m then (if i.val<starts u b.val then 0 else
      128*radix b.val * (16*radix b.val+sDigit b c t R i)) else 2 := by
  by_cases a : i∈m
  · by_cases e : i.val<starts u b.val
    · simp [item,shortBooth,offers,a,e,Fintype.prod_bool]
    have y : 0<4*b.val+i.val := by omega
    let F := shortField b c .pending (some (side i)) t R
    have z (x : Bool) (o : Bool) :
        shortBooth b c u (stencil b.val (fun _ => x)) (some (i,o))
          .pending (some (side i)) t R = ((Choice.reserved i.val o x).map F).sum := by
      simp [shortBooth,offers,Status.live,e,stencil,y,F]
    have r (x : Bool) : ((Choice.reserved i.val true x).map F).sum = 128*radix b.val := by
      simp only [Choice.reserved,if_true,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,
        F,silent b c t R _ _ _ h (hi a)]
      simp;ring
    simp only [item,a,if_true,Fintype.prod_bool,z,r,←mul_sum,reservedSum,if_neg e,sDigit]
    unfold F
    rw [silent b c t R i false false h (hi a)]
    rfl
  simp [item,a]

#print axioms itemSum
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
