import Uniform2754OrderedPacketCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

variable {R A D : Finset (Fin n)} {k b l h j fuel : ℕ} {P : Policy}

abbrev PathEnd := List Group × ℕ × ℕ × ℕ × ℕ

def paths (s q : ℕ) (a : Fin 4) (P : Policy) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Finset PathEnd
  | 0,_,_,_,_ => ∅
  | fuel+1,j,r,g,u =>
    if feasible q s a j g then
      match Hybrid.stop P j r g with
      | some l => {([],j,g,l,u)}
      | none =>
        ((range (r+1)).filter fun m => m=0 ∨ (m-1)*capacity s a j<g).biUnion fun m =>
          (splits (stampVisit s a j) m).biUnion fun v =>
            (paths s q a P fuel (Hybrid.step j r m) (r-m) (g-m*capacity s a j) (u+m)).image
              fun y => (v::y.1,y.2)
    else ∅

theorem pathMem (R : Finset (Fin n)) {ys : List (Finset (Fin n))}
    (ok : route q s a P j r g A ys b h l D)
    (room : Wide.Repair.cut s a - j + r < fuel) :
    ((sortedStamps s a j r ys).map (summarizeStamp R),b,h,l,D.card) ∈
      paths s q a P fuel j r g A.card := by
  induction ys generalizing j r g A fuel with
  | nil =>
    obtain ⟨feas,e,rfl,rfl,rfl⟩ := ok
    cases fuel with
    | zero => omega
    | succ fuel => simp [paths,feas,e,sortedStamps]
  | cons U ys ih =>
    obtain ⟨feas,e,dis,cap,bound,more⟩ := ok
    have gp : 0 < g := by by_contra! u; simp [Hybrid.stop,Nat.eq_zero_of_le_zero u] at e
    have rp : 0 < r := by by_contra! u; simp [Hybrid.stop,gp.ne',Nat.eq_zero_of_le_zero u] at e
    have live := (feas gp).1
    cases fuel with
    | zero => omega
    | succ fuel =>
      have t := ih (fuel:=fuel) more (by unfold Hybrid.step;split <;> omega)
      rw [card_union_of_disjoint dis] at t
      simp only [paths,feas,if_true,e]
      exact mem_biUnion.mpr ⟨U.card,mem_filter.mpr ⟨mem_range.mpr (by omega),bound⟩,
        mem_biUnion.mpr ⟨_,splitMem R _ U,mem_image_of_mem _ t⟩⟩
#print axioms pathMem
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
