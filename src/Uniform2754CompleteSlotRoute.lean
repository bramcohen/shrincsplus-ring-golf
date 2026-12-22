import Uniform2754CompleteSlotPacket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

structure RouteCode where
  length : ℕ
  base : ℕ
  gap : ℕ
  finish : ℕ
  sizes : Sizes
  count : ℕ
  deriving DecidableEq

def routeCodes (s q : ℕ) (a : Fin 4) (policy : Policy) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Finset RouteCode
  | 0,_,_,_,_ => ∅
  | fuel+1,j,r,g,c =>
    if Hybrid.feasible q s a j g then
      match Hybrid.stop policy j r g with
      | some l => {⟨0,j,g,l,[],c⟩}
      | none =>
        ((range (r+1)).filter fun m => m=0 ∨ (m-1)*capacity s a j < g).biUnion fun m =>
          (pairSizes (stampVisit s a j) m).biUnion fun u =>
            (routeCodes s q a policy fuel (Hybrid.step j r m) (r-m)
              (g-m*capacity s a j) (c+m)).image fun e =>
                {e with length := e.length+1, sizes := u ++ e.sizes}
    else ∅

theorem routeCodes_mem {s j r b h l fuel : ℕ} {a : Fin 4} {policy : Policy}
    {A D : Finset (Fin n)} {ys : List (Finset (Fin n))} (R : Finset (Fin n))
    (ok : route q s a policy j r g A ys b h l D)
    (bound : Wide.Repair.cut s a - j + r < fuel) :
    ⟨ys.length,b,h,l,stampSizes R (sortedStamps s a j r ys),D.card⟩ ∈
      routeCodes s q a policy fuel j r g A.card := by
  induction ys generalizing j r g A fuel with
  | nil =>
    obtain ⟨feas,e,rfl,rfl,rfl⟩ := ok
    cases fuel with
    | zero => omega
    | succ fuel => simp [routeCodes,feas,e,stampSizes,stType,splitMarks,sortedStamps]
  | cons U ys ih =>
    obtain ⟨feas,e,dis,le,lim,tail⟩ := ok
    have gp : 0 < g := by by_contra! h; simp [Hybrid.stop, Nat.eq_zero_of_le_zero h] at e
    have rp : 0 < r := by by_contra! h; simp [Hybrid.stop, Nat.ne_of_gt gp, Nat.eq_zero_of_le_zero h] at e
    have live := (feas gp).1
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [routeCodes,if_pos feas,e]
      have u := ih (fuel:=fuel) tail (by unfold Hybrid.step; split <;> omega)
      rw [card_union_of_disjoint dis] at u
      refine mem_biUnion.mpr ⟨U.card,mem_filter.mpr ⟨mem_range.mpr (by omega),lim⟩,
        mem_biUnion.mpr ⟨_,sizePair R U _,mem_image.mpr ⟨_,u,?_⟩⟩⟩
      simp only [List.length_cons,sortedStamps,← sizeAppend,List.cons_append,List.nil_append]

#print axioms routeCodes_mem

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
