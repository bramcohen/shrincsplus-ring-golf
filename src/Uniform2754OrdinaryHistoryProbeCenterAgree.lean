import Uniform2754OrdinaryHistoryProbeSignedBlendInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {c : PhysicalRanks.Column}
theorem sameDir (k : tailBits a 0=tailBits b 0) {t : ℕ} (lo : 36≤t) :
    (completePath a c).dir t = (completePath b c).dir t := by
  by_cases h : t<44
  · have eq := congrFun k (⟨t-36,by omega⟩ : Fin (8-0))
    simp only [tailBits,Nat.add_zero,Nat.add_sub_of_le lo] at eq
    simp only [completePath,if_pos h,eq]
  simp only [completePath,if_neg h]

theorem sameSite (e : a.site 36=b.site 36) (k : tailBits a 0=tailBits b 0)
    {t : ℕ} (lo : 36≤t) :
    (completePath a c).site t = (completePath b c).site t := by
  induction lo with
  | refl => rw [unchangedSite _ _ (by decide : 36≤44),unchangedSite _ _ (by decide : 36≤44),e]
  | step h ih => rw [Path.follows,Path.follows,ih,sameDir k h]

theorem sameBranch (e : a.site 36=b.site 36) (k : tailBits a 0=tailBits b 0)
    (ys : List Bool) {t : ℕ} (lo : 36≤t) (x : Site) :
    branchHit (unitTape (completePath a c)) () ys t x ↔
      branchHit (unitTape (completePath b c)) () ys t x := by
  induction ys generalizing t x with
  | nil => simp only [branchHit]
  | cons y ys ih =>
    rw [branchHit,branchHit,ih (show 36 ≤ t+1 by omega)]
    change Pair ((completePath a c).site t) _ ∨ _ ↔ Pair ((completePath b c).site t) _ ∨ _
    rw [sameSite e k lo]

theorem sameServes (e : a.site 36=b.site 36) (k : tailBits a 0=tailBits b 0)
    {r : Ranks J} {j : J} {q : Probe}
    (h : serves w r (completePath a c) c j q) :
    serves w r (completePath b c) c j q := by
  cases q with
  | early | cover => exact False.elim h
  | last i =>
    rw [serves] at h ⊢
    rw [endAt,sameSite e k (by decide : 36≤44),sameDir k (by decide : 36≤44),
      sameDir k (by decide : 36≤45)] at h
    exact h
  | later t ys =>
    obtain ⟨l,u,n,p⟩ := h
    refine ⟨l,u,n,?_⟩
    rcases p with (⟨_,p⟩|⟨_,p,q⟩)|p
    · exact Or.inl (Or.inl ⟨(),(sameSite (c:=c) e k (show 36 ≤ t+1 by omega)).symm.trans p⟩)
    · refine Or.inl (Or.inr ⟨(),?_,q⟩)
      change step ((completePath b c).site t) (!((completePath b c).dir t)) = Sibling w t
      rw [←sameSite e k l,←sameDir k l]
      exact p
    exact Or.inr ((sameBranch e k ys (by omega) _).mp p)
#print axioms sameServes
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
