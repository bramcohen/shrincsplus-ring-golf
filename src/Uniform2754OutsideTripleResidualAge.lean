import Uniform2754OutsideTripleResidual
import Alias29PinDistance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Contacts Batch Cover
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

private theorem originGap (a w : Path) (j : ℕ) (m : ℤ)
    (la : (a.site 0).val < m) (lw : (w.site 0).val < m) (rev : Bool) :
    ∃ z : ℤ, -(m-1+1)*size (j+1) < z ∧ z < (m-1+1)*size (j+1) ∧
      Geometry.same z (orient rev (Sibling w j).val (a.site (j+1)).val 0) := by
  have e : reaches (w.site 0).val (j+1) (Sibling w j).val := by
    rw [oneStep]
    have u := tapeReach w.site w.dir w.follows 0 j
    rw [Nat.zero_add] at u
    refine ⟨_,_,u,bitNat (!(w.dir j)),?_⟩
    simp [Sibling,step,child,Geometry.same]
  have v := tapeReach a.site a.dir a.follows 0 (j+1)
  rw [Nat.zero_add] at v
  obtain ⟨z,f,g,h,_⟩ := gapBound (m:=m-1) (tapeGap v e) (by omega) (by omega)
  rw [Int.neg_mul] at g ⊢
  cases rev
  · exact ⟨z,g,h,by simpa [orient,size] using f⟩
  · refine ⟨-z,by omega,by omega,?_⟩
    simp [orient,size,Geometry.same] at *
    omega

theorem originAge {k : Fin 3} {n j i : ℕ} {a : Bucket n} {r : Ticket} {v : Fin n} {x : ℤ}
    (mark : (firstFrame k r j).marker (Event.tapes k a) (j+1) i x v) :
    6 ≤ k.val+j+i := by
  let u := Event.path k (a v)
  let w := Event.path k r
  have lo (y : Ticket) : ((Event.path k y).site 0).val < (Event.width k:ℤ) :=
    Int.ofNat_lt.mpr (Event.owner k y).isLt
  obtain ⟨z,l,h,p⟩ := originGap u w j _ (lo _) (lo _) (!(w.dir j))
  have e := orientReach (!(w.dir j)) (Sibling w j).val 0 (tapeReach u.site u.dir u.follows (j+1) i)
  rw [Nat.zero_add] at e
  by_contra bad
  refine Partial.excludeMark l h (FrameOf.reachFrom p.symm e)
    ⟨x,mark.1,mark.2.1,mark.2.2.symm⟩ ?_
  rw [sub_add_cancel]
  refine le_trans (Int.mul_le_mul_of_nonneg_left (size_mono (show j+1+i ≤ 6-k.val by omega))
    (Int.natCast_nonneg _)) ?_
  fin_cases k <;> decide

theorem shapeAge {k : Fin 3} {n j m : ℕ} {a : Bucket n} {r : Ticket}
    (h : shape j m k n a r) : 8 ≤ k.val+j+m := by
  obtain ⟨_,xs,t,rfl⟩ := h
  obtain ⟨x,hx,u,_⟩ := Band.spans t 0 le_rfl (size_pos 11)
  have age := originAge u.2
  have hi := levels t le_rfl x hx
  omega

theorem earlyNoDeep {k : Fin 3} {n j h : ℕ} {a : Bucket n} {r : Ticket}
    (hi : n ≤ 28) (early : k.val+j+h ≤ 6)
    (limit : Wave.window n (cap n) (46-(j+1+h)) (2^h) < 2^h) :
    ¬deepAt j k n a r := by
  intro deep
  have lo := needTriple k a r deep
  have w : 2^h ≤ (2049:ℕ) :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show h ≤ 6 by omega)).trans (by decide)
  apply Wave.noRun (p:=Event.tapes k a) (f:=firstFrame k r j) (l:=0) (h:=h) (t:=j+1)
    (Fintype.card_fin n).le (forecast n lo hi).limits (by omega) (by omega) w limit
  intro z hz hu
  have upper : z < size h := by simpa [size] using hu
  rw [show 46-(j+1)=45-j by omega]
  rcases firstCone k a r deep h (by omega) z hz upper with ⟨i,hi,x,v,m,_⟩|e
  · have := originAge m
    omega
  exact e

#print axioms earlyNoDeep
#print axioms shapeAge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
