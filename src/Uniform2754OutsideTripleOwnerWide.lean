import Uniform2754OutsideTripleOwnerFresh
import Uniform2754OutsideTripleInteriorPairWide
import Uniform2754OutsideTripleInteriorCascade
import Uniform2754OutsideTripleOverlapPeel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Function Window Window.Owner
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
variable {n t b : ℕ} {k : Fin 3} {r : Ticket} {L : List (Mark n)}

theorem wideStable (ok : ∀ m ∈ L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ t < m.u) (hb : b≤1) (ht : t≤26)
    (a : Bucket n) (i : Fin n)
    (sep : ∀ m ∈ L, m.i = i → t+8+b < m.u+m.c)
    (x y : Ticket) (h : fixed k (t+10+b) x y) :
    cost k r L (update a i x) = cost k r L (update a i y) := by
  have eq : tag k x = tag k y :=
    Prod.ext (later h 44 (by omega) le_rfl) (congrArg (fun z => z.2.1) h.1)
  have d : tag k ∘ update a i x = tag k ∘ update a i y := by
    funext l
    by_cases e : l=i
    · subst l; simp only [comp_apply,update_self,eq]
    simp only [comp_apply,update_of_ne e]
  unfold cost
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr Iff.rfl (forall_congr' fun m => imp_congr_right fun hm => ?_)
  by_cases e : m.i = i
  · obtain ⟨_,u,_⟩ := ok m hm
    have s := sep m hm e
    have pos := later h (m.u+1+m.c) (by omega) (by omega)
    simp only [e,update_self,At,pos]
  simp only [update_of_ne e]


theorem wideLocal (ok : ∀ m ∈ L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ t < m.u)
    (hb : b≤1) (ht : t≤26) (i : Fin n) :
    Repair.Local k t r (cost k r L) i (0,b) (1/(511+512*(b:ℚ))) := by
  refine freshLocal (fun _ => indNN _) hb ht i ?_
  intro a h hx d
  have z : holds k r L a := by
    by_contra no
    simp [cost,Masks.ind,no] at h
  apply wideStable ok hb ht d i
  intro m hm e
  obtain ⟨y,_,after⟩ := ok m hm
  have w := z m hm
  rw [e] at w
  exact lt_of_not_ge fun bad => pairWide after bad hb y hx w

variable {j : ℕ}

theorem wide (T : List ℕ) (sorted : T.Pairwise (· > ·)) (pre : ∀ t∈T,t<j)
    (hj : j≤27) (hn : n≤28) (L : List (Mark n))
    (ok : ∀ m∈L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T,t < m.u) :
    mass (cost k r L) (fun a => deepAt j k n a r ∧ ∀ t∈T,repair t k n a r) ≤
      (1/512)^T.length * ∑ a,cost k r L a := by
  refine cascade hj hn ?_ T sorted pre L ok
  intro t ht M hm
  refine peelPair (fun _ => indNN _) ?_ ?_ hn
  · intro i
    simpa only [Nat.cast_zero,Nat.cast_one,mul_zero,add_zero,mul_one,show (511:ℚ)+512=1023 by norm_num] using wideLocal (k:=k) (r:=r) hm (b:=0) (by decide) (by omega) i
  intro i
  simpa only [Nat.cast_zero,Nat.cast_one,mul_zero,add_zero,mul_one,show (511:ℚ)+512=1023 by norm_num] using wideLocal (k:=k) (r:=r) hm (b:=1) (by decide) (by omega) i

#print axioms wide

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
