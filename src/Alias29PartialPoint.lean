import Alias29PartialTail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 17000
variable (k : Fin 3) {n : ℕ} (b : Fin 11) (d : Fin 4)
theorem beyondDraw (a : Bucket n) (x : Ticket) (h : deepAt (4*b.val+d.val) k n a x) :
    beyond b d (Paired.target k x) (HPath k a) (trials k a x)
      (drawAll k (Fin n) a).2.2.2 (draw k x).2.2.1 := by
  have u : (fun j => completePath (HPath k a j) ((drawAll k (Fin n) a).2.2.2 j)) =
      Event.path k ∘ a := funext fun j => restore k (a j)
  have v : (fun j => realize ((HPath k a j).site 44) ((drawAll k (Fin n) a).2.2.2 j)) =
      Event.terminal k ∘ a := funext fun j => sameEnd k (a j)
  unfold beyond
  dsimp only
  rw [u,v,Paired.target,restore,sameEnd]
  have miss := h.2.2.1
  refine ⟨(h.1.1 _ h.2.1).resolve_right (fun q => miss (Or.inr q)),
    fun q => miss (Or.inl q),h.2.2.2.1,?_,h.1.2⟩
  intro j _ hj
  rcases h.1.1 j hj with e|e
  · exact Or.inl e
  exact Or.inr (Or.inr e)
theorem sampled {z : Core k} {a : Fin n → Core k} {r : Ranks (Fin n)} {e : Cut.Extras k n}
    (h : Cut.event k n (deepAt (4*b.val+d.val)) z a r e) :
    let w := routeOf k z
    let p := routeOf k ∘ a
    partialNeed b d (Cut.request w p b.val r) w p r ∧ beyond b d w p r e.1.2 e.2.1 := by
  let y := (Cut.reorder k n).symm (z,a,r,e)
  have law : Cut.reorder k n y = (z,a,r,e) := Equiv.apply_symm_apply _ _
  have h1 := localMiss k y.1 y.2 b d h
  have h2 := beyondDraw k b d y.1 y.2 h
  change ((draw k y.2).1,(drawAll k (Fin n) y.1).1,trials k y.1 y.2,
      (drawAll k (Fin n) y.1).2.2,(draw k y.2).2.2) = _ at law
  simp only [Prod.mk.injEq] at law
  rw [←law.1,←law.2.1,←law.2.2.1,←law.2.2.2]
  exact ⟨h1,h2⟩
theorem point : Cut.Point k n b.val (deepAt (4*b.val+d.val))
    (fun z => tail b d (routeOf k z)) := by
  intro z a r
  let w := routeOf k z
  let p := routeOf k ∘ a
  let flag := Cut.request w p b.val r
  let test (e : Cut.Extras k n) :=
    if partialNeed b d flag w p r then Masks.ind (beyond b d w p r e.1.2 e.2.1) else 0
  have h (e : Cut.Extras k n) : Masks.ind (Cut.event k n (deepAt (4*b.val+d.val)) z a r e) ≤ test e := by
    by_cases v : Cut.event k n (deepAt (4*b.val+d.val)) z a r e
    · obtain ⟨hu,hv⟩ := sampled k b d v
      unfold test
      rw [if_pos hu,Masks.ind,if_pos v,Masks.ind,if_pos hv]
    unfold test Masks.ind
    rw [if_neg v]
    split_ifs <;> norm_num
  refine (avgMono h).trans (le_of_eq ?_)
  have : Nonempty (Event.Other k) := ⟨⟨0,by positivity⟩⟩
  have : Nonempty (Fin n → Event.Other k) := ⟨fun _ => ⟨0,by positivity⟩⟩
  change avg test = tail b d w flag p r
  unfold test tail
  split
  · rw [avgProd]
    simp only [avgProd (A:=Column),avgConst]
    rw [avgProd]
    simp only [avgConst,later]
  simp [avg]
#print axioms sampled
#print axioms point
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
