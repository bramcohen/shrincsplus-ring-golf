import Uniform2754OrdinaryHistoryReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}

def Test (d : Fin 4) (w : Path) (a : H → Path) (D : Fin 4 → Prop) :=
  ∃ R c t,beyond 7 d w a R c t ∧ deficit a w R 28 = D ∧
    ∀ i : Fin 4, Joined (paths (fun j => completePath (a j) (c j))) (45-(28+i.val))
      (28+i.val+1) (Sibling (completePath w t) (28+i.val)) ∨
      covered (completePath w t) (fun j => completePath (a j) (c j)) R (28+i.val)

omit [Fintype H] [DecidableEq H] in
theorem Test.possible {a : H → Path} {D : Fin 4 → Prop} {d : Fin 4}
    (e : Test d w a D) : History2754.possible a w d := by
  obtain ⟨R,c,t,h,_⟩ := e
  exact ⟨R,c,t,h⟩

def maskedTail (d : Fin 4) (w : Path) : Cut.Tail H :=
  fun i a r => if Test d w a (deficit a w r 28) then Partial.tail 7 d w i a r else 0

theorem eventTest (k : Fin 3) {n : ℕ} (d : Fin 4) 
    {b : Core k} {a : Fin n → Core k} {r : Ranks (Fin n)} {e : Cut.Extras k n}
    (h : Cut.event k n (deepAt (28+d.val)) b a r e) :
    Test d (routeOf k b) (routeOf k ∘ a) (deficit (routeOf k ∘ a) (routeOf k b) r 28) := by
  let y := (Cut.reorder k n).symm (b,a,r,e)
  have law : Cut.reorder k n y = (b,a,r,e) := Equiv.apply_symm_apply _ _
  let p := HPath k y.1
  let w := Paired.target k y.2
  let c := (drawAll k (Fin n) y.1).2.2.2
  let t := (draw k y.2).2.2.1
  have regular : deepAt (28+d.val) k n y.1 y.2 := h
  change ((draw k y.2).1,(drawAll k (Fin n) y.1).1,trials k y.1 y.2,
      (drawAll k (Fin n) y.1).2.2,(draw k y.2).2.2) = _ at law
  simp only [Prod.mk.injEq] at law
  rw [←law.1,←law.2.1,←law.2.2.1]
  change Test d w p (deficit p w (trials k y.1 y.2) 28)
  have all (i : Fin 4) :
      Joined (paths (fun j => completePath (p j) (c j))) (45-(28+i.val)) (28+i.val+1)
        (Sibling (completePath w t) (28+i.val)) ∨
        covered (completePath w t) (fun j => completePath (p j) (c j))
          (trials k y.1 y.2) (28+i.val) := by
    have u : (fun j => completePath (p j) (c j)) = Event.path k ∘ y.1 :=
      funext fun j => restore k (y.1 j)
    have u' : completePath w t = Event.path k y.2 := restore ..
    rw [u,u']
    rcases regular.1.1 _ (by omega : 28+i.val < 44) with h|h
    · exact Or.inl h
    exact Or.inr (Or.inr h)
  exact ⟨trials k y.1 y.2,c,t,beyondDraw k 7 d y.1 y.2 regular,rfl,all⟩

theorem maskedPoint (k : Fin 3) {n : ℕ} (d : Fin 4)  :
    Cut.Point k n 7 (deepAt (28+d.val)) (fun b => maskedTail d (routeOf k b)) := by
  intro b a r
  dsimp only [maskedTail,Cut.observedAt]
  split
  · exact Partial.point k 7 d b a r
  rename_i h
  have no (e : Cut.Extras k n) : ¬Cut.event k n (deepAt (28+d.val)) b a r e :=
    fun s => h (eventTest k d s)
  simp [Masks.ind,no,avg]

theorem afterSelection {a : H → Path} {D : Fin 4 → Prop} {d : Fin 4}
    (e : Test d w a D) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (ds : List (Fin 4)) (order : ds.Pairwise (fun i j => i.val < j.val))
    (late : ∀ j ∈ ds,d.val < j.val) (V : Finset H)
    (marked : ∀ j ∈ V,∃ l ≤ 8,∃ x,x < Geometry.size l ∧ markAt (a j) w (28+d.val) l x) :
    ∃ o,requests 28 q z D ds (busy a w 28 ∪ V) o ∧ meets a w 28 o := by
  obtain ⟨R,c,t,_,eq,all⟩ := e
  let P := fun j => completePath (a j) (c j)
  let W := completePath w t
  let B := busy P W 28
  have paid (i) (hi : i ∈ ds) (j) (hj : j ∈ B ∪ V) : exposed (P j) W 28 i := by
    rcases mem_union.mp hj with a'|a'
    · exact Or.inl (mem_filter.mp a').2
    obtain ⟨l,hl,x,hx,hit⟩ := marked j a'
    refine Or.inr ⟨d,late i hi,l,hl,x,hx,?_⟩
    unfold P W markAt
    rw [extFrame w t (by omega : 28+d.val < 44)]
    refine ⟨hit.1,hit.2.1,?_⟩
    change (frame w (28+d.val)).atSite l ((completePath (a j) (c j)).site (28+d.val+1+l)) (1024+x)
    rw [unchangedSite _ _ (by omega : 28+d.val+1+l ≤ 44)]
    exact hit.2.2
  obtain ⟨o,f,g⟩ := gather (by decide : 28+4 ≤ 36) hq v all ds order (B ∪ V)
    subset_union_left paid
  have eq' : deficit P W R 28 = D :=
    (show deficit P W R 28 = deficit a w R 28 from
      funext fun i => propext (not_congr (original _ (by omega : 28+i.val<44)))).trans eq
  have beq : B=busy a w 28 := busyEq _ _ _ _ (by decide : 28+4 ≤ 36)
  change requests 28 q z (deficit P W R 28) ds (B ∪ V) o at f
  rw [eq',beq] at f
  exact ⟨o,f,fun j u h => ⟨originalDark _ _ _ _ (by decide : 28+4 ≤ 36) (g j u h).1,
    (u.original _ _ _ _ (by decide : 28+4 ≤ 36)).mp (g j u h).2⟩⟩

#print axioms afterSelection
#print axioms maskedPoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
