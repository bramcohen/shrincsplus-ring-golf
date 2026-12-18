import Uniform2754OrdinaryHistoryAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}

def maskedTail (q z : ℕ) (d : Fin 4) (w : Path) : Cut.Tail H :=
  fun i a r => if Wide.test a w 28 q z r then Partial.tail 7 d w i a r else 0

theorem eventTest (k : Fin 3) {n : ℕ} (d : Fin 4) (hq : n ≤ q) (v : Wave.valid q z)
    {b : Core k} {a : Fin n → Core k} {r : Ranks (Fin n)} {e : Cut.Extras k n}
    (h : Cut.event k n (deepAt (28+d.val)) b a r e) :
    Wide.test (routeOf k ∘ a) (routeOf k b) 28 q z r := by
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
  change Wide.test p w 28 q z (trials k y.1 y.2)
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
  obtain ⟨o,f,g⟩ := roster (by decide : 28+4 ≤ 36) (by simpa using hq :
    Fintype.card (Fin n) ≤ q) v all
  have eq : deficit (fun j => completePath (p j) (c j)) (completePath w t)
      (trials k y.1 y.2) 28 = deficit p w (trials k y.1 y.2) 28 :=
    funext fun i => propext (not_congr (original _ (by omega : 28+i.val<44)))
  rw [eq,busyEq p w c t (by decide : 28+4 ≤ 36)] at f
  exact ⟨o,f,fun j u h => ⟨originalDark _ _ _ _ (by decide : 28+4 ≤ 36) (g j u h).1,
    (u.original _ _ _ _ (by decide : 28+4 ≤ 36)).mp (g j u h).2⟩⟩

theorem maskedPoint (k : Fin 3) {n : ℕ} (d : Fin 4) (hq : n ≤ q) (v : Wave.valid q z) :
    Cut.Point k n 7 (deepAt (28+d.val)) (fun b => maskedTail q z d (routeOf k b)) := by
  intro b a r
  dsimp only [maskedTail,Cut.observedAt]
  split
  · exact Partial.point k 7 d b a r
  rename_i h
  have no (e : Cut.Extras k n) : ¬Cut.event k n (deepAt (28+d.val)) b a r e :=
    fun s => h (eventTest k d hq v s)
  simp [Masks.ind,no,avg]

#print axioms maskedPoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
