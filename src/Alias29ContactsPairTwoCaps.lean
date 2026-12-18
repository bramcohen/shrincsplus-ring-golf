import Alias29ContactsCaps
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Finset Contacts
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def targetAt (u v : Bool) : End := ⟨0,u,v,⟨0,0,22,by decide,by decide,rfl⟩⟩
def boxCap : Option ℕ → Option ℕ → Option ℕ → ℕ
  | some r,some s,some t => rect r s t
  | _,_,_ => 0
def sectionCount (a b : End) (u v : Bool) :=
  let t := targetAt u v
  boxCap (capR a b t) (capS a b t) (capT a b t)
def countBoth (a b : End) :=
  sectionCount a b false false + sectionCount a b false true +
  sectionCount a b true false + sectionCount a b true true

theorem pickMax {a b n : ℕ} (x y : Bool) (l : a≤n) (r : b≤n) :
    ∀ k, pick x y a b=some k → k≤n := by
  cases x <;> cases y <;> simp [pick,l,r]
theorem boundR (a b t : End) : ∀ k, capR a b t=some k → k≤11 := by
  unfold capR
  split
  · simp
  exact pickMax _ _ a.word.first b.word.first
theorem boundS (a b t : End) : ∀ k, capS a b t=some k → k≤13 := by
  unfold capS
  split
  · simp
  exact pickMax _ _ a.word.second b.word.second
theorem boundT (a b t : End) : ∀ k, capT a b t=some k → k≤22 := by
  unfold capT
  have ha := a.word.total
  have hb := b.word.total
  split
  · rename_i k h
    have y := pickMax _ _ (show a.word.c ≤ 22 by omega) (show b.word.c ≤ 22 by omega) k h
    simpa using y
  split <;> simp

theorem capCount (r s t : Option ℕ) (hr : ∀ k, r=some k → k≤11)
    (hs : ∀ k, s=some k → k≤13) (ht : ∀ k, t=some k → k≤22) :
    boxCap r s t = ∑ i : Rank, if permitted (first i.1) r ∧ permitted (second i.1) s ∧
      permitted (third i.1) t then 1 else 0 := by
  cases r with
  | none => cases s <;> cases t <;> simp [boxCap,permitted]
  | some r =>
    cases s with
    | none => cases t <;> simp [boxCap,permitted]
    | some s =>
      cases t with
      | none => simp [boxCap,permitted]
      | some t =>
        rw [boxCap,physicalRect (hr r rfl) (hs s rfl) (ht t rfl)]
        apply sum_congr rfl
        intro i _
        simp [permitted]

theorem sectionEq (a b : End) (u v : Bool) :
    sectionCount a b u v = ∑ i : Rank, if Guard (both a b) (realize 0 (u,v,i)) then 1 else 0 := by
  dsimp only [sectionCount]
  rw [capCount _ _ _ (boundR a b _) (boundS a b _) (boundT a b _)]
  apply sum_congr rfl
  intro i _
  simp only [testCaps]
  rfl

theorem countActual (a b : End) :
    countBoth a b = ∑ i : Column, if Guard (both a b) (realize 0 i) then 1 else 0 := by
  simp only [countBoth,sectionEq,Fintype.sum_prod_type,Fintype.sum_bool]
  omega
#print axioms countActual
end Short2755.Primary.RootGame.Alias29.FastPairs
