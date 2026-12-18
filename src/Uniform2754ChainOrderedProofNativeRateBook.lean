import Uniform2754ChainOrderedProofNativeMiniSheet
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
open Contacts Paths Finset Batch
open Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

structure Row (c : ℕ) where
  k : ℕ
  i : Bool
  e : ℕ
  l : ℕ
  prices : Bool → Fin 29 → ℕ
  exactAt : ∀ f s, prices f s=Ending.small c k i e l f s

def build (c k : ℕ) (i : Bool) (e l : ℕ) (lo hi : List ℕ)
    (h : ∀ (f : Bool) (s : Fin 29),
      (if f then hi else lo).getD s.val 0 = Ending.small c k i e l f s) : Row c :=
  ⟨k,i,e,l,fun f s => (if f then hi else lo).getD s.val 0,h⟩

abbrev Rows (c : ℕ) := ℕ → Bool → ℕ → ℕ → Option (Row c)

def cache (c : ℕ) (rows : Rows c) : Library 28 := fun k i e l =>
  match rows k i e l with
  | some a => if a.k=k ∧ a.i=i ∧ a.e=e ∧ a.l=l then a.prices else Ending.small c k i e l
  | none => Ending.small c k i e l

theorem cacheEq (c : ℕ) (rows : Rows c) : cache c rows = sliced c := by
  rw [←smallEq]
  funext k i e l f s
  unfold cache
  cases rows k i e l with
  | none => rfl
  | some a =>
    dsimp only
    split
    · next h =>
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      exact a.exactAt f s
    rfl

def replay (p : Fin 44) (b : Fin 11) (c u n : ℕ) (rows : Rows c) : Sheet where
  kept := fun i w => toll u b.val n w.k (Packed.detail u b.val n w)
    (Invoice.ready n p n w) (cache c rows w.k i)
  other := fun i k r => toll u b.val n k (Packed.pool u b.val n k r)
    (Invoice.readyPool n p n r) (cache c rows k i)

theorem replayEq (p : Fin 44) (b : Fin 11) (c u n : ℕ) (rows : Rows c) :
    replay p b c u n rows = Census.readySheet p b c u n := by
  rw [←skimEq]
  simp only [replay,skim,cacheEq]
theorem widthEq (p : Fin 44) (b : Fin 11) (c u v n : ℕ) (hb : 8 ≤ b.val) :
    Census.readySheet p b c u n = Census.readySheet p b c v n := by
  have hD : den u b.val=den v b.val := by unfold den;split_ifs <;> omega
  have hN : num u b.val=num v b.val := by unfold num;split_ifs <;> omega
  have hO : Packed.old u b.val=Packed.old v b.val := by funext _; exact hN
  rw [←trimEq,←trimEq]
  have same (k : ℕ) (L : List Packed.Pair) (J : TailTable) (A : RateTable 28) :
      toll u b.val n k L J A = toll v b.val n k L J A := by
    unfold toll
    simp only [hD]
    <;> rfl
  simp only [trimSheet,same,Packed.pool,Packed.detail,hD,hO]
  <;> rfl
#print axioms widthEq
#print axioms replayEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
