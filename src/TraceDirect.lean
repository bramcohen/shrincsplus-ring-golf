import TraceGeometry
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

variable {q : ℕ} {B C : Fin q → Path} {x : Phys}
def same (x : Phys) (B C : Fin q → Path) := ∀ j, trace x (B j) = trace x (C j)

theorem sym {B C : Fin q → Path} (h : same x B C) : same x C B := fun j => (h j).symm

theorem visitMove (h : same x B C) {r d : ℕ} (hr : r<14) (hd : d<width 16 r) :
    visit 16 (sites B 0) r (d+1) (Rank.endpoint 16 (liftPath x) r d) →
    visit 16 (sites C 0) r (d+1) (Rank.endpoint 16 (liftPath x) r d) := by
  rintro ⟨_,⟨n,rfl⟩,v⟩
  exact ⟨_,⟨n,rfl⟩,keepVisit (h n) hr hd v⟩

theorem clearMove (h : same x B C) {d : ℕ} (hd : d<width 16 13) (hd1 : 1 ≤ d) :
    clear 16 (liftPath x) B 13 d → clear 16 (liftPath x) C 13 d := by
  change d<3 at hd
  rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
  · unfold clear
    rw [TrioRepair.projection,TrioRepair.projection]
    rintro ⟨_,⟨n,rfl⟩,v⟩
    have mv := lastEq (h n) (.inr v)
    exact ⟨_,⟨n,rfl⟩,mv.1.symm.trans v⟩
  · intro u
    exact .seen (visitMove h (by decide) hd (TrioRepair.bottom u))

theorem directMove (h : same x B C) (s : Index) (m : Fin q → Word) (a : Word) :
    localAt 16 (liftPath x) B s m a → localAt 16 (liftPath x) C s m a := by
  intro u r hr e d hd
  rcases u r hr e d hd with v | ⟨rfl,hd1,t⟩ | ⟨j,hj,v⟩
  · exact .inl (visitMove h hr hd v)
  · exact .inr (.inl ⟨rfl,hd1,clearMove h hd hd1 t⟩)
  · exact .inr (.inr ⟨j,keepSend (h j) hr hd hj,v⟩)

variable {i : Fin 31} {A D : Fin (load i) → Path}
theorem cutsEq (hi : layer i = 0) (h : same x A D) (R : Matrix (load i)) (s : Index) :
    cuts i A R x s = cuts i D R x s := by
  unfold cuts
  rw [hi,pow_zero,mul_one]
  unfold ratioAt
  apply umean_congr
  intro a
  rw [show localAt 16 (liftPath x) A s (R s) a = localAt 16 (liftPath x) D s (R s) a from
    propext ⟨directMove h _ _ _,directMove (sym h) _ _ _⟩]

theorem picks (hi : layer i = 0) (h : same x A D) :
    pick i A x = pick i D x := by
  funext s w
  unfold pick
  simp only [cutsEq hi h]

theorem homeVal (hi : layer i = 0) (v : Path) :
    (home i (pack v 0)).val = finishAt v := by
  change ownerAt (16*2^layer i) (tag v 0) 14 % 512 = _
  rw [hi,pow_zero,mul_one]
  change finishAt v % 512 = finishAt v
  rw [(endRead v).1,Nat.mod_mod]

theorem toTarget (hi : layer i = 0) (h : same x A D) (n : Fin (load i)) :
    home i (affix A 0 n) = dest i x → home i (affix D 0 n) = dest i x := by
  intro e
  have t : finishAt (A n)=finishAt (liftPath x) := by
    rw [←homeVal hi,←homeVal hi]
    exact congrArg Fin.val e
  apply Fin.ext
  change (home i (pack (D n) 0)).val = (home i (pack (liftPath x) 0)).val
  rw [homeVal hi,homeVal hi]
  exact (endMoves (h n) (.inr (.inr t))).1.symm.trans t

theorem occupancyEq (hi : layer i = 0) (h : same x A D) :
    occupancy i A (dest i x) = occupancy i D (dest i x) := by
  unfold occupancy count Active
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro n
  exact ⟨toTarget hi h n,toTarget hi (sym h) n⟩

theorem fixedValue (hi : layer i = 0) (h : same x A D) (terminalCost : ℕ → Curve) :
    avg (pick i A x) (terminalCost (occupancy i A (dest i x))) slots 0 =
    avg (pick i D x) (terminalCost (occupancy i D (dest i x))) slots 0 := by
  rw [picks hi h,occupancyEq hi h]
#print axioms fixedValue
end
end Short2755.Primary.Trio.Track
