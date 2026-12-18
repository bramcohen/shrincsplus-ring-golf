import JointLedger
import TraceExact
namespace Short2755.Primary.Trio.Track
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] edge taps echo lowPos pos Rank.endpoint trace profile
attribute [local instance] records
variable {i : Fin 31} {x : Phys} {A D : Helpers i}

theorem forcedMove (hi : layer i = 0) (h : same x A D) (R : Matrix (load i)) (s : Index) (a : Word) :
    forced i A R x s a → forced i D R x s a := by
  have e : TrioCross.U i = 16 := by rw [TrioCross.U,hi,pow_zero,mul_one]
  unfold forced
  rw [e]
  intro u r hr c d hd ne
  rcases u r hr c d hd ne with v | ⟨rfl,hd1,t⟩ | ⟨j,hj,v⟩
  · exact .inl (visitMove h hr hd v)
  · exact .inr (.inl ⟨rfl,hd1,clearMove h hd hd1 t⟩)
  · exact .inr (.inr ⟨j,keepSend (h j) hr hd hj,v⟩)

theorem joinedEq (hi : layer i = 0) (h : same x A D) (R : Matrix (load i)) :
    joined i A R x = joined i D R x := by
  unfold joined
  congr 1
  apply prod_congr rfl
  intro s _
  apply umean_congr
  intro a
  rw [show forced i A R x s a ↔ forced i D R x s a from
    ⟨forcedMove hi h R s a,forcedMove hi (sym h) R s a⟩]

theorem contactMove (hi : layer i = 0) (h : same x A D) (j : Fin (load i)) :
    j ∈ contacts i x A → j ∈ contacts i x D := by
  simp only [contacts,hits,mem_union,mem_filter,mem_univ,true_and]
  rintro (e|e)
  · exact .inl (toTarget hi h j e)
  · right
    have mateEq := (TrioCross.sibling i x).left
    rw [show TrioCross.U i = 16 by rw [TrioCross.U,hi,pow_zero,mul_one]] at mateEq
    have k : finishAt (A j) = Rank.endpoint 16 (liftPath x) 13 2 := by
      rw [←homeVal hi,mateEq]
      exact congrArg Fin.val e
    apply Fin.ext
    rw [addr,homeVal hi,←(endMoves (h j) (.inl k)).1,k,mateEq]

theorem scoreEq (hi : layer i = 0) (h : same x A D) (R : Matrix (load i)) :
    fullScore i FullGuard.keep x A R = fullScore i FullGuard.keep x D R := by
  have eq : contacts i x A = contacts i x D :=
    Finset.ext fun j => ⟨contactMove hi h j,contactMove hi (sym h) j⟩
  unfold fullScore exactCoin
  rw [eq,joinedEq hi h R]

variable (i : Fin 31) (x : Phys)
def siblingBill := ∑ w : Witness i x,
  umean (Matrix (load i)) (fullScore i FullGuard.keep x (replay i x w)) * ∏ j, law (w j)

theorem siblingExact (hi : layer i = 0) :
    umean (Helpers i) (fun B => umean (Matrix (load i)) (fullScore i FullGuard.keep x B)) =
      siblingBill i x := by
  unfold siblingBill
  rw [←pushforward i x (fun w => umean (Matrix (load i)) (fullScore i FullGuard.keep x (replay i x w)))]
  apply umean_congr
  intro B
  apply umean_congr
  intro R
  exact scoreEq hi (show same x B (replay i x (describe i x B)) from
    fun j => (reproduces (token x (B j))).symm) R

def siblingBound (a b : ℕ) := ∀ p, siblingBill i p ≤
    ActiveCert.size i / 2^48 * Trio.envelope (Trio.scaledOut a) (Trio.scaledOut b) p

theorem siblingCap (hi : layer i = 0) {a b : ℕ} (h : siblingBound i a b) :
    TrioCross.cap i (fullScore i FullGuard.keep) a b :=
  fun p => (siblingExact i p hi).le.trans (h p)

theorem jointInputs
    (u : siblingBound 6 31122398 6047846323)
    (v : siblingBound 7 56690458 10687364659)
    (w : siblingBound 8 101305099 18520534825)
    (a : jointEstimate 6) (b : jointEstimate 7) (c : jointEstimate 8) :
    FullGuard.JointInputs :=
  ⟨siblingCap _ (by decide) u,siblingCap _ (by decide) v,siblingCap _ (by decide) w,a,b,c⟩

#print axioms siblingExact
#print axioms jointInputs
end
end Short2755.Primary.Trio.Track
