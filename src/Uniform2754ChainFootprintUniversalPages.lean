import Uniform2754ChainFootprintUniversalLate
import Uniform2754ChainFootprintFourthCost
import Uniform2754ChainOrderedProofNativeFrame
import Uniform2754ChainPrefixProofSparseLookup

/-! The last pooled date in each late block. Supply the requested keys
    through the existing lastPool macro, then apply ready. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.UniversalPages
open Gather.Fourth Ending
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

abbrev Bill := ℕ → ℕ → ℕ → ℕ

def quoted (F : Gather.Fourth.Rates) (n b : ℕ) (J : Bill) : Sheet :=
  ⟨fun _ _ => 0, fun i k r => Gather.Fourth.price F 16 b n k r i (J r)⟩

theorem frames {n b u : ℕ} {A : Deck} {F : Gather.Fourth.Rates} {X : Library 28}
    {T : Sheet} {J : Bill} (hn : n ≤ 28) (hb : 5 ≤ b)
    (ok : Direct A 28 F) (fit : Matches A 28 (cells X))
    (link : ∀ i k r, T.other i k r =
      Memo.Contract.cost u b n 3 k i (Packed.pool u b n k r) (fun _ => J r) X)
    (L : List (Frame (poolCheck (quoted F n b J))))
    (bounds : ∀ x ∈ concat L, x.2.1+x.2.2.1 ≤ n) :
    ∀ x ∈ concat L, T.other x.1 x.2.1 x.2.2.1 = x.2.2.2 := by
  intro x m
  rw [link,← identified ok fit u b n _ _ _ _ hn hn (bounds x m) hb]
  exact concatOK L x m

def priced (n : ℕ) (b : Fin 11) (J : ℕ → TailTable) :=
  quoted Gather.Universal.Late.fourth n b.val (fun r => J r false)

def sheet (n : ℕ) (p : Fin 44) (b : Fin 11) :=
  priced n b (Ending.Invoice.readyPool n p n)

theorem entries (n : ℕ) (p : Fin 44) (b : Fin 11) (u : ℕ) (J : ℕ → TailTable)
    (same : ∀ r, J r = Ending.Invoice.readyPool n p n r)
    (hn : n ≤ 28) (hb : 5 ≤ b.val)
    (L : List (Frame (poolCheck (priced n b J))))
    (bounds : ∀ x ∈ concat L, x.2.1+x.2.2.1 ≤ n) :
    ∀ x ∈ concat L, (Census.readySheet p b 3 u n).other x.1 x.2.1 x.2.2.1 = x.2.2.2 := by
  have hj : J = Ending.Invoice.readyPool n p n := funext same
  subst J
  rw [← Memo.Contract.viewEq p b 3 u n (L:=sliced 3) (by decide) rfl]
  have a := Sparse.Port.physical_agrees 28 16 8
  have v := Gather.Universal.Late.fourth_valid a (le_refl 28)
  have h : Matches (Sparse.Port.physical 28 16 8) 28 (cells (sliced 3)) :=
    matches_last (le_refl 28)
      (fun k e l hk i o s => Sparse.lastRateOK a (le_refl 28) hk i o s)
  exact frames (J:=fun r => Ending.Invoice.readyPool n p n r false)
    (u:=u) hn hb v h (fun _ _ _ => rfl) L bounds

theorem pooled (n : ℕ) (p : Fin 44) (b : Fin 11) (u : ℕ) (J : ℕ → TailTable)
    (same : ∀ r, J r = Ending.Invoice.readyPool n p n r)
    (hn : n ≤ 28) (hb : 5 ≤ b.val)
    (L : List (Frame (poolCheck (priced n b J))))
    (bounds : ∀ x ∈ concat L, x.2.1+x.2.2.1 ≤ n)
    (T : Sheet) (eq : T.other = (Census.readySheet p b 3 u n).other) :
    Sparse.Checks (Sparse.fromRows [] (concat L)) T := by
  apply Sparse.fromRowsOK [] _ (by simp)
  rw [eq]
  exact entries n p b u J same hn hb L bounds

theorem ready (n : ℕ) (p : Fin 44) (b : Fin 11) (u : ℕ)
    (hn : n ≤ 28) (hb : 5 ≤ b.val)
    (L : List (Frame (poolCheck (sheet n p b))))
    (bounds : ∀ x ∈ concat L, x.2.1+x.2.2.1 ≤ n) :
    Sparse.Checks (Sparse.fromRows [] (concat L)) (Census.readySheet p b 3 u n) :=
  pooled n p b u (Ending.Invoice.readyPool n p n) (fun _ => rfl) hn hb L bounds _ rfl

#print axioms frames
#print axioms entries
#print axioms pooled
#print axioms ready
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.UniversalPages
