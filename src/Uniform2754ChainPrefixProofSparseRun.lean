import Uniform2754ChainPrefixProofSparseLookup
import Uniform2754ChainPrefixProofCrowd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
open Finset Contacts Paths _root_.Alias29.Radix
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
section
def plus (A B : PartialPage) : PartialPage where
  kept i w := add (A.kept i w) (B.kept i w)
  other i k r := add (A.other i k r) (B.other i k r)

def pad (P : PartialPage) (v : ℕ) : PartialPage where
  kept i w := add (P.kept i w) (some v)
  other i k r := add (P.other i k r) (some v)

theorem padOK {P : PartialPage} {S : Sheet} (h : Checks P S) (v : ℕ) :
    Checks (pad P v) (spare S v) :=
  ⟨fun _ _ => addOK (h.left _ _) (literal _),fun _ _ _ => addOK (h.right _ _ _) (literal _)⟩

def merge (s : List (Fin 44)) (F : Fin 44 → PartialPage) : PartialPage :=
  s.foldr (fun j P => plus (F j) P) ⟨fun _ _ => some 0,fun _ _ _ => some 0⟩

theorem mergeOK {F : Fin 44 → PartialPage} {S : Fin 44 → Sheet}
    (s : List (Fin 44)) (nd : s.Nodup) (h : ∀ j ∈ s, Checks (F j) (S j)) :
    Checks (merge s F) (combined s.toFinset S) := by
  induction s with
  | nil =>
    constructor
    · intro i w
      simp only [combined,List.toFinset_nil,sum_empty]
      exact literal 0
    intro i k r
    simp only [combined,List.toFinset_nil,sum_empty]
    exact literal 0
  | cons j s ih =>
    obtain ⟨nj,ds⟩ := List.nodup_cons.mp nd
    have nm : j ∉ s.toFinset := by simpa using nj
    have front := h j (List.mem_cons_self ..)
    have tail := ih ds (fun t e => h t (List.mem_cons_of_mem _ e))
    constructor
    · intro i w
      simp only [combined,List.toFinset_cons,sum_insert nm]
      exact addOK (front.left i w) (tail.left i w)
    intro i k r
    simp only [combined,List.toFinset_cons,sum_insert nm]
    exact addOK (front.right i k r) (tail.right i k r)

theorem advanceWith {u b n : ℕ} (hu : Width u) {A B : Deck}
    (a : Agrees A n u b) (d : Agrees B n u b) (C : Switches) (bits : ℕ)
    {P : PartialPage} {S : Sheet} (h : Checks P S) :
    Checks (advance u b n A C (raisePage P)) (nextSheet u b n bits B C (boosted S)) := by
  have eq := (packetStep (Packed.denPos hu b) a bits C (boosted S)).symm.trans
    (packetStep (Packed.denPos hu b) d bits C (boosted S))
  have ok := advanceOK u b n A C (raisePage P) (raiseOK h) bits
  constructor
  · intro i w
    rw [←show (nextSheet u b n bits A C (boosted S)).kept i w =
       (nextSheet u b n bits B C (boosted S)).kept i w from
        congrArg (fun Y => Y.detailed i false w) eq]
    exact ok.left _ _
  intro i k r
  rw [←show (nextSheet u b n bits A C (boosted S)).other i k r =
       (nextSheet u b n bits B C (boosted S)).other i k r from
        congrArg (fun Y => Y.pooled i false k r) eq]
  exact ok.right _ _ _

#print axioms mergeOK
#print axioms advanceWith
end

def opening (u n : ℕ) (P : PartialPage) :=
  series (fun k => times (n.choose k) (times ((u-1)^(n-k))
    ((raisePage P).kept false (origin k)))) (n+1)

theorem openingOK {P : PartialPage} {S : Sheet} (h : Checks P S) (u n : ℕ) :
    Sound (opening u n P) (first u n S) := by
  unfold opening first Packed.beginning
  apply seriesOK
  intro k _
  exact timesOK _ (timesOK _ ((raiseOK h).left _ _))

variable (u n : ℕ) (b : Fin 11) (bits : ℕ) (A B : ℕ → Deck) (C : Switches)

abbrev Cache := ℕ → Fine × Pool

def loadStep (F : Cache) (j : ℕ) : PartialPage := fromRows (F j).1 (F j).2

def ticket (F : Cache) (P : PartialPage) (v j : ℕ) :=
  accept (pad (advance u j n (A j) C (raisePage P)) v) (F j).1 (F j).2

def audit (F : Cache) (P : PartialPage) (v : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => audit F P v d &&
      ticket u n A C F (if d=0 then P else loadStep F (b.val-d)) v (b.val-(d+1))

def cached (F : Cache) (P : PartialPage) (d : ℕ) :=
  if d=0 then P else loadStep F (b.val-d)

variable {P : PartialPage} {S : Sheet} {F : Cache}
  (hu : Width u) (a : ∀ j, j < b.val → Agrees (A j) n u j)
  (z : ∀ j, j < b.val → Agrees (B j) n u j)
  (h : Checks P S)
include hu a z h

theorem checkRun (d : ℕ) (hd : d≤b.val)
    (ok : audit u n b A C F P 0 d = true) :
    Checks (cached b F P d) (runSheet u n b bits B C S d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [audit,Bool.and_eq_true] at ok
    have next := advanceWith hu (a (b.val-(d+1)) (by omega)) (z _ (by omega)) C bits
      (ih (by omega) ok.1)
    have row := storeRows (padOK next 0) (F:=(F (b.val-(d+1))).1) (G:=(F (b.val-(d+1))).2) ok.2
    rw [runSheet]
    exact row

theorem checkBatched (v d : ℕ) (hd : d≤b.val)
    (ok : audit u n b A C F P v d = true) :
    Checks (cached b F P d) (batchedRun u n b bits B C v S d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [audit,Bool.and_eq_true] at ok
    have next := advanceWith hu (a (b.val-(d+1)) (by omega)) (z _ (by omega)) C bits
      (ih (by omega) ok.1)
    rw [batchedRun]
    exact storeRows (padOK next v) (F:=(F (b.val-(d+1))).1) (G:=(F (b.val-(d+1))).2) ok.2

#print axioms checkRun
#print axioms checkBatched
#print axioms openingOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
