import Uniform2754ChainOrderedProofNativeContractSheet
import Uniform2754ChainOrderedProofNativePageLiteral
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open _root_.Alias29.Radix

abbrev Grid := ℕ → Bool → ℕ → Bool → Bool → ℕ → ℕ

def sheet (X : Library 28) : Grid := fun k i d o j e =>
  encode (if j then 2^768 else 1) (min 29 (k+d+1)) (rates (X k i) d o e)

def due (A : RateTable 28) (k d : ℕ) (o : Bool) (w : ℕ → ℕ) (v : Bool → ℕ → ℕ)
    (pay : ℕ → ℕ) :=
  let h := min 29 (k+d+1)
  let a := if weighted d w (v false) < 2^768 then
    let z := weighted d w (v true)
    fun s => z / (2^768)^s % (2^768)
  else fun s => weighted d w (fun e => rates A d o e s)
  ∑ s ∈ range h, if a s=0 then 0 else a s * pay s

theorem dueEq (X : Library 28) (k d : ℕ) (i o : Bool) (w : ℕ → ℕ) (pay : ℕ → ℕ) :
    due (X k i) k d o w (sheet X k i d o) pay =
      fee (min 29 (k+d+1)) d w (rates (X k i) d o) pay := by
  rfl

def spent (u b n c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable)
    (X : Library 28) (G : Grid) :=
  if 1<c ∧ L.length≤n ∧ 0<den u b then
    let R := Packed.base L
    let Z := Packed.packed L n
    ∑ d ∈ range (L.length+1),
      den u b^(n-d)*((16*radix b)^(n-(k+d)) *
        ∑ o, due (X k i) k d o (fun e => unpack R Z (Kernel.slot n d e))
          (G k i d o) (J o (k+d)))
  else Brief.charge u b n c k i L J X

def compact (p : Fin 44) (b : Fin 11) (c u n : ℕ) (X : Library 28) (G : Grid) : Sheet where
  kept := fun i w => spent u b.val n c w.k i (Packed.detail u b.val n w)
    (Invoice.ready n p n w) X G
  other := fun i k r => spent u b.val n c k i (Packed.pool u b.val n k r)
    (Invoice.readyPool n p n r) X G

theorem compactEq (p : Fin 44) (b : Fin 11) (c u n : ℕ) {X : Library 28} {G : Grid}
    (hc : c<4) (ok : X=sliced c) (eg : G=sheet X) :
    compact p b c u n X G = Census.readySheet p b c u n := by
  rw [eg,←viewEq p b c u n hc ok]
  rfl

def cell (G : Grid) (k d : ℕ) (i o j : Bool) (z e : ℕ) :=
  if e≤d then digit (if j then 768*(k+d+1) else 768) z e else G k i d o j e

def propose (G : Grid) (k d : ℕ) (i o j : Bool) :=
  (List.range (d+1)).foldr (fun e z =>
    G k i d o j e + (z <<< (if j then 768*(k+d+1) else 768))) 0

structure Line (G : Grid) (k d : ℕ) (i o j : Bool) where
  value : ℕ → ℕ
  checked : value=G k i d o j

def save (G : Grid) (k d : ℕ) (i o j : Bool) (z : ℕ)
    (ok : ∀ e ∈ range (d+1),cell G k d i o j z e=G k i d o j e) :
    Line G k d i o j where
  value := cell G k d i o j z
  checked := by
    funext e
    by_cases h : e≤d
    · exact ok e (mem_range.mpr (by omega))
    simp [cell,h]

macro "cacheLine " g:ident k:num d:num i:term:arg o:term:arg j:term:arg : term =>
  `(save $g $k $d $i $o $j (pageLiteral (propose $g $k $d $i $o $j)) (by decide +kernel))

structure Stored (G : Grid) where
  get : ∀ k i d o j, Line G k d i o j

def stored {G : Grid} (B : Stored G) : Grid := fun k i d o j => (B.get k i d o j).value

theorem storedEq {G : Grid} (B : Stored G) : stored B=G := by
  funext k i d o j
  exact (B.get k i d o j).checked

#print axioms compactEq
#print axioms storedEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
