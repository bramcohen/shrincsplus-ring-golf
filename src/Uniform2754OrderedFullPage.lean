import Uniform2754OrderedFullTag
import Uniform2754ChainPrefixProofLastUpper
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open Packed
variable {N : ℕ}

variable  {V : (Fin n → Status) → ℚ}
    {J : Window → TailTable} {F : ℕ → ℕ → TailTable} {D : ℕ}

def restricted (b : ℕ) (w : Window) (V : (Fin n → Status) → ℚ) (g : Fin n → Status) :=
  if FullTag b g w then V g else 0

theorem tag_after (h : FullTag b.val g w) (mark : Marks (Fin n)) (r : Fin n → Choice) :
    FullTag b.val (afterwards b.val g mark r) w := by
  intro i age
  simp only [afterwards,Status.after] at age ⊢
  split_ifs at age ⊢
  · exact h i age
  · simp [ageAt] at age
  · simp [ageAt] at age

theorem last_restricted (h : FullTag b.val g w) (i j : Bool) :
    Native.last b c u (restricted b.val w V) i j g = Native.last b c u V i j g := by
  simp only [Native.last,Native.menuFee,restricted,if_pos (tag_after h _ _)]

theorem fullPage (hu : Width u) (hn : n ≤ N) (hb : 2 ≤ b.val) (hc : c<4)
    (ok : Dominates b u w (restricted b.val w V) (bill (J w) D))
    (F : ℕ → ℕ → TailTable) (i j : Bool) (h : Tracks b.val g w) (tag : FullTag b.val g w) :
    Native.last b c u V i j g ≤
      decode (Packed.scale u b.val n D) (page b n u (library N b c) J F).detailed i j w := by
  rw [←last_restricted tag]
  have hw := h.size
  rw [Fintype.card_fin] at hw
  have hd := Packed.denPos hu b.val
  have len := fineSize u b.val n w hw
  rw [←detailEq u b.val n w hd,List.length_map] at len
  refine (Wide.finePrice hu (canonical N _) hn h ok c i j).trans ?_
  rw [←detailEq u b.val n w hd]
  exact branchLe (J w) D hn hb hc _ hd (by omega)

#print axioms fullPage
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
