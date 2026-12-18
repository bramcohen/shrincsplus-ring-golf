import Uniform2754BlockCut
import Uniform2754BlockLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {H : Type} [Fintype H] {r : H → Run} {b : ℕ} {p : H → Path} {w : Path}
variable (m : ∀ j,Models (p j) w (4*b) (r j))
variable (u : H → ℕ → ℕ) (v : ℕ → ℕ)

def blockTags (b : ℕ) (u : H → ℕ → ℕ) (h : H) (i : Fin 4) := u h (4*b+i.val)
def blockTarget (b : ℕ) (v : ℕ → ℕ) (i : Fin 4) := v (4*b+i.val)

theorem payEmit (x y : Site) (d e : Bool) (a b : ℕ) :
    pays (emit x d y e) a b ↔ step x d=step y (!e) ∨ step x (!d)=step y (!e) ∧ b ≤ a := by
  rw [paysBid,bidEq]
  split_ifs <;> simp_all

omit [Fintype H] in
include m in
theorem physical (i : Fin 4) :
    exactAt r (blockTags b u) (blockTarget b v) i ↔
    Direct (paths p) w u v (4*b+i.val) := by
  have one (j : H) :
      pays ((r j).atSlot i.val) (blockTags b u j i) (blockTarget b v i) ↔
      ((p j).site (4*b+i.val+1)=Sibling w (4*b+i.val) ∨
        step ((p j).site (4*b+i.val)) (!((p j).dir (4*b+i.val)))=Sibling w (4*b+i.val) ∧
        v (4*b+i.val) ≤ u j (4*b+i.val)) := by
    rw [←(m j).2 _ i.isLt,slot,event,payEmit,Path.follows]
    rfl
  simp_rw [exactAt,one]
  rw [exists_or]
  rfl

include m in
theorem incoming :
    old r 0 = univ.filter (fun h => (p h).site (4*b)=w.site (4*b)) := by
  ext j
  simp only [old,mem_filter,mem_univ,true_and,(current w b (m j)).1]
  cases r j <;> simp [original,Run.atSlot,Event.central] <;> split_ifs <;> first | rfl | omega

include m in
theorem outgoing :
    survivors r = (univ.filter (fun h => (p h).site (4*(b+1))=w.site (4*(b+1)))).card := by
  rw [survivors,card_eq_sum_ones,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [Run.endStay _ _ (m j).1,if_congr (current w b (m j)).2 rfl rfl]
  cases ((r j).atSlot 3).live <;> rfl

include m in
theorem freshUsed :
    fresh r = univ.filter (fun j => ∃ d∈range 4,Used (paths p) w (4*b+d) j) := by
  ext j
  simp only [fresh,mem_filter,mem_univ,true_and,eventUsed p w m,ne_eq,(current w b (m j)).1]
  cases r j <;> simp [activation,Run.atSlot,Event.central] <;> split_ifs <;> first | rfl | omega | simp

theorem earlyDark {j : ℕ} {X : Finset (Fin 4)} (h : X.Nonempty) (l : j < (X.min' h).val) :
    ((Run.initial j).atom 2).stay=0 ∧ ∀ i∈X,(Run.initial j).atSlot i.val=.silent := by
  have u := (X.min' h).isLt
  refine ⟨by simp [Run.atom,Run.streak,show j≠4 by omega],?_⟩
  intro i e
  have g : (X.min' h).val ≤ i.val := X.min'_le _ e
  simp [Run.atSlot,show ¬i.val<j by omega,show i.val≠j by omega]

include m in
theorem physicalCut (X : Finset (Fin 4)) (F : ℕ → ℚ) (nn : ∀ n,0 ≤ F n) :
    (if ∀ i∈X,Direct (paths p) w u v (4*b+i.val) then
      F (univ.filter (fun h => (p h).site (4*(b+1))=w.site (4*(b+1)))).card else 0) ≤
    (if ∀ i∈X,cutAt r (blockTags b u) (blockTarget b v) i then F (survivors r) else 0) := by
  simp_rw [←physical m u v,←outgoing m]
  exact weighted _ _ _ _ _ nn

theorem keptRange (r : H → Run) (tag : H → Fin 4 → ℕ) (target : Fin 4 → ℕ)
    (X : Finset (Fin 4)) (h : X.Nonempty) :
    noHitCut r tag target X ↔ noHitExact r tag target X ∧
      (old r (X.min' h)).card ∈ range (min ((old r 0).card+1) (8-(fresh r).card)) := by
  have z := card_le_card (oldMono r (show (0 : Fin 4) ≤ X.min' h from Fin.zero_le _))
  rw [earliest _ _ _ _ h,_root_.Alias29.U2754.BlockLift.active_set,mem_filter,mem_range]
  rw [and_iff_right (Nat.lt_succ_of_le z)]

theorem realizable (p : H → Path) (w : Path) (b : ℕ) :
    ∃ r : H → Run, (∀ j,Models (p j) w (4*b) (r j)) ∧
      (∀ X : Finset (Fin 4),∀ F : ℕ → ℚ,(∀ n,0 ≤ F n) →
        (if ∀ i∈X,Direct (paths p) w u v (4*b+i.val) then
           F (univ.filter (fun h => (p h).site (4*(b+1))=w.site (4*(b+1)))).card else 0) ≤
        (if ∀ i∈X,cutAt r (blockTags b u) (blockTarget b v) i then F (survivors r) else 0)) := by
  choose r m using fun h => classify (p h) w (4*b)
  exact ⟨r,m,physicalCut m u v⟩

#print axioms realizable
#print axioms physicalCut
#print axioms freshUsed
#print axioms incoming
#print axioms keptRange
#print axioms earlyDark
end
end Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
