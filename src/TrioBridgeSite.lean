import TrioBridgeGeom
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
theorem helperSite (p : Path) (r d : ℕ) (hr : r<13) (hd : d<width 16 r) (s : ℕ)
    (h : pos 16 (tag p 0) r (d+1)=s ∨ endpoint 16 p r d=s) :
    s=prefixNum (wire p) (offset r+d+1)%2049 ∨ s=flippedEnd (prefixNum (wire p) (offset r+d+1)) := by
  let b := Whole2049.bit (tag p 0) (code 16 r) d
  change step 16 r d (pos 16 (tag p 0) r d) b=s ∨
      step 16 r d (pos 16 (tag p 0) r d) (1-b)=s at h
  unfold b step at h
  rw [if_neg (by omega),Trio.Joint.actual p _ _ (by omega) hd,Trio.Joint.wireBit p (by omega) hd] at h
  have ht := Trio.Joint.offLe (r:=r+1) (by omega)
  rw [Trio.Joint.nextOffset] at ht
  have q := Trio.Joint.quotient p (x:=offset r+d) (y:=1) (by omega)
  rw [pow_one] at q
  have aux (n z : ℕ) : (2*(n%2049)+z)%2049=(2*n+z)%2049 := by
    rw [←Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
  rw [aux,aux,←q] at h
  have eq (n : ℕ) : 2*(n/2)+n%2=n := by omega
  rw [eq] at h
  exact h.imp Eq.symm Eq.symm

variable (i : Fin 31) (B : Helpers i) (R : Matrix (load i))
theorem hasSite (hi : layer i=0) (p : Phys) (hp : p ∈ supported i B R)
    (r d : ℕ) (hr : r<13) (hd : d<width 16 r) :
    ∃ j, supplies (prefixNum (encode p) (offset r+d+1)) (prefixNum (wire (B j)) (offset r+d+1)) := by
  have h := supportSite i B R hi p hp r d hr hd
  rw [siteBits p r d hr hd] at h
  rcases mem_union.mp h with h|h
  · obtain ⟨j,_,e⟩ := mem_image.mp h
    exact ⟨j,helperSite _ _ _ hr hd _ (.inl e)⟩
  obtain ⟨j,_,e⟩ := mem_image.mp h
  exact ⟨j,helperSite _ _ _ hr hd _ (.inr e)⟩
theorem middleSites (hi : layer i=0) (n : ℕ) (hn : n ∈ middleKeys i B R) :
    (∃ j, supplies n ((wire (B j)).val/32768)) ∧
    (∃ j, close n ((wire (B j)).val/32768)) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  have obs := hasSite i B R hi p (mem_filter.mp hp).1
  have one := obs 8 2 (by decide) (by decide)
  have two := obs 9 0 (by decide) (by decide)
  obtain ⟨j,hj⟩ := two
  have z := successor _ _ hj
  simp only [prefixNum,Nat.div_div_eq_div_mul] at one z
  exact ⟨one,j,z⟩
#print axioms middleSites
end Window
end
end Short2755.Primary.TrioCross
