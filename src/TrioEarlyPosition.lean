import TrioEarlyLeft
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
namespace Early
def startCan (z a : ℕ) := z ∈ band (64*(a/2)) 64
def midPath (a z : ℕ) := if h : ∃ m, m/64=a/2 ∧ flippedEnd m=z then h.choose else 0
def site (b : Bool) (u : ℕ) := if b then flippedEnd (u/64) else u/64%2049
def endSet (u : ℕ) :=
  ((range 65) ×ˢ ({1,2048}:Finset ℕ)).image fun p : ℕ × ℕ =>
    (2017*((2*(u/2)+1)+2049-p.1)+p.2)%2049
theorem endSize (u) : (endSet u).card ≤ 130 := by
  exact card_image_le.trans (by simp)
theorem bandSize (a b) : (band a b).card ≤ b := card_image_le.trans (card_range _).le
theorem toss64 (n) : toss n/64=n/64 := by unfold toss; omega
theorem toss2048 (n) : toss n/2048=n/2048 := by unfold toss; omega
theorem flipUnique (x y) (a : x/2048=y/2048) (b : flippedEnd x=flippedEnd y) : x=y := by
  have e : toss x/2048=toss y/2048 := by rw [toss2048,toss2048,a]
  change toss x%2049=toss y%2049 at b
  exact tossInj (by omega)
theorem midHit (z n a : ℕ) (p : n/4096=a/2) (e : flippedEnd (n/64)=z) :
    midPath a z=n/64 ∧ startCan z a := by
  have d : n/64/64=a/2 := by rw [Nat.div_div_eq_div_mul]; exact p
  have existsKey : ∃ m, m/64=a/2 ∧ flippedEnd m=z := ⟨_,d,e⟩
  constructor
  · rw [midPath,dif_pos existsKey]
    have h := existsKey.choose_spec.1.trans d.symm
    exact flipUnique _ _ (by omega) (existsKey.choose_spec.2.trans e.symm)
  · have l : toss (n/64)/64=a/2 := (toss64 _).trans d
    refine mem_image.mpr ⟨toss (n/64)%64,mem_range.mpr (by omega),?_⟩
    rw [←l,Nat.div_add_mod]
    exact e

private theorem endInverse (u y t : ℕ) (ht : t<65)
    (h : (64*y+t)%2049=(2*(u/2)+1)%2049) :
    (2017*((2*(u/2)+1)+2049-t))%2049=y%2049 := by
  have h1 : (2*(u/2)+1+2049-t)%2049=(64*y)%2049 := by omega
  rw [←Nat.mul_mod_mod,h1,Nat.mul_mod_mod,←Nat.mul_assoc]
  omega

theorem endHit (z n u : ℕ) (h : supplies n u) (e : flippedEnd (n/64)=z) :
    z ∈ endSet u := by
  have eq : ∃ t<65, (64*(n/64)+t)%2049=(2*(u/2)+1)%2049 := by
    have key := toss64 n
    have alt : toss n%2049=(2*(u/2))%2049 ∨ toss n%2049=(2*(u/2)+1)%2049 := by
      change toss n%2049=u%2049 ∨ toss n%2049=toss u%2049 at h
      rcases h with h|h
      · rw [h]
        rcases (show u%2=0 ∨ u%2=1 by omega) with a|a
        · exact Or.inl (congrArg (fun z => z%2049) (show u=2*(u/2) by omega))
        exact Or.inr (congrArg (fun z => z%2049) (show u=2*(u/2)+1 by omega))
      rw [h]
      unfold toss
      rcases (show u%2=0 ∨ u%2=1 by omega) with a|a <;> simp [a]
    rcases alt with a|a
    · refine ⟨toss n%64+1,by omega,?_⟩
      rw [←Nat.add_assoc,←key,Nat.div_add_mod,←Nat.mod_add_mod,a,Nat.mod_add_mod]
    exact ⟨toss n%64,by omega,by rw [←key,Nat.div_add_mod,a]⟩
  obtain ⟨t,ht,eq⟩ := eq
  have inv := endInverse _ _ _ ht eq
  have move : ∃ k ∈ ({1,2048}:Finset ℕ), (n/64+k)%2049=z := by
    rw [←e,flippedEnd]
    rcases (show n/64%2=0 ∨ n/64%2=1 by omega) with a|a
    · exact ⟨1,by simp,by omega⟩
    exact ⟨2048,by simp,by omega⟩
  obtain ⟨k,hk,b⟩ := move
  refine mem_image.mpr ⟨(t,k),mem_product.mpr ⟨mem_range.mpr ht,hk⟩,?_⟩
  simp only
  rw [←Nat.mod_add_mod,inv,Nat.mod_add_mod,b]
#print axioms endHit
end Early
end Window
end
end Short2755.Primary.TrioCross
