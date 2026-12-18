import TrioJointPrice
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
open Shared RootIndividual
namespace Window
open Trio.Joint (wire Wire encode offset)
def start (u : ℕ) := (8*u+2045)%2049
def landing (u k : ℕ) := (2*((start u+k/2)%2049)+k%2)%512
def decode (u k : ℕ) : ℕ × ℕ :=
  if k<8 then ((u+1024)%2049,k) else if k<24 then (u,k-8) else ((u+1025)%2049,k-16)
def address (v : ℕ × ℕ) := (2*((8*v.1+v.2/2)%2049)+v.2%2)%512
def keys (u : ℕ) (A : Finset ℕ) := (range 32).filter fun k => landing u k ∈ A
def pairCount (u j : ℕ) := (keys u {j}).card
def seam (u : ℕ) := if 2034 ≤ start u then 1 else 0

theorem decodeAddr (u k : ℕ) (hk : k<32) : address (decode u k) = landing u k := by
  unfold decode address landing start
  rw [Nat.mod_add_mod]
  have aux (x y : ℕ) : (8*(x%2049)+y)%2049=(8*x+y)%2049 := by
    rw [←Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
  split_ifs
  · simp only [aux]
    rw [show (8*(u+1024)+k/2)%2049=(8*u+2045+k/2)%2049 by omega]
  · change (2*((8*u+(k-8)/2)%2049)+(k-8)%2)%512=_
    rw [show (8*u+(k-8)/2)%2049=(8*u+2045+k/2)%2049 by omega,
        show (k-8)%2=k%2 by omega]
  · simp only [aux]
    rw [show (8*(u+1025)+(k-16)/2)%2049=(8*u+2045+k/2)%2049 by omega,
        show (k-16)%2=k%2 by omega]

theorem inWindow (x u t : ℕ) (hx : x<2049) (hu : u<2049) (ht : t<16)
    (h : (2*x+(1-t/8))%2049=2*u%2049 ∨ (2*x+(1-t/8))%2049=(2*u+1)%2049) :
    ∃ k<32, decode u k = (x,t) := by
  have a : x=u ∨ (x=(u+1024)%2049 ∧ t<8) ∨ (x=(u+1025)%2049 ∧ 8≤t) := by
    have a : (2*x+(1-t/8))/2049=0 ∨ (2*x+(1-t/8))/2049=1 := by omega
    have b : (2*u)/2049=0 ∨ (2*u)/2049=1 := by omega
    have c : (2*u+1)/2049=0 ∨ (2*u+1)/2049=1 := by omega
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> omega
  rcases a with e|⟨e,b⟩|⟨e,b⟩
  · refine ⟨t+8,by omega,?_⟩
    simp [decode,show ¬t+8<8 by omega,show t+8<24 by omega,e]
  · exact ⟨t,by omega,by simp [decode,b,e]⟩
  · exact ⟨t+16,by omega,by simp [decode,show ¬t+16<8 by omega,show ¬t+16<24 by omega,e]⟩

private theorem repeatOnly (s t v : ℕ) (hs : s<2049) (ht : t<32) (hv : v<32)
    (h : (2*((s+t/2)%2049)+t%2)%512 = (2*((s+v/2)%2049)+v%2)%512) (ne : t ≠ v) :
    2034 ≤ s ∧ (2*((s+t/2)%2049)+t%2)%512 < 2 ∧ (s+t/2)/2049 ≠ (s+v/2)/2049 := by
  have aux (x y : ℕ) : (2*x+y%2)%512=2*(x%256)+y%2 := by omega
  rw [aux,aux] at h
  have same : ((s+t/2)%2049)%256 = ((s+v/2)%2049)%256 := by omega
  have k : (s+t/2)%2049 = (s+v/2)%2049 ∨
      ((s+t/2)%2049=2048 ∧ (s+v/2)%2049=0) ∨ ((s+t/2)%2049=0 ∧ (s+v/2)%2049=2048) := by
    have a : (s+t/2)/2049=0 ∨ (s+t/2)/2049=1 := by omega
    have b : (s+v/2)/2049=0 ∨ (s+v/2)/2049=1 := by omega
    rcases a with a|a <;> rcases b with b|b <;> omega
  rw [aux]
  rcases k with k|k|k <;> omega

theorem countBound (u : ℕ) (A : Finset ℕ) :
    (keys u A).card ≤ A.card + (if 2034 ≤ start u then (A ∩ range 2).card else 0) := by
  let key (k : ℕ) := if (start u + k/2)/2049 = 0 ∨ 2034 > start u ∨ 2 ≤ landing u k
    then Sum.inl (α:=ℕ) (β:=ℕ) (landing u k) else Sum.inr (landing u k)
  let space := A.disjSum (if 2034 ≤ start u then A ∩ range 2 else ∅)
  have maps : Set.MapsTo key ↑(keys u A) ↑space := by
    intro k hk
    have a := (mem_filter.mp hk).2
    unfold key
    split
    · simpa [space] using a
    · rename_i h
      simp [space,show 2034 ≤ start u by omega,a,show landing u k < 2 by omega]
  have inj : Set.InjOn key ↑(keys u A) := by
    intro k hk l hl e
    have a := mem_range.mp (mem_filter.mp hk).1
    have b := mem_range.mp (mem_filter.mp hl).1
    have s : start u<2049 := Nat.mod_lt _ (by decide)
    by_contra ne
    unfold key at e
    split_ifs at e <;> simp only [Sum.inl.injEq,Sum.inr.injEq] at e
    all_goals
      have r := repeatOnly (start u) k l s a b e ne
      change 2034 ≤ start u ∧ landing u k < 2 ∧ _ at r
      omega
  apply (card_le_card_of_injOn key maps inj).trans
  unfold space
  rw [card_disjSum]
  split <;> simp

theorem singleCount (u j : ℕ) : pairCount u j ≤ 1 + seam u := by
  have e := countBound u {j}
  rw [card_singleton] at e
  unfold pairCount seam
  split_ifs at * <;> try assumption
  exact e.trans (Nat.add_le_add_left ((card_le_card inter_subset_left).trans (card_singleton j).le) _)
#print axioms singleCount
end Window
end
end Short2755.Primary.TrioCross
