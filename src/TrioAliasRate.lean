import TrioExchange
import TrioGroupedRate
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 9000
open Trio.Joint
variable (i : Fin 31) (p : Phys)
def at43 (v : Path) := pos 16 (tag v 0) 13 2
def atChild (v : Path) := addr i v = dest i p ∨ addr i v = dest i (mate p)
private theorem same256 (x y a b : ℕ) (ha : a < 2) (hb : b < 2) :
    (2*x+a)%512=(2*y+b)%512 ∨ (2*x+a)%512=(2*y+(1-b))%512 ↔ x%256=y%256 := by
  have ee (m n : ℕ) (hn : n < 2) : (2*m+n)%512=2*(m%256)+n := by omega
  rw [ee x a ha,ee y b hb,ee y (1-b) (by omega)]
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> omega
theorem place (hi : layer i = 0) (v : Path) :
    atChild i p v ↔ at43 v % 256 = at43 (liftPath p) % 256 := by
  have ui : U i = 16 := by simp [U,hi]
  change addr i v = addr i (liftPath p) ∨ addr i v = addr i (swap (liftPath p)) ↔ _
  rw [Fin.ext_iff,Fin.ext_iff,addrVal,addrVal (liftPath p),addrFlip,ui]
  have hb (w : Path) : Whole2049.bit (tag w 0) 13 2 < 2 := Nat.mod_lt _ (by decide)
  have a := hb v
  have b := hb (liftPath p)
  exact same256 _ _ _ _ a b
theorem alignedSet (hi : layer i = 0) (B : Helpers i) :
    contacts i p B = univ.filter (fun n => at43 (B n)%256 = at43 (liftPath p)%256) := by
  ext n
  simp only [contacts,hits,mem_union,mem_filter,mem_univ,true_and]
  exact place i p hi _
def aliasMask (v : Path) := atChild i p v ∧ at43 v ≠ at43 (liftPath p)
theorem bothBits (hi : layer i = 0) (m : Pattern) (v : Path) :
    (if realizes v m ∧ aliasMask i p v then (1:ℚ) else 0) =
      (if realizes v m ∧ terminal v (at43 (liftPath p)) 0 then 1 else 0) +
      (if realizes v m ∧ terminal v (at43 (liftPath p)) 1 then 1 else 0) := by
  unfold aliasMask
  rw [place i p hi]
  let b := Whole2049.bit (tag v 0) (code 16 13) 2
  have hb : b < 2 := Nat.mod_lt _ (by decide)
  have e : (at43 v % 256 = at43 (liftPath p) % 256 ∧ at43 v ≠ at43 (liftPath p)) ↔
      aligned (at43 (liftPath p)) (pos 16 (tag v 0) 13 2) := Iff.rfl
  rw [e]
  unfold terminal
  rcases (show b=0 ∨ b=1 by omega) with h|h <;> unfold b at h <;> simp [h]

private theorem subMod (z : ℕ) : ((z:ℤ)-(z%2049:ℕ))%2049=0%2049 := by omega
theorem ordinaryAlias (hi : layer i = 0) (m : Pattern) (j : ℕ) (hl : m.rest=2*2^j)
    (init : m.marks = [] → m.same = true)
    (hy : 0 < at43 (liftPath p) ∧ at43 (liftPath p) < 2048)
    (hj : j < 44) (δ : ℤ) (hd : δ=1 ∨ δ= -1 ∨ δ=2 ∨ δ= -2)
    (start : ((finish m.start m.marks:ℤ)-Trio.Joint.read (liftPath p) (43-j))%2049 = δ%2049) :
    umean Path (fun v => if realizes v m ∧ aliasMask i p v then 1 else 0) ≤
      2 * (mass m * Trio.Joint.fee j δ) := by
  have eq : offset 13 + 2 = 43 := by
    have a := endOffset
    rw [show 14 = 13+1 from rfl,nextOffset] at a
    change offset 13 + 3 = 44 at a
    omega
  have stop : ((Trio.Joint.read (liftPath p) 43:ℤ)-at43 (liftPath p))%2049 = 0%2049 := by
    rw [at43,actual (liftPath p) 13 2 (by decide) (by decide),eq]
    exact subMod _
  rw [umean_congr (bothBits i p hi m),umean_add]
  rw [two_mul]
  exact add_le_add (groupedRate m (liftPath p) j (at43 (liftPath p)) 0 hl init hy hj δ 0 hd (by decide) start stop)
     (groupedRate m (liftPath p) j (at43 (liftPath p)) 1 hl init hy hj δ 0 hd (by decide) start stop)
theorem initialAlias (hi : layer i = 0) (m : Pattern) :
    umean Path (fun v => if realizes v m ∧ aliasMask i p v then 1 else 0) ≤
      2 * (15/16 * (8/3840)) := by
  have hy : at43 (liftPath p) < 2049 := by
    rw [at43,actual (liftPath p) 13 2 (by decide) (by decide)]
    exact Nat.mod_lt _ (by decide)
  rw [umean_congr (bothBits i p hi m),umean_add]
  rw [two_mul]
  exact add_le_add (Trio.Joint.different m (at43 (liftPath p)) 0 hy) (Trio.Joint.different m (at43 (liftPath p)) 1 hy)
#print axioms ordinaryAlias
#print axioms initialAlias
end
end Short2755.Primary.TrioCross
