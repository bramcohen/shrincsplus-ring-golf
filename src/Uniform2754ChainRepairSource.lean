import Uniform2754ChainRepairRewind
import Uniform2754ChainRepairWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
abbrev Seed := Site × Tape
def play (s : Seed) := through s.2 s.1
def early (d : ℕ) (x : Seed) : Fin (2+d) → Bool := fun i =>
  if e : i.val<2 then x.2 ⟨i.val,by omega⟩ else bitAt x.2 (i.val-2)

theorem bitRound (t : Fin 46) (x : Tape) : bitAt x (45-t.val)=x t := by
  apply congrArg x
  exact Fin.ext (by dsimp;omega)

theorem freeSource {S : Finset Seed} {d : ℕ} (h : d≤44)
    (atOne : ∀ x∈S,∀ y∈S,(play x).site d=(play y).site d) :
    Sparse play blank S d (2^46) := by
  intro T sub e
  have inj : Set.InjOn (early d) (T:Set Seed) := by
    intro x hx y hy eq
    have sv : x.2=y.2 := by
      funext i
      by_cases low : i.val<2
      · have q := congrFun eq ⟨i.val,by omega⟩
        simpa only [early,dif_pos low] using q
      rw [←bitRound i x.2,←bitRound i y.2]
      by_cases l : 45-i.val<d
      · have q := congrFun eq ⟨2+(45-i.val),by omega⟩
        simpa only [early,dif_neg (by omega : ¬2+(45-i.val)<2),Nat.add_sub_cancel_left] using q
      exact (e x hx y hy).2 _ (by omega) (by omega)
    have m : motion x.2 x.1 d=motion y.2 y.1 d := atOne x (sub hx) y (sub hy)
    rw [sv] at m
    exact Prod.ext ((travel _ _).1 m) sv
  have card : T.card ≤ 2^(2+d) := by
    simpa [Fintype.card_fun] using card_le_card_of_injOn (early d) (s:=T)
      (t:=univ) (fun _ _ => mem_univ _) inj
  have a : (T.card:ℚ)≤ 2^(2+d) := by exact_mod_cast card
  calc
    _ ≤ (2:ℚ)^(2+d)*2^(44-d) := mul_le_mul_of_nonneg_right a (by positivity)
    _ = _ := by rw [←pow_add,show 2+d+(44-d)=46 by omega]

theorem freeClub {S : Finset Seed} {i j n : ℕ} (l : i<36) (h : j≤8)
    (m : ∀ x∈S,inGroup (play x) w i 8 j n) :
    Club play w S i j (2^46) :=
  ⟨l,h,by positivity,fun x hx => inGroup.hit (m x hx),fun _ _ e => freeSource (by omega) e⟩

theorem freePair {S T : Finset Seed} {i j : ℕ} (l : i<36) (g : 1≤j) (h : j≤7)
    (m : ∀ x∈S,inGroup (play x) w i 8 j (Wide.Repair.width j))
    (v : ∀ x∈T,inGroup (play x) w i 8 (j+1) (Wide.Repair.width j)) :
    PairGroup play w S T i j (2^46) :=
  ⟨g,h,freeClub l (by omega) m,freeClub l (by omega) v,m,v⟩
#print axioms freeSource
#print axioms freePair
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

