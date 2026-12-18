import Pulse
import Signal
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

attribute [local irreducible] edge Joint.read wire lowPos lastBit

theorem boundedShift (a t : Token) (c : touch a t) :
    ∃ δ : ℤ, -2 ≤ δ ∧ δ ≤ 2 ∧ shift a t=δ%2049 := by
  have r:=sideRange t
  by_cases e : a.1=t.1
  · rcases shared a t e with u|u
    · exact ⟨0,by norm_num,by norm_num,by rw [shift,u.2.1,sub_self]⟩
    · exact ⟨side t,by omega,by omega,u.2.2⟩
  rcases (foreign e c).2 with u|u|u
  · exact ⟨0,by norm_num,by norm_num,by simpa using u⟩
  · exact ⟨side t,by omega,by omega,u⟩
  · exact ⟨2*side t,by omega,by omega,u⟩

theorem boundSites (v x : Path) (n j : ℕ) (h : n+1+j=43) (h6 : j≤6)
    (c : touch (edge v n) (edge x n)) :
    ∃ δ : ℤ, -192 ≤ δ ∧ δ ≤ 192 ∧
      ((lowPos v:ℤ)-lowPos x)%2049=δ%2049 := by
  obtain ⟨d,u,w,e⟩ := boundedShift _ _ c
  have f : rel (edge v (n+1)) (edge x (n+1)) = d%2049 := by
    rw [relative]
    rw [shift,edgeChild _ _ (by omega),edgeChild _ _ (by omega)] at e
    omega
  have g := toGap v x (n+1) j (by omega) d f
  rw [h,rel,(Prod.mk.inj (rawEnd v)).1,(Prod.mk.inj (rawEnd x)).1] at g
  have small : (2:ℕ)^j ≤ 64 := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h6
  have s : (2:ℤ)^j ≤ 64 := by exact_mod_cast small
  have b : -192 ≤ d*2^j+((Joint.read v 43%2^j:ℕ):ℤ)-((Joint.read x 43%2^j:ℕ):ℤ) ∧
      d*2^j+((Joint.read v 43%2^j:ℕ):ℤ)-((Joint.read x 43%2^j:ℕ):ℤ) ≤ 192 := by
    have a := Nat.mod_lt (Joint.read v 43) (show 0 < (2:ℕ)^j by positivity)
    have z := Nat.mod_lt (Joint.read x 43) (show 0 < (2:ℕ)^j by positivity)
    have r := mul_le_mul_of_nonneg_right w (show 0 ≤ (2:ℤ)^j by positivity)
    have t := mul_le_mul_of_nonneg_right u (show 0 ≤ (2:ℤ)^j by positivity)
    omega
  exact ⟨_,b.1,b.2,g⟩

theorem difference (x : Phys) :
    ∃ d : ℤ, -1 ≤ d ∧ d ≤ 1 ∧ ((wanted x:ℤ)-other x)%2049=d%2049 := by
  let p := pos 16 (tag (liftPath x) 0) 13 1
  let b := Whole2049.bit (tag (liftPath x) 0) (code 16 13) 1
  have a : b < 2 := Nat.mod_lt _ (by decide)
  unfold wanted lowPos other
  change ∃ d : ℤ, -1 ≤ d ∧ d ≤ 1 ∧
    ((((2*p+b)%2049:ℕ):ℤ) - (((2*p+(1-b))%2049:ℕ):ℤ))%2049=d%2049
  exact ⟨2*(b:ℤ)-1,by omega,by omega,by omega⟩

theorem noSpacing (x y z δ d : ℤ)
    (a : -192 ≤ δ) (b : δ ≤ 192) (e : (x-y)%2049=δ%2049)
    (p : -1 ≤ d) (q : d ≤ 1) (r : (y-z)%2049=d%2049)
    (t : 256 ≤ (x-z)%2049 ∧ (x-z)%2049 ≤ 1793) : False := by
  have eq : (x-z)%2049=(δ+d)%2049 := by
    rw [show x-z = x-y+(y-z) by ring,Int.add_emod,e,r,←Int.add_emod]
  rw [eq] at t
  have : (δ+d)/2049=0 ∨ (δ+d)/2049= -1 := by omega
  omega

theorem noJointAlias (v : Path) (x : Phys) (n j : ℕ) (h : n+1+j=43) (h6 : j≤6)
    (c : touch (edge v n) (edge (liftPath x) n))
    (hy : 0<wanted x ∧ wanted x<2048) (hz : 0<other x ∧ other x<2048) :
    echo x v = none := by
  obtain ⟨δ,a,b,e⟩ := boundSites v (liftPath x) n j h h6 c
  change ((lowPos v:ℤ)-wanted x)%2049=δ%2049 at e
  have lt : lowPos v < 2049 := by
    rw [←(Prod.mk.inj (rawEnd v)).1]
    exact ((edge v 43).1).isLt
  rw [echo]
  split
  · rfl
  · rename_i ne
    split
    · rename_i eq
      have t := spacing hy lt ⟨eq,fun u => ne (.inl u)⟩
      exact (noSpacing _ _ _ _ 0 a b e (by norm_num) (by norm_num) (by rw [sub_self]) t).elim
    · split
      · rename_i eq
        obtain ⟨d,p,q,r⟩ := difference x
        have t := spacing hz lt ⟨eq,fun u => ne (.inr u)⟩
        exact (noSpacing _ _ _ _ _ a b e p q r t).elim
      · rfl
#print axioms noJointAlias
end
end Short2755.Primary.Trio.Track
