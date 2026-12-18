import Uniform2754OrdinaryHistoryNamed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

def turned (f : FrameOf) (p : Path) (t n : ℕ) : Bits n :=
  fun i => f.turnBit (p.dir (t+i.val))

theorem unturn (f : FrameOf) (b : Bool) : f.turnBit (f.turnBit b) = b := by
  cases h : f.reverse <;> simp [FrameOf.turnBit,h]

theorem flight {f : FrameOf} {p : Path} {a t x : ℕ}
    (start : f.atSite a (p.site t) x) (n : ℕ) :
    f.atSite (a+n) (p.site (t+n)) (↑(x*2^n+encode n (turned f p t n) : ℕ)) := by
  induction n with
  | zero => simpa [encode] using start
  | succ n ih =>
    have e := f.stepSite ih (f.turnBit (p.dir (t+n)))
    rw [unturn,←p.follows] at e
    rw [←Nat.add_assoc,←Nat.add_assoc,encode]
    change f.atSite _ _ (↑(x*2^(n+1)+(2*encode n (turned f p t n) +
      (f.turnBit (p.dir (t+n))).toNat):ℕ))
    rw [show x*2^(n+1)+(2*encode n (turned f p t n)+(f.turnBit (p.dir (t+n))).toNat)
       = 2*(x*2^n+encode n (turned f p t n))+(f.turnBit (p.dir (t+n))).toNat by ring]
    push_cast at e ⊢
    exact e

def index (f : FrameOf) (p : Path) (t n : ℕ) : Fin (2^n) :=
  ⟨encode n (turned f p t n),small ..⟩

theorem landing {f : FrameOf} {p : Path} {a t x y n : ℕ}
    (start : f.atSite a (p.site t) x)
    (stop : f.atSite (a+n) (p.site (t+n)) y) (hy : y < 2049) :
    (x*2^n + (index f p t n).val)%2049 = y := by
  have v := (flight start n).symm.trans stop
  change ((↑(x*2^n + (index f p t n).val : ℕ) : ℤ)%2049 = (y : ℤ)%2049) at v
  omega

variable {X : Type} {f : FrameOf} {p : X → Path} {S T : Finset X} {a t x y n : ℕ} {M : ℚ}

theorem flightSparse (old : Sparse p blank S t M) (sub : T ⊆ S)
    (start : ∀ i ∈ T,f.atSite a ((p i).site t) x)
    (stop : ∀ i ∈ T,f.atSite (a+n) ((p i).site (t+n)) y)
    (hy : y < 2049) (endtime : t+n ≤ 44) :
    Sparse p blank T (t+n) (M * hit x n y) := by
  intro U u e
  unfold hit
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,←pow_add,
    show 44-(t+n)+n=44-t by omega,mul_comm M]
  refine groupCount (fun i => index f (p i) t n) U _ (fun i h =>
    mem_filter.mpr ⟨mem_univ _,landing (start i (u h)) (stop i (u h)) hy⟩) M _ ?_
  intro V v eq
  apply old V (v.trans (u.trans sub))
  intro i hi j hj
  refine ⟨rfl,?_⟩
  intro l h h'
  by_cases b : l < t+n
  · have q := faithful n (congrArg Fin.val (eq i hi j hj))
    have w := congrFun q (⟨l-t,by omega⟩ : Fin n)
    change f.turnBit ((p i).dir (t+(l-t))) = f.turnBit ((p j).dir (t+(l-t))) at w
    simpa only [unturn,Nat.add_sub_of_le h] using congrArg f.turnBit w
  exact (e i (v hi) j (v hj)).2 l (by omega) h'

#print axioms flightSparse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
