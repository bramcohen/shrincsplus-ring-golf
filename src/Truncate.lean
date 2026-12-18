import Windows
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
attribute [local irreducible] edge Joint.read wire lowPos lastBit

theorem trailing (f : Tape) (n g k : ℕ) :
    ((scan f n g k).rest = 2^(g+k) ∧ ∀ a, n ≤ a → a < n+k → f a=none) ∨
    (∃ a, n ≤ a ∧ a < n+k ∧ f a≠none ∧ (∀ i, a < i → i < n+k → f i=none) ∧
      (scan f n g k).marks ≠ [] ∧ (scan f n g k).rest = 2^(n+k-a-1)) := by
  induction k generalizing n g with
  | zero => left; exact ⟨rfl,fun _ _ _ => by omega⟩
  | succ k ih =>
    cases e : f n with
    | none =>
      simp only [scan,e]
      rcases ih (n+1) (g+1) with a|⟨i,l,r,t,u,m,s⟩
      · left
        rw [a.1,show g+1+k=g+(k+1) by omega]
        refine ⟨rfl,?_⟩
        intro i hi h
        by_cases p : i=n
        · rwa [p]
        exact a.2 i (by omega) (by omega)
      · right
        rw [show n+(k+1)=n+1+k by omega]
        exact ⟨i,by omega,r,t,u,m,s⟩
    | some b =>
      right
      simp only [scan,e]
      rcases ih (n+1) 0 with a|⟨i,l,r,t,u,m,s⟩
      · refine ⟨n,le_rfl,by omega,by rw [e];simp,fun i p q => a.2 i p (by omega),by simp,?_⟩
        rw [a.1,show 0+k=n+(k+1)-n-1 by omega]
      · rw [show n+(k+1)=n+1+k by omega]
        exact ⟨i,by omega,r,t,u,by simp,s⟩

def cut (x : Phys) (v : Path) : Tape :=
  fun n => if n < 42 ∧ touch (edge v n) (edge (liftPath x) n) then some (edge v n) else none
def cutStart (x : Phys) (v : Path) := decide (v.1.val%16=x.1.val)
def bucket (x : Phys) (w : Path) (v : Path) := cutStart x v = cutStart x w ∧ cut x v = cut x w
def headPattern (x : Phys) (w : Path) := pattern x (cutStart x w) (cut x w)

theorem realizesHead (x : Phys) (w v : Path) (a : bucket x w v) : realizes v (headPattern x w) := by
  rw [headPattern,←a.1,←a.2]
  apply prefixMarks
  intro n b h
  rw [cut] at h
  split at h
  · exact Option.some.inj h
  · contradiction

theorem duration (x : Phys) (w : Path) :
    ∃ j, 1≤j ∧ j<44 ∧ (headPattern x w).rest = 2*2^j ∧
      (j≤7 → (headPattern x w).marks ≠ [] ∧ ∀ v, bucket x w v →
        touch (edge v (42-j)) (edge (liftPath x) (42-j)) ∧
        (2≤j → child (edge v (42-j)) ≠ child (edge (liftPath x) (42-j)))) := by
  rcases trailing (cut x w) 0 0 44 with a|⟨n,l,r,t,u,m,s⟩
  · exact ⟨43,by decide,by decide, a.1.trans (by decide : (2:ℕ)^(0+44)=2*2^43),by omega⟩
  have k : n<42 := by
    by_contra a
    exact t (if_neg (fun e => a e.1))
  refine ⟨42-n,by omega,by omega,?_,?_⟩
  · rw [headPattern,pattern]
    simp only
    rw [s,show 0+44-n-1=42-n+1 by omega,pow_succ,mul_comm]
  · intro h
    refine ⟨m,?_⟩
    intro v b
    rw [show 42-(42-n)=n by omega]
    constructor
    · rw [←b.2,cut] at t
      split at t
      · rename_i hc; exact hc.2
      · contradiction
    · intro h2 d
      have c := nextMatch v (liftPath x) n (by omega) d
      have z := u (n+1) (by omega) (by omega)
      rw [←b.2,cut,if_pos ⟨by omega,Or.inl c⟩] at z
      contradiction
#print axioms duration
#print axioms realizesHead
end
end Short2755.Primary.Trio.Track
