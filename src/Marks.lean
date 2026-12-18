import TrioGroupedRate
import RepairGeometry
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

abbrev Token := Fin 2049 × Fin 2
abbrev Tape := ℕ → Option Token
def edge (v : Path) (n : ℕ) : Token :=
  (⟨Joint.read v n%2049, Nat.mod_lt _ (by decide)⟩,
   ⟨Joint.read v (n+1)%2, Nat.mod_lt _ (by decide)⟩)

structure Pack where
  rest : ℕ
  pos : 0 < rest
  marks : List Mark

def scan (f : Tape) (start gap : ℕ) : ℕ → Pack
  | 0 => ⟨2^gap,by positivity,[]⟩
  | k+1 => match f start with
    | none => scan f (start+1) (gap+1) k
    | some a =>
      let p := scan f (start+1) 0 k
      ⟨p.rest,p.pos,⟨gap,a.1,a.2⟩::p.marks⟩

theorem span (f : Tape) (start gap k : ℕ) :
    size (scan f start gap k).rest (scan f start gap k).marks = 2^(gap+k) := by
  induction k generalizing start gap with
  | zero => rfl
  | succ k ih =>
    cases e : f start with
    | none =>
      simp only [scan,e]
      rw [ih,show gap+1+k=gap+(k+1) by omega]
    | some a =>
      simp only [scan,e,Joint.size,Mark.L]
      rw [ih,zero_add,pow_add,pow_succ]
      ring

theorem lastFree (f : Tape) (start gap k : ℕ) (h : f (start+k) = none) :
    (scan f start gap (k+1)).rest = 2*((scan f start gap (k+1)).rest/2) := by
  induction k generalizing start gap with
  | zero =>
    simp only [Nat.add_zero] at h
    simp only [scan,h,pow_succ]
    omega
  | succ k ih =>
    have eq : f (start+1+k)=none := by rwa [show start+1+k=start+(k+1) by omega]
    cases e : f start with
    | none => simpa only [scan,e] using ih (start+1) (gap+1) eq
    | some a => simpa only [scan,e] using ih (start+1) 0 eq

theorem locateAux (n r : ℕ) (hr : r ≤ 14) (hn : n < offset r) :
    ∃ a d, a < r ∧ d < width 16 a ∧ n = offset a + d := by
  induction r with
  | zero => simp [offset] at hn
  | succ r ih =>
    by_cases h : n < offset r
    · obtain ⟨a,d,u,v,e⟩ := ih (by omega) h
      exact ⟨a,d,by omega,v,e⟩
    · rw [nextOffset] at hn
      exact ⟨r,n-offset r,by omega,by omega,by omega⟩

theorem realize (f : Tape) (v : Path) (agree : ∀ n a, f n=some a → edge v n = a)
    (start gap k : ℕ) (h : start+k = 44) :
    visits (scan f start gap k).rest v (scan f start gap k).marks := by
  induction k generalizing start gap with
  | zero => exact True.intro
  | succ k ih =>
    cases e : f start with
    | none =>
      simp only [scan,e]
      exact ih _ _ (by omega)
    | some a =>
      have he := agree start a e
      obtain ⟨r,d,hr,hd,en⟩ := locateAux start 14 le_rfl (by rw [endOffset]; omega)
      simp only [scan,e,visits]
      refine ⟨⟨r,d,hr,hd,?_,?_,?_⟩,ih _ _ (by omega)⟩
      · rw [span,show 44-(offset r+d+1)=0+k by omega]
      · rw [actual v r d hr hd,←en]
        exact congrArg (fun z : Token => z.1.val) he
      · rw [wireBit v hr hd,←en]
        exact congrArg (fun z : Token => z.2.val) he

def pattern (x : Phys) (same : Bool) (f : Tape) : Pattern :=
  ⟨x.1,same,(scan f 0 0 44).marks,(scan f 0 0 44).rest,(scan f 0 0 44).pos,span f 0 0 44⟩

theorem prefixMarks (x : Phys) (v : Path) (f : Tape)
    (agree : ∀ n a, f n=some a → edge v n = a) :
    realizes v (pattern x (decide (v.1.val%16=x.1.val)) f) := by
  refine ⟨?_,realize f v agree 0 0 44 rfl⟩
  simp only [pattern,decide_eq_true_eq]
  split <;> assumption

#print axioms prefixMarks
#print axioms lastFree
end
end Short2755.Primary.Trio.Track
