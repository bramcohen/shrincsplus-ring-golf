import Uniform2754OrdinaryHistoryProbeCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


abbrev AtomTrace := Atom → Prop
def unionTrace (x y : AtomTrace) := fun q => x q ∨ y q
def reads (k : Fin 3) (j : ℕ) (r : Ticket) (x : AtomTrace) : Claims :=
  fun q => ∃ z ∈ compileProbe k j r q,x z

variable (k : Fin 3) (j : ℕ) (r : Ticket) (x : AtomTrace)

theorem joinedReports (a : Ticket) :
    combineProbe (reads k j r x) (probe k j r a) =
      reads k j r (unionTrace x (fires k j r a)) := by
  funext q
  simp only [combineProbe,reads,probeHit,unionTrace,and_or_left,exists_or]

def reached (ys : List Bool) (t : ℕ) (z : Site) :=
  ∃ a ∈ tests ys t z,x a

theorem hitTail (b : Bool) (ys : List Bool) (t : ℕ) (z : Site) :
    reached x (b::ys) t z ↔
    x (.pair t (step z b)) ∨ reached x ys (t+1) (step z b) := by
  rw [reached,tests,exists_mem_insert]
  rfl

def frontGate : ℕ → ℕ → Site → Prop
  | 0,_,_ => False
  | n+1,t,z => ∀ b,x (.pair t (step z b)) ∨ frontGate n (t+1) (step z b)

theorem frontierIff (n t : ℕ) (z : Site) :
    frontGate x n t z ↔ ∀ ys : List Bool,ys.length=n → reached x ys t z := by
  induction n generalizing t z with
  | zero =>
    constructor
    · intro h;exact False.elim h
    intro e
    simpa [reached,tests] using e [] rfl
  | succ n ih =>
    rw [frontGate]
    constructor
    · intro h ys e
      cases ys with
      | nil => simp at e
      | cons b ys =>
        rw [hitTail]
        exact (h b).imp_right fun f => (ih _ _).mp f ys (by simpa using e)
    intro h b
    by_cases e : x (.pair t (step z b))
    · exact Or.inl e
    right
    apply (ih _ _).mpr
    intro ys g
    exact ((hitTail x b ys t z).mp (h (b::ys) (by simp [g]))).resolve_left e

def earlyGate (i : ℕ) (b : Bool) :=
  x (.turn i) ∨ x (.pair (i+1) (step (Sibling (Event.path k r) i) b))
def lateGate (i : ℕ) :=
  x (.turn i) ∨ frontGate x (45-i) (i+1) (Sibling (Event.path k r) i)

theorem readEarly (i : ℕ) (hi : i ≤ j) (b : Bool) :
    reads k j r x (.early i b) ↔ earlyGate k r x i b := by
  simp [reads,compileProbe,earlyGate,hi]

theorem readLate (i : ℕ) (lo : j ≤ i) (hi : i<44) :
    (∀ ys : List Bool,ys.length=45-i → reads k j r x (.later i ys)) ↔ lateGate k r x i := by
  rw [lateGate,frontierIff]
  constructor
  · intro e
    by_cases d : x (.turn i)
    · exact Or.inl d
    right
    intro ys h
    simpa [reads,compileProbe,lo,hi,h,d,reached] using e ys h
  intro e ys h
  simpa [reads,compileProbe,lo,hi,h,reached] using e.imp_right (fun f => f ys h)

def allGates :=
  j<44 ∧ ¬(∀ b,earlyGate k r x j b) ∧
    (∀ i < j,∀ b,earlyGate k r x i b) ∧
    (∀ i,j ≤ i → i<44 → lateGate k r x i) ∧ ∀ h,x (.last h)

theorem readsIff : enough j (reads k j r x) ↔ allGates k j r x := by
  constructor
  · rintro ⟨lt,miss,pre,post,last⟩
    exact ⟨lt,fun e => miss (fun b => (readEarly k j r x j le_rfl b).mpr (e b)),
      fun i h b => (readEarly k j r x i h.le b).mp (pre i h b),
      fun i l h => (readLate k j r x i l h).mp (post i l h),
      fun h => by simpa [reads,compileProbe] using last h⟩
  rintro ⟨lt,miss,pre,post,last⟩
  exact ⟨lt,fun e => miss (fun b => (readEarly k j r x j le_rfl b).mp (e b)),
    fun i h b => (readEarly k j r x i h.le b).mpr (pre i h b),
    fun i l h => (readLate k j r x i l h).mpr (post i l h),
    fun h => by simpa [reads,compileProbe] using last h⟩

#print axioms joinedReports
#print axioms readsIff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
