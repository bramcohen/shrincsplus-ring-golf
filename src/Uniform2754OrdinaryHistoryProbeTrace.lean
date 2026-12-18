import Uniform2754OrdinaryHistoryProbeFront
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (j : ℕ) (r : Ticket)

def tracePrice : ℕ → AtomTrace → ℚ
  | 0,x => Masks.ind (allGates k j r x)
  | n+1,x => avg fun a => tracePrice n (unionTrace x (fires k j r a))

theorem traceFrom (n : ℕ) (x : AtomTrace) :
    billFrom k j r (reads k j r x) n = tracePrice k j r n x := by
  induction n generalizing x with
  | zero => rw [billFrom,atZero,readsIff,tracePrice]
  | succ n ih =>
    rw [billStep,tracePrice]
    apply congrArg avg
    funext a
    rw [joinedReports,ih]

theorem traceEmpty (n : ℕ) :
    probeOrdinary k j r n = tracePrice k j r n (fun _ => False) := by
  have h := traceFrom k j r n (fun _ => False)
  have e : reads k j r (fun _ => False) = fun _ => False := by
    funext q
    simp [reads]
  rw [billFrom,e,startStage] at h
  exact h

theorem traceCharge (n : ℕ) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun r => tracePrice k j r n (fun _ => False)) := by
  rw [expandOrdinary]
  simp_rw [traceEmpty]

def saturated (j : ℕ) (x : AtomTrace) : Atom → Prop
  | .turn i => x (.turn i)
  | .pair i y => x (.pair i y) ∨ j+1 < i ∧ i ≤ 45 ∧ frontGate x (45-i) (i+1) y
  | .last h => x (.last h)
  | .cover _ => False

theorem closurePreserves (x y : AtomTrace) (t n : ℕ) (z : Site) (h : t+n=46) :
    frontGate (unionTrace (saturated j x) y) n t z ↔
    frontGate (unionTrace x y) n t z := by
  induction n generalizing t z with
  | zero => simp [frontGate]
  | succ n ih =>
    rw [frontGate,frontGate]
    apply forall_congr'
    intro b
    rw [ih _ _ (by omega)]
    simp only [unionTrace,saturated]
    have m : frontGate x (45-t) (t+1) (step z b) →
        frontGate (unionTrace x y) n (t+1) (step z b) := by
      rw [show 45-t=n by omega,frontierIff,frontierIff]
      intro a u e
      obtain ⟨v,w,p⟩ := a u e
      exact ⟨v,w,Or.inl p⟩
    unfold unionTrace at m
    tauto

#print axioms traceCharge
#print axioms closurePreserves

theorem closeGates (x y : AtomTrace) :
    allGates k j r (unionTrace (saturated j x) y) ↔ allGates k j r (unionTrace x y) := by
  have a (i) (hi : i ≤ j) (b) :
      earlyGate k r (unionTrace (saturated j x) y) i b ↔ earlyGate k r (unionTrace x y) i b := by
    simp [earlyGate,unionTrace,saturated,show ¬j+1 < i+1 by omega]
  have h (i) (hi : i<44) :
      lateGate k r (unionTrace (saturated j x) y) i ↔ lateGate k r (unionTrace x y) i := by
    unfold lateGate
    rw [closurePreserves j x y _ _ _ (by omega)]
    rfl
  constructor
  · rintro ⟨lt,miss,pre,post,last⟩
    exact ⟨lt,fun e => miss (fun b => (a j le_rfl b).mpr (e b)),
      fun i g b => (a i g.le b).mp (pre i g b),
      fun i l g => (h i g).mp (post i l g),last⟩
  rintro ⟨lt,miss,pre,post,last⟩
  exact ⟨lt,fun e => miss (fun b => (a j le_rfl b).mp (e b)),
    fun i g b => (a i g.le b).mpr (pre i g b),
    fun i l g => (h i g).mpr (post i l g),last⟩

theorem traceClosure (x y : AtomTrace) (n : ℕ) :
    tracePrice k j r n (unionTrace (saturated j x) y) =
    tracePrice k j r n (unionTrace x y) := by
  induction n generalizing y with
  | zero => rw [tracePrice,tracePrice,closeGates]
  | succ n ih =>
    rw [tracePrice,tracePrice]
    apply congrArg avg
    funext a
    have e (w : AtomTrace) :
        unionTrace (unionTrace w y) (fires k j r a) = unionTrace w (unionTrace y (fires k j r a)) := by
      funext q
      simp only [unionTrace,or_assoc]
    rw [e,e x,ih]

#print axioms traceClosure
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
