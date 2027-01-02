import SignLogInstalledGridCount2752

/-! Restrict adaptive exchange to D and reindex ordinary assignments jointly with the suffix. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf Finset
open _root_.Alias29.U2752
open _root_.Alias29.U2754.Images (RawTable gather request unpackCoefficients install select gather_bij read_installed untouched)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open _root_.Alias29.U2752.Coupled (Adaptive Cells dest destFull dest_at dest_same dest_fresh exchange exchange_injective)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000


variable {D F : Finset Query} {N : ℕ} {E : Type}

abbrev Plan (D : Finset Query) (N : ℕ) := Adaptive (A := BitVec 256) D N

def clip (D : Finset Query) (q : Option Query) : Option Query :=
  q.bind fun x => if x ∈ D then some x else none

theorem clip_eq (q : Option Query) (x : Query) :
    clip D q = some x ↔ q = some x ∧ x ∈ D := by
  cases q with
  | none => simp [clip]
  | some y =>
    by_cases hy : y ∈ D
    · simp [clip,hy]
      exact fun e => e ▸ hy
    · simp [clip,hy]
      exact fun e => e ▸ hy

def restrictPlan (D : Finset Query) (s : Plan F N) : Plan D N where
  k d j := clip D (s.k d j)
  pre _ _ _ h := congrArg (clip D) (s.pre _ _ _ h)
  inN _ _ _ h := ((clip_eq _ _).mp h).2
  distinct d i j q h k := s.distinct d i j q ((clip_eq _ _).mp h).1 ((clip_eq _ _).mp k).1

def idle (D : Finset Query) (N : ℕ) : Plan D N where
  k _ _ := none
  pre _ _ _ _ := rfl
  inN _ _ _ h := by cases h
  distinct _ _ _ _ h _ := by cases h

abbrev LocalPool (E : Type) (D : Finset Query) (N : ℕ) := E × Choices D N

variable (s : LocalPool E D N → Plan D N)

def move (x : LocalPool E D N) : LocalPool E D N :=
  (x.1, exchange (s x) x.2)

/-- Selecting the plan may inspect ordinary words away from the scheduled
reads. Changing those reads or the tape preserves the plan function. -/
def Stable : Prop := ∀ x y : LocalPool E D N, y.1 = x.1 →
    (∀ e : D, (∀ j, (s x).k x.2.2 j ≠ some e.val) → y.2.1 e = x.2.1 e) →
    s y = s x

theorem moved_plan (st : Stable s) (x : LocalPool E D N) : s (move s x) = s x := by
  refine st x _ rfl ?_
  intro e he
  change dest (s x) x.2.1 x.2.2 e = _
  unfold dest
  rw [dif_neg (not_exists.mpr he)]

theorem move_bijective [Finite E] (st : Stable s) : Function.Bijective (move s) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have same := (moved_plan s st x).symm.trans ((congrArg s h).trans (moved_plan s st y))
  have eq : exchange (s x) x.2 = exchange (s y) y.2 := congrArg Prod.snd h
  rw [same] at eq
  have he := congrArg Prod.fst h
  exact Prod.ext he (exchange_injective (s y) eq)


theorem move_idle (x : LocalPool E D N) (h : s x = idle D N) :
    (move s x).2.1 = x.2.1 := by
  funext e
  change dest (s x) x.2.1 x.2.2 e = _
  rw [h]
  simp [dest, idle]

theorem changed (x : LocalPool E D N) (e : D) (j : Fin N)
    (h : (s x).k x.2.2 j = some e.val) :
    (move s x).2.1 e = x.2.2 j :=
  dest_at (s x) x.2.1 x.2.2 h e.property

theorem unchanged (x : LocalPool E D N) (e : D)
    (h : ∀ j, (s x).k x.2.2 j ≠ some e.val) :
    (move s x).2.1 e = x.2.1 e := by
  change dest (s x) x.2.1 x.2.2 e = _
  unfold dest
  rw [dif_neg (not_exists.mpr h)]


theorem move_installed (x : LocalPool E D N) (A : Plan F N) (hp : s x = restrictPlan D A)
    (sd : BitVec 128) (sites : ∀ b, request sd b ∈ D) (r : RawTable)
    (skip : ∀ b j, A.k x.2.2 j ≠ some (request sd b))
    (T : Hash) (src : (fun e : D => T e.val) = install sd D sites r x.2.1) :
    install sd D sites r (move s x).2.1 = fun e : D => destFull A T x.2.2 e.val := by
  funext e
  by_cases hit : ∃ j, A.k x.2.2 j = some e.val
  · obtain ⟨j,hj⟩ := hit
    have fresh : ∀ b, request sd b ≠ e.val := by
      intro b eq
      exact skip b j (hj.trans (congrArg some eq.symm))
    have here : (s x).k x.2.2 j = some e.val := by
      rw [hp]
      exact (clip_eq _ _).mpr ⟨hj,e.property⟩
    rw [untouched sd D sites r _ e fresh, changed s x e j here, dest_fresh A T x.2.2 hj]
  · have no := not_exists.mp hit
    have hT : T e.val = install sd D sites r x.2.1 e := congrFun src e
    rw [dest_same A T x.2.2 no, hT]
    by_cases site : ∃ b, request sd b = e.val
    · obtain ⟨b,hb⟩ := site
      have eq := gather_bij.1 ((read_installed sd D sites r (move s x).2.1).trans
        (read_installed sd D sites r x.2.1).symm)
      have he : select sd D sites b = e := Subtype.ext hb
      rw [← he]
      exact congrFun eq b
    · have away := not_exists.mp site
      rw [untouched sd D sites r _ e away, untouched sd D sites r _ e away]
      refine unchanged s x e ?_
      intro j h
      rw [hp] at h
      exact no j ((clip_eq _ _).mp h).1

#print axioms clip_eq
#print axioms moved_plan
#print axioms move_bijective
#print axioms move_idle
#print axioms move_installed
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
