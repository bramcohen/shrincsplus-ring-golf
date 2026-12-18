import Uniform2754ChainRepairPhysicalRunLe
import Uniform2754ChainRepairPhysicalFinalCap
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid
variable {c : Account} {N : ℕ} {p : Lane} {u : Visit} {r : Run}

def oneRate (s : ℕ) (r : Run) (vs : List Visit) (p : Lane) : ℚ :=
  if r=.dark then
    match vs with
    | [] => 1
    | u::_ => markRate u p
  else runRate s r p

theorem oneNN (s : ℕ) (r : Run) (vs : List Visit) (p : Lane) :
    0 ≤ oneRate s r vs p := by
  unfold oneRate
  split
  · cases vs
    · exact zero_le_one
    exact markRateNN ..
  exact runRateNN ..

theorem oneLe {vs : List Visit} (h : sound c) (stop : s+4≤36)
    (ok : (choose s c r vs).allowed s c) (a : (view r vs).agrees p) :
    reserve N ((choose s c r vs).target s c) (s+4) p ≤
      reserve N c s ((view r vs).advances (decide (s=32)) p) * oneRate s r vs p := by
  unfold oneRate
  split
  · subst r
    cases vs with
    | nil =>
      simp only [mul_one]
      exact idleLe h stop a
    | cons u us =>
      simp only [choose,if_true,Act.allowed] at ok
      exact markLe h ok.2.1 us
  rename_i k
  simp only [choose,if_neg k,Act.allowed] at ok
  exact runLe h ok.2.1 k a

def traceRate (g : ℕ) (m : Masks) (X : Tracks n) (z : Lanes n) (i : Fin n) :
    List ℕ → Atlas (Fin n) → ℚ
  | b::bs,y::ys =>
    oneRate b (X i b) (readRow g b i (m b) y) (backward g m X z bs ys i) *
      traceRate g m X z i bs ys
  | _,_ => 1

variable {bs : List ℕ} {us : Atlas (Fin n)} {m : Masks} {g : ℕ} {X : Tracks n}
    {z : Lanes n} {i : Fin n}

theorem traceNN : 0 ≤ traceRate g m X z i bs us := by
  induction bs generalizing us with
  | nil => simp [traceRate]
  | cons b bs ih =>
    cases us with
    | nil => simp [traceRate]
    | cons y ys =>
      rw [traceRate]
      exact mul_nonneg (oneNN ..) (ih (us:=ys))

theorem telescope (h : sound c) (dates : calendar s bs) (ok : compatible g m X z bs us)
    (exec : program s c (script g i m (X i) c bs us)) :
    reserve N (process s c (script g i m (X i) c bs us)) 36 (z i) ≤
      reserve N c s (backward g m X z bs us i) * traceRate g m X z i bs us := by
  induction bs generalizing s c us with
  | nil =>
    rw [calendar] at dates
    subst s
    cases us <;> simp [script,process,traceRate,backward]
  | cons b bs ih =>
    cases us with
    | nil => simp [compatible] at ok
    | cons y ys =>
      obtain ⟨rfl,stop,next⟩ := dates
      rw [compatible] at ok
      rw [script,program] at exec
      rw [script,process,traceRate,←mul_assoc,backward]
      apply (ih (stillSound h _) next ok.2 exec.2.2).trans
      exact mul_le_mul_of_nonneg_right (oneLe h stop exec.2.1 (ok.1 i)) traceNN

#print axioms telescope
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

