import Uniform2754ImagesVisit
namespace Uniform2754.Calls.Fixed
open Alias29.U2754.Digest (Answer Place)
open Digest (pick blocked)
open Hypertree (Instructions State)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000

variable {H : Type} {addr : Layout}
def stepCalls (d : Instructions H addr) (h : State H) (j : ℕ)
    (stay : ℕ) (future : State H → ℕ) (a : Answer) (w : World) : ℕ :=
  match pick d.mark a with
  | none => stay
  | some s => if blocked (h.past j) s then stay else
    let v := visit addr (h.past j) s (d.task a s) w
    v.calls + match v.retry with
      | none => 0
      | some k => future (carried d a s (h.past j) k h j w)

theorem stepAverage {A : Type} [Fintype A] [Nonempty A]
    (d : Instructions H addr) (h : State H) (j : ℕ)
    (stay : A → World → ℕ) (future : A → State H → World → ℕ) (a : Answer) (w : World) :
    (𝔼 t,R ^ stepCalls d h j (stay t w) (fun b => future t b w) a w) =
    frameValue d h j (fun v => 𝔼 t,R ^ stay t v)
      (fun b v => 𝔼 t,R ^ future t b v) a w := by
  cases e : pick d.mark a with
  | none => simp only [stepCalls,frameValue,e]
  | some s =>
    by_cases c : blocked (h.past j) s
    · simp only [stepCalls,frameValue,e,if_pos c]
    simp only [stepCalls,frameValue,e,if_neg c,payment,pow_add]
    cases r : (visit addr (h.past j) s (d.task a s) w).retry with
    | none => simp [Fintype.expect_const]
    | some k => simp only [mul_expect]

variable (d : ℕ → ℕ → State H → Instructions H addr)
def calls : (n : ℕ) → (Fin n → Answer) → ℕ → State H → World → ℕ
  | 0, _, _, _, _ => 0
  | n+1, f, j, h, w => if j < 26 then
      1 + stepCalls (d n j h) h j (calls n (Fin.tail f) j h w)
        (fun b => calls n (Fin.tail f) (j+1) b w) (f 0) w
    else 0
#print axioms stepAverage
end
end Uniform2754.Calls.Fixed
