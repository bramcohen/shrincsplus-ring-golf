import Uniform2754TransitionVisits
namespace Uniform2754.Transition
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

theorem root_eq : centeredMenu = rootRuns := by decide +kernel
theorem active_eq : arrivalMenu = activeRuns 0 false ++ activeRuns 0 true := by decide +kernel

abbrev StatePrice := ℕ → Mask → ℚ
def move (f : StatePrice) (s : ℕ) (U : Mask) (j : ℕ) :=
  if h : j < 4 then f s (U.erase ⟨j,h⟩) else if j=5 then f (s+1) U else f s U

def byRuns (fresh : Bool) (f : StatePrice) (s : ℕ) (U : Mask) :=
  (((if fresh then arrivalMenu else centeredMenu).map fun a =>
    ((a.atom 1).copies : ℚ) * move f s U (bucket a)).sum) / (if fresh then 32 else 16)

def byVisits (fresh : Bool) (f : StatePrice) (s : ℕ) (U : Mask) :=
  let p := move f s U
  if fresh then
    (16*p 0 + 24*p 1 + 28*p 2 + 30*p 3 + 64*p 4 + 30*p 5)/32
  else (8*p 0 + 4*p 1 + 2*p 2 + p 3 + p 5)/16

theorem one (fresh : Bool) (f : StatePrice) : byRuns fresh f = byVisits fresh f := by
  funext s U
  cases fresh <;>
    norm_num [byRuns,byVisits,arrivalMenu,centeredMenu,bucket,Run.atom,Run.streak,
      List.range_succ,List.flatMap_append] <;> ring

def many (op : Bool → StatePrice → StatePrice) (f : StatePrice) (k d : ℕ) : StatePrice :=
  (op false)^[k] ((op true)^[d] f)

theorem allCounts (f : StatePrice) (k d : ℕ) :
    many byRuns f k d = many byVisits f k d := by
  rw [show byRuns = byVisits from funext fun b => funext (one b)]

theorem order (fresh : Bool) (f g : StatePrice) (h : ∀ s U, f s U ≤ g s U) :
    ∀ s U, byVisits fresh f s U ≤ byVisits fresh g s U := by
  intro s U
  have m (j : ℕ) : move f s U j ≤ move g s U j := by
    unfold move
    split_ifs <;> exact h _ _
  cases fresh <;> simp only [byVisits, Bool.false_eq_true, if_false, if_true] <;>
    linarith [m 0,m 1,m 2,m 3,m 4,m 5]

#print axioms allCounts
#print axioms order
end
end Uniform2754.Transition
