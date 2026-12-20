import Uniform2754IncompleteTerminalPayChain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {w : ℕ} {x : Fin n → Choice} {m : MaskRow s}

structure WordWitness (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n))
    (w : ℕ) (m : MaskRow s) (x : Fin n → Choice) (M : ℕ) : Prop where
  models : modelsAt k r b s w x
  small : ∀ i ∈ s, (x i).2 < 16
  off : supported (active s x) x
  align : aligned (active s x) x m
  bound : M < 16
  state : maskState (active s x) x M
  fail : failureAt B k r b s w M

theorem wordWitness (lo : B ≤ 4*w) (hw : w < 11)
    (eq : ∀ i : s, (m i).val = physicalMask w r (b i.val)) :
    ∃ x M, WordWitness B k r b s (4*w) m x M := by
  choose u hu using fun i : Fin n =>
    classify (Event.path k (b i)) (Event.path k r) (4*w)
  let y := fun i => (u i,physicalMask w r (b i))
  let x := fun i => if i ∈ active s y then y i else (Run.dark,0)
  have fst (i) (hi : i ∈ s) : (x i).1 = u i := by
    by_cases h : u i = .dark
    · simp [x,active,y,h]
    simp [x,active,y,h,hi]
  have same : active s x = active s y := by
    ext i
    simp only [active,mem_filter]
    exact and_congr_right fun hi => by rw [fst i hi]
  have keep (i) (h : i ∈ active s x) : x i = y i :=
    if_pos (same ▸ h)
  obtain ⟨M,small,state⟩ := existsMask (active s x) x
  have alt : maskState (active s y) y M := by
    rw [←same]
    intro j
    rw [state]
    exact and_congr_right fun _ => forall_congr' fun i =>
      forall_congr' fun hi => by rw [keep i hi]
  refine ⟨x,M,?_,?_,?_,?_,small,state,?_⟩
  · intro i hi
    rw [fst i hi]
    exact hu i
  · intro i hi
    by_cases a : i ∈ active s x
    · rw [keep i a]
      exact lt_of_eq_of_lt (eq ⟨i,hi⟩).symm (m ⟨i,hi⟩).isLt
    rw [same] at a
    simp [x,a]
  · intro i hi
    rw [same] at hi
    exact if_neg hi
  · intro i hi
    rw [keep i.val hi]
    exact eq i
  exact activeFailure lo hw (fun i _ => hu i) (fun _ _ => rfl) alt

#print axioms wordWitness
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
