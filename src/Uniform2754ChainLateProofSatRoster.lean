import Uniform2754ChainLateProofSatSlabRead
import Mathlib.Tactic.Eval
namespace Uniform2754.DirectKernel.Lines
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def proposal (L : Lines) (d : ℕ) : Quad :=
  (L.word d false false,L.word d false true,L.word d true false,L.word d true true)

def get (x : Quad) (i o : Bool) :=
  if i then (if o then x.2.2.2 else x.2.2.1) else (if o then x.2.1 else x.1)

def Test (L : Lines) (d : ℕ) (x : Quad) :=
  ∀ i o, L.Valid d i o ∧ L.word d i o = get x i o

instance (L : Lines) (d : ℕ) (x : Quad) : Decidable (L.Test d x) := by
  unfold Test
  infer_instance

abbrev Record (L : Lines) (d : ℕ) := {x : Quad // L.Test d x}

def book {L : Lines} {m : ℕ} (rows : ∀ d, d ≤ m → L.Record d) (d : ℕ) :=
  if h : d ≤ m then get (rows d h).1 else fun _ _ => 0

theorem checked {L : Lines} {m n : ℕ} (rows : ∀ d, d ≤ m → L.Record d) (hn : n ≤ m) :
    ∀ d ≤ n, ∀ i o, L.Valid d i o ∧ L.word d i o = book rows d i o := by
  intro d hd
  rw [book,dif_pos (hd.trans hn)]
  exact (rows d (hd.trans hn)).2

#print axioms checked
end Uniform2754.DirectKernel.Lines
