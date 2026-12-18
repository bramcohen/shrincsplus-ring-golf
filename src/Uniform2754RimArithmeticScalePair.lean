import Uniform2754RimArithmeticScaleRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1000000

theorem run_append (hs ts : List ℕ) (u : Cut) (g : Pattern → Cut → ℕ → ℤ) :
    runSlots (hs ++ ts) u g =
    runSlots hs u (fun p v d => runSlots ts v (fun q w e => g (p++q) w (d+e))) := by
  induction hs generalizing u g with
  | nil => simp [runSlots]
  | cons H hs ih =>
    simp only [List.cons_append,runSlots]
    congr 1
    funext s v d
    rw [ih]
    simp only [Nat.add_assoc]

namespace Pool

def halves (L : Hist Row) (K : Cut → Hist Row) (g : Pattern → Cut → ℕ → ℤ) :=
  eval L fun x => eval (K x.2.1) fun y =>
    g (x.1 ++ y.1) y.2.1 (x.2.2 + y.2.2)

theorem run_halves (hs ts : List ℕ) (u : Cut) (g : Pattern → Cut → ℕ → ℤ) :
    runSlots (hs ++ ts) u g = halves (rows hs u) (rows ts) g := by
  rw [run_append,← eval_rows]
  unfold halves
  congr 1
  funext x
  exact (eval_rows ts x.2.1 (fun q w e => g (x.1 ++ q) w (x.2.2 + e))).symm

def symCode (n : ℕ) : Sym := (n%8 ≥ 4,n%4 ≥ 2,n%2 == 1)

def unpackPair (x : ℕ × ℤ) : Row × ℤ :=
  (([symCode (x.1 / 65536),symCode (x.1 / 8192)],
     ((x.1 / 1024) % 8,(x.1 / 128) % 8),x.1 % 128),x.2)

/-- A checked lookup table can always fall back to the recursive census. -/
abbrev Bank (H : ℕ) := {f : Cut → Hist Row // f = rows [H,H-1]}

def initial (H : ℕ) : Bank H := ⟨rows [H,H-1],rfl⟩

def extend {H : ℕ} (b : Bank H) (u : Cut) (L : Hist Row)
    (e : rows [H,H-1] u = L) : Bank H :=
  ⟨fun v => if v = u then L else b.val v,by
    funext v
    split
    · subst v
      exact e.symm
    · rw [b.property]⟩

theorem bank_block (H : ℕ) (b : Bank H) (k : Bank (H-2))
    (A : ℕ) (T : Moments) (u : Cut) (c h : ℕ) :
    block [H,H-1,H-2,H-2-1] A T u c h =
    halves (b.val u) k.val (fun p v d => contract A T p v d c h) := by
  rw [b.property,k.property]
  exact run_halves [H,H-1] [H-2,H-2-1] u _

end Pool
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
