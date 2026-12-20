import Uniform2754CarrierSlotTest

/-! The active mask uses only eight mark counts. A single comparison
can therefore serve every remaining load at least seven. -/
namespace Uniform2754.CarrierSlot.Packed
noncomputable section

abbrev Job := ℕ × ℕ × List ℕ

def job (g k : ℕ) (ws : List ℕ) : Job := (g, min 7 k, ws)

def batch (u : Rule) (t : ℕ → Ticks) (xs : List Job) : Bool :=
  xs.all fun x => test u t x.1 x.2.1 x.2.2

theorem batch_append {u : Rule} {t : ℕ → Ticks} {xs ys : List Job}
    (a : batch u t xs = true) (b : batch u t ys = true) :
    batch u t (xs ++ ys) = true := by
  unfold batch at *
  rw [List.all_append,a,b]
  rfl

theorem batch_test {u : Rule} {t : ℕ → Ticks} {xs : List Job}
    {g k : ℕ} {ws : List ℕ} (h : batch u t xs = true)
    (mem : job g k ws ∈ xs) : test u t g k ws = true := by
  have z : test u t g (min 7 k) ws = true := List.all_eq_true.mp h _ mem
  unfold test allPaid active at z
  rwa [show min 8 (min 7 k + 1) = min 8 (k+1) by omega] at z

def covered (xs : List Job) (H : ℕ) (g : ℕ → ℕ) (w : ℕ → List ℕ) : Bool :=
  (List.range (H+1)).all fun a => xs.contains (job (g a) (H-a) (w a))

theorem covered_test {u : Rule} {t : ℕ → Ticks} {xs : List Job}
    {g : ℕ → ℕ} {H : ℕ} {w : ℕ → List ℕ} (h : batch u t xs = true)
    (ok : covered xs H g w = true) (a : ℕ) (ha : a ≤ H) :
    test u t (g a) (H-a) (w a) = true := by
  apply batch_test h
  exact List.contains_iff_mem.mp (List.all_eq_true.mp ok a (List.mem_range.mpr (by omega)))

#print axioms covered_test
end
end Uniform2754.CarrierSlot.Packed
