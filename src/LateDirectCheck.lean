import LateDirectEval
import LateDirectCaps

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
open Finset _root_.Uniform2754.LateProduct.Fast.Direct
noncomputable section
set_option maxHeartbeats 2400000

def step (u b n : ℕ) (I Q : Page) : Page where
  fine i age w := roundUp n (I.fine i age w + (if b = 10 then 0 else
    Packed.upward (detail u b n Q i age w + tail u b n Q i w.k (cut b n w.k))
      (Packed.scale u b n 1)) + 12)
  pool i k := roundUp n (I.pool i k + (if b = 10 then 0 else
    Packed.upward (tail u b n Q i k 0) (Packed.scale u b n 1)) + 12)

theorem step_ok {u b n : ℕ} (hu : Width u) (hn : n ≤ 28) (I Q : Page) :
    PageBelow n (advance u b n (deck u b) I Q) (step u b n I Q) := by
  constructor
  · intro i age w hw
    simp only [advance, step, detail_eq hu hn Q i age w hw, tail_eq hu hn Q i w.k _ (by omega),
      le_refl]
  intro i k hk
  simp only [advance, step, tail_eq hu hn Q i k 0 hk, le_refl]

def columns (u n : ℕ) (I : ℕ → Page) : ℕ → Page
  | 0 => zero
  | d+1 =>
    let b := 10-d
    step (sharedWidth u b) b n (I b) (columns u n I d)

theorem columns_ok {u n : ℕ} (hu : Width u) (hn : n ≤ 28) (I : ℕ → Page) :
    SharedUpper u n (sharedDeck deck u) I (fun b => columns u n I (11-b)) := by
  intro b hb
  have hw : Width (sharedWidth u b) := by
    unfold sharedWidth
    split
    · exact Or.inl rfl
    exact hu
  change PageBelow n (advance _ _ _ _ _ (columns u n I (11-(b+1)))) (columns u n I (11-b))
  rw [show 11-(b+1) = 10-b by omega, show 11-b = 10-b+1 by omega, columns,
    show 10-(10-b) = b by omega]
  exact step_ok hw hn _ _

def opening (u n : ℕ) (I : ℕ → Page) :=
  total (fun k => n.choose k * (u-1)^(n-k) * (columns u n I 11).fine false 3 (origin k)) (n+1)

def check (u n : ℕ) (I : ℕ → Page) (N : ℕ) := decide (opening u n I ≤ N)

theorem check_caps {N : Fin 3 → Fin 28 → ℕ} {I : ℕ → ℕ → Page}
    (tests : ∀ k (i : Fin 28), 7 ≤ i.val+1 →
      check (Event.width k) (i.val+1) (I (i.val+1)) (N k i) = true) :
    SharedCaps N deck I := by
  intro k i hi
  have ag : ∀ b, b ≤ 10 → Agrees (sharedDeck deck (Event.width k) b) 28
      (sharedWidth (Event.width k) b) b := fun b _ => _root_.Uniform2754.LateProduct.Fast.Direct.agrees _ b
  refine ⟨shared_agrees ag, ?_⟩
  have hn : i.val+1 ≤ 28 := i.isLt
  have hu := widthOK k
  have test := of_decide_eq_true (tests k i hi)
  rw [opening, total_eq] at test
  exact (result_le_shared hu hn ag (columns_ok hu hn _)).trans test

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
