import LateDirectRangeRun
import LateDirectWireCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
open _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 1500000

theorem every_of {f : ℕ → Bool} {m : ℕ} (h : ∀ j < m, f j = true) : Bank.every f m = true := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Bank.every,ih (fun j hj => h _ (by omega)),h m (by omega)]; rfl

theorem field_lt (D : Bank.Run.Frame) (g i : ℕ) : D.field g i < 4096 := by
  rw [Bank.Run.Frame.field,show 4095 = 2^12-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

variable {T : Bank.Run.Tape} {P : Bank.Run.Prices} {u b n a z : ℕ}

theorem range_ok (h : T.range P u b n a z = true) (g : ℕ) (hg : g < 29)
    (r : ℕ) (hr : r < (T.slots b).field g 1)
    (lo : a ≤ (T.slots b).field g 2+r) (hi : (T.slots b).field g 2+r < z) :
    Bank.Run.check (T.slots b) T.directory P (sharedWidth u b) b n (T.bound u n (b+1))
      (T.bill b) (T.short P u n (b+1)) g r = true := by
  unfold Bank.Run.Tape.range Bank.Run.frameInterval at h
  have t := Bank.every_ok h g hg
  let l := a-(T.slots b).field g 2
  have lt : r-l < min ((T.slots b).field g 1) (z-(T.slots b).field g 2)-l := by
    unfold l
    omega
  have v := Bank.every_ok t (r-l) lt
  have eq : a-(T.slots b).field g 2+(r-l) = r := by unfold l; omega
  rw [eq] at v
  exact v

def Tested (T : Bank.Run.Tape) (P : Bank.Run.Prices) (u b n z : ℕ) :=
  ∀ g < 29, ∀ r < (T.slots b).field g 1, (T.slots b).field g 2+r < z →
    Bank.Run.check (T.slots b) T.directory P (sharedWidth u b) b n (T.bound u n (b+1))
      (T.bill b) (T.short P u n (b+1)) g r = true

theorem empty : Tested T P u b n 0 := by intro g _ r _ h; omega

theorem extend (l : Tested T P u b n a) (r : T.range P u b n a z = true) :
    Tested T P u b n z := by
  intro g hg j hj top
  by_cases h : (T.slots b).field g 2+j < a
  · exact l g hg j hj h
  exact range_ok r g hg j hj (by omega) top

theorem done (h : Tested T P u b n 8192) (p : T.pooled P u b n = true) : Block T P u b n := by
  refine ⟨?_,p⟩
  intro g hg
  apply every_of
  intro r hr
  exact h g hg r hr (by have := field_lt (T.slots b) g 1; have := field_lt (T.slots b) g 2; omega)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
