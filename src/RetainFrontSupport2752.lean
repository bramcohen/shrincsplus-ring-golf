import WarmFeed2752

namespace RetainFrontFloor2752
open WarmDemand2752 WarmPath2752 WarmPacked2752 WarmRaw2752 WarmFeed2752
set_option autoImplicit false

def Supported (e : Rows) (fs : List Level) (u : Family) : Prop :=
  ∀ n r, (∀ k ≤ n, Path fs r k → e (n-k) = zero) → u n r = zero

theorem series_zero (x : Mode) {e : Rows} (h : Level) (ts : List Level) (u : Family)
    (hu : Supported e ts u) (r n j : Nat) (hp : r ≠ 0) (ha : ¬single h r)
    (hb : many h r) (no : ∀ k ≤ n+j, Path (h::ts) r k → e (n+j-k) = zero) : series x h u r n j = zero := by
  induction n generalizing j with
  | zero =>
    have z := hu 0 (r-j*h.v) (fun k hk p => by
      simpa only [Nat.add_sub_add_right] using no (k+j) (by omega) (.series hp ha hb j p))
    rw [series, z]
    split
    · funext s i
      simp [scale, zero]
    · rfl
  | succ n ih =>
    have z := hu (n+1) (r-j*h.v) (fun k hk p => by
      simpa only [Nat.add_sub_add_right] using no (k+j) (by omega) (.series hp ha hb j p))
    have a : ∀ k ≤ n+(j+1), Path (h::ts) r k → e (n+(j+1)-k) = zero := by
      rw [show n+(j+1) = n+1+j by omega]
      exact no
    rw [series, z, ih (j+1) a, push_zero]
    split
    · funext s i
      simp [add, scale, zero]
    · rfl

theorem layer_supported (x : Mode) (e : Rows) (h : Level) (ts : List Level) (u : Family)
    (hu : Supported e ts u) : Supported e (h::ts) (layer x e h ts u) := by
  intro n
  induction n with
  | zero =>
    intro r no
    rw [layer, branch]
    by_cases hp : r = 0
    · subst r
      rw [if_pos rfl]
      exact no 0 (Nat.zero_le _) (.unit _)
    rw [if_neg hp]
    by_cases ha : single h r
    · rw [if_pos ha]
      exact choices_zero _ _ _ _ _ (fun _ _ => rfl)
    rw [if_neg ha]
    by_cases hb : many h r
    · rw [if_pos hb]
      exact series_zero x h ts u hu r 0 0 hp ha hb no
    rw [if_neg hb]
    exact no 0 (Nat.zero_le _) (.stop hp ha hb)
  | succ n ih =>
    intro r no
    rw [layer, branch]
    by_cases hp : r = 0
    · subst r
      rw [if_pos rfl]
      exact no 0 (Nat.zero_le _) (.unit _)
    rw [if_neg hp]
    by_cases ha : single h r
    · rw [if_pos ha]
      exact choices_zero _ _ _ _ _ (fun f hf => ih (r-f.v) (fun k hk p => by
        simpa only [Nat.add_sub_add_right] using no (k+1) (by omega) (.step hp ha f hf p)))
    rw [if_neg ha]
    by_cases hb : many h r
    · rw [if_pos hb]
      exact series_zero x h ts u hu r (n+1) 0 hp ha hb no
    rw [if_neg hb]
    exact no 0 (Nat.zero_le _) (.stop hp ha hb)

theorem feed_supported (x : Mode) (e : Rows) (fs : List Level) : Supported e fs (feed x e fs) := by
  induction fs with
  | nil =>
    intro n r no
    rw [feed]
    by_cases hp : r = 0
    · subst r
      exact no 0 (Nat.zero_le _) (.unit _)
    simp [hp]
  | cons h ts ih => exact layer_supported x e h ts _ ih

theorem dead_feed (x : Mode) (e : Rows) (fs : List Level) (r d n : Nat) (hr : r ≤ 512)
    (hd : n ≤ d) (dead : ¬live fs d r) : feed x e fs n r = zero :=
  feed_supported x e fs n r (fun _ hk p => False.elim (dead (of_path p hr (Nat.le_trans hk hd))))

end RetainFrontFloor2752
