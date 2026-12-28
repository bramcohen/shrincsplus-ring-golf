import LateDirectTags

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
open Finset
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000

variable {u b n a : ℕ} {w v : Window} {I Q : Page} {A : Deck}

def Ordered (n : ℕ) (Q : Page) :=
  ∀ i a w v, Raises a w v → w.z = v.z → v.k+v.x+v.y+v.z ≤ n → Q.fine i a w ≤ Q.fine i a v

theorem shifted (r : Raises a w v) (b n j t s : ℕ) :
    let d := depth b a v j
    let p := shift n a w j t s d
    let q := shift n a v j t s d
    Raises d p q ∧ p.z = q.z := by
  have e := r.z
  dsimp only
  unfold shift
  split
  · have z : (if a = 1 then w.z else w.y) = (if a = 1 then v.z else v.y) := by
      split
      · exact e.resolve_right (by omega)
      exact r.y
    rw [z,r.x]
    exact ⟨⟨rfl,rfl,rfl,Or.inl rfl,le_rfl,le_rfl,le_rfl⟩,rfl⟩
  split
  · next h =>
    have z : w.z = v.z := by
      unfold depth at h
      split at h <;> omega
    rw [z,r.x]
    exact ⟨⟨rfl,rfl,rfl,Or.inl rfl,le_rfl,r.tx,le_rfl⟩,rfl⟩
  simp only [move,r.x,r.y]
  refine ⟨⟨rfl,rfl,rfl,Or.inl rfl,le_rfl,r.tx,?_⟩,True.intro⟩
  dsimp only
  split
  · exact le_rfl
  exact r.ty

theorem next_le (r : Raises a w v) (ok : Ordered n Q) (j : ℕ) (hj : j+v.x ≤ n)
    (o : Bool) (t s : ℕ) (hs : s ≤ j) :
    next n b Q a w j o t s ≤ next n b Q a v j o t s := by
  have same : depth b a w j = depth b a v j := by simp only [depth,r.x,r.y]
  simp only [next,same]
  split
  · exact le_rfl
  have h := shifted r b n j t s
  apply ok _ _ _ _ h.1 h.2
  unfold shift
  split_ifs <;> simp [move] <;> omega

theorem length_le (u b a : ℕ) (hv : v.k+v.x+v.y+v.z ≤ n) :
    v.k+v.x+(rates u b n a v).length ≤ n := by
  have size (j t m : ℕ) : (Packed.cohort (den u b) j t m).length = m := by
    cases m <;> simp [Packed.cohort]
  unfold rates
  split_ifs <;> simp only [Packed.detail, List.length_append, List.length_replicate, size] <;> omega

theorem low_le (hu : Width u) (hb : b < 11) (hn : n ≤ 28) (ok : Agrees A 28 u b)
    (q : Ordered n Q) (i : Bool) (r : Raises a w v) (hv : v.k+v.x+v.y+v.z ≤ n) :
    low u b n A Q i a w ≤ low u b n A Q i a v := by
  have hw : w.k+w.x+w.y+w.z ≤ n := by
    rw [r.k,r.x,r.y]
    rcases r.z with z|z <;> omega
  have m := length_le u b a hw
  have l := length_le u b a hv
  unfold low
  rw [r.k, ← leftCut, ← leftCut]
  refine (branchBelow hu (by omega) (by omega) (rates_le hu hb r hv) _).trans ?_
  suffices h : ∀ (L : List Packed.Pair) (hl : L.length ≤ n) (F G : ℕ → ℕ → ℕ),
      (∀ e t, e+t ≤ L.length → F e t ≤ G e t) →
      Packed.branch u b n v.k L F ≤ Packed.branch u b n v.k L G by
    apply h _ (by omega)
    intro e t et
    split
    · have size : v.k+e+t ≤ 28 := by omega
      rw [byPacket ok _ _ _ _ _ _ size, byPacket ok _ _ _ _ _ _ size]
      unfold applyRow
      refine sum_le_sum fun s hs => sum_le_sum fun p _ => sum_le_sum fun o _ => ?_
      exact Nat.mul_le_mul_left _ (next_le r q _ (by omega) o p.val s
        (by have := mem_range.mp hs; omega))
    exact le_rfl
  intro L hl F G f
  simpa only [sum_singleton] using (sumBranch (b:=b) (k:=v.k) hu hl {()} (fun _ => F) G
    (fun e t h => by simpa only [sum_singleton] using f e t h))

theorem advance_le (hu : Width u) (hb : b < 11) (hn : n ≤ 28) (ok : Agrees A 28 u b)
    (q : Ordered n Q) (i : Bool) (r : Raises a w v) (hv : v.k+v.x+v.y+v.z ≤ n)
    (fee : I.fine i a w ≤ I.fine i a v) :
    (advance u b n A I Q).fine i a w ≤ (advance u b n A I Q).fine i a v := by
  simp only [advance,roundUp,Packed.upward,r.k]
  apply Nat.mul_le_mul_left
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add fee
  split
  · exact le_rfl
  exact Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.add_le_add_right (low_le hu hb hn ok q i r hv) _) _)

theorem ordered (hu : Width u) (hb : b < 11) (hn : n ≤ 28) (ok : Agrees A 28 u b)
    (q : Ordered n Q) (fee : Ordered n I) : Ordered n (advance u b n A I Q) :=
  fun i a w v r z hv => advance_le hu hb hn ok q i r hv (fee i a w v r z hv)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
