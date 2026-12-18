import Match_CodeWBase

open ShrincsGolfCandidate.CodeW
namespace Aligned

-- Keep ten owner bits on entry to rounds 2..13. The first edge is
-- addressed with all ten bits. The subtree below it uses the low nine.
def width (r : ℕ) := if 2 ≤ r ∧ r ≤ 13 then 1024 else 512

def step (r o x : ℕ) := (o * 2^roundL r + x) % width (r+1)
def pos (U : ℕ) (t : Choice) : ℕ → ℕ
  | 0 => t.u.val % U
  | r+1 => step r (pos U t r) (t.leaf r)

theorem projectStep (r o x : ℕ) :
    step r o x % 512 = child r (o%512) x := by
  unfold step width child
  rw [Nat.mod_mod_of_dvd _ (by split <;> decide : 512 ∣ (if 2 ≤ r+1 ∧ r+1 ≤ 13 then 1024 else 512))]
  rw [Nat.add_mod, Nat.add_mod (o % 512 * _), Nat.mul_mod o, Nat.mul_mod (o % 512), Nat.mod_mod]
  simp only [Nat.mod_mod, Nat.mul_mod_mod]

theorem project (U : ℕ) (t : Choice) (r : ℕ) (hr : r ≤ 15) :
    pos U t r % 512 = owner U t r := by
  induction r with
  | zero =>
    simp only [pos,owner]
    apply Nat.mod_eq_of_lt
    have h := Nat.mod_le t.u.val U
    omega
  | succ r ih =>
    rw [pos,projectStep,ih (by omega),owner,dif_pos (by omega : r < 15)]
    simp [Choice.leaf,show r < 15 by omega]

theorem terminal (U : ℕ) (t : Choice) : pos U t 14 = owner U t 14 := by
  rw [← project U t 14 (by decide)]
  apply Eq.symm
  apply Nat.mod_eq_of_lt
  change _ % 512 < 512
  exact Nat.mod_lt _ (by decide)

-- A visit to the sibling itself is sufficient from either lift.
-- A sibling chain opening on a continuing first edge must use the
-- same lift. At lower depths that distinction has already been erased.
def hit (U r d : ℕ) (t h : Choice) :=
  pos U h r % 512 = pos U t r % 512 ∧
  agr (roundL r) d (t.leaf r) (h.leaf r) ∧
  (¬agr (roundL r) (d+1) (t.leaf r) (h.leaf r) ∨
    ((d ≠ 0 ∨ pos U h r = pos U t r) ∧ t.digit r d ≤ h.digit r d))

def seen (U : ℕ) (S : Set Choice) (r o : ℕ) :=
  ∃ h ∈ S, pos U h r = o

-- Deliberately grant either lift when reconstructing a whole owner.
def whole (U : ℕ) (S : Set Choice) : ℕ → ℕ → Prop
  | 0, o => seen U S 14 o
  | k+1, o => (∃ h ∈ S, pos U h (13-k) % 512 = o % 512) ∨
       ∀ x < 2^roundL (13-k), whole U S k (step (13-k) o x)

def ready (U : ℕ) (S : Set Choice) (r o : ℕ) := whole U S (14-r) o
def row (U : ℕ) (S : Set Choice) (K : ℕ → ℕ → Prop) (t : Choice) (r : ℕ) :=
  ∀ d < roundL r, (∃ h ∈ S, hit U r d t h) ∨
    ∀ x < 2^roundL r, agr (roundL r) d (t.leaf r) x →
      ¬ agr (roundL r) (d+1) (t.leaf r) x → K (r+1) (step r (pos U t r) x)

def full (U : ℕ) (S : Set Choice) (t : Choice) :=
  (∀ r < 14, row U S (ready U S) t r) ∧ coveredLast U S t
def direct (U : ℕ) (S : Set Choice) (t : Choice) :=
  (∀ r < 14, row U S (seen U S) t r ∧
    (seen U S r (pos U t r) ∨ seen U S (r+1) (pos U t (r+1)))) ∧ coveredLast U S t

variable {U : ℕ} {S : Set Choice} {t : Choice}

theorem projectSeen {r o : ℕ} (hr : r ≤ 15) (a : seen U S r o) :
    opened U S r (o%512) := by
  obtain ⟨h,hs,rfl⟩ := a
  exact ⟨h,hs,(project U h r hr).symm⟩

theorem projectWhole (k o : ℕ) (a : whole U S k o) : knownRev U S k (o%512) := by
  induction k generalizing o with
  | zero => exact projectSeen (by decide : 14 ≤ 15) a
  | succ k ih =>
    rw [whole] at a
    rw [knownRev]
    rcases a with ⟨h,hs,he⟩ | all
    · exact .inl ⟨h,hs,(project U h _ (by omega)).symm.trans he⟩
    · right
      intro x hx
      simpa only [projectStep] using ih _ (all x hx)

theorem projectRow {R L : ℕ → ℕ → Prop} {r : ℕ} (hr : r < 14)
    (hk : ∀ o, R (r+1) o → L (r+1) (o%512)) (a : row U S R t r) :
    coveredAt U S L t r := by
  intro d hd
  rcases a d hd with ⟨h,hs,he,ha,hb⟩ | all
  · left
    rw [project U h r (by omega), project U t r (by omega)] at he
    exact ⟨h,hs,he,ha,hb.imp_right And.right⟩
  · right
    intro x hx hg hn
    simpa only [projectStep, project U t r (by omega)] using hk _ (all x hx hg hn)

theorem projectFull (a : full U S t) : covered U S t :=
  ⟨fun r hr => projectRow hr (fun o h => projectWhole (14-(r+1)) o h) (a.1 r hr),a.2⟩

theorem projectDirect (a : direct U S t) : coveredD U S t := by
  refine ⟨fun r hr => ⟨projectRow hr (fun _ h => projectSeen (by omega) h) (a.1 r hr).1, ?_⟩,a.2⟩
  rcases (a.1 r hr).2 with h | h
  · left
    simpa only [project U t r (by omega)] using projectSeen (by omega) h
  · right
    simpa only [project U t (r+1) (by omega)] using projectSeen (by omega) h

-- Use the leader's own direct-vs-recursive split to preserve the old
-- exception bound. No assertion that full minus direct is itself smaller.
def mainPart (U : ℕ) (S : Set Choice) (t : Choice) := full U S t ∧ coveredD U S t

theorem exception (h : full U S t) (n : ¬mainPart U S t) :
    covered U S t ∧ ¬coveredD U S t := ⟨projectFull h, fun g => n ⟨h,g⟩⟩

end Aligned
