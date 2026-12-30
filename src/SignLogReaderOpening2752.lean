import Alias29ColumnSync

/-! Absolute replay of the winning sign. See SignLogReaderJoint2752 §2. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig Starts DigTab opening chosen)
open Short2755.Primary.RootGame.Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

/-- The address is indexed by the failed stage. A skip must cite a
strictly earlier paid failure, at that same stage and address. -/
structure Scan (P A : Type) where
  place : Nat → Option P
  address : Fin 4 → P → A
  paid : Nat → Fin 4 → Prop
  retained : P → Bool
  answer : Nat → Answer
  excluded : ∀ i u l, place i = some u → paid i l →
    ∀ v, address l u = address l v → retained v = false

variable {P A : Type}

def Scan.Missed (c : Scan P A) (i : Nat) : Prop :=
  ∀ p, c.place i = some p →
    (∃ l, c.paid i l) ∨ ∃ j < i, ∃ u l, c.place j = some u ∧ c.paid j l ∧
      c.address l u = c.address l p

def Scan.cell (c : Scan P A) (i : Nat) :=
  (c.place i).bind fun p => if c.retained p then some (c.answer i) else none

theorem Scan.absent (c : Scan P A) {i : Nat} (h : c.Missed i) : c.cell i = none := by
  unfold cell
  cases e : c.place i with
  | none => rfl
  | some p =>
    have off : c.retained p = false := by
      rcases h p e with ⟨l,paid⟩ | ⟨j,_,u,l,atJ,paid,same⟩
      · exact c.excluded i p l e paid p rfl
      · exact c.excluded j u l atJ paid p same
    simp [off]

structure Winner (c : Scan P A) (d : Dig) (r : Starts) (H : DigTab) (m : Message)
    (idx : Nat) : Prop where
  bound : idx < d.T
  installed : ∀ i ≤ idx, H (d.line (r m) i,m) = c.cell i
  earlier : ∀ i < idx, c.Missed i
  live : ∃ p, c.place idx = some p ∧ c.retained p = true

variable {c : Scan P A} {d : Dig} {r : Starts} {H : DigTab} {m : Message} {idx : Nat}

private theorem first (hit : H (d.line (r m) idx,m) = some (c.answer idx))
    (past : ∀ i < idx, H (d.line (r m) i,m) = none) (fuel start : Nat)
    (cache : Salt × Message → Option (Option Answer)) (le : start ≤ idx)
    (room : idx < start + fuel) (free : cache (d.line (r m) idx,m) = none) :
    (ewalk d m (r m) H fuel start cache).1 = some (d.line (r m) idx) := by
  induction fuel generalizing start cache with
  | zero => omega
  | succ n ih =>
    by_cases e : start = idx
    · subst start
      simp [ewalk,free,hit]
    have miss := past start (by omega)
    have ne : (d.line (r m) idx,m) ≠ (d.line (r m) start,m) := by
      intro eq
      rw [eq,miss] at hit
      contradiction
    rw [ewalk]
    cases hh : cache (d.line (r m) start,m) with
    | some _ => exact ih _ _ (by omega) (by omega) free
    | none =>
      rw [miss]
      apply ih (start+1) _ (by omega) (by omega)
      rw [Function.update_of_ne ne,free]

theorem Winner.lookup (w : Winner c d r H m idx) :
    opening d r H m = some (d.line (r m) idx,c.answer idx) := by
  have hit : H (d.line (r m) idx,m) = some (c.answer idx) := by
    obtain ⟨p,hp,h⟩ := w.live
    rw [w.installed idx le_rfl]
    simp [Scan.cell,hp,h]
  have past (i : Nat) (hi : i < idx) : H (d.line (r m) i,m) = none :=
    (w.installed i hi.le).trans (c.absent (w.earlier i hi))
  have e : chosen d r H m = some (d.line (r m) idx) :=
    first (c := c) (r := r) (d := d) hit past d.T 0 (fun _ => none)
      (Nat.zero_le _) (by simpa using w.bound) rfl
  rw [opening,e]
  simp [hit]

#print axioms Scan.absent
#print axioms Winner.lookup
end
end Alias29.U2752.SignerLog.Reader
