import ReaderInstalledHistory2752
import Uniform2752ReaderEmpty

/-! Soundness of each release round. See ReaderGrantClosure2752. -/
namespace Short2755.Primary.RootGame.Alias29.Event
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Cover
open _root_.Alias29.Digest (Ticket)
set_option autoImplicit false

variable {H : Type} {k : Fin 3} {a : H → Ticket} {A : ℕ → ℕ}
  {j : ℕ} {i : Site} {e n : ℕ}

theorem degree_le {u : ℕ} (m : Mem k a A j i e) (le : u ≤ e) : Mem k a A j i u := by
  cases m with
  | mate h j e hj bound => exact InC.mate h j u hj (le.trans bound)
  | leaf h e bound => exact InC.leaf h u (le.trans bound)
  | join j i e hj bound l r => exact InC.join j i u hj (le.trans bound) l r

def Grant (k : Fin 3) (a : H → Ticket) (A : ℕ → ℕ) : ℕ → ℕ → Site → ℕ → Prop
  | 0, _, _, _ => False
  | n+1, j, i, e =>
    Grant k a A n j i e ∨
    (∃ h, j ≤ 45 ∧ i = step ((tapes k a).pos h j) (!((tapes k a).dir h j)) ∧
      e = mateDeg a h j) ∨
    (∃ h, j = 45 ∧ i = (tapes k a).pos h 46 ∧ e = leafDeg a h) ∨
    Grant k a A n j i (e+1) ∨
    (j < 45 ∧ e = A j ∧ Grant k a A n (j+1) (step i false) 0 ∧
      Grant k a A n (j+1) (step i true) 0)

theorem Grant.sound (g : Grant k a A n j i e) : Mem k a A j i e := by
  induction n generalizing j i e with
  | zero => exact False.elim g
  | succ n ih =>
    rw [Grant] at g
    rcases g with old|⟨h,hj,rfl,rfl⟩|⟨h,rfl,rfl,rfl⟩|up|⟨hj,rfl,l,r⟩
    · exact ih old
    · exact InC.mate h j _ hj le_rfl
    · exact InC.leaf h _ le_rfl
    · exact degree_le (ih up) (Nat.le_succ e)
    · exact InC.join j i _ hj le_rfl (ih l) (ih r)

/-- Every release round remains valid when the same tickets are present in a larger family. -/
theorem Grant.mono {L : Type} {b : L → Ticket} (sub : ∀ h, ∃ l, b l = a h)
    (g : Grant k a A n j i e) : Grant k b A n j i e := by
  induction n generalizing j i e with
  | zero => exact False.elim g
  | succ n ih =>
    rw [Grant] at g ⊢
    rcases g with old | ⟨h, bound, pos, degree⟩ | ⟨h, row, pos, degree⟩ | up | ⟨row, cap, left, right⟩
    · exact .inl (ih old)
    · obtain ⟨l, same⟩ := sub h
      refine .inr (.inl ⟨l, bound, ?_, ?_⟩)
      · simpa only [tapes, same] using pos
      · simpa only [mateDeg, same] using degree
    · obtain ⟨l, same⟩ := sub h
      refine .inr (.inr (.inl ⟨l, row, ?_, ?_⟩))
      · simpa only [tapes, same] using pos
      · simpa only [leafDeg, same] using degree
    · exact .inr (.inr (.inr (.inl (ih up))))
    · exact .inr (.inr (.inr (.inr ⟨row, cap, ih left, ih right⟩)))

theorem Grant.later {m : ℕ} (g : Grant k a A n j i e) (le : n ≤ m) : Grant k a A m j i e := by
  induction m with
  | zero => simpa only [Nat.eq_zero_of_le_zero le] using g
  | succ m ih =>
    by_cases same : n = m + 1
    · simpa only [same] using g
    · rw [Grant]
      exact .inl (ih (by omega))

#print axioms degree_le
#print axioms Grant.sound
#print axioms Grant.mono
#print axioms Grant.later
end Short2755.Primary.RootGame.Alias29.Event

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf
open Uniform2754.Compiler.Tape.ReaderService (Entry Panel history unpackEntry annotate unpack_record)
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts opening)
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (gathered)
open Short2755.Primary.RootGame.Alias29 (Site)
open Short2755.Primary.RootGame.Alias29.Event (Grant Mem)
open _root_.Alias29.U2754.Digest (Ticket Place)
open _root_.Alias29.U2754.DigestP (Point)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
noncomputable section
variable {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)

def table (P : Point) (es : List (Entry sz)) (p : Place) : Set Ticket :=
  {b | ∃ m payload z y, Entry.issue m (some (z,y)) payload ∈ es ∧
    Short2755.Primary.RootGame.Alias29.Draw2754P.read P y = (p,b)}

def strict (back : BitVec 256) (es : History sz) :=
  (Panel.strip (history (opening d r T) back es)).map (unpackEntry (sz := sz))

theorem table_eq (P : Point) (back : BitVec 256) (es : History sz) (p : Place) :
    table P (strict d r T back es) p = routed d r T P es p := by
  rw [strict,Panel.strip_history,unpack_record]
  ext b
  constructor
  · rintro ⟨m,v,z,y,hv,eq⟩
    obtain ⟨e,he,same⟩ := List.mem_map.mp hv
    cases e with
    | read => cases same
    | issue m' v' =>
      simp only [annotate,Entry.issue.injEq] at same
      exact ⟨m',v',z,y,he,same.2.1,eq⟩
  · rintro ⟨m,v,z,y,hv,hop,eq⟩
    exact ⟨m,v,z,y,List.mem_map.mpr ⟨.issue m v,hv,by rw [annotate,hop]⟩,eq⟩

theorem grant_mem (P : Point) (back : BitVec 256) (p : Place)
    {es allEvents : History sz} (sub : es <:+ allEvents)
    (k : Fin 3) (A : ℕ → ℕ) {j : ℕ} {i : Site} {e n : ℕ}
    (g : Grant k (fun t : ↥(table P (strict d r T back es) p) => t.val) A n j i e) :
    Mem k (fun t : ↥(gathered P (historyCore d r T allEvents).sd p) => t.val) A j i e := by
  rw [table_eq] at g
  exact routed_mem d r T P p sub k A g.sound

#print axioms table_eq
#print axioms grant_mem
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
