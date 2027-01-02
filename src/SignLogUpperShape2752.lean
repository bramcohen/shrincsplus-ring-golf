import SignLogUpperRoot2752
import SignLogOwnerDecoder2752

/-! Shape invariant for ragged upper rows. See SignLogUpperModel2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.UpperModel
open Alias29.Shortage (Ans)
open Uniform2752.JoinTails (Fixed Site widths moduli)
open Uniform2752.CountScreen (data)
open Uniform2752.CapRowBounds (rowMod label120)
open ShrincsGolfCandidate.Match (cntS)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
open OwnerModel (labelDec label_mod label_low lhs rhs separate includeBoth)

structure Shape where
  old : ℕ
  cap : ℕ
  slots : ℕ
  extra : List (ℕ × ℕ)
  charge : Option (Fin 3 × ℕ)

def full (c t : ℕ) : Shape := ⟨c,c,t,[],none⟩

def level (k : Fin 3) (n o c t : ℕ) (p : List (ℕ × ℕ)) : Shape :=
  ⟨o,c,t,p,some (k,n)⟩

variable {Q : Type} {c t : ℕ} {k : Fin 3}

structure Fits (M : TreeModel Q Label) (s : Shape) : Prop where
  slots : M.T ≤ s.slots
  old : M.oldCap = s.old
  cap : M.newCap = s.cap
  base : match s.charge with
    | none => ∀ ω, ¬ M.oldShort ω
    | some (i,n) => Tracked i n M ∧ M.outDec = labelDec
  extra : ∀ {N : ℕ} (e : Fin M.T ↪ Fin N),
    Owner s.cap s.extra (fun ω : Fin N → Ans =>
      ∃ xs, M.evalSlot (ω ∘ e) = some xs ∧ xs.length < s.cap)

theorem Fits.upgrade {M : TreeModel Q Label} (h : Fits M (full c t))
    (dec : M.outDec = labelDec) (n b : ℕ) (le : t ≤ b) :
    Fits M (level k n c c b []) where
  slots := h.slots.trans le
  old := h.old
  cap := h.cap
  base := by
    have clear : ∀ ω, ¬ M.oldShort ω := h.base
    exact ⟨fun e => Cover.empty (fun ω => clear (ω ∘ e)), dec⟩
  extra e := h.extra e

theorem all_join {L R : TreeModel Q Label} (l : Fits L (full c t)) (r : Fits R (full c t))
    (n : ℕ) (bound : n ≤ c * c)
    (apart : Disjoint L.region R.region) (pkt : Label × Label ↪ Q)
    (away : Disjoint (L.region ∪ R.region) (Set.range pkt)) :
    Fits (TreeModel.joinNode (fun _ _ => true) n n le_rfl L R apart pkt away labelDec label_low)
      (full n (t + t + n)) where
  slots := Nat.add_le_add (Nat.add_le_add l.slots r.slots) (Nat.le_refl n)
  old := rfl
  cap := rfl
  base := TreeModel.joinNode_mod_one_no_oldShort n c bound L R l.old l.cap r.old r.cap
    apart pkt away labelDec label_low l.base r.base
  extra e := TreeModel.unchanged_extraShort_empty
    (TreeModel.joinNode (fun _ _ => true) n n le_rfl L R apart pkt away labelDec label_low) e

def agreeAt (m : ℕ) (x y : Label) : Bool :=
  decide (x.val % 2^120 % m = y.val % 2^120 % m)

theorem agree_dec (m : ℕ) (a b : Ans) :
    agreeAt m (labelDec a) (labelDec b) =
      decide ((lowBits 120 a).val % m = (lowBits 120 b).val % m) := by
  unfold agreeAt
  rw [label_mod, label_mod]
  rfl

theorem agree_nine (a b : Ans) :
    agreeAt 512 (labelDec a) (labelDec b) = decide (lowBits 9 a = lowBits 9 b) := by
  rw [agree_dec]
  have eq (z : Ans) : (lowBits 120 z).val % 512 = (lowBits 9 z).val :=
    Nat.mod_mod_of_dvd z.toNat (Nat.pow_dvd_pow 2 (by decide : 9 ≤ 120))
  simp only [eq, Fin.ext_iff]

def nextShape (k : Fin 3) (d : Fin 8) (n c t : ℕ) (p : List (ℕ × ℕ)) : Shape :=
  let o := (widths k).get d.castSucc
  level k d.val o n (t + t + n) (if o = n then [] else (9,c) :: p)

theorem charged_join {L R : TreeModel Q Label} {p : List (ℕ × ℕ)}
    (k : Fin 3) (d : Fin 8)
    (l : Fits L (level k (d.val + 1) ((widths k).get d.succ) c t p))
    (r : Fits R (level k (d.val + 1) ((widths k).get d.succ) c t p))
    (n : ℕ) (le : (widths k).get d.castSucc ≤ n)
    (changeMod : (widths k).get d.castSucc ≠ n → (moduli k).get d = 512)
    (apart : Disjoint L.region R.region) (pkt : Label × Label ↪ Q)
    (away : Disjoint (L.region ∪ R.region) (Set.range pkt)) :
    Fits (TreeModel.joinNode (agreeAt ((moduli k).get d)) ((widths k).get d.castSucc)
      n le L R apart pkt away labelDec label_low) (nextShape k d n c t p) := by
  have bl : Tracked k (d.val + 1) L ∧ L.outDec = labelDec := l.base
  have br : Tracked k (d.val + 1) R ∧ R.outDec = labelDec := r.base
  refine ⟨Nat.add_le_add (Nat.add_le_add l.slots r.slots) (Nat.le_refl n), rfl, rfl, ?_, ?_⟩
  · refine ⟨tracked_join k d (agreeAt ((moduli k).get d)) n le L R (Nat.le_of_eq l.old.symm) (Nat.le_of_eq r.old.symm)
      ?_ apart pkt away labelDec label_low bl.1 br.1, rfl⟩
    rw [bl.2, br.2]
    exact agree_dec _
  intro N e
  dsimp only [nextShape, level]
  split
  · rename_i same
    subst n
    exact TreeModel.unchanged_extraShort_empty
      (TreeModel.joinNode (agreeAt ((moduli k).get d)) _ _ le L R apart pkt away labelDec label_low) e
  · rename_i diff
    have ha : ∀ a b, agreeAt ((moduli k).get d) (L.outDec a) (R.outDec b) =
        decide (lowBits 9 a = lowBits 9 b) := by
      rw [bl.2, br.2, changeMod diff]
      exact agree_nine
    exact TreeModel.joinNode_extraShort_owner (by decide : 9 ≤ 256) (agreeAt ((moduli k).get d)) ((widths k).get d.castSucc) n le le_rfl L R
      (Nat.le_of_eq l.cap.symm) (Nat.le_of_eq r.cap.symm) ha apart pkt away labelDec label_low
      e (l.extra _) (r.extra _)

#print axioms Fits.upgrade
#print axioms all_join
#print axioms agree_dec
#print axioms agree_nine
#print axioms charged_join
end Uniform2752.GiveUp.LogRows.Orders.UpperModel
