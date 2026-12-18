import HighBands
import RootGuardCertEval
import RootPrefixMoments
namespace Short2755.Primary.RootGame.HighTail.Physical
open Windows Grid.Join.CoverageSplit ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000

theorem iid (f : List Choice → ℚ) (n : ℕ) (H : List Choice) :
    hits f n H = umean (Fin n → Choice) fun B => f ((List.ofFn B).reverse ++ H) := by
  induction n generalizing H with
  | zero => simp [hits,umean_const]
  | succ n ih =>
    rw [hits,←umean_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Choice)),umean_prod]
    apply umean_congr
    intro a
    rw [ih]
    apply umean_congr
    intro t
    simp [List.ofFn_succ,Fin.consEquiv]

def scoreOne {n : ℕ} (U : ℕ) (B : Fin n → Choice) (t : Choice) : ℚ :=
  if RootPrice.passes U (Set.range B) t then 1 else 0

theorem stream (k : Fin 3) {n : ℕ} (lo : 29 ≤ n) :
    hits (excess k) n [] =
      umean (Fin n → Choice) fun B => umean Choice (scoreOne (16*2^k.val) B) := by
  rw [iid]
  apply umean_congr
  intro B
  have e : {h | h ∈ (List.ofFn B).reverse ++ []} = Set.range B := by
    ext a
    simp [List.mem_ofFn,Set.mem_range]
  rw [excess,if_neg (by simp; omega),e]
  rfl

variable {n : ℕ} (U : ℕ) (B : Fin n → Path) (p : Path)
def same (j : Fin n) := ownerAt U (tag (B j) 0) 14 = ownerAt U (tag p 0) 14
abbrev Owners := {j // same U B p j}
def number := Fintype.card (Owners U B p)
def peel : (Fin n → Guard) ≃ (Owners U B p → Guard) × ({j // ¬same U B p j} → Guard) :=
  Equiv.piEquivPiSubtypeProd (same U B p) (fun _ => Guard)

theorem avgGuard :
    umean (Fin n → Guard) (fun x => ratio (peel U B p x).1) = Cert.calcMean (number U B p) := by
  let e : Owners U B p ≃ Fin (number U B p) := Fintype.equivFin _
  rw [Terminal.average (peel U B p) (fun y => ratio y.1),umean_prod,←Cert.linked]
  simp only [umean_const]
  unfold law
  rw [←Terminal.average (Equiv.arrowCongr e (Equiv.refl Guard))]
  exact umean_congr (ratioEquiv e)

theorem allPass (R : Matrix n) (x : Fin n → Guard) (w : Tape) (g : Guard) :
    RootPrice.passes U (history (affix B R) x) (attach (pack p w) g) ↔
      (∀ s, localPass U p B s (R s) (w s)) ∧ passesGuard (peel U B p x).1 g := by
  have e (j : Fin n) : ownerAt U (attach (affix B R j) (x j)) 14 =
      ownerAt U (attach (pack p w) g) 14 ↔ same U B p j := by
    rw [ownerEq U _ (x j) (0,0) le_rfl,ownerEq U _ g (0,0) le_rfl]
    change ownerAt U (tag (B j) (fun s => R s j)) 14 = ownerAt U (tag p w) 14 ↔ _
    rw [sameRoot U (B j) _ 0 14,sameRoot U p w 0 14]
    rfl
  rw [←passesBySlot]
  constructor
  · intro h
    refine ⟨before _ _ x _ _ g _ h.1,?_⟩
    intro d hd
    obtain ⟨_,⟨j,rfl⟩,z,t⟩ := h.2 d hd
    exact ⟨⟨j,(e j).mp z⟩,(testEq _ _ _ _ _).mp t⟩
  · rintro ⟨h,s⟩
    refine ⟨before _ _ _ x _ _ g h,?_⟩
    intro d hd
    obtain ⟨j,t⟩ := s d hd
    exact ⟨_,⟨j.val,rfl⟩,(e _).mpr j.property,(testEq _ _ _ _ _).mpr t⟩
#print axioms allPass
end
end Short2755.Primary.RootGame.HighTail.Physical
