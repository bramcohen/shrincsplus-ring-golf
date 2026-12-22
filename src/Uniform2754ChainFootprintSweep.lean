import Uniform2754ChainFootprintBlend
import Uniform2754ChainPrefixProofIndexRun

/-! Share the deck across the four one-step suffixes and the four
    two-step suffixes. The same bundled check implies each ordinary
    Index.audit. No shape assumption on the pages is required. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Sweep
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

variable (u n N : ℕ)

def check (D : Deck) (C : Switches) (F : Cache) (P : PartialPage) (v j : ℕ) :=
  decide (Accepted (F j) (pad (Blend.shared u j n N D C (raisePage (Roll.remember P))) v))

theorem check_eq (A : ℕ → Deck) (C : Switches) (F : Cache) (P : PartialPage) (v j : ℕ) :
    check u n N (A j) C F P v j = ticket u n N A C F P v j := by
  rw [check,Blend.shared_eq,Roll.remember_eq,ticket]

def one (D : Deck) (C : Switches) (F : Cache) (P : PartialPage) :=
  check u n N D C F P 0 8

def two (D : Deck) (C : Switches) (F : Cache) (P : PartialPage) :=
  check u n N D C F P 0 9 && check u n N D C F (loadStep F 9) 0 8

variable (A : ℕ → Deck) (C : Switches)

theorem one_eq (F : Cache) (P : PartialPage) :
    one u n N (A 8) C F P = audit u n N 9 A C F P 0 1 := by
  rw [one,check_eq]
  simp [audit]

theorem two_eq (F : Cache) (P : PartialPage) (h : A 9 = A 8) :
    two u n N (A 8) C F P = audit u n N 10 A C F P 0 2 := by
  rw [two,show check u n N (A 8) C F P 0 9 = ticket u n N A C F P 0 9 from
    h ▸ check_eq u n N A C F P 0 9,check_eq]
  simp [audit]

variable (W : Fin 44 → Cache) (H : Fin 44 → PartialPage)

def suffixes :=
  ([36,37,38,39] : List (Fin 44)).all (fun p => one u n N (A 8) C (W p) (H p)) &&
  ([40,41,42,43] : List (Fin 44)).all (fun p => two u n N (A 8) C (W p) (H p))

theorem suffixes_ok (same : A 9 = A 8) (ok : suffixes u n N A C W H = true)
    (p : Fin 44) (hp : 32 ≤ p.val) (b : Fin 11) (hb : b.val = p.val/4) :
    audit u n N b A C (W p) (H p) 0 (b.val-8) = true := by
  rw [suffixes,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at ok
  by_cases early : p.val < 36
  · rw [show b.val-8 = 0 by omega]
    rfl
  by_cases mid : p.val < 40
  · have member : p ∈ ([36,37,38,39] : List (Fin 44)) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have hit := ok.1 p member
    rw [one_eq] at hit
    rw [show b = 9 by omega]
    exact hit
  · have member : p ∈ ([40,41,42,43] : List (Fin 44)) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have hit := ok.2 p member
    rw [two_eq _ _ _ _ _ _ _ same] at hit
    rw [show b = 10 by omega]
    exact hit

#print axioms suffixes_ok

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Sweep
