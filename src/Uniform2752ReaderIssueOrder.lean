import Uniform2752ReaderIssueFacts
import Uniform2752ReaderIssueRoots
import Uniform2752ReaderIssueInstall

/-! ReaderIssueBuckets2752 §§3–4. Instantiate the initial cursor at
the installed budget and the ordered R2 tape. Slot and record writes,
initial frame readiness and callback effects remain machine inputs. -/
namespace Uniform2752.Reuse.Mask.LogRows
open Uniform2752.CountScreen (data newCT)
open Alias29.Shortage (Ans)
open Indexed
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
attribute [local irreducible] data oldChild

variable {l d : ℕ} {r : Roots l}

def Roots.lookups (r : Roots l) (d : ℕ) :=
  ((indexed (lowTag d ∘ Roots.label r.left) (lowTag d ∘ Roots.label r.right)
    (oldChild l)).take (data l).offers).map r.packedAt

def Roots.row (r : Roots l) (b : Bool) :=
  (List.range (oldChild l)).map (Roots.label (if b then r.right else r.left))

def boundedTag {d : ℕ} (hd : 0 < d) (x : Tip) : Fin d :=
  ⟨lowTag d x, Nat.mod_lt _ hd⟩

theorem safe_bounded (hd : 0 < d) {xs : List Tip} (safe : Safe (lowTag d) xs) :
    Safe (boundedTag hd) xs := by
  refine ⟨safe.1,fun k => ?_⟩
  simpa only [chain, boundedTag, Fin.ext_iff] using safe.2 k.val

theorem Reference.install_side (h : Reference r d) (hd : 0 < d) (b : Bool) (base : Fin d → ℕ)
    (w : Writer (boundedTag hd) base (r.row b)) :
    ∃ s ends, Stores (boundedTag hd) base w.start (r.row b) s ∧
      Buckets s base (chain (boundedTag hd) (r.row b)) ends := by
  apply Indexed.install
  apply safe_bounded
  cases b
  · exact safe_labels _ h.left
  · exact safe_labels _ h.right

variable {J : Type} [Fintype J] [DecidableEq J] {sp : DrawSplit J}
    (a : Lists l sp) (v : J → Ans) (ok : ¬ a.short (sp.equiv v).1)

def drawAt (sp : DrawSplit J) (v : J → Ans) (i : Fin (2^256)) : BitVec 256 :=
  BitVec.ofFin ((sp.equiv v).2 i)

theorem ordered_tape (h : Reference r d) (eq : a.pairs _ ok = r.encode) :
    List.ofFn (a.tape v ok) = (r.lookups d).map (drawAt sp v) := by
  rw [Roots.lookups,h.requests,List.map_ofFn]
  unfold Lists.tape
  rw [eq]
  rfl

def ordered_start (hl : l < 4) (h : Reference r d) (eq : a.pairs _ ok = r.encode)
    {S : Type} (loop : Cursor S (unitPolicy l a.carry).step) (s : S)
    (init : ∀ t : Replies (data l).offers, List.ofFn t = (r.lookups d).map (drawAt sp v) →
      loop.ready t (physicalOffers l) 0 s) :
    Invocation a.carry (a.tape v ok) where
  State := S
  loop := loop
  start := s
  budget := physicalOffers l
  room := (limits hl).1
  init := init _ (ordered_tape a v ok h eq)

end
end Uniform2752.Reuse.Mask.LogRows
