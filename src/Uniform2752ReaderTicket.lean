import Uniform2752ReaderService

/-! A total internal ticket codec, and the common unframed padding address.
The enlarged reply type is used only between the service and the reader. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg words frame frame_eq)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 10000

def padding : Query := ⟨0, 255#512⟩

theorem padding_unframed : frame padding = none := by
  cases h : frame padding with
  | none => rfl
  | some p =>
    rcases p with ⟨r,m⟩
    have e := congrArg (fun q : Query => unpackWord q.2 0) (frame_eq.mp h)
    simp only [msg, query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)] at e
    exact False.elim ((by decide : (3#64) ≠ 255#64) e)

abbrev Lookup := Option (Salt × _root_.Alias29.Digest.Answer)
abbrev enlarged (sz : Sizes) : Sizes := ⟨sz.signature + 44⟩
abbrev Internal (sz : Sizes) := Lookup × Option (Signature sz)

private theorem capacity {A B S T : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T]
    (n : ℕ) (ha : Fintype.card A = 2^92) (hb : Fintype.card B = 2^256)
    (hs : Fintype.card S = 2^(8*n)) (ht : Fintype.card T = 2^(8*(n+44))) :
    Fintype.card (Option (A × B) × Option S) ≤ Fintype.card T := by
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_option, Fintype.card_prod,
    ha, hb, hs, ht, Nat.mul_add 8 n 44, pow_add]
  have pos : 0 < 2^(8*n) := by positivity
  norm_num
  omega

theorem room (sz : Sizes) :
    Fintype.card (Internal sz) ≤ Fintype.card (Signature (enlarged sz)) :=
  capacity (A := Salt) (B := _root_.Alias29.Digest.Answer) (S := Signature sz)
    (T := Signature (enlarged sz)) sz.signature (ZMod.card _) (Fintype.card_fin _)
      (Fintype.card_bitVec _) (Fintype.card_bitVec _)

private def pack {A B : Type} [Fintype A] [Fintype B]
    (h : Fintype.card A ≤ Fintype.card B) : A ↪ B where
  toFun a := (Fintype.equivFin B).symm (Fin.castLE h (Fintype.equivFin A a))
  inj' := by
    intro a b e
    have eq := (Fintype.equivFin B).symm.injective e
    exact (Fintype.equivFin A).injective (Fin.ext (congrArg (fun i : Fin (Fintype.card B) => i.val) eq))

def encode {sz : Sizes} (a : Internal sz) : Option (Signature (enlarged sz)) :=
  some (pack (room sz) a)

theorem encode_injective (sz : Sizes) : Function.Injective (encode (sz := sz)) :=
  fun _ _ e => (pack (room sz)).injective (Option.some.inj e)

def decode {sz : Sizes} : Option (Signature (enlarged sz)) → Internal sz :=
  Function.invFun (encode (sz := sz))

theorem decode_encode {sz : Sizes} (a : Internal sz) :
    decode (sz := sz) (encode (sz := sz) a) = a :=
  Function.leftInverse_invFun (encode_injective sz) a

variable {sz : Sizes}
def record (o : Message → Lookup) : Event sz → Event (enlarged sz)
  | .read q v => .read q v
  | .issue m a => .issue m (encode (sz := sz) (o m, a))

def erase : Event (enlarged sz) → Event sz
  | .read q v => .read q v
  | .issue m a => .issue m (decode (sz := sz) a).2

theorem erase_record (o : Message → Lookup) (e : Event sz) : erase (record o e) = e := by
  cases e <;> simp only [erase, record, decode_encode]

theorem cached_record (o : Message → Lookup) (es : History sz)
    (pre : History (enlarged sz)) (r : Query) :
    cached r (es.map (record o) ++ pre) = (cached r es).or (cached r pre) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    cases a with
    | issue => exact ih
    | read j v =>
      simp only [List.map_cons, List.cons_append, record, cached]
      split
      · rfl
      · exact ih

open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout

variable {D : Type} (o : Message → Lookup) (b : BitVec 256)

def pref (s : Sizes) : History s :=
  [.read padding b, .read padding b, .read padding b, .read padding b]

def history (es : History sz) : History (enlarged sz) :=
  es.map (record o) ++ pref b (enlarged sz)

theorem history_length (es : History sz) : (history o b es).length = es.length + 4 := by
  simp [history, pref]

def encodedTree (t : Raw sz Bool) : Raw (enlarged sz) Bool :=
  unpack (fun a => (decode (sz := sz) a).2) t

def session (z : Session sz) : Session (enlarged sz) :=
  (encodedTree z.1, history o b z.2)

/-- The sign response stores the opening even on an absent payload.
The unframed padding address returns the fixed background word. -/
structure Specializes (p : Service sz D) (u : Service (enlarged sz) D) : Prop where
  first : u.answer [] padding (fun _ => none) = b
  repeatPad : ∀ es v, p.answer es padding v = b
  others : ∀ es r v, r ≠ padding → u.answer (history o b es) r v = p.answer es r v
  grants : ∀ es m, u.grant (history o b es) m = p.grant es m
  signs : ∀ es m v, u.sign (history o b es) m v =
    encode (sz := sz) (o m, p.sign es m v)

variable {o b} {p : Service sz D} {u : Service (enlarged sz) D}
    (h : Specializes o b p u)
include h

theorem Specializes.answer (es : History sz) (r : Query) (v : View D) :
    (cached r (history o b es)).getD (u.answer (history o b es) r v) =
    (cached r es).getD (p.answer es r v) := by
  unfold history
  rw [cached_record]
  cases c : cached r es with
  | some a => rfl
  | none =>
    by_cases he : r = padding
    · subst r
      simp [pref, cached, h.repeatPad]
    · have miss : cached r (pref b (enlarged sz)) = none := by
        simp [pref, cached, Ne.symm he]
      rw [miss]
      exact h.others es r v he

theorem Specializes.offer (z : Session sz) :
    u.offer (session o b z) = p.offer z := by
  rcases z with ⟨t, es⟩
  cases t with
  | done | ask => rfl
  | sign m k => exact h.grants es m

theorem Specializes.next (z : Session sz) (v : View D) :
    u.next (session o b z) v = session o b (p.next z v) := by
  rcases z with ⟨t, es⟩
  cases t with
  | done => rfl
  | ask r k =>
    change (encodedTree (k ((cached r (history o b es)).getD (u.answer (history o b es) r v))),
      Event.read r ((cached r (history o b es)).getD (u.answer (history o b es) r v)) ::
        history o b es) = _
    rw [h.answer]
    rfl
  | sign m k =>
    change (encodedTree (k (decode (sz := sz) (u.sign (history o b es) m v)).2),
      Event.issue m (u.sign (history o b es) m v) :: history o b es) = _
    rw [h.signs, decode_encode]
    rfl

theorem Specializes.synchronize (t : Raw sz Bool) (x : D → Label) (i : ℕ) :
    let w := (p.machine t).run x i
    (u.machine (reads padding (encodedTree t) 4)).run x (4+i) =
      (session o b w.1, w.2) := by
  dsimp only
  induction i with
  | zero =>
    change (u.machine (reads padding (encodedTree t) 4)).run x
      (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = _
    simp only [PublicRun.run, PublicRun.step, Service.machine, Service.next, reads, cached,
      Option.getD, if_true, session, history, pref, List.map_nil, List.nil_append]
    rw [← h.first] <;> rfl
  | succ i ih =>
    rw [Nat.add_succ, PublicRun.run, ih]
    simp only [PublicRun.run, PublicRun.step, Service.machine]
    unfold PublicRun.merge
    simp only [h.offer, h.next]

end
end Uniform2754.Compiler.Tape.ReaderService
