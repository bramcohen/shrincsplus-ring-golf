import Uniform2754TransportBottomDriverTransfer
import Uniform2754TransportBottomDriverReady
namespace Uniform2754.Compiler
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Label Answer Extra label extra)
open Uniform2754.Menu.Transport (Table original admitted)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000

/-- Reassemble a raw response using its label and retained conditional fiber. -/
def fill (v : Label) (e : Extra) : Answer :=
  if h : ∃ z, label z = v ∧ extra z = e then h.choose else 0

theorem fill_eq (z : Answer) : fill (label z) (extra z) = z := by
  have h : ∃ y, label y = label z ∧ extra y = extra z := ⟨z,rfl,rfl⟩
  rw [fill,dif_pos h]
  exact Menu.recover h.choose_spec.1 h.choose_spec.2

def Consistent (h : Hash) (T : Table) :=
  ∀ q : Query, ∀ k : Menu.Transport.Cell, addr q = k.val → h q = BitVec.ofFin (T k)

variable {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (h : Hash) (T : Table) (draw : Output K → Label → Extra)

def supplied (v : View (K × Coord)) (o : Output K) : Label :=
  if e : ∃ j, chosen a j = o then (v e.choose).getD (0,0) else saved a o

theorem supplied_eq (r : K × Coord → Bool) (o : Output K)
    (closed : ∀ j, chosen a j = o → r j = true) :
    supplied a (PublicRun.visible (original (w.build a u)) r) o = saved a o := by
  unfold supplied
  split
  · rename_i e
    rw [PublicRun.visible,if_pos (closed _ e.choose_spec)]
    exact (w.saved_chosen a u _).symm.trans (congrArg (saved a) e.choose_spec)
  · rfl

def Retained : Prop :=
  ∀ o, examined a o → middle o →
    draw o (saved a o) =
      extra (T ((w.build a u).cell (original (w.build a u)) (w.read o)))

def stored (v : View (K × Coord)) (o : Output K) : BitVec 256 :=
  let l := supplied a v o
  BitVec.ofFin (fill l (draw o l))

theorem stored_eq (consistent : Consistent h T) (ht : w.FromTable a u T)
    (fibers : Retained w a u T draw) (q : Query) (o : Output K)
    (matchAt : Matches w a u (original (w.build a u)) q o)
    (r : K × Coord → Bool) (closed : ∀ j, chosen a j = o → r j = true) :
    stored a draw (PublicRun.visible (original (w.build a u)) r) o = h q := by
  let k := (w.build a u).cell (original (w.build a u)) (w.read o)
  have eq : label (T k) = saved a o := w.saved_answer a u T ht matchAt.1
  rw [stored,supplied_eq w a u r o closed,fibers o matchAt.1 matchAt.2.1,
    ← eq,fill_eq]
  exact (consistent q k matchAt.2.2).symm


def available (v : View (K × Coord)) (j : K × Coord) := (v j).isSome

theorem available_eq (x : K × Coord → Label) (r : K × Coord → Bool) :
    available (PublicRun.visible x r) = r := by
  funext i
  cases e : r i <;> simp [available,PublicRun.visible,e]

def resolver (v : View (K × Coord)) (q : Query) (other : BitVec 256) : BitVec 256 :=
  if e : ∃ o, w.Recognized a u (available v) v (addr q) o then
    stored a draw v e.choose
  else other

theorem resolver_eq (consistent : Consistent h T) (ht : w.FromTable a u T)
    (fibers : Retained w a u T draw) (q : Query) (r : K × Coord → Bool)
    (closed : ∀ o, w.Recognized a u r (PublicRun.visible (original (w.build a u)) r) (addr q) o →
      ∀ j, chosen a j = o → r j = true)
    (clear : Clears w a u (original (w.build a u)) q r)
    (other : BitVec 256)
    (unseen : (∀ o, ¬Matches w a u (original (w.build a u)) q o) → other = h q) :
    resolver w a u draw (PublicRun.visible (original (w.build a u)) r) q other = h q := by
  rw [resolver,available_eq]
  split
  · rename_i e
    have hr := e.choose_spec
    have cl := closed _ hr
    rw [recognized_iff] at hr
    exact stored_eq w a u h T draw consistent ht fibers q _ ⟨hr.1,hr.2.1,hr.2.2.2.symm⟩ r cl
  · rename_i none
    exact unseen (fun o ho => none ⟨o,clear o ho⟩)
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000

variable {sz : Sizes} {K A : Type}

def closure (seed : K × Coord → Bool) (i : K × Coord) :=
  decide (∀ r, Forward r → (∀ j, seed j = true → r j = true) → r i = true)

theorem enlarges (seed : K × Coord → Bool) (i : K × Coord) (h : seed i = true) :
    closure seed i = true := by
  apply decide_eq_true
  exact fun _ _ hr => hr i h

theorem forward (seed : K × Coord → Bool) : Forward (closure seed) := by
  intro j hj
  apply decide_eq_true
  intro r closed ge
  apply closed
  have pass (i) (hi : closure seed i = true) := of_decide_eq_true hi r closed ge
  rcases j with ⟨k,⟨b,c,d⟩|⟨b,d⟩⟩
  · simp only [availableInputs] at hj ⊢
    split at hj <;> rename_i h
    · rw [dif_pos h]
      exact pass _ hj
    contradiction
  · simp only [availableInputs] at hj ⊢
    split at hj <;> rename_i h
    · rw [dif_pos h]
      exact pass _ hj
    rw [dif_neg h]
    exact ⟨pass _ hj.1,pass _ hj.2⟩

abbrev Grants (sz : Sizes) (K : Type) := History sz → Message → K × Coord → Bool
variable (g : Grants sz K)

def publicSet : History sz → K × Coord → Bool
  | [] => fun _ => false
  | .read .. :: es => publicSet es
  | .issue m _ :: es => closure (fun i => publicSet es i || g es m i)

theorem public_forward (es : History sz) : Forward (publicSet g es) := by
  induction es with
  | nil =>
    intro j hj
    rcases j with ⟨k,⟨b,c,d⟩|⟨b,d⟩⟩ <;> simp [availableInputs,publicSet] at hj
  | cons a es ih =>
    cases a with
    | issue => exact forward _
    | read => exact ih

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Output K → Label → Extra) (p : Service sz (K × Coord))

def install : Service sz (K × Coord) where
  grant es m := closure (fun i => publicSet p.grant es i || p.grant es m i)
  sign := p.sign
  answer es q v := resolver w a u draw v q (p.answer es q v)

variable (pg : Programs sz) (sk : SecretKey) (h : Hash) (t : Raw sz Bool)

theorem accessible (n : ℕ) :
    let s := real pg sk h (install w a u draw p) t n
    s.2 = publicSet p.grant s.1.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let srv := install w a u draw p
    change (real pg sk h srv t n).2 = publicSet p.grant (real pg sk h srv t n).1.2 at ih
    have he : real pg sk h srv t (n+1) = follow pg sk h srv (real pg sk h srv t n) :=
      walk_step pg sk h srv ((t,[]),fun _ => false) n
    intro s
    change (real pg sk h srv t (n+1)).2 = publicSet p.grant (real pg sk h srv t (n+1)).1.2
    rw [he]
    generalize real pg sk h srv t n = z at ih ⊢
    rcases z with ⟨⟨b,es⟩,r⟩
    change r = publicSet p.grant es at ih
    subst r
    funext j
    cases b with
    | done | ask => simp [follow,honest,Service.offer,publicSet]
    | sign m k =>
      simp only [follow,honest,srv,Service.offer,publicSet,install]
      cases e : publicSet p.grant es j with
      | false => simp
      | true =>
        exact (enlarges (fun i => publicSet p.grant es i || p.grant es m i) j
          (by simp [e])).symm
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500
set_option exponentiation.threshold 10000

variable {sz : Sizes} {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Output K → Label → Extra) (p : Service sz (K × Coord))
    (pg : Programs sz) (sk : SecretKey) (h : Hash) (T : Table) (t : Raw sz Bool)

/-- Remaining obligations only concern signing and fresh reads with no
examined middle match. All other callbacks are supplied by install. -/
def Outside (s : Session sz × (K × Coord → Bool)) : Prop :=
  let x := original (w.build a u)
  match s.1.1 with
  | .done _ => True
  | .ask q _ => cached q s.1.2 = none → (∀ o, ¬Matches w a u x q o) →
      p.answer s.1.2 q (PublicRun.visible x s.2) = h q
  | .sign m _ =>
      p.sign s.1.2 m (PublicRun.visible x (((install w a u draw p).machine t).merge s)) =
        evalWithAnswerFn h (pg .sign (sk,m))

theorem installed (consistent : Consistent h T) (ht : w.FromTable a u T)
    (fibers : Retained w a u T draw) (i : ℕ)
    (ok : Outside w a u draw p pg sk h t (real pg sk h (install w a u draw p) t i)) :
    Correct w a u (original (w.build a u)) pg sk h (install w a u draw p) t
      (real pg sk h (install w a u draw p) t i) := by
  have ready : Forward (real pg sk h (install w a u draw p) t i).2 := by
    rw [accessible w a u draw p pg sk h t i]
    exact public_forward _ _
  generalize real pg sk h (install w a u draw p) t i = s at ok ready ⊢
  rcases s with ⟨⟨z,es⟩,r⟩
  cases z with
  | done => trivial
  | sign => exact ok
  | ask q k =>
    intro fresh clear
    apply resolver_eq w a u h T draw consistent ht fibers q r _ clear _ (ok fresh)
    intro o seen j hj
    subst o
    exact ready j (w.clear_inputs a u r j seen.2.1 seen.2.2.1)

variable (tp : Coins) (adv : Adversary sz) (pk : PublicKey)

theorem installed_transfer (consistent : Consistent h T) (ht : w.FromTable a u T)
    (fibers : Retained w a u T draw)
    (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (floor : 3 ≤ calls h (pg .keygen sk))
    (low : ∀ m, 1 ≤ calls h (pg .sign (sk,m))) (Q : ℕ)
    (win : let r := execute h tp (count (after pg sk adv) 0) 0
           r.1 = true ∧ r.2 ≤ Q)
    (good : let t := compile pg adv tp pk
            let s := install w a u draw p
            ∀ i : Fin (Q-2), real pg sk h s t i.val =
              (s.machine t).run (original (w.build a u)) i.val →
              Outside w a u draw p pg sk h t (real pg sk h s t i.val)) :
    let t := compile pg adv tp pk
    let x := original (w.build a u)
    let run := (install w a u draw p).machine t
    (run.run x (Q-2)).1 = (.done true,(Raw.eval h pg sk t).2.2.reverse) ∨
    ∃ i : Fin (Q-2), Action.Clash w (run.action i.val) a u x :=
  transfer w a u _ pg sk h (install w a u draw p) tp adv pk kg floor low Q win
    (fun i same => installed w a u draw p pg sk h T _ consistent ht fibers i.val (good i same))
end
noncomputable section
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original admitted box)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000

variable {K A B : Type} (w : Layout K) (a c : K → Accepted)
    (u : Setup K A) (v : Setup K B) (m : MatchSlots a c)

include m
theorem examined_same (o : Output K) : examined a o ↔ examined c o := by
  cases o <;> simp only [examined,m.low]

theorem chosen_same : chosen a = chosen c := by
  funext j
  rcases j with ⟨k,⟨l,r,d⟩|⟨l,d⟩⟩ <;> simp only [chosen,m.sel]

theorem mid_keys (y : K × Coord → Label) (o : Output K) (seen : examined a o) (mid : middle o) :
    (w.build a u).keys y (w.read o) = (w.build c v).keys y (w.read o) := by
  change Menu.Transport.packet _ (w.operand a u y) _ = Menu.Transport.packet _ (w.operand c v y) _
  cases o with
  | nonce => contradiction
  | q k l r d i => simp only [Layout.read,Menu.Transport.packet,q_input,slot_q a c y m k l r _ i seen]
  | h k l d i => simp only [Layout.read,Menu.Transport.packet,h_input,slot_h a c y m k l d i seen]
  | pair k l p =>
    have left : p.1 ∈ side ((a k).low l) false := (a k).quarter_mem seen false
    have right : p.2 ∈ side ((a k).low l) true := (a k).quarter_mem seen true
    simp only [Layout.read,Menu.Transport.packet,c_input,slot_q a c y m k l false 0 p.1 left,
      slot_q a c y m k l true 0 p.2 right]

theorem same_loss (o : Output K) (seen : examined a o) (mid : middle o)
    (lost : ¬∃ j, chosen a j = o) : saved a o = saved c o := by
  cases o with
  | nonce => contradiction
  | q k l r d i =>
    have ne : i ≠ pick (pick (a k).chosen l) r := by
      intro e
      exact lost ⟨(k,.inl (l,r,⟨d.val,by omega⟩)),by simp [chosen,d.isLt,e]⟩
    have e := congrFun ((m.loss k).q l r ⟨d.val,by omega⟩) i
    change i ∈ side ((a k).low l) r at seen
    simp only [losses,Accepted.q,Menu.Transport.Chain.site,m.low,m.sel,List.mem_toFinset,
      seen,ne,ne_eq,not_false_eq_true,and_self,if_true,Option.some.injEq] at e
    exact e
  | h k l d i =>
    by_cases z : d.val = 0
    · simp only [saved,z]
      exact m.leaf k l i seen
    let n : Fin 7 := ⟨d.val-1,by omega⟩
    have plus : n.val+1 = d.val := by simp [n]; omega
    have ne : i ≠ pick (a k).chosen l := by
      intro e
      apply lost
      refine ⟨(k,.inr (l,n)),?_⟩
      simp [chosen,plus,d.isLt,e]
    have e := congrFun ((m.loss k).h l n) i
    change i ∈ ((a k).low l).examined at seen
    simp only [losses,Accepted.h,Menu.Transport.Chain.site,m.low,m.sel,List.mem_toFinset,
      seen,ne,ne_eq,not_false_eq_true,and_self,if_true,Option.some.injEq,plus] at e
    exact e
  | pair k l i =>
    have ne : i ≠ pick (a k).chosen l := by
      intro e
      exact lost ⟨(k,.inr (l,6)),by simp [chosen,e]⟩
    have e := congrFun ((m.loss k).h l 6) i
    change i ∈ ((a k).low l).examined at seen
    simp only [losses,Accepted.h,Menu.Transport.Chain.site,m.low,m.sel,List.mem_toFinset,
      seen,ne,ne_eq,not_false_eq_true,and_self,if_true,Option.some.injEq] at e
    exact e

theorem supply_same (y : View (K × Coord)) (o : Output K) (seen : examined a o) (mid : middle o) :
    supplied a y o = supplied c y o := by
  unfold supplied
  rw [← chosen_same a c m]
  split
  · rfl
  exact same_loss a c m o seen mid (by assumption)
end
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original admitted box)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000

variable {K A B : Type} [Fintype K] [DecidableEq K] (w : Layout K) (a c : K → Accepted)
    (u : Setup K A) (v : Setup K B) (m : MatchSlots a c)
include m

theorem missing_same (r : K × Coord → Bool) (o : Output K)
    (seen : examined a o) (mid : middle o) :
    w.firstMissing a u r (w.read o) = w.firstMissing c v r (w.read o) := by
  let x := original (w.build a u)
  have E : (w.build a u).excluded = (w.build c v).excluded := fixed a (a':=c) m.loss
  have hx : x ∈ box (w.build a u).excluded := admitted _
  have hy : x ∈ box (w.build c v).excluded := by rw [← E]; exact hx
  have z := w.first_eq a u r x hx (w.read o)
  rw [E,mid_keys w a c u v m x o seen mid,w.first_eq c v r x hy] at z
  exact (Option.map_injective (f:=fun j => (j,x j)) (fun _ _ h => congrArg Prod.fst h)) z.symm

theorem recognized_same (y : View (K × Coord)) (n : ℕ) :
    w.Recognized a u (available y) y n = w.Recognized c v (available y) y n := by
  funext o
  apply propext
  unfold Recognized
  rw [← examined_same a c m o]
  refine and_congr_right fun seen => and_congr_right fun mid => ?_
  rw [missing_same w a c u v m _ _ seen mid,mid_keys w a c u v m _ _ seen mid]

variable {sz : Sizes} (draw : Output K → Label → Extra) (p : Service sz (K × Coord))

theorem resolve_same (y : View (K × Coord)) (q : Query) (fallback : BitVec 256) :
    resolver w a u draw y q fallback = resolver w c v draw y q fallback := by
  unfold resolver
  rw [← recognized_same w a c u v m y (addr q)]
  split
  · rename_i e
    have ok := e.choose_spec
    unfold stored
    rw [supply_same a c m _ _ ok.1 ok.2.1]
  · rfl

theorem install_same :
    install w a u draw p = install w c v draw p := by
  have eq : (fun (es : History sz) q y => resolver w a u draw y q (p.answer es q y)) =
      (fun es q y => resolver w c v draw y q (p.answer es q y)) :=
    funext fun _ => funext fun _ => funext fun _ => resolve_same w a c u v m draw _ _ _
  unfold install
  rw [eq]
end
end Uniform2754.Compiler
