import Uniform2754TransportJoined
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 550
abbrev Location := Position × Fin 64
def everywhere : Layout Location :=
  ⟨Prod.fst,Prod.snd,fun _ _ => Prod.ext⟩

def operands (T : Table) (base : Base) : Port Location → Half → Label
  | .q j b c d, i => (everywhere.qchain T base j b c).atDegree (d.val+1) i.1
  | .h j b d, p => (everywhere.hchain T base j b).atDegree (d.val+1) p
  | .pair j b c, i => (everywhere.qchain T base j b c).atDegree 0 i.1
  | .top j b, p => (everywhere.hchain T base j b).atDegree 0 p

def fallback (T : Table) (base : Base) :=
  Function.extend everywhere.field (operands T base) (fun _ _ => (0,0))

theorem fallback_port (T : Table) (base : Base) (p : Port Location) :
    fallback T base (everywhere.field p) = operands T base p :=
  everywhere.finj.extend_apply _ _ _

variable {K S : Type} (w : Layout K)
def location (k : K) : Location := (w.pos k,w.owner k)
def outside (j : Location) : Prop := ∀ k, j ≠ w.location k

def liftPort : Port K → Port Location
  | .q k b c d => .q (w.location k) b c d
  | .h k b d => .h (w.location k) b d
  | .pair k b c => .pair (w.location k) b c
  | .top k b => .top (w.location k) b
def source : Port Location → Location
  | .q j .. | .h j .. | .pair j .. | .top j .. => j

theorem lift_field (p : Port K) : everywhere.field (w.liftPort p) = w.field p := by
  cases p <;> rfl

variable (a : K → Accepted) (u : Setup K S)
theorem outside_port (p : Port Location) (ho : w.outside (source p)) :
    w.fields a u.fallback (everywhere.field p) = .fixed (u.fallback (everywhere.field p)) := by
  have n : ¬ ∃ v, w.field v = everywhere.field p := by
    rintro ⟨v,e⟩
    have he := everywhere.finj ((w.lift_field v).trans e)
    subst p
    cases v <;> exact ho _ rfl
  simp [fields,Function.extend,n]

variable (T : Table) (base : Base)
theorem outside_operand (e : u.fallback = fallback T base) (x : K × Coord → Label)
    (p : Port Location) (ho : w.outside (source p)) :
    w.operand a u x (everywhere.field p) = operands T base p := by
  change value x (w.fields a u.fallback (everywhere.field p)) = _
  rw [w.outside_port a u p ho,e,fallback_port]
  rfl

def loc (j : Location) := (j.1,j.2.val)
def addrSlot : Read Half → Position × ℕ
  | .owner p i _ _ => (p,i.val)
  | r => (ownerSlot r).getD (0,0)

def publicValue (r : Read Half) (v : Label) : Label :=
  match r with
  | .owner .. => truncate v
  | _ => v

theorem shape {base v} {r s : Read Half} (e : packet base v r = packet base v s) :
    addrSlot r = addrSlot s ∧ publicValue r = publicValue s := by
  have eq := form_eq e
  cases r <;> cases s <;> simp [form] at eq <;>
    constructor <;> first | rfl | (simp only [addrSlot,ownerSlot]; grind)

theorem slot_read (o : Output Location) :
    addrSlot (everywhere.read o) = loc (ownerOf o) := by
  have bt (b : Bool) : b.toNat < 2 := by cases b <;> decide
  cases o with
  | nonce k b c i | q k b c _ i =>
    simp [addrSlot,ownerSlot,read,qi,hi,everywhere,ownerOf,loc]
    have := bt b; have := bt c; omega
  | pair k b p | h k b _ p =>
    simp [addrSlot,ownerSlot,read,hu,hi,everywhere,ownerOf,loc]
    have := bt b; omega

theorem marked_slot (i : K × Coord) :
    ∃ k, addrSlot (w.addr a i) = loc (w.location k) := by
  obtain ⟨k,h⟩ := w.belongs (chosen a i)
  refine ⟨k,?_⟩
  unfold addr
  generalize chosen a i = o at *
  cases o <;> simp [addrSlot,read] <;> simp only [read] at h <;> rw [h] <;> rfl

theorem ordinary_outside {r : Read Half} {j : Location}
    (e : addrSlot r = loc j) (ho : w.outside j) : ∀ i, w.addr a i ≠ r := by
  rintro i rfl
  obtain ⟨k,h⟩ := w.marked_slot a i
  have ne := e.symm.trans h
  exact ho k (Prod.ext (congrArg (@Prod.fst Position ℕ) ne) (Fin.ext (congrArg Prod.snd ne)))


theorem logs_key (key : Read Half → ℕ) (v : Read Half → Option Label)
    (c : Control (Read Half) S) (n : ℕ) (s : S) (log : List (Read Half))
    {r} (hr : r ∈ asked c key v n s log) :
    key r ∈ (run c key v n s log).2.map key := by
  induction n generalizing s log with
  | zero => simp [asked] at hr
  | succ n ih =>
    cases e : c.next s with
    | none => simp [asked,e] at hr
    | some i =>
      simp only [asked,e,List.mem_cons] at hr
      simp only [run,e]
      rcases hr with rfl|h
      · refine List.map_subset _ (keeps _ _ _ _ _ _) ?_
        split
        · exact (lookup_mem _ _ _).mp (by assumption)
        · simp
      · exact ih _ _ h

theorem same_keys {x y : K × Coord → Label}
    (hx : ∀ j, (marks a j).ok (x j)) (hy : ∀ j, (marks a j).ok (y j)) :
    Same ((w.build a u).keys x) ((w.build a u).keys y) := by
  apply packet_same
  intro f
  cases (w.build a u).fields f with
  | fixed _ => exact fun _ _ => Iff.rfl
  | marked j slot =>
    exact fun i k => unary_eq _ (marks a j).hd
      (((marks a j).ok_iff _).mp (hx j)) (((marks a j).ok_iff _).mp (hy j)) (slot i) (slot k)

variable [Fintype K] [DecidableEq K]
theorem outside_read {j : Location} (ho : w.outside j)
    {r : Read Half} (slot : addrSlot r = loc j)
    (hr : r ∈ w.requests a u (original (w.build a u)))
    {x : K × Coord → Label} {U : Table}
    (hx : x ∈ box (w.build a u).excluded)
    (orig : w.observes a u (original (w.build a u)) T)
    (obs : w.observes a u x U) :
    publicValue r (w.reducedAt a u x U r) =
      publicValue r (w.reducedAt a u (original (w.build a u)) T r) := by
  let t := w.build a u
  let y := original t
  have mem : t.keys y r ∈ (t.trace y).2.map (t.keys y) :=
    logs_key (t.keys y) (t.visible y) t.ctrl t.fuel t.start [] hr
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
  have sh := shape (base:=t.base y) (v:=fun f => value y (t.fields f)) eq
  have ni := w.ordinary_outside a (sh.1.trans slot) ho
  have hd : i ∈ w.domain a u := List.mem_toFinset.mpr ((w.ordinary_iff a _ i).mpr ⟨hi,ni⟩)
  have hv := (obs.2 i hd).trans (orig.2 i hd).symm
  have ne : w.hidden a i ≠ true := fun e => (not_exists.mpr ni) ((w.hidden_eq a i).mp e)
  have hi' : publicValue i (w.reducedAt a u x U i) =
      publicValue i (w.reducedAt a u y T i) := by
    simp only [output,if_neg ne] at hv
    cases i <;> exact Option.some.inj hv
  have eq' := (w.same_keys a u ((t.clean y).mpr (admitted t)) ((t.clean x).mpr hx) i r).mp eq
  have cy : t.cell y i = t.cell y r := Fin.ext eq
  have cx : t.cell x i = t.cell x r := Fin.ext eq'
  change publicValue i (label (U (t.cell x i))) = publicValue i (label (T (t.cell y i))) at hi'
  rw [cx,cy,sh.2] at hi'
  exact hi'
#print axioms outside_read
end
end Uniform2754.Menu.Transport.QueueSite.Layout
