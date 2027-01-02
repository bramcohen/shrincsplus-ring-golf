import Uniform2754TransportBottomDriverOuterServiceHits
namespace Uniform2754.Compiler.Tape
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)
variable (i : Fin n) (e : Tape n) (agree : ∀ j : Fin n, j.val < i.val → e j = d j) (es : History sz)
include agree in
theorem before_read (q : Query) (lt : es.length < i.val) :
    (response c ss U e).read es q = (response c ss U d).read es q := by
  have ok : es.length < n := lt.trans i.isLt
  have ne := agree ⟨es.length,ok⟩ lt
  simp only [response,joined,panel,assemble,entry]
  split
  · simp only [sb,readout,portion,dif_pos ok,ne]
  rfl
theorem before_sign (m : Message) :
    (response c ss U e).sign es m = (response c ss U d).sign es m := by
  simp only [response,joined,panel,assemble,entry]
  cases h : c.choice es m with
  | none => rfl
  | some p =>
    simp only [sb]
    split_ifs <;> rfl
include agree in
theorem before_time (j : ℕ) (le : j ≤ i.val) :
    snapshot c ss U e j = snapshot c ss U d j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold snapshot
    rw [Run.next,Run.next]
    have eq := ih (by omega)
    unfold snapshot at eq
    rw [eq]
    apply Run.next_eq
    have len := lt_of_le_of_lt (short c ss U d j) (show j < i.val from le)
    change Run.compatible (response c ss U e).plain (response c ss U d).plain
      (snapshot c ss U d j) _ _
    generalize snapshot c ss U d j = s at *
    rcases s with ⟨pg,h⟩
    cases pg with
    | done => trivial
    | ask q _ => exact fun _ => before_read c ss U d i e agree h q len
    | sign m _ => exact before_sign c ss U d e h m

variable (pick : Query → Option Cell) (proper : ∀ q k, pick q = some k → one q = some k)
def tick (j : Fin n) := (Run.askAt (snapshot c ss U d j.val)).bind pick
theorem picked (j : Fin n) (k : Cell) (h : tick c ss U d pick j = some k) :
    ∃ q cont es, snapshot c ss U d j.val = (.ask q cont,es) ∧ cached q es = none ∧ pick q = some k := by
  unfold tick at h
  generalize snapshot c ss U d j.val = s at *
  rcases s with ⟨pg,es⟩
  cases pg with
  | ask q cont =>
    simp only [Run.askAt] at h
    split at h
    · rename_i hx
      exact ⟨q,cont,es,rfl,hx,h⟩
    contradiction
  | done | sign => contradiction
include proper in
theorem orderedAt (i j : Fin n) (k : Cell) (hi : tick c ss U d pick i = some k)
    (hj : tick c ss U d pick j = some k) : j.val ≤ i.val := by
  obtain ⟨q,r,l,eq,_,p⟩ := picked c ss U d pick i k hi
  obtain ⟨q',r',l',eq',fresh,p'⟩ := picked c ss U d pick j k hj
  have same := one_unique (proper q k p) (proper q' k p')
  subst q'
  by_contra! h
  let x := answers c ss d U
  have z : (x.srv.machine x.pg).run x.x i.val = ((.ask q r,l),((x.srv.machine x.pg).run x.x i.val).2) :=
    Prod.ext eq rfl
  have read := read_once x.srv x.pg x.x q _ j.val h r l _ z
  change cached q (snapshot c ss U d j.val).2 ≠ none at read
  rw [eq'] at read
  exact read fresh
def schedule (proper : ∀ q k, pick q = some k → one q = some k) (n : ℕ) :
    Exchange.Schedule Cell Menu.Answer n where
  key t j := tick c ss U t pick j
  before t v j same := by
    unfold tick
    rw [before_time c ss U v j t same j.val le_rfl]
  distinct t l j k h g :=
    Fin.ext (le_antisymm (orderedAt c ss U t pick proper j l k g h) (orderedAt c ss U t pick proper l j k h g))
end Services
end Joint
end Outer
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

theorem place_eq (m : Width) (p : Place) (q : Query) (k : Cell)
    (use : selectedRegion (physicalLayout m p) q) (hk : one q = some k) : owner k = p := by
  have e : addr q = k.val := by
    unfold one at hk; split at hk
    · exact congrArg Fin.val (Option.some.inj hk)
    contradiction
  obtain ⟨o,_,b,v,r,h,hr⟩ := use
  have hp : site (place r) = Calls.Wire.widen p := by rw [hr]; cases o <;> rfl
  have he := h.symm.trans e
  apply owner_eq
  cases r <;> first | exact .inl ⟨_,he,hp⟩ | exact .inr ⟨_,he,hp⟩
def openCell (z : Config) (U : Table) (q : Query) (k : Cell) :=
  ∃ y, ∃ h : z.actual U z.fuel y, selectedRegion z.layout q ∧
    vacant z.layout (z.menus U y h) (z.study U y h) k
def free (q : Query) (k : Cell) := ∃ p, openCell (core c (ss p) p) U q k
def slot (q : Query) := eligible (free c ss U q) q
theorem slot_iff (q : Query) (k : Cell) :
    slot c ss U q = some k ↔ one q = some k ∧ free c ss U q k := by
  unfold slot eligible
  cases h : one q with
  | none => simp
  | some l =>
    by_cases e : l = k
    · subst l; simp [Option.filter]
    simp [Option.filter,e]
theorem valid (q : Query) (k : Cell) (h : slot c ss U q = some k) :
    one q = some k := ((slot_iff c ss U q k).mp h).1
def assignment (n : ℕ) := schedule c ss U (slot c ss U) (valid c ss U) n
theorem generated (i : Fin n) (k : Cell) (h : (assignment c ss U n).key d i = some k) :
    LocalKey k ∧ ∃ q, openCell (core c (ss (owner k)) (owner k)) U q k := by
  obtain ⟨q,_,_,_,_,e⟩ := picked c ss U d (slot c ss U) i k h
  obtain ⟨a,p,y,hy,use,v⟩ := (slot_iff c ss U q k).mp e
  rw [place_eq (ss p).m p q k use a]
  exact ⟨v.1,q,y,hy,use,v⟩
end Services
end Joint
end Outer
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

def patch (V : Table) (p : Place) (k : Cell) := if owner k = p then V k else U k
theorem patch_all (V : Table) : readAll (patch U V) = V := by
  funext k; simp only [readAll,patch,if_true]
def kept (V : Table) (n : ℕ) :=
  ∀ k, (∀ d i, (assignment c ss U n).key d i ≠ some k) → V k = U k
variable (V : Table) (keep : kept c ss U V n)
include keep
theorem unchanged (k : Cell) (hk : ¬LocalKey k) : V k = U k :=
  keep k (fun t i h => hk (generated c ss U t i k h).1)
theorem agreed (p : Place) (k : Cell) (hk : ¬LocalKey k) : patch U V p k = U k := by
  simp only [patch,unchanged c ss U V keep k hk,ite_self]
theorem patch_safe (p : Place) (y : (core c (ss p) p).Outcome)
    (h : (core c (ss p) p).actual U (ss p).fuel y) :
    let z := core c (ss p) p
    AgreesOff z.layout U (patch U V p) (z.menus U y h) (z.study U y h) := by
  intro z k hk
  unfold patch
  split
  · rename_i e
    apply keep
    intro t i hkey
    obtain ⟨_,q,g⟩ := generated c ss U t i k hkey
    rw [e] at g
    obtain ⟨y',h',_,v⟩ := g
    have he := Option.some.inj (h.1.symm.trans h'.1)
    subst y'
    exact hk v
  rfl

theorem patch_idle (p : Place) (h : ¬∃ y, (core c (ss p) p).actual U (ss p).fuel y) :
    patch U V p = U := by
  funext k
  unfold patch
  split
  · rename_i e
    apply keep
    intro t i hkey
    obtain ⟨_,q,g⟩ := generated c ss U t i k hkey
    rw [e] at g
    obtain ⟨y,hy,_⟩ := g
    exact h ⟨y,hy⟩
  rfl
theorem patch_actual (p : Place) (y : (core c (ss p) p).Outcome) :
    (core c (ss p) p).actual V (ss p).fuel y ↔
    (core c (ss p) p).actual (patch U V p) (ss p).fuel y := by
  have e := actual_iff U (patch U V) (agreed c ss U V keep) (ss p).m p
    (ss p).key (ss p).policy (ss p).fuel y
  rw [patch_all] at e
  exact e
theorem patch_mask : actualMask c ss V = actualMask c ss U := by
  have e := mask_eq U (patch U V) (agreed c ss U V keep) c ss
  rw [patch_all] at e
  rw [e]
  funext p
  apply propext
  by_cases hy : ∃ y, (core c (ss p) p).actual U (ss p).fuel y
  · obtain ⟨y,h⟩ := hy
    have e := @Config.conserve
    simp only [Config.good,successes,mem_filter,mem_univ,true_and] at e
    simp only [vector,actualMask,bits,Config.good,successes,mem_filter,mem_univ,true_and]
    exact iff_of_true (e (core c (ss p) p) U y h (patch U V p) (patch_safe c ss U V keep p y h) n).1 ⟨y,h⟩
  unfold vector
  rw [patch_idle c ss U V keep p hy]
  rfl
end Services
end Joint
end Outer
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} {A B : Type} {m : Width} {p : Place}
    (a c : Owner m → Accepted) (u : Setup (Owner m) A) (v : Setup (Owner m) B)
    (T U : Table) (s : Service sz (Owner m × Coord)) (d : Tape n)
theorem portion_safe (matchA : MatchSlots a c)
    (sel : let w := physicalLayout m p; original (w.build c v) = original (w.build a u))
    (safe : AgreesOff (physicalLayout m p) T U a u) :
    portion m p a u T s d = portion m p c v U s d := by
  let w := physicalLayout m p
  dsimp only at sel
  have ret : Retained w c v U (physicalDraw w a u T) := by
    intro o ho mid
    have seen := (examined_same a c matchA o).mpr ho
    have eq : (w.build c v).cell (original (w.build c v)) (w.read o) =
        (w.build a u).cell (original (w.build a u)) (w.read o) := by
      rw [sel]
      exact Fin.ext (mid_keys w a c u v matchA _ o seen mid).symm
    rw [eq,safe _ (fun h => h.2 _ (.inl ⟨o,seen,rfl⟩) rfl)]
    rfl
  have view (es : History sz) (o : Option Message) :
      localView m p a u s es o = localView m p c v s es o := by
    unfold localView
    rw [sel]
  unfold portion
  congr 1
  · funext es q
    dsimp only
    split
    · split
      · rw [view,resolve_same w a c u v matchA]
        exact congrArg some (same_resolver w c v U (physicalDraw w a u T) ret _
          (public_forward s.grant es) _ _)
      rfl
    rfl
  funext es msg
  rw [view]
end Services
end Joint
end Outer
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (T U : Table) (z : Config) (y : z.Outcome) (h : z.actual T z.fuel y)
    (g : z.actual U z.fuel y)
theorem eligible_iff (ok : Cell → Prop) (q : Query) (k : Cell) :
    eligible ok q = some k ↔ one q = some k ∧ ok k := by
  unfold eligible
  cases h : one q with
  | none => simp
  | some l =>
    by_cases e : l = k
    · subst l; simp [Option.filter]
    simp [Option.filter,e]
theorem open_iff (q : Query) (k : Cell) (e : one q = some k) :
    openCell z T q k ↔ selectedRegion z.layout q ∧
      eligible (vacant z.layout (z.menus T y h) (z.study T y h)) q = some k := by
  rw [eligible_iff]
  constructor
  · rintro ⟨w,hw,u,v⟩
    have he := Option.some.inj (h.1.symm.trans hw.1)
    subst w
    exact ⟨u,e,v⟩
  exact fun a => ⟨y,h,a.1,a.2.2⟩
theorem slot_kept
    (m : MatchSlots (z.menus T y h) (z.menus U y g))
    (sel : original (z.layout.build (z.menus U y g) (z.study U y g)) =
      original (z.layout.build (z.menus T y h) (z.study T y h))) :
    ∀ q k, one q = some k → (openCell z T q k ↔ openCell z U q k) := by
  intro q k e
  rw [open_iff T z y h q k e,open_iff U z y g q k e]
  exact and_congr_right (fun hr => by rw [test_same z.layout _ _ _ _ m sel q hr])

theorem kept_data (safe : AgreesOff z.layout T U (z.menus T y h) (z.study T y h))
    (d : Tape n) :
    ∃ g : z.actual U z.fuel y,
      localPart z d T y h = localPart z d U y g ∧
      ∀ q k, one q = some k → (openCell z T q k ↔ openCell z U q k) := by
  let w := z.layout
  let a := z.menus T y h
  let u := z.study T y h
  let x := original (w.build a u)
  have re := replay_data z.m z.pos z.key z.policy z.fuel z.again z.fs T y h x (admitted _) U
  have hu := @untouched
  simp only [mem_inter,surroundings_mem,historyPart,part,mem_filter,mem_univ,true_and] at re hu
  obtain ⟨g,known,m,sel⟩ := re (hu w (Bottom.base z.key T) T U (control z.m z.pos (evidence z.policy T))
    (Success.run z.m z.pos z.key z.policy T z.fuel y h) z.again z.fs safe)
  let c := z.menus U y g
  let v := z.study U y g
  have eq : (w.build a u).excluded = (w.build c v).excluded := QueueSite.fixed a (a':=c) m.loss
  have st : z.cfg U y g = z.cfg T y h := by
    unfold Config.cfg
    rw [known,eq]
  refine ⟨g,?_,slot_kept T U z y h g m sel⟩
  unfold localPart
  rw [st]
  exact portion_safe a c u v T U _ d m sel safe
end Services
end Joint
end Outer
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (V : Table) (keep : kept c ss U V n)
include keep
omit keep in
theorem same_original {X Y K : Type} (w : Layout K) (a : K → Accepted)
    (u : Setup K X) (v : Setup K Y) :
    original (w.build a u) = original (w.build a v) := rfl
theorem local_fixed (p : Place) :
    entry c (ss p) p U d = entry c (ss p) p (patch U V p) d ∧
    ∀ q k, one q = some k →
      (openCell (core c (ss p) p) U q k ↔ openCell (core c (ss p) p) (patch U V p) q k) := by
  by_cases e : ∃ y, (core c (ss p) p).actual U (ss p).fuel y
  · obtain ⟨y,h⟩ := e
    obtain ⟨g,l,r⟩ := kept_data U (patch U V p) (core c (ss p) p) y h (patch_safe c ss U V keep p y h) d
    exact ⟨(recorded c (ss p) p U d y h).trans ((congrArg some l).trans
      (recorded c (ss p) p (patch U V p) d y g).symm),r⟩
  rw [patch_idle c ss U V keep p e]
  exact ⟨rfl,fun _ _ _ => Iff.rfl⟩

theorem local_equiv (p : Place) :
    entry c (ss p) p U d = entry c (ss p) p V d ∧
    ∀ q k, one q = some k →
      (openCell (core c (ss p) p) U q k ↔ openCell (core c (ss p) p) V q k) := by
  obtain ⟨l,r⟩ := local_fixed c ss U d V keep p
  have eq : agreesAt p (patch U V p) V := by
    intro k h
    rw [patch,if_pos (owner_eq h)]
  have ext (k) (hk : ¬LocalKey k) : patch U V p k = V k :=
    (agreed c ss U V keep p k hk).trans (unchanged c ss U V keep k hk).symm
  have e := fun y => (patch_actual c ss U V keep p y).symm
  refine ⟨l.trans (entry_same c (ss p) d eq ext e),?_⟩
  intro q k h
  rw [r q k h]
  let z := core c (ss p) p
  by_cases a : ∃ y, z.actual V z.fuel y
  · obtain ⟨y,g⟩ := a
    have f := (e y).mpr g
    have me : z.menus (patch U V p) y f = z.menus V y g := menus_same eq ext f g
    refine slot_kept (patch U V p) V z y f g ?_ ?_ q k h
    · rw [me]
      exact reflexive _
    rw [me]
    exact same_original _ _ _ _
  exact iff_of_false (fun ⟨y,f,_⟩ => a ⟨y,(e y).mp f⟩) (fun ⟨y,g,_⟩ => a ⟨y,g⟩)
end Services
end Joint
end Outer
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (V : Table) (keep : kept c ss U V n)
theorem samePlan {C Y : Type} (l r : Exchange.Schedule C Y n)
    (same : ∀ t i, l.key t i = r.key t i) : l = r := by
  have eq := funext fun t => funext (same t)
  cases l; cases r
  simp only at eq
  cases eq
  rfl
theorem opt_ext {A : Type} (a b : Option A) (h : ∀ x, a = some x ↔ b = some x) : a = b := by
  cases a with
  | some y => exact ((h y).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some y => exact (h y).mpr rfl
include keep in
theorem assignment_same : assignment c ss U n = assignment c ss V n := by
  apply samePlan
  intro t i
  have eq : slot c ss U = slot c ss V := by
    funext q
    apply opt_ext
    intro k
    rw [slot_iff,slot_iff]
    exact and_congr_right fun hk => exists_congr fun p => (local_equiv c ss U t V keep p).2 q k hk
  have e : panel c ss U t = panel c ss V t :=
    funext fun p => (local_equiv c ss U t V keep p).1
  change (((response c ss U t).driver c.tree).peek i.val).bind (slot c ss U) =
    (((response c ss V t).driver c.tree).peek i.val).bind (slot c ss V)
  rw [response,response,eq,e]

theorem opened (R : Table) (k : Mask) (n : ℕ) :
    Exchange.OpenOn (accepted R c ss k) (fun T => assignment c ss T n) := by
  intro T h V keep
  refine ⟨?_,(assignment_same c ss T V keep).symm⟩
  simp only [accepted,sliceGood,mem_filter,surroundings_mem] at h ⊢
  exact ⟨fun l hl => (unchanged c ss T V keep l hl).trans (h.1 l hl),
    (patch_mask c ss T V keep).trans h.2⟩
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
