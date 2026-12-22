import Uniform2754ChainLateProofSatNoPool

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

/-- A page layout without prices. The displacement table only proposes
an address. Store.read compares the stored key before using the address. -/
structure Atlas where
  groups : ℕ
  offsets : ℕ
  keys : ℕ
  mulA : ℕ
  mulB : ℕ
  buckets : ℕ
  size : ℕ
  delta : ℕ
  positions : ℕ
  poolSize : ℕ

def Atlas.offset (a : Atlas) (g : ℕ) := _root_.Uniform2754.DirectKernel.slice 16 g a.offsets

def Atlas.position (a : Atlas) (x : ℕ) :=
  let shift := _root_.Uniform2754.DirectKernel.slice 16 (x*a.mulA%4294967291%a.buckets) a.delta
  _root_.Uniform2754.DirectKernel.slice 24 ((x*a.mulB%4294967291+shift)%a.size) a.positions

def Atlas.store (a : Atlas) : Store where
  groups := a.groups
  count g := a.offset (g+1) - a.offset g
  key g j := decodeKey (_root_.Uniform2754.DirectKernel.slice 32 (a.offset g+j) a.keys)
  amount g j := a.offset g+j+1
  locate r :=
    let id := a.position r.code
    (id >>> 8,id%256)
  pool i k := if k < a.poolSize then a.offset a.groups + (if i then 32 else 0) + k + 1 else 0

/-- A word for each seed, followed separately by row batches and column selectors. -/
structure Routing where
  n : ℕ
  bits : ℕ
  size : ℕ
  seeds : ℕ
  starts : ℕ
  sites : ℕ
  holes : ℕ
  columns : ℕ
  picks : ℕ
  batches : ℕ

namespace Routing

def total (r : Routing) (g : ℕ) := _root_.Uniform2754.DirectKernel.slice 5 3 (_root_.Uniform2754.DirectKernel.slice 32 g r.seeds)
def start (r : Routing) (g : ℕ) := _root_.Uniform2754.DirectKernel.slice 24 g r.starts
def site (r : Routing) (g q : ℕ) := _root_.Uniform2754.DirectKernel.slice 16 (r.start g+q) r.sites

def word (r : Routing) (data g : ℕ) :=
  let j := r.total g
  _root_.Uniform2754.DirectKernel.slice (r.bits*(4*(j+1))) 0 (data >>> (r.bits*r.start g))

def bank (r : Routing) : Bank where
  bits := r.bits
  size := r.size
  total := r.total
  seeds g :=
    let k := decodeKey (_root_.Uniform2754.DirectKernel.slice 32 g r.seeds)
    ⟨k.age,k.w.y,k.w.z,k.w.ty,k.w.tz⟩
  words _ := 0
  holes g := _root_.Uniform2754.DirectKernel.slice 128 g r.holes

def column (r : Routing) (i : Bool) (k d : ℕ) :=
  _root_.Uniform2754.DirectKernel.slice 24 ((if i then 11*(r.n+1) else 0)+11*k+d) r.columns

def address (r : Routing) (i : Bool) (k d g : ℕ) := _root_.Uniform2754.DirectKernel.slice 16 (r.column i k d+g) r.picks

def table (r : Routing) (R : ChannelRows) (i : Bool) (k : ℕ) : Table where
  bits := r.bits
  count d := r.column i k (d+1) - r.column i k d
  seeds d g := r.bank.seeds (r.address i k d g)
  rates := R i k

def batch (r : Routing) (g : ℕ) := _root_.Uniform2754.DirectKernel.slice 704 g r.batches

def jobs (r : Routing) (R : ChannelRows) (bits : ℕ) : Jobs where
  bank := r.bank
  tables := r.table R
  address := r.address
  plans g :=
    let x := r.batch g
    ⟨bits,_root_.Uniform2754.DirectKernel.slice 4 8 x,x >>> 156,fun d => _root_.Uniform2754.DirectKernel.slice 10 d (x >>> 46)⟩
  common g :=
    let x := r.batch g
    ⟨decodeKey x,_root_.Uniform2754.DirectKernel.slice 5 0 (x >>> 36),_root_.Uniform2754.DirectKernel.slice 5 0 (x >>> 41)⟩

theorem correct {r : Routing} {a : Atlas} {data rows : ℕ}
    (idx : r.bank.Sites (a.store.page r.n) r.site)
    (ok : ∀ g < r.size, r.word rows g = r.bank.fill r.site data g)
    (R T : ChannelRows) (q bits : ℕ) :
    ((r.jobs R q).tune T (r.word rows) bits).bank.Correct
      ((a.store.reprice data).page r.n) :=
  Bank.transfer idx data ok

#print axioms correct
end Routing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
