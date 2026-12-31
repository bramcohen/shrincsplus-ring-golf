import CacheSlices2752
import CacheSliceWeights2752
import ImageStreamCodec2752

namespace Alias29.FastRows.Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 1300000

private def indices (ds : List Nat) : List Nat := Id.run do
  let mut i := 0
  let mut ks := []
  for d in ds do
    i := i + d
    ks := i :: ks
  return ks.reverse

private def groups : List (Nat × Nat × Nat × Nat) := [(22,0x4010490bd12f1a0,0x0,0x0),(30,0x4010490bd12f1a0,0x50414c1c0230,0x6102505881d0240),(32,0x4010490bd12f1a0,0x50414c1c028e230,0x6102882505881d028c240),(35,0x4010490bd12f1a0,0x0,0x6102505881d0240),(37,0x4010490bd12f1a0,0x0,0x6102882505881d028c240),(40,0x4010490bd12f1a0,0x0,0x610250),(42,0x4010490bd12f1a0,0x0,0x610288250),(50,0x4010490bd12f1a0,0x50414c1c02304820ca13e1b0220,0x6102505881d0240),(52,0x4010490bd12f1a0,0x50414c1c028e2304820ca13e1b028f220,0x6102882505881d028c240),(200,0x4010490bd12f1a0,0x50414c1c02304820ca13e1b0220,0x6102505881d0240),(202,0x4010490bd12f1a0,0x50414c1c028e2304820ca13e1b028f220,0x6102882505881d028c240),(306,0x1a0,0x50414c1c028e230,0x6102882505881d028c240),(307,0x12f1a0,0x28e230,0x6102882505881d028c240),(308,0xbd12f1a0,0x1c028e230,0x61028825028c240),(311,0x1a0,0x0,0x6102882505881d028c240),(312,0x12f1a0,0x0,0x6102882505881d028c240),(313,0xbd12f1a0,0x0,0x61028825028c240),(316,0x1a0,0x0,0x610288250),(317,0x12f1a0,0x0,0x610288250),(318,0xbd12f1a0,0x0,0x610288250),(326,0x1a0,0x50414c1c028e23028f220,0x6102882505881d028c240),(327,0x12f1a0,0x28e2301b028f220,0x6102882505881d028c240),(328,0xbd12f1a0,0x1c028e23013e1b028f220,0x61028825028c240),(329,0x4010490bd12f1a0,0x50414c1c028e2304820ca13e1b028f220,0x6102882505881d028c240),(476,0x1a0,0x50414c1c028e23028f220,0x6102882505881d028c240),(477,0x12f1a0,0x28e2301b028f220,0x6102882505881d028c240),(478,0xbd12f1a0,0x1c028e23013e1b028f220,0x61028825028c240),(479,0x4010490bd12f1a0,0x50414c1c028e2304820ca13e1b028f220,0x6102882505881d028c240)]

private def gridValues (ks : List Nat) : List Nat :=
  groups.flatMap fun (p, forms) =>
    let args := (ks.filter fun i => i/343 == p).map fun i =>
      let q := key i
      (q.k, q.a, q.c)
    CacheSliceWeights2752.batch p forms args

private def proposals : List Row :=
  let ks := indices (Alias29.Streams.decode "0;?S{fdByp#0dcb0RaMm00jyI0RaI70RaU81`mn=4geN~00{scfdB;rBnIOF0gwPR01k@)LjV<q06zd6f&e@OBLM~~5rF_M3jr+w0Rb)n0WSeC>4N}C04$3D7NY<r=>WI^SjFc6Yyo77t^tq$jo<(>06UBUy8x4#01p5`ssJtk^pOIC{{Zs<VvzyD0sX|K0IdH2tN" (Alias29.Streams.decode "0RjPm009940jK~0i2yRa05|{wumB|30J8l6YT5t+;Q;^u0{Z~){{aR6009" (List.replicate 978 1)))
  ks.zip (gridValues ks)

def rows : List Row := (eval% proposals)
theorem rows_count : rows.length = 978 := by rfl
#print axioms rows_count
end Alias29.FastRows.Slices
