import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N71

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,71,30⟩
def factors := Factors.ofNum 4255 5077 4405

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33ee6f9f42500600d33ee6f9f4250060000000000000000000d53ee6f9f42500600d53ee6f9f4250060000000000000000000d73ee6f9f42500600d73ee6f9f42500600cf8ea0b8712e40800cf3ee6f9f42500600d18ea0b8712e40800d13ee6f9f42500600d38ea0b8712e40800d33ee6f9f42500600d58ea0b8712e40800d53ee6f9f42500600d78ea0b8712e40800d73ee6f9f42500600d98ea0b8712e40800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨42,65538,0xd5d7455bc4d0226000000000000000000000000000000000000d7334c464c8b25a000000000000000000000000000000000000d767fed24e26d6800d911fdfbed1623500d50a403a22eb2c300d96dbb13fab0d1300d5638b3ac034a2800d9e7bd535ac8df000d5d7c711a20645900db447ff359bec7400d734ef1de228f9b00dba867018b9b50000d7741ed37a4066b00dbc98fd3b15bc7f00d3206a751635e50000000000000000000000000000000000000d71f07d29aa9f40000000000000000000000000000000000000d77613d6e7b5daa000000000000000000000000000000000000d7b4fdc94d540b700d572855d9663ff400d54483e38b0fc0e00d5ee892ab70ed6200d5b13f9715b1ea000d7499dfd7baf0e200d71f5835f88a89300d7b6044db2f435700d7781afebf590ba00d91c90d2460c74d00d7c40534c14d7ae00d91f9c3e34f0bd900d33398b3432a9ee⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨128,65538,0xd79ed754887038c00d7562155856dd2f00d7c4180f9ac207600d7720371f66d8d500d7da5fae58025bc00d7797371072d7c000d7cfa68f43997ad00d7585627ee2650d00d7723894f9762a400d58a1eb15fa428800d3b3d2ccfdd2ae000cfe77c12070a12b⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨417,68744,0xd5ff60f759b604c00d703074c9629c6c00d70538b7c89acde00d53e40f543b08c700d5569972afc767100d56478a2bf1d30c00cfbcb8de32bcb9800d1bf25880be3d4500d31c931959ee55d00db8d17e13fa85db00d75bfc1b57c32e000db70e9786d661b300d73e9dd8adbd1bc00db3fbb6fbd749c300d706b7356f6783800d9eef9a04063b5700d56d4617957d3d500d927caae025d26400d341e86ccbc710000d3d404fca98f0f700c9f28ba3d3aa40e00d5fb9a5a0fa804400d70123fdf122c6900d70355692393cdb00d53b5ab0e957fd800d553b32e556ed8100d561925e64c4a1c00cfaecbb36ca8bad00d1b82ef2a8d9d4f00d31917cea86956200d9124ffea8341a600d759a26e587a08400d7ff2322353288b00d73c6f970ca29cc00d7bc23c4662a37900d704d3e6ca6083500d758fbf83e3c5c600d56a5fd33b24ae500d59c63cab24d62500d33e6d221a4210500d12d809fad660a000c9d1f52f4430d96⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨645,75729,0xd506efe35f496aa00d50a87c7185f0e80000000000000000000d31d5dcb448e2bc00d3323e6d39290e40000000000000000000cd4a4ce8511304a00cf3104cfed6b61f00db0b3b83bbee9f500d5c4ac7b033f9c700d9c06c5ac7db17900d5746eae50a7bd200d9599e4f40abbb100d50d01a6775703000d7d44d779a0e3c000d33ff025137cf3400d5d37f58f2e1f5b00cf9ffd9f84b25c600cf4d9c297c3412000c7304d11502310f0000000000000000000d5027c0516605d200d5060e5239c37db0000000000000000000d316f26790b6fed00d32bb5488266f0e0000000000000000000cd2ec62e73da31c00cf222eea8b32be100d773a40c8c471ef00d5be340daab9efa00d738f424130669300d56ed9e6b26c3e000d5e3bc00f0c4f5400d5088462f2e469c00d5490f625633c5100d339541ee142e3900d3493bff5b9711b00cf907fb5e9d2cf400cbc51d45cd2ae0500c5e28291a8d5467⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨498,80838,0xd1c4fd202807dae000000000000000000000000000000000000cfbeed86fb8588c000000000000000000000000000000000000cb1aaf73565ca8800d914c205bf4074400d3c9bb6024ecc1800d7b18e77163048900d35e0e3da1ba14800d7334250a43fe0800d1ca8f08fb758de00d576ca0f9f6f43a00cfdc6f2fbd5d17700d340914fb06eba500cbd7a0cbf92220800cb9f02087d2050d00c33dea72ae7800f000000000000000000000000000000000000d1b6c94734e6338000000000000000000000000000000000000cfaba3482338d3a000000000000000000000000000000000000c9ede023bc63d2e00d5829aa0ad3b8e100d3be8c45864aab700d53021d64616ccb00d354bf5657d128b00d3b07877935663a00d1bc4702601d48c00d30924b07056df300cfc8bbf97aaab5800cfc7ae66d3ac13700cbb0137b37dea4300c91cbbf45aa382800c1f0087fd6f1f88⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨402,85031,0xd350993c8f9d0a200d1768d5c843098900d1f65d5ed48d44a00d10d0dbd1b6e81c00d14daf8705b0cc900cf418a05b5b2b5e00cf762d940290f6d00cd2188ce191744d00cd17e08436cc7e000c78fb1c3c39651200c553304e240472000bdbff91450f403a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨274,88771,0xcb894905497b82300cb94a9ca16dfabc00cb9c22d007e2a9600c90b117ec34749f00c93402a33b6720000c94b56a64c920058cc15b023b334da9c00c384621fd203f6d00c5000e468afc29700d35a8c2baf3bdbf00cf142b8470639b100d1e89982a98b88b00cd784abb5f2656b00d12d3a90d872ab600cba13a247c3226400cf3037f1b5371a500c95a24463609fb400cb80c2e48b58bf800c525eac82f46dfa00c3862c96ef02da200bb56e3b7259013000cb8a4230c79c59e00cb95a2f5950083800cb9d1bfb860381200c90bff5be5e943000c934f0805e0919100c94c44836f33f978cc160fc4804b9d0b00c386607c88182ec00c5010d74e60645600d1b83c85dbe1cc400cf14c111279fdee00d1382d5fb9c3e2000cd7918e78de1fee00cf82d2dbf9265e100cba2334ffa52fdf00cd8a6851ce48a6400c95b122358abf4500c9fd06f1719376200c526e9f68a50fb900c1ffc8d48cca64500bb5a2894031f96f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨384,91452,0xc7f2712de03e23300c7ffe09be8d3fd70000000000000000000c5602f9376c198a00c590e8803d5f96e0000000000000000000bf31793dc1d592c00c1165903ad6725900cfd128ffb007a4100cb6e44328567e4800cf3e840308054a100c9e45a7d7482b9a00cd7decb46fd75ed00c9049c534ade02c00cb7eab20437983c00c5b1537da5b103e00c9045622d7c155000c180c1216cfde1200c11c97a90ea309f00b7e0d1588403d740000000000000000000c7f4773d049018c00c900f63710f2e8c0000000000000000000c561784cd453dd300c592444b6fe5f700000000000000000000bf2da14b5ac04c900c1167f4378a125800cf28142125b129500cb6fcd80e6a510a00cd97e4339f1645c00c9e657afc3e7f7300cbeb27727a8c00c00c905a432e2a554100c9efb779bc180b100c5b2bb62ae169ad00c754ffab248098a00c181177bd2c3a9f00bf783565d14c84500b7b454c0ff857f5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨473,92533,0xc5409ac0f85d431000000000000000000000000000000000000c1e8c9287a81103000000000000000000000000000000000000bd0cbe7b146a50100cd293b86a749ab400c7d1d8e634040e000cb9317e2774607300c73152a042ee32900c9e07be2e5b447100c54733119da92ed00c7e2b9f372fe90e00c30ed76552a43f100c54cd791939898300bdb7429b616d6d100bd70d5027f8135600b518c286817f3f3000000000000000000000000000000000000c5492fdc2af7212000000000000000000000000000000000000c1f7a7491e79e19000000000000000000000000000000000000bd186b93abe142d00cf4cd38f7f4215d00c7ddb41df29824200cdc35d36adde81d00c73906d61efafeb00cd0d02dc64c312c00c54fcd6686b202c00cb0e4444011dee900c31655aaacd375c00c774b3421a6d56200bdc4e9330e84a8300bf9d0004941606600b50fbaa41c633e0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨942,92905,0xcba2def7aca3c5300c532be780ba5ce500cb1ac66bf87abbb00c390c170f86701500c94ecd5686685ef00c1ab63ebe9f2f1000c74b2f030e6450100bf589b1720c061c00c3b4ede5578a87300b9f8ed5a6ac054700bbde843c940a48100b15feaa2d1c2129⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨600,98219,0xbf1962d0db7008700bf21dcf20ce1e5900bf276e397f57c7e00bb6be86063d3d4800bba07e66168e33400bbbe74e01a8e72f00b5110ccb7da663500b71213ebaa2cfe400b76343704594aab00c75e47845f1d7eb00c1e40636a6ff5eb00c5bef17b80119a900c12a2057a84efa300c3f2f103b7294b400bf2b3941f87bc0900c1cf879b2d2b88e00bbd17848e9ef2de00bf1e091b9d9d36300b794f31fe26697f00b74f5540832c1e200af0d3160e5627b9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨335,99313,0xbb6cf92e7629dea00bb76b6dc877898b0000000000000000000b7f55824caddbdc00b91acc84a603be30000000000000000000b1c22180d1e88e700b38c62998031b0100c3c9c8112488b7200bf364db9973145200c321679265dbd1900bd7b74657279f8900c14277eb4f3a72d00bb7d7e22021f3ec00bf310a8bef297d700b93026238c811d600bb951dbd72a34ce00b50dd357cf2b9f100b3cf581eb2e751100ab52596d6445aee⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨389,99480,0xb7e73949faeed47000000000000000000000000000000000000b566d75c1d768ff000000000000000000000000000000000000af88a880ac2eb1d00c12a6297c2aad9700bb90f85dcb605ca00bf794c48ccf1a9c00b9eb166464e66e300bda62f15578ee0100b7f0d7e9f9bb3fa00bb92584f2e9031900b58aa8bbf4fd90600b90bbfcc9b2e61400b13a30c81936ff800b127e94c4a38c6b00a78b7ab4930eae0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨462,99777,0xbd8a846da2ec58f00b9064764f5ed21500bbf0e730186cc9000b73fc4e234281c300bb13f0dbab5f21100b53ff599b11dd6c00b901cae97d33c8000b1e6a33b2bea6cd00b544f2cbe4ebf3b00ad4b266e45f37d300ad5ed6f5e1688e500a3a1992ef092fff⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨335,100944,0xb178f0df3ed88ca00b18443547533d0100b18bb2f44216f1500add798a43c7b1cd00af0e3475a29376f00af21cf378009e768ca74a926e81a98c400a950cbdbb8e9f7f00a9b74e62358ea7f00bb0559a2b70dd6e00b55604a00efc88900b9447c6ec6063fa00b39a1978a445c1900b76097c37e5181d00b190c3e16cb798d00b53e6183f549e6800af2e3ff0b15bb0100b17acb69979f12a00a9f60b070d16c7300a9a30daab10f9a400a139b0527e9c99a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨304,101887,0xade60f8c86aa12000adf318c2dc49c8f0000000000000000000ab42e764f13807f00ab6cc28575f89530000000000000000000a5188ec27250a5900a5ebf5a892d723b00b751599499283a400b1b43f8f3ba522400b59faed9f9f13d800b103ddf0a234ece00b3c2e32047854f100adfc2aec4d64e0100b19e42634a57b0f00ab8894c3329bfea00af09c8fce4992dc00a74f8dda1253cb900a72733459acf5b0009da1ed9b48dd643⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,102031,0xab42db10843f9c5000000000000000000000000000000000000a7cdbc5b5dd99ab000000000000000000000000000000000000a1f08ba732b653600b3b4ef881bc703b00af18481ad5dd70500b30d4619a9aa57c00ad4e7ec2b6f6e3100b1256873ebda82700ab49461bbda29f900af0ff5f7eeb397300a7fc36a061b871900ab5fa3842f22f5a00a389f9fd2c68f1100a382b83c3c6f6200099f163b693cf5cd⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨431,102264,0xb11f3917a6cffa700ab6cf3213da3acf00af60f4f95c9522900a9b208ded49450200ad7e534402574d800a7a7731c0a79ad600ab5c635f6520d8e00a53a30eb226fe6c00a7ad434d1ac1ec1009fa6fc55bed1a1a009fd20e90315ec0000970e202786a6a67⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,103318,0xa3f4f8242957a2c00a501fa0ccbb082c00a506e5b955c0a0f00a13460e558d6ef300a160ce9c43c8f3700a17a1f32a165cf98c99b69bf967c1cd4009bb5d232a6e9fbf009d1c6130b4c848100ad7b8d5c1aa042100a7db4d1a8ea71c000abcc8bc370f3bda00a716810607077f100a9e950974be798000a50a3fee710169300a7b0ba31bff24e600a18a2f8bcf734cf00a3fb49c12df3e3f009d4472817193912009d1f148b83f186c00939fba6f404d83e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨280,104097,0xa145940cfc3679e00a14e3a9a4e6be8e00000000000000000009dab49104e94229009de1a53c775be980000000000000000000977936b1bb1c9db009944e345cac5aff00a9ea667a2d65aeb00a52fde81115846000a927df4c5cc74ad00a3629cc1c4e1f6400a73a9eea4ced5a900a1543f7bbb73cb200a51bfa5694f1f88009f02e262a782b2f00a167db6468c43c30099b8058ac80c9b1009999582e6c16b6b009119328e0d0011d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,104078,0x9db4bf65c707b4f0000000000000000000000000000000000009b34f1d8930df3b000000000000000000000000000000000000955122da052ddaa00a73f15329feb00400a188c8c5c8d582c00a581c6f419e3b30009fcbfb6933d11fb00a39ce3ce82a3abe009dbd50403eea95b00a178c038c218d72009b5353c8959f8a2009de21a2bed5c4a900970739f6bc27b6a009710191ea69624e008d544ebc02f372b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104184,0xa3a669acdc44ef9009f01c808cf4c9a600a1fdd56c8fa3d5f009d2d4056497babd00a10fa3083db3b81009b218bf1aceb29d009de847b168ea76e0097a9836aeaca90a009b2aaf1fa105dd2009321426f0cc536200934c16d06cad29b00895ce734fba9ed3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104824,0x975df35aa52ddb1009767c277d1f603c00976e4e425f3bf0a0093b4b8f23cc9e100093eec1e9660cd4c009507c86e3f99a4f008d350a5a0410b9a008f412e0e335bad6008f94ade7ae08ea400a115483ca09aad4009b519aeb29f4c44009f4bdccb3b93fe50099866c65eab7468009d5cd3390d7fcca009772a4054c6156a009b3242841de0eaf0095121798ad4dc20009768bdd342a0746008fc9a370773ec0c008f860c2fcb5ea4000870b6febf6bf5cd⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105029,0x93b6bb2cf539ce60093c25af3e091e130000000000000000000911d0b0377ee7a0009141783cb9f516e00000000000000000008992271fffd4e47008b98b42d92035b0009d5726515f7d3e90097a0c4c0029b79d009b99ccab4125f890095e17c94e6bb5650099afd96577960d20093ca5095f1fcadb0097824f9d9a2c9760091594a6d38cc4930093e2c0324c33dea008d19f453cf4fa7d008b73b6cd6a68b9f007f3bd04857349e6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104871,0x910b23bf9a4efd90000000000000000000000000000000000008d66d0ae31e93c300000000000000000000000000000000000085c76aa4a808101009998981b3e8d3740093eff9495bfa9db0097e8b62d3535f9600931f1720153af83009701ccde777ae5a009110b997a4cae7a0093cb98b95c78ede008d8f0b865ec0d6e0091141366daee12b0087f96c34dbc57bf0083d34c07c5960ac0077e777f777c49a4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105372,0x95e2c49a053c2c8009124668ac5f877200951e2c695acefff008f4e929b5182c35009327bab2c34079a008d33dcf9c11bd34008ff517320a6353100899575444a4ae8e008d040736017d95800830cf63f4b7692e007bd72dc0ce39cbc00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107512,0x891c55b7c72113a00892a91adf48191e008932a0e704330900083ed2c0ad94e68f00853ba897f7682da00855daa0e3976d3200794c572ec00afea007d96670f56bfd2a007f162d5987368ee009311abe06ee6554008d48be821d31c3200913bad8744da8a2008b6b9ba5879a11f008f35cb308a963880089381ebd9a27944008bdc81787497fe900857325bf3da30550087856c541d0ca04007f42809ce59ee960000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110357,0x8515fccf97351e6008522cfbff6b179d00000000000000000007fd902679d42fdb00812f8265f8c90a4000000000000000000073f4aa7ea27844f0079a311d40a9ddb7008f1ee224b41563a008954d4db9c0b759008d418ef7a32d5be00876d20ebaee93f7008b308f23bf17d8b00852b52e03c777920087c8bc1a7fa9221008158d13a1b9e6bc008393ce85629b4a7007b4c8decb9ee1ac0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112320,0x811065ccecf44ea0000000000000000000000000000000000007bfa69df23feee9000000000000000000000000000000000000710222b477d1643008b1bf0e8b48171c00854eccd6c5dbe06008938b3485506e570083601cc9f960cd5008722c85181d860f00811a6fde6ecd8560083af8eac3f3f3f9007d3a3ca09a0f1bb007f87858e734cb6b0075f4fcf679fe8730000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113638,0x870f73af522fdde00813e77742fcb1c3008527105a0de94eb007f4a01eac13c44d00830d0644efb0ef7007d0124f28603e02007f804d505f201b50077fd04c237f4ba8007b399511a81fa66006d34985b4f6ce910000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1759040268769240249631808100055464219710925905307780065058781790

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N71
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
