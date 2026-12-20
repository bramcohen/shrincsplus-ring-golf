import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,62,29⟩
def factors := Factors.ofNum 4275 5201 4442

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d346b0ea93fffca000000000000000000000000000000000000d546b0ea93fffca000000000000000000000000000000000000d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨53,65538,0xd5774c458be7a3600d5496aa65647bc500d5f4e3927e4fdda00d5b7c411d314d3200d74dc7370a88a1300d723961bc14b8e000d7bb3b3df55bea900d77d511de4b9a3c00d91f41486da55de00d7c8a6c14b8f2bc00d91e7e6391a451900d306e5645b22c33⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨44,65538,0xd77a6d7fb979d3000d77d01db57680a400d77eb38f9baf3be00d73f4d89e23173400d74cc874917e1bb00d75476bd9965e1000d30b6b00671181f00d507ef222eb67e100d54e9d2bdd0ca5700db7de6da9b0679e00d75efaed05382e100db9e9452d3f326900d77a7c92c1881ae00dbb011b38dfec9600d77fdb0a6c3282500dba040b7dd607b300d7595679894492d00db4166db1028bda00d579dedf81d421300d71739ee68cfa0000cdb37dfe7a27a5500d77625a97c8504800d778ba051a733bb00d77a6bb95eba6d500d73b2d8d8a6556600d748a87839b1fec00d75056c14199c4300d1fd11d9bcc0ee100d5017e186a5df8a00d5482c2218b420000d90bb958501977800d75b4192e8ac03f00d9230860b7cdb7d00d776685252fda4600d92fcc95a7cc80700d77b93342f3db3c00d9256dc97c9b1dd00d755367d317876000d7c4b6aae0160db00d5736dd5bd7b9bd00d3744f9c3ded44e00cd9921db5686631⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨50,69161,0xd70360aa523773800d705cfb762c54780000000000000000000d5491cac2d6144e00d55a684fe8798740000000000000000000d1015289ff11b3500d1a4e36ffc9db4500db95f23206a746d00d76363f8f564ba500db76e1accc493cb00d74327a1d66ffcd00db4207b31a1f01200d7077af62f694b900d9eb198dbea019700d565a12b468d7f800d919906f8a7b6d700d31331c3a55f76600d334f86e8a12d8400cb2847cd6a9703a0000000000000000000d5f81c97fd926b400d5fcee0673fd6620000000000000000000d53bcc9af25068600d54cedea573215c0000000000000000000cfaec325e3c4a2d00d178f68a666a30d00d91f62f0a4da80000d75b548f766263a00d90a3284fce670900d73b551aa9d002200d7caaaeec077e2900d7001df114ea5fd00d75f3119aa1e6cd00d5580be95b7be7500d593672f9f8edb900d1f93fc5ef7d51000cfaf8b67f73817c00c9839c086eb3599⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨48,76671,0xd50562699652db3000000000000000000000000000000000000d3217999e908b3e000000000000000000000000000000000000cdf90592ce28e7f00db0edeffced0a3900d5c9bb5ca6b884a00d9c1eed0d7bc39e00d57433482bcc04b00d955ac7dcb0130900d507e93b013b98600d7c4d0c321ea82b00d3300e1daf1bda700d5b58d934b2767000cf7109dd476e00b00cfafcdcee37221f00c76808101d3ead6000000000000000000000000000000000000d3ea8564faa52f7000000000000000000000000000000000000d306d601444e88c000000000000000000000000000000000000cd798dfe7b4e08800d78225bd4a6369b00d5b62247d37524500d741f9aea4c53d700d561ff640c2648900d5ea93cb88ab62100d3ef72fbc45757d00d546a4c90f525a100d31504a27a2813600d33c9951e23cd9300cf2c3b86182353900cd30db5c8eda2b300c5b6fb7a22ee4a9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨173,82240,0xd58240a66f2d79800d39c19bd43e99a300d52cf205336ff7600d33383448ba6d5900d3a7008596fba5900d182cdf808268c500d3004cd113aceb700cf76c2441c40f3400cfb66256d07afa900cb355ce4170a27c00c96f101fe213a5e00c1be55f7df8365b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨360,86568,0xcdf6f98e9a22afe00cf0254c6eed15ab00cf06d3708b4ebd800cb6f727fa073b8f00cba470c3fc363ce00cbc2a2a3b21e96700c3ccfc5c328894600c7234c179b0022900c783100cf513d1600d596717fb9f441700d14725ac8376a6c00d5267970d794a1000cfcb5621fcd9db900d378593fd318d1300cf09e360d8f3faf00d18f3a18fbb89c700cbd5cbbd7e9ed4b00cf139634caef7f200c7bdac056d0faea00c7358b206d0a10000bdef4c99663d6be00cdf8335d96b7ce400cf02f1ae6d1be9e00cf07705809994cc00cb70b15fab97cf200cba5afa4075a53200cbc3e183bd42acb00c3d5d4da340a52500c724d571c6775bd00c7849967208b0ac00d5053175d9d64cf00d147d46644ba6ce00d37c904c8c9170b00cfcc4f0ef375b7900d1e88d828b63b6d00cf0a8048573e8a300d1054aa5075d51e00cbd70a9d89c2eaf00cd6e5716736ea7800c7bf355f9886e7e00c584c5193f1f94e00bdf578f8942ce9d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨415,89570,0xcb4cafc16f068c000cb551cec96a00740000000000000000000c7f0bf18965cd4600c918c716032139a0000000000000000000c189a7d9e4e3d6500c38dc5c56c4dc0100d320e20c4d7034a00cdcac2d50cc526100d194b47a2ff497800cd370b631480f6800cff3f56ffd97e1a00cb5af7ee16aea3400cf044df0db97e0c00c92e4fbaa7c686b00cb754238e105d9200c5185e080c0e8c300c378194930a114600bb3a1eb4ec4d9fd0000000000000000000cb4e21e6acbf1e800cb5692b2b3257920000000000000000000c7f2fdf8a18c9f300c919f34e462beb80000000000000000000c18c50e41fc400e00c38f264d5fddea800d1742ecd5d62b1000cdccb22ee028f5d00d10629d0a6d966000cd385a9992b8d5200cf451d29850de6000cb5c702d087bab800cd54c347275f01c00c92f840f5d0a93000c9ed06077a4bd4400c519335f46d589600c1f1910940ea1b600bb1da95b67e6e0b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,91002,0xc7b620ea65f1cdc000000000000000000000000000000000000c55729b2de03bfd000000000000000000000000000000000000bf558d7de5c95da00cf81d38e51742c900cb30641dca9baf600cf0a3fa2322ae8200c996af380de580700cd443992479476000c7beb7a49a9727300cb4d65df7e0034000c57b102c4ed49fb00c7d46123887812700c12eb059c83817600bfd2157d743e82c00b752e6b08ae665a000000000000000000000000000000000000c7b87ecca60c220000000000000000000000000000000000000c5588f37f5f45f8000000000000000000000000000000000000bf524299546a08200cdf1a332e09b84400cb32397b305a41400cd594fb1dc2619f00c9990b4e1d968d700cba601b6529c92000c7c11cccba9a69300c9b49a185b8335700c57c8d7e29fccb900c73531d7e7770b100c12d31c6968ec0800bf2b0a95dfdbe3e00b730f24254435ad⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨525,91941,0xcf1b5afc76a63b700c791fe21a7378fb00cd829d9daf1903100c708f8a412bb4f200cbcea036594c75500c51c5b41f56ec0300c9cc9cc946999ef00c1c5d4750f15df100c72be093f174aa300bd208dfe9c52ff900bf1f511714e52b000b33d3cd86783c3d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,93213,0xc13c0a8114931bc00c1461a71010a15400c14cb63e48cd8b400bd95219bd8bf76e00bdd54e3f57b3de100bdf9df0fc56884e00b7155dcef06379c00b91ffe5356ddba600b979514e31d1c1800c94105c073ecbcd00c3f59a88fe2a13800c7aea4273cd580e00c34433d95cee4cd00c5f5aa29cdbd91900c15136db4936ec200c3decc7bdac704800bf08898c9f7b6a300c1207264aba2b0200b9affc1663dd86f00b922647c1f6626800b10180ff72a239f00c13c0a8114931bc00c1461a71010a15400c14cb63e48cd8b400bd95219bd8bf76e00bdd54e3f57b3de100bdf9df0fc56884e00b7155dcef06379c00b91ffe5356ddba600b979514e31d1c1800c94105c073ecbcd00c3f59a88fe2a13800c7aea4273cd580e00c34433d95cee4cd00c5f5aa29cdbd91900c15136db4936ec200c3decc7bdac704800bf08898c9f7b6a300c1207264aba2b0200b9affc1663dd86f00b922647c1f6626800b10180ff72a239f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94101,0xbd7d950e5fb671f00bd88bab44afdd9d0000000000000000000bb0362c5fb4396b00bb2907b9ff309360000000000000000000b3b00c031b1a39e00b58f0ea4040ec8500c582d24be9ed43600c12d006e296f80a00c501412bbf8a1b900bf820e58d99add300c32a80fccc6aa8d00bd907e040a4c20a00c121b1ac5c1c57900bb421808dc7555900bd7e2c7b450702d00b715107f352714f00b5833d7d060933200ad33d13e2f9a8f30000000000000000000bd7d950e5fb671f00bd88bab44afdd9d0000000000000000000bb0362c5fb4396b00bb2907b9ff309360000000000000000000b3b00c031b1a39e00b58f0ea4040ec8500c582d24be9ed43600c12d006e296f80a00c501412bbf8a1b900bf820e58d99add300c32a80fccc6aa8d00bd907e040a4c20a00c121b1ac5c1c57900bb421808dc7555900bd7e2c7b450702d00b715107f352714f00b5833d7d060933200ad33d13e2f9a8f3⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨478,94097,0xb9da9057d323d38000000000000000000000000000000000000b75f316678f43c1000000000000000000000000000000000000b1694f2abf025e200c1cea06bf010b2c00bd67fcf144b13f100c1344014d15e29b00bbcf445fd577b7c00bf680ec75bb93c500b9e500f3677b59000bd62260fd03633d00b7876a5d6fcecff00b9dbc1df7604bee00b33045ab4ce92f100b1d129d942eefd000a953fc64972eecd000000000000000000000000000000000000b9da9057d323d38000000000000000000000000000000000000b75f316678f43c1000000000000000000000000000000000000b1694f2abf025e200c1cea06bf010b2c00bd67fcf144b13f100c1344014d15e29b00bbcf445fd577b7c00bf680ec75bb93c500b9e500f3677b59000bd62260fd03633d00b7876a5d6fcecff00b9dbc1df7604bee00b33045ab4ce92f100b1d129d942eefd000a953fc64972eecd⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨579,93935,0xbf165aab38bdaca00b9b181ec5eb25c500bd735faa459e56b00b9172ae17af74d600bbb121a9203b31600b722e043790f1ce00b9a4847645c1ecb00b3c341c8fc85b1100b70d07c1ee3d9eb00af25c08c3c2974d00af00b9e53714f5500a5488e951db13be⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨331,99718,0xb36fc0f215bc63e00b37b74b76e8675e00b3832440cf39c5400afbc720e95669f800b100fa41bb948cf00b114c7c6ac063ac7aa917693fdc0e92b00ab281f4fc7471fd00ab87077cbd2e1fc00bbe9135cfa8d75b00b74e59e0248d9f000bb32795da4127d100b593b46dd47656a00b94d7ea094ff0fb00b38860b9025390500b72a0cf8244f82b00b12158b6129c21a00b35441ed374fb5c00abc11cf2ee92b6700ab4a01a90bc815b00a1debffc0fc406e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨310,100833,0xafc10ea2c836f1200afce0695750010d0000000000000000000ad1fc1044eb6c8900ad48c0f519d958e0000000000000000000a5c82136dbd9b0100a79d03d4f3fc21000b92bd2a6d49e12c00b394d018d31b0ce00b774554096a3ee500b1e4f0a4e21646d00b593f608c034b9e00afd70e9d06eaf1b00b36f76ed500003c00ad640b6030c8fc400afc83e3617a9fb600a91ff57fb43a42c00a7bb80e07862257009f331d8efc2f2f1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨373,101039,0xad1b1c2e7fac4c8000000000000000000000000000000000000a989147dec3e9cc000000000000000000000000000000000000a38119dda34ede400b5700a177d3254700afeccc2c24f361100b3c8fb3a1dade9b00af2798fa4d1865000b1f2206c28d168b00ad21392c998730300afc9da0c8df0bd200a9b5279ea1ee50800ad1fee74c01124e00a53e6254039b4db00a50f0e8111c0905009b58a46f6a36611⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨449,101264,0xb1ca978aebdc83000ad3000d15e2e85000b11be7b7123365f00ab6b8ad6da90f8a00af33c1369f5693100a960a13efe7383d00ad1609011f96a8400a5fe856efa2656500a94c231bfc4ddaa00a13c4885f81ae3800a133f0b58962aac00975985b2681333b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,102326,0xa589656137e1e4b00a595dfcb483c74b00a59e11cb451be8500a1d3f893882e73900a30e14b851634ad00a322a5cabfefb127a9b2aa73b19c8ffa009d3698a53fd46ee009d9881067697ed800af1f5d7c62f30ed00a9774b4378f244900ad5f3180bb5784600a7b9fc43211768300ab75079866bcb5900a5a3a725b80a76600a9463d63b5d7a7900a32fb2d160e8cc100a56f63a74d93856009dd46ca25e33f84009d6cf2f00902e28009500b0175cdaa37⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨283,103130,0xa1e42b02130366e00a1f20689d123b1300000000000000000009f32a93dc47bb61009f5d7f89e01e664000000000000000000097ee7ed90d5301f0099b77af4557031200ab5fbaaf893101a00a5c6825f3feb9a200a9ab548d01ff87c00a50a6ef5ea2d31600a7c630625e3508500a1fbacf1e943d5e00a595c9ebc354fe3009f7a01019da20e300a1f1dec4f70fccb009b303fad877d5e90099f0819eac9d48900914d3083d6b917c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨345,103126,0x9f3431ee87bfacd0000000000000000000000000000000000009ba76ca3e184b0600000000000000000000000000000000000095a52c631929fef00a7b157aa81e3a4100a31614d08d372e400a707c1395928f0600a14733c629f750a00a51a48895b6859a009f3ac2eeb2a557300a1febb464e995dd009bd5c7b2b32acfe009f3dd982dcb249f009756562e8406465009733624da3f07ca008d7b6a9a5292dcf⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103211,0xa50fba732933ef5009f59bc92f4a4c6700a34a4c6bd2e01ed009d961783ec1410f00a16013bcd2b6e1f009b83ec57f8db9f1009f3999c6717d88700991608db0f6cf34009b73c6487fb0ad500935c0b937d0d2250093610e69e1e9839008966417d1f06f50⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103853,0x97ba06b2b2b2c460097c72afd5e7bae80097cff0261b9d90b00950ac385694646f009530af353cea2ff0095461f29f772a17008d4e35f6d7ac324008f6fa29268a3ccd008fd41a993cc99b100a151f3052bd1151009bacec588b1b740009f973b51234eef90099f24d4bca60c06009dabcd4ea952f4b0097d5bef6abbb142009b735a196fffcb50095539813d3036280097a46d2fdb3b62a009109e9b42230c3c008f82fc65e5fa65400870a748582a03e3⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104083,0x9507e0801b432b900950f5d22d1927610000000000000000000914bd6bfbe884ee00917a0617b7cb5930000000000000000000899cd8e134b92a6008bc2dfb340ac9e7009d8dfa5e85d7ea40097f7d43e4708310009bde7cb2574dcb90097245c60666c10e0099f81636356b49f0095147f42cc967990097be9a806c95154009198432c189ce1200950ec1b1de4e8a8008d3d1b46f95405c008b5bc553497c663007f006868893c0e6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103887,0x913567fa5163ba70000000000000000000000000000000000008d95c4c0f15c53300000000000000000000000000000000000085c790f973652e70099c5f35d62e76a200951f3c1aa5ec9bc0099117d967d1cf6000934e562f97e4b74009720ecd068db16500913c52f2a6edf3c0093fff968deea315008dc75bcd12b52f000912d294802c9061008912a15f2ed4bd600836d29ecb954ce300775bc63733d0f45⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104245,0x9701c28dabef159009145b3868b933570095346e42e83ebe7008f778605b9800020093401a459eca5fd008d595b0dc783b3300910ea75b4b64fb30089c0609c3cc7960008d143d1fcd979e700830bbcc0eeefba2007b40826201893da00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106176,0x8934e1e8908d08a008944d9a47e7312700894de421802616800850670c0d584f7c008552d318384ae1e0085786e1040cf76200794ad3d11c49748007d948d5ea8734ad007f14e91d7874f5e00931a746a3326e9e008d6229fca477a070091497608207ba2d008b8b7c6f0b197e2008f4558e15296eda0089540d2d1e27830008bf3d53602114280085902feb2c679c200878ca8eed8fb325007f4108b6d2d4cd00000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108850,0x852606360897199008534259b9034ed200000000000000000007fe6871f19f212c00813c811f6f453d5000000000000000000073f262ef1b4e7c90079a1295fb0e6c64008f1f96451568fe4008964ce434497ca0008d465d9566ef113008782629e86bd599008b37662b668f1a600853d84396e108a70087d2c937a557e93008169a4c0c87fb4d008392db2669cf35d007b4b0a4f47ebc260000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110737,0x8119002afeda4df0000000000000000000000000000000000007bfe3541aaf2f3a0000000000000000000000000000000000007100f5d487a0872008b15224f0ba65210085554d4b12ab7f10089351f7b0e6a2ab00836af3c8be90306008721a99b07367d2008123d759000e6490083ae1d88cf67746007d41021797079ec007f80c2a6622dfcf0075f2b506d386ef90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112003,0x87023bc1562eead00813c75e977ac69200851c6ca6122db5b007f4bc32155d1b7900830590e4fc2d00f007d03752f98ea217007f76d47e1a0662b0077fbc98876080f1007b315d38671b431006d3330aaf5d9f240000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1253443054948801434929554789565035815437308583086791003741677375

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
