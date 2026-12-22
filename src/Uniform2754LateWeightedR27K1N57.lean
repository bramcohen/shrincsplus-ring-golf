import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,57,27⟩
def factors := Factors.ofNum 4288 5284 4467

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34be791d5b5a9900d34be791d5b5a9900d34be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨60,65538,0xd5ce0efde5622ec00d5cecd6159ce4850000000000000000000d72ac0a70ff9ce900d72d54b314f087b0000000000000000000d74aeb6bd9456e500d75ebb41560bb1700d90d31ce0ad694b00d5059a78cae6d5400d9674d6bb4f6dc200d55d4f750b46faf00d9df030f8967c6f00d5cf4f1737046b700db3e5c55a0fda7c00d72ef78aaa8e5bd00db9ee9236c498c100d76adb42822541900dbb7980910097c200d1b37c7764c57240000000000000000000d725df07778517300d72659d55dfd5130000000000000000000d77bbed8239bccd00d77f1254a5031520000000000000000000d7a3382e847acb200d7bcc70bacb18f200d57adff98507c4900d54cf7449aef18e00d5f9a6f9b129f8a00d5bc7dc9e374f6300d750ea43a716e8600d726ad7fcc4cdca00d7bf3c6a24b47e000d7812ea741c5f0000d9217d39fad5fc400d7cc6b552fd589500d91eb18b0ebc3dc00d1de69f23d65b8f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨78,65538,0xd72d37cbc63f944000000000000000000000000000000000000d70c55a8eedcd9b000000000000000000000000000000000000d3fec633d4827a200db2c12f2debd4b000d713ccc43dd35ae00db45ea36742350300d7299584a8661ac00db540e27fc61c3500d72e2a32fbd89d600db4896e7c0f6ff300d71098d5f92b8e100d9fff870181888400d529c12017ec21400d5fd5a4ebea0c3000cf1cb8297f9f32f000000000000000000000000000000000000d77f1b036f12d30000000000000000000000000000000000000d754deb3b46fdb6000000000000000000000000000000000000d54127c5d2b577e00d7ab6e510e8e2fc00d75f0bebad09c4e00d7d0e02084210ee00d77aafbb391305e00d7e5d01f703fad100d78053b913f77f000d7d6964c005ccd400d75a5e5c8efbe3900d76e00ebc30f7a800d577cf914b1f2cb00d35a282919a9b4300cf5da8542ffd347⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨194,69101,0xd7be8917aab447d00d75beb38a939d7600d79de4c6c966f9200d73c9d0a2055aa300d764f79b83ccebe00d7024fa93cb671800d7121ca4eede5a400d55f5851f9c43a500d53e27b752148fe00d30faf663edc17500cfa23e8816c709a00cb0fc35c0b75f7a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨330,76373,0xd3e184e951733d900d3eaa8e89cd039800d3f0a9c07cb626000d1de43559a84d4700d307f90296ae48800d316207a19307c500cb7a00e73b7993900cdf2e97858b601900cf4d8edcfd294db00db02c320ce9c35f00d5b4eae2bc3761e00d9ad3afb21ddd6a00d562baae3f7efbd00d944bb8a303897200d3f4c0cafd02fa800d7aab37cabef50900d31f1bcc8fc4fbb00d595879c34079a700cf81077b1a9719900cf301e3d0b8cab400c59b3ce13d148d300d3dec2e5aba522a00d3e7e6e4f7021e800d3ede7bcd6e80b000d1dab10094d667600d3062fd813d712000d314574f965945d00cb6cb491196c5a700cdec434d47af65000cf4a3bc774a5ff900d776c32ee1d07d500d5b2b4fad5dd12c00d7380ec532fc2d400d560e754047e4d800d5d9ad06f28831000d3f1fec75734dfa00d538c31ca02377f00d31d52a20cedc5300d32aa83b4b672b400cf7db4659213cb600cba38bc30939c0e00c58807b1392d95c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨464,81541,0xd18f173eba3511f00d19666e0edf24600000000000000000000cf6fd432643359b00cf939234ca7118a0000000000000000000c92c7fa453b9ea800cb44fa9f0d9db2500d7fe94b8e97ad1e00d3a4a8e6b1c81f300d78bc7d78c8330a00d33e2efd211f22c00d7153d8bb36a71b00d19b759abe0b01f00d54f4719eee2e6800cfab2988f21c22a00d3207daf6eb5c1800cbd2e4e231f274900cb23b71e740977900c1f3a2a11ed485d0000000000000000000d189e35bc3d6c1f00d1912ad42bee6130000000000000000000cf693d558407fee00cf8cd6b133c772b0000000000000000000c915477ff9e283100cb385866e4f6faa00d5736942dac1ef000d3a02105501b7ce00d5212cf86d27e4d00d33a930e7039df600d3966321ee5528d00d19633fe3886eec00d1ede889c78688900cfa456c36c908fb00cfab0824964033500cbc5a23a2b0155600c7a26b44b67493f00c1a5b86cab97acb⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,85119,0xcf2b38af4e2fcc9000000000000000000000000000000000000cd07fe84d70a812000000000000000000000000000000000000c5ffffca25ef3e300d5ad5741df0355400d15bfe706b077cc00d53e296ba55408400cff5bdd23d64c9b00d3a5b1c0f1427e000cf2fd13f4c2f84b00d1db45adb191dc600cd1e2e5bd6f90ef00cf6dc6669353f3d00c7e17763592a48b00c760e3cb068106e00bdf53ebfab8d966000000000000000000000000000000000000cf242cb5c8f8d90000000000000000000000000000000000000cbfeaa1d52a2eb8000000000000000000000000000000000000c5c8c5e16af70a000d3393d424cdb24600d155a0b6813e1ad00d1d282fde6a8f6c00cfebc1b62a241f700d13638044b2b0fd00cf28b928c96d7b400cf5fa82f2fd246100cd154cd505e6bd500cd106f18e6be4ff00c7c28265469db0500c5005f663c87b6100bd9a196d3a77574⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨459,88159,0xcfd79fa88b4c15e00cdf4daaa574e9e800cf524e5454699bb00cd59109b48d5b3000cdab82fd845f80900cb851d007bf181900cbc23fe7ff75d5200c9429c0240b4f4100c931eb6830ced1400c36b3fdd72e1ce200c11a1406dadccc400b9431c4f83d2d34⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨315,91265,0xc7b215cb444b6ad00c7bfdab4993b15100c7c8e5c4384d4f700c50bf1f4385cd5300c5399069632b53300c5538ea33543c1070bd14470b5a529c600bf5050a8900bb5c00bfc0c2f2e1c240600cfa77f3788a40e200cb4db4c4bc8b5ba00cf217f7c1bd732700c9b7837c11c540d00cd568528e1662d500c7cf0f00868612100cb46b29f80712e400c5640d2baff631100c77295d2efb9d0700c102ca32f1c67cb00bf23fae391f24b200b5cedb2ba7970e500c7b3274f1a7911700c7c0ec386f68bbb00c7c9f7480e7af6000c50ce7491a3c73300c53a85be450af1200c55483f817235f070bd19aa4fae52f1600bf5212713ac223400bfc284bb8c78adc00cf139bc42668de100cb4e64cc54968b500cd7b330d6157c9300c9b86f1135bc04400cbc30e3f7f0bcd700c7d020845cb3b8b00c9b2e17cccc828b00c565028091d5cf100c5fa2eef88dbb5500c103ab174721b3700bd89f59881c913d00b5d39482936d984⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨379,93696,0xc3fb478f9a4169800c505490685d5fc20000000000000000000c14563f9ef0f13300c1794d986d48b3f0000000000000000000b9dbdcb0dd5254800bbc796a73436e3900cd046749892ba0900c795fb48239531e00cb5adfda63353c000c7043a29216ad5e00c9901a00052ef0500c50a9bfff84e5b100c77bab18a660d8a00c19beab5c5fcc3d00c3d74d2d373d42c00bd42edc5b9230f300bb9d93a525f478d00b339b2702b8b1390000000000000000000c503a1118ea7ff300c50b4979e16b0f80000000000000000000c14fc368693f6f100c183c0b2007087e0000000000000000000b9fbdaf6bc9ea2000bbdce267485d7e400cf2a2ac4133014500c79e46be13db3a300cd8d2d90eed854800c7099c7181022df00cbca1fc545ef5f200c5109e9ae76992300c9b2ba489981a3d00c1a66a4a70c828500c70dd31f32f002a00bd4dbe0aa9ddf4b00bdd98dae79158cc00b339314e244d6e0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94685,0xc12e9342c79ecf9000000000000000000000000000000000000bda8297d5f522f6000000000000000000000000000000000000b78b6544a33678e00c932b06a6548f8d00c3dc0dde6a53fc700c79504bfb3606f600c32ed6b8b36e9db00c5d12d008f59d2500c1359bc144c7fc300c3bc57f8d5ee2ae00bdddfc7f3b5988f00c11b4214676095100b956e9ab28371f700b7e8e7a6cee6afc00af3f70a730e2c61000000000000000000000000000000000000c13d5c49d15a56d000000000000000000000000000000000000bdc431e9bb4a305000000000000000000000000000000000000b7c8fca53fe873400cb5f2a3fd3392dd00c3ef6d161cb06d300c9cfc1100043cb900c33bbe890f8f51200c90a5153a211dc700c1447e320a43dc700c5fcc83acbf454e00bdfa9a21b96bd6100c34456099cde76a00b97a34a8fd41b9700bb17e71f6fd3f2000af9ed19ca8fb37e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨921,94979,0xc79897feb681bdc00c126c7e52e41ed800c70cf273744301400bf7788497fc4f8800c53363bec836afc00bd8121a2e96fd1100c321b3fcecaec5200bb24ce61e84cc6600bf6166cd8ab411c00b581c0899c40fc800b7234a83266e22500aba764b276e08a9⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨522,100649,0xb9e2d7e940b620c00b9f27ab9fa589f500b9fcbfa93da065c00b72269645c2bfa100b74fc9f9556ea1c00b769a4f1a0d3a9070af7da4875cc3fab00b1858cdf61d344d00b30147af06a915900c34a6b3b45d758a00bdc0e1bff3a6df900c19a41e14c352a400bd0c59e736f0ba200bfb9d8db749331a00bb01df5e4a6cc9900bd8787556963b4a00b77a0d1ad50e05100b9bf33aca96e6f300b32788948d10a1e00b1b26a2834168eb00a93188aae94fc86⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨307,101545,0xb7253d23f38728100b72dcdddf045cb20000000000000000000b37627f78e52d1d00b3abb567e8bfc050000000000000000000ad210ba6b06cabb00af0915fed96bf1900bf91398c4d65f1c00bb0c21b0616b6c100bdeec793831e39e00b93ef9908395aaa00bd0a97374943e2f00b733c5466f8722700b9e28b1acb5404d00b3cf5aa7cafae4d00b72ab68c99da23900af74535886723dd00af134103a3ed4a800a56f1a7969ab603⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨361,101594,0xb36f87cf3426fbc000000000000000000000000000000000000aff9f4f603ef1ac000000000000000000000000000000000000a9da5039705a69100bbe8080238896cc00b743ac1b41d04c600bb2d4f034964f7a00b58228d577ab08700b94691ac8e8da6900b3778d8f474150300b72a5fc1cdf1cee00b119b83d5547e6700b373b4ea4d4e04900ab906ddb4f3a35400ab44576833e3a3000a18d1bef5ef3595⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨440,101807,0xb92d8823e90ee5700b38c2ad4da00e6a00b77332ca727575200b1d6ea2f7bb0af600b58f99ac8794b0b00afc50f677f0ed9100b3659e05eeb51a100ad4366865bdfd6600afa35dba8d6611f00a77e46292353ee600a763f530dd85b3d009d7daac1f75f3e7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,102982,0xabf0a1f2c53075b00ad0055126765fad00ad0598d4bb5ffdd00a92018186f19cbf00a94dd330ae13cf600a967e1bba63bfca70a1549d24edb087600a36e0cde30dc1ea00a3e462caf1c32c000b575cc53b9c149a00afe3aa3ece2eb3200b3c58bb4d5c5ab400af1a97133caeaaf00b1dd2a15beb221900ad092f0cdbc19a200af9b748126378f800a9786a9ecc229ce00abc23f826b40e9400a5166776a37fe5800a39a836f4a15294009b1323fa505365a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨264,103945,0xa92b5bd7225888e00a93428b872749fd0000000000000000000a57081141895ce400a5a61b54d27570600000000000000000009f18950d481b8d7009ff9e5f45b7261d00b1c29e1ab43a0a000ad20523331b136200b10f4e7e613e35200ab4ebdfbb95c39b00af1cf2f9e06240700a93a49f5b9f58f700abf4cd5acb8b6ff00a5c9cc0781cc40f00a92ad30ffeaa29c00a162356c1dc5d4d00a11342f00e28ffb009760b790a4f3257⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨331,104056,0xa574cbc545294aa000000000000000000000000000000000000a1f23707f2758330000000000000000000000000000000000009bd293ff384f79300af1017733aab94b00a959d26fa7225c800ad47e783d10326300a792772f5187b3f00ab5a5a5055d141000a57d021982f034300a933e8b5e1dd63600a315b9120b03dd100a57501f5d67139f009d82d8377f2cd30009d4a250e5a9bf9c009386b548fe21a1f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104200,0xab4d977ef2f3f9000a5a4611c31240d600a99136f793b054e00a3e8159a170680600a7a5cb263bd260b00a1ca6c66e8f60fe00a570cfdf3b43dbb009f3ff7e6006219600a1a864a7ac44d4000997abc24e075d3500996e6795ccbaef2008f62ff61c3899ac⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104897,0x9dfc59cb8d280d4009f05f0c0a55626e009f0b1f58d439468009b296fc73ff9759009b5513994da3807009b6dbf428566bf2009359691fdda0633009586eaca4f0b3570095f43ebde18cbde00a79530c8a8bbace00a1fd3a9622e725000a5e2d20c718633300a1243056ef1aa8400a3f3c62bb72ef29009f0e8ddc01294bf00a1a930d2704beb3009b7d40588191b2c009dd12a7bb591f0b00971ccafc5394391009584be24d1b1d24008d046625eb0aa8b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105168,0x9b28a88eb523ab4009b31596bf5ba985000000000000000000097699f4e10853f800979e0b34702afce00000000000000000008fa03284eab4a0f0091d77ee0c1a68fb00a3d297badbf3bf8009f24694b235b58e00a3154a22e9fed1b009d4f20e52493ddd00a11fce3e84c0abc009b374fd1d5f3cfa009df41b9fdf181f20097c0628012032c5009b26460ef7d147700934eac6a025eb10009153cad46e312e10083c435d9866dc42⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104967,0x9755b2d83027bf300000000000000000000000000000000000093b433e2c170d880000000000000000000000000000000000008bc60ea813e9e9000a104e1719d284b8009b46dce55431013009f36cd24ecf906c009977d0286a51404009d43ae8ac5c0da500975d960440ffdca009b19ae7623881700093ebc4d547cc9e10097432545bcadbc6008f1d6a1eb550e51008945df7cb5c1167007d1f332992b8c51⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105271,0x9d22cc2f63008eb00976be1b21e4aacc009b5851580bd865000959ecfdbb043178009960bf5e424f54e009377adf8640e90500972585828cbccc2008fdd1547b76f860009324ce94c19d83e00890a58402de47de00810a94e8ea5b6eb00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107135,0x8f4af0efd9d1214008f5c4f9800d8f3f008f66254e27b9aa3008b125b084ff5775008b63a145154a826008b8ba4921494d44007f491b4e91ea1ee00839272b13a249c50085137865c77d5330099398da0f550297009385770aebef96100976a396e8fd5f7f0091ae660a0f23af80095616f0af83e6c6008f6cd8d2a6a3e5800930b4f36e41b4ae008ba4ebcb699f3fd008d9c274a7cb896000853f5d3e972bc530000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109764,0x8b371a1a4cd0e86008b46551f105a755000000000000000000085f43f0b7a04e13008747a4da0002ae7000000000000000000079efcb5000a234d007f9efde80b2f30b00953adfe808611ca008f831530a9493a200936220427a6a2cb008d9f17279e880df00914e0dc2aebc83f008b506f4c86012cf008ded36c02a15b870087776a3450f96c900899e4d66151f33d00814951842e56baf0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111643,0x8725cd786d856eb00000000000000000000000000000000000083038f4ad71849500000000000000000000000000000000000075ff3f5ac903b5a00912ba15234097f3008b6da778f0bd09a008f4b46331290d770089811d14db38de1008d32ebf7578e9aa0087316318a85c73f0089c10007a0d56b9008348ed42d0b9cc5008588aaee4af3c42007bf01cfa69954940000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112910,0x8d13cf64e494b8c00874ef027a3507f8008b2d262d1ace05900855bd03d4fee384008911e938bb1682500830c5a73f89dad40085831c3975eaafc007f0101ff9c460b60081362a7dbdf616000733197a1c447c210000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 8563179634530865972169320400029461306790179813309112988816583345

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
