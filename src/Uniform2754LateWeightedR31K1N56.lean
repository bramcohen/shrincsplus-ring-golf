import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,56,31⟩
def factors := Factors.ofNum 4291 5303 4473

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34d1917bca7bb900d34d1917bca7bb900d34d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨62,65538,0xd5cd74a759f3f6400d5ce330ace600fe0000000000000000000d72a54986a2d86a00d72ce8a46f243fc0000000000000000000d74a46431ea961300d75e16189b6fa4300d90cda185c2a87500d505458262b6d4500d966d7fcf8bb8cb00d55cdd97b0cb2ed00d9de63fe2a7a28300d5ceb4c0ab9633000db3ded2830ddb7e00d72e8b7c04c213e00db9e3feff8c70d500d76a3619c78934500dbb660f5c00e91800d1a9eb93aa251140000000000000000000d7269d73b073ae200d72718b2a1f90850000000000000000000d77caaee815b66d00d780017ad1089430000000000000000000d7a4077c407db1900d7bdade03638a1000d57bc0d545651e500d54dd210b5d956100d5fad29320a4f2a00d5bda1428a75d0c00d751b0115b4bf0000d7276caa1443ebe00d7c03b13db80b4000d7821fbecdcd1a700d9221037c56ca9900d7cd608fbac0f9900d91eddc5683132100d1d537a31ec09c0⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨80,65538,0xd72c2acf8ede8f2000000000000000000000000000000000000d70b216fa36e29d000000000000000000000000000000000000d3f982b11bbf3e000db2b3794c124dd500d713010b4bce60300db44edd7a7b1bc700d728aafa2b2b1e800db52eac6607132300d72d1ce8f502eeb00db4743852538f9a00d70f633cdb257c200d9fcd8ebebf2c9900d5270fcd959825700d5f04e07da7f07000cf12d2df6f33ff6000000000000000000000000000000000000d77f3c522b9c7cc000000000000000000000000000000000000d754a5bba2c40bf000000000000000000000000000000000000d53f1672463488d00d7abbef00880e4d00d75f60a3f50077600d7d1242f55b640900d77af83522e846d00d7e5efed4db124900d78075c2edca34400d7d663ec93d219300d75a28acc39673900d76d1a318661a2400d575dc65ea637f700d35276dfc58339a00cf52cbbb8d08f33⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨197,69130,0xd7bde717664f1cb00d75b68d72cec03b00d79d121686747c700d73bf02cffbfec700d763ea5aa91725c00d701710119d6dd500d710d24f16697c400d55d410abe7d69e00d53b578e930316200d30bd536acd2f5400cf94743160289fa00cb03cda3ee9e503⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨328,76436,0xd3dd6db71df0b5b00d3e689d566b66e200d3ec85808faf37e00d1d80c5fd8d1f1600d304b7af2d29e7000d312c9964ab3c9f00cb6dcfaeb34202c00cde86bebd6f325100cf471eced97975500db01833ccc6b0e600d5b2acd4e6fedae00d9aab731a35b77100d5607e79dc48bbf00d94251e040a6e7000d3f099048b14b9a00d7a672bf583cae900d31bb739b5ee3f200d58f79a12ba06c900cf79dc975c1dd9500cf23ba270e2e77300c58b128d308b22400d3dac1bce7125bb00d3e3dddb2fd814200d3e9d98658d0dde00d1d498d76fa5f1b00d302fdeaf893e7300d3110fd2161dca200cb6108a65a0a61400cde20867aa5754500cf43ed0cc32b8cf00d77650bd517b9a700d5b087646bf4b8e00d7375ed6a593a9500d55eb91538fe7bf00d5d7e66fe85776e00d3eded0a54365f900d536cfe519d005b00d319fd7581583f500d3275b4cbdf12e400cf76aad545cff1000cb942c10737ad0a00c57905216de4c8a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨460,81629,0xd189b936f28e70100d190fb3cb9c521c0000000000000000000cf694c6b2819d8300cf8cb1686dbb4ab0000000000000000000c92214aca0f4f2a00cb3cc433290ccc200d7f9e03e83306a600d3a09c8979eea1000d787a259900d95c00d33aac558f4512300d711d76921048f500d196009fbbeaffc00d54a51abe54794d00cfa40edc597ab1300d31b095a178f50a00cbc858e5593cc6500cb18796e3774f3300c1de302d407be8c0000000000000000000d184b5b3f35d39500d18befd1298533d0000000000000000000cf62f879e4a596000cf863a0c8241ecb0000000000000000000c90bf0fcae45cda00cb30b679088fe4900d57156ffdda30ad00d39c3b0a6443b5200d51f3428a0a7f1900d3373018ab7090200d392e5c5738645300d190efd0d8cdfa200d1e86eb79f2f9b300cf9d81070e01fb500cfa492d58810c0400cbbbb1039b80e5700c7964ca667c808100c19528e103b794b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨471,85212,0xcf25e5c217ee4b8000000000000000000000000000000000000cd0249e1d3787da000000000000000000000000000000000000c5ecfbeb7d64d4500d5a771b106f804b00d157108173b9ad700d5396465e124ee500cfedefc92eb251900d39ea5eea0ddb5a00cf2a70cb1a7d03400d1d2366c1e1120b00cd182f3ddb8acbb00cf655cf76e6ebda00c7d396814fa88b500c751f1e2add048b00bddd41270ceffe1000000000000000000000000000000000000cf1f248938ca924000000000000000000000000000000000000cbf407e4bc02677000000000000000000000000000000000000c5b89b05d356ac400d336128a228300500d150f04e8ef326100d1cd376a9dce72900cfe457dc1b9e22f00d1322ae1eb2a5aa00cf23a3e3c048a7b00cf5a3ebf443e81c00cd0fb362fcdbb5600cd0b30b11624ef600c7b633a84ec4d3d00c3ef0aa6d4c430f00bd880dad91f927b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨463,88249,0xcfd0d3b0800d61800cdebf9bd73141f900cf4d063c67f454900cd528241f02de9100cda41b7c2a6cd8d00cb7ceddd045cda700cbb9544aa4b67dc00c93ab042243eef800c92a65496885c7f00c35daabe2fb588e00c10dadce279bfb100b931957fbda82ce⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨319,91359,0xc7a6ee5632ed9d200c7b4691c066d6e900c7bd437a733697100c50394e04afdec900c5301498e9b24b800c5496f71d2ef81f6ebd06ea706714fbd00bf42773070de1ad00bfaeb51c9c27bdd00cf9e7bcbb39d25600cb46770f219511500cf1afdb8718eadb00c9ad60d725d049000cd4e35897327d8400c7c34b8a4cfee6100cb3dd67dcbc43e600c559864db72449200c766163eee267ea00bff0f3d0a1bf63400bf149ec5055524e00b5b34631c71663000c7a7f8a5943cf6600c7b5736b67bcc7d00c7be4dc9d485f0400c50482fe2679a7200c53102b6c52e06200c54a5d8fae6b3c76ebd0c1973fde930d00bf4427391d6ec7400bfb0652548b86a400cf0e4f1d82eb82000cb4722e79755f6700cd7376d3886e57600c9ae469824f764f00cbb90f51446e8d100c7c455d9ae4e3f400c9a809161f2fe4b00c55a746b92a003c00c5ea6a04f0eb9b700bff2a3d94e500fb00bd761ea8855b3d400b5b7be2fdd9a81e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨383,93805,0xc3ebc952f815b1f00c3fab57fb0acca40000000000000000000c1396afc0b3fcb400c16be9ad78865290000000000000000000b9c26d98705461a00bbb2e7fad3ee76b00cbfb8d92693b85700c78b75076e9db1300cb51932d8aafa8300c5fa25848b9e35e00c9848c1ec776a5b00c5028cf98b90ceb00c76f7ee6dc0217700c18d95fbe20e81f00c3c55fb519e926600bd34e909fbaca7f00bb858326b2a28ab00b32522a8c221ae70000000000000000000c3f745d9db9193700c5031c17908f37e0000000000000000000c14355cfc2f532400c175e798358500c0000000000000000000b9e17c1fe17d03a00bbc7228b5a76b3000cf232aeb29d661400c7936ec00f04c7700cd835014e876b9e00c7023ea920dfa7600cbbdcba3f06a29000c508506a4fbd92500c9a5a4616fbc86400c197a003bfd5f3300c704163388693c200bd3f2f0adaec62c00bdbee7118e446d800b3252d2e7e59775⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94810,0xc123d93e96e9f0e000000000000000000000000000000000000bd96abe534983d9000000000000000000000000000000000000b77516182e5687c00c9297a40b57ab3600c3cd7f3ee7911a100c7883c221435dde00c3250c6912b480300c5c17193e976ee300c12aafc3029aa7a00c3abde538dd7e1e00bdcade6a040e08f00c10f36d91bb083000b94610e202aa7aa00b7c9edc55d1114700af29c004a058743000000000000000000000000000000000000c131f013b7a9e0c000000000000000000000000000000000000bdb147642bccff4000000000000000000000000000000000000b7af6bab3b9f3f100cb554ebbee37df600c3e0076fb05b76500c9c206be39a02dc00c33160700fb097a00c901d503f64276100c138defb34b799f00c5eae8fd6d6608800bde608c6323643e00c3372cb5e8bcecf00b967592f29b766c00bb06b322e4afb8500af8230f0df7a9a4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨927,95114,0xc78b1ceeaba41bd00c11c12511fea58400c703a36465a968000bf692f111c07f3f00c52807348e34f6f00bd713490e4e7ad300c316054b740c76700bb1722606a0d0c400bf511d4afaeba4900b56ad84942454ff00b7101912078173e00ab8616d6e0ff494⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨522,100857,0xb9ccad42f6b595300b9dbb29c6f197b700b9e590206ae7ef400b712fcecf794b6c00b73e4e997b35d2d00b756fd582bfd2c86eaf63d6f6b8bcb7f00b16c96c1559121d00b1e241e5847827100c33df10c2144ef300bdaf5c066dc831a00c189d5a6208a51e00bd013268eb6d53400bfa6c52348c654c00b9ec48be53f285300bd74e25b275dd4d00b766a6fe4bde32400b9a65a30bc85ae700b31522c13fae8c600b193246e991d3e700a9185d8ab90b742⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,101757,0xb715f5a12d4563800b71e26b51be61120000000000000000000b35fee16ddbf26f00b392df7d9104cec0000000000000000000ad0c1e44ed8b73700aded88a734974d400bf7f988f8bbac7800bb0001c418a5e8e00bdd7e8ad02accb000b92fbcd8292dd2e00bbfadb2a70ca31e00b723dba1ddf6f2600b9c8a6641cb736600b3b4c9844f3fdc100b718a306655d9ac00af5b832a11dc21500adfb1b30ce61d5800a54ecfb5f79cf2a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨361,101807,0xb35a26d8335ab19000000000000000000000000000000000000afd9335452d8539000000000000000000000000000000000000a9b4ceedf60bfd400bbcf722b09d68de00b732f5bed37c00c00bb1d72a1fce96f000b56d406f4f7bc9900b93460aa07a2f9800b361c8f9450652900b7188c0046b107200b107d6e24d89f4a00b35b30669a9e1bd00ab72d74ffda1cca00ab28c232d3d2d3d00a166aff7885ea47⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨447,102016,0xb91c518e111d8f000b3750e8130115ad00b75d2eea16c803800b1ba48c2e24311700b576b055786f93100afa7c65bb4fe93500b34dd76c2ff6b1400ad2c7c02afb224300af849265be6718f00a75da28ed84f2af00a740466e95139bc009d529494ce4639d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨312,103204,0xabcc441e28eb29000abdb4305b9bb9f700abe51c4e19578fc00a9087e9af3e199d00a932fc236ec608d00a94b320225750096ea12e355f8ac348900a34a734bf23e69600a3b6aeaf7cd28b000b55dca523883c0500afc3e31accdb1dd00b3a75538adffdba00af0744ac23fd44b00b1bbc406df31ec300abebd209c0c2fbf00af7ca5640b13cf600a95a8ef4552aae600ab9c52ee32d45a600a3f8ebd68b3912500a3699e33265ade10099db8e98d9fd0d1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,104204,0xa912eb09efdbd4f00a91b19abef39cc80000000000000000000a54eb5518e5651600a58041d7a2fa87d00000000000000000009dec411e084be21009fc2ed4b3fb149b00b1a27b7fa597c8b00ad0b37de034b55e00aff670a311879ac00ab35391eb252e2800af06c2ebc16ec6d00a920cce06e848b000abcb17086a42c7e00a5a141a1e4eaef400a90f1a07ba9fb9d00a13daaeed90d6b3009fddafbe7536bd800972c82dd85b2866⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨332,104358,0xa5532d000cfbb1e000000000000000000000000000000000000a1c03c0fe72f05a0000000000000000000000000000000000009b95b062dcc1b0b00adf54de7604478900a93dcb32e42ac3500ad2d0c8dd9e39b800a77075340a281ae00ab3c809b6d2b89b00a55ac1e4399a7f800a9178a0a18fccc100a1f4d5fe0b581b400a54ee66fa18e3b9009d55941768d69a6009d1dc3d2e89892a00934b19fd05c0bdd⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨415,104538,0xab3093f7da73f4c00a57ed2b0cc6444c00a96cf39c4dd31ad00a3baa14b793431500a77daf9fc97e3a100a19d01902012e2600a54b4708182270b009f1d0bf637886cf00a178373a3e6f154009947a24c1f9548f00993791710342a34008f411467510cad9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,105605,0x9dc0abb6efb00b5009dcf49112906e51009dd8e247c1d81810099fac3ba4ce1c5b009b25b08d80bee06009b3ca8003a8417b6e932402546d645f400953a52d6dcbd6cd00959fbeb8d389f9b00a774171f631925c00a1cd1cce073ed4d00a5b823ecc46319400a1068a802cb891400a3c2f3cf5eedf6d009ddf6c5cfd9d9a800a17a87b16864a5c009b4b3ae34ac2625009d939a3b187a2f20095ddd0d59212ee4009567e4fe2ff48d9008bcb21d38d1dbd5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,106420,0x9b0d51995377465009b154b4d5a61a8300000000000000000009743a4ad47c6860009772d85861499d800000000000000000008fe1c4c386cb5160091b2906c850a9f300a3bbe56f0f8bc02009f104cca98b96bf00a305070b96efe1f009d34b5f8489207600a10ba3cc8e00044009b1ad9a13a2ffb4009dcb4071dbb8d0b009792465f87e799f009b0ba19d039d3d90093301fcb30b9eea0091e0a6f7c06b6ab008925d288930fcf7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨303,106390,0x974e9b2f34bcd4500000000000000000000000000000000000093b53ed16fa6dd10000000000000000000000000000000000008d90a4933b4909900a10a37c32909579009b44ad8507f573b009f39c9d9f99a75b00997189c1d23dd82009d441ae71de22580097560477541319f009b19c7fb2db882a0093e79942601119700974dddd639ddee0008f4c49c03e17e96008f2398a05d2f2940085492cec811f00e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106425,0x9d44b694963048400978915b79d1de69009b7e60c1c6139490095bed685199b3940099898b6e64243f800939ace3c2ed8531009750e87b81dba57009118b633af9d71400937ba157de70033008b457af0506129f008b4185dcb2177f300812bd8ca42199e3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107074,0x8fc725f251d2706008fd510aff8822f1008fde5a48107d69a008d04ede58473b1f008d2b370e79a81cc008d40dbdad60fee20085295e0c7dae9e60087503659246f35e0087ae2adb03e6eff009989726f17d77400093db1f90e40fc830097cb4e09244d94100930b134e15621e70095d1bfcfda7badc008fe480cc7da70f400938432eb1d8a106008d4e75fa272f0fe008fa028219a7ba940087e9c20c39417c20087558b042de9f3a007db7f9a58a0e0bc⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107314,0x8d098498d124a1a008d114d37855d9a50000000000000000000893d3dcb6298c0d00896b3aec800714a000000000000000000081667610192495a008395aa710e47c090095c47f4135eba9a00911083e7dd5f62e0095078a3f6ff3e77008f32154ad4d068e00930c10d90824a5b008d16a44ec487097008fc88673d2f91740089895b700c47682008d07515cdbb162600851fdf4a682218500832aac49c5e919300757f143c2fe5fa5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107088,0x8931cba60e87374000000000000000000000000000000000000857eb349ee181010000000000000000000000000000000000007d872b4642353770091f9b01ed7a9cd7008d3073f8f3c7c84009127435c986efc9008b571e0bdba5200008f2d6a1ec52e645008938db63d34d40f008d01212d0bbe5b00085af729b12f405e008921345525d7f24007feb336bcb141c4007b1f13c3ab9d26d006de7546e7cbf7ff⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107387,0x8f19c35138e91b3008952db5ff042922008d470d055343c1b00877aae2128548d1008b48779b6949b27008550372a6debdff00890bf5921f7cd4c0081a2a14a63f86ee0085061dd76b096100079caee13d48966b0071d6a52c47ef71300000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109281,0x8128380c6cca63e008137c398bb79dfb00814090d46353311007be1ad48cabf38e007d3827a96fd43f0007d5b43ef59e24ab00711b8959e9f68ce00755ab8fb1dd29b00075daa76aa61148d008b2fcb24a94c59a00856aab33f7f34a00089580f9f369f4b4008388ec3d43e95960087492214e33d1eb00814690230cfe9d60083e826244e35ef1007d71724afb7b9bc007f71218f14796f700771324a1cfa35600000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111959,0x7d1685a93c52fb7007d2427617ef367b000000000000000000077b74d758385b3600791faea8730b10500000000000000000006bab24ba49ee1c3007165878cefc3c8d00873118606a3f5be0081687b700f9f84e00855068485b09c70007f7affe4705802600833723ac17c01cb007d2d321477d8801007fc273c1a0e71830079499af72e98572007b73252f6afd8a300731bb80df2006210000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113872,0x790719add17cdef00000000000000000000000000000000000073c7fd4a872473300000000000000000000000000000000000067b874fde78eb7a0083225ed99387b10007d5495bb04cd82700813ac255c449d3b007b5fb3c3e08ea45007f1def38956fead007911785811f0a02007b9a2e17086cf27007520e0bc28ab07800775fd3fe8b5740f006dab6b15de461f90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115161,0x7f0b582b626f1c80079380b72a7f947c007d1e33e651d655400773db71023bdf350079fe7d39300ea330073e0bcee02f185c007761ba438ecbfb9006fc38fb00271b7b007315f038ca45f0f006507473292a5b2b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 58643353129071447931847016116287421175180617616900305035537683

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
