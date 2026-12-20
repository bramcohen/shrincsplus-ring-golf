import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,31,31⟩
def factors := Factors.ofNum 5390 10206 6088

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d540890f810477600d540890f810477600d540890f810477600d740890f810477600d740890f810477600d740890f810477600d940890f810477600d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨613,65538,0xd5bf5c0ef65f81200d5c01a726acb9ab0000000000000000000d720922746e652f00d72326334bdd0c10000000000000000000d73bb6269685a8600d74f85fc134beb700d904baa71436a2600d3fae1aaacdbed400d95c017249f2ab200d552685d60b39d800d9cfcb07a3274ad00d5c09c284801bdd00db33d718fa6e94900d724c90ae17ae0300db8f475e031dcd800d75ba5fd3f657b900db9c15e5a745f2000cfb6368013fe4a20000000000000000000d91495dfc2e4db800d9150c78c6d29210000000000000000000d964a2a7262cd6700d967d8f8df9bf7b0000000000000000000d9855b18d34432100d99e09d6dc6773300d76263b3fb3bd0d00d73991eb36fa5b600d7d8fa4df9295df00d7a29680460ca2b00d93b0840ad2756200d9155d458876e3400d9a19e26414d13f00d969e2c9559249300db0cf33df2aa3bc00d9ad24f652488c300db022dfab18d03b00d1ca5c101146f18⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨771,65538,0xd714be88f99dff0000000000000000000000000000000000000d5e19f1393ee75d000000000000000000000000000000000000d38a65305df00d700db17a2d583d662800d700e34641447fb00db2e94eedfde20500d713fc7b3102b8400db396a68921c7fc00d715a98714c662d00db2a16b7be591c700d5e9e320b2fe3b300d9ba1702070f39000d3dc43521fed28e00d3d06a0bcce03f000cb83dfe1018dc1e000000000000000000000000000000000000d9562bf4e34915c000000000000000000000000000000000000d9297cc4415cb32000000000000000000000000000000000000d5e3a288b9908e700d980bc30c8ac20200d93dd6934b3179a00d9a0ec18a4d1df800d955619b016a6b600d9b09b90563a77a00d95750b8d73eb7c00d99c9ecc4d2cd0700d92ea2e84dce0e200d931afca7035d0000d724d09b741769e00d32fcf732664f2600cdd095e3baa4ebb⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨528,69765,0xd97f67b60b389f300d92a6dec7830cbf00d95ec9e7133650500d90b70aaa96002e00d927efece5e927600d7a8077e2b4330200d7b42074257682700d70f1d0c593fbf200d5ca0d43dc8336a00d353aa978781f2200cf15dc1fa9a209c00c925cf17cd9a210⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨401,77844,0xd55fd9784723aa100d5675a13151c8e600d56c477907f271d00d3393ef3f7e08b600d35f95421541b1100d3756d50b81583e3ccb4331d65494ec600cf0f7bb34f1661e00cf78a11c2eca58500db9bcc588cd0b3d00d75960194b76e4400db4d8ed53a3251500d710f1237f9557900d9e691b0a8f3c0700d56fa2daddde9f600d92cfd93811e75600d38349d5929808700d5fab751dcccb0a00cfb8fac9f07d1e500cd7bfccf058630700c51db2e6b8adef100d560c9326dff24500d56849cd3bf808a00d56d37332ecdec200d33a65859e6602400d360bbd3bbc727e00d37693e25e9afab3ccb4fb18c2753cb600cf115b5ccd5beb800cf7a80c5ad0fe1e00db205eed397025d00d75a2663d2c323800d9d548c5261a42b00d711938b9ad67d500d9579f5d8f0b0df00d570929504ba19b00d7abe7f486e6a2b00d3847067391d7f500d56b8cd2c817f2a00cfbada736ec2a7e00cd04ee0224d7a5800c520f5cd41cd9ca⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨632,83570,0xd304c94273797f300d30a491348faa2a0000000000000000000cfb19a109ea798100cfe449e42318a180000000000000000000c7dfe09319e204a00cb440ba546a787f00d9704b02755df4a00d52caebad8fac4600d915482864934b900d3b83a19250c9ea00d7749e81dc9295400d30e184b1691e1000d5a89140765f7be00d102edc863cf73100d34b8c11facd4be00cbeddb3f544f2c200c9a1c241053c64f00c13bf3a4df41cf40000000000000000000d3063c7576f998e00d30bbf0be38c48b0000000000000000000cfb4a32c9c3133700cfe76a9dc15bda00000000000000000000c7ef5998a2a939000cb47b5f78d9fa9800d9032eeb5bcc38c00d52e1f1bbd7ed7300d78838c4f06e56700d3ba6cfdb629d9e00d7087ffdcab843d00d30f9027218535f00d52f2d343f5b85e00d10485a35e497ab00d1dcfb813ebbbf000cbf1dffd47e8cdd00c92cf55a7df1b4a00c13db18e7f463d4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨673,87226,0xcf6350638a03aeb000000000000000000000000000000000000cd1edba03efc53f000000000000000000000000000000000000c581a71cbe43ef300d717e0895263a1300d1c15f43562165b00d59300935c37ec300d139be88ba223e200d500b438187c87600cf699b72e5deb6400d312217fcea7d8d00cd3c1522707127e00cf822ccaf4b4b5100c7bdb231d3854f600c5cd98f8cc700af00bd1ae16f8099c7c000000000000000000000000000000000000cf665f73b0ec779000000000000000000000000000000000000cd21c995830e554000000000000000000000000000000000000c58cfc26c67c72500d58b1c12c1ca52500d1c4c803fbc673600d51dfd21c30251800d13c39916f6e2a800d36db7a89e7586e00cf6cb176112f2ae00d1891679a0d3b3500cd3f1f564c3b49900cf175661d3483d200c7c3dcca5253f8300c5506650e079dd200bd1e2e429a8d03e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨737,90103,0xd30e8584aad1ce500cf32363f7ff233400d179d6f2c8482c300cd9ad1978cb6bba00cfcba3563e83f2700cbbc5eef79d27fe00cdca22a7cf2dfb900c957ad29307ca6100cb1843320d26c4c00c33121bfc61885900c13b4bd2aab187300b78994de3a698d4⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨618,93117,0xc7c5d7fd914d0cf00c7d5917884b023000c7dfe54a84562be00c3fa10ccb5a11e100c52da17b942ad4c00c549523df6414863cbb771c559eafe5a00bf05a8e0903712f00bf641d8a9775b2900cfe1df051eae56900cb78bb7ad5a14ec00cf41d4f5fef5aef00c9e3431fc9c713800cd6ff80b4b76b5400c7e6ee82162127e00cb4cdd29ed0b65f00c55ae483b697d6700c74e5c48f98de2200bf9dec4f20c031800bd67e8c9494be7f00b3fa34bd2d7d46c00c7c9b655a97b4a100c7d96fd09cde60200c7e3c3a29c8469000c50058a9d75372c00c530f1bf10adb8700c54ca28172c42c23cbb95d453559746c00bf0abb5bfaa03f400bf69300601dedef00cfded94bf11180500cb7b4a38e6a9f8900cf41fdda37d5dc100c9e6a8e5df9daba00cd724f3bd9de8f900c7eaccda2e4f65000cb531ac86e2f84400c55e34c7331aba200c7603543ec057fa00bfa2feca8b295dc00bd75626390fc4bf00b503bae273889f7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨572,95691,0xc3e52373852d23b00c3f5a1df8257c660000000000000000000c1140b46505dfdc00c148bf9124ad49e0000000000000000000b91ba70bba63c7f00bb45263acdcd1a100cd119899156e9a700c7a6f91efa95c5800cb636ffc9418bae00c7076a74c735bee00c98aaa3531dfa4c00c50090ff9d29a4100c7612e33040c6d900c16bf93d681e19300c3873d2c053b9fe00bbe10bf56bff98500b9bc9daa45608a400b128a3829ade2940000000000000000000c3f75c62474c0cc00c503f8da8afe0680000000000000000000c1234802b15d84700c158404efb4b904000000000000000003cb96e050090386f400bb61f00b2c529d600cfdda859c2dac8900c7b3cc975f2507400cf3645298366f6900c70fbfd8237ec4f00cd5883441f6131500c509c0b78d3f61600cb344ccc1870b9200c17ba522a9ebe7100c75585ae053164400bbfeca8c52b45e500bd841dc13a3f9dc00b1559207b78730f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1276,96938,0xc1081205526f9eb000000000000000000000000000000000000bd4a1d1e88cc6b5000000000000000000000000000000000000b5ba6a6a7b1a16000c927f6a74abc79900c3c70f138cb634300c77c1c31200b3c300c3185764633ee3000c5a2abf6c4061a100c10f2b06d84dd3700c3780b5758c62aa00bd7dfef7d3f04ba00bfaf106dc92b4a900b7c6c852a4686d100b5d9095ff2899db00ad19f4b5168a09e000000000000000000000000000000000000c11b198b9163d8f000000000000000000000000000000000000bd6bd99a5c8b0c9000000000000000000000000000000000000b72fbbd8acb508700cd025a97588536400c3e13ecc3b5598100cb4bcebc01f0ceb00c3298c3b942e47900c96d780c906d33a00c1225bd8faa749400c748422667463c100bda0b2b83f4f2f800c378495f55b302300b9098b1998a0e8500b99cece6f93f90d00ad8b72a3e7417aa⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1460,97443,0xc9126cecf0ef83900c10738e405e850400c75e8fb9640747700bf44d6a808fbd0c00c57f301d85828ae00bd3bcd16f9b9c7c00c35245facbdec0a00b9b65b4216c8bfd00bf6fa2737deef5a00b3e0f5dc25c8cd000b585ea5320f2c0f00a966f8783f10314⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨857,119514,0xbb3939429d72fa000bb45f4b1e72d48c00bb4e5165ff781b400b71dce44379cdec00b753798848dd95800b7720dfa870e7353cada6ca10631b07600b10e496cfd862f300b1703f31058e2c600c580d4b1f2d1a8c00bfbbc0eb994098b00c390dd80dcdc51500bdb9c1fc95c734700c161c3f740c2a1900bb5403d86b115d400bdf6e7834096d0e00b78575a1417978500b9b14b8ca2c07e600b1ac32fe2acf4d600afb9ed4a9592a8200a5a9f9e684e69f1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨286,116504,0xb74094c55e7ff8800b74cae7caddba380000000000000000000b33ae7a864d9f0f00b3759e8e2a4a7cc0000000000000000000ab175d5cce53b9300ad447037f0c8b5d00c16cb1745e053ab00bba0b59b9bbd78500bf85af602a2433900b9aa5e712be9b0400bd63ba9e4200b3a00b7552386f4b2b6c00bb0acce7503b9fb00b39cd8260506a0300b702420adb5c24b00ade5ea751c7b37e00abce5868987e53300a1cdacdd3eb5daa⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨316,114609,0xb359c0c874f9d95000000000000000000000000000000000000af77e30601dded1000000000000000000000000000000000000a79ff06347e218a00bd6a3c5219a37f100b79e02b977a17af00bb8a1cdabf9721600b5b05467c1468b700b970a8a63af05f000b3639c5017b7fde00b71c63e1a258ba300afb20f9e653043800b31b981f01afeee00a9bac1bbc26a98900a7f045619bba4ba009da29b6c806c9a3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,113743,0xb977976f745811300b3ab6f37a36081000b79b593ac30095000b1c12bd0ea3444900b582105114e8a4800af710c575301b0a00b32587bdc623a4e00aba88073399659100af112d8154a298900a534573bdaf78ed00a3ca7a7a157efc4009928783bb8d3442⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨314,114514,0xab554edeb63281900ab625e03e70966300ab6af1b28b697df00a731debfdefb9c500a76de5b5936ef0600a7901997e3b550c3c9d68b7b3f23b06300a10277732b888e700a161ea6913e791800b58b27e99c4c5df00afbcad41a46f70e00b3ac195bad6e2ff00adcca1660c030d700b188bd30e2c7eb400ab70c999dc10a6900af1cb442aab95e800a7a5cdc36b54de000a9d262d0fbb754500a19c54cf4833aca009f86654280a1e950095817c26f098b16⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨262,115588,0xa75d911b81b6bb900a76a710470316250000000000000000000a34663ccd68217700a386f4494144fb800000000000000000009b0832afcfd7cfb009d3a21db5ad161d00b19710012fb15ec00abc4d7a89e8345e00afb5599285bca0100a9d1800f61a87be00ad8fae8a1b3a86d00a7736e7ccfa65a000ab26cd4bbbf179a00a3b21fd91288e2e00a70da46e6b1638a009dd68c68ffadd33009bcc6a912ffa9060091b9e84177b672a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨289,115889,0xa3733b1a0c34cdf0000000000000000000000000000000000009f7f6d46339f1eb0000000000000000000000000000000000009793b8d4db1dba500ada24685f36f92400a7cde569d769fc900abc10c5daf571b700a5db30586a6805500a99c3cb8ca641b800a37dda44e7c13c900a7347450815e351009fbe62a2b6dc38600a325257bb7385440099b0258f5bfe8aa0097f882385ec764e008d97aa6bc1375f4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨321,116058,0xa9b22fc7ac9023900a3dbdfd255339fe00a7d1518805e4da700a1e8a915b159d5700a5a9945ca88ab4a009f85dc46f164e8a00a33972dbd223b60009baea67116ecf91009f196410ebc5e1100952e907650cd0890093d59149d62c2fe008922cf7ada89228⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨281,117148,0x9b63d37a4327504009b719f2852f4b5d009b7aaea9f3f0605009735e0fc1d15e09009772c6844d5e6c600979579382db0a043c8d6bda623d723ef0091001337653f1bf00915dbc69a8e242200a5c39b54a933719009fe93dfce38148a00a3dddc5527efe45009dee82f64e1b78700a1ab1179f8b90b0009b80daed93474a2009f2ce6c4f993a6c0097ab7ddd30aee620099df89bf797b1f70091970ea80d058e3008f924551936682e0085810fd713c7f3d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨231,118162,0x976a5391e4de205009777d159947e44c0000000000000000000934a93870472caa00938c0ac273c584f00000000000000000008b0cde8edd557bb008d399379a1eecba00a1cb3a41e68e59f009bec596654f7cae009fe285462b14e4b0099eeb6cc9620425009daebf56c56f8530097813d88905a733009b364aac080e19a0093b7d0e6ccc69d50097157a6765b7147008dd38621d937c33008bddaa7df76e04e0081bca801d57c211⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨258,118264,0x937fdd8503d4f280000000000000000000000000000000000008f84f0314f22716000000000000000000000000000000000000879c1fba8fd5b87009dd3377dcd1ea220097f1f7acc4ad4c5009beb8371c5b5cbd0095f5e82d8f1350b0099b9fc14692d4a300938aeedcd0d649700974419882472f68008fc4c1bd7b1a05400932e7065f7430b80089b186712a54ec1008906deba2aac3f6007d9dcca0836271c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118233,0x99e1d10d01044790093fe6daa52629330097faee236dd247b009301474156506af0095c737332d4b759008f93196e2223bbd0093498781cfc4471008bb657bb6150665008f23d598c7b3ad400853573d88ee641d0083da5d7af1b020c00792482f240e2418⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118898,0x8b757028d83350d008b831811347e500008b8c350f6b172e700874a6ce5b62bb9d00878635cdfea51db0087a801fc2db267b007da9f2a5956e7f500811cc7f2d684bb60081761c0839930c60095ef3cfeaaee6d8009105b5cf55cad760095023c73980f414008f04ba5928028600091c7ecc95be54a7008b923e0a9114a75008f3e1f6445bf3790087bd3f75b4fc5ee0089fd92a22c5c45b0081aec4024ec1496007f9654492c8ca10007596de1d7307b71⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119247,0x877fbebb01f15c900878d6253807f28200000000000000000008366a596924f8450083a895f92e6343600000000000000000007b30cabecbd0321007d65b91ab8f05680091f05c0e8138fc7008d05f8d5c2714f50091029a5c7f4403a008b0530b2aaa4fb0008dcb88bfe339335008796c7d18744b73008b4ab624c6f8f390083d3f04a435de0c00872b8f4ffe08f9c007f008e311b986ad007bf4f73a15c55d60071e7af018639968⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118651,0x8392990bce2d2390000000000000000000000000000000000007f9c8172af2feeb000000000000000000000000000000000000778075f598a27ed008dee19cff5eba13008904eddfe456fe6008d02eb17105ca1400870628b9010d6210089d167a2e0c7bbd00839dc3aae621f6700875600f7ab62f46007fddc9d5a40a2a100834193da173337b0079ca74a857945c70077634914e39a4320067b0c2d368825a4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118206,0x89e9f003a8a0bc5008502d1fb26ed65c0089015f18d9c0acb00830495a56aad33b0085ce090e85f38b6007f9854bac833eb500834d9c7e6dfe90c007bb7c0a1d173f08007f20e79a9345ce30073cbfcd1249987c006d7155e2049e091005f58197a9ba97a5⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119112,0x7b540c4e00dcd29007b66ed6ef4929c1007b719df771ae8040075fb57c4abc325a0077489614d1c8e1500776d77de0d3e69c006b1f6d54141f8f4006f5c54b3ce35d30006fdc8e9c02f832c0085e1e534bad8c2d007ffb757c97d0ad70083f3c79d4f82872007df5f9578c6e3780081b2ac1ff57eb9c007b78e695b2b9462007f24e88bdc3b3cc007784c4bba393f8600799c04770d752af0071142e899f2d721006375178047e631700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120717,0x7739e194bdaa8e4007749ec23546ab49000000000000000000071d0117088739dd00732f8df85328b44000000000000000000065b10126f6d0655006b67301ad591a5b0081c77dd79118d8c007bdce2b5ad575c1007fd1a3aa487fe380079d0468a0da6484007d8e592430c9a990077548d99000bb45007b0bbebdf697a6e00735ba100071710300759f15734d33d55006d1cdb44b5564dd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121730,0x7326e3a3edd79530000000000000000000000000000000000006de2a351661499b00000000000000000000000000000000000061be802ec540fbb007da2fcaa3ab926f0077b5132b1d60715007ba8f249615a7260075a625fcf820fcb0079690f8b42c707b007332d8621e598fa0075e62835d27e035006f31624e31fe7d100718a1019d1e00290067ad66a15d203940000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122444,0x797b52858199a6100738ab017261958800777e09c8ac060b400717a118a137766e007540a251627bd34006f0d2a76cf429350071a32c4a58257210069de7dae13e721d006d37acb35ef94fa005f0ae4035d2e53c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 436973773745937890309044629197280838061879579451490622219704

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
