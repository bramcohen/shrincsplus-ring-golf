import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,36,28⟩
def factors := Factors.ofNum 5217 9570 5878

private def p28 : Recipe := ⟨0,65537,0xd177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨414,65538,0xd7b50da3cbf1d3e00d7b661fb24d96e700d7b74181e4c240a00d7ea8c07f46d89200d7f52c1b15477bd00d7fb39f79e527a800d72a6d40f53388d00d78023903f568e700d7aea8c6df8cd5900db1f195ceab98a200d71502b1b1b98c700db71214d6f9910c00d762d762237aa2e00dbcfaad5c099c7e00d7b7d9cb5ea316d00dd172d3caf7bf8600d7ff11742a4c1af00dd2e1e654f8ddad00d7cb2150869df2400dba6754b0014fcc00d105706683d06e700d7b65911b7f8fe300d7b7ad6910e098c00d7b88cefd0c96af00d7ec24df7386c5800d7f6c4f29460b8200d7fcd2cf1d6bb6e00d72c3ec4246f2b200d781f5136e9230d00d7b07a4a0ec877f00d96e83360efd02a00d715c5adca5299800d9d79e422b6c78e00d763d8d19f7060300db287e0d9a6ee6700d7b925394aaa41200db6554ca5fa7cac00d9005525d4b2aba00db809299971416a00d7ccf2d3b5d994b00d9f209b8cc638f200d1133dba2d160a8⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨565,65538,0xd7ad05a036db77f00d7afacebf56a1610000000000000000000d74a8ac387ebdf500d75625571625c8a0000000000000000000d343389af7bcd7d00d3efb0ee8e7c28500dbf5f4ead347a3c00d7c666c054a430d00dd01ea05bad7ce800d7ce39389d654b500dbf5efcae9b6bbe00d7b17d257a690b900dbbad8aa0fb652800d75d9b487cf980b00db2c866d183e1a200d5364bdab81db9000d52ab4d6c6813c400cd0f7b7464715f60000000000000000000d7afce5dacfb78100d7b27793ef1a3d10000000000000000000d74ce1c8a90b2e900d758848df2527910000000000000000000d347251a244038300d3f42cd07b11d2000db44c41a8b801ce00d7c916b2f5767c200db4e6eebd91e7b000d7d10f4cc4000c500db4626b9d9cd34a00d7b4491ba329d1700db20aa93d87beaa00d75fffb27e2ee0a00d9878e84d9ffd3700d538b5ac19806ff00d372b4f21127a5900cbbc18f796b9a05⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨338,71889,0xd5e999d5369cc72000000000000000000000000000000000000d522ad919c85475000000000000000000000000000000000000cfdf31ec2e3c56300dbafc4fd66cf09c00d774f506e15716800db7d8c1cdab96f800d7437b3fe8429d400db35c543def196b00d5ed81ee4ef7c7000d9b5c3da7ed63b100d52f4058f80a02e00d7b9fcf6710a5b200d16f5c07f4be4d500d13e7982413f53200c7906b27d91ac6c000000000000000000000000000000000000d5edaee285744d6000000000000000000000000000000000000d52456073a3dfde000000000000000000000000000000000000cfd308f1ea3f8dd00db19f7db058e7ea00d7784c68bb58b4200d9f41f9f446a02800d746595fe15bdb600d99761c9bd0b62a00d5f19cfa5ecf9d900d9214208bf8fc9a00d530fafc4e262f400d724c6a66b65c3f00d169f71c28b09cb00cf9326fd400f74e00c76a211f52940ce⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨443,79197,0xd93d951d4848b2f00d5962201f5e831100d7fca2d5595e87d00d53b3e1749b824300d76e3a5b4ed978a00d39f102f1f65af400d5c0927129a921b00d1a45ab07de115800d37217d9ee812d700cd5606a7244d97600cb5df1358c8444e00c3347d3446e5025⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨480,84886,0xd10faf2724120d500d117072589dde6400d11bd9df6ca5bc700cd89d921659c67e00cdc549f35ffdbc700cde72849892765346c591dcd1816780a00c9205cfa4f6c54100c98a3d60f89d93f00d7a37a1a93a5c8400d3545f618bc888500d735be945cd071500d1e7383e69523ec00d5933247aa9881700d11f231558bd8d000d3b0ae8e909c0c000cdfca62c038df0500d125c44d4c2307a00c9cb097f6f9585600c7bc0fc84330bed00bf53f760e7a356800d110424707692e400d1179a456d3507200d11c6cff4ffcdd400cd8b0b851ef1d8300cdc67c5719532cd00cde85aad427cd5946c59aedecc42b6ba00c921d2926fec15900c98bb2f9191d55700d7151bec2adc9ba00d354f8c171e577600d59b7e7880c0be300d1e81a50606311e00d50d129c491aa2200d11fb6353c14add00d323465103edc6300cdfdd88fbce360b00cf9268c95b4ed4c00c9cc7f17901546c00c72ab0ba9273b6a00bf580719f196967⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨573,88948,0xcd5d0228dd958e100cd6617b8b15fa8b0000000000000000000c9f6dd2c46d9a0200cb1f0b913ce7f220000000000000000000c32de312ccf13eb00c56677fb4596d6500d52dff04ed5a8e800cfe116e334f127000d3a946b1c545c2b00cf4799dcc8b042200d306f05db63f6ee00cd6c67989999da800d10f4ccad9080d400cb36bbb6c1ba84200cd76d569e0e3d1300c70a24949546d8a00c502dacb5d7594700bb7c5c9140f79c60000000000000000000cd5e746741220d600cd678d5e0e6d4a20000000000000000000c9f9613bd00b13900cb2059e11ee40550000000000000000000c3329fe57a88c7500c568c6e507f210d00d39050e67c3a3bf00cfe2dc72dee7ff800d31b7e30fe2a4ad00cf48d77fb2be9ae00d1600109d8c5fee00cd6ddf8f5a48c5f00cf6dc7c7785d37700cb3811d1c831f4b00cbfeb8d89f1510000c70b6f3ff93051500c36120384e0221100bb7c2202ed3ae26⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨615,91198,0xc9b651f50aebaa0000000000000000000000000000000000000c7464a2e9a1f1c5000000000000000000000000000000000000bfe68077f68c4a800d18bd49eade4f5300cd381b30a3aa09400d10fe655e0a7a8900cb9e63525f5a1f000cf476f4e1d19ea100c9bf6d686a720b900cd48f36021598af00c76ca63eef6188800c9b4df2e73d7e6900c1f9d9d69aa3b0800c12170962ede40f00b76f97227c9fce1000000000000000000000000000000000000c9b8f156ede31e6000000000000000000000000000000000000c7486d952ae69a3000000000000000000000000000000000000bfec57ec9dee09100d106d066347710600cd39dc925fa2ed300cf6b29318d9820900cba0c21a6cb8c3e00cdb70b60edda02200c9c213f9931551300cbbc100d0d3ebc400c76ee2d8cc0897400c929d8b70650e5d00c1fd2664c99342b00bf8d87b6edd263700b767483adcfe4fc⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨663,92740,0xcd46fb7ad2e77ee00c984137d6865cb000cbbb83938b811d200c7f87e40b474da600cb04f2011be02af00c706ad39842eb5300c7f8493763c0de800c3888a45f421ce500c5313da780011be00bd7d3ecb864aee500bb87b785f6e687800b312da07e1a2d7b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨482,94638,0xc309c73a86bab6900c31312c5a3e267300c3192d968cc372200bf2d55200d4a15d00bf64d71307930a000bf8477b5a0e655a46b70393885d3fc0b00b94e1448c2a2cd500b9c418aead0c2b400cb252f5b899996b00c5c755df5e8fed000c98185d19c54db400c51f630c9b926b100c7b21eeab5ea7af00c31d5652fe7d48900c58604f64005f5500bf98898b37e3a5100c194dfbc677da3000bb062975f0f452600b900ac0caff253600af6e4e132e89e0b00c30eba674bb9a3800c31805f268e154400c31e20c351c25f300bf35bdab14e551300bf6d3f9e0f2e45800bf8ce040a88191146b72e67b023c617700b95be1d0837db5700b9d1e6366de713700cd64f618c3182fd00c5ce29abf1609c200cbd5629da50690900c523d25e64e92a400cb084702322e76700c322497fc37c35a00c7dadc2a911341600bfa0f2163f7ee0800c3ecf227b340c7800bb0d1039d161c6700bb388179b2785a000af8d2492f1ae2de⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨830,96246,0xbf20edadd061b3800bf2a9ed9aa47e0f0000000000000000000bb54aa7343b262f00bb91d9fec6daac30000000000000000000b38256b668891f100b5a921ea2f81c5800c74695996947e6d00c1f7a49126b21f800c5a67463c2bc66500c138930386d61ef00c3d4d48d0eb156e00bf31611b520f93300c1a797f6b26c15700bbbab64b2c6ac1100bde676c17988a3900b736a1f9f67ea2300b5305c5be77744400abb11dc7671c3c10000000000000000000bf2c95c5eead43400bf36643f6f4fdf90000000000000000000bb68e9fbaaaab6c00bba6c619344954a0000000000000000000b3f68dbba70b03f00b5d5599be009a8000c98da044385ebad00c303e0d8739a29f00c9012cea9b1460e00c14329cfde7a29800c71d6844bee9c5100bf3d3a77ea3d7d800c501de6a962dfc400bbd00fe7644283a00c128245b57d446400b74e0adfe19b18f00b7729173256105f00ad0e0b22ed65100⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨936,96789,0xbb429a70b6efc50000000000000000000000000000000000000b7a27e20492beaf000000000000000000000000000000000000b133e9d5e16062d00c362ddf5940e35100bf10fa83833755000c1c94172f0fd7cb00bd51e9a8d31009800bffbbdac4f1af6000bb4b016378f7bd300bdcfb959cf67a5a00b7dfc06db625cf500bb130512b984a0800b32f05e8405d69a00b158a9277993d8400a7a7d839e7e3bac000000000000000000000000000000000000bb5832fb65109e0000000000000000000000000000000000000b7c9d71e2ef5892000000000000000000000000000000000000b196fba2d30024b00c5b00f9defb30c300bf1f5d6c1d14cb100c5165c6fd0e4d0400bd65195de46f88700c335183f5d4811b00bb60d495b6eeb9500c11a4c7dc45ac0b00b9044e829f6503500bd4ed83d3c3faa300b35e32eb399356e00b3a3a2733fd631400a91dcc565e0293c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1114,96890,0xc1d38793495574b00bb3e94768cf322d00c12cd2236b10bf600b98c72ab8fa542c00bf4cdf60fd4e61500b78746fceb855bc00bd2bb99c7a47ef000b51716a4318e39c00b9516b9928a308e00af3fdd5bd6280ae00af992bc97a04fb000a506466a50379f9⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨641,115969,0xb56e177b0c5187e00b57c6567e6437b200b585ca741e6cbb900b15fc1288c5b44100b19fc6e640ba5cb00b1c4418cde2361546a91fa8fa4f8cda400ab62ddb98cbf9a600abe0fb409ca53f000bf930a785299d4a00b9e028944415eb100bdb12422ec9be5400b7edfeeb6291af300bb8c6882f10a4f300b58c30ff1ab5c5100b925a82fdb50da800b1db6785f1a113500b50a9c7cdc2db3c00ad171521c9da72b00ab353c85744666000a13f045bb4cdd5b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨295,113382,0xb181a35ee3f9dce00b18f8f9c34b00600000000000000000000ad8ea31844f754400add58b9168340fa0000000000000000000a58e43e058d807d00a7b583de406ea1100bb8abdc042bfa2400b5d3b957825d44f00b9b1f1e1dd6ca1d00b3ed11dd7685fa900b79950dc9f8a2f900b199493af3f234500b53e8a0bf20052300af0271919310f6100b1436a5519751d500a9435a0df68be1f00a753feff9ea69c8009d65de5528a5aa5⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨319,111752,0xadab066d309f3ed000000000000000000000000000000000000a9e71d5ef1efca4000000000000000000000000000000000000a32fa5a370aa87c00b795769082511ff00b1e007dfbdeadd900b5c4f2e3bcb7b8200b101ab1872e3ddd00b3b4bcc6211adbf00adb6a1abb1681d100b15cbdaf4b3492300ab1726cb4bc787b00ad6bc7c6c8f9a3200a53112c8e506bac00a37864418ee969a00995127970994ee3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨348,111036,0xb3b15c1f434692c00adfe8edfffd3c2600b1e6c3848c22ced00ad13772d0c9a01800afd663f4f0223c600a9d401a3105c0db00ad722d907d5fcd900a719c5f7c10073300a969b67876aa1fe009fca89c5f2fa428009f69ab78709889d00950c0421c25e99f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,111818,0xa5bf5ec0edb75bd00a5cfee58292340d00a5dacec94c47f2000a1a8a27083ae4fb00a1f852d278457ac00a312dd574719878469929c51a2298e58009b8c394416147df009d0d156e805ed8300afd55857a8a2bc200ab1160e8122145600af04bfd4cf2956100a922de4fa0b64c900abed12e58b1473400a5e237ced6ebe1800a973556aaaa6a8900a321456219ebecd00a544d07352b70ba009d3884e33c7261c009b4cd93adeff97200915a3ef5c510ed2⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨268,112805,0xa1d9c23d90d0b5900a1ea6c0503e1e5a00000000000000000009dd7eedfc7e47d8009f179141435fe2f000000000000000000095bec71c4f9c2d00097eee599b14979700abf2255409b5c3800a71eea57fbbcf4b00ab12abec14d287400a52f3ae1f2b068800a9030ee9d02ae5500a1f60d44aee99ba00a58db959c7b0fa6009f34b1f7824652500a1834bd92f645c200996cdec58f4eae800978e766fe2a4aad008d9528121dd51bb⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨291,113004,0x9f0441139b19aa70000000000000000000000000000000000009b1e0616a27d54f000000000000000000000000000000000000935b80c38d891bd00a9085ff1f37b9cb00a32e5d6ee2edf4c00a72397d3a6fbb6600a1402635a601dac00a514956e63b25db009f0b4bbee13ba2f00a1af0043d475716009b4954d323a920c009db1fd1c4cbb70600955bf996f5890230093c05cec23829ee008983bcffa331c8a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113104,0xa51c03ef1c94e6b009f427352c64de9600a338e05fece9203009d54f6bc6eaa8d600a127ce97e074b28009b1ad0e04b66440009dc5ee7fb9df26f00974a9c63e8509cf0099b01ec532ea613009108841f63f8eb7008f9fe6db1468bde008524b73d705a62a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113847,0x970fec59f0bd90e0097198117afbe62300971fe5edbec5bfd0093032e0e61e0089009330457722cc4f9009349c331717526e0089806845fa22e8a008bf102bee44ecc2008d44dcb8b3fa4f300a12efedea20b99d009b5710b30b0bb06009f4a8cb308760470099662df156b19e5009d32f473ece92f700972421e493027050099c6230c2299e53009359c84bb6de07d00958a58e084d6200008d754a899c8cb84008b768c5184b850800819b3859f3bde92⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114256,0x9320c8a35b3a16700932a9321372c99d00000000000000000008f2388176a093d4008f56064b4dd5dd50000000000000000000871b3a229e8938b00893e931048d9d12009d3a846ef7eb18c0097639093911d509009b5695f27dcf6d1009573373c6ebb9b500993fe33f2468383009331506e2a4fb510095e764abcefa4d9008f77333797c68300091dc1e7a54c42790089c4514f3b349350087d71d342ed6f3c007df4c57ead2d9ea⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113726,0x8f37bb02c324b220000000000000000000000000000000000008b5757cef2b4f02000000000000000000000000000000000000836bb9d3577a71e00994321390e30f1600936d74d6548b2c1009761d616e4670c100918044da33ad94f00954dec5b2ae04e9008f3ff18f607efe80093034b334715ec9008b8a24aeef619b8008f0511e5131a20100859d2b42778e5d100835957d05f2c53f007500c508f5ab410⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113363,0x9549721ec045553008f74a726c5e4d040093696464375b65b008d88522c8bf46480091542e415a8ef92008b43c219034bf98008f0301a128be7bd008773df9d471811e0089de16a512a6d88007fb573f095c827d007998e9c8b5568f9006bc31095cea0670⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114328,0x87145a0f4bf11170087235228d4f1c8800872bcbe82481dd70081b77f00a3d3a2300831b1967aa9a82800833a49c8739454c0077126094aa19e1f007b4b862650bcfc1007bc577ec77ac35a00914c6ff8fb225dd008b76a98566c13a0008f679de5d0f019e0089831ac203d48c1008d4793444d9473d00873192541f871910089d0f00a44d6f3e00834dfdedad6858800855e3ca05e057c3007d06c7d5f45d228006fcabd41de819fd00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115988,0x8303f65dce24b5e008310db5fddd3daa00000000000000000007d9b2a434655dea007f0a803a98068350000000000000000000719d585dd87f691007755db7267e9bb8008d415ff527818f6008767f440f9ccdfd008b5646463466cdb00856d8c10d7efa2c00893231171a331c000831967d400d44a30085b09c77030a35b007f300c67dee7ab6008165ce5dd3be20c00790f0e394e4394e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117045,0x7df0d86cbd5658b00000000000000000000000000000000000079b1b3583e04c530000000000000000000000000000000000006daa3a8809a5e0400892d9728bfdccca008350781b0dcd22700873e6f25c4352c4008152b897922f8e200851aac40d79dfec007f022b654fa2adb00818f7f1d0e8a3d7007b0fd68ad118081007d5736cf66e48ce007398aeb527878fb0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117793,0x85161d174160acd007f356afb9d23a300083236b850a85c3f007d34b3b05ea0cf0007ffe8b55a401f710079cc60564e284c3007d5d95bf0b5a66a0075b0f58acf594f900791136b3d94a3430069fd8bead3b79130000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 33890700655687664961631802408577385969886402985233602852096652

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
