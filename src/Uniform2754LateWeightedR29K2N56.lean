import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,56,29⟩
def factors := Factors.ofNum 4291 5303 4473

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34d1917bca7bb9000000000000000000000000000000000000d54d1917bca7bb9000000000000000000000000000000000000d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨62,65538,0xd57bc0d54504f8b00d54dd210b58085d00d5fad29320226b200d5bda14289fd2f400d751b0115af334500d7276caa13f1f4500d7c03b13db0812800d7821fbecd5dc0700d9221037c51ab2000d7cd608fba29c1b00d91eddc567c1d8200d1d537a318564a0⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨51,65538,0xd77a944d6e1fb9000d77d315a3fc60a100d77ee8c3f701e6f00d73d82df053deef00d74b294ae40c90700d752f05dbcf3e7b00d1e4b77e07f1d6a00d3f98105bcd472700d54429cd141757e00db7f62a41f073ef00d76048c2802f17500db9fd0e8ee2a6ec00d77b807dad0270400dbb0a409a56670500d7801422746f44b00db9f6358744005400d757dfd480ac07400db3d8e96db89f8600d56fde1a46d2bcf00d5edc08cf092f2000cd6ef9021b7112d00d776d513b2968fb00d7797220843ce0d00d77b298a3b78bda00d739e80b6ba6bb300d7478e774a755cb00d74f558a235cb3e00d1ce60c25fd378a00d3ee55a7e8c543500d53e941e2a0fc0500d9120bb88570d5300d75d074cdba4b0100d929a52c823aaf400d777ee9d569a31700d9363327b90842300d77c54e8b8e61b600d92a9e840af0e5000d7544500e714d3900d7c83c11d979de200d56a486b5ccb25600d34faff449b1e4600cd5a733c1966e61⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨57,69298,0xd5fc0a46648f61400d700753de99bf0e0000000000000000000d53d8da71a7d0b100d54ed56abdacb9d0000000000000000000cfbeeae5107154c00d1806e911dca77300db91a91a2e36f4f00d75f6542701033b00db71dfcf6ec768500d73e7f525c72cb600db3c3bd5a80aa0b00d702213dbd7ef0400d9de25c958ea1ff00d55a0c9ca47d29100d90cca55928aa2100d3005326686673a00d300fc3603667a200c9cf013f8eff92b0000000000000000000d5ef8ad4ba9f04000d5f45ff2dcdfecb0000000000000000000d53260bd05a79d000d5438382c7381290000000000000000000cf7aec8d4d0341900d15cb707593948800d921f8385b61cde00d7586f5019ae8bf00d90bd9304e5114400d737c4318adf4e100d7cb619b26fcd6100d5f7b0641f85c5b00d75ccb760c26a2e00d54ea33b6ec52fe00d588f47286c617f00d1dbe140f8a274b00cf6e6d7b0d385cc00c93bf6f10529e20⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨53,76932,0xd3f17fa490757ae000000000000000000000000000000000000d30d6850157ccd2000000000000000000000000000000000000cda6b33533f7eb500db067e17545f14f00d5baedff8f1875700d9b1c468c0cfc3d00d5660f977df309e00d946b6e7f2b5d4d00d3f67816cfab0c300d7ab06c104923ca00d31bb02b3963c1f00d5907d297b3953800cf43391e1f7065200cf5283a7502c57b00c708dfef26eb1d3000000000000000000000000000000000000d3d6fbaca15bce3000000000000000000000000000000000000d1efe3c109b4bd7000000000000000000000000000000000000cd4441471f9b28f00d77da5b0287370000d5aa76986b913f900d73c9e7cbb224e400d556e51c1f52e9f00d5de8d7aaabd6a900d3dbd8b6dcbe48000d53a55b97d0723500d305e3ae8f4973700d327e117e3c25b600cf0dd369783118d00cbe9080fb8d6cd700c5540442f7b6d84⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨185,82633,0xd5748dd0e8619f200d388fa9c69115ac00d5200dd47c2405900d323423be61608300d3900bd9e9d526100d16a04209ebcc9a00d1db394c714742000cf56bd4f8a78fa600cf85c24745f09f000cb03c65652d3dbd00c915b806431a6c100c1424cac15c9724⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨346,87129,0xcdc7105074b628a00cdd3dfc1d0c09f400cddc4999f0bed7300cb3fa7714c270e900cb701e9bf26369600cb8bbc0b1e0d33300c3715dc0eb536cb00c5db0605dc3a81a00c73ded47e5097a300d57ad947a8bda9700d130268b9b3ea5100d510509c8fcd3b500cfa72a9a5d7d45500d357c2bf5496f7b00cde20500407b68e00d16537fea1ecaf600cb9d420d8b84d4900cdd6e608f5620fa00c76f243fc0f7f8a00c5cb6d6f05cce4900bd6a313c42b732300cdc82ac17a2aed900cdd4fa32d63564300cddd640af6339c200cb40bffa3c955d600cb713724e2d1b8500cb8cd4940e7b8216ec378fc44659f75c00c5dd8f1d9f587be00c73f31d3c69877200d3ec7d35190331400d130c6ca98e513b00d36404a2ab8729500cfa80d4f39d1e5500d1c38cb63a9d47b00cde31f7145f02de00cfd971a783bf2f900cb9e5a967bf323600cd3daea1c69a46e00c77068cba286f5a00c52521ee7a66a2100bd6ecd34a087ae5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨414,90304,0xcb2294f3a589c4b00cb2a4978af3cabb0000000000000000000c7a0a586e0a13d900c7da9a81618f3310000000000000000000c133025ea83d3e400c33c5c5ecece14600d30580223e26e5e00cd9de5334cd3f9900d16ac1387ed787400cd1579ce6847d7600cfb990ecee7ae7600cb2fa4cc008690900cdc1b6934885c9700c900941ccc05c5000cb3648dfa550bb000c3c3dd4a5b25f9800c319bb50e9ee2ac00b9bdce23f4298a20000000000000000000cb23dfdc825c44b00cb2b97a5923cf650000000000000000000c7a2afba477f1af00c7dcbb3261a0cb90000000000000000000c131f743f6c7daf00c33dd70bb365a1f00d154ccc3b36621300cd9fa1c53e825c500cfdb83d4c15015300cd16a5baa5a042700cf22983dced725d00cb30f532776762300cd2a0add7803f7000c901ab9814715fb00c99f885f126b1fa00c3c595254e30abf00c17a688bba7028700b99e3407425d41c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,91834,0xc7724a5bf8f389d000000000000000000000000000000000000c5181d7bf56a9da000000000000000000000000000000000000bf02881511e679000cf521061c34172a00cb09b58733436a300cdcda0d4bd2c98a00c95ec0c05a63aa100cd14d960e964e5900c779edeae24772000cb16c9b4fbbf72a00c53784b0919fe5e00c77afb3a99a85e500bfd7372545a7eab00bf4e3b8810e165f00b5d83e1bf339991000000000000000000000000000000000000c77474f395998ae000000000000000000000000000000000000c5199199bbc959e000000000000000000000000000000000000bdffb486398c32d00cdb91b181e128d800cb0b564d60c5a6900cd2ee6141661caf00c960dc98fd2d51300cb6cac1670de41200c77c1f053d7aba300c9719781f8024ab00c5390e29a1c2b5c00c5fb0141a164c7400bfd6b215816005500bdbdc9d05d2c37700b5ace90fe5c32c0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨546,92767,0xcde5bdf158c95fe00c75331ada766a7c00cd47ee8cb878e6300c5ba0f6d68e1b5700cb82b59b71197ec00c3d1daf97890dcb00c9794aa39bc36d000c1690679489a82100c5db00243258ad400bbac4bcbbdf65c000bd95f3fd31b0ffe00b1a7185f177795e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨771,94022,0xbff49b955ed599a00c1028bd81f47fad00c107f5aa95d930700bd358bbb27c6d4700bd6898d7dd655d300bd85af71ed182cc00b58b5ac248513fb00b79e962a101c36d00b9119596bf952d800c9077b844c6571000c39a359e8b5abf400c75de6a6459c2fa00c3061ec7938641100c591badb599521500c10ba5d15369a4b00c377633ee678f2100bd9824caa0089e400bfb2553c665093900b93a27ae21d9f7d00b793c919841fe9600af503df71a9a83f00bff49b955ed599a00c1028bd81f47fad00c107f5aa95d930700bd358bbb27c6d4700bd6898d7dd655d300bd85af71ed182cc00b58b5ac248513fb00b79e962a101c36d00b9119596bf952d800c9077b844c6571000c39a359e8b5abf400c75de6a6459c2fa00c3061ec7938641100c591badb599521500c10ba5d15369a4b00c377633ee678f2100bd9824caa0089e400bfb2553c665093900b93a27ae21d9f7d00b793c919841fe9600af503df71a9a83f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨409,94924,0xbd24dc12099d07400bd2dcad377e23a00000000000000000000b97f6da83119aa000b9ba4cbeb0c2bd60000000000000000000b32788497f1a72800b51821e1963cbe800c533ce29595524000bfdd477556b67ea00c39543c8e87937500bf2e8eb57dac5e500c1cf63d5438d3fc00bd34041d796bc4800bfb8654f9f3a44300b9e18747fedc83500bd184882a4de69a00b58a00edba501fd00b501320504f3e7300ab88f47fc4964320000000000000000000bd24dc12099d07400bd2dcad377e23a00000000000000000000b97f6da83119aa000b9ba4cbeb0c2bd60000000000000000000b32788497f1a72800b51821e1963cbe800c533ce29595524000bfdd477556b67ea00c39543c8e87937500bf2e8eb57dac5e500c1cf63d5438d3fc00bd34041d796bc4800bfb8654f9f3a44300b9e18747fedc83500bd184882a4de69a00b58a00edba501fd00b501320504f3e7300ab88f47fc496432⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨476,94935,0xb9615daab429c7a000000000000000000000000000000000000b5f9a24b1b3a890000000000000000000000000000000000000afe2975024fe54a00c164c64a0b8beba00bd1496887291d1a00bfd6933d92f170e00bb5fd386d50441e00bf0ed8dfb8f1c8700b969873d7ff18d300bd051c0193468cf00b71bb414d7b7cb200b953c4abe49dc1f00b1a27f167658afb00b12959d90757ca000a7a37af81286759000000000000000000000000000000000000b9615daab429c7a000000000000000000000000000000000000b5f9a24b1b3a890000000000000000000000000000000000000afe2975024fe54a00c164c64a0b8beba00bd1496887291d1a00bfd6933d92f170e00bb5fd386d50441e00bf0ed8dfb8f1c8700b969873d7ff18d300bd051c0193468cf00b71bb414d7b7cb200b953c4abe49dc1f00b1a27f167658afb00b12959d90757ca000a7a37af81286759⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨585,94763,0xbda01612ae97e0400b942d0535986a6700bd12c4f4cc09c9c00b79b0d026a52e8e00bb3be9886a5413d00b5a47f5da1b81e400b92cab078093bdc00b33c84d899e18e300b574325d4f89c1700ad80f2de44e06ea00ad3d3771a5116d500a381ba5b10a0fc1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨333,100813,0xb3032195f69afcf00b30baf5eb02ec7400b3114d8eb393f2800af2d67a308e557d00af5e868ef20e36000af7a8393bd7ac196ea7573e8aeb4ccc900a97a709a1ed2bca00a9f746ca0cff71500bb67c971793377e00b5e926a8ef289d500b9bd5d761a472be00b523424cab724be00b7dc70a518e123b00b31521628db014300b59fd5a49bbe2d100af8c463db6b86c800b1c714fb287031000ab21d6bb9ff9cec00a98b253466655ce00a10fe1996e81a76⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨297,101884,0xaf321899fe9faca00af3b5a080a88f5c0000000000000000000ab793d70a498bf700abb22bc864596650000000000000000000a5150519afe773c00a7009303aa7599d00b7aa23a5c6a499500b31e1af1ba1618300b7057adcd93b7e400b1523754e25bb5000b5170e6c918bcf200af41ccfb318474a00b1f05b5f10ad77800abd818fdb92c42800af28f11b32a252e00a76aab48a4cc87f00a7042e18a78d3cc009d56ce2ba442a05⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,102057,0xab75dcb59b1a5d9000000000000000000000000000000000000a7f525487c0cca1000000000000000000000000000000000000a1c66a02bb4c7e600b3f94fec60a7ecb00af509a418ead54b00b33622d290b850900ad8eaae4bfb680e00b14cbea5afc728400ab7e5c82ae9d4ef00af2b65a0c0f2d1600a9189af5ddeb0c300ab6c2c98b63d1e500a38286d147b914100a333a3a60155fe20099744be27376fa7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨449,102242,0xb130318bbd9cfa800ab9173808f8b9f600af748220fae926b00a9da2fb633d647600ad8da61ef40ada700a7c30894575945400ab5fb3910ec21f300a53c3f74a5d93bc00a79580340c475e6009f6cd6791e2d9d9009f4cc66ca9cf06c009561d8720271e34⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,103306,0xa3e4c1630b69fad00a3f4b73922c3ecc00a3ff32af006649100a1156d4120a73df00a142256caf8e06a00a15ba06f8b58f506e993e1a1b8287ae8009b5a23eb52810b6009bcb1413f469b8e00ad7079fcde1ce1f00a7df044552c0bf800abbd5813246d17d00a7168c806c5450000a9d18f535208eeb00a5032b741f5b5fd00a78de949935000a00a16bcbb467503a800a3ad729e0e5827c009d081947a48f80d009b7a34684a3fb300091f63edd760aa37⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,104142,0xa1201134fcd417900a128b76dc76f70f00000000000000000009d5e721cb19db9c009d9284b5beecf0100000000000000000009703298c267c8560097d9b01742adadd00a9b3e80869436cb00a51847ae8fac53800a905cd06338d5a900a34466b4a5c566900a711c640bb8630400a12ebe2d44c87d900a3de2de7c0d7744009db533637571cd700a11a51003d86af600994d2e92b1234640097f4e86175cf578008f3e7fb1909562f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨335,104155,0x9d626862dbf2e1400000000000000000000000000000000000099d52011310c37500000000000000000000000000000000000093ab966c36cd30500a7032f4356d840700a14b146bef5f1d400a537e418a4d18eb009f808bfe7953d8e00a3486ec827d67dd009d6a61d124542fd00a122965595bee07009b062b66d4ef0a3009d5cf46f4366dd70095673e3b682d0bb00952b438d3e02b0c008b5e60fc512fd66⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104236,0xa33985b1a6e8673009d8d255e9637cd300a178c25b237e02f009bcc811ff27b306009f8b2673051925a0099aed96fa4d1c4e009d580786a3de3ab00972a5358269a4b10099883f07eff13de009158e0b689ae26c0091462980652b3e30087377c828d10dd3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104904,0x95d7a2e8e4cc74e0095e63b7b40229870095eff914e0c2b9b00931128d3cbd886f009339d8fb3b0497e009350d972d0d21a7008b33b75f9881a2f008d609016fefe08a008dc41e0c3e0ee29009f781c2923648e50099db31a26b070f6009dbfe259c98742100991058555446901009bce8831628cf290095f66c6bf0fea6d009987990d37076be00935f4e1054eb3a40095a75511cd64047008f01a1332455d0f008d54208f40f9ff00083c6199afe380b4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105172,0x931b38a1c8c5a20009323521ab843ccd00000000000000000008f5e47c5d171007008f8ed6c1fa3e942000000000000000000087f7b67cdcd12680089eabbda139430d009bb7d6efac28c540097158eb0883ce14009b05cba5a402b2400953e8fd976d3ff90099103c6d51d959f009328e10e7ac93f10095da56ce978f4c8008faea8624f50c1500931a1a3442688c4008b4f23f730802620089cc5d0cd32e47d0081268cc5cdf3997⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104598,0x8f540b4c93b7d140000000000000000000000000000000000008bc1e986d943b2b000000000000000000000000000000000000855a8623658e6c80097f9e61e7c0108100933f793fd4cf7fd00972ec9f6ba95fca009171448ab67d93000953dcdcf373984c008f5b7ea96b6c96e00931880cb972ad91008bf61e0919c710a008f4f7a94e04dad900874ee04fcf73b2e00857da7e85836dce0077efb1f712ea39c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104417,0x951d1a54a10dc64008f67eda94524b7000935522608d7487e008d9f5df9f8b0e3900916383e05d5bf8e008b810829d5f6be5008f3165ffb309f7e008902cd43fb20673008b4a8780c3ea1210081ab4ab058011e3007d5f2a1f79ec94700712d8eebd362efb⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105624,0x876743d64db42790087791130d95762400878325944a785c00083500554f9cc7bd0083a832b92fa147c0083d39c06f894098007912781e6e2bc43007d45708f75207e5007dbc8d35969fef800913b69cc7a15c50008b8c41623abb0cb008f72cde3b404c2a0089bf067ef3e57c2008d744add64e8cc400878a03cdb8c779f008b290004a7995d00083ef08e091389c700870ba0a8f1e26e5007f017c2248e34c1007516d81cab4092f00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107523,0x836a79ae8738d2c00837a9bf7c3dc21500000000000000000007f544b0f04247fa007fab9b25cd3ada50000000000000000000739d7bd3920418500794f954f3a630cb008d4aa59efb444fb00879c45bcbe212ce008b7d40242f772a00085c73dba14cee410089761dcf1f87bea00838551f86fd80d40087273983281cdcb007fe175fe551617800831eb244b3d38ed007b09b9c1edfbadd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108759,0x7f7060802d4f0ff0000000000000000000000000000000000007b77d40a3e1dac30000000000000000000000000000000000006faa5f18b42ae7500894da6a5df10d9300839dfe7d38335ee00877c6ee787dba720081c3ea42ecd339a00857131343b55559007f7d3be91ffd2400083219a64a595b55007bc90d42076105c007f1c517e97d207c0075912e9b73649fc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109701,0x8548bc9d6212a5d007f96640edfccf6a008372f35f9257a66007db633847599b860081618eaf3cf4365007b678388b5dfd9b007f0a57d620621d600777f7017b3f6bd20079cdffe72af9916006bfdb7a149d6f200000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 142687394926061409896273719719541538078496270962316068770754841

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
