import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,58,28⟩
def factors := Factors.ofNum 4285 5267 4462

private def p28 : Recipe := ⟨0,65537,0xcf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨47,65538,0xd7163ae01f2824700d716f63007082d800d717713577b6e3000d754553a4db8b5f00d75a2e437e6099300d75d83411864b2700d72a97681caaf9100d759c3b3b0a894800d7735e1ff1fd2f000d95311c178e291a00d5489b501bffd5b00d9be5814e5c45d300d5b020dffc9b5a000db2337f578723af00d717c505bccc5cf00db76230b03864d600d75fa088136a1fb00dbcb9a2041a3abb00d783097c7340e4000dbb36a0a0041a9800d177801512edccb00d7136510cac3f9800d7142060b2a402800d7149b662352b8100d7509ea1133835f00d75677aa43e019300d759cca7dde432600d725d40943e4eaf00d7550054d7e286800d76e9ac1193720f00d5dbf8f935f9d7c00d54569a45e55ac200d73959fa9aba80300d5abdad3fb4e78900d798e8630b3baf200d714ef36686831f00d9067b3338d573000d75be9eed8e99fb00d94057b5fce1c8a00d77e461d9a7ad5e00d91ae2256f0c22000d1484cc5757c1fc⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨74,65538,0xd74db8de95cf24c00d74f66834d79bb00000000000000000000d719692d5faeaf500d721350dcdee23a0000000000000000000d37d3578313311100d502c18251512eb00db5ea33479e983400d740a6088c1b8c400db7614a9ff5e13900d75383142aff4fb00db7dfe0f069262f00d7508c02a56daaa00db677a5eebdf2e900d7263548213b0fe00db0e038b0be054100d531ca1ca6e367b00d5d6938b74b8f6b00cf1cd1ad8f557320000000000000000000d7455dfb0e0834000d747076d93baca50000000000000000000d71018fd5f94cf200d717d1d05e262750000000000000000000d354c7b09dc48ef00d3db9da6d43e88000d7f25e7c1a274af00d739f4a39735f6300d90a428cc6ffd9100d74bfec1ee1fa7a00d9105df5083ca0c00d7482a11142224f00d900fe0c4e05d6100d71cc5f3a5a2c0c00d7819884740c5d700d51c647f60d2ecc00d3416d1c1c60bbb00cd2da5b21c26e5b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨55,70097,0xd5b87f552b63771000000000000000000000000000000000000d51e9a402baa815000000000000000000000000000000000000d15563e724f2c4600db5fc27fb82532200d732d9a1cc4c4bd00db41423cf892e5300d713cd52e91bdb700db10865afd2facd00d5bb75a91c4fee700d99a476f5ac585500d5288f34a17b59a00d7d35a3e7532b5400d1c636efa82855400d3497c0cb7edb5600c9f6a45c9e5be98000000000000000000000000000000000000d59ec6638bbf303000000000000000000000000000000000000d50579d3ced1adb000000000000000000000000000000000000d104230f7e281e300d7f8ba204edcd7400d7266f520562c8100d7ce65081a107bd00d70704694a07c5400d78961bdc83202c00d5a1ab08cc7c45500d7294a8d607be2700d50f2b4c149958900d552c76699aef5e00d17052b29db2ac100cfc61a1176abe5800c923f8ce4e4c95a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨187,77584,0xd74065ceec3460600d55a6dcd23e6a4300d7096f66695b02400d513c89d8b8b16200d5916978b48998300d3794214ef1d11300d5091bd188ce63700d196efb51926bba00d1fb8f27d79be4b00cd91a156ef19d5400cbcc1059fed7fbe00c5207bb81134459⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨358,83208,0xd10e71dfec1687100d1151ea22c959fb00d11980e5bbbc38700cdaec02a53cb5d900cde84b41fcee51b00cf048a6aa82415b00c71486907055e4e00c96e940465890a000c9eae7da4afb71d00d781389dddcb0f400d33ae5c00a05afc00d7231cb6a689e3000d1ce9bce004d04100d587d6b9a44ff5e00d11c7d7cffb3a2500d3bad7709a5cd9000cf0ef18c323717600d14ec23b15d41a900cb1b7f60606daf800c97c014965fb2c600c12c2c540f4ee1900d10cd2eda3bc0f600d1137fafe43b27f00d117e1f37361c0c00cdab34f52f40a4600cde4c00cd86398800cf02c4d015deb9200c70920f5b3da5b000c969a227bf4c61a00c9e5f5fda4bec9700d517b7a067756f400d33944eebcbc09600d3a8e8677f6b9dc00d1cc2d77fbf662b00d31f26a31facfbc00d11ade8ab7592aa00d146ee71f93e61000cf0d2bf19ff1bac00cdf4530f6d1fd7000cb1906720d4f5b500c70c37fcee4764300c1220a97e959179⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨415,87092,0xcd7af73911fee0b00cd83c41f9e37f3a0000000000000000000cb2bf6c4a742be700cb506c6d5e3847f0000000000000000000c3d05aaaa6d511300c5e811a98d4949100d52ca3b1fd6735300cfe2d9eb543db0100d3b208562b4bffa00cf522c0c56de1d600d316305b537516b00cd89dfa0754473c00d12e6d59f46e5a300cb689d2b5b8dcb900cdc8629652c107400c75cb95a3c0238a00c5bbc89117044a200bd6f7ffe254c8ff0000000000000000000cd75cf053a5d9b000cd7e92534d017e70000000000000000000cb26282113f384b00cb4a796c30bdfe30000000000000000000c3a9b9b6e182c1e00c5d4f76c0d6a36800d1b5fe92c2ef44f00cfdd892e2020df300d13dd586c7a05f600cf4e3d48323632500cf98e9200072ba100cd84a74a8f9864500cdbf3ef78c5379800cb629316a3e707900cb54106d7d8cac200c752b4eb50da57e00c34c1a1020efc0f00bd3a92e8c20089d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,89300,0xcb0189654b89f4c000000000000000000000000000000000000c7a0079c3150783000000000000000000000000000000000000c18d79937a82e1900d1abb415ac74d5e00cd5421552c20d5d00d12d4937bcdfe0300cbd0893f0a5883000cf77dfbd6efcec800cb064519f60f52400cd8c649629f9a6300c7c9774c05c61e000cb1c939518c221000c36cfac8575befa00c30c6971e9db38900b97ebc05abd9033000000000000000000000000000000000000c9f6a1c3e0ae467000000000000000000000000000000000000c791dc4d343ddbe000000000000000000000000000000000000c16208bbdb5e25d00cf3817593b8dcb900cd4dcc1ea1ec07900cdba0c63cdf298800cbc71de5f2be97500cd14b80b6ea06fe00cb00004858a84d000cb259785f22147300c7bae63fe04836900c7a8dbea40c468100c3558eeb40440ec00bf8967b5b407bfe00b93919a47cc57e5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨457,90980,0xcba479196fadc0d00c9b93489a41c0a600cb2407806a7e40200c925aceb279d15300c963781725f0f5800c73d46ebe70df9400c7684e05928ae0f00c3f6c114ef321c900c3da5f62fada3a400bf1a95cb24bedee00bbb6849b9724b9800b3fbc6311cf53c9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,93016,0xc357e3d1a5b3b4000c3631dfa5a18d2300c36a7da4b365b7700bfa2b2aabe5d96800bfe9ca5d887110200c10926271147c4e72b7b912a48ef87cb00bb070d2181c688d00bb5e870b9b1c5dc00cb61d9d3a4ea50900c714a8ec10c9e5d00c9da8b536ffc54e00c56512385be309300c912cb60b669a3e00c36f83b279fe05900c701143e2b09cfd00c11600593db266800c32145b7524f5aa00bb94104eaec024b00b9d2769b56d93ae00b173461b97896bb00c35e60c235032ce00c3699aeae9684b000c370fa9542b530500bfae1c8d3ec0e1c00bff5344008d45b500c10edb1851796a672b7f9b4eb038924e00bb117ffeb92e35700bb68f9e8d2840a700cd71a8ff099888900c719043805476cd00cbefbeecfa4d2ad00c56ac8333ab0ef900cb1f1256d88ffc000c37600a3094d7e600c90c9095b21610000c11bb54a7de40c100c52e3244b30cc6300bb9e832be627d1600bbe74dc7e78a8f600b18fe25b3b02607⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,94659,0xbf8eb8e903cc65300bf9af531055e94c0000000000000000000bbfda715e938e8400bd27526de818b3e0000000000000000000b569cf700bfe0b200b76673431f7cfc900c7a413b350b665b00c3461294b155a0300c71501c2fa8c4b800c19dc1fee9fd13a00c53c45cf047f1e300bfa37b540d815db00c329d3e43391d0900bd4252615ce886100bf70edf0e005f7200b7fabc333e7c48000b737d1d614e3ff600add635b010baa140000000000000000000bf9f1d9ba62bc4200bfab804c630240c0000000000000000000bd0ddfa033cc86b00bd36d3a3035647e0000000000000000000b5bb8bc622b861900b78b12896810dfc00c9b6d854a3a18bd00c350eb0fb1f432400c9216207209df0000c1ac381b993d2d400c74a672d74428c100bfb4209a64853bd00c537224bb59fa4300bd521de926c554200c181699253083b400b910a9daf477e4c00b945c0461572ef100af25fa5e3db122f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨711,95139,0xbbdb1193ce15b60000000000000000000000000000000000000b94d000a02cd102000000000000000000000000000000000000b331409826e145c00c3e6a5b322c7f6100bf78f153b2e691300c33fe70eb77374600bddd74a50c7a19b00c16de7e24b17d9700bbe6360017c5ad600bf5cb074e10718d00b97709ad6d2ce4000bbbca91f890186b00b50dd65794c475b00b37a8a568cced7e00a9fa26271eb7da8000000000000000000000000000000000000bbfbb60cbc6fdb1000000000000000000000000000000000000b96c8227dfef699000000000000000000000000000000000000b381c173d57a51400c5fc63ba53a5c5300bf8d8a2fac24f1e00c54e31f16fc5ad000bdf975c949426a800c37e40ee7752ba400bd0395eca8b601200c16c449719d4d9e00b997a3da051eb3400bdd086ede1b088100b5378bb815e932100b58b73e4cab955c00ab55329473aa4e9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨814,95155,0xc325ef414e8c96c00bbd78ff0cdd9fc600c18255ff2f8165500bb2c9a3a797748e00bfb90d20766728500b9352869ca676ca00bd9fab78ff0189a00b5d9d184cea735f00b9fba04e872da7300b13f7dfeb045aee00b1a716618b623bc00a75f1ce2363f1dd⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨465,100496,0xb586717e5ec540300b592f7f2b93be2f00b59b31db12288fe00b1da60cdebe367300b311da389ef9c7e00b326be21fe3470272ab39f7a274c5ea900ad41765861fc58300ada8ed493fcf42c00bf090f43207d71500b9681e05fc4855e00bd49c5e57bc4f3100b7afa784b69d69f00bb646ae87b87c3200b5a0cc98b3d767e00b93dac3972b08fd00b333ffb9c91ae7100b56eee28e52bd3d00ade83f83af2adae00ad687121c8c790700a3fcbb70c1397c3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨307,101295,0xb1ddf5fef8369f000b1ebc4a3bd5831b0000000000000000000af33c5bbf66072000af5f3ec3bd854ca0000000000000000000a7e0beede9511a500a9b7af50d742d2800bb43766f14a5f3800b5b120f2c96a4cf00b9900acb3508ef200b5027a072413a6e00b7b0de081c72cf000b1f56277e2d980200b589f8b122960e500af7c2cd33da381200b1ebdf6b16b7cc600ab34829145780ff00a9cc4650560856c00a1368ea54a4deca⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨359,101326,0xaf2da87abf1c559000000000000000000000000000000000000aba2749fd4ea6e9000000000000000000000000000000000000a58db614eaa99f100b78c783d9c8e6bc00b3077497186194300b5eb049c4bc39a300b13b59ceb13800700b50b232c1d73e3b00af342a673acfadc00b1ea8f7f4fc4ffe00abd152fd4286d6d00af33a636fd670b100a74df38b63357e900a712317e441db3c009d53d0d5f2b3463⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨432,101552,0xb3edc604780dfd800af4500d43eb31f700b330c840a8207d000ad838238386c95400b1494ccb801a2a200ab767e829850c9300af28143c7f51c6900a90d1df86a821f600ab5db19cca2360700a342f84045bb66f00a331d9c7fc5d02800994d179cda1a33f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,102727,0xa79e5e9c570bd3400a7ab9f17127865700a7b4532c6f8e1c800a3e55fc3d594c1000a518bdeb0499d1f00a52e6ccc07576ca729d28d5caba9c1c3009f39bb6cca1bf27009f9db5aea11cb6400b13488ec5a2870600ab90163fc95629e00af776eebd928c1000a9d4fee17ba2f0e00ad8c866b4efacf600a7ba4126e39795a00ab57c91fc943d4700a53c2f2f8b77d7400a77c0fba5c46a4c009fdae5949f4152e009f68599e234d8230095ecd267e77164b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,103660,0xa3f855aee9a97f200a5037c77d4ff8d20000000000000000000a139fd2277e459200a166d4a069c1943000000000000000000099ecd57fb7472de009bb7cb80dacc25100ad76f0c9e44d4d300a7e1098e23caaf500abc4f02ba73e53900a7183cfbde6612400a9ddd1fe7188e0100a508955d63b680c00a7a67e405f2e06600a184ae21e1c54fc00a3fdab5c7997608009d31de8ac35d6a8009be8f0b6f7cbf9c00933f92704330ad4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨323,103729,0xa13d4977134517d0000000000000000000000000000000000009dad233d093967d000000000000000000000000000000000000979f715e2d9212600a9c8e7c51e632b600a523304022b885900a91452d12f00f2500a35442e574406c000a7255744af0f8c700a1442acdbe2ffab00a5069c3d7010e9c009ddd4e2d32022ef00a141ef6042136c90099540a0b8d5349e009929f0235ed2d1a008f68091168f7dcd⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103825,0xa71ae2d0fabb39c00a165a35b37806cd00a555a874929866a009fa12c50f70177f00a36943d2b52fd13009d8ab4dbeb5b12d00a13e82c8cece03c009b16fc6e8c2c106009d73f3cf6de7fe8009554ae7129ed28b0095521ea1faf9331008b50fa5e5452f51⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104465,0x99a935503556d380099b6946eeecdca30099bf80d9fe821380095eaed5a328c06300971b83957b340c4009731065202d4c31008d9bdf7c40a0ecd00912b41529fa399000918d992cd55210e00a351b71bd0bfc20009da93226768151400a1936e3eb79e6bb009be93a38af291f6009fa286093cbe0eb0099c569aa320bcf2009d64967106ffb2500973e8b095687ab500998335d8ae145bf0091cbf8d802f8284008fc6c5a24aeb0400083658ce8754326a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105083,0x95db6881d3699120095ea1848596b42300000000000000000009317332e58b83c3009343d94e450497d00000000000000000008963004c5feff12008d36b9aa3116071009f7972bd6c722ce0099d97a8ccc3a4e3009dc076feac6702900990f175b4abcd74009bcff5694e2aabb0095f42d6e32e75be00998f734b2b4535f00936120545d48b880095c602b979a1d65008ddf360263302040087f46db5be5c032007ba8f6a30fcbec6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105314,0x930af9bebc376710000000000000000000000000000000000008f43863d6b46d530000000000000000000000000000000000008563aabede23abc009ba1a7999d444e3009705b24a16328690099eee2074a35ee100952acb267d600f20097fdaf8a48aa08a00931172b7bc4bdb00095b18ae66fbd88e008f7178a071f41630091d5e55bd2b31b300896af6d0c3cc95f007f89a220a647b3800000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106125,0x97c74114baee57f00931c567bb28607500970ab12f623685b00913ffc7869ca41b00950c3781bb65f01008f1a541f97053dc0091af5442190a484008b50cf31860dd33008d8b0e95d533f4500819d598a5e05baa0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108488,0x89d3a5614a9e7b80089edc0d5553a3ce0089fc8906b935f9c008554107593c9c5a0085c6d1e0ab338780085ff50ee747203a0077fec0922d937be007d38496060c9992007dab8316d0e0dea0093da2b468bc3b33008f2565a892a74ae00930d90d0b9cb6ac008d3e09f934d238c008fffbaeb7bfd2ee008b034dbfd0cbf8f008d6ed7453a59f2000871180fefe0abc50087d6f667e9ac8ce007defa1f29b656bf0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111732,0x85979aa127c71aa0085adb810af5ec060000000000000000000810cc8c1165345b008176489de37006500000000000000000007380b8613bef56c007942052cb50a2d8008fc62077df4dd21008b157453af8591b008df37d91bf56649008921969eadb78f8008bc572e3d7fb4b40085bc5fa3152b78f008937a5c5889c8860081b73c0b4508f240083aec87e09c29fe0079ff14b354d94bc0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114360,0x81608da34c5b77e0000000000000000000000000000000000007bf6ff108d207910000000000000000000000000000000000006f8cb623f0019b4008b95f034eb830f80085eb034369149a10089b3b042d2c2c0d0083f2e935a9c4d9c0087801a5b051454700817096e6741c315008501f1b7e4aa462007d561e350dec8b9007f79e93814244de007580f7bfee5fd230000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116324,0x8759b3d1e02beef00819f04acac5695900856c2e26bc8ecfe007f9ce4761388bf7008338d34389b1f02007d25cdfd28ad9a3007f9416ca74ae4210077d7501c81817f8007b1b98443303d1b006bda426ce106e7c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 8569062679621691066527062555616363081279427749217758708176270467

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
